/-
Executable finite-window reflection of the cellular automata semantics.

The semantics in `CellularAutomata` represent a configuration as a total
function `Nat → Int → Nat`. That is the right representation for reasoning, but
evaluating it directly is exponential in the number of steps (a cell at time `t`
recursively reads its neighbours at time `t-1`).

This module provides an executable *windowed* simulation where every tape is a
`List Nat` over a fixed interval of positions, together with a proof that it
agrees with `run` on the interior of the window: at time `t`, the cells in
`[lo + t, lo + k - 1 - t]` are exactly the cells of the real automaton
(`run_snapshot_agrees`). The agreement proof only uses the fact that every rule
term has offset within `[-1, 1]` (`Rules.termsWithinOne`), which is discharged
by `decide` on the generated rule table.

This is what makes the automaton executable in Lean: `native_decide` can then
check statements about `run` for concrete inputs in linear rather than
exponential time.
-/

import AutomataBuilder.CellularAutomata

namespace AutomataBuilder.CellularAutomata

set_option linter.unusedSimpArgs false

/-- A window snapshot: `tapes` is indexed by tape number (so `tapes[tape]?` holds
the cells of `tape`), and every tape list holds the states of the positions
`lo, lo + 1, ..., lo + k - 1`. Cells not covered by the window read as `VOID`.

The tapes are stored as *strict* data (a `List (List Nat)`, not a function
`Nat → List Nat`) so that evaluating a simulation step does not re-evaluate the
previous step's cells over and over again. -/
structure Snapshot where
  /-- Position of the first cell of every tape. -/
  lo : Int
  /-- `tapes[tape]?` is the list of cells of `tape`, starting at `lo`. -/
  tapes : List (List Nat)

namespace Snapshot

/-- Read cell `(tape, position)` of a snapshot. -/
def get (s : Snapshot) (tape : Nat) (position : Int) : Nat :=
  (((s.tapes[tape]?).getD [])[(position - s.lo).toNat]?).getD VOID

/-- A snapshot, seen as a configuration. -/
def toConfig (s : Snapshot) : Config := fun tape position => s.get tape position

@[simp] theorem get_toConfig (s : Snapshot) (tape : Nat) (position : Int) :
    Config.read (toConfig s) tape position = s.get tape position := rfl

end Snapshot

/-- `windowCells f lo k` is `[f lo, f (lo+1), ..., f (lo+k-1)]`. -/
def windowCells (f : Int → Nat) (lo : Int) (k : Nat) : List Nat :=
  (List.range k).map (fun (i : Nat) => f (lo + (i : Int)))

@[simp] theorem windowCells_length (f : Int → Nat) (lo : Int) (k : Nat) :
    (windowCells f lo k).length = k := by
  simp [windowCells]

theorem windowCells_get (f : Int → Nat) (lo : Int) {k i : Nat} (hi : i < k) :
    (windowCells f lo k)[i]? = some (f (lo + (i : Int))) := by
  unfold windowCells
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The snapshot of the window `[lo, lo + k)` of a configuration on the tapes
`simTapes`; tapes up to `numTapes - 1` are stored (`VOID` outside `simTapes`). -/
def windowSnapshot (c : Config) (simTapes : List Nat) (numTapes : Nat)
    (lo : Int) (k : Nat) : Snapshot :=
  { lo := lo
    tapes := (List.range numTapes).map (fun tape =>
      if tape ∈ simTapes then windowCells (fun p => Config.read c tape p) lo k
      else List.replicate k VOID) }

theorem windowSnapshot_tapes_length (c : Config) (simTapes : List Nat)
    (numTapes : Nat) (lo : Int) (k : Nat) :
    (windowSnapshot c simTapes numTapes lo k).tapes.length = numTapes := by
  unfold windowSnapshot
  simp

theorem windowSnapshot_tapes_get (c : Config) (simTapes : List Nat)
    (numTapes : Nat) (lo : Int) (k : Nat) {tape : Nat} (htape : tape < numTapes)
    (hsim : tape ∈ simTapes) :
    (windowSnapshot c simTapes numTapes lo k).tapes[tape]?
      = some (windowCells (fun p => Config.read c tape p) lo k) := by
  unfold windowSnapshot
  rw [List.getElem?_map, List.getElem?_range htape, Option.map_some]
  rw [ite_eq_left hsim]

theorem windowSnapshot_get (c : Config) (simTapes : List Nat) (numTapes : Nat)
    (lo : Int) (k : Nat) {tape : Nat} (htape : tape < numTapes)
    (hsim : tape ∈ simTapes) {i : Nat} (hi : i < k) :
    (windowSnapshot c simTapes numTapes lo k).get tape (lo + (i : Int))
      = Config.read c tape (lo + (i : Int)) := by
  have hlo : (windowSnapshot c simTapes numTapes lo k).lo = lo := rfl
  have hindex : ((lo + (i : Int)) - (windowSnapshot c simTapes numTapes lo k).lo).toNat
      = i := by
    rw [hlo]
    rw [show lo + (i : Int) - lo = (i : Int) by omega]
    exact Int.toNat_natCast i
  unfold Snapshot.get
  rw [hindex, windowSnapshot_tapes_get c simTapes numTapes lo k htape hsim]
  exact congrArg (fun v => v.getD VOID)
    (windowCells_get (fun p => Config.read c tape p) lo hi)

/-- One windowed synchronous step. Only the tapes in `simTapes` are updated;
the other stored tapes are copied over unchanged. -/
def stepSnapshot (rules : List Rule) (simTapes : List Nat) (k : Nat)
    (s : Snapshot) : Snapshot :=
  { lo := s.lo
    tapes := (List.range s.tapes.length).map (fun tape =>
      if tape ∈ simTapes then
        windowCells
          (fun p =>
            (writeState rules (Snapshot.toConfig s) p tape).getD
              (Snapshot.get s tape p))
          s.lo k
      else (s.tapes[tape]?).getD []) }

theorem stepSnapshot_lo (rules : List Rule) (simTapes : List Nat) (k : Nat)
    (s : Snapshot) : (stepSnapshot rules simTapes k s).lo = s.lo := rfl

theorem stepSnapshot_tapes_length (rules : List Rule) (simTapes : List Nat)
    (k : Nat) (s : Snapshot) :
    (stepSnapshot rules simTapes k s).tapes.length = s.tapes.length := by
  unfold stepSnapshot
  simp

theorem stepSnapshot_tapes_get (rules : List Rule) (simTapes : List Nat)
    (k : Nat) (s : Snapshot) {tape : Nat} (hmem : tape ∈ simTapes)
    (hlen : tape < s.tapes.length) :
    (stepSnapshot rules simTapes k s).tapes[tape]?
      = some (windowCells
          (fun p =>
            (writeState rules (Snapshot.toConfig s) p tape).getD
              (Snapshot.get s tape p))
          s.lo k) := by
  unfold stepSnapshot
  rw [List.getElem?_map, List.getElem?_range hlen, Option.map_some]
  rw [ite_eq_left hmem]

theorem stepSnapshot_get (rules : List Rule) (simTapes : List Nat) (k : Nat)
    (s : Snapshot) {tape : Nat} (hmem : tape ∈ simTapes)
    (hlen : tape < s.tapes.length) {p : Int}
    (hlo : s.lo ≤ p) (hhi : p < s.lo + (k : Int)) :
    (stepSnapshot rules simTapes k s).get tape p
      = (writeState rules (Snapshot.toConfig s) p tape).getD
          (Snapshot.get s tape p) := by
  have hindex : (p - s.lo).toNat < k := by
    rw [Int.toNat_lt (by omega)]
    omega
  have hpos : s.lo + ((p - s.lo).toNat : Int) = p := by
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  unfold Snapshot.get
  rw [stepSnapshot_lo]
  rw [stepSnapshot_tapes_get rules simTapes k s hmem hlen]
  simp only [Option.getD_some]
  rw [windowCells_get _ _ hindex]
  simp only [Option.getD_some]
  rw [hpos]
  simp only [Snapshot.get]

/-- `runSnapshot rules simTapes k s t` runs `t` windowed steps. It mirrors `run`:
`runSnapshot ... s (t+1) = stepSnapshot ... (runSnapshot ... s t)`. -/
def runSnapshot (rules : List Rule) (simTapes : List Nat) (k : Nat)
    (s : Snapshot) : Nat → Snapshot
  | 0 => s
  | t + 1 => stepSnapshot rules simTapes k (runSnapshot rules simTapes k s t)

@[simp] theorem runSnapshot_zero (rules : List Rule) (simTapes : List Nat)
    (k : Nat) (s : Snapshot) : runSnapshot rules simTapes k s 0 = s := rfl

@[simp] theorem runSnapshot_succ (rules : List Rule) (simTapes : List Nat)
    (k : Nat) (s : Snapshot) (t : Nat) :
    runSnapshot rules simTapes k s (t + 1)
      = stepSnapshot rules simTapes k (runSnapshot rules simTapes k s t) := rfl

theorem runSnapshot_lo (rules : List Rule) (simTapes : List Nat) (k : Nat)
    (s : Snapshot) (t : Nat) :
    (runSnapshot rules simTapes k s t).lo = s.lo := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runSnapshot_succ, stepSnapshot_lo, ih]

theorem runSnapshot_tapes_length (rules : List Rule) (simTapes : List Nat)
    (k : Nat) (s : Snapshot) (t : Nat) :
    (runSnapshot rules simTapes k s t).tapes.length = s.tapes.length := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runSnapshot_succ, stepSnapshot_tapes_length, ih]

/-- Pointwise agreement of a configuration with a snapshot on a position
interval, restricted to the simulated tapes. -/
def AgreesOn (s : Snapshot) (c : Config) (tapes : List Nat)
    (low high : Int) : Prop :=
  forall tape, tape ∈ tapes → forall p : Int, low ≤ p → p ≤ high →
    Snapshot.get s tape p = Config.read c tape p

namespace Rules

/-- Every rule term has offset `-1`, `0` or `1`: a rule matching at position `p`
only inspects the cells `p - 1`, `p` and `p + 1`. -/
def TermsWithinOne (rules : List Rule) : Prop :=
  forall r, r ∈ rules → forall t, t ∈ r.terms → -1 ≤ t.offset ∧ t.offset ≤ 1

instance (rules : List Rule) : Decidable (TermsWithinOne rules) := by
  unfold TermsWithinOne
  infer_instance

end Rules

/-- One windowed step preserves agreement on the interior of the window.
`low`/`high` is the interval of agreement *after* the step, and its one-cell
neighbourhood must lie inside the window. -/
theorem agreesOn_step {rules : List Rule} (hone : Rules.TermsWithinOne rules)
    {simTapes : List Nat} {k : Nat} {s : Snapshot} {c : Config}
    {low high : Int}
    (htapesIn : ∀ r ∈ rules, ∀ t ∈ r.terms, t.tape ∈ simTapes)
    (hlen : ∀ tape ∈ simTapes, tape < s.tapes.length)
    (hinner : ∀ p : Int, low ≤ p → p ≤ high →
      s.lo ≤ p - 1 ∧ p + 1 < s.lo + (k : Int))
    (h : AgreesOn s c simTapes (low - 1) (high + 1)) :
    AgreesOn (stepSnapshot rules simTapes k s) (step rules c) simTapes low high := by
  intro tape hmem p hlow hhigh
  obtain ⟨hlo, hhi⟩ := hinner p hlow hhigh
  rw [stepSnapshot_get rules simTapes k s hmem (hlen tape hmem) (by omega) (by omega)]
  -- the rules read exactly the cells the snapshot agrees on
  have hreads : ∀ r ∈ rules, ∀ t ∈ r.terms,
      Config.read (Snapshot.toConfig s) t.tape (p + t.offset)
        = Config.read c t.tape (p + t.offset) := by
    intro r hr t ht
    obtain ⟨hneg, hpos⟩ := hone r hr t ht
    have hcell := h t.tape (htapesIn r hr t ht) (p + t.offset)
      (by omega) (by omega)
    simpa only [Config.read, Snapshot.toConfig] using hcell
  have hwrite : writeState rules (Snapshot.toConfig s) p tape
      = writeState rules c p tape := by
    unfold writeState
    rw [writesAt_congr (c := Snapshot.toConfig s) (c' := c) hreads]
  rw [hwrite]
  rw [show Config.read (step rules c) tape p
      = (writeState rules c p tape).getD (Config.read c tape p) from rfl]
  have hcell : Snapshot.get s tape p = Config.read c tape p :=
    h tape hmem p (by omega) (by omega)
  rw [hcell]

/-- **Agreement theorem.** The windowed simulation agrees with `run` on the
interior of the window: after `t` steps, every simulated tape agrees with the
real automaton on the positions `[lo + t, lo + k - 1 - t]`. -/
theorem run_snapshot_agrees (rules : List Rule)
    (hone : Rules.TermsWithinOne rules)
    (simTapes : List Nat) (numTapes : Nat)
    (htapes : ∀ r ∈ rules, ∀ t ∈ r.terms, t.tape ∈ simTapes)
    (hnumTapes : ∀ tape ∈ simTapes, tape < numTapes)
    (c : Config) (k : Nat) (lo : Int) (t : Nat) :
    AgreesOn (runSnapshot rules simTapes k
        (windowSnapshot c simTapes numTapes lo k) t)
      (run rules c t) simTapes
      (lo + (t : Int)) (lo + (k : Int) - 1 - (t : Int)) := by
  induction t generalizing c with
  | zero =>
      intro tape hmem p hlow hhigh
      rw [runSnapshot_zero, run_zero]
      have hi : ((p - lo).toNat) < k := by
        rw [Int.toNat_lt (by omega)]
        omega
      have hpos : lo + ((p - lo).toNat : Int) = p := by
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      have hsnapshot :
          (windowSnapshot c simTapes numTapes lo k).get tape p
            = Config.read c tape p := by
        have h := windowSnapshot_get c simTapes numTapes lo k
          (hnumTapes tape hmem) hmem hi
        rw [hpos] at h
        exact h
      rw [hsnapshot]
  | succ t ih =>
      rw [runSnapshot_succ, run_succ]
      refine agreesOn_step (simTapes := simTapes)
        (low := lo + ((t + 1 : Nat) : Int))
        (high := lo + (k : Int) - 1 - ((t + 1 : Nat) : Int)) hone htapes ?_ ?_ ?_
      · intro tape hmem
        rw [runSnapshot_tapes_length, windowSnapshot_tapes_length]
        exact hnumTapes tape hmem
      · intro p hlow hhigh
        have hlo : (runSnapshot rules simTapes k
            (windowSnapshot c simTapes numTapes lo k) t).lo = lo :=
          runSnapshot_lo rules simTapes k (windowSnapshot c simTapes numTapes lo k) t
        rw [hlo]
        omega
      · have hstep : AgreesOn
            (runSnapshot rules simTapes k (windowSnapshot c simTapes numTapes lo k) t)
            (run rules c t) simTapes
            (lo + (t : Int)) (lo + (k : Int) - 1 - (t : Int)) :=
          ih c
        intro tape hmem p hlow hhigh
        exact hstep tape hmem p (by omega) (by omega)

end AutomataBuilder.CellularAutomata
