/-
Shared support for the `(n + 1) / 2` conversion proofs of the collapsed-reducer
counter automata (`CounterAutomataBuilder.build_ct_reduced_transitions_group`).

A rule table is generated per base (see `scripts/generate_lean_rules.py`), and
the proof module of each base instantiates the definitions below:

* `rules_termsWithinOne` / `rules_tapes_mem` - `by decide` checks of the
  structural facts the windowed simulation needs,
* `check_all` - `native_decide` reflection check of the conversion property on
  a range of `n`,
* `counter_conversion` - the theorem, derived from the reflection check via
  `counter_conversion_of_check`.

Everything here is generic over the rule table and the base, so the per-base
files only contain the rule table, the two `by decide` facts and one
`native_decide`.
-/

import AutomataBuilder.CellularAutomataReflect

namespace AutomataBuilder.CounterProofSupport

open AutomataBuilder.CellularAutomata

/-! ### Tapes -/

/-- Data tape. -/
abbrev DATA_TAPE : Nat := 0
/-- Signals (counter) tape. -/
abbrev SIGNALS_TAPE : Nat := 1
/-- Carry tape, which also holds the reducer band of the collapsed reducer. -/
abbrev CARRY_TAPE : Nat := 2

/-- The tapes simulated by the counter automata. -/
def counterTapes : List Nat := [DATA_TAPE, SIGNALS_TAPE, CARRY_TAPE]

/-- Number of tapes stored by a window snapshot. -/
def numTapes : Nat := 3

/-- The tapes of the window are numbered `0 .. numTapes - 1`. -/
theorem tapes_lt_numTapes : ∀ tape ∈ counterTapes, tape < numTapes := by
  intro tape hmem
  simp only [counterTapes, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;>
    (simp only [DATA_TAPE, SIGNALS_TAPE, CARRY_TAPE, numTapes]; decide)

/-! ### The simulation window -/

/-- Left end of the simulation window for `n` data cells. The counter head
starts at position `n - 1` and moves one cell left every second step, so
`-(2n + 1)` is far enough to the left to keep the read-out region in the
interior for `2n` steps. -/
def winLo (n : Nat) : Int := -((2 * n : Nat) : Int) - 1

/-- Length of the simulation window: wide enough for the data cells and for the
read-out region `0 .. n + 1` to stay in the interior for `2n` steps. -/
def winLen (n : Nat) : Nat := 7 * n + 4

/-- Number of cells inspected by the read-out (the digits plus the
`REDUCE_START` delimiter). -/
def readFuel (n : Nat) : Nat := n + 2

/-- The windowed snapshot of the first `steps` steps on `n` unary data cells. -/
def windowRun (rules : List Rule) (n steps : Nat) : Snapshot :=
  runSnapshot rules counterTapes (winLen n)
    (windowSnapshot (initCfg DATA_CELL n) counterTapes numTapes (winLo n)
      (winLen n))
    steps

/-! ### Structural facts about a generated rule table -/

/-- Executable check that every rule term has offset within `[-1, 1]`. -/
def termsWithinOneB (rules : List Rule) : Bool :=
  rules.all (fun r =>
    r.terms.all (fun t => decide (-1 ≤ t.offset ∧ t.offset ≤ 1)))

/-- The check implies the proposition used by the agreement theorem. -/
theorem termsWithinOne_of_check {rules : List Rule}
    (h : termsWithinOneB rules = true) :
    CellularAutomata.Rules.TermsWithinOne rules := by
  intro r hr t ht
  rw [termsWithinOneB, List.all_eq_true] at h
  have hterm := h r hr
  rw [List.all_eq_true] at hterm
  exact of_decide_eq_true (hterm t ht)

/-- Executable check that every tape read by a rule is simulated by the
windowed simulation. -/
def readTapesWithinB (tapes : List Nat) (rules : List Rule) : Bool :=
  rules.all (fun r => r.terms.all (fun t => tapes.contains t.tape))

theorem readTapesWithin_of_check {tapes : List Nat} {rules : List Rule}
    (h : readTapesWithinB tapes rules = true) :
    ∀ r ∈ rules, ∀ t ∈ r.terms, t.tape ∈ tapes := by
  intro r hr t ht
  rw [readTapesWithinB, List.all_eq_true] at h
  have hrule := h r hr
  rw [List.all_eq_true] at hrule
  exact List.contains_iff_mem.mp (hrule t ht)

/-! ### Bridging the windowed snapshot and `run` -/

theorem collectCounterCells_congr {c c' : Config} {tape : Nat} (fuel : Nat) :
    ∀ (head : Int),
      (∀ i : Nat, i < fuel →
        Config.read c tape (head + (i : Int))
          = Config.read c' tape (head + (i : Int))) →
      collectCounterCells c tape head fuel
        = collectCounterCells c' tape head fuel := by
  induction fuel with
  | zero => intro head _; rfl
  | succ fuel ih =>
      intro head h
      have h0 : Config.read c tape head = Config.read c' tape head := by
        have := h 0 (by omega)
        simpa using this
      simp only [collectCounterCells, h0]
      split
      · rfl
      · congr 1
        apply ih (head + 1)
        intro i hi
        have hcell := h (i + 1) (by omega)
        have heq : head + ((i + 1 : Nat) : Int) = head + 1 + (i : Int) := by
          push_cast
          omega
        rw [heq] at hcell
        exact hcell

theorem readCounterValue_congr {c c' : Config} {base tape : Nat} {head : Int}
    {fuel : Nat}
    (h : ∀ i : Nat, i < fuel →
      Config.read c tape (head + (i : Int))
        = Config.read c' tape (head + (i : Int))) :
    readCounterValue c base tape head fuel
      = readCounterValue c' base tape head fuel := by
  unfold readCounterValue
  rw [collectCounterCells_congr fuel head h]

/-- The read-out of the automaton after `steps` steps equals the read-out of the
windowed snapshot, as long as the read-out region is in the interior of the
window. -/
theorem readCounterValue_run_eq (rules : List Rule)
    (hone : CellularAutomata.Rules.TermsWithinOne rules)
    (htapes : ∀ r ∈ rules, ∀ t ∈ r.terms, t.tape ∈ counterTapes)
    (base : Nat) (n steps : Nat) (hsteps : steps ≤ 2 * n + 1) :
    readCounterValue (run rules (initCfg DATA_CELL n) steps) base SIGNALS_TAPE 0
        (readFuel n)
      = readCounterValue (Snapshot.toConfig (windowRun rules n steps)) base
        SIGNALS_TAPE 0 (readFuel n) := by
  apply readCounterValue_congr
  intro i hi
  have hlow : winLo n + (steps : Int) ≤ (i : Int) := by
    simp only [winLo, readFuel] at *
    omega
  have hhigh : (i : Int) ≤ winLo n + (winLen n : Int) - 1 - (steps : Int) := by
    simp only [winLo, winLen, readFuel] at *
    omega
  have hagree := run_snapshot_agrees rules hone counterTapes numTapes htapes
    tapes_lt_numTapes (initCfg DATA_CELL n) (winLen n) (winLo n) steps
    SIGNALS_TAPE (by simp [counterTapes]) ((i : Int)) hlow hhigh
  have hz : (0 : Int) + (i : Int) = (i : Int) := by omega
  simpa only [windowRun, Snapshot.get_toConfig, hz] using hagree.symm

/-! ### Reflection check -/

/-- The property checked for one `n`: after `2n` steps the counter value read
from the windowed snapshot (in base `base`) is `(n + 1) / 2`. -/
def checkB (rules : List Rule) (base n : Nat) : Bool :=
  decide
    (readCounterValue (Snapshot.toConfig (windowRun rules n (2 * n))) base
        SIGNALS_TAPE 0 (readFuel n)
      = some ((n + 1) / 2))

/-- The values of `n` that a reflection check covers. -/
def checkedRange (lo hi : Nat) : List Nat :=
  (List.range (hi + 1 - lo)).map (fun i => i + lo)

/-- **Conversion theorem (from a reflection check).** If the reflection check
holds for the base `base`, every `n` in `[lo, hi]` converts `n` unary data cells
into the base-`base` encoding of `(n + 1) / 2` within `2n` timesteps. -/
theorem counter_conversion_of_check (rules : List Rule) (base : Nat)
    (hone : CellularAutomata.Rules.TermsWithinOne rules)
    (htapes : ∀ r ∈ rules, ∀ t ∈ r.terms, t.tape ∈ counterTapes)
    {lo hi : Nat} (hcheck : (checkedRange lo hi).all (checkB rules base) = true)
    (n : Nat) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    readCounterValue (run rules (initCfg DATA_CELL n) (2 * n)) base SIGNALS_TAPE 0
        (readFuel n)
      = some ((n + 1) / 2) := by
  have hmem : n ∈ checkedRange lo hi := by
    simp only [checkedRange, List.mem_map, List.mem_range]
    exact ⟨n - lo, by omega, by omega⟩
  have hb : checkB rules base n = true :=
    List.all_eq_true.mp hcheck n hmem
  rw [readCounterValue_run_eq rules hone htapes base n (2 * n) (by omega)]
  exact of_decide_eq_true hb

end AutomataBuilder.CounterProofSupport
