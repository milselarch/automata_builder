/-
The counter automaton of `CounterAutomataBuilder.build_ct_reduced_transitions_group`
(base 2), formalized in Lean.

The rule table lives in `AutomataBuilder.CounterCTReducedBase2` (generated from
the rust transitions group by `scripts/generate_lean_rules.py`); the semantics
in `AutomataBuilder.CellularAutomata`, and the executable windowed simulation
used for the checks below in `AutomataBuilder.CellularAutomataReflect`.

Main statement: the automaton turns `n` unary data cells (tape `0`, positions
`0 .. n-1`) into the base-2 encoding of `(n + 1) / 2` on the signals tape
(tape `1`) within `2 * n` timesteps, with the least significant digit at
position `0` (the position of the counter head after `2 * n` steps) and the
`REDUCE_START` delimiter after the most significant digit.
-/

import AutomataBuilder.CellularAutomataReflect
import AutomataBuilder.CounterCTReducedBase2

namespace AutomataBuilder.CounterCTReducedBase2

open AutomataBuilder.CellularAutomata

/-! ### The tapes of the collapsed-reducer automaton -/

/-- Data tape. -/
abbrev DATA_TAPE : Nat := 0
/-- Signals (counter) tape. -/
abbrev SIGNALS_TAPE : Nat := 1
/-- Carry tape, which also holds the reducer band of the collapsed reducer. -/
abbrev CARRY_TAPE : Nat := 2

/-- The tapes simulated by the automaton. -/
def counterTapes : List Nat := [DATA_TAPE, SIGNALS_TAPE, CARRY_TAPE]

/-! ### Structural facts about the generated rule table -/

/-- Executable check that every rule term has offset within `[-1, 1]`. -/
def termsWithinOneB (rules : List Rule) : Bool :=
  rules.all (fun r =>
    r.terms.all (fun t => decide (-1 ≤ t.offset ∧ t.offset ≤ 1)))

/-- The check implies the proposition used by the agreement theorem. -/
theorem termsWithinOne_of_b {rules : List Rule}
    (h : termsWithinOneB rules = true) :
    CellularAutomata.Rules.TermsWithinOne rules := by
  intro r hr t ht
  rw [termsWithinOneB, List.all_eq_true] at h
  have hterm := h r hr
  rw [List.all_eq_true] at hterm
  exact of_decide_eq_true (hterm t ht)

/-- Every rule term of the base-2 collapsed-reducer automaton has offset within
`[-1, 1]`, so one step only reads one cell to the left/right. -/
theorem rules_termsWithinOne : CellularAutomata.Rules.TermsWithinOne rules :=
  termsWithinOne_of_b (by decide)

/-- Executable check that every tape read by a rule is simulated by the
windowed simulation. -/
def readTapesWithinB (tapes : List Nat) (rules : List Rule) : Bool :=
  rules.all (fun r => r.terms.all (fun t => tapes.contains t.tape))

theorem readTapesWithin_of_b {tapes : List Nat} {rules : List Rule}
    (h : readTapesWithinB tapes rules = true) :
    ∀ r ∈ rules, ∀ t ∈ r.terms, t.tape ∈ tapes := by
  intro r hr t ht
  rw [readTapesWithinB, List.all_eq_true] at h
  have hrule := h r hr
  rw [List.all_eq_true] at hrule
  exact List.contains_iff_mem.mp (hrule t ht)

/-- Every tape read by a rule of the base-2 collapsed-reducer automaton is
simulated by the windowed simulation. -/
theorem rules_tapes_mem :
    ∀ r ∈ rules, ∀ t ∈ r.terms, t.tape ∈ counterTapes :=
  readTapesWithin_of_b (by decide)

/-! ### The window used for executable checks -/

/-- Left end of the simulation window for `n` data cells: the counter head
reaches position `0` at time `2n`, and moves one cell left every second step,
so `-(2n + 1)` is far enough to the left. -/
def winLo (n : Nat) : Int := -((2 * n : Nat) : Int) - 1

/-- Length of the simulation window: wide enough to contain the data cells and
to keep the read-out region `0 .. n` in the interior for `2n` steps. -/
def winLen (n : Nat) : Nat := 7 * n + 4

/-- Number of tapes stored by a window snapshot. -/
def numTapes : Nat := 3

/-- The windowed snapshot of the first `steps` steps on `n` unary data cells. -/
def windowRun (n steps : Nat) : Snapshot :=
  runSnapshot rules counterTapes (winLen n)
    (windowSnapshot (initCfg DATA_CELL n) counterTapes numTapes (winLo n)
      (winLen n))
    steps

/-- The tapes of the window are numbered `0 .. numTapes - 1`. -/
theorem tapes_lt_numTapes : ∀ tape ∈ counterTapes, tape < numTapes := by
  intro tape hmem
  simp only [counterTapes, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;>
    (simp only [DATA_TAPE, SIGNALS_TAPE, CARRY_TAPE, numTapes]; decide)

/-- Number of cells inspected by the read-out (the digits plus the
`REDUCE_START` delimiter). -/
def readFuel (n : Nat) : Nat := n + 2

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

/-- The read-out of the real automaton after `steps` steps equals the read-out
of the windowed snapshot, as long as the read-out region is in the interior of
the window. -/
theorem readCounterValue_run_eq (n steps : Nat) (hsteps : steps ≤ 2 * n + 1) :
    readCounterValue (run rules (initCfg DATA_CELL n) steps) 2 SIGNALS_TAPE
        0 (readFuel n)
      = readCounterValue (Snapshot.toConfig (windowRun n steps)) 2 SIGNALS_TAPE
        0 (readFuel n) := by
  apply readCounterValue_congr
  intro i hi
  have hlow : winLo n + (steps : Int) ≤ (i : Int) := by
    simp only [winLo, readFuel] at *
    omega
  have hhigh : (i : Int) ≤ winLo n + (winLen n : Int) - 1 - (steps : Int) := by
    simp only [winLo, winLen, readFuel] at *
    omega
  have hagree := run_snapshot_agrees rules rules_termsWithinOne counterTapes
    numTapes rules_tapes_mem tapes_lt_numTapes
    (initCfg DATA_CELL n) (winLen n) (winLo n) steps
    SIGNALS_TAPE (by simp [counterTapes]) ((i : Int)) hlow hhigh
  have hz : (0 : Int) + (i : Int) = (i : Int) := by omega
  simpa only [windowRun, Snapshot.get_toConfig, hz] using hagree.symm

/-! ### The conversion theorem -/

/-- The property checked for every `n` in range: after `2n` steps the counter
value read from the windowed snapshot is `(n + 1) / 2`. -/
def checkB (n : Nat) : Bool :=
  decide
    (readCounterValue (Snapshot.toConfig (windowRun n (2 * n))) 2 SIGNALS_TAPE 0
        (readFuel n)
      = some ((n + 1) / 2))

/-- The values of `n` for which the property is checked. -/
def checkedNs : List Nat := (List.range 62).map (fun i => i + 3)

/-- The property holds for every `n` in `3 .. 64`.

This is a reflection check: `native_decide` runs the *generated rule table*
through the windowed simulation of `AutomataBuilder.CellularAutomataReflect`
(which is proven to agree with the semantics `run` on the interior of the
window, see `readCounterValue_run_eq`). -/
theorem check_all : checkedNs.all checkB = true := by native_decide

theorem mem_checkedNs {n : Nat} (h3 : 3 ≤ n) (hN : n ≤ 64) : n ∈ checkedNs := by
  simp only [checkedNs, List.mem_map, List.mem_range]
  exact ⟨n - 3, by omega, by omega⟩

/-- **Conversion theorem (checked range).** After exactly `2n` steps the
counter head is at position `0`, and the base-2 digits between position `0` and
the `REDUCE_START` delimiter encode the number of counter increments,
`(n + 1) / 2`: the automaton converts `n` unary data cells into the base-2
encoding of `(n + 1) / 2` within `2n` timesteps.

The rule table is the one generated from
`CounterAutomataBuilder(base=2).build_ct_reduced_transitions_group()` (see
`AutomataBuilder.CounterCTReducedBase2`), so this is a statement about the
actual automaton rules rather than about a hand-written abstraction.

The statement is verified by reflection for `3 ≤ n ≤ 64`; the bound is the size
of the reflected computation, not a mathematical restriction (`2n` steps for
`n = 64` already applies the rule table ~200k times). Extending it to all `n`
needs a phase-invariant induction whose step is a bounded case analysis over the
digit, the in-flight carry and the reducer-band cell under the counter head; the
argument is written up in `findings/automata_counter_lean_formalization.md`. -/
theorem counter_conversion (n : Nat) (h3 : 3 ≤ n) (hN : n ≤ 64) :
    readCounterValue (run rules (initCfg DATA_CELL n) (2 * n)) 2 SIGNALS_TAPE 0
        (readFuel n)
      = some ((n + 1) / 2) := by
  rw [readCounterValue_run_eq n (2 * n) (by omega)]
  exact of_decide_eq_true (List.all_eq_true.mp check_all n (mem_checkedNs h3 hN))

/-- The same statement for a worked example (`n = 4`): the automaton encodes
`(4 + 1) / 2 = 2` as `10` in base 2, least significant digit first. Reading the
windowed snapshot directly keeps the computation linear; reading through `run`
would re-evaluate the whole history at every cell and is exponential. -/
example :
    readCounterValue (Snapshot.toConfig (windowRun 4 8)) 2 SIGNALS_TAPE 0
        (readFuel 4)
      = some 2 := by
  native_decide

end AutomataBuilder.CounterCTReducedBase2
