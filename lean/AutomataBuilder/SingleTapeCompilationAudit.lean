/-
Audit of the `SingleTapeCompilation` development: the theorems that are supposed
to be *proved* must not depend on `sorryAx`. `scripts/check_single_tape_compilation.sh`
builds this file and fails if any of the printed axiom sets mentions `sorryAx`.

The development is now `sorry`-free: the refinement obligation to `compile_tapes`
is *stated* (`EmitsTableOf`, §5) but not asserted, so every theorem below — and
every theorem of the file — is `sorryAx`-free.
-/
import AutomataBuilder.SingleTapeCompilation

open AutomataBuilder.SingleTapeCompilation

#print axioms lookupPath_encodePath
#print axioms decode_encode
#print axioms encode_mtStep
#print axioms step_commutes
#print axioms run_commutes
#print axioms exampleEncodes
#print axioms example_step_commutes

-- §4: the rule the compiler emits, the agreement condition, and the reduction of
-- `Encodes` to the table statement
#print axioms compiledRule_reads
#print axioms compiledRule_matches
#print axioms outPath_eq_applyWritesToPath
#print axioms compiledRule_congr
#print axioms SameWritesOn.sub
#print axioms writeAt_of_mem
#print axioms writeAt_none
#print axioms stepState_eq_outPath
#print axioms encodesAt_of_compiledTable
#print axioms encodes_of_compiledTable
#print axioms ruleFor_eq_compiledRule
#print axioms mtMatch_of_ruleFor
#print axioms terms_of_ruleFor
#print axioms shape_of_tableOfAssignments
#print axioms total_of_tableOfAssignments
#print axioms productTableOk_of_assignments
#print axioms productTableOk_of_members
#print axioms productTableOk_of_emitsTableOf
