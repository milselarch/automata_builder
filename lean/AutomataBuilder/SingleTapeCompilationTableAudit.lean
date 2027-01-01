/-
Audit of `AutomataBuilder.SingleTapeCompilationTable`: every theorem of the
emitted-table construction must be `sorryAx`-free.
-/
import AutomataBuilder.SingleTapeCompilationTable

open AutomataBuilder.SingleTapeCompilation

#print axioms pickFirst_mem
#print axioms pickFirst_match
#print axioms pickFirst_complete
#print axioms pickFirst_none
#print axioms pickTable_mem
#print axioms pickTable_match
#print axioms neutralRule_matches
#print axioms productRules_writes
#print axioms emitted_pick_sound
#print axioms step_commutes_of_pickGood
#print axioms emitted_pickGood
#print axioms run_commutes_of_table
