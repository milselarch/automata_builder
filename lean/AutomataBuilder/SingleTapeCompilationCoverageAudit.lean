/-
Audit of `AutomataBuilder.SingleTapeCompilationCoverage`: the whitelist invariant,
the cartesian-product enumeration and the end-to-end theorem must be `sorryAx`-free.
-/
import AutomataBuilder.SingleTapeCompilationCoverage

open AutomataBuilder.SingleTapeCompilation

#print axioms Whitelist.holds_run
#print axioms mem_allPaths_lookup
#print axioms encodePath_mem_allPaths
#print axioms enumeratesEncoded
#print axioms coversAt_of_whitelist
#print axioms coversAlongRun
#print axioms analysisStep_extensive
#print axioms analysisStep_monotone
#print axioms coarseWhitelist_fixpoint
#print axioms coarseWhitelist_closed
#print axioms run_commutes_of_whitelist
#print axioms run_commutes_of_coarseWhitelist
