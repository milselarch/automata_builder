/-
Audit of the implementation-level connection: the remap, the loop folds and the
end-to-end theorem must all be `sorryAx`-free.

`scripts/check_single_tape_compilation.sh` builds this file and fails if any of the
printed axiom sets mentions `sorryAx`.
-/
import AutomataBuilder.SingleTapeCompilationModelCode

open AutomataBuilder.SingleTapeCompilation

-- §1 the state-path remap (`MultiTapeStatePathRemap`)
#print axioms getAt_findIdx
#print axioms revLookup_remap
#print axioms remap_inj
#print axioms revLookup_idOf

-- §2 the translation of a compiled transition into a rule
#print axioms toSTerms_transitionOf
#print axioms toSRule_transitionOf
#print axioms toSRule_transitionOf_eq_compiledRule

-- §3 the loops as folds, and what they insert
#print axioms mem_foldl_mono
#print axioms mem_foldl_back
#print axioms mem_foldl_insert
#print axioms mem_emitForProduct
#print axioms mem_emitProducts
#print axioms mem_emitSelfWrites
#print axioms emitsTableOf_emitProducts
#print axioms emittedRules_of_loops

-- §4 the end-to-end theorem over the compiled transitions
#print axioms stStep_congr
#print axioms runST_congr
#print axioms emitsTableOf_of_compiledRules
#print axioms emittedRules_of_compiledRules
#print axioms compiled_transitions_correct

-- §4 the model lookup needs no hypothesis
#print axioms lookupRefines_pickRule
#print axioms compiled_automaton_correct

-- §5 `CompiledRulesMatch` reduced to the iteration over (product, assignment) pairs
#print axioms ruleFor_of_consistent
#print axioms compiledRulesMatch_of_transitions

-- `LoopsFillTable` reduced to the iteration (in the emit module)
#print axioms loopsFillTable_of_pairs
#print axioms mem_iteratedPairs
#print axioms consistent_of_ruleFor
#print axioms loopsFillTable_of_iterated
#print axioms resolves_of_remapCovers
#print axioms compiledRulesMatch_of_iterated
