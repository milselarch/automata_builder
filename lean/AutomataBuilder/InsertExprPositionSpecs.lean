/-
`Term::insert_expr_position` / `MultiTapeTerm::insert_expr_position`.

Both are called with `require_empty = false` (from `_assign_base_indexes_loop`), in which
case they only overwrite the debug info's `position_info` — no formatting, no failure. The
`require_empty = true` branch builds a `core.fmt` message and then panics, so it is
irrelevant at the only call sites.
-/
import AutomataBuilder.Funs
import Aeneas.Tactic.Step.DspecInduction
import Aeneas.Tactic.Step.Step

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.InsertExprPositionSpecs

/-- `MultiTapeTerm::insert_expr_position` at `require_empty = false`. -/
theorem MultiTapeTerm_insert_expr_position_false
    (self : automata.terms_multitape.MultiTapeTerm)
    (position : automata.terms.ExprPosition) :
    Std.WP.dspec
      (automata.terms_multitape.MultiTapeTerm.insert_expr_position self position false)
      (fun res => res = { self with _debug_info := { self._debug_info with position_info := some position } }) := by
  simp [automata.terms_multitape.MultiTapeTerm.insert_expr_position, Std.WP.dspec_ok]

/-- `Term::insert_expr_position` at `require_empty = false`. -/
theorem Term_insert_expr_position_false
    (self : automata.terms.Term) (position : automata.terms.ExprPosition) :
    Std.WP.dspec
      (automata.terms.Term.insert_expr_position self position false)
      (fun res => res = { self with _debug_info := { self._debug_info with position_info := some position } }) := by
  simp [automata.terms.Term.insert_expr_position, Std.WP.dspec_ok]

end AutomataBuilder.InsertExprPositionSpecs
