/-
`Result` (= an `ITree`) bind laws: *value extraction*.

`Result α` is `Aeneas.Data.Coinductive.ITree RustEffect α` (kept irreducible outside
`Aeneas.Std.Primitives`), so a monadic step **cannot** be `cases`d on: `bind t k` has three
possible shapes (`ret`, `div`, `vis`) and `t` is opaque.  What *is* provable is the
conditional form below: if `bind t k` lands on an `ok`, then `t` itself landed on an `ok`
whose value is *derived* from the hypothesis.  This is how the value of an opaque leaf
(`alloc.fmt.format`, `terms_to_string`, …) is obtained inside a proof without axiomatizing
its totality: peel the `do` block one bind at a time, and the `ok`-ness comes from the
hypothesis, branch by branch.

The proof is `Result.cases` (the eliminator of the `ITree`), which is why it lives in its own
file: `vis`/`div` are discharged by `vis_not_ok`/`div_not_ok`, the `ret` case is `bind_ok`.
-/
import Aeneas.Std

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std
open Aeneas.Data.Coinductive

namespace AutomataBuilder.ResultLaws

/-- **A `bind` that returns `ok` comes from an `ok` step**, whose value is derived. -/
theorem bind_eq_ok {α β : Type _} {x : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind x k = Result.ok y) :
    ∃ v, x = Result.ok v ∧ k v = Result.ok y := by
  revert h
  refine Result.cases x ?_ ?_ ?_
  · intro r h
    exact ⟨r, rfl, by simpa using h⟩
  · intro i kk h
    exact absurd h (by simp)
  · intro h
    exact absurd h (by simp)

/-- **A total (`spec`, i.e. divergence-free) `Result` computation lands on `ok`.**
`Std.WP.spec` is the total-correctness WP, so a `spec` proof about a leaf *does* give its
value: the `vis`/`div` cases of `Result.cases` contradict `spec_vis`/`spec_div`. -/
theorem spec_ok_value {α : Type _} {m : Result α} {p : α → Prop}
    (h : Std.WP.spec m p) : ∃ v, m = Result.ok v ∧ p v := by
  revert h
  refine Result.cases m ?_ ?_ ?_
  · intro v h
    exact ⟨v, rfl, (Std.WP.spec_ok v).mp h⟩
  · intro e k h
    exact absurd h (Std.WP.spec_vis e k).mp
  · intro h
    exact absurd h (Std.WP.spec_div).mp

/-- `spec_ok_value`, stated as the pure equation the caller wants. -/
theorem spec_eq_ok {α : Type _} {m : Result α} {p : α → Prop}
    (h : Std.WP.spec m p) : ∃ v, m = Result.ok v ∧ p v := spec_ok_value h

/-- `bind_eq_ok` at a pair-destructuring bind (`let (a, b) ← x; k a b`), in the exact shape the
`do`-notation produces (`match p with | (a, b) => …`, not the projection form). -/
theorem bind_pair_eq_ok {α β γ : Type _} {x : Result (α × β)} {k : α → β → Result γ} {y : γ}
    (h : Aeneas.Std.bind x (fun p : α × β => match p with | (a, b) => k a b) = Result.ok y) :
    ∃ a b, x = Result.ok (a, b) ∧ k a b = Result.ok y := by
  obtain ⟨p, hx, hy⟩ := bind_eq_ok h
  obtain ⟨a, b⟩ := p
  exact ⟨a, b, hx, hy⟩

end AutomataBuilder.ResultLaws
