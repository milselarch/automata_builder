import AutomataBuilder.ContainersAeneas
open Aeneas Aeneas.Std
example {T : Type} (p : T → Bool) :
    ∀ l : List T, List.allM (m := Result) (fun x => Result.ok (p x)) l = Result.ok (l.all p) := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp [List.allM, List.all_cons, h, ih, bind_tc_ok, pure_tc_eq]
