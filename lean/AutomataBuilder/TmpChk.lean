import AutomataBuilder.TrieExternalsSpecs
import Aeneas.Tactic.Solver.ScalarTac
open Aeneas Aeneas.Std
#check @Std.Usize.max
example : (2:Nat) ≤ Std.Usize.max := by scalar_tac
example : (2:Nat) ≤ Std.Usize.max := by simp [Std.Usize.max]
example : (2:Nat) ≤ Std.Usize.max := by decide
example : (2:Nat) ≤ Std.Usize.max := by norm_num [Std.Usize.max]
