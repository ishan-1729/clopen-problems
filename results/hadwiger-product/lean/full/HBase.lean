import HadwigerProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace Hadwiger
open Finset
variable {V : Type*} [DecidableEq V]
open Classical in
noncomputable def deg (G : SimpleGraph V) (S : Finset V) (x : V) := (S.filter (G.Adj x)).card
noncomputable def mass (G : SimpleGraph V) (S : Finset V) := ∑ x ∈ S, deg G S x
end Hadwiger
