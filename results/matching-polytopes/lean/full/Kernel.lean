import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Basic
namespace LS
open Finset
def kernel (t u v : ℕ) : ℕ :=
  ∑ p ∈ range (min u v + 1), ∑ x ∈ range (u-p+1), ∑ z ∈ range (v-p+1), (t+1-max x z)
def K (t : ℕ) : Matrix (Fin (t+1)) (Fin (t+1)) ℕ :=
  Matrix.of fun i j => kernel t i.val j.val
end LS
