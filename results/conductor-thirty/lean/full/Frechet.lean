import Mathlib

noncomputable section
open Polynomial Finset
namespace C30
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def df (f : ℚ[X]) (T : Matrix ι ι ℚ) (A : Matrix κ κ ℚ) (X : Matrix ι κ ℚ) :=
  ∑ k ∈ Finset.range (f.natDegree+1), (f.coeff k) • ∑ j ∈ Finset.range k, (T ^ j) * X * A^(k-1-j)

end C30
