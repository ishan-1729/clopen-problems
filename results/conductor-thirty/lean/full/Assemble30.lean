import Words30
import Numerical
import Criterion30
import Degree30
import CTBase

/-! Combining the enumerative connection, the matrix identities, and the scalar symbol. -/

namespace C30
open Polynomial Cyclovariety.AnnihilatorDescent Cyclovariety.ConductorThirty
attribute [local irreducible] M N w A B E Y f

theorem independent (U : I → PowerSeries ℚ) (hs : Scaled U) (lo : Low U) :
    Independent U :=
  independentCriterion U hs lo weight_bound nilpotent f E aeval_A
    (derivative_unit aeval_A) tripotent commutes comm_diff

theorem leading_from_connection (hr : Raw Y)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 30) {r : ℕ} (p : Fin (r+1) → ℂ[X])
    (hp : action p (rootSeries ζ) = 0) (v : ℂ) (hv : aeval v f = 0) :
    (p (Fin.last r)).eval v⁻¹ = 0 := by
  have hs := scaled_raw Y hr
  have hi := independent (scaled Y) hs (low_series _ hs initial)
  rw [← period_map ζ hζ] at hp
  exact transfer hr hi egf aeval_A krylov hv p hp

end C30
