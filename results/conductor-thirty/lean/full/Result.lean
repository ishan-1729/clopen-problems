import Assemble30
import CT30

/-! Singularities of every scalar differential annihilator of the order-thirty period. -/
namespace C30
open Polynomial Cyclovariety.AnnihilatorDescent Cyclovariety.ConductorThirty
attribute [local irreducible] M N w A B E Y f

variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 30) {r : ℕ} (p : Fin (r+1) → ℂ[X])
    (hp : action p (rootSeries ζ) = 0)
include hζ hp

/-- All 36 reciprocal roots are forced, for all orders, over the complex numbers. -/
theorem leading (v : ℂ) (hv : aeval v f = 0) :
    (p (Fin.last r)).eval v⁻¹ = 0 :=
  leading_from_connection raw hζ p hp v hv

/-- In particular this covers the original quartic and a further nonreal pair. -/
theorem quartic_and_quadratic {v : ℂ} (hv : criticalValue v = 0 ∨ v^2-v+7 = 0) :
    (p (Fin.last r)).eval v⁻¹ = 0 :=
  leading hζ p hp v (f_at_root hv)

/-- Every nonzero annihilator in actual order has leading degree at least 36. -/
theorem leading_degree (hne : p (Fin.last r) ≠ 0) : 36 ≤ (p (Fin.last r)).natDegree :=
  degree_bound _ (leading hζ p hp) hne

/-- Negative answer to Cornelissen, Hokken and Ringeling §10(vii). -/
theorem no_real_only_operator :
    ∃ z : ℂ, z.im ≠ 0 ∧ (p (Fin.last r)).eval z = 0 ∧ (p (Fin.last r)).eval (star z) = 0 :=
  nonreal_pair _ (leading hζ p hp)

end C30

namespace C30
open Polynomial Cyclovariety.AnnihilatorDescent

/-- With the usual complex primitive root fixed, there is no nonzero
scalar polynomial operator whose finite singular points are all real. -/
theorem conductor_thirty :
    ¬ ∃ (r : ℕ) (p : Fin (r+1) → ℂ[X]),
      p (Fin.last r) ≠ 0 ∧
      action p (rootSeries (Complex.exp (2 * Real.pi * Complex.I / (↑(30:ℕ) : ℂ)))) = 0 ∧
      ∀ z : ℂ, (p (Fin.last r)).eval z = 0 → z.im = 0 := by
  rintro ⟨r,p,_,h,all_real⟩
  obtain ⟨z,hz,hp,_⟩ := no_real_only_operator (Complex.isPrimitiveRoot_exp 30 (by decide)) p h
  exact hz (all_real z hp)

end C30
