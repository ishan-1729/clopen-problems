import Move30
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination

/-! The degree-eight power coordinates detect every integral relation
among thirtieth roots of unity. -/
namespace C30.Root
noncomputable section
open Finset Polynomial

variable {ζ : ℂ}

theorem phi (hζ : IsPrimitiveRoot ζ 30) :
    ζ^8 + ζ^7 - ζ^5 - ζ^4 - ζ^3 + ζ + 1 = 0 := by
  have h15 : ζ^15 + 1 = 0 := by
    have h : (ζ^15 - 1) * (ζ^15 + 1) = 0 := by
      linear_combination hζ.pow_eq_one
    exact (mul_eq_zero.mp h).resolve_left
      (sub_ne_zero.mpr (fun e => (show ¬30 ∣ 15 by decide) ((hζ.pow_eq_one_iff_dvd 15).mp e)))
  have hne (n : ℕ) (hn : ¬30 ∣ n*2) : ζ^n + 1 ≠ 0 := by
    intro h
    apply hn
    apply (hζ.pow_eq_one_iff_dvd _).mp
    rw [pow_mul,eq_neg_of_add_eq_zero_left h]
    norm_num
  apply (mul_eq_zero.mp (show (ζ^3+1)*(ζ^5+1) *
      (ζ^8 + ζ^7 - ζ^5 - ζ^4 - ζ^3 + ζ + 1) = 0 by
      linear_combination (ζ + 1)*h15)).resolve_left
  exact mul_ne_zero (hne 3 (by decide)) (hne 5 (by decide))

def value (x : Eight) (z : ℂ) : ℂ := ∑ i : Fin 8, (x i : ℂ) * z ^ i.val

private theorem value_eight (x : Eight) (z : ℂ) : value x z =
    (x 0 : ℂ) * z^0 + (x 1 * z^1 + (x 2 * z^2 + (x 3 * z^3 +
      (x 4 * z^4 + (x 5 * z^5 + (x 6 * z^6 + x 7 * z^7)))))) := by
  simp only [value,Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
  rfl

private theorem value_carry (x : Eight) (hζ : IsPrimitiveRoot ζ 30) :
    value (carry x) ζ = value x ζ * ζ := by
  rw [value_eight,value_eight]
  simp [carry]
  linear_combination -(x 7 : ℂ) * phi hζ

theorem value_digit (hζ : IsPrimitiveRoot ζ 30) (n : ℕ) :
    value (digit n) ζ = ζ^n := by
  induction n with
  | zero => simp [value_eight,digit]
  | succ n ih => rw [digit,value_carry _ hζ,ih,pow_succ]

theorem independent (hζ : IsPrimitiveRoot ζ 30) (x : Eight) (hx : value x ζ = 0) :
    ∀ i, x i = 0 := by
  let p : ℚ[X] := ∑ i : Fin 8, C (x i : ℚ) * X^i.val
  have hp : aeval ζ p = 0 := by
    simpa [p,value] using hx
  have hz : p = 0 := by
    by_contra h
    have hl := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ ζ hp) h
    rw [← cyclotomic_eq_minpoly_rat hζ (by decide),natDegree_cyclotomic,
      show Nat.totient 30 = 8 by decide +kernel] at hl
    have hb : p.natDegree ≤ 7 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_X_pow]
      omega
    omega
  intro i
  have hc : p.coeff i.val = (x i : ℚ) := by
    unfold p
    rw [finsetSum_coeff]
    simp [Fin.val_inj]
  rw [hz,coeff_zero] at hc
  exact_mod_cast hc.symm

end
end C30.Root
