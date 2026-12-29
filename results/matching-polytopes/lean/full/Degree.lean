import Bound
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace LS
open Polynomial Finset

set_option exponentiation.threshold 530 in
theorem growth_degree (P : ℝ[X]) (hn : ∀ i, 0 ≤ P.coeff i)
    (he : ∀ t : ℕ, P.eval (t:ℝ) = ((K t ^ 104).trace : ℝ)) : P.natDegree ≤ 520 := by
  by_contra! hd
  have hp : P ≠ 0 := by intro h; rw [h,natDegree_zero] at hd; omega
  have hc : 0 < P.leadingCoeff :=
    lt_of_le_of_ne (hn P.natDegree) (leadingCoeff_ne_zero.mpr hp).symm
  obtain ⟨t,ht⟩ := exists_nat_gt (max (1:ℝ) (2^520/P.leadingCoeff))
  have ht1 : (1:ℝ) < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hgt := (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) ht)
  have hv : P.leadingCoeff * (t:ℝ)^P.natDegree ≤ P.eval (t:ℝ) := by
    rw [eval_eq_sum_range]
    exact single_le_sum (f:=fun i => P.coeff i*(t:ℝ)^i)
      (fun i _ => mul_nonneg (hn i) (by positivity)) (mem_range.mpr (Nat.lt_succ_self _))
  have ht' : (0:ℝ) < t := lt_trans zero_lt_one ht1
  have hlim : P.eval (t:ℝ) ≤ ((t:ℝ)+1)^520 := by
    rw [he]
    exact_mod_cast (show (K t ^ 104).trace ≤ (t+1)^520 from trace_growth t 103)
  apply (lt_irrefl (P.eval (t : ℝ)))
  calc
    _ ≤ ((t:ℝ)+1)^520 := hlim
    _ ≤ (2*(t:ℝ))^520 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = (2:ℝ)^520 * (t:ℝ)^520 := mul_pow _ _ _
    _ < (t*P.leadingCoeff) * (t:ℝ)^520 := mul_lt_mul_of_pos_right hgt (by positivity)
    _ = P.leadingCoeff * (t:ℝ)^521 := by rw [pow_succ]; ring
    _ ≤ P.leadingCoeff * (t:ℝ)^P.natDegree :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1.le hd) hc.le
    _ ≤ _ := hv

end LS
