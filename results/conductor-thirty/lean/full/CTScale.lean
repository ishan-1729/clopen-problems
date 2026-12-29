import Mathlib.Tactic.LinearCombination
import Weight
import Walk

namespace C30
open PowerSeries Finset
noncomputable section

private theorem factor (i j : I) (k : ℕ) (hk : k ∈ range 10) (y : PS) :
    X ^ (1 + w i) * (C (N k i j) * X ^ (9 - k) * y) =
    X ^ 9 * (C (N k i j) * X ^ (1 + w i - (w j + k)) * (X ^ w j * y)) := by
  by_cases h : 1+w i < w j+k
  · simp [weight_bound i j k h]
  have e : (1+w i)+(9-k) = 9 + (1+w i-(w j+k)) + w j := by
    rw [mem_range] at hk
    omega
  have e' : (X : PS) ^ (1 + w i) * X ^ (9-k) =
      X ^ 9 * X ^ (1+w i-(w j+k)) * X ^ w j := by rw [←pow_add, ←pow_add, ←pow_add,e]
  linear_combination (C (N k i j) * y) * e'

private theorem euler (u : PS) (a : ℕ) :
    X * derivative (X ^ a * u) = C (a : ℚ) * (X ^ a * u) + X ^ (1 + a) * derivative u := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_pow,derivative_X]
  cases a with
  | zero => simp
  | succ a =>
    rw [Nat.succ_sub_one,map_natCast,pow_succ, pow_add X 1, pow_one, pow_succ]
    ring

theorem scaled_raw (Y : I → PS) (h : Raw Y) : Scaled (scaled Y) := by
  intro i
  unfold scaled
  rw [euler]
  have hm (j : I) : (M i j : PS) =
      (if i=j then C (w i : ℚ) else 0) +
        ∑ k ∈ range 10, C (N k i j) * X ^ (1+w i-(w j+k)) := by
    unfold M
    rw [←Polynomial.coeToPowerSeries.ringHom_apply, map_add,
      map_sum]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,Polynomial.coe_mul,
      Polynomial.coe_pow,Polynomial.coe_X,apply_ite (fun x : Polynomial ℚ ↦ (x:PS)),
      Polynomial.coe_zero]
  simp only [hm,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  congr 1
  apply mul_left_cancel₀ (pow_ne_zero 9 (X_ne_zero : (X:PS) ≠ 0))
  rw [mul_left_comm,h i]
  simp only [sum_mul,mul_sum]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k hk ↦ factor i j k hk _

end
end C30
