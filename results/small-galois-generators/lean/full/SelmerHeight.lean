import GenBound
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Amoroso

/-- The logarithmic width bound in (7) at every actual complex Selmer
root. In the lower bound the tangent inequality for log avoids rpow. -/
theorem selmer_width {n : ℕ} (hn : 3 ≤ n) {z : ℂ} (h : z^n = z+1) :
    |Real.log ‖z‖| ≤ Real.log ((n:ℝ)+1) / n := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have hz : z ≠ 0 := by
    rintro rfl
    simp [zero_pow (by omega : n ≠ 0)] at h
  have r := norm_pos_iff.mpr hz
  have E : ‖z‖ ^ n = ‖z+1‖ := by rw [← norm_pow,h]
  have upper : ‖z‖ ^ n ≤ ‖z‖+1 := by
    rw [E]; simpa using norm_add_le z 1
  have lower : 1 ≤ ‖z‖ ^ n + ‖z‖ := by
    rw [E]; simpa using norm_sub_le (z+1) z
  have aux : (n:ℝ) * |Real.log ‖z‖| = |Real.log (‖z‖ ^ n)| := by rw [Real.log_pow,abs_mul,abs_of_pos pos]
  rw [le_div_iff₀ pos, mul_comm, aux, abs_le]
  constructor
  · by_cases hp : 1 ≤ ((n:ℝ)+1) * ‖z‖ ^ n
    · have t := Real.log_nonneg hp
      rw [Real.log_mul (by positivity) (by positivity)] at t
      linarith
    push Not at hp
    have small : (n:ℝ) * (1-‖z‖) ≤ ‖z‖ := by nlinarith
    have t := Real.log_le_sub_one_of_pos (inv_pos.mpr r)
    rw [Real.log_inv] at t
    have tb : (n:ℝ) * (‖z‖⁻¹ - 1) ≤ 1 := by
      rw [mul_sub,← div_eq_mul_inv,mul_one]
      exact sub_le_iff_le_add.mpr ((div_le_iff₀ r).mpr (by linarith))
    have u := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ (n:ℝ)+1 from
      Real.exp_one_lt_three.le.trans (by linarith))
    rw [Real.log_exp] at u
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left t pos.le]
  apply Real.log_le_log (by positivity)
  by_cases hh : ‖z‖ ≤ 1
  · linarith
  have hr : ‖z‖^2 ≤ ‖z‖^n := pow_le_pow_right₀ (le_of_not_ge hh) (by omega)
  have : ‖z‖ ≤ 2 := by nlinarith
  linarith

variable {I : Type*} [Fintype I]
open Polynomial Finset

theorem selmer_nonzero {n : ℕ} (hn : 16 ≤ n) {z : ℂ} (h : z^n = z+1) : z ≠ 0 := by
  rintro rfl
  simp [zero_pow (by omega : n ≠ 0)] at h

/-- For a complete enumeration of distinct roots, comparison of constant
terms in the monic factorization fixes the product of the norms. -/
theorem selmer_center (n : ℕ) (hn : 16 ≤ n) (hc : Fintype.card I = n)
    (x : I → ℂ) (hx : ∀ i, x i ^ n = x i + 1) (hi : Function.Injective x) :
    ∑ i, Real.log ‖x i‖ = 0 := by
  classical
  have hd : degree ((X : ℂ[X]) + C 1) < degree ((X : ℂ[X])^n) := by
    rw [degree_X_add_C,degree_X_pow]
    exact_mod_cast (show 1 < n by omega)
  have hpoly : (X : ℂ[X])^n - (X+C 1) = ∏ i, (X-C (x i)) := by
    apply eq_of_degree_le_of_eval_index_eq univ hi.injOn
    · rw [degree_sub_eq_left_of_degree_lt hd,degree_X_pow,card_univ,hc]
    · rw [degree_sub_eq_left_of_degree_lt hd,degree_X_pow,degree_prod]
      simp [degree_X_sub_C,hc]
    · rw [leadingCoeff_sub_of_degree_lt hd,leadingCoeff_X_pow,
        (monic_prod_X_sub_C x univ).leadingCoeff]
    · intro i _
      rw [eval_sub,eval_pow,eval_X,eval_add,eval_X,eval_C,hx,sub_self,eval_prod]
      exact (prod_eq_zero (mem_univ i) (by simp)).symm
  have h := congrArg (Polynomial.eval (0 : ℂ)) hpoly
  have hp : ∏ i, ‖x i‖ = 1 := by
    have hh := congrArg (fun z : ℂ => ‖z‖) h
    simpa [eval_prod,zero_pow (by omega : n ≠ 0),norm_prod] using hh.symm
  rw [←Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (selmer_nonzero hn (hx i))),
    hp,Real.log_one]

theorem selmer_gen_bound [DecidableEq I] (n q : ℕ) (hn : 16 ≤ n) (hc : Fintype.card I = n)
    (hq : q^4 ≤ 16*n) (a : Fin 4 → I → ℕ) (ha : ∀ i j, a i j < q)
    (x : I → ℂ) (hx : ∀ i, x i ^ n = x i + 1) (hi : Function.Injective x) :
    (∑ p : Equiv.Perm I, Real.log (max 1 ‖gen a (x ∘ p)‖)) ≤
      500 * (Fintype.card (Equiv.Perm I) : ℝ) :=
  gen_bound n q hn hc hq a ha x (fun i => selmer_nonzero hn (hx i))
    (selmer_center n hn hc x hx hi) (fun i => selmer_width (by omega) (hx i))

#print axioms selmer_gen_bound
end Amoroso
