import Slope
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace LS
open Finset Polynomial
noncomputable section

def weight (i : ℕ) := (-1 : ℤ)^(520-i) * ((520 : ℕ).choose i : ℤ)
def moment (Q : ℝ[X]) (n : ℕ) :=
  ∑ i ∈ range (n+1), (weight i : ℝ) * Q.eval (i:ℝ)

set_option maxHeartbeats 480000
set_option exponentiation.threshold 530

theorem moment_zero (Q : ℝ[X]) (h : Q.natDegree < 520) : moment Q 520 = 0 := by
  have h' := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h) (0:ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at h'
  simpa only [moment, weight,nsmul_eq_mul,mul_one,zero_add,zsmul_eq_mul,Pi.zero_apply] using h'

private theorem formula (f : List Nat) (Q : ℝ[X])
    (h : ∀ i : ℕ, i ≤ 520 →
      (((f[i]! : ℤ) - (f[0]! : ℤ) : ℤ) : ℝ) = (i:ℝ)*Q.eval (i:ℝ))
    (n : ℕ) (hn : n ≤ 520) :
    (accum f n).1 = (520:ℕ).choose n ∧ 0 < (accum f n).2.1 ∧
    ((accum f n).2.2 : ℝ) = ((accum f n).2.1 : ℝ) * (moment Q n - Q.eval 0) := by
  induction n with
  | zero =>
    have hw : weight 0 = 1 := by decide +kernel
    simp [accum,moment,hw]
  | succ n ih =>
    obtain ⟨hb,hd,hv⟩ := ih (by omega)
    have ch : (accum f n).1 * (520 - n) / (n+1) = (520:ℕ).choose (n+1) := by
      rw [hb,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]
    have hs : moment Q (n+1) =
        moment Q n + (weight (n+1) : ℝ)*Q.eval ((n+1:ℕ):ℝ) := by
      unfold moment
      rw [sum_range_succ]
    refine ⟨ch,Nat.mul_pos (by omega) hd,?_⟩
    rw [accum]
    simp only [ch,Int.cast_add,Int.cast_mul,Int.cast_natCast,h (n+1) hn,hv,hs,Nat.cast_mul]
    unfold weight
    push_cast
    ring

theorem slope_range (P : ℝ[X]) (hd : P.natDegree ≤ 520)
    (he : ∀ i : ℕ, i ≤ 520 → P.eval (i:ℝ) = (counts[i]! : ℝ)) :
    -89 < P.coeff 1 ∧ P.coeff 1 < -88 := by
  have hq : P.divX.natDegree < 520 := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    omega
  have hc : ∀ i : ℕ, i ≤ 520 →
      (((counts[i]! : ℤ) - (counts[0]! : ℤ) : ℤ) : ℝ) = (i:ℝ)*P.divX.eval (i:ℝ) := by
    intro i hi
    have h0 := he 0 (by omega)
    rw [Nat.cast_zero] at h0
    have h := congrArg (eval (i:ℝ)) (X_mul_divX_add P)
    rw [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero] at h
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,← he i hi,← h0]
    exact sub_eq_of_eq_add h.symm
  obtain ⟨_,hg,h⟩ := formula counts P.divX hc 520 le_rfl
  rw [moment_zero _ hq, zero_sub, ← coeff_zero_eq_eval_zero, coeff_divX] at h
  have key : ∀ (a : ℕ) (b : ℤ) (x : ℝ), 0 < a →
      88 * (a:ℤ) < b ∧ b < 89 * (a:ℤ) → (b:ℝ) = (a:ℝ) * (-x) →
      -89 < x ∧ x < -88 := by
    intro a b x ha hb hx
    have hp : (0:ℝ) < a := by exact_mod_cast ha
    have hl : (88:ℝ) * a < b := by exact_mod_cast hb.1
    have hu : (b:ℝ) < 89 * a := by exact_mod_cast hb.2
    constructor
    · apply lt_of_mul_lt_mul_left _ hp.le
      linarith
    · apply lt_of_mul_lt_mul_left _ hp.le
      linarith
  exact key _ _ _ hg sign_test h

end
end LS
