import CertSpan
import Krylov

noncomputable section
namespace C30
open Finset Matrix Polynomial Pk
set_option maxHeartbeats 1000000

namespace Pk

/-- Evaluate after clearing 640^36. The 36 Krylov rows and four additional
left eigenvectors give a complete basis, with an explicit inverse. -/
def value : ZM 40 40 := ∑ d : Fin 37, g d.val • (H ^ d.val)

theorem value_first (j : I) : value 0 j = 0 := by
  have h : (gg * TK) 0 j = 0 := congrArg (fun X => X 0 j) (of_prod gg_checked)
  simpa only [value, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_apply,
    gg, of_apply, krylov_iterate] using h

theorem value_krylov (i : Fin 36) (j : I) : (T0 * value) i j = 0 := by
  have hm : H ^ i.val * value = value * H ^ i.val := by
    unfold value
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← pow_add, ← pow_add, add_comm]
  have hk : (T0 * value) i j = (H ^ i.val * value) 0 j := by
    simp only [mul_apply, T0, of_apply, krylov_iterate, Fin.val_castSucc]
  rw [hk, hm, mul_apply]
  simp [value_first]

theorem eigenpow (i : Fin 4) (d : ℕ) (j : I) :
    (Extra * H ^ d) i j = mu i ^ d * Extra i j := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← Matrix.mul_assoc, mul_apply]
    simp_rw [ih, mul_assoc]
    rw [← Finset.mul_sum, ← Matrix.mul_apply, of_prod extra_checked,
      of_apply, pow_succ, mul_assoc]

theorem value_extra (i : Fin 4) (j : I) : (Extra * value) i j = 0 := by
  have hm : (gg * mup) 0 i = 0 := congrArg (fun X => X 0 i) (of_prod mu_checked)
  simp only [mul_apply, gg, mup, of_apply] at hm
  rw [value, Matrix.mul_sum, Matrix.sum_apply]
  simp_rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, eigenpow, ← mul_assoc]
  rw [← Finset.sum_mul, hm, zero_mul]

theorem value_zero : value = 0 := by
  have hs : S * value = 0 := by
    ext i j
    by_cases hi : i.val < 36
    · simpa only [mul_apply, S, of_apply, dite_eq_left hi, Matrix.zero_apply] using
        value_krylov ⟨i.val,hi⟩ j
    · simpa only [mul_apply, S, of_apply, dite_eq_right hi, Matrix.zero_apply] using
        value_extra (Fin.ofNat 4 (i.val-36)) j
  have hd : Pk.diag 40 sd = sd • (1 : ZM 40 40) := by
    ext i j
    by_cases hij : i = j <;> simp [Pk.diag, one_apply, hij]
  have hc : sd • value = 0 := by
    calc
      _ = Pk.diag 40 sd * value := by rw [hd, smul_mul_assoc, one_mul]
      _ = 0 := by rw [← of_prod span_checked, Matrix.mul_assoc, hs, Matrix.mul_zero]
  exact (smul_eq_zero.mp hc).resolve_left (show sd ≠ 0 by decide +kernel)

theorem eval_rescale (d : ℕ) (hd : d < 37) :
    Q (g d • (H ^ d)) =
      (640:ℚ)^36 • (aeval A (Polynomial.C (coeffs d : ℚ) * Polynomial.X ^ d)) := by
  rw [map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  have ht : Q (g d • (H ^ d)) = (g d : ℚ) • Q (H ^ d) := by
    ext i j
    simp [Q]
  rw [ht, Q_pow, Q_H, smul_pow, smul_smul, smul_smul]
  congr 1
  simp only [g, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (show d ≤ 36 by omega)]

end Pk

theorem aeval_A : aeval A f = 0 := by
  have h : (640:ℚ)^36 • aeval A f = 0 := by
    rw [f_eq, map_sum, Finset.smul_sum]
    calc
      _ = ∑ d ∈ range 37, Q (g d • (H ^ d)) :=
        sum_congr rfl fun d hd => (eval_rescale d (mem_range.mp hd)).symm
      _ = Q (∑ d ∈ range 37, g d • (H ^ d)) := by
        ext i j
        simp only [Q, Matrix.sum_apply, Matrix.of_apply, Int.cast_sum]
      _ = 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        change Q value = 0
        rw [value_zero, Q_zero]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

end C30
