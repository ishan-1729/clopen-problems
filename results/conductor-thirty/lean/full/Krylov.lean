import CertT
import PackedProof

noncomputable section
namespace C30
open Matrix Pk

theorem krylov_iterate (i : Fin 37) (j : I) : TK i j = (H ^ i.val) 0 j := by
  induction i using Fin.induction generalizing j with
  | zero =>
    have hj := eq_of_beq (of_every start_checked j)
    simpa [one_apply, eq_comm] using hj
  | succ i ih =>
    have ht : TK i.succ j = (T0 * H) i j :=
      congrArg (fun P => P i j) (of_prod t1_checked).symm
    rw [ht, Fin.val_succ, pow_succ, mul_apply, mul_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun z => z * H k j) (ih k)

private theorem krylov_row (i : Fin 36) (j : I) :
    Q T0 i j = (640:ℚ)^i.val * (A ^ i.val) 0 j := by
  change (TK i.castSucc j : ℚ) = _
  rw [krylov_iterate, Fin.val_castSucc]
  change Q (H ^ i.val) 0 j = _
  rw [Q_pow, Q_H, smul_pow, Matrix.smul_apply, smul_eq_mul]

theorem krylov : ∃ K : Matrix I (Fin 36) ℚ,
    (Matrix.of (fun (j : Fin 36) (i : I) => (A ^ (j.val : ℕ)) 0 i)) * K = 1 := by
  have hv : Q T0 * Q VK = (vd:ℚ) • (1 : Matrix (Fin 36) (Fin 36) ℚ) := by
    rw [← Q_mul, of_prod vk_checked, Q_diag]
  have hd : (vd:ℚ) ≠ 0 := by exact_mod_cast (show vd ≠ 0 by decide +kernel)
  refine ⟨Matrix.of (fun i j => Q VK i j * ((640:ℚ)^j.val / vd)), ?_⟩
  ext i j
  apply mul_left_cancel₀ (show (640:ℚ)^i.val ≠ 0 by positivity)
  rw [mul_apply, Finset.mul_sum]
  calc
    _ = (Q T0 * Q VK) i j * ((640:ℚ)^j.val / vd) := by
      rw [mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [krylov_row, of_apply, of_apply]
      ring
    _ = _ := by
      rw [hv, Matrix.smul_apply, smul_eq_mul, one_apply]
      split_ifs with hij
      · subst j
        field_simp
      · ring

end C30
