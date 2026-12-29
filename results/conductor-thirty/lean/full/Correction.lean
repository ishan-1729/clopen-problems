import CertE
import PackedProof

noncomputable section
namespace C30
open Matrix Pk

def E : Mat := (ed:ℚ)⁻¹ • Q EE

private theorem ed_ne : (ed:ℚ) ≠ 0 := by
  exact_mod_cast (show ed ≠ 0 by decide +kernel)
private theorem cd_ne : (cd:ℚ) ≠ 0 := by
  exact_mod_cast (show cd ≠ 0 by decide +kernel)

theorem tripotent : E^3 = E := by
  have h : Q EE ^ 3 = (ed:ℚ)^2 • Q EE := by
    rw [← Q_pow, pow_succ, pow_two, of_prod e2_checked, of_prod e3_checked]
    ext i j
    simp [Q]
  rw [E, smul_pow, h, smul_smul]
  congr 1
  field_simp [ed_ne]

theorem commutes : Commute A E := by
  have h : Q H * Q EE = Q EE * Q H := by
    rw [← Q_mul, ← Q_mul, of_prod he_checked, of_prod eh_checked]
  rw [Q_H, smul_mul_assoc, mul_smul_comm] at h
  have hc : A * Q EE = Q EE * A := smul_right_injective Mat (show (640:ℚ) ≠ 0 by norm_num) h
  change A * E = E * A
  rw [E, mul_smul_comm, smul_mul_assoc, hc]

private theorem diff (i j : I) :
    (ed:ℚ) * ((Q H * Q CC) i j - (Q CC * Q H) i j) =
      6 * (cd:ℚ) * (ed:ℚ) * Q J i j - 640 * (cd:ℚ) * Q EE i j := by
  rw [← Q_mul, ← Q_mul, of_prod hc_checked, of_prod ch_checked]
  have hh : ed * (HC i j - CH i j) = 6 * cd * ed * J i j - 640 * cd * EE i j :=
    eq_of_beq (of_every (of_every diff_checked i) j)
  simp only [Q, of_apply]
  exact_mod_cast hh

private theorem scalar_correction (x y z u c d : ℚ) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : d * (640*x-640*y) = 6*c*d*(640*z) - 640*c*u) :
    6*z - d⁻¹*u = c⁻¹*x - c⁻¹*y := by
  field_simp
  linarith only [h]

theorem comm_diff : ∃ T : Mat, (6:ℕ) • (B + 4 • (1 : Mat)) - E = A * T - T * A := by
  refine ⟨(cd:ℚ)⁻¹ • Q CC, ?_⟩
  rw [E, mul_smul_comm, smul_mul_assoc]
  ext i j
  have h := diff i j
  rw [Q_H, Q_J, smul_mul_assoc, mul_smul_comm] at h
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at h ⊢
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  exact scalar_correction _ _ _ _ _ _ cd_ne ed_ne h

end C30
