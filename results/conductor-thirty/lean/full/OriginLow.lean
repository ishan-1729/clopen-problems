import OriginBridge
import RankLow
import Uniq

/-! Exact orthogonality at the origin. An integral right inverse up to the
factor pd supplies a dual functional for every allowed row and shift. -/
noncomputable section
namespace C30.Pk
open Finset Matrix

abbrev Slots : Prop := ∀ i d, d + w i ≤ 4 →
  src (slot i d) = i ∧ off (slot i d) = d

theorem slot_unique (hv : Slots) (i j : I) (d e : ℕ) (hi : d + w i ≤ 4) (hj : e + w j ≤ 4) :
    slot j e = slot i d ↔ j = i ∧ e = d := by
  constructor
  · intro h
    have h₁ := hv i d hi
    have h₂ := hv j e hj
    rw [h] at h₂
    exact ⟨h₂.1.symm.trans h₁.1,h₂.2.symm.trans h₁.2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem shifted_basis (hv : Slots) (U : I → PowerSeries ℚ)
    (hU : ∀ i (n : Fin 50), Q F i n = (n.val.factorial:ℚ) * PowerSeries.coeff n.val (U i))
    (j : I) (e : ℕ) (hj : e + w j ≤ 4) (n : Fin 50) :
    Q basis (slot j e) n =
      (n.val.factorial : ℚ) * PowerSeries.coeff n.val (PowerSeries.X ^ e * U j) := by
  change (shift (src (slot j e)) (off (slot j e)) n : ℚ) = _
  rw [(hv j e hj).1, (hv j e hj).2, PowerSeries.coeff_X_pow_mul', shift]
  split
  · rename_i he
    rw [Int.cast_mul, Int.cast_natCast]
    let l : Fin 50 := ⟨n.val-e,lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩
    change (n.val.descFactorial e:ℚ) * Q F j l = _
    rw [hU, ← mul_assoc, ← Nat.cast_mul]
    dsimp [l]
    rw [Nat.mul_comm, Nat.factorial_mul_descFactorial he]
  · simp

theorem dual_low (hv : Slots) (hp : basis * Pinv = diag 50 pd) (U : I → PowerSeries ℚ)
    (hU : ∀ i (n : Fin 50), Q F i n = (n.val.factorial:ℚ) * PowerSeries.coeff n.val (U i)) :
    Low U := by
  have hd : (pd:ℚ) ≠ 0 := by exact_mod_cast (show pd ≠ 0 by decide +kernel)
  have hq : Q basis * Q Pinv = (pd:ℚ) • (1 : Matrix (Fin 50) (Fin 50) ℚ) := by
    rw [← Q_mul, hp, Q_diag]
  apply low_of_dual
  intro i d hi
  refine ⟨fun n => Q Pinv n (slot i d) / (pd:ℚ), ?_⟩
  intro j e hj
  simp_rw [← shifted_basis hv U hU j e hj, div_eq_mul_inv, ← mul_assoc]
  rw [← Finset.sum_mul, ← Matrix.mul_apply, hq, Matrix.smul_apply,
    smul_eq_mul, one_apply]
  simp only [slot_unique hv i j d e hi hj]
  split <;> simp [hd]

end C30.Pk
