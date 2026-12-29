import OriginData
import PackedProof

noncomputable section
set_option exponentiation.threshold 1024
namespace C30.Pk
open Finset Matrix

abbrev WeightBound : Prop := ∀ i j : I, ∀ k : ℕ, 1 + w i < w j + k → N k i j = 0

theorem om_entry (hw : ∀ i, w i ≤ 8) (hb : WeightBound) (d : ℕ) (i j : I) :
    (om d i j : ℚ) = 640 * Mcoef d i j := by
  have hi := hw i
  have hs : (∑ k ∈ range 10, if d = 1 + w i - (w j + k) then N k i j else 0) =
      if w j + d ≤ 1 + w i then N (1 + w i - (w j + d)) i j else 0 := by
    by_cases h : w j + d ≤ 1 + w i
    · rw [ite_eq_left h, sum_eq_single (1 + w i - (w j + d)), ite_eq_left (by omega)]
      · intro k _ hk
        split
        · exact hb i j k (by omega)
        · rfl
      · simp only [mem_range]
        intro h'
        omega
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro k _
      split
      · exact hb i j k (by omega)
      · rfl
  simp only [om, Mcoef, M, Matrix.of_apply, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hs, Int.cast_add]
  rw [mul_add]
  congr 1
  · by_cases hij : i = j <;> by_cases hd : d = 0 <;>
      simp [hij, hd]
  · split <;> simp [N]
    ring

theorem om_matrix (hw : ∀ i, w i ≤ 8) (hb : WeightBound) (d : ℕ) :
    Q (om d) = (640:ℚ) • Mcoef d := by
  ext i j
  exact om_entry hw hb d i j

theorem pow_bound {n : ℕ} (X : ZM n n) {a : ℤ} (ha : 0 ≤ a)
    (hx : ∀ i j, |X i j| ≤ a) (d : ℕ) (i j : Fin n) :
    |(X ^ d) i j| ≤ (n * a)^d := by
  induction d generalizing i j with
  | zero =>
    by_cases h : i = j <;> simp [one_apply, h]
  | succ d ih =>
    rw [pow_succ', pow_succ' (n * a)]
    exact abs_mul_bound ha hx ih i j

theorem nil_of_checked (hw : ∀ i, w i ≤ 8) (hb : WeightBound)
    (ho : bounded (om 0) (2^24) = true)
    (hn : every (fun i => vecpow (om 0) (2^280) 9 i == 0) = true) :
    Mcoef 0 ^ 9 = 0 := by
  have hx : om 0 ^ 9 = 0 := by
    apply matrix_zero (R:=(2:ℤ)^280)
    · intro i j
      apply lt_of_le_of_lt (pow_bound (om 0) (show (0:ℤ) ≤ 2^24 by norm_num)
        (of_bounded ho) 9 i j)
      norm_num
    · funext i
      rw [← vecpow_eq]
      exact eq_of_beq (of_every hn i)
  have hq : (640:ℚ)^9 • Mcoef 0 ^ 9 = 0 := by
    rw [← smul_pow, ← om_matrix hw hb, ← Q_pow, hx, Q_zero]
  exact (smul_eq_zero.mp hq).resolve_left (by norm_num)

theorem slope_eq (hw : ∀ i, w i ≤ 8) (hb : WeightBound) (hs : flat * shifts = slope)
    (i : I) (n : Fin 50) :
    (n.val : ℚ) * Q F i n = ∑ d : Fin 10, ∑ j : I, Mcoef d.val i j *
      (if d.val ≤ n.val then (n.val.descFactorial d.val:ℚ) *
        Q F j ⟨n.val-d.val,lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ else 0) := by
  have h : (Q flat * Q shifts) i n = Q slope i n := by rw [← Q_mul, hs]
  rw [mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type] at h
  apply mul_left_cancel₀ (show (640:ℚ) ≠ 0 by norm_num)
  calc
    _ = Q slope i n := by simp [Q, slope, mul_assoc]
    _ = _ := by
      rw [← h, Finset.mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [Q, flat, shifts, Matrix.of_apply, Equiv.symm_apply_apply, om_entry hw hb,
        shift, Int.cast_ite, Int.cast_mul, Int.cast_natCast, Int.cast_zero, mul_assoc]

end C30.Pk
