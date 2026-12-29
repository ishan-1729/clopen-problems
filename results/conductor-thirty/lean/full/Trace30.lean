import Frechet
open Polynomial Finset Matrix
namespace C30
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {T : Matrix ι ι ℚ} {A : Matrix κ κ ℚ} {L : Matrix ι κ ℚ}

lemma transPow (h : T * L = L * A) (k : ℕ) : T^k * L = L * A^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]

lemma transEval (h : T * L = L * A) (f : ℚ[X]) : aeval T f * L = L * aeval A f := by
  simp only [aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, transPow h]

lemma transD (h : T * L = L * A) (f : ℚ[X]) (X : Matrix κ κ ℚ) :
    df f T A (L * X) = L * df f A A X := by
  simp only [df, Matrix.mul_sum, Matrix.mul_smul]
  refine sum_congr rfl fun k _ => congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [← Matrix.mul_assoc, transPow h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

lemma transR (h : T * L = L * A) (f : ℚ[X]) (Z : Matrix ι ι ℚ) :
    df f T A (Z * L) = df f T T Z * L := by
  simp only [df, Matrix.sum_mul, Matrix.smul_mul]
  refine sum_congr rfl fun k _ => congrArg _ (sum_congr rfl fun j _ => ?_)
  simp only [Matrix.mul_assoc, transPow h]

lemma diffD (f : ℚ[X]) (T : Matrix ι ι ℚ) (A : Matrix κ κ ℚ) (H : Matrix ι κ ℚ) :
    df f T A (T * H - H * A) = aeval T f * H - H * aeval A f := by
  simp only [df, aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, ← sum_sub_distrib, ← smul_sub]
  refine sum_congr rfl fun k _ => congrArg _ ?_
  have hh := sum_range_sub (fun j ↦ T ^ j * H * A ^ (k-j)) k
  simp only [tsub_self,pow_zero,Matrix.mul_one,Matrix.one_mul,tsub_zero] at hh
  rw [← hh]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [Matrix.mul_sub, Matrix.sub_mul, pow_succ, show k-(j+1)=k-1-j by omega,
    show k-j=k-1-j+1 by omega, pow_succ' A]
  simp only [Matrix.mul_assoc]

open LinearMap in
lemma idtr (P : Matrix ι ι ℚ) (h : P * P = P) : 0 ≤ trace P := by
  have e : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = _
    rw [← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, e.isProj_range.trace]
  positivity

lemma tr3 (S : Matrix ι ι ℚ) (h : S^3 = S) :
    -(Fintype.card ι : ℚ) ≤ trace S := by
  have h4 : S^4 = S^2 := by rw [show 4=3+1 by rfl, pow_succ, h, pow_two]
  have a := idtr (1 - S^2) (by rw [sub_mul, mul_sub, mul_sub, ← pow_add, h4]; simp)
  have b := idtr ((1/2 : ℚ) • (S^2+S)) (by
    rw [Matrix.smul_mul,Matrix.mul_smul]
    have eq : (S^2 + S) * (S^2 + S) = (2:ℚ) • (S^2+S) := by
      rw [add_mul, mul_add, mul_add, ← pow_add, h4, ← pow_succ, ← pow_succ', h, ← pow_two, two_smul]
      abel
    rw [eq, smul_smul, smul_smul, show (1/2 : ℚ) * (1/2) * 2 = 1/2 by norm_num])
  rw [trace_sub,trace_one] at a
  rw [trace_smul,trace_add,smul_eq_mul] at b
  linarith


lemma derivativeSum (f : ℚ[X]) (T : Matrix ι ι ℚ) : aeval T (derivative f) =
      ∑ k ∈ range (f.natDegree+1), (f.coeff k * (k:ℚ)) • T^(k-1) := by
  conv => lhs; rw [as_sum_range_C_mul_X_pow f]
  simp only [map_sum, derivative_C_mul_X_pow, map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def]

lemma traceD (f : ℚ[X]) (Z U : Matrix ι ι ℚ) (h : T * U = U * T) :
    trace (df f T T Z * U) = trace (Z * U * aeval T (derivative f)) := by
  rw [derivativeSum]
  simp only [df,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul]
  refine sum_congr rfl fun k _ => ?_
  have e : ∀ j ∈ range k, trace (T ^ j * Z * T ^ (k-1-j) * U) =
      trace (Z * U * T^(k-1)) := by
    intro j hj
    rw [Matrix.mul_assoc, transPow h, Matrix.mul_assoc, trace_mul_comm (T^j),
      Matrix.mul_assoc, Matrix.mul_assoc, ← pow_add, show k-1-j+j=k-1 by have := mem_range.mp hj; omega,
      Matrix.mul_assoc]
  rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc]

lemma addD (f : ℚ[X]) (T : Matrix ι ι ℚ) (A : Matrix κ κ ℚ) (X H : Matrix ι κ ℚ) :
    df f T A (X + H) = df f T A X + df f T A H := by
  simp only [df, Matrix.mul_add, Matrix.add_mul, sum_add_distrib, smul_add]

lemma innerD (f : ℚ[X]) (X E : Matrix κ κ ℚ) (hf : aeval A f = 0)
    (hc : Commute A E) (hm : ∃ H, (6:ℕ) • X - E = A * H - H * A) :
    (6:ℕ) • df f A A X = E * aeval A (derivative f) := by
  obtain ⟨H,h⟩ := hm
  have eq : (6:ℕ) • df f A A X = df f A A ((6:ℕ) • X) := by
    simp only [df, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_comm (6:ℕ) (_:ℚ)]
  rw [eq, sub_eq_iff_eq_add.mp h, addD, diffD, hf, Matrix.zero_mul, Matrix.mul_zero, sub_zero, zero_add,
    derivativeSum, Matrix.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have step : ∀ j ∈ range k, A^j * E * A^(k-1-j) = E * A^(k-1) := by
    intro j hj
    rw [transPow (show A * E = E * A from hc), Matrix.mul_assoc, ← pow_add,
      show j+(k-1-j)=k-1 by have := mem_range.mp hj; omega]
  rw [sum_congr rfl step, sum_const, card_range, Matrix.mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]

set_option maxHeartbeats 800000 in
theorem obstruction (f : ℚ[X]) (X E : Matrix κ κ ℚ)
    (hf : aeval A f = 0) (hu : IsUnit (aeval A (derivative f)))
    (hd : (6:ℕ) • df f A A X = E * aeval A (derivative f)) (he : E^3=E)
    (R : Matrix κ ι ℚ) (hl : L * R = 1) (H : Matrix ι κ ℚ) (Z : Matrix ι ι ℚ)
    (ht : T * L = L * A) (hx : L * X = Z * L + (T * H - H * A)) :
    -(Fintype.card ι : ℚ) ≤ 6 * trace Z := by
  have cancel {a b : Matrix ι ι ℚ} (h : a * L = b * L) : a=b := by
    simpa only [Matrix.mul_assoc, hl, Matrix.mul_one] using congrArg (· * R) h
  have ft : aeval T f = 0 := cancel (by rw [transEval ht, hf, Matrix.mul_zero, Matrix.zero_mul])
  have g := transEval ht (derivative f)
  let D := aeval A (derivative f)
  let U := L * D⁻¹ * R
  have unit : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have u : aeval T (derivative f) * U = 1 := by
    unfold U
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, g, Matrix.mul_assoc L _ D⁻¹,
      Matrix.mul_nonsing_inv _ unit, Matrix.mul_one, hl]
  have v := mul_eq_one_comm.mp u
  have tu : T * U = U * T := by
    have co : T * aeval T (derivative f) = aeval T (derivative f) * T :=
      (transEval (show T * T = T * T from rfl) (derivative f)).symm
    calc
      _ = U * aeval T (derivative f) * T * U := by rw [v, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc U, ← co, ← Matrix.mul_assoc U, Matrix.mul_assoc, u, Matrix.mul_one]
  let S := (6:ℕ) • (df f T T Z * U)
  have sl : S * L = L * E := by
    have ea : L * E * D = (6:ℕ) • (df f T T Z * L) := by
      rw [Matrix.mul_assoc]
      unfold D
      rw [← hd, Matrix.mul_smul, ← transD ht, hx, addD, diffD, ft, hf,
        Matrix.zero_mul, Matrix.mul_zero, sub_zero, add_zero, transR ht]
    have hl' : U * L * D = L := by
      unfold D
      rw [Matrix.mul_assoc, ← g, ← Matrix.mul_assoc, v, Matrix.one_mul]
    have eq : S * L * D = L * E * D := by
      unfold S
      rw [ea, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U L D, hl']
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ unit, Matrix.mul_one] using congrArg (· * D⁻¹) eq
  have cube : S ^ 3 = S := cancel (by rw [transPow sl, he, sl])
  have tr := tr3 S cube
  unfold S at tr
  rw [trace_smul, traceD f Z U tu, Matrix.mul_assoc, v, Matrix.mul_one, nsmul_eq_mul] at tr
  norm_num at tr
  exact tr

end
end C30
