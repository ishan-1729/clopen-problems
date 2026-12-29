import TopDiff
import Mathlib.Tactic.FieldSimp
namespace C30
noncomputable section
open PowerSeries Finset
open scoped Polynomial

def liftE (m : ℕ) (F : ScalarSeries) : ScalarSeries := mk (fun n => coeff (n+m) F / (n.factorial : ℚ))

theorem liftE_coeff (m n : ℕ) (F : ScalarSeries) :
    coeff n (liftE m F) = coeff (n+m) F / (n.factorial : ℚ) := coeff_mk _ _

theorem liftE_deriv (m : ℕ) (F : ScalarSeries) : liftE (m+1) F = derivative (liftE m F) := by
  ext n
  rw [coeff_derivative,liftE_coeff,liftE_coeff,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,show n+(m+1) = n+1+m by omega]
  field_simp

theorem euler_coeff (n : ℕ) (F : ScalarSeries) : coeff n (X * derivative F) = n * coeff n F := by
  cases n with
  | zero => simp
  | succ n =>
    rw [←pow_one X,coeff_X_pow_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem liftE_next (m : ℕ) (F : ScalarSeries) : liftE m (derivative F) =
    X*derivative (liftE (m+1) F) + C (m+1:ℚ) * liftE (m+1) F := by
  ext n
  rw [liftE_coeff,coeff_derivative,map_add,euler_coeff,coeff_C_mul,liftE_coeff,
    Nat.cast_add,show n+(m+1) = n+m+1 by omega]
  ring

def rowPow (n : ℕ) (j : I) : ℚ := (A^n) 0 j

theorem rightA_pow (n : ℕ) : rightA (rowPow n) = rowPow (n+1) := by
  funext j
  unfold rightA rowPow
  rw [pow_succ,Matrix.mul_apply]
  exact sum_congr rfl fun i _ => mul_comm ..

theorem init_row {Y : I → ScalarSeries} : RowRep Y (Y 0) 0 (rowPow 0) := by
  refine ⟨0,fun i => Polynomial.C (rowPow 0 i),?_,fun i => ⟨by simp,by simp⟩⟩
  simp [contract,rowPow,Matrix.one_apply,apply_ite,ite_mul]

theorem shifted_row {Y : I → ScalarSeries} {F : ScalarSeries} (hr : Raw Y)
    (he : ∀ n : ℕ, coeff n F = (n.factorial : ℚ) * coeff n (Y 0))
    (i m : ℕ) : RowRep Y (liftE m (derivative^[i] F)) i (rowPow (m+2*i)) := by
  induction i generalizing m with
  | zero =>
    simp only [Function.iterate_zero_apply,mul_zero,add_zero]
    induction m with
    | zero =>
      have h : liftE 0 F = Y 0 := by
        ext n
        rw [liftE_coeff,add_zero,he]
        exact mul_div_cancel_left₀ _ (by positivity)
      rw [h]; exact init_row
    | succ m ih =>
      rw [liftE_deriv,←rightA_pow]
      exact ih.diff hr
  | succ i ih =>
    rw [Function.iterate_succ_apply',liftE_next]
    have h := ih (m+1)
    have h1 := (h.diff hr).xmul
    have h2 := (h.scale (m+1)).weaken (Nat.lt_succ_self _)
    have h3 := h1.add h2
    simp only [add_zero,rightA_pow,show m+1+2*i+1 = m+2*(i+1) by omega] at h3
    exact h3

theorem liftE_sum {α : Type*} (m : ℕ) (s : Finset α) (g : α → ScalarSeries) :
    liftE m (∑ i ∈ s, g i) = ∑ i ∈ s, liftE m (g i) := by
  ext n
  simp only [liftE_coeff,map_sum,div_eq_mul_inv,Finset.sum_mul]

theorem liftE_poly (F : ScalarSeries) (p : ℚ[X]) (b : ℕ) (hb : p.natDegree ≤ b) :
    liftE b ((p : ScalarSeries) * F) =
      ∑ j ∈ range (b+1), C (p.coeff j) * liftE (b-j) F := by
  have he : (p : ScalarSeries) = ∑ j ∈ range (b+1), C (p.coeff j) * X^j := by
    have hh := congrArg (fun q : ℚ[X] => (q : ScalarSeries))
      (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hb))
    simpa only [cast_poly_sum,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,
      Polynomial.coe_C] using hh
  rw [he,Finset.sum_mul,liftE_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  ext n
  rw [liftE_coeff,mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),
    coeff_C_mul,liftE_coeff,show n+b-j=n+(b-j) by omega]
  ring

end
end C30
