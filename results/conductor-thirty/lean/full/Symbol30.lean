import Krylov30
import TopAction

/-! Evaluating the leading polynomial at the matrix and at a reciprocal point. -/
noncomputable section
namespace C30
open Finset Polynomial

def symbolPoly (p : ℚ[X]) (b r : ℕ) : ℚ[X] :=
  ∑ k ∈ range (b+1), C (p.coeff k) * X^(b-k+2*r)

theorem symbol_first (p : ℚ[X]) (b r : ℕ) (j : I) :
    aeval A (symbolPoly p b r) 0 j = symbolRow p b r j := by
  rw [symbolPoly,symbolRow,map_sum,Matrix.sum_apply]
  refine sum_congr rfl ?_
  intro k _
  rw [map_mul,aeval_C,map_pow,aeval_X,Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul,one_mul,Matrix.smul_apply,smul_eq_mul]
  rfl

theorem symbol_reciprocal {K : Type*} [Field K] [Algebra ℚ K] (p : ℚ[X]) (b r : ℕ) (hb : p.natDegree ≤ b)
    (v : K) (hv : v ≠ 0) :
    aeval v (symbolPoly p b r) = v^(b+2*r) * aeval v⁻¹ p := by
  rw [symbolPoly,map_sum,aeval_eq_sum_range' (Nat.lt_succ_of_le hb),Finset.mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  have h := mem_range.mp hk
  have hc : b+2*r = (b-k+2*r)+k := by omega
  rw [map_mul,aeval_C,map_pow,aeval_X,Algebra.smul_def,inv_pow,hc,pow_add]
  have hv' := pow_ne_zero k hv
  field_simp
  simp only [pow_add,mul_assoc]

end C30
