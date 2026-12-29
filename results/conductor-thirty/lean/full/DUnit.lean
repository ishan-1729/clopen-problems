import DData

/-! Inverting the derivative by an exact Bézout identity over the rationals. -/
noncomputable section
namespace C30
open Finset Polynomial

namespace Bez

def U : ℚ[X] := ∑ i ∈ range 36, C ((if i < 35 then u i else 0 : ℤ) : ℚ) * X^i
def V : ℚ[X] := ∑ i ∈ range 36, C (v i : ℚ) * X^i

private theorem shift_coeff (j : ℕ) : f.coeff j = (shift j : ℚ) := by
  by_cases hj : j < 37 <;> simp [f_coeff, shift, hj]

private theorem total_sum (n k : ℕ) :
    (∑ i ∈ range k, term n i) = total n k := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [sum_range_succ, ih, total]

private theorem total_all (n : ℕ) : total n 36 = if n = 0 then d else 0 := by
  by_cases h : n < 71
  · exact correct ⟨n,h⟩
  rw [ite_eq_right (by omega), ← total_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  have ht : ¬n-i+1 < 37 := by omega
  by_cases h35 : i < 35
  · have hs : ¬n-i < 37 := by omega
    simp [term,shift,ht,hs]
  · simp [term,h35,shift,ht]

theorem bezout : U * f + V * derivative f = C (d : ℚ) := by
  ext n
  rw [coeff_add, U, V, sum_mul, sum_mul, finsetSum_coeff, finsetSum_coeff,
    ← Finset.sum_add_distrib, coeff_C]
  trans (↑(∑ i ∈ range 36, term n i) : ℚ)
  · rw [Int.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [mul_assoc, mul_assoc (C (v i : ℚ)), coeff_C_mul, coeff_C_mul,
      coeff_X_pow_mul', coeff_X_pow_mul', coeff_derivative, shift_coeff, shift_coeff]
    by_cases h : i ≤ n <;> by_cases h' : i < 35 <;> simp [term,h,h']
  · rw [total_sum,total_all]
    split <;> simp_all

end Bez

theorem derivative_unit (h : aeval A f = 0) : IsUnit (aeval A (derivative f)) := by
  let g : ℚ[X] := C ((Bez.d : ℚ)⁻¹) * Bez.V
  have hv : aeval A g * aeval A (derivative f) = 1 := by
    have hc := congrArg (aeval A) Bez.bezout
    rw [map_add, map_mul, h, mul_zero, zero_add, map_mul] at hc
    have hd : (Bez.d : ℚ) ≠ 0 := by exact_mod_cast Bez.d_ne
    unfold g
    rw [map_mul, mul_assoc, hc, ← map_mul, ← map_mul, inv_mul_cancel₀ hd, map_one, map_one]
  have hv' : aeval A (derivative f) * aeval A g = 1 := by
    rw [← map_mul, mul_comm (derivative f), map_mul, hv]
  exact ⟨⟨_, _, hv', hv⟩,rfl⟩

end C30
