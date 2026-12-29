import Polynomial30
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Recover the exact scalar obstruction from the first row of each power. -/
noncomputable section
namespace C30
open Finset Polynomial Matrix

theorem krylov_dvd (hA : aeval A f = 0)
    (hk : ∃ K : Matrix I (Fin 36) ℚ,
      (Matrix.of fun (j : Fin 36) (i : I) => (A ^ j.val) 0 i) * K = 1)
    (p : ℚ[X]) (hp : ∀ j : I, aeval A p 0 j = 0) : f ∣ p := by
  let q := p % f
  have hdeg : q.natDegree < 36 := by
    rw [← f_deg]
    exact Polynomial.natDegree_mod_lt p (by rw [f_deg]; decide)
  have he : aeval A q = aeval A p := by
    have hh := congrArg (aeval A) (EuclideanDomain.mod_add_div p f)
    rw [map_add,map_mul,hA,zero_mul,add_zero] at hh
    exact hh
  obtain ⟨K,hK⟩ := hk
  let R : Matrix (Fin 36) I ℚ := Matrix.of fun j i => (A ^ j.val) 0 i
  let v : Fin 36 → ℚ := fun j => q.coeff j.val
  have hm : v ᵥ* R = 0 := by
    funext i
    have hz : aeval A q 0 i = 0 := by rw [he, hp]
    rw [aeval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range, Matrix.sum_apply] at hz
    change (∑ j : Fin 36, q.coeff j.val * (A ^ j.val) 0 i) = 0
    simpa only [Matrix.smul_apply,smul_eq_mul] using hz
  have hv : v = 0 := by
    have hz := congrArg (fun x : I → ℚ => x ᵥ* K) hm
    change (v ᵥ* R) ᵥ* K = (0 : I → ℚ) ᵥ* K at hz
    change R * K = 1 at hK
    rw [vecMul_vecMul,hK,vecMul_one,zero_vecMul] at hz
    exact hz
  have hq : q = 0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : i < 36
    · exact congrFun hv ⟨i,hi⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨p / f,?_⟩
  have hh : q + f * (p / f) = p := EuclideanDomain.mod_add_div _ _
  rw [hq,zero_add] at hh
  exact hh.symm

end C30
