import HeightBridge
import Mathlib.NumberTheory.Height.NumberField

namespace Amoroso
open NumberField IntermediateField

/-- Integral elements have no finite-place contribution. Each real place
counts once and each complex place twice in the sum over embeddings. -/
theorem integral_logHeight {K : Type} [Field K] [NumberField K]
    (y : K) (hy : IsIntegral ℤ y) :
    Height.logHeight₁ y = ∑ σ : K →ₐ[ℚ] ℂ, Real.log (max 1 ‖σ y‖) := by
  classical
  have hz (v : FinitePlace K) : Real.posLog (v y) = 0 := by
    rw [Real.posLog_eq_zero_iff,← FinitePlace.norm_embedding_eq,abs_of_nonneg (norm_nonneg _)]
    exact FinitePlace.norm_le_one K v.maximalIdeal (⟨y,hy⟩ : 𝓞 K)
  rw [NumberField.logHeight₁_eq]
  simp only [hz, finsum_zero, add_zero]
  trans ∑ σ : K →+* ℂ, Real.posLog (InfinitePlace.mk σ y)
  · rw [← Finset.univ.sum_fiberwise (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
    refine Finset.sum_congr rfl fun v _ => ?_
    conv_lhs =>
      rw [← InfinitePlace.card_filter_mk_eq v,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_congr rfl fun σ hs => ?_
    rw [(Finset.mem_filter.mp hs).2]
  · refine Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun σ => ?_
    exact Real.posLog_eq_log_max_one (norm_nonneg (σ y))

/-- For a primitive integral generator, the average in the permutation
calculation agrees with Mathlib's absolute logarithmic height. -/
theorem absolute_intHeight {K : Type} [Field K] [NumberField K]
    (x : 𝓞 K) (h : ℚ⟮(x : K)⟯ = ⊤) :
    NumberField.absLogHeight₁ (x : K) = intHeight x := by
  classical
  let L := ℚ⟮(x : K)⟯
  let y : L := AdjoinSimple.gen ℚ (x : K)
  have hy : IsIntegral ℤ y := (isIntegral_algebraMap_iff (B := K)).mp x.2
  let e : L ≃ₐ[ℚ] K := (IntermediateField.equivOfEq h).trans IntermediateField.topEquiv
  let E := (e.arrowCongr (AlgEquiv.refl (R := ℚ) (A₁ := ℂ))).symm
  have card : Fintype.card (K →ₐ[ℚ] ℂ) = Module.finrank ℚ L := by
    rw [Fintype.card_congr E,← Fintype.card_congr (RingHom.equivRatAlgHom L ℂ),
      Embeddings.card]
  have sum : (∑ σ : K →ₐ[ℚ] ℂ, Real.log (max 1 ‖σ (x : K)‖)) =
      ∑ σ : L →ₐ[ℚ] ℂ, Real.log (max 1 ‖σ y‖) := by
    refine Fintype.sum_equiv E _ _ fun σ => ?_
    rfl
  unfold absLogHeight₁ absMulHeight₁ intHeight
  rw [dite_eq_left (Algebra.IsIntegral.isIntegral (R := ℚ) (x : K)),sum,card]
  change Real.log (Height.mulHeight₁ y ^ (Module.finrank ℚ L : ℝ)⁻¹) = _
  rw [Real.log_rpow (Height.mulHeight₁_pos y),← Height.logHeight₁_eq_log_mulHeight₁,
    integral_logHeight y hy,div_eq_mul_inv,mul_comm]

#print axioms absolute_intHeight
end Amoroso
