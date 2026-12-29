import Mathlib.NumberTheory.NumberField.ExistsRamified
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Polynomial.Selmer
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
open NumberField Polynomial
namespace Amoroso
open scoped NumberField

lemma inertia_exists (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : Module.finrank ℚ K ≠ 1) :
    ∃ (P : Ideal (𝓞 K)) (_ : P.IsMaximal) (g : Gal(K/ℚ)), g ≠ 1 ∧
      ∀ x y : 𝓞 K, g (x : K) = y → Ideal.Quotient.mk P y = Ideal.Quotient.mk P x := by
  let : MulSemiringAction Gal(K/ℚ) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  have := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  obtain ⟨P,hP,hU⟩ := NumberField.exists_not_isUnramifiedAt_int (𝒪 := 𝓞 K) h
  have hc : P.inertia Gal(K/ℚ) ≠ ⊥ := by
    rw [ne_eq, ← Subgroup.card_eq_one,Ideal.card_inertia_eq_ramificationIdxIn (P.under ℤ),
      Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(K/ℚ), Ideal.ramificationIdx_eq_one_iff]
    exact hU
  obtain ⟨⟨g,hg⟩,hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hc
  refine ⟨P,hP,g,fun e => hne (Subtype.ext e),?_⟩
  intro x y he
  have : g • x = y := by
    apply Subtype.ext
    exact (algebraMap_galRestrict_apply ℤ g x).trans he
  rw [←this, Ideal.Quotient.eq]
  exact hg x

end Amoroso
