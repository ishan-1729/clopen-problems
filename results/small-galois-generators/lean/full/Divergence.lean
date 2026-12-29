import Integral
import Absolute

namespace Amoroso
open NumberField Filter
open scoped NumberField IntermediateField

lemma degree_factorial (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (n : ℕ) (e : Gal(K/ℚ) ≃* Equiv.Perm (Fin n)) :
    Module.finrank ℚ K = n.factorial := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Explicit counterexamples using Mathlib's absolute logarithmic height. -/
theorem bounded_height (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ n.Prime ∧ ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      IsGalois ℚ K ∧ Module.finrank ℚ K = n.factorial ∧
      Nonempty (Gal(K/ℚ) ≃* Equiv.Perm (Fin n)) ∧
      ∃ α : K, IsIntegral ℤ α ∧ ℚ⟮α⟯ = ⊤ ∧ NumberField.absLogHeight₁ α ≤ 500 := by
  obtain ⟨n,hn,hp,K,_,_,hg,⟨e⟩,α,hα,hb⟩ := counterexamples N
  exact ⟨n,hn,hp,K,inferInstance,inferInstance,hg,degree_factorial K n e,⟨e⟩,
    α,α.2,hα,(absolute_intHeight α hα).le.trans hb⟩

/-- No lower bound for generators tends to infinity with the degree. -/
theorem no_divergence :
    ¬ ∃ c : ℕ → ℝ, Tendsto c atTop atTop ∧
        ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
          Module.finrank ℚ K = n.factorial →
          Nonempty (Gal(K/ℚ) ≃* Equiv.Perm (Fin n)) →
          ∀ α : K, ℚ⟮α⟯ = ⊤ → c (Module.finrank ℚ K) ≤ NumberField.absLogHeight₁ α := by
  rintro ⟨c,hc,h⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc.eventually (eventually_gt_atTop 500))
  obtain ⟨n,hn,_,K,_,_,_,hd,⟨e⟩,α,_,hα,hb⟩ := bounded_height N
  have hdeg : N ≤ Module.finrank ℚ K := hd.symm ▸ hn.trans n.self_le_factorial
  exact (not_le.mpr (hN _ hdeg)) ((h n K hd ⟨e⟩ α hα).trans hb)

end Amoroso
