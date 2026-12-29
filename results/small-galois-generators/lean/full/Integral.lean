import Generator
import Symmetry
import Mathlib.Data.Nat.Prime.Infinite

open NumberField
open scoped NumberField IntermediateField

namespace Amoroso

theorem selmer_generator (n : ℕ) (hn : 16 ≤ n) (hp : n.Prime) :
    IsGalois ℚ (SF n) ∧ Nonempty (Gal(SF n/ℚ) ≃* Equiv.Perm (Fin n)) ∧
    ∃ α : 𝓞 (SF n), ℚ⟮(α : SF n)⟯ = ⊤ ∧ intHeight α ≤ 500 := by
  classical
  have hd : 2 ≤ n := by omega
  have hg : IsGalois ℚ (SF n) :=
    IsGalois.of_separable_splitting_field (irr hd).separable
  let e := MulEquiv.ofBijective (act n) (act_bijective hd hp)
  let b := Fintype.equivFinOfCardEq (size hd)
  refine ⟨hg,⟨e.trans (Equiv.permCongrHom b)⟩,?_⟩
  exact integral_generator (SF n) n hn (Idx n) (size hd) (root hd) (root_eq hd)
    (root_inj hd) e (fun g i => (act_root g i).symm)

/-- Arbitrarily large symmetric groups over ℚ with an integral primitive element
of uniformly bounded absolute logarithmic Weil height. -/
theorem counterexamples (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ n.Prime ∧ ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      IsGalois ℚ K ∧ Nonempty (Gal(K/ℚ) ≃* Equiv.Perm (Fin n)) ∧
      ∃ α : 𝓞 K, ℚ⟮(α : K)⟯ = ⊤ ∧ intHeight α ≤ 500 := by
  obtain ⟨n,h,hp⟩ := Nat.exists_infinite_primes (max N 16)
  exact ⟨n,by omega,hp,SF n,inferInstance,inferInstance,selmer_generator n (by omega) hp⟩

end Amoroso
