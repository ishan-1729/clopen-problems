import Roots
import Ramified
import Collision

namespace Amoroso
open NumberField Polynomial
noncomputable section

variable {n : ℕ}
instance split_sel (n : ℕ) : Fact (((sel n).map (algebraMap ℚ (SF n))).Splits) :=
  ⟨SplittingField.splits _⟩

def act (n : ℕ) : Gal(SF n/ℚ) →* Equiv.Perm (Idx n) :=
  (Polynomial.Gal.galActionHom (sel n) (SF n)).comp (Polynomial.Gal.restrict (sel n) (SF n))

lemma act_root (g : Gal(SF n/ℚ)) (i : Idx n) :
    (act n g i).1 = g i.1 :=
  Polynomial.Gal.galActionHom_restrict _ _ _ _

lemma act_injective (n : ℕ) : Function.Injective (act n) := by
  intro σ τ h
  apply Polynomial.Gal.ext (p:=sel n) (σ := σ) (τ := τ)
  intro x hx
  let i : Idx n := ⟨x,hx⟩
  exact (act_root σ i).symm.trans (by rw [h, act_root]; rfl)

lemma act_bijective (hn : 2 ≤ n) (hp : n.Prime) :
    Function.Bijective (act n) := by
  classical
  have hg : IsGalois ℚ (SF n) := IsGalois.of_separable_splitting_field (irr hn).separable
  have hd : n ∣ Nat.card Gal(SF n/ℚ) := by
    have h := Polynomial.Gal.prime_degree_dvd_card (irr hn) ((deg hn).symm ▸ hp)
    rw [deg hn] at h
    exact h
  have hr : Module.finrank ℚ (SF n) ≠ 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    intro e
    rw [e] at hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
  obtain ⟨P,hP,g,hne,hgP⟩ := inertia_exists (SF n) hr
  let : Field ((𝓞 (SF n)) ⧸ P) := Ideal.Quotient.field P
  have hs : (act n g).IsSwap :=
    perm_swap (root hn) (root_inj hn) (Ideal.Quotient.mk P) hn (root_eq hn) _
      (by rw [← map_one (act n)]; exact (act_injective n).ne hne)
      (fun i => hgP (root hn i) (root hn (act n g i)) (act_root g i).symm)
  have ht : (act n).range = ⊤ := by
    apply Equiv.Perm.subgroup_eq_top_of_swap_mem (τ := act n g)
    · rwa [size hn]
    · rw [size hn]
      simpa only [Fintype.card_eq_nat_card,
        Nat.card_congr (MonoidHom.ofInjective (act_injective n)).toEquiv.symm] using hd
    · exact ⟨g,rfl⟩
    · exact hs
  exact ⟨act_injective n,MonoidHom.range_eq_top.mp ht⟩

end
end Amoroso
