import McCarty
namespace CDV
open Finset SimpleGraph

lemma pair_count {V : Type} [Fintype V] (G : SimpleGraph V) (hn : 4 ≤ Fintype.card V) :
    (Fintype.card V:ℝ)^2 ≤ 4 * ((G.edgeSet.ncard:ℝ) + Gᶜ.edgeSet.ncard) := by
  classical
  have hun : G.edgeSet ∪ Gᶜ.edgeSet = (⊤ : SimpleGraph V).edgeSet := by
    rw [←edgeSet_sup,sup_compl_eq_top]
  have h := Set.ncard_union_le G.edgeSet Gᶜ.edgeSet
  rw [hun,←coe_edgeFinset,Set.ncard_coe_finset,card_edgeFinset_top_eq_card_choose_two,
      Nat.choose_two_right] at h
  suffices (Fintype.card V)^2 ≤ 4 * (G.edgeSet.ncard + Gᶜ.edgeSet.ncard) by exact_mod_cast this
  have h1 : Fintype.card V * (Fintype.card V-1) ≤ 2 * (G.edgeSet.ncard + Gᶜ.edgeSet.ncard) + 1 := by omega
  have h2 : Fintype.card V - 1 + 1 = Fintype.card V := by omega
  nlinarith

theorem edge_failure_of_tiny (tiny : Tiny) (C : ℝ) (hC : 0 < C) :
    ∃ n : ℕ, ∀ L : ℕ, n ≤ L →
      ∃ (V : Type) (_ : Fintype V), Fintype.card V = L ∧
        ∃ G : SimpleGraph V, G.Connected ∧ Gᶜ.Connected ∧
          C * mu G * Fintype.card V < (G.edgeSet.ncard : ℝ) := by
  classical
  obtain ⟨n,hn⟩ := make_pair tiny (1/(4*C)) (by positivity)
  refine ⟨n+4,?_⟩
  intro L hL
  obtain ⟨V,_,hcard,G,hg,hc,hp⟩ := hn L (by omega)
  refine ⟨V,inferInstance,hcard,?_⟩
  have hv : 4 ≤ Fintype.card V := by omega
  have hv' : (0:ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have ha : (mu G:ℝ) + mu Gᶜ < 1/(4*C) * Fintype.card V :=
    lt_of_le_of_lt (by gcongr <;> apply mu_le_upper) hp
  rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity)] at ha
  have ht := mul_lt_mul_of_pos_right ha hv'
  have hq := pair_count G hv
  by_cases h : C * mu G * Fintype.card V < (G.edgeSet.ncard : ℝ)
  · exact ⟨G,hg,hc,h⟩
  refine ⟨Gᶜ,hc,by simpa,?_⟩
  push Not at h
  nlinarith only [ht,hq,h]

end CDV
