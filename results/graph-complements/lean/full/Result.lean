import FinalMatrix
import Edges

namespace CDV

theorem uniform : Tiny := by
  intro δ hd hu
  obtain ⟨h,hb⟩ := small_nullity δ hd hu
  refine ⟨h,fun m => ?_⟩
  obtain ⟨n,hn⟩ := hb m
  exact ⟨n,fun V _ _ M p hN hs hi hp => hn V M p hN hs.1 hs.2 hi hp⟩

/-- Even for the maximum over well-signed matrices of negative index at most
one, every sufficiently large order admits a connected complementary pair
with sum of the two parameters below any prescribed positive proportion. -/
theorem strong_complement (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ L : ℕ, n ≤ L →
      ∃ (V : Type) (_ : Fintype V), Fintype.card V = L ∧
        ∃ G : SimpleGraph V, G.Connected ∧ Gᶜ.Connected ∧
          (upper G : ℝ) + upper Gᶜ < ε * L := by
  obtain ⟨n,h⟩ := make_pair uniform ε hε
  refine ⟨n,fun L hL => ?_⟩
  obtain ⟨V,_,he,G,hg,hc,hp⟩ := h L hL
  exact ⟨V,inferInstance,he,G,hg,hc,he ▸ hp⟩

/-- McCarty's linear complement question for the Colin de Verdière parameter. -/
theorem mccarty (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ L : ℕ, n ≤ L →
      ∃ (V : Type) (_ : Fintype V), Fintype.card V = L ∧
        ∃ G : SimpleGraph V, G.Connected ∧ Gᶜ.Connected ∧
          (mu G : ℝ) + mu Gᶜ < ε * L := by
  classical
  obtain ⟨n,h⟩ := strong_complement ε hε
  refine ⟨n,fun L hL => ?_⟩
  obtain ⟨V,_,he,G,hg,hc,hp⟩ := h L hL
  exact ⟨V,inferInstance,he,G,hg,hc,lt_of_le_of_lt (by gcongr <;> apply mu_le_upper) hp⟩

/-- No positive constant C bounds the edge count by C times μ times the order. -/
theorem edge_failure (C : ℝ) (hC : 0 < C) :
    ∃ n : ℕ, ∀ L : ℕ, n ≤ L →
      ∃ (V : Type) (_ : Fintype V), Fintype.card V = L ∧
        ∃ G : SimpleGraph V, G.Connected ∧ Gᶜ.Connected ∧
          C * mu G * Fintype.card V < (G.edgeSet.ncard : ℝ) :=
  edge_failure_of_tiny uniform C hC

end CDV
