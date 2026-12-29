import Ball

namespace CDV
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {U : Finset V} {B : V → V → ℝ} {D δ t e κ : ℝ} {K : ℕ}

/-- Greedy packing of disjoint balls around anchors with test vectors. -/
private theorem anchor_maximal (hd : 0 < δ) (ht : 0 < t) (hu : t ≤ 1)
    (hκ : κ ≤ δ * (t/2)^(2*K)) (hs : ∀ i j, B i j = B j i)
    (hr : ready U B D e κ δ) :
    ∃ A : Finset V, A ⊆ U ∧ δ * Fintype.card V ≤ A.card ∧
      (∀ a ∈ A, ∃ f, Test U B e κ δ a f) ∧
      (A : Set V).PairwiseDisjoint (fun a => ball U B t a K) := by
  classical
  let W := fun a => ball U B t a K
  let candidates := U.powerset.filter (fun S : Finset V =>
      (∀ a ∈ S, ∃ f, Test U B e κ δ a f) ∧ (S : Set V).PairwiseDisjoint W)
  have hC : candidates.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    simp
  obtain ⟨A,hA,hmax⟩ := exists_max_image candidates Finset.card hC
  obtain ⟨hU,hf,hp⟩ := mem_filter.mp hA
  have hAU := mem_powerset.mp hU
  refine ⟨A,hAU,?_,hf,hp⟩
  by_contra! h
  obtain ⟨a,ha,f,htest,hzero⟩ := hr.2 A hAU h
  have hfar (b : V) (hb : b ∈ A) : b ∉ ball U B t a (2*K) := by
    intro hx
    have hl := ball_test hs ha ht hu hd htest hκ hx
    rw [hzero b hb] at hl
    exact (not_lt_of_ge hl) (by positivity)
  have hant : a ∉ A := fun hmem => hfar _ hmem mem_ball_self
  have hpair : ((insert a A : Finset V) : Set V).PairwiseDisjoint W := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with hxa|hx' <;> rcases mem_insert.mp hy with hya|hy'
    · exact False.elim (hxy (hxa.trans hya.symm))
    · rw [hxa]
      exact ball_disjoint hs (hAU hy') (hfar y hy')
    · rw [hya]
      exact (ball_disjoint hs (hAU hx') (hfar x hx')).symm
    · exact hp hx' hy' hxy
  have hh := hmax (insert a A) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset ha hAU),?_,hpair⟩)
  · rw [card_insert_of_notMem hant] at hh
    omega
  · intro b hb
    rcases mem_insert.mp hb with hba | hb'
    · rw [hba]; exact ⟨f,htest⟩
    · exact hf b hb'

theorem small_anchors (hd : 0 < δ) (ht : 0 < t) (hu : t ≤ 1)
    (hκ : κ ≤ δ * (t/2)^(2*K)) (hs : ∀ i j, B i j = B j i)
    (hk : 8 ≤ δ*K) (hr : ready U B D e κ δ) :
    ∃ A : Finset V, δ/4 * Fintype.card V ≤ A.card ∧
      (∀ a ∈ A, a ∈ U ∧ (ball U B t a K).card ≤ K ∧ ∃ f, Test U B e κ δ a f) ∧
      (A : Set V).PairwiseDisjoint (fun a => ball U B t a K) := by
  obtain ⟨S,hU,hS,hf,hp⟩ := anchor_maximal hd ht hu hκ hs hr
  let W := fun a => ball U B t a K
  let P := fun a => (W a).card ≤ K
  let A := S.filter P
  let L := S.filter (fun a => ¬ P a)
  have hA : A ⊆ S := filter_subset _ _
  refine ⟨A,?_,?_,?_⟩
  · have bound : L.card * K ≤ Fintype.card V := by
      have hL : (L : Set V).PairwiseDisjoint W :=
        fun _ h₁ _ h₂ h => hp (filter_subset _ S h₁) (filter_subset _ S h₂) h
      calc
        L.card * K = ∑ _ ∈ L, K := by simp
        _ ≤ ∑ a ∈ L, (W a).card := sum_le_sum
          (fun a ha => (lt_of_not_ge (mem_filter.mp ha).2).le)
        _ = (L.biUnion W).card := (card_biUnion hL).symm
        _ ≤ Fintype.card V := card_le_univ _
    have hb : (L.card : ℝ)*K ≤ Fintype.card V := by exact_mod_cast bound
    have htot : (A.card : ℝ) + L.card = S.card := by
      exact_mod_cast (show A.card + L.card = S.card from card_filter_add_card_filter_not P)
    nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) L.card),
      mul_le_mul_of_nonneg_left hb hd.le,Nat.cast_nonneg (α := ℝ) A.card]
  · intro a ha
    exact ⟨hU (hA ha),(mem_filter.mp ha).2,hf a (hA ha)⟩
  · exact fun _ h₁ _ h₂ h => hp (hA h₁) (hA h₂) h

end CDV
