import Four

open Finset
namespace Hadwiger
open Hadwiger.Small
variable {V : Type*} [DecidableEq V]

private lemma deletable (G : SimpleGraph V) (S : Finset V) (hne : S.Nonempty)
    (hs : h G S ≤ 3) : ∃ x ∈ S, deg G S x < h G S := by
  classical
  by_cases hm : h G S ≤ 2
  · obtain ⟨x,hx,hl⟩ := leaf hne hm
    refine ⟨x,hx,?_⟩
    have h1 : deg G S x ≤ 1 := by
      unfold deg
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha',he⟩ := mem_filter.mp ha
      obtain ⟨hb',he'⟩ := mem_filter.mp hb
      exact hl a ha' he b hb' he'
    by_cases hp : 0 < deg G S x
    · obtain ⟨y,hy,he⟩ := d_pos.mp hp
      exact lt_of_le_of_lt h1 (h_two hx hy he)
    · have := h_pos G hne
      omega
  by_contra! hlarge
  obtain ⟨C,hC,hc,hcross⟩ := piece (G:=G) (C:=S)
    ⟨hne,fun x hx => by have := hlarge x hx; omega⟩
  have := (cubic_minor hc hcross).trans (h_mono G hC)
  omega

theorem small_independent (G : SimpleGraph V) (S : Finset V) (hs : h G S ≤ 3) :
    ∃ T ⊆ S, S.card ≤ h G S * T.card ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl|hne
    · exact ⟨∅,Subset.rfl,by simp⟩
    obtain ⟨x,hx,hd⟩ := deletable G S hne hs
    let A := insert x (S.filter (G.Adj x))
    have hc : A.card ≤ h G S := (card_insert_le ..).trans hd
    have hA : A ⊆ S := insert_subset hx (filter_subset _ _)
    have hsub : S \ A ⊂ S := ⟨sdiff_subset, fun hh =>
      (mem_sdiff.mp (hh hx)).2 (mem_insert_self _ _)⟩
    have hle := h_mono G hsub.1
    obtain ⟨T,hT,hsize,hfree⟩ := ih _ hsub (hle.trans hs)
    have hn : x ∉ T := fun h => (mem_sdiff.mp (hT h)).2 (mem_insert_self _ _)
    have hg : ∀ y ∈ T, ¬G.Adj x y := by
      intro y hy he
      obtain ⟨hy',hno⟩ := mem_sdiff.mp (hT hy)
      exact hno (mem_insert_of_mem (mem_filter.mpr ⟨hy',he⟩))
    refine ⟨insert x T,insert_subset hx (hT.trans sdiff_subset),?_,?_⟩
    · have ht := hsize.trans (Nat.mul_le_mul_right T.card hle)
      rw [card_sdiff_of_subset hA] at ht
      rw [card_insert_of_notMem hn,Nat.mul_succ]
      omega
    · intro u hu v hv
      rcases mem_insert.mp hu with rfl|hu₁ <;> rcases mem_insert.mp hv with rfl|hv₁
      · exact G.irrefl
      · exact hg _ hv₁
      · exact fun he => hg _ hu₁ he.symm
      · exact hfree _ hu₁ _ hv₁

end Hadwiger
