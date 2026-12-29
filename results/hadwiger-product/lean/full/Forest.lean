import HBase
set_option linter.unusedSectionVars false
open Finset
namespace Hadwiger.Small
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C A U T B : Finset V} {x y : V}
open Classical

lemma d_insert (G : SimpleGraph V) (y : V) (hn : x ∉ C) :
    deg G (insert x C) y = deg G C y + if G.Adj x y then 1 else 0 := by
  unfold deg
  rw [filter_insert]
  by_cases h : G.Adj x y
  · simp [h,h.symm,hn]
  · have hh : ¬G.Adj y x := fun e => h e.symm
    simp [h,hh]

lemma m_insert (G : SimpleGraph V) (hn : x ∉ C) :
    mass G (insert x C) = mass G C + 2 * deg G C x := by
  rw [mass,sum_insert hn]
  simp only [d_insert G _ hn,sum_add_distrib,SimpleGraph.irrefl,ite_false,add_zero]
  have he : (∑ i ∈ C, if G.Adj x i then 1 else 0 : ℕ) = deg G C x := by
    rw [← sum_filter]; simp [deg]
  rw [he,mass]
  omega

lemma d_pos : 0 < deg G C x ↔ ∃ y ∈ C, G.Adj x y := by
  simp [deg,Finset.card_pos,Finset.Nonempty]

lemma d_mono (h : C ⊆ U) : deg G C x ≤ deg G U x :=
  card_le_card (filter_subset_filter _ h)

lemma d_bound (hb : ∀ z ∈ C, G.Adj x z → z ∈ T) : deg G C x ≤ deg G T x := by
  unfold deg
  apply card_le_card
  intro z hz
  obtain ⟨hm,he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hb _ hm he,he⟩

def Rich (G : SimpleGraph V) (U : Finset V) := U.Nonempty ∧ 2 * U.card ≤ mass G U

lemma rich_of (h : C.Nonempty) (hd : ∀ x ∈ C, 2 ≤ deg G C x) : Rich G C :=
  ⟨h,by simpa [mul_comm,mass] using sum_le_sum hd⟩

lemma small_degree (h : C.Nonempty) (hr : ¬Rich G C) : ∃ x ∈ C, deg G C x ≤ 1 := by
  by_contra! hh
  exact hr (rich_of h hh)

lemma minimal_rich (hr : Rich G U) : ∃ W ⊆ U, W.Nonempty ∧ ∀ y ∈ W, 2 ≤ deg G W y := by
  obtain ⟨W,hw,hmin⟩ := exists_min_image (U.powerset.filter (Rich G)) Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hr⟩⟩
  obtain ⟨hw',hne,hm⟩ := mem_filter.mp hw
  refine ⟨W,mem_powerset.mp hw',hne,?_⟩
  intro y hy
  have hy' : y ∉ W.erase y := notMem_erase _ _
  have hd := d_insert G y hy'
  have hM := m_insert G hy'
  have hc := card_insert_of_notMem hy'
  rw [insert_erase hy] at hd hM hc
  simp at hd
  by_contra! hs
  have hne' : (W.erase y).Nonempty := by
    by_contra! h
    have hz := h
    rw [hz] at hM
    rw [show mass G ∅ = 0 by simp [mass],show deg G ∅ y = 0 by simp [deg]] at hM
    omega
  have := hmin (W.erase y) (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hw')), hne', by omega⟩)
  omega

end Hadwiger.Small
