import Forest
set_option linter.unusedSectionVars false
open Finset
namespace Hadwiger.Small
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {y : V}
open Classical

lemma second_leaf (hy : y ∈ T) (hd : 0 < deg G T y)
    (hf : ∀ U ⊆ T, ¬ Rich G U) :
    ∃ B ⊆ T, Connected G B ∧ y ∈ B ∧ ∃ z ∈ T, z ∉ B ∧
      (∃ w ∈ B, G.Adj z w) ∧ deg G T z ≤ 1 := by
  let good := fun B : Finset V => Connected G B ∧ y ∈ B ∧ 2*B.card ≤ mass G B + 2 ∧
    ∃ z ∈ T, z ∉ B ∧ ∃ w ∈ B, G.Adj z w
  obtain ⟨p,hp,hyp⟩ := d_pos.mp hd
  have hex : (T.powerset.filter good).Nonempty := by
    refine ⟨{y},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hy),
      point G y,mem_singleton_self _,by simp,p,hp,?_,y,mem_singleton_self _,hyp.symm⟩⟩
    simpa using hyp.ne.symm
  obtain ⟨B,hb,hmax⟩ := exists_max_image _ Finset.card hex
  obtain ⟨hbT,hc,hyB,hm,z,hz,hzn,he⟩ := mem_filter.mp hb
  have hbt := mem_powerset.mp hbT
  have hh := insert_subset hz hbt
  have hcard := card_insert_of_notMem hzn
  have hM := m_insert G hzn
  have hpos := d_pos.mpr he
  have hlow : deg G B z ≤ 1 := by
    by_contra! h
    exact hf _ hh ⟨insert_nonempty _ _,by omega⟩
  refine ⟨B,hbt,hc,hyB,z,hz,hzn,he,le_trans (d_bound ?_) hlow⟩
  intro v hv hze
  by_contra vnot
  have := hmax (insert z B) (mem_filter.mpr ⟨mem_powerset.mpr hh,extend hc he,
    mem_insert_of_mem hyB,by omega,v,hv,by simp [vnot,hze.ne.symm],
    z,mem_insert_self _ _,hze.symm⟩)
  omega

end Hadwiger.Small
