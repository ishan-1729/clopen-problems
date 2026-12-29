import Cut
import Twigs

set_option linter.unusedSectionVars false
open Finset
namespace Hadwiger.Small
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C A U T B : Finset V} {x y : V}
open Classical

private lemma four (ha : Connected G A) (hA : A ⊆ C) (hx : x ∈ C \ A)
    (hxA : ∃ v ∈ A, G.Adj x v)
    (hb : Connected G B) (hB : B ⊆ C \ insert x A) (hy : y ∈ B)
    (hxy : G.Adj y x) (hyA : ∃ v ∈ A, G.Adj y v)
    {z : V} (hz : z ∈ C \ insert x A) (hn : z ∉ B) (hzB : ∃ v ∈ B, G.Adj z v)
    (hzx : G.Adj z x) (hzA : ∃ v ∈ A, G.Adj z v) : 4 ≤ h G C := by
  obtain ⟨hxc,hxn⟩ := mem_sdiff.mp hx
  obtain ⟨hzc,hzn⟩ := mem_sdiff.mp hz
  have hba : Disjoint B A := disjoint_left.mpr fun v hv h =>
    (mem_sdiff.mp (hB hv)).2 (mem_insert_of_mem h)
  have hxb : x ∉ B := fun h => (mem_sdiff.mp (hB h)).2 (mem_insert_self _ _)
  have hza : z ∉ A := fun h => hzn (mem_insert_of_mem h)
  obtain ⟨m₂,c₂⟩ := insert_model (model_one ha hA) hb (hB.trans sdiff_subset)
    (by intro t ht; rw [mem_singleton] at ht; subst t; exact ⟨hba,y,hy,hyA⟩)
  obtain ⟨m₃,c₃⟩ := insert_model m₂ (point G x) (singleton_subset_iff.mpr hxc)
    (by simp [Touch,hxb,hxn,hxA]; exact ⟨y,hy,hxy.symm⟩)
  obtain ⟨m₄,c₄⟩ := insert_model m₃ (point G z) (singleton_subset_iff.mpr hzc)
    (by simp [Touch,hza,hn,hzB,hzA,hzx.ne,hzx])
  simpa only [c₄,c₃,c₂,card_singleton] using m₄.le

lemma cubic_minor (hc : Cubic G C) (cross : Crosses G C) : 4 ≤ h G C := by
  obtain ⟨A,hA,⟨ha,U,hu,hU,hD⟩,hm⟩ := spine hc
  have hlt : A ⊂ C := by
    obtain ⟨i,hi⟩ := hU
    exact ⟨hA,fun h => (mem_sdiff.mp (hu hi)).2 (h (mem_sdiff.mp (hu hi)).1)⟩
  obtain ⟨x,hx,ht⟩ := cross A hlt ha.nonempty
  let T := C \ insert x A
  have hf : ∀ W ⊆ T, ¬Rich G W := by
    intro W hw hr
    obtain ⟨D,hd,he,hg⟩ := minimal_rich hr
    exact hm x hx ht ⟨extend ha ht,D,hd.trans hw,he,hg⟩
  have hsub : C \ A ⊆ insert x T := by
    intro v hv
    obtain ⟨hc',ha'⟩ := mem_sdiff.mp hv
    by_cases e : v = x
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨hc',by simp [e,ha']⟩)
  have hnx : x ∉ T := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hne : T.Nonempty := by
    obtain ⟨v,hv⟩ := hU
    have h2 := (hD v hv).trans (d_mono (hu.trans hsub))
    rw [d_insert G v hnx] at h2
    have hd : 0 < deg G T v := by split at h2 <;> omega
    obtain ⟨w,hw,_⟩ := d_pos.mp hd
    exact ⟨w,hw⟩
  have hleaf : ∀ y ∈ T, deg G T y ≤ 1 →
      (∃ a ∈ A, G.Adj y a) ∧ G.Adj y x ∧ 0 < deg G T y := by
    intro y hy hl
    obtain ⟨hyC,hyn⟩ := mem_sdiff.mp hy
    have hyA : y ∉ A := fun e => hyn (mem_insert_of_mem e)
    have he : ∃ a ∈ A, G.Adj y a := by
      by_contra! no
      have h3 := (hc.2 y hyC).trans (d_bound (T:=C \ A) fun v hv hv' =>
        mem_sdiff.mpr ⟨hv,fun hn => no v hn hv'⟩)
      have h' := h3.trans (d_mono hsub)
      rw [d_insert G y hnx] at h'
      split at h' <;> omega
    have hv : y ∈ U := by
      by_contra hn
      refine hm y (mem_sdiff.mpr ⟨hyC,hyA⟩) he ⟨extend ha he,U,?_,hU,hD⟩
      intro v h
      obtain ⟨h1,h2⟩ := mem_sdiff.mp (hu h)
      exact mem_sdiff.mpr ⟨h1,fun hh => (mem_insert.mp hh).elim
        (fun e => hn (e ▸ h)) h2⟩
    have h2 := (hD y hv).trans (d_mono (hu.trans hsub))
    rw [d_insert G y hnx] at h2
    split at h2
    · next h => exact ⟨he,h.symm,by omega⟩
    · omega
  obtain ⟨y,hy,hd⟩ := small_degree hne (hf T Subset.rfl)
  obtain ⟨hyA,hxy,hp⟩ := hleaf y hy hd
  obtain ⟨B,hB,hb,hyb,z,hz,hn,hzb,hdz⟩ := second_leaf hy hp hf
  obtain ⟨hzA,hzx,_⟩ := hleaf z hz hdz
  exact four ha hA hx ht hb hB hyb hxy hyA hz hn hzb hzx hzA

end Hadwiger.Small
