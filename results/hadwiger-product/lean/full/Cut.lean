import Forest

set_option linter.unusedSectionVars false
open Finset
namespace Hadwiger.Small
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C A U T B : Finset V} {x y : V}
open Classical

def Cubic (G : SimpleGraph V) (S : Finset V) :=
  S.Nonempty ∧ ∀ x ∈ S, 3 ≤ deg G S x

def Crosses (G : SimpleGraph V) (C : Finset V) :=
  ∀ A ⊂ C, A.Nonempty → ∃ x ∈ C \ A, ∃ y ∈ A, G.Adj x y

lemma piece (hs : Cubic G C) : ∃ D ⊆ C, Cubic G D ∧ Crosses G D := by
  obtain ⟨D,hd,hmin⟩ := exists_min_image (C.powerset.filter (Cubic G)) Finset.card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs⟩⟩
  obtain ⟨hD,hc⟩ := mem_filter.mp hd
  refine ⟨D,mem_powerset.mp hD,hc,?_⟩
  intro A hA ha
  by_contra! no
  have h3 : Cubic G A := by
    refine ⟨ha,fun x hx => (hc.2 x (hA.1 hx)).trans (d_bound ?_)⟩
    intro y hy he
    by_contra hn
    exact no y (mem_sdiff.mpr ⟨hy,hn⟩) x hx he.symm
  exact (not_lt.mpr (hmin A (mem_filter.mpr
    ⟨mem_powerset.mpr (hA.1.trans (mem_powerset.mp hD)),h3⟩))) (card_lt_card hA)

def Spine (G : SimpleGraph V) (C A : Finset V) :=
  Connected G A ∧ ∃ U ⊆ C \ A, U.Nonempty ∧ ∀ y ∈ U, 2 ≤ deg G U y

lemma spine (hc : Cubic G C) : ∃ A ⊆ C, Spine G C A ∧
    ∀ x ∈ C \ A, (∃ v ∈ A, G.Adj x v) → ¬ Spine G C (insert x A) := by
  obtain ⟨x,hx⟩ := hc.1
  have hex : (C.powerset.filter (Spine G C)).Nonempty := by
    obtain ⟨y,hy,he⟩ := d_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (hc.2 x hx))
    refine ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
      point G x, C.erase x, ?_, ⟨y,mem_erase.mpr ⟨he.ne.symm,hy⟩⟩, ?_⟩⟩
    · intro i h
      exact mem_sdiff.mpr ⟨(mem_erase.mp h).2, by simpa using (mem_erase.mp h).1⟩
    · intro z hz
      have hd := d_insert G z (notMem_erase x C)
      rw [insert_erase hx] at hd
      have := hc.2 z (mem_erase.mp hz).2
      split at hd <;> omega
  obtain ⟨A,hA,hmax⟩ := exists_max_image _ Finset.card hex
  obtain ⟨hs,hh⟩ := mem_filter.mp hA
  refine ⟨A,mem_powerset.mp hs,hh,?_⟩
  intro z hz _ he
  obtain ⟨hz',hn⟩ := mem_sdiff.mp hz
  have := hmax (insert z A) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hz' (mem_powerset.mp hs)),he⟩)
  rw [card_insert_of_notMem hn] at this
  omega

end Hadwiger.Small
