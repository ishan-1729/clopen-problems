import HBase
import KtMinor45.Red1

namespace Hadwiger
open KtMinor45 Finset
variable {V : Type*} [DecidableEq V]

theorem mass_eq (G : SimpleGraph V) (S : Finset V) :
    mass G S = 2 * eC (G.induce (S : Set V)) := by
  classical
  rw [←sum_degree_eq]
  let H := G.induce (S : Set V)
  change (∑ x ∈ S, deg G S x) = ∑ x : S, H.degree x
  rw [univ_eq_attach,← sum_attach S (deg G S)]
  apply sum_congr rfl
  intro x _
  rw [← H.card_neighborFinset_eq_degree]
  unfold deg
  symm
  apply card_bij (fun (a : S) _ => a.val)
  · intro a ha
    exact mem_filter.mpr ⟨a.property,(H.mem_neighborFinset x a).mp ha⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro b hb
    obtain ⟨hb,h⟩ := mem_filter.mp hb
    exact ⟨⟨b,hb⟩,(H.mem_neighborFinset _ _).mpr h,rfl⟩

theorem wood_le (G : SimpleGraph V) (S : Finset V) {k : ℕ}
    (hh : HasKMinor (G.induce (S : Set V)) k) : k ≤ h G S := by
  classical
  obtain ⟨X,H⟩ := hh
  let A (i : Fin k) : Finset V := (X i).toFinset.image Subtype.val
  have mem (v : V) (i : Fin k) : v ∈ A i ↔ ∃ x ∈ X i, x.val = v := by simp [A]
  have take (i : Fin k) (x : S) (hx : x ∈ X i) : x.val ∈ A i := (mem _ _).mpr ⟨x,hx,rfl⟩
  have nonempty (i : Fin k) : (A i).Nonempty := by
    obtain ⟨x,hx⟩ := H.nonempty i
    exact ⟨x.val,take i x hx⟩
  have dis (i j : Fin k) (hij : i ≠ j) : Disjoint (A i) (A j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := (mem _ _).mp hx
    obtain ⟨v,hv,hvu⟩ := (mem _ _).mp hy
    exact Set.disjoint_left.mp (H.disjoint i j hij) hu ((Subtype.ext hvu : v = u) ▸ hv)
  have inj : Function.Injective A := by
    intro i j he
    by_contra hij
    obtain ⟨x,hx⟩ := nonempty i
    exact Finset.disjoint_left.mp (dis i j hij) hx (he ▸ hx)
  have modl : Hadwiger.Model G S (univ.image A) := by
    constructor
    · intro a ha x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨u,_,rfl⟩ := (mem _ _).mp hx
      exact u.property
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      apply (connected_induce_iff _).mpr
      refine ⟨nonempty i, ?_⟩
      intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := (mem _ _).mp hx
      obtain ⟨v,hv,rfl⟩ := (mem _ _).mp hy
      have hp := ((connected_induce_iff _).mp (H.connected i)).2 u hu v hv
      clear hv hy
      induction hp with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail ⟨take i _ h.1,take i _ h.2.1,h.2.2⟩
    · intro a ha b hb hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      have hij : i ≠ j := fun h => hne (congrArg A h)
      obtain ⟨x,hx,y,hy,hxy⟩ := H.adj i j hij
      exact ⟨dis i j hij,x.val,take i x hx,y.val,take j y hy,hxy⟩
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using modl.le

theorem card_pos_of_h (G : SimpleGraph V) (S : Finset V) (h3 : 3 ≤ h G S) : 1 ≤ S.card := by
  by_contra! hn
  have he : S = ∅ := card_eq_zero.mp (by omega)
  have : h G S ≤ 0 := by
    apply h_le
    intro M hM
    by_contra! h
    obtain ⟨A,hA⟩ := card_pos.mp h
    obtain ⟨x,hx⟩ := (hM.connected A hA).nonempty
    exact notMem_empty x (he ▸ hM.contained A hA hx)
  omega

end Hadwiger
