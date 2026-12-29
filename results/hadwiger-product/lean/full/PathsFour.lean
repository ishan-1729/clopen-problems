import TwoSix

/-! The only two nonempty colours attaining equality on four vertices are paths. -/
namespace Hadwiger
open Finset
variable {V : Type*} [DecidableEq V]

private lemma no_tri {G : SimpleGraph V} {S : Finset V} (hg : h G S ≤ 2)
    {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False := by
  have h3 := triangle (point G x) (singleton_subset_iff.mpr hx) hy hz
    (by simpa using hxy.ne.symm) (by simpa using hxz.ne.symm) hyz
    ⟨x,mem_singleton_self _,hxy.symm⟩ ⟨x,mem_singleton_self _,hxz.symm⟩
  omega

theorem paths_four (G H : SimpleGraph V) (S : Finset V) (hc : S.card = 4)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y)
    (hg : h G S ≤ 2) (hh : h H S ≤ 2) :
    ∃ a b c d : V, S = {a,b,c,d} ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
      H.Adj c a ∧ H.Adj a d ∧ H.Adj d b := by
  classical
  obtain ⟨a,ha,leaf⟩ := leaf (card_pos.mp (by omega : 0 < S.card)) hg
  have hac := card_erase_add_one ha
  have hex : ∃ b ∈ S, G.Adj a b := by
    by_contra! hnon
    have hb := dominates (point H a) (singleton_subset_iff.mpr ha) (by
      intro y hy
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hy
      have hne : a ≠ y := (show y ≠ a by simpa using hn).symm
      exact ⟨a, mem_singleton_self _, (hcov _ ha _ hs hne).resolve_left (hnon _ hs)⟩)
    rw [sdiff_singleton_eq_erase] at hb
    have hd := (two_colors G H (S.erase a) (fun _ hu _ hv =>
      hcov _ (mem_of_mem_erase hu) _ (mem_of_mem_erase hv))).trans
      (Nat.mul_le_mul ((h_mono G (erase_subset a S)).trans hg)
        (by omega : h H (S.erase a) ≤ 1))
    omega
  obtain ⟨b,hb,hab⟩ := hex
  have hb' : b ∈ S.erase a := mem_erase.mpr ⟨hab.ne.symm,hb⟩
  have hbc := card_erase_add_one hb'
  obtain ⟨c,d,hcd',he⟩ := card_eq_two.mp (show ((S.erase a).erase b).card = 2 by omega)
  have hs : S = {a,b,c,d} := by rw [←he,insert_erase hb',insert_erase ha]
  have hrest (x : V) (hx : x ∈ ({c,d} : Finset V)) : x ∈ S ∧ x ≠ b ∧ H.Adj a x := by
    rw [← he] at hx
    obtain ⟨hxb,hx⟩ := mem_erase.mp hx
    obtain ⟨hxa,hx⟩ := mem_erase.mp hx
    exact ⟨hx,hxb,(hcov _ ha _ hx hxa.symm).resolve_left (fun h => hxb (leaf _ hx h _ hb hab))⟩
  obtain ⟨hcs,hcb,hac⟩ := hrest c (by simp)
  obtain ⟨hds,hdb,had⟩ := hrest d (by simp)
  have hcd := (hcov _ hcs _ hds hcd').resolve_right (no_tri hh ha hcs hds hac had)
  have hsplit : G.Adj b c ∨ G.Adj b d := by
    by_contra! hno
    have hc' := (hcov _ hcs _ hb hcb).resolve_left (fun h => hno.1 h.symm)
    have hd' := (hcov _ hds _ hb hdb).resolve_left (fun h => hno.2 h.symm)
    have h3 := triangle (star H a {c} (by simpa using hac))
      (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hcs⟩) hb hds
      (by simp [hab.ne.symm,hcb.symm]) (by simp [had.ne.symm,hcd'.symm]) hd'.symm
      ⟨c,by simp,hc'.symm⟩ ⟨a,by simp,had.symm⟩
    omega
  rcases hsplit with hbc | hbd
  · exact ⟨a,b,c,d,hs,hab,hbc,hcd,hac.symm,had,
      (hcov _ hds _ hb hdb).resolve_left (fun h => no_tri hg hb hcs hds hbc h.symm hcd)⟩
  · exact ⟨a,b,d,c,by ext y; simp [hs,or_comm],hab,hbd,hcd.symm,had.symm,hac,
      (hcov _ hcs _ hb hcb).resolve_left (fun h => no_tri hg hb hcs hds h.symm hbd hcd)⟩

/-- Only the middle vertices can belong to a branch set touching two others. -/
theorem path_h (G : SimpleGraph V) (S : Finset V) (a b c d : V) (hs : S = {a,b,c,d})
    (hab : G.Adj a b) (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d) :
    h G S = 2 := by
  have had' : a ≠ d := by intro e; subst d; exact hbd hab.symm
  have step (x : V) (hx : x ∈ S) (hxb : x ≠ b) (hxc : x ≠ c)
      (y : V) (hy : y ∈ S) (hxy : G.Adj x y) :
      x = a ∧ y = b ∨ x = d ∧ y = c := by
    simp only [hs,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      first | contradiction | rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl ⟨rfl,rfl⟩
      | exact Or.inr ⟨rfl,rfl⟩
      | exact False.elim (hxy.ne rfl)
      | exact False.elim (hac hxy)
      | exact False.elim (had hxy)
      | exact False.elim (had hxy.symm)
      | exact False.elim (hbd hxy.symm)
  refine le_antisymm (h_le ?_) (h_two (by simp [hs]) (by simp [hs]) hab)
  intro M hm
  by_contra! hcard
  obtain ⟨A,B,C,hA,hB,hC,hab',hac',hbc'⟩ := two_lt_card_iff.mp hcard
  have mid (A B C : Finset V) (ha : A ∈ M) (hb : B ∈ M) (hc : C ∈ M)
      (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) : b ∈ A ∨ c ∈ A := by
    by_contra! hnone
    obtain ⟨x,hx,y,hy,hxy⟩ := (hm.pairs _ ha _ hb hab).2
    obtain ⟨u,hu,v,hv,huv⟩ := (hm.pairs _ ha _ hc hac).2
    have hx' := step x (hm.contained _ ha hx)
      (fun e => hnone.1 (e ▸ hx)) (fun e => hnone.2 (e ▸ hx))
    have hxu : x = u := by
      by_contra hn
      let : Nontrivial (↑A : Set V) := ⟨⟨⟨x,hx⟩,⟨u,hu⟩,fun e => hn (congrArg Subtype.val e)⟩⟩
      obtain ⟨z,hz⟩ := (hm.connected _ ha).1.exists_adj_of_nontrivial ⟨x,hx⟩
      rcases hx' z.val (hm.contained _ ha z.property) hz with ⟨_,he⟩ | ⟨_,he⟩
      · exact hnone.1 (he ▸ (show z.val ∈ A from z.property))
      · exact hnone.2 (he ▸ (show z.val ∈ A from z.property))
    subst u
    have h1 := hx' _ (hm.contained _ hb hy) hxy
    have h2 := hx' _ (hm.contained _ hc hv) huv
    have eq : y = v := by
      grind
    exact disjoint_left.mp (hm.pairs _ hb _ hc hbc).1 (eq ▸ hy) hv
  have hd := disjoint_left.mp (hm.pairs _ hA _ hB hab').1
  have he := disjoint_left.mp (hm.pairs _ hA _ hC hac').1
  have hf := disjoint_left.mp (hm.pairs _ hB _ hC hbc').1
  rcases mid A B C hA hB hC hab' hac' hbc' with ha | ha <;>
    rcases mid B A C hB hA hC hab'.symm hbc' hac' with hb | hb <;>
    rcases mid C A B hC hA hB hac'.symm hbc'.symm hab' with hc | hc <;>
    first | exact hd ha hb | exact he ha hc | exact hf hb hc

end Hadwiger
