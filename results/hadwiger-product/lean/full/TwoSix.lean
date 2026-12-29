import Multi

/-! At six vertices a two-colour cover cannot attain the pair of minor orders two and three. -/
namespace Hadwiger
open Finset
variable {V : Type*} [DecidableEq V]

theorem forest_mass (G : SimpleGraph V) (S : Finset V) (hg : h G S ≤ 2) :
    mass G S ≤ 2 * (S.card - 1) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [mass]
    obtain ⟨x, hx, hl⟩ := leaf hs hg
    have hd : deg G S x ≤ 1 := by
      rw [deg_card]
      apply card_le_one.mpr
      intro y hy z hz
      exact hl _ (mem_filter.mp hy).1 (mem_filter.mp hy).2 _
        (mem_filter.mp hz).1 (mem_filter.mp hz).2
    have hm := mass_erase G hx
    have hs := card_erase_add_one hx
    have hsm := ih _ (erase_ssubset hx) ((h_mono G (erase_subset _ _)).trans hg)
    by_cases he : (S.erase x).card = 0
    · have hx' := deg_add_compl G hx
      omega
    omega

private lemma extend_minor (G : SimpleGraph V) (S A T : Finset V)
    (ha : Connected G A) (haS : A ⊆ S) (ht : T ⊆ S) (hdis : Disjoint T A)
    (hadj : ∀ y ∈ T, ∃ x ∈ A, G.Adj x y) :
    h G T + 1 ≤ h G S := by
  have hd := dominates ha (subset_union_left (s₂ := T)) (by
    intro y hy
    obtain ⟨hyt, hyn⟩ := mem_sdiff.mp hy
    exact hadj _ ((mem_union.mp hyt).resolve_left hyn))
  have he : (A ∪ T) \ A = T := by
    ext y
    rw [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h,disjoint_left.mp hdis h⟩⟩
  rw [he] at hd
  exact hd.trans (h_mono G (union_subset haS ht))

private lemma mass_cover (G H : SimpleGraph V) (T : Finset V)
    (hcov : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y ∨ H.Adj x y) :
    T.card * T.card ≤ mass G T + mass H T + T.card := by
  classical
  have hm : mass Gᶜ T ≤ mass H T := by
    apply sum_le_sum
    intro x hx
    rw [deg_card, deg_card]
    apply card_le_card
    intro y hy
    obtain ⟨hyt, ha⟩ := mem_filter.mp hy
    rw [SimpleGraph.compl_adj] at ha
    exact mem_filter.mpr ⟨hyt,(hcov _ hx _ hyt ha.1).resolve_left ha.2⟩
  have := mass_add_compl G T
  omega

theorem two_six (G H : SimpleGraph V) (S : Finset V) (hc : S.card = 6)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y)
    (hg : h G S ≤ 2) (hh : h H S ≤ 3) : False := by
  classical
  obtain ⟨x,hx,hl⟩ := leaf (card_pos.mp (by omega : 0 < S.card)) hg
  have hxS := card_erase_add_one hx
  have hex : ∃ z ∈ S, G.Adj x z := by
    by_contra! hnon
    have hb := extend_minor H S {x} (S.erase x) (point H x)
      (singleton_subset_iff.mpr hx) (erase_subset _ _) (by simp) (by
        intro y hy
        obtain ⟨hn,hs⟩ := mem_erase.mp hy
        exact ⟨x, mem_singleton_self _, (hcov _ hx _ hs hn.symm).resolve_left (hnon _ hs)⟩)
    have hd := (two_colors G H (S.erase x) (fun _ ha _ hb =>
      hcov _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb))).trans
      (Nat.mul_le_mul ((h_mono G (erase_subset x S)).trans hg)
        (by omega : h H (S.erase x) ≤ 2))
    omega
  obtain ⟨z,hz,hxz⟩ := hex
  have hz' : z ∈ S.erase x := mem_erase.mpr ⟨hxz.ne.symm,hz⟩
  let T := (S.erase x).erase z
  have ht : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have htc : T.card = 4 := by
    have := card_erase_add_one hz'
    unfold T
    omega
  have hxT (y : V) (hy : y ∈ T) : H.Adj x y := by
    obtain ⟨hne,hsub⟩ := mem_erase.mp hy
    exact (hcov _ hx _ (ht hy) (mem_erase.mp hsub).1.symm).resolve_left
      (fun ha => hne (hl y (ht hy) ha z hz hxz))
  have hhT : h H T ≤ 2 := by
    have hm := extend_minor H S {x} T (point H x) (singleton_subset_iff.mpr hx)
      ht (by simp [T]) (fun y hy => ⟨x,mem_singleton_self _,hxT _ hy⟩)
    omega
  have hmass := mass_cover G H T (fun _ ha _ hb => hcov _ (ht ha) _ (ht hb))
  rw [htc] at hmass
  have hmH := forest_mass H T hhT
  have hmG := forest_mass G S hg
  have hm1 := mass_erase G hx
  have hm2 : mass G T + 2 * deg G (S.erase x) z = mass G (S.erase x) :=
    mass_erase G hz'
  have hdx : 0 < deg G S x := by
    rw [deg_card]
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hxz⟩⟩
  have hdz : deg G T z ≤ 1 := by
    have hsub := deg_mono G (erase_subset z (S.erase x)) z
    change deg G T z ≤ _ at hsub
    omega
  let B := T.filter (H.Adj z)
  have hbc : 3 ≤ B.card := by
    have hsub : T.filter (fun y => ¬ G.Adj z y) ⊆ B := by
      intro y hy
      obtain ⟨hyt,hn⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hyt,(hcov _ hz _ (ht hyt) (mem_erase.mp hyt).1.symm).resolve_left hn⟩
    have := card_le_card hsub
    have hsum := card_filter_add_card_filter_not (s := T) (G.Adj z)
    rw [deg_card] at hdz
    omega
  have hb : B ⊆ S := (filter_subset _ _).trans ht
  have hadj : ∃ u ∈ B, ∃ v ∈ B, H.Adj u v := by
    by_contra! hind
    have hcl := (clique_all G B (fun a ha b hb' hn =>
      (hcov _ (hb ha) _ (hb hb') hn).resolve_right (hind _ ha _ hb'))).trans
      ((h_mono G hb).trans hg)
    omega
  obtain ⟨u,hu,v,hv,huv⟩ := hadj
  have hne : (B.erase u |>.erase v).Nonempty := by
    apply card_pos.mp
    have := card_erase_add_one hu
    have := card_erase_add_one (mem_erase.mpr ⟨huv.ne.symm,hv⟩)
    omega
  obtain ⟨w,hw⟩ := hne
  obtain ⟨hwv,hwu,hw⟩ := (show w ≠ v ∧ w ≠ u ∧ w ∈ B by simpa [and_assoc] using hw)
  have hzu := (mem_filter.mp hu).2
  have hzv := (mem_filter.mp hv).2
  have hzw := (mem_filter.mp hw).2
  have hxu := hxT _ (mem_filter.mp hu).1
  have hxv := hxT _ (mem_filter.mp hv).1
  have hxw := hxT _ (mem_filter.mp hw).1
  have hcl : 3 ≤ h H {z,u,v} := by
    have hc' : ({z,u,v} : Finset V).card = 3 := by simp [hzu.ne,hzv.ne,huv.ne]
    rw [← hc']
    apply clique_all
    simp only [mem_insert, mem_singleton]
    rintro a (rfl|rfl|rfl) b (rfl|rfl|rfl) hn <;>
      first | contradiction | assumption | exact hzu.symm | exact hzv.symm | exact huv.symm
  have he := extend_minor H S {x,w} {z,u,v}
    (star H x {w} (by simpa using hxw)) (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr (hb hw)⟩)
    (insert_subset_iff.mpr ⟨hz,insert_subset_iff.mpr ⟨hb hu,singleton_subset_iff.mpr (hb hv)⟩⟩)
    (by simp [hxz.ne,hzw.ne.symm,hxu.ne,hxv.ne,hwu,hwv]) (by
      simp only [mem_insert,mem_singleton]
      rintro y (rfl|rfl|rfl)
      · exact ⟨w,Or.inr rfl,hzw.symm⟩
      · exact ⟨x,Or.inl rfl,hxu⟩
      · exact ⟨x,Or.inl rfl,hxv⟩)
  omega

end Hadwiger
