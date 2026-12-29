import ScaleKeep

namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    {r : V → V} {ε η : ℝ} {K b : ℕ}
set_option linter.unusedSectionVars false

private theorem deleted_roots {F : Finset (Finset V)}
    (hdis : ∀ T ∈ F, ∀ S ∈ F, T ≠ S → Disjoint T S)
    (hT : ∀ T ∈ F, T ⊆ roots r ∧ 2 ≤ T.card)
    (r' : V → V) (hr : ∀ i, r' i ∈ roots r)
    (ha : ∀ T ∈ F, ∃ a ∈ T, ∀ i, r' i ∈ T → r' i = a) :
    (roots r').card + F.card ≤ (roots r).card := by
  classical
  have hmiss (T : Finset V) (ht : T ∈ F) : ∃ x ∈ T, x ∉ roots r' := by
    obtain ⟨a,_,h⟩ := ha T ht
    by_contra! he
    have sub : T ⊆ {a} := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp (he x hx)
      exact mem_singleton.mpr (h i hx)
    have h1 := card_le_card sub
    rw [card_singleton] at h1
    exact (not_lt_of_ge h1) (hT T ht).2
  let d : F → V := fun T => (hmiss T.val T.property).choose
  have hd (T : F) : d T ∈ T.val ∧ d T ∉ roots r' :=
    (hmiss T.val T.property).choose_spec
  have hinj : Function.Injective d := by
    intro T S he
    by_contra hn
    exact disjoint_left.mp (hdis _ T.property _ S.property (fun hh => hn (Subtype.ext hh)))
      (hd T).1 (he.symm ▸ (hd S).1)
  have hsep : Disjoint (roots r') (univ.image d) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨T,_,rfl⟩ := mem_image.mp hy
    exact (hd T).2 hx
  have hsub : roots r' ∪ univ.image d ⊆ roots r := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hr i
    · obtain ⟨T,_,rfl⟩ := mem_image.mp h
      exact (hT _ T.property).1 (hd T).1
  simpa only [card_union_of_disjoint hsep,card_image_of_injective _ hinj,
    card_univ,Fintype.card_coe] using card_le_card hsub

private theorem block_cap (hn : Normal M r b ε)
    (T : Finset V) (ht : T.card ≤ K) : (block r T).card ≤ K*b := by
  have he : block r T = T.biUnion (fiber r) := by
    ext i
    simp
  rw [he]
  exact (card_biUnion_le_card_mul _ _ b (fun i _ => hn.cap i)).trans
    (Nat.mul_le_mul_right _ ht)

def admissible_piece (M : Matrix V V ℝ) (r : V → V) (η : ℝ)
    (T : Finset V) (a : V) (w : V → ℝ) : Prop :=
    a ∈ T ∧ (∀ i ∈ block r T, 0 < w i) ∧
    (∀ i ∈ block r T, (∑ j ∈ block r T, scaled M w i j) = if i=a then 1 else 0) ∧
    (∀ (x : V → ℝ) i, i ∈ block r T → (x i - x a)^2 ≤ η^2 * lap (scaled M w) (block r T) x)

private theorem single_piece (hn : Normal M r b η) (i : V) :
    admissible_piece M r η {r i} (r i) (fun _ => 1) := by
  have he : block r {r i} = fiber r (r i) := by ext j; simp
  have hw : scaled M (fun _ => 1) = M := by ext; simp
  unfold admissible_piece
  rw [he,hw]
  refine ⟨mem_singleton_self _,fun _ _ => one_pos,?_,?_⟩
  · intro j hj
    simpa only [mem_fiber.mp hj] using hn.rows j
  · intro x j hj
    simpa only [mem_fiber.mp hj] using hn.osc x j

theorem glue (hn : Normal M r b ε) (hε : 0 < ε) (hle : ε ≤ η)
    (hK : 1 ≤ K) (F : Finset (Finset V))
    (hd : ∀ T ∈ F, ∀ S ∈ F, T ≠ S → Disjoint T S)
    (hf : ∀ T ∈ F, T ⊆ roots r ∧ 2 ≤ T.card ∧ T.card ≤ K)
    (hl : ∀ T ∈ F, ∃ a w, admissible_piece M r η T a w) :
    ∃ (s : V → ℝ) (r' : V → V), (∀ i, 0 < s i) ∧ Normal (scaled M s) r' (K*b) η ∧
      (roots r').card + F.card ≤ (roots r).card := by
  classical
  let pick := fun u : V => if h : ∃ T ∈ F, u ∈ T then h.choose else {u}
  have select (T : Finset V) (ht : T ∈ F) (u : V) (hu : u ∈ T) : pick u = T := by
    have h : ∃ T ∈ F, u ∈ T := ⟨T,ht,hu⟩
    have he : h.choose = T := by
      by_contra hn
      exact disjoint_left.mp (hd _ h.choose_spec.1 T ht hn) h.choose_spec.2 hu
    simp [pick,h,he]
  have alt (u : V) : pick u = {u} ∨ pick u ∈ F ∧ u ∈ pick u := by
    unfold pick
    split
    · rename_i h
      exact .inr h.choose_spec
    · exact .inl rfl
  have belongs (u : V) : u ∈ pick u := by
    rcases alt u with h|h
    · rw [h]; simp
    · exact h.2
  have const (u v : V) (h : v ∈ pick u) : pick v = pick u := by
    rcases alt u with h'|h'
    · rw [h',mem_singleton] at h; rw [h]
    · exact select _ h'.1 _ h
  let P := fun i : V => pick (r i)
  have good (i : V) : P i ⊆ roots r ∧ (P i).card ≤ K ∧
      ∃ a w, admissible_piece M r η (P i) a w := by
    unfold P
    rcases alt (r i) with h|h
    · rw [h]
      exact ⟨singleton_subset_iff.mpr (root_mem r i),by simpa using hK,
        r i,fun _ => 1,single_piece (hn.weaken hε hle) i⟩
    · exact ⟨(hf _ h.1).1,(hf _ h.1).2.2,hl _ h.1⟩
  let G := Set.range P
  let c : V → G := fun i => ⟨P i,i,rfl⟩
  have allgood (T : G) : ∃ a w, admissible_piece M r η T.val a w := by
    obtain ⟨i,hi⟩ := T.property
    rw [← hi]
    exact (good i).2.2
  choose a w hw using allgood
  let r' := fun i => a (c i)
  let s := fun i => w (c i) i
  have hmem (i : V) : r' i ∈ P i := (hw (c i)).1
  have hr' (i : V) : r' i ∈ roots r := (good i).1 (hmem i)
  have hc (i j : V) (hj : j ∈ block r (P i)) : c j = c i :=
    Subtype.ext (const (r i) (r j) (mem_block.mp hj))
  have hri (i : V) : pick (r' i) = P i := const (r i) _ (hmem i)
  have hid (i : V) : r' (r' i) = r' i := by
    have hh : c (r' i) = c i := Subtype.ext (by
      change pick (r (r' i)) = P i
      rw [hn.fix (hr' i),hri])
    exact congrArg a hh
  have hfilter (i : V) : fiber r' (r' i) = block r (P i) := by
    ext j
    rw [mem_fiber]
    refine ⟨fun h => ?_,fun h => congrArg a (hc i j h)⟩
    have he : P j = P i := (hri j).symm.trans ((congrArg pick h).trans (hri i))
    rw [← he,mem_block]
    exact belongs _
  have hi (i : V) : i ∈ block r (P i) := mem_block.mpr (belongs _)
  have same (i j k : V) (hj : j ∈ block r (P i)) (hk : k ∈ block r (P i)) :
      scaled M s j k = scaled M (w (c i)) j k := by
    simp only [scaled_apply,s,hc i j hj,hc i k hk]
  refine ⟨s,r',fun i => (hw (c i)).2.1 i (hi i),⟨hid,?_,?_,?_⟩,?_⟩
  · intro u
    by_cases h : (fiber r' u).Nonempty
    · obtain ⟨i,hi'⟩ := h
      rw [← mem_fiber.mp hi',hfilter]
      exact block_cap hn _ (good i).2.1
    · simp [not_nonempty_iff_eq_empty.mp h]
  · intro i
    rw [hfilter,sum_congr rfl (fun j hj => same i i j (hi i) hj)]
    exact (hw (c i)).2.2.1 i (hi i)
  · intro x i
    rw [hfilter]
    have hlap : lap (scaled M s) (block r (P i)) x =
        lap (scaled M (w (c i))) (block r (P i)) x := by
      refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
      rw [same i j k hj hk]
    rw [hlap]
    exact (hw (c i)).2.2.2 x i (hi i)
  · refine deleted_roots hd (fun T ht => ⟨(hf T ht).1,(hf T ht).2.1⟩) r' hr' ?_
    intro T ht
    obtain ⟨i,hi'⟩ := card_pos.mp (show 0 < T.card from lt_of_lt_of_le (by decide) (hf T ht).2.1)
    have he : P i = T := by
      unfold P
      rw [hn.fix ((hf T ht).1 hi'),select T ht i hi']
    refine ⟨r' i,he ▸ hmem i,?_⟩
    intro j hj
    exact congrArg a (show c j = c i from Subtype.ext
      ((hri j).symm.trans ((select T ht _ hj).trans he.symm)))

end CDV
