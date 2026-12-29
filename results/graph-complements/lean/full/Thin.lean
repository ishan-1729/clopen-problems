import ChooseGraph

open Finset Function
namespace CDV
variable {m h k : ℕ} {c : Paint m}

lemma pad (S : Finset (Fin m)) (hne : S.Nonempty) (hc : S.card ≤ h) :
    ∃ f : Fin h → Fin m, (∀ i, f i ∈ S) ∧ ∀ x ∈ S, ∃ i, f i = x := by
  have : Nonempty S := hne.to_subtype
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α:=↥S) (β:=Fin h) (by simpa)
  refine ⟨fun i => (invFun e i).val,fun _ => Subtype.property _,?_⟩
  intro x hx
  exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (leftInverse_invFun e.injective _)⟩

lemma thin (hc : Rect c h k) (b : Bool) (bad : Finset (Fin m) → Prop)
    (hb : ∀ S, bad S → S.Nonempty)
    (ht : ∀ S T, bad S → bad T → Disjoint S T → ∃ x ∈ S, ∃ y ∈ T, c (key x y) = b) :
    ∃ D : Finset (Fin m), D.card ≤ 2*k*h ∧
      ∀ S : Finset (Fin m), S.card ≤ h → Disjoint S D → ¬ bad S := by
  classical
  let fam := {A : Finset (Finset (Fin m)) |
    (∀ S ∈ A, bad S ∧ S.card ≤ h) ∧ ∀ S ∈ A, ∀ T ∈ A, S ≠ T → Disjoint S T}
  obtain ⟨A,hA,hm⟩ := (univ.filter (fun A => A ∈ fam)).exists_max_image card
    ⟨∅,by simp [fam]⟩
  obtain ⟨h1,h2⟩ := (mem_filter.mp hA).2
  have hsize : A.card < 2*k := by
    by_contra! hbig
    obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α:=Bool × Fin k) (β:=↥A) (by simpa)
    have fex (i : Bool × Fin k) := pad (e i).val (hb _ (h1 _ (e i).property).1)
      (h1 _ (e i).property).2
    choose f hf hsur using fex
    have dis (i j : Bool × Fin k) (hne : i ≠ j) : Disjoint (e i).val (e j).val :=
      h2 _ (e i).property _ (e j).property (fun h => hne (e.injective (Subtype.ext h)))
    have hfi (i j : Bool × Fin k) (a d : Fin h) (he : f i a = f j d) : i = j := by
      by_contra hn
      exact disjoint_left.mp (dis i j hn) (hf i a) (he.symm ▸ hf j d)
    have hs : sep (fun i => f (true,i)) (fun i => f (false,i)) := by
      exact ⟨fun i j a d he => congrArg Prod.snd (hfi (true,i) (true,j) a d he),
        fun i j a d he => congrArg Prod.snd (hfi (false,i) (false,j) a d he),
        fun i j a d he => Bool.noConfusion (congrArg Prod.fst (hfi (true,i) (false,j) a d he))⟩
    obtain ⟨i,j,hij⟩ := hc _ _ hs (!b)
    obtain ⟨x,hx,y,hy,he⟩ := ht _ _ (h1 _ (e (true,i)).property).1
      (h1 _ (e (false,j)).property).1 (dis _ _ (by simp))
    obtain ⟨a,rfl⟩ := hsur (true,i) x hx
    obtain ⟨d,rfl⟩ := hsur (false,j) y hy
    have eq := (hij a d).symm.trans he
    cases b <;> contradiction
  let D := A.biUnion id
  refine ⟨D,(card_biUnion_le_card_mul A id h (fun S hS => (h1 _ hS).2)).trans
    (Nat.mul_le_mul_right h hsize.le),?_⟩
  intro S hS hd hbad
  have hdis (T) (hT : T ∈ A) : Disjoint S T :=
    disjoint_left.mpr (fun _ hx hy => disjoint_left.mp hd hx (mem_biUnion.mpr ⟨T,hT,hy⟩))
  have hno : S ∉ A := by
    intro ha
    obtain ⟨x,hx⟩ := hb S hbad
    exact disjoint_left.mp (hdis _ ha) hx hx
  have hnew : insert S A ∈ fam := by
    constructor
    · simpa only [forall_mem_insert] using And.intro (And.intro hbad hS) h1
    intro T ht U hu hn
    rcases mem_insert.mp ht with eT|hT <;> rcases mem_insert.mp hu with eU|hU
    · exact (hn (eT.trans eU.symm)).elim
    · rw [eT]; exact hdis _ hU
    · rw [eU]; exact (hdis _ hT).symm
    · exact h2 _ hT _ hU hn
  have := hm _ (mem_filter.mpr ⟨mem_univ _,hnew⟩)
  rw [card_insert_of_notMem hno] at this
  omega

lemma plenty (hc : Rect c h k) (hh : 0 < h) (b : Bool)
    (D : Finset (Fin m)) (hm : D.card + k*h + 2*k ≤ m) :
    ∃ T : Finset (Fin m), T.card ≤ D.card + k ∧ D ⊆ T ∧
      ∀ x ∉ T, ∀ S : Finset (Fin m), S.card ≤ h →
        ∃ y ∉ D, y ∉ S ∧ c (key x y) = b := by
  let N (x : Fin m) := Dᶜ.filter (fun y => c (key x y) = b)
  let F := univ.filter (fun x => (N x).card ≤ h)
  have hl : F.card < k := by
    by_contra! hbig
    obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α:=Fin k) (β:=↥F) (by simpa)
    let L (i : Fin k) := (f i).val
    let W := D ∪ (univ.biUnion fun i => N (L i)) ∪ univ.image L
    have hw : W.card ≤ D.card + k*h + k := by
      have hh := card_biUnion_le_card_mul univ (fun i => N (L i)) h
        (fun i _ => (mem_filter.mp (f i).property).2)
      have hi : (univ.image L).card ≤ k := by simpa using card_image_le (s:=univ) (f:=L)
      simp only [card_univ,Fintype.card_fin] at hh
      exact (card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add_left hh _)) hi)
    obtain ⟨g⟩ := Embedding.nonempty_of_card_le (α:=Fin k) (β:=↥(Wᶜ))
      (by simp only [Fintype.card_fin,Fintype.card_coe,card_compl]; omega)
    have hout (j) := mem_compl.mp (g j).property
    have hs : sep (h:=h) (fun i _ => L i) (fun j _ => (g j).val) := by
      refine ⟨fun _ _ _ _ he => f.injective (Subtype.ext he),
        fun _ _ _ _ he => g.injective (Subtype.ext he),?_⟩
      intro i j _ _ he
      exact hout j (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,he⟩))
    obtain ⟨i,j,hij⟩ := hc _ _ hs b
    have hD : (g j).val ∉ D := fun he => hout j (mem_union_left _ (mem_union_left _ he))
    have he : (g j).val ∈ N (L i) := mem_filter.mpr
      ⟨mem_compl.mpr hD,hij ⟨0,hh⟩ ⟨0,hh⟩⟩
    exact hout j (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)))
  refine ⟨D ∪ F,(card_union_le _ _).trans (Nat.add_le_add_left hl.le _),subset_union_left,?_⟩
  intro x hx S hS
  by_contra! he
  have hs : N x ⊆ S := by
    intro y hy
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    by_contra hn
    exact he y (mem_compl.mp h1) hn h2
  exact hx (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(card_le_card hs).trans hS⟩))

end CDV
