import Multi

namespace Hadwiger
open Finset
variable {V : Type*} [DecidableEq V]
variable {G H : SimpleGraph V} {S : Finset V}

private def StrictPair (G H : SimpleGraph V) (S : Finset V) :=
  2 ≤ h G S → 3 ≤ h H S → S.card < h G S * h H S

private lemma pair_smaller (a b x y n : ℕ) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (hx : x+1 ≤ a) (hy : y ≤ b) (he : a*b ≤ n+b) (hm : n ≤ x*y)
    (hs : 2 ≤ x → 3 ≤ y → n < x*y)
    (ht : 2 ≤ y → 3 ≤ x → n < y*x) :
    a = 3 ∧ b = 2 := by
  have h1 : a*b ≤ (x+1)*y + b := by nlinarith
  have ha' : a = x+1 := by
    by_contra hn
    have h2 : (x+2)*b ≤ a*b := Nat.mul_le_mul_right _ (by omega)
    nlinarith [Nat.mul_le_mul_left x hy]
  have hb' : y = b := by
    by_contra hn
    have hx' : 2 ≤ x := by omega
    nlinarith [Nat.mul_le_mul_left x (show y+1 ≤ b by omega)]
  have hn : n = x*y := by subst a; subst b; nlinarith
  rw [Nat.mul_comm y x] at ht
  omega

private lemma eq_block (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y)
    (hg : 3 ≤ h G S) (hh : 3 ≤ h H S) (he : h G S * h H S ≤ S.card)
    (ih : ∀ T ⊂ S, StrictPair G H T ∧ StrictPair H G T) :
    Obstruct G S (h H S) := by
  intro A hA ha hcard
  by_contra! hdom
  have hsub : S \ A ⊂ S := by
    obtain ⟨x,hx⟩ := ha.nonempty
    exact ⟨sdiff_subset,fun ht => (mem_sdiff.mp (ht (hA hx))).2 hx⟩
  have hm := two_colors G H (S \ A) (fun x hx y hy =>
    hc _ (hsub.1 hx) _ (hsub.1 hy))
  have hnm : h G S * h H S ≤ (S \ A).card + h H S := by
    rw [card_sdiff_of_subset hA]
    omega
  have ht := pair_smaller _ _ _ _ _ hg (by omega : 2 ≤ h H S)
    (dominates ha hA hdom) (h_mono H hsub.1) hnm hm (ih _ hsub).1 (ih _ hsub).2
  omega

private lemma eq_forest (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y)
    (hg : h G S = 2) (hh : 3 ≤ h H S) (he : h G S * h H S ≤ S.card)
    (ih : ∀ T ⊂ S, StrictPair G H T ∧ StrictPair H G T) :
    S.card = 6 := by
  have hne := card_pos.mp (show 0 < S.card by rw [hg] at he; omega)
  obtain ⟨x,hx,hl⟩ := leaf hne hg.le
  classical
  let A := insert x (S.filter (G.Adj x))
  have hsub : S \ A ⊂ S := ⟨sdiff_subset,fun ht =>
    (mem_sdiff.mp (ht hx)).2 (mem_insert_self _ _)⟩
  have hA : A ⊆ S := insert_subset hx (filter_subset _ _)
  have hn : A.card ≤ 2 := (card_insert_le ..).trans
    (Nat.succ_le_succ (card_le_one.mpr fun a ha b hb =>
      hl a (mem_filter.mp ha).1 (mem_filter.mp ha).2 b (mem_filter.mp hb).1 (mem_filter.mp hb).2))
  have hex : h H (S \ A) + 1 ≤ h H S := by
    have hx' : {x} ⊆ A := singleton_subset_iff.mpr (mem_insert_self _ _)
    have hrem : ({x} ∪ (S \ A)) \ ({x} : Finset V) = S \ A := by
      ext y
      by_cases hxy : y = x
      · simp [hxy,A]
      · simp [hxy]
    rw [←hrem]
    refine (dominates (point H x) (subset_union_left (s₂ := S \ A)) ?_).trans
      (h_mono H (union_subset (hx'.trans hA) hsub.1))
    · intro y hy
      obtain ⟨hy,hny⟩ := mem_sdiff.mp hy
      obtain ⟨hys,hya⟩ := mem_sdiff.mp ((mem_union.mp hy).resolve_left hny)
      exact ⟨x,mem_singleton_self _,(hc _ hx _ hys (fun he => hny (by simp [he]))).resolve_left
        (fun ha => hya (mem_insert_of_mem (mem_filter.mpr ⟨hys,ha⟩)))⟩
  have hm := two_colors H G (S \ A) (fun x hx y hy hne =>
    (hc _ (hsub.1 hx) _ (hsub.1 hy) hne).symm)
  have hnm : h H S * h G S ≤ (S \ A).card + h G S := by
    rw [Nat.mul_comm,card_sdiff_of_subset hA]
    omega
  have ht := pair_smaller _ _ _ _ _ hh hg.ge hex (h_mono G hsub.1) hnm hm
    (ih _ hsub).2 (ih _ hsub).1
  have := two_colors G H S hc
  rw [hg, ht.1] at he this
  omega

theorem strict_two (no_six : ∀ (G H : SimpleGraph V) (S : Finset V), S.card = 6 →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y) →
    h G S ≤ 2 → h H S ≤ 3 → False) (G H : SimpleGraph V) (S : Finset V)
    (hcov : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b ∨ H.Adj a b)
    (hg : 2 ≤ h G S) (hh : 3 ≤ h H S) : S.card < h G S * h H S := by
  classical
  induction S using Finset.strongInductionOn generalizing G H with
  | _ S ih =>
  by_contra! hb
  have hc' : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → H.Adj a b ∨ G.Adj a b :=
    fun a ha b hb hn => (hcov a ha b hb hn).symm
  have ih' (T) (ht : T ⊂ S) : StrictPair G H T ∧ StrictPair H G T :=
    ⟨ih T ht G H (fun a ha b hb' => hcov a (ht.1 ha) b (ht.1 hb')),
     ih T ht H G (fun a ha b hb' => hc' a (ht.1 ha) b (ht.1 hb'))⟩
  by_cases htwo : h G S = 2
  · have h6 := eq_forest hcov htwo hh hb ih'
    rw [htwo,h6] at hb
    exact no_six G H S h6 hcov htwo.le (by omega)
  have hp' : 3 ≤ h G S := by omega
  have hq' := hh
  have hi := eq_block hcov hp' hh hb ih'
  have hj := eq_block hc' hh hp' (by rwa [Nat.mul_comm]) (fun T ht => (ih' T ht).symm)
  have hne := card_pos.mp ((by positivity : 0 < h G S * h H S).trans_le hb)
  have hp := h_pos G hne
  have hq := h_pos H hne
  obtain ⟨x,hx⟩ := hne
  let U := (S.erase x).filter (G.Adj x)
  let W := (S.erase x).filter (fun y => ¬G.Adj x y)
  have hu := forced hx hcov hi hj hp hq (U := U)
    ((filter_subset _ _).trans (erase_subset _ _)) (fun _ h => (mem_filter.mp h).2) (by
      intro y hy hne hny
      exact (hcov x hx y hy hne.symm).resolve_left (fun he =>
        hny (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hy⟩,he⟩)))
  have hw := forced hx hc' hj hi hq hp (U := W)
    ((filter_subset _ _).trans (erase_subset _ _)) (by
      intro y hy
      obtain ⟨hey,hgy⟩ := mem_filter.mp hy
      obtain ⟨hne,hy⟩ := mem_erase.mp hey
      exact (hcov x hx y hy hne.symm).resolve_left hgy)
    (fun y hy hn hny => by
      by_contra no
      exact hny (mem_filter.mpr ⟨mem_erase.mpr ⟨hn,hy⟩,no⟩))
  have hsum : U.card + W.card = (S.erase x).card := card_filter_add_card_filter_not _
  have hc := (card_le_card (erase_subset x S)).trans (two_colors G H S hcov)
  generalize ha : h G S = a at *
  generalize hh : h H S = b at *
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq'
  rw [show 3+i-1 = i+2 by omega,show 3+j-1 = j+2 by omega] at hu hw
  nlinarith
end Hadwiger
