import Product
import EqualityMany
import TwoSix
import PathsFour

namespace Hadwiger
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-- Three or more nonempty pieces give strict inequality. -/
theorem strict_many (F : ι → SimpleGraph V) (J : Finset ι) (S : Finset V)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i ∈ J, (F i).Adj x y)
    (hne : ∀ i ∈ J, 2 ≤ h (F i) S) (hc : 3 ≤ J.card) :
    S.card < ∏ i ∈ J, h (F i) S :=
  strict_many_aux two_six forest_mass mass_lt_bound F J S hcov (fun i => h (F i) S)
    hne (fun _ _ => le_rfl) hc

/-- Indices of the pieces containing at least one edge on S. -/
noncomputable def active (F : ι → SimpleGraph V) (J : Finset ι) (S : Finset V) :=
  J.filter (fun i => 2 ≤ h (F i) S)

omit [DecidableEq ι] in
lemma mem_active (F : ι → SimpleGraph V) (J : Finset ι) (S : Finset V) (i : ι) :
    i ∈ active F J S ↔ i ∈ J ∧ ∃ x ∈ S, ∃ y ∈ S, (F i).Adj x y := by
  rw [active,mem_filter]
  constructor
  · rintro ⟨hi,hg⟩
    refine ⟨hi,?_⟩
    by_contra! hbad
    have hle : h (F i) S ≤ 1 := by
      apply h_le
      intro M hm
      apply card_le_one.mpr
      intro A ha B hb
      by_contra hn
      obtain ⟨x,hx,y,hy,he⟩ := (hm.pairs _ ha _ hb hn).2
      exact hbad x (hm.contained _ ha hx) y (hm.contained _ hb hy) he
    omega
  · rintro ⟨hi,x,hx,y,hy,he⟩
    exact ⟨hi,h_two hx hy he⟩

theorem equality_iff (F : ι → SimpleGraph V) (J : Finset ι) (S : Finset V) (hn : 2 ≤ S.card)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃! i, i ∈ J ∧ (F i).Adj x y) :
    (∏ i ∈ J, h (F i) S) = S.card ↔
    (active F J S).card = 1 ∨
    (S.card = 4 ∧ ∃ i j, i ≠ j ∧ active F J S = {i,j} ∧
      ∃ a b c d : V, S = {a,b,c,d} ∧ (F i).Adj a b ∧ (F i).Adj b c ∧ (F i).Adj c d ∧
      (F j).Adj c a ∧ (F j).Adj a d ∧ (F j).Adj d b) := by
  let K := active F J S
  have hs : K ⊆ J := filter_subset _ _
  have hk (i) (hi : i ∈ K) : 2 ≤ h (F i) S := (mem_filter.mp hi).2
  have he : ∏ i ∈ K, h (F i) S = ∏ i ∈ J, h (F i) S := by
    apply prod_subset hs
    intro i hi hni
    have hp := h_pos (F i) (card_pos.mp (by omega : 0 < S.card))
    by_contra hne
    exact hni (mem_filter.mpr ⟨hi,by omega⟩)
  rw [←he]
  have hcov' : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i ∈ K, (F i).Adj x y := by
    intro x hx y hy hn
    obtain ⟨i,⟨hi,hg⟩,_⟩ := hcov x hx y hy hn
    exact ⟨i,mem_filter.mpr ⟨hi,h_two hx hy hg⟩,hg⟩
  have hlow := cover_product F K S hcov'
  constructor
  · intro hprod
    have hc : K.card ≤ 2 := by
      by_contra! hbig
      have hstrict := strict_many F K S hcov' hk hbig
      omega
    rcases K.eq_empty_or_nonempty with he|hne
    · rw [he,prod_empty] at hlow
      omega
    by_cases h1 : K.card = 1
    · exact Or.inl h1
    obtain ⟨i,hi⟩ := hne
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (K.erase i).card = 1 by
      have := card_erase_add_one hi
      omega)
    have hji := mem_erase.mp (show j ∈ K.erase i by simp [hj])
    have hp := hk i hi
    have hq := hk j hji.2
    have heK : K = {i,j} := by rw [←hj,insert_erase hi]
    have pairs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (F i).Adj x y ∨ (F j).Adj x y := by
      intro x hx y hy hxy
      obtain ⟨k,hk,hg⟩ := hcov' x hx y hy hxy
      rw [heK,mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact Or.inl hg
      · exact Or.inr hg
    rw [←mul_prod_erase K _ hi,hj,prod_singleton] at hprod
    have hup : h (F i) S ≤ 2 := by
      by_contra! hbig
      have he' := strict_two two_six (F j) (F i) S
        (fun x hx y hy hxy => (pairs x hx y hy hxy).symm) hq hbig
      rw [Nat.mul_comm] at he'
      omega
    have huq : h (F j) S ≤ 2 := by
      by_contra! hbig
      have := strict_two two_six (F i) (F j) S pairs hp hbig
      omega
    rw [hup.antisymm hp,huq.antisymm hq] at hprod
    have h4 : S.card = 4 := by omega
    exact Or.inr ⟨h4,i,j,hji.1.symm,heK,paths_four _ _ _ h4 pairs hup huq⟩
  · rintro (h1|⟨h4,i,j,hne,hk',a,b,c,d,heS,hab,hbc,hcd,hca,had,hdb⟩)
    · obtain ⟨i,hi⟩ := card_eq_one.mp h1
      apply le_antisymm _ hlow
      change K = {i} at hi
      rw [hi,prod_singleton]
      exact h_card _ _
    · change K = {i,j} at hk'
      have hi : i ∈ J := hs (by simp [hk'])
      have hj : j ∈ J := hs (by simp [hk'])
      have disj {x y} (hx : x ∈ S) (hy : y ∈ S)
          (h₁ : (F i).Adj x y) (h₂ : (F j).Adj x y) : False :=
        hne ((hcov _ hx _ hy h₁.ne).unique ⟨hi,h₁⟩ ⟨hj,h₂⟩)
      have ha : a ∈ S := by simp [heS]
      have hb : b ∈ S := by simp [heS]
      have hc : c ∈ S := by simp [heS]
      have hd : d ∈ S := by simp [heS]
      have h₁ := path_h (F i) S a b c d heS hab (fun h => disj ha hc h hca.symm)
        (fun h => disj ha hd h had) (fun h => disj hb hd h hdb.symm)
      have hr : S = {c,a,d,b} := by
        rw [heS]
        ext x
        simp only [mem_insert,mem_singleton]
        tauto
      have h₂ := path_h (F j) S c a d b hr hca (disj hc hd hcd)
        (disj hc hb hbc.symm) (disj ha hb hab)
      rw [hk',prod_insert (by simp [hne]),prod_singleton,h₁,h₂,h4]
      decide

#print axioms equality_iff
end Hadwiger
