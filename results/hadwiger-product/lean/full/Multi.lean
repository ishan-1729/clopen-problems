import Dense
import Estimates

/-! Reduction of the multicolour bound to density, arithmetic and independent sets. -/
namespace Hadwiger
open Finset
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
set_option linter.unusedSectionVars false

theorem clique_all (G : SimpleGraph V) (S : Finset V)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) : S.card ≤ h G S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    have hm := dominates (point G x) (singleton_subset_iff.mpr (mem_insert_self x U)) (by
      intro y hy
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      exact ⟨x,mem_singleton_self _,hcov _ (mem_insert_self _ _) _ hy
        (by intro h; subst y; simp at hn)⟩)
    have he : insert x U \ ({x} : Finset V) = U := by ext y; by_cases he : y = x <;> simp [he,hx]
    rw [he] at hm
    rw [card_insert_of_notMem hx]
    exact (Nat.succ_le_succ (ih (fun _ ha _ hb =>
      hcov _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb)))).trans hm

theorem covered_mass (G : SimpleGraph V) (S : Finset V)
    (F : ι → SimpleGraph V) (J : Finset ι)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ j ∈ J, (F j).Adj x y) :
    mass G S ≤ ∑ j ∈ J, mass (F j) S := by
  classical
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  simp only [deg_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro y hy
  by_cases he : G.Adj x y
  · obtain ⟨j,hj,hadj⟩ := hcov x hx y hy he
    have h := single_le_sum (s := J) (f := fun i => if (F i).Adj x y then 1 else (0 : ℕ))
      (fun i _ => Nat.zero_le _) hj
    simpa [hadj,he] using h
  · simp [he]

private lemma sum_vs_prod (v : ι → ℕ) (J : Finset ι)
    (h : ∀ i ∈ J, 4 ≤ v i) (hne : J.Nonempty) :
    4 ≤ ∏ i ∈ J, v i ∧ ∑ i ∈ J, v i ≤ ∏ i ∈ J, v i := by
  induction J using Finset.induction_on with
  | empty => simp at hne
  | @insert j J hj ih =>
    have hv := h j (mem_insert_self _ _)
    rw [prod_insert hj,sum_insert hj]
    rcases J.eq_empty_or_nonempty with he|hne
    · simp [he,hv]
    · obtain ⟨hp,hs⟩ := ih (fun i hi => h i (mem_insert_of_mem hi)) hne
      constructor <;> nlinarith

private lemma rest_bound (v : ι → ℕ) (J : Finset ι) (a : ℕ)
    (bsq : ∀ h, bound h ≤ h*h)
    (h : ∀ i ∈ J, 4 ≤ v i) (hu : ∀ i ∈ J, v i ≤ a) (hne : J.Nonempty) :
    let b := ∏ i ∈ J, v i
    4 ≤ b ∧ (b < 16 → b ≤ a) ∧
    ∑ i ∈ J, bound (v i) ≤ (if b < 16 then bound b else a*b) := by
  intro b
  obtain ⟨hp,hs⟩ := sum_vs_prod v J h hne
  refine ⟨hp,?_⟩
  by_cases hb : b < 16
  · obtain ⟨j,hj⟩ := hne
    have he : J.erase j = ∅ := by
      by_contra hn
      have ht := (sum_vs_prod v (J.erase j) (fun i hi => h i (mem_erase.mp hi).2)
        (nonempty_iff_ne_empty.mpr hn)).1
      have hmul := Nat.mul_le_mul (h j hj) ht
      rw [mul_prod_erase J v hj] at hmul
      exact (not_lt.mpr hmul) hb
    have hv : b = v j := by unfold b; rw [←mul_prod_erase J v hj,he,prod_empty,mul_one]
    rw [ite_eq_left hb,←add_sum_erase J (fun i => bound (v i)) hj,he,sum_empty,add_zero,hv]
    exact ⟨fun _ => hu j hj, le_rfl⟩
  · rw [ite_eq_right hb]
    refine ⟨fun hlt => (hb hlt).elim,?_⟩
    calc
      _ ≤ ∑ i ∈ J, a * v i := sum_le_sum fun i hi =>
        (bsq _).trans (Nat.mul_le_mul_right _ (hu i hi))
      _ = a * ∑ i ∈ J, v i := (mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left a hs

theorem heavy_gap (F : ι → SimpleGraph V) (J : Finset ι) (S : Finset V)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i ∈ J, (F i).Adj x y)
    (hl : ∀ i ∈ J, 4 ≤ h (F i) S)
    (hm : ∀ i ∈ J, mass (F i) S < bound (h (F i) S) * S.card) :
    S.card ≤ ∏ i ∈ J, h (F i) S ∧
    (3 ≤ J.card → S.card < ∏ i ∈ J, h (F i) S) := by
  let v (i : ι) := h (F i) S
  rcases J.eq_empty_or_nonempty with rfl|hj
  · rw [prod_empty]
    refine ⟨?_,by simp⟩
    exact card_le_one.mpr fun x hx y hy => by
      by_contra hn
      obtain ⟨i,hi,_⟩ := hcov x hx y hy hn
      exact notMem_empty _ hi
  obtain ⟨p,hp,hmax⟩ := exists_max_image J v hj
  let U := J.erase p
  have hp' : v p * (∏ i ∈ U, v i) = ∏ i ∈ J, v i := mul_prod_erase J v hp
  change S.card ≤ ∏ i ∈ J, v i ∧ (3 ≤ J.card → S.card < ∏ i ∈ J, v i)
  rw [←hp']
  have hc : ∀ x ∈ S, ∀ y ∈ S, (F p)ᶜ.Adj x y → ∃ i ∈ U, (F i).Adj x y := by
    intro x hx y hy he
    obtain ⟨hn,he⟩ := ((F p).compl_adj _ _).mp he
    obtain ⟨i,hi,ha⟩ := hcov x hx y hy hn
    exact ⟨i,mem_erase.mpr ⟨by rintro rfl; contradiction,hi⟩,ha⟩
  have hu_card : U.card + 1 = J.card := card_erase_add_one hp
  rcases U.eq_empty_or_nonempty with hu|hu
  · rw [hu,prod_empty,mul_one]
    rw [hu,card_empty] at hu_card
    refine ⟨?_,by omega⟩
    apply clique_all
    intro x hx y hy hn
    by_contra he
    obtain ⟨i,hi,_⟩ := hc x hx y hy (((F p).compl_adj _ _).mpr ⟨hn,he⟩)
    simp [hu] at hi
  obtain ⟨q,hq,hqmax⟩ := exists_max_image U v hu
  let T := U.erase q
  have hq' : v q * (∏ i ∈ T, v i) = ∏ i ∈ U, v i := mul_prod_erase U v hq
  rw [←hq',←Nat.mul_assoc]
  have ht_card : T.card + 1 = U.card := card_erase_add_one hq
  rcases T.eq_empty_or_nonempty with ht|ht
  · rw [ht,prod_empty,mul_one]
    rw [ht,card_empty] at ht_card
    refine ⟨?_,by omega⟩
    apply two_colors
    intro x hx y hy hn
    by_cases he : (F p).Adj x y
    · exact Or.inl he
    obtain ⟨i,hi,hxy⟩ := hc x hx y hy (((F p).compl_adj _ _).mpr ⟨hn,he⟩)
    have heq : i = q := by
      by_contra hne
      have hi' : i ∈ T := mem_erase.mpr ⟨hne,hi⟩
      simp [ht] at hi'
    exact Or.inr (heq ▸ hxy)
  let b := ∏ i ∈ T, v i
  have hus : U ⊆ J := erase_subset _ _
  have hts : T ⊆ U := erase_subset _ _
  obtain ⟨hb,hba,hr⟩ := rest_bound v T (v q) bound_sq
    (fun i hi => hl _ (hus (hts hi))) (fun i hi => hqmax _ (hts hi)) ht
  have hm' : mass (F p)ᶜ S < S.card * (bound (v q) + rest (v q) b) := by
    calc
      _ ≤ ∑ i ∈ U, mass (F i) S := covered_mass _ S F U hc
      _ < ∑ i ∈ U, bound (v i)*S.card :=
        sum_lt_sum_of_nonempty hu fun _ hi => hm _ (hus hi)
      _ = (bound (v q) + ∑ i ∈ T, bound (v i)) * S.card := by
        rw [←sum_mul,←add_sum_erase U (fun i => bound (v i)) hq]
      _ ≤ _ := by
        rw [Nat.mul_comm S.card]
        exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hr _)
  suffices S.card < v p * v q * b from ⟨this.le,fun _ => this⟩
  by_contra! hn
  rcases estimates_equal (v p) (v q) b S.card (hl _ (hus hq)) hb (hmax _ (hus hq)) hba hn
      with hest | ⟨d,l,hpow,hest⟩
  · have hmain : mass (F p) S < bound (v p) * S.card := hm _ hp
    have hsum := mass_add_compl (F p) S
    have ha := Nat.mul_le_mul_right S.card (show
      bound (v p) + (bound (v q) + rest (v q) b) + 1 ≤ S.card from hest)
    rw [Nat.mul_comm S.card] at hm'
    rw [add_mul,add_mul,one_mul] at ha
    omega
  · exact (Nat.lt_irrefl (v p)) (dense (F p) S _ _ d l hm' hpow hest)

theorem assemble (F : ι → SimpleGraph V) (J : Finset ι) (S : Finset V)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i ∈ J, (F i).Adj x y)
    (hsmall : ∀ (G : SimpleGraph V) (S : Finset V), h G S ≤ 3 →
      ∃ T ⊆ S, S.card ≤ h G S * T.card ∧ ∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y)
    (hbound : ∀ (G : SimpleGraph V) (S : Finset V), 3 ≤ h G S →
      mass G S < bound (h G S) * S.card) :
    S.card ≤ ∏ i ∈ J, h (F i) S := by
  induction J using Finset.strongInductionOn generalizing S with
  | _ J ih =>
    by_cases hall : ∀ i ∈ J, 4 ≤ h (F i) S
    · exact (heavy_gap F J S hcov hall (fun i hi => hbound _ _ ((by decide : 3 ≤ 4).trans (hall i hi)))).1
    push Not at hall
    obtain ⟨i,hi,hl⟩ := hall
    obtain ⟨T,ht,hs,hind⟩ := hsmall (F i) S (by omega)
    have hcov' : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ j ∈ J.erase i, (F j).Adj x y := by
      intro x hx y hy hn
      obtain ⟨j,hj,he⟩ := hcov x (ht hx) y (ht hy) hn
      exact ⟨j,mem_erase.mpr ⟨fun heq => hind x hx y hy (heq ▸ he),hj⟩,he⟩
    rw [←mul_prod_erase J _ hi]
    exact hs.trans (Nat.mul_le_mul_left _ ((ih _ (erase_ssubset hi) T hcov').trans
      (prod_le_prod fun j _ => h_mono (F j) ht)))

#print axioms assemble
end Hadwiger
