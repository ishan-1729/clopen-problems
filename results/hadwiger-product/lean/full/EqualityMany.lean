import Equality2
import Small

namespace Hadwiger
open Finset
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

private lemma top_mass (S : Finset V) :
    mass ⊤ S + S.card = S.card*S.card := by
  have ht : mass ⊥ S = 0 := by simp [mass,deg]
  simpa [ht] using mass_add_compl (⊤ : SimpleGraph V) S

private lemma double_caps (G H : SimpleGraph V) (S : Finset V)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y)
    (s : ∀ (G H : SimpleGraph V) (S : Finset V), S.card = 6 →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y) →
      h G S ≤ 2 → h H S ≤ 3 → False)
    (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hg : h G S ≤ a) (hh : h H S ≤ b)
    (he : a*b ≤ S.card) : a = 2 ∧ b = 2 := by
  have hle := two_colors G H S hcov
  have hga : h G S = a := by
    exact hg.antisymm (Nat.le_of_mul_le_mul_right
      (he.trans (hle.trans (Nat.mul_le_mul_left _ hh))) (by omega))
  have hhb : h H S = b := by
    rw [hga] at hle
    exact hh.antisymm (Nat.le_of_mul_le_mul_left (he.trans hle) (by omega))
  subst a b
  constructor
  · by_contra hn
    have hs := strict_two s H G S (fun x hx y hy hne => (hcov x hx y hy hne).symm)
      hb (by omega)
    rw [Nat.mul_comm] at hs
    omega
  · by_contra hn
    have := strict_two s G H S hcov ha (by omega)
    omega

theorem strict_many_aux
    (s : ∀ (G H : SimpleGraph V) (S : Finset V), S.card = 6 →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y) →
      h G S ≤ 2 → h H S ≤ 3 → False)
    (fm : ∀ (G : SimpleGraph V) (S : Finset V), h G S ≤ 2 → mass G S ≤ 2*(S.card-1))
    (hbound : ∀ (G : SimpleGraph V) (S : Finset V), 3 ≤ h G S →
      mass G S < bound (h G S) * S.card)
    (F : ι → SimpleGraph V) (J : Finset ι) (S : Finset V)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i ∈ J, (F i).Adj x y)
    (b : ι → ℕ) (hb : ∀ i ∈ J, 2 ≤ b i) (hcap : ∀ i ∈ J, h (F i) S ≤ b i)
    (hc : 3 ≤ J.card) : S.card < ∏ i ∈ J, b i := by
  induction J using Finset.strongInductionOn generalizing S with
  | _ J ih =>
  by_cases hall : ∀ i ∈ J, 4 ≤ h (F i) S
  · exact lt_of_lt_of_le ((heavy_gap F J S hcov hall fun i hi =>
      hbound _ _ ((by decide : 3 ≤ 4).trans (hall i hi))).2 hc) (prod_le_prod hcap)
  push Not at hall
  obtain ⟨i,hi,hlo⟩ := hall
  obtain ⟨T,ht,hs,hind⟩ := small_independent (F i) S (by omega)
  let U := J.erase i
  have hu : U ⊂ J := erase_ssubset hi
  have hc' : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ j ∈ U, (F j).Adj x y := by
    intro x hx y hy hn
    obtain ⟨j,hj,he⟩ := hcov x (ht hx) y (ht hy) hn
    exact ⟨j,mem_erase.mpr ⟨fun heq => hind x hx y hy (heq ▸ he),hj⟩,he⟩
  have hcap' : ∀ j ∈ U, h (F j) T ≤ b j :=
    fun j hj => (h_mono _ ht).trans (hcap j (hu.1 hj))
  have hbi := hb i hi
  have hbig : S.card ≤ b i*T.card := hs.trans (Nat.mul_le_mul_right _ (hcap i hi))
  rw [←mul_prod_erase J b hi]
  by_contra! hn
  have hT : ∏ j ∈ U, b j ≤ T.card := Nat.le_of_mul_le_mul_left (hn.trans hbig) (by omega)
  by_cases hmany : 3 ≤ U.card
  · exact (ih U hu T hc' (fun j hj => hb _ (hu.1 hj)) hcap' hmany).not_ge hT
  have hu_card : U.card+1 = J.card := card_erase_add_one hi
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < U.card by omega)
  have hh := card_erase_add_one hp
  obtain ⟨q,hq⟩ := card_eq_one.mp (show (U.erase p).card = 1 by omega)
  have hqu : q ∈ U := (mem_erase.mp (show q ∈ U.erase p by rw [hq]; simp)).2
  have hp' := hu.1 hp
  have hq' := hu.1 hqu
  have htprod : ∏ j ∈ U, b j = b p * b q := by
    rw [←mul_prod_erase U b hp,hq,prod_singleton]
  rw [htprod] at hT
  have hcov2 : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (F p).Adj x y ∨ (F q).Adj x y := by
    intro x hx y hy hxy
    obtain ⟨j,hj,he⟩ := hc' x hx y hy hxy
    by_cases heq : j = p
    · exact Or.inl (heq ▸ he)
    have hj' : j ∈ U.erase p := mem_erase.mpr ⟨heq,hj⟩
    rw [hq,mem_singleton] at hj'
    exact Or.inr (hj' ▸ he)
  obtain ⟨hbp,hbq⟩ := double_caps _ _ _ hcov2 s _ _ (hb p hp') (hb q hq')
    (hcap' p hp) (hcap' q hqu) hT
  change b i * (∏ j ∈ U, b j) ≤ S.card at hn
  rw [htprod,hbp,hbq] at hn
  have hm := covered_mass (⊤ : SimpleGraph V) S F J
    (fun x hx y hy he => hcov x hx y hy he.ne)
  rw [←add_sum_erase J _ hi] at hm
  change mass ⊤ S ≤ mass (F i) S + ∑ j ∈ U, mass (F j) S at hm
  rw [←add_sum_erase U _ hp,hq,sum_singleton] at hm
  have hmp := fm (F p) S ((hcap p hp').trans hbp.le)
  have hmq := fm (F q) S ((hcap q hq').trans hbq.le)
  have he := top_mass S
  by_cases hlow : h (F i) S ≤ 2
  · have hmi := fm (F i) S hlow
    nlinarith [Nat.sub_le S.card 1]
  · have hmi := hbound (F i) S (by omega)
    rw [show h (F i) S = 3 by omega,show bound 3 = 4 by decide] at hmi
    have := hcap i hi
    nlinarith [Nat.sub_le S.card 1]

end Hadwiger
