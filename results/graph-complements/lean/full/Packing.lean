import Anchors
import StopEnergy

namespace CDV
open Finset

private theorem thresholds (K : ℕ) (D δ : ℝ) (hD : 1 ≤ D) (hd : 0 < δ)
    (goal : ℝ → ℝ) (hg : ∀ t, 0 < t → t ≤ 1 → 0 < goal t) :
    ∃ τ : ℕ → ℝ, Antitone τ ∧ (∀ n, 0 < τ n ∧ τ n ≤ 1) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ K → ∃ s : ℝ, 0 < s ∧ τ K ≤ s ∧ τ m ≤ s^2 ∧
        s*(D+2) < δ ∧ (m : ℝ)*(s*(D+2)) ≤ goal (τ (m-1))*δ^2 := by
  have hD' : 0 < D + 2 := by linarith
  let σ (t : ℝ) := min 1 (min (δ/(2*(D+2))) (goal t*δ^2/((K+1)*(D+2))))
  have hσ (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : 0 < σ t := by
    have := hg t ht ht'
    unfold σ
    positivity
  let τ : ℕ → ℝ := Nat.rec 1 (fun _ t => min t ((σ t)^2))
  have hτ (m : ℕ) : τ (m+1) = min (τ m) ((σ (τ m))^2) := rfl
  have hanti : Antitone τ := antitone_nat_of_succ_le (fun m => (hτ m).trans_le (min_le_left ..))
  have hr (n : ℕ) : 0 < τ n ∧ τ n ≤ 1 := by
    induction n with
    | zero => exact ⟨zero_lt_one,le_rfl⟩
    | succ n ih =>
      refine ⟨?_,(hanti (Nat.le_succ _)).trans ih.2⟩
      rw [hτ]
      exact lt_min ih.1 (pow_pos (hσ _ ih.1 ih.2) _)
  refine ⟨τ,hanti,hr,?_⟩
  rintro (_|m) hm hK
  · omega
  rw [Nat.add_sub_cancel]
  let s := σ (τ m)
  have hs : 0 < s := hσ _ (hr m).1 (hr m).2
  have hsmall : τ (m+1) ≤ s^2 := (hτ m).trans_le (min_le_right ..)
  have hu : s ≤ 1 := min_le_left ..
  refine ⟨s,hs,(hanti hK).trans (hsmall.trans (by nlinarith)),hsmall,?_,?_⟩
  · have hl : s ≤ δ/(2*(D+2)) := (min_le_right ..).trans (min_le_left ..)
    have := (le_div_iff₀ (by positivity)).mp hl
    linarith
  · have hl : s ≤ goal (τ m)*δ^2/((K+1)*(D+2)) :=
      (min_le_right ..).trans (min_le_right ..)
    have hl' := (le_div_iff₀ (by positivity)).mp hl
    have hmK : ((m+1 : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (show m+1 ≤ K+1 by omega)
    exact (mul_le_mul_of_nonneg_right hmK (show 0 ≤ s*(D+2) by positivity)).trans (by linarith)

private theorem pack_image {V : Type} [DecidableEq V] (A : Finset V)
    (W : V → Finset V) (hp : (A : Set V).PairwiseDisjoint W) (P : Finset V → Prop)
    (h : ∀ a ∈ A, ∃ T : Finset V, a ∈ T ∧ T ⊆ W a ∧ P T) :
    ∃ F : Finset (Finset V), A.card = F.card ∧
      (∀ T ∈ F, ∀ S ∈ F, T ≠ S → Disjoint T S) ∧ ∀ T ∈ F, P T := by
  classical
  choose! T hT hsub hP using h
  have dis (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ A) (h : a ≠ b) :
      Disjoint (T a) (T b) := (hp ha hb h).mono (hsub a ha) (hsub b hb)
  refine ⟨A.image T,?_,?_,?_⟩
  · symm
    refine card_image_iff.mpr ?_
    intro a ha b hb he
    by_contra hn
    exact disjoint_left.mp (dis a ha b hb hn) (hT a ha) (he ▸ hT a ha)
  · intro t ht s hs hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    exact dis a ha b hb (fun h => hne (congrArg T h))
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact hP a ha

/-- Pack disjoint connected sets admitting small-energy test vectors.
Thresholds are fixed before the dimension and matrix are chosen. -/
theorem packing (K : ℕ) (D δ : ℝ) (hD : 1 ≤ D) (hd : 0 < δ) (hu : δ < 1)
    (hk : 8 ≤ δ*K) (goal : ℝ → ℝ) (hg : ∀ t, 0 < t → t ≤ 1 → 0 < goal t) :
    ∃ e κ : ℝ, 0 < e ∧ 0 < κ ∧ κ < 1 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (U : Finset V) (B : V → V → ℝ),
      (∀ i j, 0 ≤ B i j) → (∀ i j, B i j = B j i) → (∀ i, B i i = 0) →
      ready U B D e κ δ → ∃ F : Finset (Finset V), (δ/4) * Fintype.card V ≤ F.card ∧
      (∀ T ∈ F, ∀ S ∈ F, T ≠ S → Disjoint T S) ∧
      ∀ T ∈ F, T ⊆ U ∧ 2 ≤ T.card ∧ T.card ≤ K ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
        linked T B t ∧ ∃ a ∈ T, ∃ x : V → ℝ, x a = 1 ∧
          (∀ i, i ∉ T → x i = 0) ∧ energy B x ≤ goal t := by
  obtain ⟨τ,hanti,hr,hstep⟩ := thresholds K D δ hD hd goal hg
  obtain ⟨ht,h1⟩ := hr K
  refine ⟨τ K,δ*(τ K/2)^(2*K),ht,by positivity,?_,?_⟩
  · exact lt_of_le_of_lt (mul_le_of_le_one_right hd.le
      (pow_le_one₀ (by positivity) (by linarith))) hu
  intro V _ _ U B hB hs hz hready
  obtain ⟨A,hcard,hA,hpair⟩ := small_anchors hd ht h1 le_rfl hs hk hready
  let P (T : Finset V) := T ⊆ U ∧ 2 ≤ T.card ∧ T.card ≤ K ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
        linked T B t ∧ ∃ a ∈ T, ∃ x : V → ℝ, x a = 1 ∧
          (∀ i, i ∉ T → x i = 0) ∧ energy B x ≤ goal t
  have hchoice (a : V) (ha : a ∈ A) :
      ∃ T : Finset V, a ∈ T ∧ T ⊆ ball U B (τ K) a K ∧ P T := by
    obtain ⟨haU,hsize,f,hf⟩ := hA a ha
    obtain ⟨T,haT,hTW,hl,hb⟩ := ball_stop hs haU τ hanti hsize
    have hTK := (card_le_card hTW).trans hsize
    have hTU := hTW.trans (ball_subset haU)
    obtain ⟨s,hpos,he,hτ,hδ,hg'⟩ :=
      hstep T.card (card_pos.mpr (show T.Nonempty from ⟨a,haT⟩)) hTK
    obtain ⟨ht',ht''⟩ := hr (T.card-1)
    obtain ⟨htwo,hx⟩ := test_cut_energy hB hz hready.1 hTU hf haT hpos he
      (fun i hi j hj hn => (hb i hi j hj hn).trans_le hτ) hD hd hδ (hg _ ht' ht'') hg'
    exact ⟨T,haT,hTW,hTU,htwo,hTK,τ (T.card-1),ht',ht'',hl,a,haT,hx⟩
  obtain ⟨F,hF,hFD,hFP⟩ := pack_image A _ hpair P hchoice
  exact ⟨F,by rwa [← hF],hFD,hFP⟩

#print axioms packing
end CDV
