import Basic

namespace CDV
open Finset

variable {V : Type} [DecidableEq V]
variable {U T : Finset V} {B : V → V → ℝ} {t s : ℝ} {a b c : V} {m k : ℕ}

theorem ball_succ :
    b ∈ ball U B t a (k+1) ↔
    b ∈ ball U B t a k ∨ (b ∈ U ∧ ∃ x ∈ ball U B t a k, t ≤ B x b) := by
  rw [ball,mem_union,mem_filter]

theorem ball_mono (hk : m ≤ k) : ball U B t a m ⊆ ball U B t a k := by
  induction hk with
  | refl => exact Subset.rfl
  | step _ ih => exact fun _ h => ball_succ.mpr (.inl (ih h))

theorem mem_ball_self : a ∈ ball U B t a k :=
  ball_mono (Nat.zero_le k) (by rw [ball,mem_singleton])

theorem ball_subset (ha : a ∈ U) : ball U B t a k ⊆ U := by
  induction k with
  | zero => simpa [ball] using ha
  | succ n ih =>
    intro b hb
    rcases ball_succ.mp hb with h|h
    · exact ih h
    · exact h.1

theorem ball_step (hx : b ∈ ball U B t a k) (hc : c ∈ U) (hbc : t ≤ B b c) :
    c ∈ ball U B t a (k+1) := ball_succ.mpr (.inr ⟨hc,b,hx,hbc⟩)

theorem ball_weaken (hU : T ⊆ U) (hst : s ≤ t) : ball T B t a k ⊆ ball U B s a k := by
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    intro b hb
    rcases ball_succ.mp hb with h | ⟨h,c,hc,he⟩
    · exact ball_succ.mpr (.inl (ih h))
    · exact ball_step (ih hc) (hU h) (hst.trans he)

theorem ball_trans (hx : b ∈ ball U B t a m) (hy : c ∈ ball U B t b k) :
    c ∈ ball U B t a (m+k) := by
  induction k generalizing c with
  | zero =>
    rw [ball,mem_singleton] at hy
    exact hy.symm ▸ hx
  | succ k ih =>
    rcases ball_succ.mp hy with h | ⟨h,z,hz,he⟩
    · exact ball_succ.mpr (.inl (ih h))
    · exact ball_step (ih hz) h he

theorem ball_symm (hs : ∀ i j, B i j = B j i) (ha : a ∈ U)
    (hx : b ∈ ball U B t a k) : a ∈ ball U B t b k := by
  induction k generalizing b with
  | zero => simpa [ball,eq_comm] using hx
  | succ k ih =>
    rcases ball_succ.mp hx with h | ⟨_,z,hz,he⟩
    · exact ball_succ.mpr (.inl (ih h))
    · rw [Nat.add_comm]
      exact ball_trans (ball_step mem_ball_self (ball_subset ha hz) ((hs z b) ▸ he)) (ih hz)

theorem ball_disjoint (hs : ∀ i j, B i j = B j i) (hb : b ∈ U)
    (hfar : b ∉ ball U B t a (2*k)) : Disjoint (ball U B t a k) (ball U B t b k) := by
  refine Finset.disjoint_left.mpr fun _ h h' => hfar ?_
  rw [two_mul]
  exact ball_trans h (ball_symm hs hb h')

private theorem linked_insert (hs : ∀ i j, B i j = B j i) (ht : linked T B t)
    (hst : s ≤ t) (hc : c ∉ T) (hb : b ∈ T) (he : s ≤ B b c) :
    linked (insert c T) B s := by
  have h1 (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ T) :
      y ∈ ball (insert c T) B s x T.card :=
    ball_weaken (subset_insert _ _) hst (ht x hx y hy)
  have h2 (x : V) (hx : x ∈ T) :
      c ∈ ball (insert c T) B s x (T.card + 1) :=
    ball_step (h1 x hx b hb) (mem_insert_self ..) he
  intro x hx y hy
  rw [card_insert_of_notMem hc]
  rcases mem_insert.mp hx with hxc | hxt <;> rcases mem_insert.mp hy with hyc | hyt
  · rw [hxc,hyc]; exact mem_ball_self
  · rw [hxc]; exact ball_symm hs hy (h2 y hyt)
  · rw [hyc]; exact h2 x hxt
  · exact ball_mono (Nat.le_succ _) (h1 x hxt y hyt)

/-- A maximal linked expansion has small boundary at the next threshold.
Every admissible enlargement still lies in the original ball. -/
theorem ball_stop (hs : ∀ i j, B i j = B j i) (ha : a ∈ U)
    (τ : ℕ → ℝ) (hτ : Antitone τ)
    (hsmall : (ball U B (τ k) a k).card ≤ k) :
    ∃ T : Finset V, a ∈ T ∧ T ⊆ ball U B (τ k) a k ∧
      linked T B (τ (T.card - 1)) ∧ ∀ i ∈ T, ∀ j ∈ U, j ∉ T → B i j < τ T.card := by
  classical
  let W := ball U B (τ k) a k
  let candidates := W.powerset.filter
    (fun S : Finset V => a ∈ S ∧ S ⊆ ball U B (τ k) a (S.card-1) ∧ linked S B (τ (S.card - 1)))
  have hW : a ∈ W := mem_ball_self
  have hC : candidates.Nonempty := by
    refine ⟨{a}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hW),
      mem_singleton_self _,singleton_subset_iff.mpr mem_ball_self,?_⟩⟩
    intro x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
    exact mem_ball_self
  obtain ⟨T,hT,hmax⟩ := exists_max_image candidates Finset.card hC
  obtain ⟨hT',haT,htinner,hl⟩ := mem_filter.mp hT
  have hTW := mem_powerset.mp hT'
  have hTU : T ⊆ U := hTW.trans (ball_subset ha)
  have htk := (card_le_card hTW).trans hsmall
  refine ⟨T,haT,hTW,hl,?_⟩
  intro i hi j hj hn
  by_contra! he
  have hpos := card_pos.mpr (show T.Nonempty from ⟨a,haT⟩)
  have hlink : linked (insert j T) B (τ T.card) :=
    linked_insert hs hl (hτ (Nat.sub_le _ _)) hn hi he
  have hjk : j ∈ ball U B (τ k) a T.card := by
    have hj' := ball_step (htinner hi) hj ((hτ htk).trans he)
    rwa [Nat.sub_add_cancel hpos] at hj'
  have hjW : j ∈ W := ball_mono htk hjk
  have hinner : insert j T ⊆ ball U B (τ k) a ((insert j T).card-1) := by
    rw [card_insert_of_notMem hn,Nat.add_sub_cancel]
    exact insert_subset hjk (htinner.trans (ball_mono (Nat.sub_le _ _)))
  have hh := hmax (insert j T) (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset hjW hTW),mem_insert_of_mem haT,hinner,by simpa [card_insert_of_notMem hn] using hlink⟩)
  rw [card_insert_of_notMem hn] at hh
  omega

/-- Small additive loss preserves positivity along every short path. -/
theorem ball_test [Fintype V] {f : V → ℝ} {δ e κ : ℝ}
    (hs : ∀ i j, B i j = B j i) (ha : a ∈ U)
    (ht : 0 < t) (hu : t ≤ 1) (hd : 0 < δ) (hf : Test U B e κ δ a f)
    (hκ : κ ≤ δ * (t/2)^k) (hx : b ∈ ball U B t a k) :
    δ * (t/2)^k ≤ f b := by
  induction k generalizing b with
  | zero =>
    rw [mem_singleton.mp (show b ∈ ({a} : Finset V) by simpa [ball] using hx)]
    simpa using hf.high
  | succ k ih =>
    have hdown : δ * (t/2)^(k+1) ≤ δ * (t/2)^k := by
      rw [pow_succ,← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    rcases ball_succ.mp hx with h | ⟨hb,z,hz,he⟩
    · exact hdown.trans (ih (hκ.trans hdown) h)
    have hz' := ih (hκ.trans hdown) hz
    have hle := mul_le_mul he hz' (by positivity) (ht.le.trans he)
    rw [hs z b] at hle
    have hhigh := hle.trans (hf.prop b hb z (ball_subset ha hz))
    rw [pow_succ] at hκ ⊢
    linarith

end CDV
