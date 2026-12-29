import Basic

namespace CDV
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable {U T : Finset V} {B : V → V → ℝ} {D δ e κ s : ℝ} {a : V} {f : V → ℝ}

private theorem test_cut (hB : ∀ i j, 0 ≤ B i j)
    (hr : ∀ i ∈ U, row B i ≤ D) (ht : T ⊆ U)
    (hf : Test U B e κ δ a f) (hs : 0 < s) (he : e ≤ s)
    (hb : ∀ i ∈ T, ∀ j ∈ U, j ∉ T → B i j < s^2) :
    ∀ i ∈ T, f i - ∑ j, B i j * (if j ∈ T then f j else 0) ≤ s*(D+2) := by
  intro i hi
  have point (j : V) :
      B i j * f j ≤ B i j * (if j ∈ T then f j else 0) + s*(B i j + f j^2) := by
    have hb0 := hB i j
    have hfj := hf.pos j
    by_cases hj : j ∈ T
    · rw [ite_eq_left hj]; exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right hj,mul_zero,zero_add]
    by_cases hu : j ∈ U
    · rcases le_total (f j) s with hj'|hj'
      · nlinarith [mul_le_mul_of_nonneg_left hj' hb0, mul_nonneg hs.le (sq_nonneg (f j))]
      · have h1 := mul_le_mul_of_nonneg_right (hb i hi j hu hj).le hfj
        have h2 := mul_le_mul_of_nonneg_left hj' (show 0 ≤ s * f j by positivity)
        nlinarith [mul_nonneg hs.le hb0]
    · rw [hf.supp j hu,mul_zero]; positivity
  have hsum := sum_le_sum (s := univ) (fun j _ => point j)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib] at hsum
  have hh := mul_le_mul_of_nonneg_left (add_le_add (hr i (ht hi)) hf.l2) hs.le
  unfold row at hh
  linarith [hf.sub i (ht hi)]

/-- Restrict a test vector to a cluster with small boundary and normalize
at the anchor. The row bound and the global square sum control leakage. -/
theorem test_cut_energy (hB : ∀ i j, 0 ≤ B i j) (hz : ∀ i, B i i = 0)
    (hr : ∀ i ∈ U, row B i ≤ D) (ht : T ⊆ U)
    (hf : Test U B e κ δ a f) (ha : a ∈ T) (hs : 0 < s) (he : e ≤ s)
    (hb : ∀ i ∈ T, ∀ j ∈ U, j ∉ T → B i j < s^2)
    (hD : 1 ≤ D) (hd : 0 < δ) (hδ : s*(D+2) < δ)
    {g : ℝ} (hg : 0 < g) (hg' : (T.card : ℝ) * (s*(D+2)) ≤ g*δ^2) :
    2 ≤ T.card ∧ ∃ x : V → ℝ, x a = 1 ∧ (∀ i, i ∉ T → x i = 0) ∧ energy B x ≤ g := by
  let y : V → ℝ := fun i => if i ∈ T then f i else 0
  have cut (i : V) (hi : i ∈ T) : f i - ∑ j, B i j * y j ≤ s*(D+2) :=
    test_cut hB hr ht hf hs he hb i hi
  have hhigh := hf.high
  have hapos := hd.trans_le hhigh
  constructor
  · by_contra! h
    have h0 : ∑ j, B a j * y j = 0 := by
      apply sum_eq_zero
      intro j _
      by_cases hj : j ∈ T
      · have eq : j = a := (card_le_one.mp (show T.card ≤ 1 by omega)) j hj a ha
        rw [eq,hz,zero_mul]
      · simp [y,hj]
    linarith [cut a ha]
  refine ⟨fun i => y i / f a, by simp [y,ha,hapos.ne'], fun i hi => by simp [y,hi],?_⟩
  have hy : energy B y ≤ (T.card : ℝ) * (s*(D+2)) := by
    unfold energy
    rw [← sum_sub_distrib]
    rw [← nsmul_eq_mul,← sum_const]
    rw [← sum_subset (subset_univ T) (f := fun i => y i^2 - ∑ j, B i j * y i * y j)
      (by intro i _ hi; simp [y,hi])]
    apply sum_le_sum
    intro i hi
    have h1 : f i^2 ≤ 1 :=
      (single_le_sum (f := fun j => f j^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans hf.l2
    have h2 : f i ≤ 1 := by nlinarith
    have h3 : 0 ≤ s*(D+2) := mul_nonneg hs.le (by linarith)
    calc
      _ = f i * (f i - ∑ j, B i j * y j) := by
        rw [show y i = f i by simp [y,hi],sq,mul_sub,mul_sum]
        congr 1
        exact sum_congr rfl (fun j _ => by ring)
      _ ≤ f i * (s*(D+2)) := mul_le_mul_of_nonneg_left (cut i hi) (hf.pos i)
      _ ≤ _ := mul_le_of_le_one_left h3 h2
  have heq : energy B (fun i => y i / f a) = energy B y / (f a)^2 := by
    unfold energy
    simp only [div_pow,sub_div,Finset.sum_div]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [heq,div_le_iff₀ (by positivity)]
  exact (hy.trans hg').trans (mul_le_mul_of_nonneg_left (by gcongr) hg.le)

end CDV
