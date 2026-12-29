import Group
namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ}
set_option linter.unusedSectionVars false

noncomputable def bil (B : V → V → ℝ) (x y : V → ℝ) :=
  ∑ i, x i * (y i - ∑ j, B i j * y j)

theorem bil_diag (B : V → V → ℝ) (x : V → ℝ) : bil B x x = energy B x := by
  unfold bil energy
  simp only [mul_sub,sum_sub_distrib,sq,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem bil_symm (hs : ∀ i j, B i j = B j i) (x y : V → ℝ) : bil B x y = bil B y x := by
  unfold bil
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by rw [hs j i]; ring

theorem bil_add (B : V → V → ℝ) (x y z : V → ℝ) (t : ℝ) :
    bil B (fun i ↦ x i + t * y i) z = bil B x z + t * bil B y z := by
  simp only [bil,add_mul,mul_assoc,sum_add_distrib,←mul_sum]

theorem energy_add (hs : ∀ i j, B i j = B j i) (x y : V → ℝ) (t : ℝ) :
    energy B (fun i ↦ x i + t * y i) =
      energy B x + 2*t*bil B x y + t^2*energy B y := by
  rw [←bil_diag,bil_add,bil_symm hs x,bil_symm hs y, bil_add, bil_add, bil_diag, bil_diag,
    bil_symm hs y x]
  ring

def singleNegative (W : Finset V) (B : V → V → ℝ) :=
  ∀ x y : V → ℝ, (∀ i, i ∉ W → x i = 0) → (∀ i, i ∉ W → y i = 0) →
    energy B y < 0 → ∃ t : ℝ, 0 ≤ energy B (fun i ↦ x i + t * y i)

theorem negative_group {M : Matrix V V ℝ} {r : V → V} {b : ℕ} {ε : ℝ}
    (hi : index M) (hn : Normal M r b ε) {W : Finset V} (hw : W ⊆ roots r) :
    singleNegative W (groupB M r) := by
  obtain ⟨c,hc⟩ := hi
  intro x y hx hy hn'
  have hy' : dotProduct c (y ∘ r) ≠ 0 := by
    intro h
    have ho := hc _ h
    rw [group_quad hn y (fun i h ↦ hy i (mt (@hw i) h))] at ho
    exact hn'.not_ge ho
  let t := -(dotProduct c (x ∘ r)) / dotProduct c (y ∘ r)
  let z := fun i ↦ x i + t * y i
  refine ⟨t,?_⟩
  have hz : dotProduct c (z ∘ r) = 0 := by
    have h : dotProduct c (z ∘ r) = dotProduct c (x ∘ r) + t * dotProduct c (y ∘ r) := by
      simp only [dotProduct, z, Function.comp_apply, mul_add, sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    rw [h]
    unfold t
    rw [div_mul_cancel₀ _ hy',add_neg_cancel]
  have ho := hc _ hz
  rw [group_quad hn z] at ho
  · exact ho
  · intro i h
    have h' := mt (@hw i) h
    simp [z,hx i h',hy i h']

def shortNegative (B : V → V → ℝ) (L g : ℝ) (W : Finset V) (z : V → ℝ) :=
  (∀ i, 0 ≤ z i) ∧ (∀ i, i ∉ W → z i = 0) ∧ (∑ i, z i) ≤ L ∧ energy B z < -g

theorem remove_negative {D L g : ℝ} (hD : 1 ≤ D) (hL : 0 < L) (hg : 0 < g)
    (hB : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, B i j = B j i)
    (W : Finset V) (hr : ∀ i ∈ W, row B i ≤ D) (hi : singleNegative W B) :
    ∃ H ⊆ W, (H.card : ℝ) ≤ (1+D)*L^2/g ∧ ∀ x, ¬ shortNegative B L g (W \ H) x := by
  by_cases h : ∃ z, shortNegative B L g W z
  swap
  · refine ⟨∅,empty_subset _,by simp; positivity,?_⟩
    simpa using not_exists.mp h
  obtain ⟨z,hz0,hzs,hzl,hze⟩ := h
  let w (i : V) := z i + ∑ j, B i j * z j
  have pos (i : V) : 0 ≤ ∑ j, B i j * z j :=
    sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hz0 _)
  have hwt : ∑ i, w i ≤ (1+D)*L := by
    unfold w
    rw [sum_add_distrib,sum_comm (f := fun i j ↦ B i j * z j)]
    have hp (j : V) : ∑ i, B i j * z j ≤ D * z j := by
      by_cases hj : j ∈ W
      · rw [←sum_mul]
        apply mul_le_mul_of_nonneg_right _ (hz0 _)
        exact le_trans (le_of_eq (sum_congr rfl (fun i _ ↦ hs i j))) (hr _ hj)
      simp [hzs _ hj]
    have ht := sum_le_sum (s:=univ) (fun j _ ↦ hp j)
    rw [←mul_sum] at ht
    nlinarith
  let H := W.filter fun i ↦ g < L * w i
  refine ⟨H,filter_subset _ _,?_,?_⟩
  · have h1 := sum_le_sum (s:=H) (fun i hi ↦ (mem_filter.mp hi).2.le)
    rw [sum_const,nsmul_eq_mul,←mul_sum] at h1
    have h2 : ∑ i ∈ H, w i ≤ ∑ i, w i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ add_nonneg (hz0 _) (pos i))
    rw [le_div_iff₀ hg]
    exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans hwt) hL.le).trans_eq (by ring))
  · rintro x ⟨hx0,hxs,hxl,hxe⟩
    have hb : |bil B x z| ≤ g := by
      apply le_of_mul_le_mul_left _ hL
      unfold bil
      have hu := abs_sum_le_sum_abs (fun i ↦ x i * (z i - ∑ j, B i j * z j)) univ
      apply (mul_le_mul_of_nonneg_left hu hL.le).trans
      rw [mul_sum]
      calc
        _ ≤ ∑ i, x i * g := by
          refine sum_le_sum fun i _ ↦ ?_
          by_cases hi : i ∈ W \ H
          · have hh := mem_sdiff.mp hi
            have hv : L * w i ≤ g := le_of_not_gt (fun h' ↦ hh.2 (mem_filter.mpr ⟨hh.1,h'⟩))
            rw [abs_mul,abs_of_nonneg (hx0 i),mul_left_comm]
            apply mul_le_mul_of_nonneg_left _ (hx0 i)
            apply le_trans _ hv
            apply mul_le_mul_of_nonneg_left _ hL.le
            unfold w
            exact abs_sub_le_iff.mpr ⟨by linarith [pos i],by linarith [hz0 i]⟩
          simp [hxs _ hi]
        _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hxl hg.le
    obtain ⟨t,ht⟩ := hi x z (fun i hi ↦ hxs _ (fun h ↦ hi (mem_sdiff.mp h).1)) hzs
      (by linarith)
    rw [energy_add hs] at ht
    have hu : t*bil B x z ≤ |t| * g :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have hsq : 0 ≤ g*(t^2-2*|t|+1) :=
      mul_nonneg hg.le (by nlinarith [sq_nonneg (|t|-1),sq_abs t])
    nlinarith [mul_le_mul_of_nonneg_left hze.le (sq_nonneg t)]

end CDV
