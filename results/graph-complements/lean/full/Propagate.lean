import Trim
import Negative

namespace CDV
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable {B : V → V → ℝ} {U : Finset V} {D κ e : ℝ}
set_option linter.unusedSectionVars false

theorem propagate (hk : 0 < κ) (hk' : κ < 1) (he : 0 < e)
    (hB : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, B i j = B j i) (hz : ∀ i, B i i = 0)
    (hr : ∀ i ∈ U, row B i ≤ D)
    (hn : ∀ x, ¬ shortNegative B (1/e + 1) (κ^2/2) U x)
    (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, i ∉ U → f i = 0)
    (hl : (∑ j, f j^2) ≤ 1)
    (hsub : ∀ i ∈ U, f i ≤ (∑ j, B i j * f j) + e)
    (ht : ∃ t : ℝ, e ≤ t ∧ D*t ≤ κ ∧ (t+D*t)*(∑ i, trunc t (f i)) ≤ κ^2/4) :
    ∀ i ∈ U, ∀ j ∈ U, B i j * f j ≤ f i + κ := by
  obtain ⟨t,het,htk,htl⟩ := ht
  have ht0 := he.trans_le het
  let w := fun i ↦ trunc t (f i)
  have hwpos (i) : 0 ≤ w i := by unfold w trunc; split <;> simp [hf i]
  have hws (i) (hi : i ∉ U) : w i = 0 := by simp [w,trunc,hu i hi]
  have hwle (i) : w i ≤ f i := by unfold w trunc; split <;> simp [hf i]
  have hw' (i) : f i ≤ w i + t := by
    unfold w trunc
    split <;> linarith
  have hwl : ∑ j, w j ≤ 1/e := by
    rw [le_div_iff₀ he,sum_mul]
    refine le_trans (sum_le_sum (fun j _ ↦ ?_)) hl
    unfold w trunc
    split
    · nlinarith [hf j]
    · simp [sq_nonneg]
  have hwe : energy B w ≤ κ^2/4 := by
    rw [←bil_diag]
    unfold bil
    apply le_trans _ htl
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ U
    swap
    · change _ ≤ _ * w i
      simp [hws _ hi]
    have h1 := sum_le_sum (s:=univ)
      (fun j _ ↦ mul_le_mul_of_nonneg_left (hw' j) (hB i j))
    simp only [mul_add,sum_add_distrib,←sum_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right (hr i hi) ht0.le
    unfold row at h2
    change _ ≤ _ * w i
    rw [mul_comm _ (w i)]
    exact mul_le_mul_of_nonneg_left (by linarith [hsub i hi,hwle i]) (hwpos _)
  intro i hi j _
  by_contra! h
  have hwj : w j = f j := by
    have hij : B i j ≤ D :=
      (single_le_sum (f:= B i) (fun k _ ↦ hB i k) (mem_univ j)).trans (hr i hi)
    have htf : t ≤ f j := by
      by_contra! h'
      have h1 := mul_le_mul_of_nonneg_left h'.le (hB i j)
      have h2 := mul_le_mul_of_nonneg_right hij ht0.le
      linarith [hf i]
    exact ite_eq_left htf
  let q := fun k ↦ if i = k then (1 : ℝ) else 0
  have heq : energy B q = 1 := by
    rw [←bil_diag]
    simp [bil,q,hz]
  have hgw : bil B w q < -κ := by
    rw [bil_symm hs]
    have hle := single_le_sum (f:= fun k ↦ B i k * w k)
      (fun k _ ↦ mul_nonneg (hB i k) (hwpos k)) (mem_univ j)
    rw [hwj] at hle
    simp [bil,q]
    linarith [hwle i]
  apply hn (fun k ↦ w k + κ*q k)
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    have h0 : 0 ≤ q k := by unfold q; split <;> norm_num
    exact add_nonneg (hwpos _) (mul_nonneg hk.le h0)
  · intro k hh
    have hne : i ≠ k := fun h ↦ hh (h ▸ hi)
    simp [hws k hh,q,hne]
  · rw [sum_add_distrib,←mul_sum]
    simpa [q] using add_le_add hwl hk'.le
  · rw [energy_add hs,heq]
    nlinarith [mul_lt_mul_of_pos_left hgw hk]

end CDV
