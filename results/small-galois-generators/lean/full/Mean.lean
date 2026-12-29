import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset Equiv

namespace Amoroso
variable {I : Type*} [Fintype I] [DecidableEq I]
set_option linter.unusedSectionVars false

noncomputable def pairSum (a b : I → ℝ) (σ : Perm I) : ℝ :=
  ∑ i, a i * b (σ i)

/-- The change in a permutation statistic when two positions are exchanged. -/
private theorem diff_pair (a b : I → ℝ) (σ : Perm I) (i j : I) :
    pairSum a b σ - pairSum a b (σ * Equiv.swap i j) =
      (a i - a j)*(b (σ i) - b (σ j)) := by
  by_cases he : i = j
  · simp [he,pairSum,Equiv.Perm.mul_apply]
  unfold pairSum
  rw [←sum_sub_distrib,←sum_erase_add _ _ (mem_univ i),
    ←sum_erase_add _ _ (mem_erase.mpr ⟨Ne.symm he,mem_univ j⟩)]
  rw [sum_eq_zero (s := (univ.erase i).erase j)]
  · simp [Equiv.Perm.mul_apply]
    ring
  · intro k hk
    obtain ⟨hkj,hki⟩ := mem_erase.mp hk
    simp [Equiv.Perm.mul_apply,swap_apply_of_ne_of_ne (mem_erase.mp hki).1 hkj]

private theorem total_diff (a b : I → ℝ) (hz : ∑ i, b i = 0) (σ : Perm I) :
    (∑ i, ∑ j, (pairSum a b σ - pairSum a b (σ * Equiv.swap i j))) =
      2*Fintype.card I*pairSum a b σ := by
  have hz' : ∑ i, b (σ i) = 0 := (Equiv.sum_comp σ b).trans hz
  simp only [diff_pair,sub_mul,mul_sub,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,←mul_sum,←sum_mul,hz',mul_zero,sub_zero,zero_sub]
  unfold pairSum
  ring

private theorem sum_diff_sq (X : Perm I → ℝ) (i j : I) :
    ∑ σ, (X σ - X (σ * Equiv.swap i j))^2 =
    ∑ σ, 2*X σ * (X σ - X (σ * Equiv.swap i j)) := by
  have hs : ∑ σ, (X (σ * Equiv.swap i j))^2 = ∑ σ, X σ ^ 2 :=
    Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun σ => X σ ^ 2)
  rw [←sub_eq_zero,←sum_sub_distrib]
  simp_rw [show ∀ x y : ℝ, (x-y)^2 - 2*x*(x-y) = y^2-x^2 from fun x y => by ring]
  rw [sum_sub_distrib,hs,sub_self]

private theorem energy (a b : I → ℝ) (hz : ∑ i, b i = 0) :
    (∑ i, ∑ j, ∑ σ, (pairSum a b σ - pairSum a b (σ * Equiv.swap i j))^2) =
      4*Fintype.card I*∑ σ, (pairSum a b σ)^2 := by
  simp_rw [sum_diff_sq]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [←mul_sum,total_diff a b hz]
  ring

/-- A uniform second-moment bound from the transposition identity. -/
theorem mean_sq (a b : I → ℝ) (q B : ℝ) (hn : 0 < Fintype.card I)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ q)
    (hb : ∀ i, |b i| ≤ B) (hz : ∑ i, b i = 0) :
    ∑ σ, (pairSum a b σ)^2 ≤ Fintype.card (Perm I) * (Fintype.card I * q^2 * B^2) := by
  have hdiff (i j : I) (σ : Perm I) :
      (pairSum a b σ - pairSum a b (σ * swap i j))^2 ≤ (q * (2*B))^2 := by
    have h1 : |a i - a j| ≤ q := by
      rw [abs_le]
      constructor <;> linarith [ha i,ha j]
    have h2 : |b (σ i) - b (σ j)| ≤ 2*B := by
      have h := abs_sub (b (σ i)) (b (σ j))
      linarith [hb (σ i),hb (σ j)]
    rw [diff_pair,←sq_abs,abs_mul]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) 2
  have hd := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ =>
      sum_le_sum (s := univ) fun σ _ => hdiff i j σ
  rw [energy a b hz] at hd
  simp only [sum_const,card_univ,nsmul_eq_mul] at hd
  have hp : 0 < 4 * (Fintype.card I : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  exact hd.trans_eq (by ring)

end Amoroso
