import Gen
import Mean
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

namespace Amoroso
open Finset Real
variable {I : Type*} [Fintype I] [DecidableEq I]
set_option linter.unusedSectionVars false

private theorem log_bound (n q : ℝ) (hn : 1 ≤ n) (hq : q^4 ≤ 16*n) :
    n*q^2*(log (n+1) / n)^2 ≤ 100 := by
  have hp : 0 < n := by linarith
  let x := log (n+1)
  have hx : 0 ≤ x := log_nonneg (by linarith)
  have he : exp (x/4)^4 = n+1 := by
    rw [←exp_nat_mul]
    norm_num
    rw [show 4*(x/4) = x by ring]
    exact exp_log (by linarith)
  have hl : x^4 ≤ 256*(n+1) := by
    have h := pow_le_pow_left₀ (show 0 ≤ x/4 by linarith)
      (show x/4 ≤ exp (x/4) by linarith [add_one_le_exp (x/4)]) 4
    rw [he] at h
    linarith
  have h2 : q^2*x^2 ≤ 100*n := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have := mul_le_mul hq hl (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hn hp.le]
  calc
    _ = q^2*x^2 / n := by unfold x; field_simp
    _ ≤ _ := (div_le_iff₀ hp).mpr h2

private theorem log_mon (a : I → ℕ) (x : I → ℂ) (hx : ∀ i, x i ≠ 0) (σ : Equiv.Perm I) :
    log ‖mon a (x ∘ σ)‖ =
      pairSum (fun i => (a i : ℝ)) (fun i => log ‖x i‖) σ := by
  simp only [mon,Function.comp_apply,norm_prod,norm_pow,pairSum]
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (hx (σ i))))]
  simp only [Real.log_pow]

private theorem mon_bound (n q : ℕ) (hn : 16 ≤ n) (hc : Fintype.card I = n)
    (hq : q^4 ≤ 16*n) (a : I → ℕ) (ha : ∀ i, a i < q)
    (x : I → ℂ) (hx : ∀ i, x i ≠ 0) (hx0 : ∑ i, log ‖x i‖ = 0)
    (hxb : ∀ i, |log ‖x i‖| ≤ log (n+1) / n) :
    (∑ σ : Equiv.Perm I, |log ‖mon a (x ∘ σ)‖|) ≤
      (Fintype.card (Equiv.Perm I) : ℝ) * 101 := by
  let L := pairSum (fun i => (a i : ℝ)) (fun i => log ‖x i‖)
  have h := mean_sq (fun i => (a i : ℝ)) (fun i => log ‖x i‖) q (log (n+1) / n)
    (by omega) (fun i => ⟨by positivity,by exact_mod_cast (ha i).le⟩) hxb hx0
  rw [hc] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (log_bound n q (by exact_mod_cast (by omega : 1 ≤ n)) (by exact_mod_cast hq))
    (Nat.cast_nonneg _))
  have hu (u : ℝ) : |u| ≤ 1 + u^2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  simp_rw [log_mon a x hx]
  have hsum := sum_le_sum (s := univ) fun σ _ => hu (L σ)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hsum
  unfold L at hsum
  linarith

private theorem gen_log (a : Fin 4 → I → ℕ) (x : I → ℂ) (hx : ∀ i, x i ≠ 0) :
    log (max 1 ‖gen a x‖) ≤ log 15 + ∑ j, |log ‖mon (a j) x‖| := by
  let L := ∑ j, |log ‖mon (a j) x‖|
  have hnonneg : 0 ≤ L := sum_nonneg (fun _ _ => abs_nonneg _)
  have he (j : Fin 4) : ‖mon (a j) x‖ ≤ exp L := by
    have hp : mon (a j) x ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)
    apply (log_le_iff_le_exp (norm_pos_iff.mpr hp)).mp
    exact (le_abs_self _).trans (single_le_sum (f := fun k => |log ‖mon (a k) x‖|)
      (fun _ _ => abs_nonneg _) (mem_univ _))
  have hstep (u v : ℂ) : ‖u + 2*v‖ ≤ ‖u‖ + 2*‖v‖ := by
    simpa [norm_mul] using norm_add_le u (2*v)
  have hnorm : ‖gen a x‖ ≤ 15 * exp L := by
    unfold gen
    have h1 := hstep (mon (a 2) x) (mon (a 3) x)
    have h2 := hstep (mon (a 1) x) (mon (a 2) x + 2*mon (a 3) x)
    have h3 := hstep (mon (a 0) x) (mon (a 1) x + 2*(mon (a 2) x + 2*mon (a 3) x))
    linarith [he 0,he 1,he 2,he 3]
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [exp_add,exp_log (by norm_num : (0:ℝ) < 15)]
  exact max_le (by linarith [one_le_exp_iff.mpr hnonneg]) hnorm

/-- A uniform height estimate when all permutations occur equally often. -/
theorem gen_bound (n q : ℕ) (hn : 16 ≤ n) (hc : Fintype.card I = n)
    (hq : q^4 ≤ 16*n) (a : Fin 4 → I → ℕ) (ha : ∀ i j, a i j < q)
    (x : I → ℂ) (hx : ∀ i, x i ≠ 0) (hx0 : ∑ i, Real.log ‖x i‖ = 0)
    (hxb : ∀ i, |Real.log ‖x i‖| ≤ Real.log (n+1) / n) :
    (∑ p : Equiv.Perm I, Real.log (max 1 ‖gen a (x ∘ p)‖)) ≤
      500 * (Fintype.card (Equiv.Perm I) : ℝ) := by
  have hv (j : Fin 4) := mon_bound n q hn hc hq (a j) (ha j) x hx hx0 hxb
  have hs := sum_le_sum (s := univ) fun p _ =>
    gen_log a (x ∘ (p : Equiv.Perm I)) (fun i => hx _)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_comm] at hs
  rw [Fin.sum_univ_four] at hs
  have hn' := (Nat.cast_nonneg (α := ℝ) (Fintype.card (Equiv.Perm I)))
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 15)) hn'
  linarith [hv 0,hv 1,hv 2,hv 3]

#print axioms gen_bound
end Amoroso
