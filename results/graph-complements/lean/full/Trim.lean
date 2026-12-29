import Basic
namespace CDV
open Finset
variable {V : Type} [Fintype V]
noncomputable def trunc (t x : ℝ) := if t ≤ x then x else 0

private theorem geometric (e x : ℝ) (he : 0 < e) (hx : 0 ≤ x) (n : ℕ) :
    let s := ∑ k ∈ range n, e*2^k * trunc (e*2^k) x
    s ≤ 2*x^2 ∧ s ≤ e*2^n*x := by
  induction n with
  | zero => simp only [range_zero,sum_empty,pow_zero,mul_one]; constructor <;> positivity
  | succ n ih =>
    dsimp only at ih ⊢
    rw [sum_range_succ,pow_succ (2:ℝ) n]
    have h : 0 ≤ e*2^n*x := by positivity
    unfold trunc at ih ⊢
    by_cases h' : e*2^n ≤ x
    · simp only [ite_eq_left h']
      constructor
      · nlinarith [ih.2,mul_le_mul_of_nonneg_right h' hx]
      · linarith [ih.2]
    · simp only [ite_eq_right h',mul_zero,add_zero]
      exact ⟨ih.1,by linarith [ih.2]⟩

theorem trim_scale (D κ : ℝ) (hD : 1 ≤ D) (hk : 0 < κ) :
    ∃ e : ℝ, 0 < e ∧ ∀ (V : Type) [Fintype V] (f : V → ℝ),
      (∀ i, 0 ≤ f i) → (∑ i, f i^2) ≤ 1 →
      ∃ t : ℝ, e ≤ t ∧ D*t ≤ κ ∧ (t+D*t)*(∑ i, trunc t (f i)) ≤ κ^2/4 := by
  have hd : 0 < D := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(1+D)/(κ^2/4))
  rw [div_lt_iff₀ (by positivity)] at hn
  let e := κ/(D*2^n)
  have he : 0 < e := by unfold e; positivity
  refine ⟨e,he,?_⟩
  intro V inst f hf hl
  have hh : (∑ k ∈ range n, e*2^k * ∑ i, trunc (e*2^k) (f i)) ≤ 2 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have h := sum_le_sum (s:=univ) (fun i _ ↦ (geometric e (f i) he (hf i) n).1)
    rw [←mul_sum] at h
    linarith
  by_contra! h
  have hsum := sum_le_sum (s:=range n) (fun k hk ↦ (h (e*2^k)
      (le_mul_of_one_le_right he.le (one_le_pow₀ (by norm_num)))
      (by
        calc
          D * (e * 2^k) ≤ D * (e * 2^n) := by
            gcongr
            · norm_num
            · exact (mem_range.mp hk).le
          _ = κ := by unfold e; field_simp)).le)
  simp_rw [show ∀ x y : ℝ, (x+D*x)*y = (1+D)*(x*y) from fun x y ↦ by ring] at hsum
  rw [sum_const, card_range, nsmul_eq_mul, ←mul_sum] at hsum
  nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+D by linarith)]

end CDV
