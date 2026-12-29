import KtMinor45.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace KtMinor45
open Finset

private lemma geometric_budget (k : ℕ) (hk : 4 ≤ k) :
    11 * (k + 1)^2 < 8^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 8 k]
    nlinarith

private lemma cost_budget (h k : ℕ) (hh : 50 ≤ h) (hk : k = h / 11) :
    (h-1-1)*(k+1+k/2) ≤ h*h/6 := by
  have hp : 6*(k+1+k/2) ≤ h := by omega
  apply Nat.le_div_iff_mul_le (by decide : 0 < 6) |>.mpr
  rw [mul_assoc, Nat.mul_comm _ 6]
  exact Nat.mul_le_mul (by omega) hp

private lemma uniform_cost (l j : ℕ) : S (fun _ => l) j = j*l := by
  induction j with
  | zero => simp [S]
  | succ j ih => rw [S,ih,Nat.succ_mul]

private lemma uniform_term (k : ℕ) (hk : 4 ≤ k) {x y : ℝ}
    (hx : 0 ≤ x ∧ x < 1/2) (hy : 0 ≤ y ∧ y < 1/2) :
    ((1+1/(k:ℝ))*x^(k-1)*y)^k ≤ (1/8 : ℝ)^k := by
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h₂ : 1+1/(k:ℝ) ≤ 2 := by
    have := (div_le_one (by linarith : (0:ℝ) < k)).mpr h₁
    linarith
  have h₃ : x^(k-1) ≤ (1/2:ℝ)^3 :=
    (pow_le_pow_left₀ hx.1 hx.2.le (k-1)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hx0 := hx.1
  have hy0 := hy.1
  apply pow_le_pow_left₀ (by positivity)
  exact (mul_le_mul (mul_le_mul h₂ h₃ (by positivity) (by norm_num)) hy.2.le
    hy0 (by norm_num)).trans (by norm_num)

/-- Constant sample sizes suffice at the quadratic density threshold.
The charged costs fit the available common-neighbor budget and every term
of the admissibility sum is at most 8 to the negative sample size. -/
theorem largeAdmissible (h : ℕ) (hh : 50 ≤ h) (V : ℤ)
    (hV : (↑(h*h/6 : ℕ) : ℤ) < V) :
    ∃ k L : ℕ → ℕ, Admissible (h-1) V (↑(h*h/6 : ℕ)) k L := by
  let k := h / 11
  let L : ℕ → ℕ := fun _ => k+1+k/2
  have hk : 4 ≤ k := by unfold k; omega
  have hs : (S L (h-1-1) : ℤ) ≤ (↑(h*h/6 : ℕ) : ℤ) := by
    unfold L
    rw [uniform_cost]
    exact_mod_cast cost_budget h k hh rfl
  have hπ := pi_bounds V _ L (h-1) hV hs
  refine ⟨fun _ => k,L,fun _ _ _ => by change 1 ≤ k; omega,fun _ _ _ => by change 1 ≤ k+1+k/2; omega,
    hs,hV,?_,?_⟩
  · intro i hi him
    have hpi := hπ i (by omega)
    have hfloor : ⌊(k : ℝ) * pi V (↑(h*h/6 : ℕ)) L i⌋₊ ≤ k/2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      have hmul := Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) hpi.1)
      have hreal : (⌊(k : ℝ) * pi V (↑(h*h/6 : ℕ)) L i⌋₊ : ℝ) * 2 ≤ (k : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hpi.2.le (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      exact_mod_cast hreal
    simp only [ellPi,L,ite_eq_right (by omega : k ≠ 1)]
    exact Nat.add_le_add_left hfloor _
  · intro i hi him
    change ∑ a ∈ Ico 1 i, ((1+1/(k:ℝ))*pi V (↑(h*h/6 : ℕ)) L a^(k-1)*pi V (↑(h*h/6 : ℕ)) L i)^k <
      1 / ((k:ℝ)+1)
    have hcard : (Ico 1 i).card ≤ h := by rw [Nat.card_Ico]; omega
    apply lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ => (1/8:ℝ)^k)
      (fun a ha => uniform_term k hk (hπ a (by have := (mem_Ico.mp ha).2; omega))
        (hπ i (by omega))))
    rw [sum_const,nsmul_eq_mul,div_pow,one_pow,←mul_div_assoc,mul_one]
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    have hbound : (Ico 1 i).card * (k+1) < 8^k := by
      have hx : h < 11*(k+1) := by unfold k; omega
      nlinarith [geometric_budget k hk]
    exact_mod_cast hbound

end KtMinor45
