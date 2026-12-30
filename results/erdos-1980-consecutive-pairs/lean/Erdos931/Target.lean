import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Exact Formal Target Statements for Erdős Problem 931

This file pins the exact formal target types without weakening:
- `Erdos931Statement`: upstream `google-deepmind/formal-conjectures` `Erdos931.erdos_931`.
- `AdditionalConditionStatement`: `Erdos931.erdos_931.variants.additional_condition`.
- `PositiveStartsStatement` / `PositiveStartsRadStatement`: shifted positive-start forms
  matching Theorem A of the manuscript (`x = n₁ + 1`, `y = n₂ + 1`).
- `ReverseOrderStatement`: Theorem B classifying infinite solutions in the reverse order
  (`3 ≤ ℓ < k`) via Venkat's Pell family `U + v√8 = (3 + √8)^j`, `j ≥ 3`.
-/

namespace Erdos931

/-- Block product `P_k(x) = ∏_{i=0}^{k-1} (x + i)`. -/
def blockProd (k x : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, (x + i)

/-- Radical `rad(n)`: product of the distinct prime divisors of `n`. -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Fundamental Pell sequence `(U_j, v_j)` defined by `U_j + v_j √8 = (3 + √8)^j`. -/
def pellU : ℕ → ℕ
  | 0 => 1
  | j + 1 => 3 * pellU j + 8 * pellV j
where
  /-- Companion sequence `v_j` for `U_j + v_j √8 = (3 + √8)^j`. -/
  pellV : ℕ → ℕ
    | 0 => 0
    | j + 1 => pellU j + 3 * pellV j

/-- Companion sequence `v_j` for `U_j + v_j √8 = (3 + √8)^j`. -/
abbrev pellV : ℕ → ℕ := pellU.pellV

/-- Venkat's Pell pair `(s_j, t_j) = (v_j - 1, (U_j - 3) / 2)` for `(ℓ, k) = (3, 4)`. -/
def pellPair (j : ℕ) : ℕ × ℕ :=
  (pellV j - 1, (pellU j - 3) / 2)

/-- Exact upstream `google-deepmind/formal-conjectures` statement `Erdos931.erdos_931`. -/
def Erdos931Statement : Prop :=
  ∀ (k₁ k₂ : ℕ), k₂ ≥ 3 → k₂ ≤ k₁ →
    { p : ℕ × ℕ | match p with
      | (n₁, n₂) => n₁ + k₁ ≤ n₂ ∧
        (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors }.Finite

/-- Corollary `Erdos931.erdos_931.variants.additional_condition`. -/
def AdditionalConditionStatement : Prop :=
  ∀ (k₁ k₂ : ℕ), k₂ ≥ 3 → k₂ ≤ k₁ →
    { p : ℕ × ℕ | match p with
      | (n₁, n₂) => n₁ + k₁ ≤ n₂ ∧ n₂ ≤ 2 * (n₁ + k₁) ∧
        (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors }.Finite

/-- Positive-start formulation with `primeFactors` equality (`x = n₁ + 1`, `y = n₂ + 1`). -/
def PositiveStartsStatement : Prop :=
  ∀ (k l : ℕ), 3 ≤ l → l ≤ k →
    { p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + k ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors }.Finite

/-- Manuscript Theorem A statement with `rad` equality on positive starts. -/
def PositiveStartsRadStatement : Prop :=
  ∀ (k l : ℕ), 3 ≤ l → l ≤ k →
    { p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + k ≤ p.2 ∧
      rad (blockProd k p.1) = rad (blockProd l p.2) }.Finite

/-- Manuscript Theorem B (reverse order `3 ≤ ℓ < k`): up to finitely many pairs,
every equal-support disjoint pair belongs to Venkat's Pell family for `(3, 4)` with `j ≥ 3`. -/
def ReverseOrderStatement : Prop :=
  ∀ (l k : ℕ), 3 ≤ l → l < k →
    ({ p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + l ≤ p.2 ∧
        (blockProd l p.1).primeFactors = (blockProd k p.2).primeFactors } \
      if l = 3 ∧ k = 4 then { p | ∃ j ≥ 3, p = pellPair j } else ∅).Finite

end Erdos931
