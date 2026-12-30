import Erdos931.Target
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Exact Statement Translations and Finiteness Projections

Proves the equivalences between:
1. `Erdos931Statement` (`n₁, n₂ : ℕ`, `Finset.Icc 1 k`) and `PositiveStartsStatement`
   (`x = n₁ + 1 ≥ 1`, `y = n₂ + 1 ≥ 1`, `Finset.range k`).
2. `primeFactors` equality and `rad` equality on positive integers (`blockProd k x > 0`).
3. Finiteness of pairs `(n₁, n₂)` and finiteness of later starts `n₂` (fixed later start
   admits only finitely many earlier starts).
4. `AdditionalConditionStatement` as an immediate corollary of `Erdos931Statement`.
-/

namespace Erdos931

/-- Shifting `Finset.range k` by `+ 1` yields `Finset.Icc 1 k`. -/
theorem blockProd_eq_prod_Icc (k n : ℕ) :
    blockProd k (n + 1) = ∏ i ∈ Finset.Icc 1 k, (n + i) := by
  unfold blockProd
  refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    omega

/-- Every block product starting at `x ≥ 1` is strictly positive. -/
theorem blockProd_pos (k x : ℕ) (hx : 1 ≤ x) : 0 < blockProd k x := by
  unfold blockProd
  exact Finset.prod_pos fun i _ => by omega

/-- Prime factors of a block product equal the union of prime factors of its entries. -/
theorem blockProd_primeFactors_eq_biUnion (k x : ℕ) (hx : 1 ≤ x) :
    (blockProd k x).primeFactors = (Finset.range k).biUnion (fun i => (x + i).primeFactors) := by
  unfold blockProd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    have h1 : ∏ i ∈ Finset.range k, (x + i) ≠ 0 := (blockProd_pos k x hx).ne'
    have h2 : x + k ≠ 0 := by omega
    rw [Nat.primeFactors_mul h1 h2, ih]

/-- For a finite set `s` of primes, the prime factors of `∏ p ∈ s, p` are exactly `s`. -/
theorem primeFactors_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have haP : a.Prime := hs a (Finset.mem_insert_self a t)
    have htP : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have ht_ne : ∏ p ∈ t, p ≠ 0 :=
      (Finset.prod_pos fun p hp => (htP p hp).pos).ne'
    rw [Finset.prod_insert ha, Nat.primeFactors_mul haP.ne_zero ht_ne,
      haP.primeFactors, ih htP, Finset.singleton_union]

/-- The prime factors of `rad n` equal the prime factors of `n`. -/
theorem primeFactors_rad (n : ℕ) : (rad n).primeFactors = n.primeFactors := by
  unfold rad
  exact primeFactors_prod_primes n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)

/-- For arbitrary naturals `a, b`, equality of `primeFactors` is equivalent to equality of `rad`. -/
theorem primeFactors_eq_iff_rad_eq (a b : ℕ) :
    a.primeFactors = b.primeFactors ↔ rad a = rad b := by
  constructor
  · intro h
    unfold rad
    rw [h]
  · intro h
    rw [← primeFactors_rad a, ← primeFactors_rad b, h]

/-- Shifting `(n₁, n₂) ↦ (n₁ + 1, n₂ + 1)` translates `Erdos931Statement` into
`PositiveStartsStatement` (retaining `n₁ = 0 ↔ x = 1` and adjacency `x + k ≤ y`). -/
theorem erdos_931_iff_positive_starts : Erdos931Statement ↔ PositiveStartsStatement := by
  unfold Erdos931Statement PositiveStartsStatement
  constructor
  · intro h k l hl hlk
    have hfin := h k l hl hlk
    let shift : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 1, p.2 + 1)
    refine (hfin.image shift).subset ?_
    rintro ⟨x, y⟩ ⟨hx, hy, hxy, hpf⟩
    refine ⟨(x - 1, y - 1), ?_, ?_⟩
    · refine ⟨by omega, ?_⟩
      have hx1 : x - 1 + 1 = x := by omega
      have hy1 : y - 1 + 1 = y := by omega
      rw [← blockProd_eq_prod_Icc, ← blockProd_eq_prod_Icc, hx1, hy1]
      exact hpf
    · simp only [shift, Prod.mk.injEq]
      omega
  · intro h k l hl hlk
    have hfin := h k l hl hlk
    let shift : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 1, p.2 + 1)
    have hinj : Function.Injective shift := by
      intro p q hpq
      simp only [shift, Prod.mk.injEq] at hpq
      exact Prod.ext (by omega) (by omega)
    refine hfin.preimage (hinj.injOn) |>.subset ?_
    rintro ⟨n₁, n₂⟩ ⟨hord, hpf⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, shift]
    refine ⟨by omega, by omega, by omega, ?_⟩
    simp only [blockProd_eq_prod_Icc]
    exact hpf

/-- Equivalence of `primeFactors` and `rad` formulations on positive starts. -/
theorem positive_starts_iff_rad : PositiveStartsStatement ↔ PositiveStartsRadStatement := by
  unfold PositiveStartsStatement PositiveStartsRadStatement
  constructor <;> intro h k l hl hlk <;>
    simpa only [primeFactors_eq_iff_rad_eq] using h k l hl hlk

/-- `Erdos931Statement` immediately implies `AdditionalConditionStatement`. -/
theorem additional_condition_of_erdos_931 (h : Erdos931Statement) :
    AdditionalConditionStatement := by
  intro k₁ k₂ hk₂ hle
  exact (h k₁ k₂ hk₂ hle).subset fun p hp => ⟨hp.1, hp.2.2⟩

/-- For any fixed later start `n₂`, there are only finitely many earlier starts `n₁`
satisfying `n₁ + k₁ ≤ n₂`. -/
theorem finite_earlier_starts_of_fixed_later (k₁ n₂ : ℕ) :
    { n₁ : ℕ | n₁ + k₁ ≤ n₂ }.Finite :=
  (Set.finite_le_nat n₂).subset fun _ h => by
    change _ ≤ n₂
    change _ + k₁ ≤ n₂ at h
    omega

/-- Pair finiteness is equivalent to finiteness of the projected set of later starts `n₂`. -/
theorem pairs_finite_iff_snd_finite (k₁ : ℕ) (P : ℕ → ℕ → Prop) :
    { p : ℕ × ℕ | p.1 + k₁ ≤ p.2 ∧ P p.1 p.2 }.Finite ↔
    { n₂ : ℕ | ∃ n₁, n₁ + k₁ ≤ n₂ ∧ P n₁ n₂ }.Finite := by
  constructor
  · intro h
    refine (h.image Prod.snd).subset ?_
    rintro n₂ ⟨n₁, hle, hP⟩
    exact ⟨(n₁, n₂), ⟨hle, hP⟩, rfl⟩
  · intro h
    have hprod : (⋃ n₂ ∈ { n₂ : ℕ | ∃ n₁, n₁ + k₁ ≤ n₂ ∧ P n₁ n₂ },
        (Set.Iic n₂) ×ˢ ({n₂} : Set ℕ)).Finite :=
      h.biUnion fun n₂ _ => (Set.finite_Iic n₂).prod (Set.finite_singleton n₂)
    refine hprod.subset ?_
    rintro ⟨n₁, n₂⟩ ⟨hle, hP⟩
    exact Set.mem_biUnion ⟨n₁, hle, hP⟩ ⟨by change n₁ ≤ n₂; omega, rfl⟩

end Erdos931
