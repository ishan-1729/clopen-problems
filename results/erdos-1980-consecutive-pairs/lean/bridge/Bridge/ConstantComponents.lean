import Erdos931.Target
import Erdos931.Translation
import Erdos931.Geom.Config
import OAI.NumberTheory.ABC.Main
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Constant-Coordinate Finiteness via `OAI.NumberTheory.ABC`

Ruling out horizontal and vertical components in Proposition 2.1: if one block start is fixed
(fixing the finite prime support `P`), then any matching block of length `≥ 2` produces a
consecutive `P`-smooth pair `(y, y + 1)`. Applying `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`
at `ε = 1` to the coprime triple `(1, y, y + 1)` bounds `y + 1 < K * R^2` in ~15 lines of pure
arithmetic, with zero scheme theory and zero custom axioms.
-/

namespace Bridge

open Erdos931

/-- `OAI.NumberTheory.ABC.radical` agrees definitionally with `Erdos931.rad`. -/
theorem radical_eq_rad (n : ℕ) : OAI.NumberTheory.ABC.radical n = Erdos931.rad n := rfl

/-- Any block of length `k ≥ 2` starting at `x` is divisible by `x * (x + 1)`. -/
theorem mul_succ_dvd_blockProd {k x : ℕ} (hk : 2 ≤ k) :
    x * (x + 1) ∣ blockProd k x := by
  unfold blockProd
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range k := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    omega
  have hdvd := Finset.prod_dvd_prod_of_subset ({0, 1} : Finset ℕ) (Finset.range k) (fun i => x + i) hsub
  have hpair : ∏ i ∈ ({0, 1} : Finset ℕ), (x + i) = x * (x + 1) := by
    rw [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1), add_zero]
  rwa [hpair] at hdvd

/-- Størmer-type consecutive `P`-smooth finiteness via `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`.
For any finite set `P` of naturals, only finitely many positive integers `y` have all prime factors
of `y * (y + 1)` contained in `P`. -/
theorem finite_consecutive_smooth (P : Finset ℕ) :
    { y : ℕ | 1 ≤ y ∧ (y * (y + 1)).primeFactors ⊆ P }.Finite := by
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul 1 zero_lt_one
  let P' : Finset ℕ := P.filter Nat.Prime
  let R : ℕ := ∏ p ∈ P', p
  obtain ⟨N, hN⟩ := exists_nat_ge (max K 0 * (R : ℝ) ^ 2)
  refine (Set.finite_Iic N).subset ?_
  intro y hy
  rcases hy with ⟨hy1, hsub⟩
  change y ≤ N
  have hcop : ({1, y, y + 1} : Set ℕ).Pairwise Nat.Coprime := by
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_right _
    · exact absurd rfl huv
    · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    · exact Nat.coprime_one_right _
    · exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    · exact absurd rfl huv
  have habc := hK 1 y (y + 1) Nat.one_pos (by omega) (by omega) hcop (by omega)
  have hmul : 1 * y * (y + 1) = y * (y + 1) := by ring
  rw [hmul] at habc
  have hsub' : (y * (y + 1)).primeFactors ⊆ P' := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨hsub hp, Nat.prime_of_mem_primeFactors hp⟩
  have hrad_le : OAI.NumberTheory.ABC.radical (y * (y + 1)) ≤ R := by
    rw [radical_eq_rad]
    unfold rad
    exact Finset.prod_le_prod_of_subset_of_one_le hsub' fun p hp _ =>
      (Finset.mem_filter.mp hp).2.one_le
  have hrad_pos : (0 : ℝ) < (OAI.NumberTheory.ABC.radical (y * (y + 1)) : ℝ) := by
    rw [radical_eq_rad]
    unfold rad
    exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hexp : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast] at habc
  have hK_le : K ≤ max K 0 := le_max_left K 0
  have hrad_sq : (OAI.NumberTheory.ABC.radical (y * (y + 1)) : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
    have hleR : (OAI.NumberTheory.ABC.radical (y * (y + 1)) : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast hrad_le
    exact pow_le_pow_left₀ hrad_pos.le hleR 2
  have hbound : ((y + 1 : ℕ) : ℝ) < (N : ℝ) + 1 := by
    calc ((y + 1 : ℕ) : ℝ)
        < K * (OAI.NumberTheory.ABC.radical (y * (y + 1)) : ℝ) ^ 2 := habc
      _ ≤ max K 0 * (R : ℝ) ^ 2 :=
          mul_le_mul hK_le hrad_sq (sq_nonneg _) (le_max_right K 0)
      _ ≤ (N : ℝ) := hN
      _ < (N : ℝ) + 1 := lt_add_one (N : ℝ)
  have hnat : y + 1 < N + 1 := by exact_mod_cast hbound
  omega

/-- Fixing the first start `x` leaves only finitely many positive starts `y` whose length-`l`
block (`l ≥ 2`) shares the prime support of `blockProd k x`. -/
theorem finite_snd_of_fixed_fst {k l : ℕ} (hl : 2 ≤ l) (x : ℕ) :
    { y : ℕ | 1 ≤ y ∧ (blockProd l y).primeFactors = (blockProd k x).primeFactors }.Finite := by
  refine (finite_consecutive_smooth (blockProd k x).primeFactors).subset ?_
  rintro y ⟨hy1, hpf⟩
  refine ⟨hy1, ?_⟩
  rw [← hpf]
  exact Nat.primeFactors_mono (mul_succ_dvd_blockProd hl) (blockProd_pos l y hy1).ne'

/-- Symmetric statement: fixing the second start `y` leaves only finitely many positive starts `x`
whose length-`k` block (`k ≥ 2`) shares the prime support of `blockProd l y`. -/
theorem finite_fst_of_fixed_snd {k l : ℕ} (hk : 2 ≤ k) (y : ℕ) :
    { x : ℕ | 1 ≤ x ∧ (blockProd k x).primeFactors = (blockProd l y).primeFactors }.Finite := by
  refine (finite_consecutive_smooth (blockProd l y).primeFactors).subset ?_
  rintro x ⟨hx1, hpf⟩
  refine ⟨hx1, ?_⟩
  rw [← hpf]
  exact Nat.primeFactors_mono (mul_succ_dvd_blockProd hk) (blockProd_pos k x hx1).ne'

/-- In any set `S` of positive equal-support block pairs (`k, l ≥ 2`), only finitely many pairs
have first coordinate `≤ M`. -/
theorem finite_fst_le_of_equalSupport {k l : ℕ} (hl : 2 ≤ l) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors)
    (M : ℕ) :
    { p ∈ S | p.1 ≤ M }.Finite := by
  have hU : (⋃ x ∈ Set.Iic M, ({x} : Set ℕ) ×ˢ
      { y : ℕ | 1 ≤ y ∧ (blockProd l y).primeFactors = (blockProd k x).primeFactors }).Finite :=
    (Set.finite_Iic M).biUnion fun x _ =>
      (Set.finite_singleton x).prod (finite_snd_of_fixed_fst hl x)
  refine hU.subset ?_
  rintro ⟨x, y⟩ ⟨hpS, hxM⟩
  have ⟨_, hy1, hpf⟩ := hS (x, y) hpS
  exact Set.mem_biUnion hxM ⟨rfl, hy1, hpf.symm⟩

/-- In any set `S` of positive equal-support block pairs (`k, l ≥ 2`), only finitely many pairs
have second coordinate `≤ M`. -/
theorem finite_snd_le_of_equalSupport {k l : ℕ} (hk : 2 ≤ k) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors)
    (M : ℕ) :
    { p ∈ S | p.2 ≤ M }.Finite := by
  have hU : (⋃ y ∈ Set.Iic M,
      { x : ℕ | 1 ≤ x ∧ (blockProd k x).primeFactors = (blockProd l y).primeFactors } ×ˢ
      ({y} : Set ℕ)).Finite :=
    (Set.finite_Iic M).biUnion fun y _ =>
      (finite_fst_of_fixed_snd hk y).prod (Set.finite_singleton y)
  refine hU.subset ?_
  rintro ⟨x, y⟩ ⟨hpS, hyM⟩
  have ⟨hx1, _, hpf⟩ := hS (x, y) hpS
  exact Set.mem_biUnion hyM ⟨⟨hx1, hpf⟩, rfl⟩

/-- Any infinite set `S` of positive equal-support block pairs (`k, l ≥ 2`) contains pairs with
arbitrarily large coordinates in both slots simultaneously. -/
theorem exists_large_pair_of_infinite {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors)
    (hinf : S.Infinite) (M : ℕ) :
    ∃ p ∈ S, M < p.1 ∧ M < p.2 := by
  have hbad : ({ p ∈ S | p.1 ≤ M } ∪ { p ∈ S | p.2 ≤ M }).Finite :=
    (finite_fst_le_of_equalSupport hl S hS M).union (finite_snd_le_of_equalSupport hk S hS M)
  obtain ⟨p, hpS, hpnot⟩ := (hinf.sdiff hbad).nonempty
  refine ⟨p, hpS, ?_, ?_⟩
  · by_contra hle
    exact hpnot (Or.inl ⟨hpS, Nat.not_lt.mp hle⟩)
  · by_contra hle
    exact hpnot (Or.inr ⟨hpS, Nat.not_lt.mp hle⟩)

/-- Extract a sequence `seq : ℕ → ℕ × ℕ` in an infinite equal-support set `S` whose coordinates
both diverge to `+∞`. -/
theorem exists_tendsto_seq_of_infinite {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors)
    (hinf : S.Infinite) :
    ∃ seq : ℕ → ℕ × ℕ,
      (∀ r : ℕ, seq r ∈ S) ∧
      (∀ r : ℕ, r < (seq r).1 ∧ r < (seq r).2) := by
  choose f hfS hflt using fun r : ℕ => exists_large_pair_of_infinite hk hl S hS hinf r
  exact ⟨f, hfS, hflt⟩

end Bridge
