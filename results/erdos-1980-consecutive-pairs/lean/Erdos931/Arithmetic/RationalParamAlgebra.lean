import Erdos931.Geom.Config
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Pure Algebraic Pole-Case Reduction on `RatFunc ℚ`

This module proves the complete pure-algebra half of Proposition 2.1: given nonconstant rational
functions `x_u, y_u : RatFunc ℚ` generating `ℂ(u)` over `ℂ`, with boundary divisor
`D₀ = poles(x_u) ∪ poles(y_u) ∪ (marks(x_u, k) △ marks(y_u, l))` of cardinality at most `2` on
`ℙ¹(ℂ)` (`Option ℂ`), and an unbounded rational sequence `u_r : ℕ → ℚ` evaluating to ordered pairs
`(x + k - 1, y + l - 1)` from `S`, we construct `Nonempty (GeomConfig k l dir S)`:

- **Case 1 (1 geometric pole)**: Galois/Vieta rationality forces the unique pole into `ℙ¹(ℚ)`;
  a `ℚ`-Möbius transformation moves it to `∞` and `z ↦ ±z` extracts an unbounded positive
  subsequence, producing `OnePoleConfig k l dir S` (retaining `Polynomial ℚ`).
- **Case 2a (2 distinct `ℚ`-rational poles)**: a `ℚ`-Möbius transformation moves them to `0, ∞`;
  elementary numerator/denominator divisibility in `ℤ` forces the rational parameter into a finite
  set, contradicting `x_u(u_r) → +∞`.
- **Case 2b (2 nonreal quadratic conjugate poles)**: negative discriminant forces uniform
  boundedness of `|x_u(u)|` on `ℝ`, contradicting `x_u(u_r) → +∞`.
- **Case 2c (2 real quadratic conjugate poles)**: the common minimal quadratic `q ∈ ℚ[X]` forces
  `x_u.denom = q^a`, `y_u.denom = q^b` (equal pole orders `a, b ≥ 1`) and exact mark equality
  `marks(x_u, k) = marks(y_u, l)`. The real Möbius map `z = (u - r₁) / (u - r₂)` followed by one
  of `z ↦ ±z^{±1}` produces `TwoPolesConfig k l dir S`.

Zero `OAI` imports, zero `sorry`, zero axioms beyond `[propext, Classical.choice, Quot.sound]`.
-/

namespace Erdos931
namespace Arithmetic

open Polynomial
open scoped Classical

private theorem eval_map_of_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Polynomial R) (x : R) : (p.map f).eval (f x) = f (p.eval x) := by
  rw [Polynomial.eval_map, ← Polynomial.eval₂_id, Polynomial.hom_eval₂]
  rfl

private theorem aeval_poly_eq_comp (p q : Polynomial ℂ) :
    Polynomial.aeval q p = p.comp q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [map_add, Polynomial.add_comp, h₁, h₂]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
    rfl

private theorem natDegree_X_sub_one {K : Type*} [Field K] :
    (Polynomial.X - 1 : Polynomial K).natDegree = 1 := by
  rw [show (1 : Polynomial K) = Polynomial.C 1 from rfl, Polynomial.natDegree_X_sub_C]

/-! ### Section 1: `RatFunc ℚ` poles, marked preimages, and input interface -/

/-- Canonical embedding `ℚ[X] →+* ℂ[X]` lifted to `RatFunc ℚ →+* RatFunc ℂ`. -/
noncomputable def ratFuncToC : RatFunc ℚ →+* RatFunc ℂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective))

theorem ratFuncToC_eq_num_div_denom (r : RatFunc ℚ) :
    ratFuncToC r =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (r.num.map (algebraMap ℚ ℂ)) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (r.denom.map (algebraMap ℚ ℂ)) := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  unfold ratFuncToC
  rw [map_div₀]
  have h1 : ∀ p : Polynomial ℚ,
      RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ ℂ))
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective))
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.map (algebraMap ℚ ℂ)) := by
    intro p
    change RatFunc.map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective))
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) = _
    rw [← RatFunc.ofFractionRing_algebraMap, ← Localization.mk_one_eq_algebraMap,
      RatFunc.map_apply_ofFractionRing_mk]
    simp [RatFunc.ofFractionRing_algebraMap]
  rw [h1, h1]

/-- Evaluation of `r : RatFunc ℚ` at `u : ℚ` using its reduced numerator and monic denominator. -/
noncomputable def ratFuncEvalQ (r : RatFunc ℚ) (u : ℚ) : ℚ :=
  r.num.eval u / r.denom.eval u

/-- A rational function `r : RatFunc ℚ` is nonconstant iff `deg(num) ≥ 1` or `deg(denom) ≥ 1`. -/
def IsNonconst (r : RatFunc ℚ) : Prop :=
  1 ≤ r.num.natDegree ∨ 1 ≤ r.denom.natDegree

/-- Finite complex poles of `r : RatFunc ℚ` (roots of `r.denom` in `ℂ`). -/
noncomputable def finitePoles (r : RatFunc ℚ) : Finset ℂ :=
  (r.denom.map (algebraMap ℚ ℂ)).roots.toFinset

/-- Whether `∞` (`none : Option ℂ`) is a pole of `r : RatFunc ℚ`. -/
def hasInfPole (r : RatFunc ℚ) : Prop :=
  r.denom.natDegree < r.num.natDegree

/-- Pole set of `r : RatFunc ℚ` in `ℙ¹(ℂ) = Option ℂ`. -/
noncomputable def polesP1 (r : RatFunc ℚ) : Finset (Option ℂ) :=
  (finitePoles r).image some ∪ if hasInfPole r then {none} else ∅

/-- Finite complex preimages of `{0, ..., k - 1}` under `r : RatFunc ℚ`. -/
noncomputable def finiteMarks (r : RatFunc ℚ) (k : ℕ) : Finset ℂ :=
  (Finset.range k).biUnion fun i =>
    (r.num.map (algebraMap ℚ ℂ) -
      Polynomial.C (i : ℂ) * r.denom.map (algebraMap ℚ ℂ)).roots.toFinset

/-- Whether `r(∞) ∈ {0, ..., k - 1}`. -/
def hasInfMark (r : RatFunc ℚ) (k : ℕ) : Prop :=
  r.num.natDegree ≤ r.denom.natDegree ∧
    ∃ i ∈ Finset.range k, r.num.coeff r.denom.natDegree = (i : ℚ)

/-- Marked preimages of `{0, ..., k - 1}` under `r : RatFunc ℚ` in `ℙ¹(ℂ) = Option ℂ`. -/
noncomputable def marksP1 (r : RatFunc ℚ) (k : ℕ) : Finset (Option ℂ) :=
  (finiteMarks r k).image some ∪ if hasInfMark r k then {none} else ∅

/-- Reduced boundary divisor `D₀` on `ℙ¹(ℂ)`: union of all poles of `x_u, y_u` and the symmetric
difference of their marked preimages. -/
noncomputable def boundaryP1 (x_u y_u : RatFunc ℚ) (k l : ℕ) : Finset (Option ℂ) :=
  polesP1 x_u ∪ polesP1 y_u ∪ symmDiff (marksP1 x_u k) (marksP1 y_u l)

/-- Pure `RatFunc ℚ` data coming out of the smooth genus-0 curve parametrization in `Bridge/`. -/
structure RationalParamData (k l : ℕ) (dir : OrderDir) (S : Set (ℕ × ℕ)) where
  x_u : RatFunc ℚ
  y_u : RatFunc ℚ
  hx_nc : IsNonconst x_u
  hy_nc : IsNonconst y_u
  birat :
    IntermediateField.adjoin ℂ ({ratFuncToC x_u, ratFuncToC y_u} : Set (RatFunc ℂ)) = ⊤
  hD0 : (boundaryP1 x_u y_u k l).card ≤ 2
  u : ℕ → ℚ
  u_nonpole_x : ∀ r : ℕ, x_u.denom.eval (u r) ≠ 0
  u_nonpole_y : ∀ r : ℕ, y_u.denom.eval (u r) ≠ 0
  u_vals : ∀ r : ℕ, ∃ x y : ℕ,
    OrderedStarts k l dir x y ∧
    (x, y) ∈ S ∧
    ratFuncEvalQ x_u (u r) = ((x + k - 1 : ℕ) : ℚ) ∧
    ratFuncEvalQ y_u (u r) = ((y + l - 1 : ℕ) : ℚ)
  u_x_tendsto : ∀ M : ℚ, ∃ N : ℕ, ∀ r ≥ N, M < ratFuncEvalQ x_u (u r)

private theorem mem_finitePoles_iff {r : RatFunc ℚ} {α : ℂ} :
    α ∈ finitePoles r ↔ (r.denom.map (algebraMap ℚ ℂ)).eval α = 0 := by
  unfold finitePoles
  have hne : r.denom.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro h
    exact r.denom_ne_zero (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective (by simpa using h))
  simp [Polynomial.mem_roots hne]

private theorem mem_polesP1_some_iff {r : RatFunc ℚ} {α : ℂ} :
    some α ∈ polesP1 r ↔ (r.denom.map (algebraMap ℚ ℂ)).eval α = 0 := by
  unfold polesP1
  split_ifs <;> simp [mem_finitePoles_iff]

private theorem mem_polesP1_none_iff {r : RatFunc ℚ} :
    none ∈ polesP1 r ↔ hasInfPole r := by
  unfold polesP1
  split_ifs <;> simp [*]

private theorem num_sub_C_mul_denom_ne_zero {r : RatFunc ℚ} (hr : IsNonconst r) (c : ℚ) :
    r.num - Polynomial.C c * r.denom ≠ 0 := by
  intro h0
  have heq : r.num = Polynomial.C c * r.denom := sub_eq_zero.mp h0
  have hcop : IsCoprime r.num r.denom := r.isCoprime_num_denom
  have hdvd : r.denom ∣ 1 := by
    obtain ⟨a, b, hab⟩ := hcop
    refine ⟨a * Polynomial.C c + b, ?_⟩
    rw [heq] at hab
    linear_combination -hab
  have hdeg0 : r.denom.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd)
  have hdenom1 : r.denom = 1 := Polynomial.eq_one_of_monic_natDegree_zero r.monic_denom hdeg0
  have hnumdeg : r.num.natDegree = 0 := by
    rw [heq, hdenom1, mul_one, Polynomial.natDegree_C]
  rcases hr with h1 | h2 <;> omega

private theorem mem_finiteMarks_iff {r : RatFunc ℚ} (hr : IsNonconst r) {k : ℕ} {α : ℂ} :
    α ∈ finiteMarks r k ↔
      ∃ i ∈ Finset.range k,
        (r.num.map (algebraMap ℚ ℂ)).eval α -
          (i : ℂ) * (r.denom.map (algebraMap ℚ ℂ)).eval α = 0 := by
  unfold finiteMarks
  simp only [Finset.mem_biUnion, Multiset.mem_toFinset]
  constructor
  · rintro ⟨i, hi, hroot⟩
    have hne : r.num.map (algebraMap ℚ ℂ) -
        Polynomial.C (i : ℂ) * r.denom.map (algebraMap ℚ ℂ) ≠ 0 := by
      have hq := num_sub_C_mul_denom_ne_zero hr (i : ℚ)
      intro h0
      apply hq
      apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C] using h0
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C] at hroot
    exact ⟨i, hi, hroot⟩
  · rintro ⟨i, hi, heval⟩
    refine ⟨i, hi, ?_⟩
    have hne : r.num.map (algebraMap ℚ ℂ) -
        Polynomial.C (i : ℂ) * r.denom.map (algebraMap ℚ ℂ) ≠ 0 := by
      have hq := num_sub_C_mul_denom_ne_zero hr (i : ℚ)
      intro h0
      apply hq
      apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C] using h0
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C]
    exact heval

private theorem mem_marksP1_some_iff {r : RatFunc ℚ} (hr : IsNonconst r) {k : ℕ} {α : ℂ} :
    some α ∈ marksP1 r k ↔
      ∃ i ∈ Finset.range k,
        (r.num.map (algebraMap ℚ ℂ)).eval α -
          (i : ℂ) * (r.denom.map (algebraMap ℚ ℂ)).eval α = 0 := by
  unfold marksP1
  split_ifs <;> simp [mem_finiteMarks_iff hr]

private theorem mem_marksP1_none_iff {r : RatFunc ℚ} {k : ℕ} :
    none ∈ marksP1 r k ↔ hasInfMark r k := by
  unfold marksP1
  split_ifs <;> simp [*]

private theorem isCoprime_map_C (r : RatFunc ℚ) :
    IsCoprime (r.num.map (algebraMap ℚ ℂ)) (r.denom.map (algebraMap ℚ ℂ)) := by
  obtain ⟨a, b, hab⟩ := r.isCoprime_num_denom
  refine ⟨a.map (algebraMap ℚ ℂ), b.map (algebraMap ℚ ℂ), ?_⟩
  have h := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hab
  simpa [Polynomial.map_add, Polynomial.map_mul] using h

private theorem disjoint_polesP1_marksP1 {r : RatFunc ℚ} (hr : IsNonconst r) (k : ℕ) :
    Disjoint (polesP1 r) (marksP1 r k) := by
  rw [Finset.disjoint_left]
  intro p hp hm
  cases p with
  | none =>
    rw [mem_polesP1_none_iff] at hp
    rw [mem_marksP1_none_iff] at hm
    unfold hasInfPole at hp
    unfold hasInfMark at hm
    omega
  | some α =>
    rw [mem_polesP1_some_iff] at hp
    rw [mem_marksP1_some_iff hr] at hm
    obtain ⟨i, _, hi⟩ := hm
    have hnum0 : (r.num.map (algebraMap ℚ ℂ)).eval α = 0 := by
      rw [hp, mul_zero, sub_zero] at hi
      exact hi
    obtain ⟨a, b, hab⟩ := isCoprime_map_C r
    have h1 := congrArg (Polynomial.eval α) hab
    simp [Polynomial.eval_add, Polynomial.eval_mul, hnum0, hp] at h1

private theorem polesP1_nonempty {r : RatFunc ℚ} (hr : IsNonconst r) :
    (polesP1 r).Nonempty := by
  by_cases hd : 1 ≤ r.denom.natDegree
  · have hdegC : (r.denom.map (algebraMap ℚ ℂ)).natDegree = r.denom.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective _
    have hdeg_pos : 0 < (r.denom.map (algebraMap ℚ ℂ)).degree := by
      rw [Polynomial.degree_eq_natDegree (by
        intro h0
        have := congrArg Polynomial.natDegree h0
        rw [hdegC, Polynomial.natDegree_zero] at this
        omega)]
      exact_mod_cast (by omega : 0 < (r.denom.map (algebraMap ℚ ℂ)).natDegree)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ (ne_of_gt hdeg_pos)
    refine ⟨some α, ?_⟩
    rw [mem_polesP1_some_iff]
    exact hα
  · refine ⟨none, ?_⟩
    rw [mem_polesP1_none_iff]
    unfold hasInfPole
    rcases hr with h1 | h2 <;> omega

private theorem finitePoles_union_eq_roots_mul (x_u y_u : RatFunc ℚ) :
    finitePoles x_u ∪ finitePoles y_u =
      ((x_u.denom * y_u.denom).map (algebraMap ℚ ℂ)).roots.toFinset := by
  have hx : x_u.denom.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro h; exact x_u.denom_ne_zero (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective (by simpa using h))
  have hy : y_u.denom.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro h; exact y_u.denom_ne_zero (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective (by simpa using h))
  ext α
  simp only [Finset.mem_union, finitePoles, Multiset.mem_toFinset, Polynomial.map_mul,
    Polynomial.roots_mul (mul_ne_zero hx hy), Multiset.mem_add]

/-! ### Section 2: Möbius automorphisms on `RatFunc ℂ` and `birat` preservation -/

private theorem mobius_ratFunc_ne_C {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    ¬ ∃ t : ℂ,
      (RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C c * RatFunc.X + RatFunc.C d) =
        RatFunc.C t := by
  rintro ⟨t, ht⟩
  have hden_poly : Polynomial.C c * Polynomial.X + Polynomial.C d ≠ 0 := by
    intro h0
    have hc : c = 0 := by
      have := congrArg (fun p : Polynomial ℂ => p.coeff 1) h0
      simpa using this
    have hd : d = 0 := by
      have := congrArg (fun p : Polynomial ℂ => p.coeff 0) h0
      simpa using this
    apply hdet
    simp [hc, hd]
  have hden : RatFunc.C c * RatFunc.X + RatFunc.C d ≠ 0 := by
    intro h0
    apply hden_poly
    apply FaithfulSMul.algebraMap_injective (Polynomial ℂ) (RatFunc ℂ)
    simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h0
  have hmul : RatFunc.C a * RatFunc.X + RatFunc.C b =
      RatFunc.C t * (RatFunc.C c * RatFunc.X + RatFunc.C d) :=
    (div_eq_iff hden).mp ht
  have hpoly : Polynomial.C a * Polynomial.X + Polynomial.C b =
      Polynomial.C (t * c) * Polynomial.X + Polynomial.C (t * d) := by
    apply FaithfulSMul.algebraMap_injective (Polynomial ℂ) (RatFunc ℂ)
    simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [hmul]
    ring
  have ha : a = t * c := by
    have := congrArg (fun p : Polynomial ℂ => p.coeff 1) hpoly
    simpa using this
  have hb : b = t * d := by
    have := congrArg (fun p : Polynomial ℂ => p.coeff 0) hpoly
    simpa using this
  apply hdet
  rw [ha, hb]
  ring

private noncomputable def mobiusAlgHom (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    RatFunc ℂ →ₐ[ℂ] RatFunc ℂ :=
  let w : RatFunc ℂ :=
    (RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C c * RatFunc.X + RatFunc.C d)
  let htr : Transcendental ℂ w := RatFunc.transcendental_of_ne_C w (mobius_ratFunc_ne_C hdet)
  let hinj : Function.Injective (Polynomial.aeval w : Polynomial ℂ →ₐ[ℂ] RatFunc ℂ) :=
    transcendental_iff_injective.mp htr
  RatFunc.liftAlgHom (Polynomial.aeval w)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj)

private theorem mobiusAlgHom_algebraMap (a b c d : ℂ) (hdet : a * d - b * c ≠ 0)
    (p : Polynomial ℂ) :
    mobiusAlgHom a b c d hdet (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      Polynomial.aeval
        ((RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C c * RatFunc.X + RatFunc.C d)) p := by
  unfold mobiusAlgHom
  have h := RatFunc.liftAlgHom_apply_div'
    (Polynomial.aeval
      ((RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C c * RatFunc.X + RatFunc.C d)))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp
        (RatFunc.transcendental_of_ne_C _ (mobius_ratFunc_ne_C hdet))))
    p 1
  simpa using h

private theorem mobiusAlgHom_X (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    mobiusAlgHom a b c d hdet RatFunc.X =
      (RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C c * RatFunc.X + RatFunc.C d) := by
  conv_lhs => rw [← RatFunc.algebraMap_X]
  rw [mobiusAlgHom_algebraMap, Polynomial.aeval_X]

private theorem mobiusAlgHom_C (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) (z : ℂ) :
    mobiusAlgHom a b c d hdet (RatFunc.C z) = RatFunc.C z := by
  rw [← RatFunc.algebraMap_C, mobiusAlgHom_algebraMap, Polynomial.aeval_C]
  rfl

private theorem ratFunc_algHom_ext {φ ψ : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ}
    (hX : φ RatFunc.X = ψ RatFunc.X) : φ = ψ := by
  ext x
  rw [← RatFunc.num_div_denom x, map_div₀, map_div₀]
  have hpoly : ∀ p : Polynomial ℂ,
      φ (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      ψ (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      have hC : ∀ z : ℂ, φ (RatFunc.C z) = ψ (RatFunc.C z) := fun z => by
        change φ (algebraMap ℂ (RatFunc ℂ) z) = ψ (algebraMap ℂ (RatFunc ℂ) z)
        rw [AlgHom.commutes, AlgHom.commutes]
      rw [hC, hX]
  rw [hpoly, hpoly]

private theorem mobiusAlgHom_comp_inv (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    (mobiusAlgHom a b c d hdet).comp
      (mobiusAlgHom d (-b) (-c) a (fun h => hdet (by linear_combination h))) =
      AlgHom.id ℂ (RatFunc ℂ) := by
  apply ratFunc_algHom_ext
  simp only [AlgHom.comp_apply, AlgHom.id_apply, mobiusAlgHom_X, map_div₀, map_add, map_mul,
    mobiusAlgHom_C]
  have hden_poly : Polynomial.C c * Polynomial.X + Polynomial.C d ≠ 0 := by
    intro h0
    have hc : c = 0 := by simpa using congrArg (fun p : Polynomial ℂ => p.coeff 1) h0
    have hd : d = 0 := by simpa using congrArg (fun p : Polynomial ℂ => p.coeff 0) h0
    apply hdet; simp [hc, hd]
  have hden : RatFunc.C c * RatFunc.X + RatFunc.C d ≠ 0 := by
    intro h0; apply hden_poly
    apply FaithfulSMul.algebraMap_injective (Polynomial ℂ) (RatFunc ℂ)
    simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h0
  have hdetC : RatFunc.C (a * d - b * c) ≠ 0 := by
    intro h0
    apply hdet
    have h1 : Polynomial.C (a * d - b * c) = 0 :=
      FaithfulSMul.algebraMap_injective (Polynomial ℂ) (RatFunc ℂ)
        (by simpa [RatFunc.algebraMap_C] using h0)
    exact Polynomial.C_eq_zero.mp h1
  have hnum :
      RatFunc.C d * ((RatFunc.C a * RatFunc.X + RatFunc.C b) /
        (RatFunc.C c * RatFunc.X + RatFunc.C d)) + RatFunc.C (-b) =
      (RatFunc.C (a * d - b * c) * RatFunc.X) / (RatFunc.C c * RatFunc.X + RatFunc.C d) := by
    rw [eq_div_iff hden, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
    simp only [map_sub, map_mul, map_neg]
    ring
  have hbot :
      RatFunc.C (-c) * ((RatFunc.C a * RatFunc.X + RatFunc.C b) /
        (RatFunc.C c * RatFunc.X + RatFunc.C d)) + RatFunc.C a =
      RatFunc.C (a * d - b * c) / (RatFunc.C c * RatFunc.X + RatFunc.C d) := by
    rw [eq_div_iff hden, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
    simp only [map_sub, map_mul, map_neg]
    ring
  rw [hnum, hbot, div_div_div_cancel_right₀ hden, mul_div_cancel_left₀ _ hdetC]

/-- Möbius `ℂ`-algebra automorphism of `RatFunc ℂ` sending `X ↦ (a X + b) / (c X + d)`. -/
noncomputable def mobiusEquiv (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ :=
  AlgEquiv.ofAlgHom
    (mobiusAlgHom a b c d hdet)
    (mobiusAlgHom d (-b) (-c) a (fun h => hdet (by linear_combination h)))
    (mobiusAlgHom_comp_inv a b c d hdet)
    (by
      have h := mobiusAlgHom_comp_inv d (-b) (-c) a (fun h => hdet (by linear_combination h))
      convert h using 3 <;> ring)

private theorem mobiusEquiv_apply (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) (r : RatFunc ℂ) :
    mobiusEquiv a b c d hdet r = mobiusAlgHom a b c d hdet r := rfl

/-- Applying any `ℂ`-algebra equivalence preserves `IntermediateField.adjoin ℂ {x, y} = ⊤`. -/
private theorem birat_of_algEquiv {x y : RatFunc ℂ}
    (hbirat : IntermediateField.adjoin ℂ ({x, y} : Set (RatFunc ℂ)) = ⊤)
    (e : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ) :
    IntermediateField.adjoin ℂ ({e x, e y} : Set (RatFunc ℂ)) = ⊤ := by
  have himg : ({e x, e y} : Set (RatFunc ℂ)) = e.toAlgHom '' ({x, y} : Set (RatFunc ℂ)) := by
    ext z; simp
  rw [himg, ← IntermediateField.adjoin_map, hbirat]
  ext z
  simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and, iff_true]
  exact ⟨e.symm z, e.apply_symm_apply z⟩

/-! ### Section 3: Monic polynomial root structure over `ℚ` / `ℂ` -/

private theorem eq_one_of_monic_roots_empty {q : Polynomial ℚ} (hm : q.Monic)
    (hroots : (q.map (algebraMap ℚ ℂ)).roots.toFinset = ∅) : q = 1 := by
  have hzero : (q.map (algebraMap ℚ ℂ)).roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    have hmem : a ∈ (q.map (algebraMap ℚ ℂ)).roots.toFinset := Multiset.mem_toFinset.mpr ha
    rw [hroots] at hmem
    exact Finset.notMem_empty a hmem
  have hdegC : (q.map (algebraMap ℚ ℂ)).natDegree = 0 := by
    rw [(IsAlgClosed.splits (q.map (algebraMap ℚ ℂ))).natDegree_eq_card_roots, hzero,
      Multiset.card_zero]
  have hdeg : q.natDegree = 0 := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective q, hdegC]
  exact Polynomial.eq_one_of_monic_natDegree_zero hm hdeg

private theorem coeff_X_sub_C_pow_sub_one (α : ℂ) {d : ℕ} (hd : 1 ≤ d) :
    ((Polynomial.X - Polynomial.C α) ^ d).coeff (d - 1) = -(d : ℂ) * α := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  clear hd
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1).succ - 1 = m + 1 from rfl, pow_succ, Polynomial.coeff_mul_X_sub_C]
    have hlead : ((Polynomial.X - Polynomial.C α) ^ (m + 1)).coeff (m + 1) = 1 := by
      have hm : ((Polynomial.X - Polynomial.C α) ^ (m + 1)).Monic :=
        (Polynomial.monic_X_sub_C α).pow _
      have hdeg : ((Polynomial.X - Polynomial.C α) ^ (m + 1)).natDegree = m + 1 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have h1 := hm.coeff_natDegree
      rwa [hdeg] at h1
    change ((Polynomial.X - Polynomial.C α) ^ (m + 1)).coeff m = -((m + 1 : ℕ) : ℂ) * α at ih
    rw [ih, hlead]
    push_cast
    ring

/-- If a nonconstant monic `q ∈ ℚ[X]` has all its complex roots equal to `α`, then `α ∈ ℚ`
and `q = (X - α)^{deg q}` in `ℚ[X]`. -/
private theorem eq_X_sub_C_pow_of_monic_roots_subset_singleton {q : Polynomial ℚ}
    (hm : q.Monic) (hd : 1 ≤ q.natDegree) {α : ℂ}
    (hsub : (q.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {α}) :
    ∃ a0 : ℚ, α = (a0 : ℂ) ∧ q = (Polynomial.X - Polynomial.C a0) ^ q.natDegree := by
  set qC : Polynomial ℂ := q.map (algebraMap ℚ ℂ)
  have hmC : qC.Monic := hm.map _
  have hdegC : qC.natDegree = q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective q
  have hsplit : qC.Splits := IsAlgClosed.splits qC
  have hcard : qC.roots.card = q.natDegree := by
    rw [← hsplit.natDegree_eq_card_roots, hdegC]
  have hall : ∀ x ∈ qC.roots, x = α := by
    intro x hx
    have hmem : x ∈ qC.roots.toFinset := Multiset.mem_toFinset.mpr hx
    exact Finset.mem_singleton.mp (hsub hmem)
  have hroots_eq : qC.roots = Multiset.replicate q.natDegree α := by
    rw [Multiset.eq_replicate]
    exact ⟨hcard, hall⟩
  have hqC_eq : qC = (Polynomial.X - Polynomial.C α) ^ q.natDegree := by
    rw [hsplit.eq_prod_roots_of_monic hmC, hroots_eq, Multiset.map_replicate, Multiset.prod_replicate]
  have hcoeff : ((q.coeff (q.natDegree - 1) : ℚ) : ℂ) = -(q.natDegree : ℂ) * α := by
    have h1 := congrArg (fun p : Polynomial ℂ => p.coeff (q.natDegree - 1)) hqC_eq
    simpa [qC, Polynomial.coeff_map, coeff_X_sub_C_pow_sub_one α hd] using h1
  let a0 : ℚ := -q.coeff (q.natDegree - 1) / (q.natDegree : ℚ)
  have hα : α = (a0 : ℂ) := by
    have hdC : (q.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [a0]
    push_cast
    apply mul_left_cancel₀ hdC
    rw [neg_div, mul_neg, mul_div_cancel₀ _ hdC]
    linear_combination hcoeff
  refine ⟨a0, hα, ?_⟩
  apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  simpa [qC, hα, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    using hqC_eq

/-- If `q ∈ ℚ[X]` is monic with exactly two distinct complex roots `{α, β}`, then either both
`α, β` lie in `ℚ`, or they are roots of a unique monic irreducible quadratic `q₀ ∈ ℚ[X]` such that
every monic polynomial in `ℚ[X]` whose complex roots lie in `{α, β}` is a power of `q₀`. -/
private theorem monic_two_roots_dichotomy {q : Polynomial ℚ} (hm : q.Monic) {α β : ℂ}
    (hne : α ≠ β) (hroots : (q.map (algebraMap ℚ ℂ)).roots.toFinset = {α, β}) :
    (∃ a0 b0 : ℚ, α = (a0 : ℂ) ∧ β = (b0 : ℂ)) ∨
    (∃ q0 : Polynomial ℚ, q0.Monic ∧ q0.natDegree = 2 ∧ Irreducible q0 ∧
      (q0.map (algebraMap ℚ ℂ)).roots.toFinset = {α, β} ∧
      (∀ h : Polynomial ℚ, h.Monic →
        (h.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {α, β} → ∃ n : ℕ, h = q0 ^ n)) := by
  have hqC_ne : q.map (algebraMap ℚ ℂ) ≠ 0 := (hm.map (algebraMap ℚ ℂ)).ne_zero
  have hα_root : (q.map (algebraMap ℚ ℂ)).eval α = 0 := by
    have hmem : α ∈ (q.map (algebraMap ℚ ℂ)).roots := by
      rw [← Multiset.mem_toFinset, hroots]; simp
    exact (Polynomial.mem_roots hqC_ne).mp hmem
  have hβ_root : (q.map (algebraMap ℚ ℂ)).eval β = 0 := by
    have hmem : β ∈ (q.map (algebraMap ℚ ℂ)).roots := by
      rw [← Multiset.mem_toFinset, hroots]; simp
    exact (Polynomial.mem_roots hqC_ne).mp hmem
  have hint_α : IsIntegral ℚ α :=
    ⟨q, hm, by rw [Polynomial.eval₂_eq_eval_map]; exact hα_root⟩
  set p : Polynomial ℚ := minpoly ℚ α
  have hp_mon : p.Monic := minpoly.monic hint_α
  have hp_irr : Irreducible p := minpoly.irreducible hint_α
  have hp_dvd : p ∣ q :=
    minpoly.dvd ℚ α (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hα_root)
  have hp_pos : 1 ≤ p.natDegree := minpoly.natDegree_pos hint_α
  have hpC_ne : p.map (algebraMap ℚ ℂ) ≠ 0 := (hp_mon.map _).ne_zero
  have hp_roots_sub : (p.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {α, β} := by
    intro x hx
    rw [← hroots, Multiset.mem_toFinset, Polynomial.mem_roots hqC_ne, Polynomial.IsRoot.def]
    obtain ⟨t, ht⟩ := hp_dvd
    have hx' : (p.map (algebraMap ℚ ℂ)).eval x = 0 :=
      (Polynomial.mem_roots hpC_ne).mp (Multiset.mem_toFinset.mp hx)
    rw [ht, Polynomial.map_mul, Polynomial.eval_mul, hx', zero_mul]
  have hp_sep : (p.map (algebraMap ℚ ℂ)).Separable := hp_irr.separable.map
  have hp_nodup : (p.map (algebraMap ℚ ℂ)).roots.Nodup := Polynomial.nodup_roots hp_sep
  have hp_deg_eq_card : p.natDegree = (p.map (algebraMap ℚ ℂ)).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hp_nodup,
      ← (IsAlgClosed.splits (p.map (algebraMap ℚ ℂ))).natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
  have hp_deg_le : p.natDegree ≤ 2 := by
    rw [hp_deg_eq_card]
    calc (p.map (algebraMap ℚ ℂ)).roots.toFinset.card
        ≤ ({α, β} : Finset ℂ).card := Finset.card_le_card hp_roots_sub
      _ ≤ 2 := Finset.card_le_two
  have hdeg_cases : p.natDegree = 1 ∨ p.natDegree = 2 := by omega
  rcases hdeg_cases with hdeg1 | hdeg2
  · left
    -- `p` has degree 1, so `α ∈ ℚ`; dividing out all powers of `(X - a0)` leaves only root `β`.
    have hα_mem : α ∈ (p.map (algebraMap ℚ ℂ)).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpC_ne, Polynomial.IsRoot.def]
      have h := minpoly.aeval ℚ α
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h
      exact h
    have hp_roots_single : (p.map (algebraMap ℚ ℂ)).roots.toFinset = {α} := by
      have hcard1 : (p.map (algebraMap ℚ ℂ)).roots.toFinset.card = 1 := by
        rw [← hp_deg_eq_card, hdeg1]
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hα_mem, fun x hx =>
        by
          have hsub : {α} ⊆ (p.map (algebraMap ℚ ℂ)).roots.toFinset :=
            Finset.singleton_subset_iff.mpr hα_mem
          have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
          rw [← heq] at hx
          exact Finset.mem_singleton.mp hx⟩
    obtain ⟨a0, hα_eq, _⟩ := eq_X_sub_C_pow_of_monic_roots_subset_singleton hp_mon hp_pos
      (by rw [hp_roots_single])
    -- Now strip all factors of `(X - C a0)` from `q` in `ℚ[X]`.
    have hex_strip : ∀ (n : ℕ) (g : Polynomial ℚ), g.natDegree ≤ n → g.Monic →
        (g.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {α, β} →
        β ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset →
        ∃ b0 : ℚ, β = (b0 : ℂ) := by
      intro n
      induction n with
      | zero =>
        intro g hgn hgm _ hβm
        have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hgm (by omega)
        simp [hg1] at hβm
      | succ n ih =>
        intro g hgn hgm hgsub hβm
        by_cases hαm : α ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset
        · have hgeval : g.eval a0 = 0 := by
            apply (algebraMap ℚ ℂ).injective
            have h1 := (Polynomial.mem_roots (hgm.map (algebraMap ℚ ℂ)).ne_zero).mp
              (Multiset.mem_toFinset.mp hαm)
            rw [Polynomial.IsRoot.def, hα_eq] at h1
            rw [map_zero, ← eval_map_of_ringHom (algebraMap ℚ ℂ) g a0]
            exact h1
          obtain ⟨g', hg'⟩ := Polynomial.dvd_iff_isRoot.mpr hgeval
          have hg'_mon : g'.Monic := by
            have hlin : (Polynomial.X - Polynomial.C a0).Monic := Polynomial.monic_X_sub_C a0
            have hmul : ((Polynomial.X - Polynomial.C a0) * g').Monic := hg' ▸ hgm
            rwa [Polynomial.Monic, Polynomial.leadingCoeff_mul, hlin.leadingCoeff, one_mul] at hmul
          have hg'_deg : g'.natDegree ≤ n := by
            have h1 : g.natDegree = 1 + g'.natDegree := by
              rw [hg', Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a0).ne_zero hg'_mon.ne_zero,
                Polynomial.natDegree_X_sub_C]
            omega
          have hlinC : ((Polynomial.X - Polynomial.C a0).map (algebraMap ℚ ℂ)) =
              Polynomial.X - Polynomial.C α := by
            simp [hα_eq]
          have hg'_sub : (g'.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {α, β} := by
            intro x hx
            apply hgsub
            rw [hg', Polynomial.map_mul, Polynomial.roots_mul
              (mul_ne_zero (Polynomial.monic_X_sub_C a0 |>.map _).ne_zero (hg'_mon.map _).ne_zero),
              Multiset.mem_toFinset, Multiset.mem_add]
            exact Or.inr (Multiset.mem_toFinset.mp hx)
          have hβ'_m : β ∈ (g'.map (algebraMap ℚ ℂ)).roots.toFinset := by
            rw [hg', Polynomial.map_mul, Polynomial.roots_mul
              (mul_ne_zero (Polynomial.monic_X_sub_C a0 |>.map _).ne_zero (hg'_mon.map _).ne_zero),
              Multiset.mem_toFinset, Multiset.mem_add] at hβm
            rcases hβm with h1 | h2
            · rw [hlinC, Polynomial.roots_X_sub_C, Multiset.mem_singleton] at h1
              exact absurd h1.symm hne
            · exact Multiset.mem_toFinset.mpr h2
          exact ih g' hg'_deg hg'_mon hg'_sub hβ'_m
        · have hg_single : (g.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {β} := by
            intro x hx
            have h2 := hgsub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
            rcases h2 with rfl | rfl
            · exact absurd hx hαm
            · rfl
          have hg_pos : 1 ≤ g.natDegree := by
            by_contra h0
            have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hgm (by omega)
            simp [hg1] at hβm
          obtain ⟨b0, hβ_eq, _⟩ :=
            eq_X_sub_C_pow_of_monic_roots_subset_singleton hgm hg_pos hg_single
          exact ⟨b0, hβ_eq⟩
    obtain ⟨b0, hβ_eq⟩ := hex_strip q.natDegree q le_rfl hm (by rw [hroots]) (by rw [hroots]; simp)
    exact ⟨a0, b0, hα_eq, hβ_eq⟩
  · right
    have hp_roots_eq : (p.map (algebraMap ℚ ℂ)).roots.toFinset = {α, β} := by
      apply Finset.eq_of_subset_of_card_le hp_roots_sub
      rw [← hp_deg_eq_card, hdeg2, Finset.card_pair hne]
    refine ⟨p, hp_mon, hdeg2, hp_irr, hp_roots_eq, ?_⟩
    -- Prove every monic `h ∈ ℚ[X]` with complex roots `⊆ {α, β}` is a power of `p`.
    have hpow : ∀ (n : ℕ) (h : Polynomial ℚ), h.natDegree ≤ n → h.Monic →
        (h.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {α, β} → ∃ k : ℕ, h = p ^ k := by
      intro n
      induction n with
      | zero =>
        intro h hdeg hm' _
        exact ⟨0, by rw [pow_zero]; exact Polynomial.eq_one_of_monic_natDegree_zero hm' (by omega)⟩
      | succ n ih =>
        intro h hdeg hm' hsub
        by_cases h0 : h.natDegree = 0
        · exact ⟨0, by rw [pow_zero]; exact Polynomial.eq_one_of_monic_natDegree_zero hm' h0⟩
        · have hdegC : 0 < (h.map (algebraMap ℚ ℂ)).degree := by
            rw [Polynomial.degree_eq_natDegree (hm'.map _).ne_zero,
              Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
            exact_mod_cast (by omega : 0 < h.natDegree)
          obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_root _ (ne_of_gt hdegC)
          have hγ_mem : γ ∈ ({α, β} : Finset ℂ) :=
            hsub (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hm'.map _).ne_zero).mpr hγ))
          have hp_dvd_h : p ∣ h := by
            have hγ_p : Polynomial.aeval γ p = 0 := by
              have hmem : γ ∈ (p.map (algebraMap ℚ ℂ)).roots := by
                rw [← Multiset.mem_toFinset, hp_roots_eq]; exact hγ_mem
              have he := (Polynomial.mem_roots hpC_ne).mp hmem
              rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
              exact he
            have hp_min_γ : minpoly ℚ γ = p := by
              have hint_γ : IsIntegral ℚ γ := ⟨p, hp_mon, hγ_p⟩
              exact (minpoly.eq_of_irreducible_of_monic hp_irr hγ_p hp_mon).symm
            rw [← hp_min_γ]
            exact minpoly.dvd ℚ γ (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hγ)
          obtain ⟨h', hh'⟩ := hp_dvd_h
          have hh'_mon : h'.Monic := by
            have hmul : (p * h').Monic := hh' ▸ hm'
            rwa [Polynomial.Monic, Polynomial.leadingCoeff_mul, hp_mon.leadingCoeff, one_mul] at hmul
          have hh'_deg : h'.natDegree ≤ n := by
            have h1 : h.natDegree = p.natDegree + h'.natDegree := by
              rw [hh', Polynomial.natDegree_mul hp_mon.ne_zero hh'_mon.ne_zero]
            omega
          have hh'_sub : (h'.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {α, β} := by
            intro x hx
            apply hsub
            rw [hh', Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hpC_ne (hh'_mon.map _).ne_zero),
              Multiset.mem_toFinset, Multiset.mem_add]
            exact Or.inr (Multiset.mem_toFinset.mp hx)
          obtain ⟨k, hk⟩ := ih h' hh'_deg hh'_mon hh'_sub
          exact ⟨k + 1, by rw [hh', hk, pow_succ']⟩
    intro h hm' hsub
    exact hpow h.natDegree h le_rfl hm' hsub

/-! ### Section 4: Elementary `ℤ`-divisibility finiteness for Case 2a (two `ℚ`-rational poles) -/

/-- Clear denominators of a rational polynomial `P ∈ ℚ[X]`: produces `D > 0` and `Pz ∈ ℤ[X]`
such that `Pz.map (Int.castRingHom ℚ) = C (D : ℚ) * P`. -/
private theorem clear_denoms (P : Polynomial ℚ) :
    ∃ (D : ℕ) (Pz : Polynomial ℤ), 0 < D ∧
      Pz.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * P := by
  let D : ℕ := ∏ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (P.coeff i).pos
  let Pz : Polynomial ℤ :=
    ∑ i ∈ Finset.range (P.natDegree + 1),
      Polynomial.C ((P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ)) * Polynomial.X ^ i
  refine ⟨D, Pz, hDpos, ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp only [Pz]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_ite_eq _ n, ite_eq_left_iff.mpr (fun h => (h hn).elim)]
    have hdvd : (P.coeff n).den ∣ D := Finset.dvd_prod_of_mem _ hn
    have hden_ne : ((P.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff n).den_nz
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    have hmul_div : ((D / (P.coeff n).den : ℕ) : ℚ) * ((P.coeff n).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hrat : P.coeff n = ((P.coeff n).num : ℚ) / ((P.coeff n).den : ℚ) :=
      (Rat.num_div_den (P.coeff n)).symm
    conv_rhs => rw [hrat]
    field_simp [hden_ne]
    linear_combination ((P.coeff n).num : ℚ) * hmul_div
  · rw [Finset.sum_ite_eq _ n, ite_eq_right_iff.mpr (fun h => (hn h).elim)]
    have hgt : P.natDegree < n := by
      rw [Finset.mem_range] at hn; omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- If `P(z) / z^a ∈ ℤ` for `z ∈ ℚˣ`, `a ≥ 1`, and `P.coeff 0 ≠ 0`, then `z.num.natAbs` divides
a fixed nonzero natural number depending only on `P`. -/
private theorem rat_num_dvd_of_zero_pole {P : Polynomial ℚ} {a : ℕ} (ha : 1 ≤ a)
    (h0 : P.coeff 0 ≠ 0) :
    ∃ A : ℕ, 0 < A ∧ ∀ (z : ℚ) (n : ℤ), z ≠ 0 →
      P.eval z / z ^ a = (n : ℚ) → z.num.natAbs ∣ A := by
  obtain ⟨D, Pz, hDpos, hPz⟩ := clear_denoms P
  have hPz0 : Pz.coeff 0 ≠ 0 := by
    intro hc0
    have h := congrArg (fun p : Polynomial ℚ => p.coeff 0) hPz
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, hc0, map_zero] at h
    have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact h0 ((mul_eq_zero.mp h.symm).resolve_left hDne)
  refine ⟨(Pz.coeff 0).natAbs, Int.natAbs_pos.mpr hPz0, fun z n hz hval => ?_⟩
  let m := max a Pz.natDegree
  have hza_ne : z ^ a ≠ 0 := pow_ne_zero a hz
  have heval_eq : (Pz.map (Int.castRingHom ℚ)).eval z = (D : ℚ) * ((n : ℚ) * z ^ a) := by
    rw [hPz, Polynomial.eval_mul, Polynomial.eval_C, (div_eq_iff hza_ne).mp hval]
  have hqpos : (0 : ℚ) < (z.den : ℚ) := Nat.cast_pos.mpr z.pos
  have hqne : (z.den : ℚ) ≠ 0 := ne_of_gt hqpos
  have hz_eq : z = (z.num : ℚ) / (z.den : ℚ) := (Rat.num_div_den z).symm
  -- Multiply by `z.den ^ m` and cancel `Int.cast`.
  have hlhs : (Pz.map (Int.castRingHom ℚ)).eval z * (z.den : ℚ) ^ m =
      ((∑ j ∈ Finset.range (m + 1),
        Pz.coeff j * z.num ^ j * (z.den : ℤ) ^ (m - j) : ℤ) : ℚ) := by
    rw [Polynomial.eval_eq_sum_range' (n := m + 1) (by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; omega)]
    rw [Finset.sum_mul, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hzj : z ^ j = (z.num : ℚ) ^ j / (z.den : ℚ) ^ j := by rw [← div_pow, ← hz_eq]
    rw [hzj]
    simp only [Polynomial.coeff_map, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast]
    have hpow : (z.den : ℚ) ^ m = (z.den : ℚ) ^ j * (z.den : ℚ) ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow]
    field_simp [hqne]
  have hrhs : ((D : ℚ) * ((n : ℚ) * z ^ a)) * (z.den : ℚ) ^ m =
      (((D : ℤ) * n * z.num ^ a * (z.den : ℤ) ^ (m - a) : ℤ) : ℚ) := by
    have hza : z ^ a = (z.num : ℚ) ^ a / (z.den : ℚ) ^ a := by rw [← div_pow, ← hz_eq]
    rw [hza]
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow]
    have hpow : (z.den : ℚ) ^ m = (z.den : ℚ) ^ a * (z.den : ℚ) ^ (m - a) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_left a Pz.natDegree)]
    rw [hpow]
    field_simp [hqne]
  have hint : (∑ j ∈ Finset.range (m + 1),
      Pz.coeff j * z.num ^ j * (z.den : ℤ) ^ (m - j)) =
      (D : ℤ) * n * z.num ^ a * (z.den : ℤ) ^ (m - a) := by
    apply Int.cast_injective (α := ℚ)
    rw [← hlhs, ← hrhs, heval_eq]
  rw [Finset.sum_range_succ'] at hint
  simp only [pow_zero, mul_one, Nat.sub_zero] at hint
  have hdvd_sum : z.num ∣ ∑ k ∈ Finset.range m,
      Pz.coeff (k + 1) * z.num ^ (k + 1) * (z.den : ℤ) ^ (m - (k + 1)) := by
    refine Finset.dvd_sum fun k _ => ?_
    rw [pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  have hdvd_rhs : z.num ∣ (D : ℤ) * n * z.num ^ a * (z.den : ℤ) ^ (m - a) := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  have hdvd_const : z.num ∣ Pz.coeff 0 * (z.den : ℤ) ^ m := by
    have hsub : Pz.coeff 0 * (z.den : ℤ) ^ m =
        (D : ℤ) * n * z.num ^ a * (z.den : ℤ) ^ (m - a) -
        ∑ k ∈ Finset.range m,
          Pz.coeff (k + 1) * z.num ^ (k + 1) * (z.den : ℤ) ^ (m - (k + 1)) := by
      linarith
    rw [hsub]
    exact dvd_sub hdvd_rhs hdvd_sum
  have hnat_dvd : z.num.natAbs ∣ (Pz.coeff 0).natAbs * z.den ^ m := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_const
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hcop : Nat.Coprime z.num.natAbs (z.den ^ m) := z.reduced.pow_right m
  exact hcop.dvd_of_dvd_mul_right hnat_dvd

/-- If `P(z) / z^a ∈ ℤ` for `z ∈ ℚˣ` and `a < P.natDegree`, then `z.den` divides a fixed nonzero
natural number depending only on `P`. -/
private theorem rat_den_dvd_of_inf_pole {P : Polynomial ℚ} {a : ℕ} (hdeg : a < P.natDegree) :
    ∃ B : ℕ, 0 < B ∧ ∀ (z : ℚ) (n : ℤ), z ≠ 0 →
      P.eval z / z ^ a = (n : ℚ) → z.den ∣ B := by
  obtain ⟨D, Pz, hDpos, hPz⟩ := clear_denoms P
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPz_deg : Pz.natDegree = P.natDegree := by
    have h1 : (Pz.map (Int.castRingHom ℚ)).natDegree = Pz.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective Pz
    rw [← h1, hPz, Polynomial.natDegree_C_mul hDne]
  have hPz_lc : Pz.coeff P.natDegree ≠ 0 := by
    rw [← hPz_deg]
    intro h0
    have hP0 : P = 0 := by
      have hPz0 : Pz = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
      have h1 : Polynomial.C (D : ℚ) * P = 0 := by rw [← hPz, hPz0, Polynomial.map_zero]
      exact (mul_eq_zero.mp h1).resolve_left (Polynomial.C_ne_zero.mpr hDne)
    rw [hP0, Polynomial.natDegree_zero] at hdeg
    omega
  refine ⟨(Pz.coeff P.natDegree).natAbs, Int.natAbs_pos.mpr hPz_lc, fun z n hz hval => ?_⟩
  set m := P.natDegree
  have hza_ne : z ^ a ≠ 0 := pow_ne_zero a hz
  have heval_eq : (Pz.map (Int.castRingHom ℚ)).eval z = (D : ℚ) * ((n : ℚ) * z ^ a) := by
    rw [hPz, Polynomial.eval_mul, Polynomial.eval_C, (div_eq_iff hza_ne).mp hval]
  have hqne : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
  have hz_eq : z = (z.num : ℚ) / (z.den : ℚ) := (Rat.num_div_den z).symm
  have hlhs : (Pz.map (Int.castRingHom ℚ)).eval z * (z.den : ℚ) ^ m =
      ((∑ j ∈ Finset.range (m + 1),
        Pz.coeff j * z.num ^ j * (z.den : ℤ) ^ (m - j) : ℤ) : ℚ) := by
    rw [Polynomial.eval_eq_sum_range' (n := m + 1) (by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hPz_deg]; omega)]
    rw [Finset.sum_mul, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hzj : z ^ j = (z.num : ℚ) ^ j / (z.den : ℚ) ^ j := by rw [← div_pow, ← hz_eq]
    rw [hzj]
    simp only [Polynomial.coeff_map, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast]
    have hpow : (z.den : ℚ) ^ m = (z.den : ℚ) ^ j * (z.den : ℚ) ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow]
    field_simp [hqne]
  have hrhs : ((D : ℚ) * ((n : ℚ) * z ^ a)) * (z.den : ℚ) ^ m =
      (((D : ℤ) * n * z.num ^ a * (z.den : ℤ) ^ (m - a) : ℤ) : ℚ) := by
    have hza : z ^ a = (z.num : ℚ) ^ a / (z.den : ℚ) ^ a := by rw [← div_pow, ← hz_eq]
    rw [hza]
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow]
    have hpow : (z.den : ℚ) ^ m = (z.den : ℚ) ^ a * (z.den : ℚ) ^ (m - a) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow]
    field_simp [hqne]
  have hint : (∑ j ∈ Finset.range (m + 1),
      Pz.coeff j * z.num ^ j * (z.den : ℤ) ^ (m - j)) =
      (D : ℤ) * n * z.num ^ a * (z.den : ℤ) ^ (m - a) := by
    apply Int.cast_injective (α := ℚ)
    rw [← hlhs, ← hrhs, heval_eq]
  rw [Finset.sum_range_succ] at hint
  simp only [Nat.sub_self, pow_zero, mul_one] at hint
  have hdvd_sum : (z.den : ℤ) ∣ ∑ j ∈ Finset.range m,
      Pz.coeff j * z.num ^ j * (z.den : ℤ) ^ (m - j) := by
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - j ≠ 0)
    rw [hd', pow_succ']
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hdvd_rhs : (z.den : ℤ) ∣ (D : ℤ) * n * z.num ^ a * (z.den : ℤ) ^ (m - a) := by
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - a ≠ 0)
    rw [hd', pow_succ']
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hdvd_top : (z.den : ℤ) ∣ Pz.coeff m * z.num ^ m := by
    have hsub : Pz.coeff m * z.num ^ m =
        (D : ℤ) * n * z.num ^ a * (z.den : ℤ) ^ (m - a) -
        ∑ j ∈ Finset.range m, Pz.coeff j * z.num ^ j * (z.den : ℤ) ^ (m - j) := by
      linarith
    rw [hsub]
    exact dvd_sub hdvd_rhs hdvd_sum
  have hnat_dvd : z.den ∣ (Pz.coeff m).natAbs * z.num.natAbs ^ m := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_top
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hcop : Nat.Coprime z.den (z.num.natAbs ^ m) := z.reduced.symm.pow_right m
  exact hcop.dvd_of_dvd_mul_right hnat_dvd

/-- Rational numbers whose reduced numerator and denominator divide fixed nonzero bounds form a
finite set. -/
private theorem finite_of_num_and_den_dvd {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    {z : ℚ | z.num.natAbs ∣ A ∧ z.den ∣ B}.Finite := by
  let S_fin : Finset ℚ :=
    (Finset.Icc (-(A : ℤ)) (A : ℤ) ×ˢ Finset.Icc 1 B).image fun p => (p.1 : ℚ) / (p.2 : ℚ)
  refine S_fin.finite_toSet.subset ?_
  intro z ⟨hdA, hdB⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(z.num, z.den), Finset.mem_product.mpr ⟨?_, ?_⟩, Rat.num_div_den z⟩
  · rw [Finset.mem_Icc]
    have hle : z.num.natAbs ≤ A := Nat.le_of_dvd hA hdA
    have h1 : -(A : ℤ) ≤ z.num := by omega
    have h2 : z.num ≤ (A : ℤ) := by omega
    exact ⟨h1, h2⟩
  · rw [Finset.mem_Icc]
    exact ⟨z.pos, Nat.le_of_dvd hB hdB⟩

/-- An unbounded sequence `f (u r) → +∞` cannot have `u` landing in a finite set. -/
private theorem not_range_finite_of_tendsto {α : Type*} {f : α → ℚ} {u : ℕ → α}
    (ht : ∀ M : ℚ, ∃ N : ℕ, ∀ r ≥ N, M < f (u r)) (hfin : (Set.range u).Finite) : False := by
  have himg : (f '' Set.range u).Finite := hfin.image f
  have hne : (f '' Set.range u).Nonempty := ⟨f (u 0), u 0, ⟨0, rfl⟩, rfl⟩
  let M : ℚ := himg.toFinset.max' (himg.toFinset_nonempty.mpr hne)
  obtain ⟨N, hN⟩ := ht M
  have hlt : M < f (u N) := hN N le_rfl
  have hle : f (u N) ≤ M :=
    Finset.le_max' _ _ (himg.mem_toFinset.mpr ⟨u N, ⟨N, rfl⟩, rfl⟩)
  linarith

/-- Homogenized Möbius numerator polynomial for moving `(a0, b0)` to `(0, ∞)` via
`z = (u - a0) / (u - b0)` (equivalently `u = (b0 * z - a0) / (z - 1)`). -/
private noncomputable def mobiusTwoPoleNum {K : Type*} [Field K] (P : Polynomial K)
    (a0 b0 : K) (d : ℕ) : Polynomial K :=
  Polynomial.C (((b0 - a0) ^ d)⁻¹) *
    ∑ j ∈ Finset.range (d + 1),
      Polynomial.C (P.coeff j) * (Polynomial.C b0 * Polynomial.X - Polynomial.C a0) ^ j *
        (Polynomial.X - 1) ^ (d - j)

private theorem mobiusTwoPoleNum_eval {K : Type*} [Field K] (P : Polynomial K)
    {a0 b0 : K} {d : ℕ} (hdeg : P.natDegree ≤ d) (hne : b0 - a0 ≠ 0) {u : K} (hu : u ≠ b0) :
    (mobiusTwoPoleNum P a0 b0 d).eval ((u - a0) / (u - b0)) =
      P.eval u / (u - b0) ^ d := by
  have hub : u - b0 ≠ 0 := sub_ne_zero.mpr hu
  have hlin1 : b0 * ((u - a0) / (u - b0)) - a0 = u * ((b0 - a0) / (u - b0)) := by
    field_simp [hub]; ring
  have hlin2 : (u - a0) / (u - b0) - 1 = (b0 - a0) / (u - b0) := by
    field_simp [hub]; ring
  unfold mobiusTwoPoleNum
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  have hsum :
      ∑ j ∈ Finset.range (d + 1),
        (Polynomial.C (P.coeff j) * (Polynomial.C b0 * Polynomial.X - Polynomial.C a0) ^ j *
          (Polynomial.X - 1) ^ (d - j)).eval ((u - a0) / (u - b0)) =
      ((b0 - a0) / (u - b0)) ^ d * P.eval u := by
    rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, hlin1, hlin2, mul_pow]
    have hpow : ((b0 - a0) / (u - b0)) ^ j * ((b0 - a0) / (u - b0)) ^ (d - j) =
        ((b0 - a0) / (u - b0)) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    calc P.coeff j * (u ^ j * ((b0 - a0) / (u - b0)) ^ j) * ((b0 - a0) / (u - b0)) ^ (d - j)
        = (((b0 - a0) / (u - b0)) ^ j * ((b0 - a0) / (u - b0)) ^ (d - j)) * (P.coeff j * u ^ j) := by ring
      _ = ((b0 - a0) / (u - b0)) ^ d * (P.coeff j * u ^ j) := by rw [hpow]
  rw [hsum, div_pow]
  have hpow_ne : (b0 - a0) ^ d ≠ 0 := pow_ne_zero d hne
  field_simp [hpow_ne, hub]

private theorem mobiusTwoPoleNum_eval_zero {K : Type*} [Field K] (P : Polynomial K)
    {a0 b0 : K} {d : ℕ} (hdeg : P.natDegree ≤ d) :
    (mobiusTwoPoleNum P a0 b0 d).eval 0 =
      ((b0 - a0) ^ d)⁻¹ * (-1 : K) ^ d * P.eval a0 := by
  unfold mobiusTwoPoleNum
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, mul_assoc]
  conv_rhs => rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, mul_zero, zero_sub]
  have hneg : (-a0) ^ j = (-1 : K) ^ j * a0 ^ j := by rw [neg_eq_neg_one_mul, mul_pow]
  have hpow : (-1 : K) ^ j * (-1 : K) ^ (d - j) = (-1 : K) ^ d := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hneg]
  calc P.coeff j * ((-1 : K) ^ j * a0 ^ j) * (-1 : K) ^ (d - j)
      = ((-1 : K) ^ j * (-1 : K) ^ (d - j)) * (P.coeff j * a0 ^ j) := by ring
    _ = (-1 : K) ^ d * (P.coeff j * a0 ^ j) := by rw [hpow]

private theorem mobiusTwoPoleNum_eval_one {K : Type*} [Field K] (P : Polynomial K)
    {a0 b0 : K} {d : ℕ} (hne : b0 - a0 ≠ 0) :
    (mobiusTwoPoleNum P a0 b0 d).eval 1 = P.coeff d := by
  unfold mobiusTwoPoleNum
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, Finset.sum_range_succ]
  have hrest : ∑ j ∈ Finset.range d,
      (Polynomial.C (P.coeff j) * (Polynomial.C b0 * Polynomial.X - Polynomial.C a0) ^ j *
        (Polynomial.X - 1) ^ (d - j)).eval 1 = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp [zero_pow (by omega : d - j ≠ 0)]
  rw [hrest, zero_add]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, mul_one, Nat.sub_self, pow_zero]
  have hpow_ne : (b0 - a0) ^ d ≠ 0 := pow_ne_zero d hne
  field_simp [hpow_ne]

private theorem mobiusTwoPoleNum_natDegree_le {K : Type*} [Field K] (P : Polynomial K)
    (a0 b0 : K) (d : ℕ) :
    (mobiusTwoPoleNum P a0 b0 d).natDegree ≤ d := by
  unfold mobiusTwoPoleNum
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  rw [Finset.mem_range] at hj
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  have h1 : (Polynomial.C (P.coeff j) * (Polynomial.C b0 * Polynomial.X - Polynomial.C a0) ^ j).natDegree ≤ j := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans Polynomial.natDegree_pow_le ?_
    have hl : (Polynomial.C b0 * Polynomial.X - Polynomial.C a0).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    calc j * (Polynomial.C b0 * Polynomial.X - Polynomial.C a0).natDegree ≤ j * 1 := Nat.mul_le_mul_left j hl
      _ = j := mul_one j
  have h2 : ((Polynomial.X - 1 : Polynomial K) ^ (d - j)).natDegree ≤ d - j := by
    rw [Polynomial.natDegree_pow, natDegree_X_sub_one, mul_one]
  omega

private theorem coeff_pow_linear_top {K : Type*} [Field K] (c a : K) (j : ℕ) :
    ((Polynomial.C c * Polynomial.X - Polynomial.C a) ^ j).coeff j = c ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Polynomial.coeff_mul]
    have hdeg_le : ∀ n > j, ((Polynomial.C c * Polynomial.X - Polynomial.C a) ^ j).coeff n = 0 := by
      intro n hn
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      refine lt_of_le_of_lt Polynomial.natDegree_pow_le ?_
      have hl : (Polynomial.C c * Polynomial.X - Polynomial.C a).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      calc j * (Polynomial.C c * Polynomial.X - Polynomial.C a).natDegree ≤ j * 1 := Nat.mul_le_mul_left j hl
        _ = j := mul_one j
        _ < n := hn
    have hlin_gt : ∀ m > 1, (Polynomial.C c * Polynomial.X - Polynomial.C a).coeff m = 0 := by
      intro m hm
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      have h0 : m ≠ 0 := by omega
      have h1 : m ≠ 1 := by omega
      simp [h0, h1]
    rw [Finset.sum_eq_single (j, 1)]
    · rw [ih]
      simp [pow_succ]
    · rintro ⟨x, y⟩ hxy hne
      rw [Finset.mem_antidiagonal] at hxy
      by_cases hx : j < x
      · rw [hdeg_le x hx, zero_mul]
      · by_cases hy : 1 < y
        · rw [hlin_gt y hy, mul_zero]
        · exfalso; apply hne; ext <;> omega
    · intro hmem
      exfalso; apply hmem; rw [Finset.mem_antidiagonal]

private theorem mobiusTwoPoleNum_coeff_top {K : Type*} [Field K] (P : Polynomial K)
    {a0 b0 : K} {d : ℕ} (hdeg : P.natDegree ≤ d) :
    (mobiusTwoPoleNum P a0 b0 d).coeff d =
      ((b0 - a0) ^ d)⁻¹ * P.eval b0 := by
  unfold mobiusTwoPoleNum
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    Polynomial.eval_eq_sum_range' (n := d + 1) (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [mul_assoc, Polynomial.coeff_C_mul]
  congr 1
  have h1deg : ((Polynomial.C b0 * Polynomial.X - Polynomial.C a0) ^ j).natDegree ≤ j := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    have hl : (Polynomial.C b0 * Polynomial.X - Polynomial.C a0).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    calc j * (Polynomial.C b0 * Polynomial.X - Polynomial.C a0).natDegree ≤ j * 1 := Nat.mul_le_mul_left j hl
      _ = j := mul_one j
  have h2deg : ((Polynomial.X - 1 : Polynomial K) ^ (d - j)).natDegree = d - j := by
    rw [Polynomial.natDegree_pow, natDegree_X_sub_one, mul_one]
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (j, d - j)]
  · rw [coeff_pow_linear_top]
    have hmon : ((Polynomial.X - 1 : Polynomial K) ^ (d - j)).Monic :=
      (show (Polynomial.X - 1 : Polynomial K).Monic from by
        rw [show (1 : Polynomial K) = Polynomial.C 1 from rfl]; exact Polynomial.monic_X_sub_C 1).pow (d - j)
    have hlc : ((Polynomial.X - 1 : Polynomial K) ^ (d - j)).coeff (d - j) = 1 := by
      have h1 := hmon.coeff_natDegree
      rwa [h2deg] at h1
    rw [hlc, mul_one]
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.mem_antidiagonal] at hxy
    by_cases hx : j < x
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1deg hx), zero_mul]
    · by_cases hy : d - j < y
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (p := (Polynomial.X - 1 : Polynomial K) ^ (d - j)) (h2deg.symm ▸ hy), mul_zero]
      · exfalso; apply hne; ext <;> omega
  · intro hmem
    exfalso; apply hmem; rw [Finset.mem_antidiagonal]; omega

private theorem mobiusTwoPoleNum_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (P : Polynomial K) (a0 b0 : K) (d : ℕ) :
    (mobiusTwoPoleNum P a0 b0 d).map f =
      mobiusTwoPoleNum (P.map f) (f a0) (f b0) d := by
  unfold mobiusTwoPoleNum
  simp [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_C, Polynomial.map_X, Polynomial.coeff_map]

/-- Helper: if a monic `q ∈ ℚ[X]` has complex roots `⊆ {a0, b0}` (`a0 ≠ b0 ∈ ℚ`), then
`q = (X - a0)^d1 * (X - b0)^d2` in `ℚ[X]`. -/
private theorem eq_X_sub_C_mul_pow_of_two_rat_roots {q : Polynomial ℚ} (hm : q.Monic)
    {a0 b0 : ℚ} (_hne : a0 ≠ b0)
    (hsub : (q.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {(a0 : ℂ), (b0 : ℂ)}) :
    ∃ d1 d2 : ℕ, q = (Polynomial.X - Polynomial.C a0) ^ d1 *
      (Polynomial.X - Polynomial.C b0) ^ d2 := by
  have haux : ∀ (n : ℕ) (h : Polynomial ℚ), h.natDegree ≤ n → h.Monic →
      (h.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {(a0 : ℂ), (b0 : ℂ)} →
      ∃ d1 d2 : ℕ, h = (Polynomial.X - Polynomial.C a0) ^ d1 *
        (Polynomial.X - Polynomial.C b0) ^ d2 := by
    intro n
    induction n with
    | zero =>
      intro h hdeg hmon _
      exact ⟨0, 0, by simp [Polynomial.eq_one_of_monic_natDegree_zero hmon (by omega)]⟩
    | succ n ih =>
      intro h hdeg hmon hsub'
      by_cases h0 : h.natDegree = 0
      · exact ⟨0, 0, by simp [Polynomial.eq_one_of_monic_natDegree_zero hmon h0]⟩
      · have hdegC : 0 < (h.map (algebraMap ℚ ℂ)).degree := by
          rw [Polynomial.degree_eq_natDegree (hmon.map _).ne_zero,
            Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
          exact_mod_cast (by omega : 0 < h.natDegree)
        obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_root _ (ne_of_gt hdegC)
        have hγm := hsub' (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hmon.map _).ne_zero).mpr hγ))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hγm
        rcases hγm with rfl | rfl
        · have hev : h.eval a0 = 0 := by
            apply (algebraMap ℚ ℂ).injective
            rw [map_zero, ← eval_map_of_ringHom (algebraMap ℚ ℂ) h a0]
            exact hγ
          obtain ⟨h', hh'⟩ := Polynomial.dvd_iff_isRoot.mpr hev
          have h'_mon : h'.Monic := by
            have := hh' ▸ hmon
            rwa [Polynomial.Monic, Polynomial.leadingCoeff_mul,
              (Polynomial.monic_X_sub_C a0).leadingCoeff, one_mul] at this
          have h'_deg : h'.natDegree ≤ n := by
            have := congrArg Polynomial.natDegree hh'
            rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a0).ne_zero h'_mon.ne_zero,
              Polynomial.natDegree_X_sub_C] at this
            omega
          have h'_sub : (h'.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {(a0 : ℂ), (b0 : ℂ)} := by
            intro x hx
            apply hsub'
            rw [hh', Polynomial.map_mul, Polynomial.roots_mul
              (mul_ne_zero ((Polynomial.monic_X_sub_C a0).map _).ne_zero (h'_mon.map _).ne_zero),
              Multiset.mem_toFinset, Multiset.mem_add]
            exact Or.inr (Multiset.mem_toFinset.mp hx)
          obtain ⟨d1, d2, hd⟩ := ih h' h'_deg h'_mon h'_sub
          exact ⟨d1 + 1, d2, by rw [hh', hd, pow_succ', mul_assoc]⟩
        · have hev : h.eval b0 = 0 := by
            apply (algebraMap ℚ ℂ).injective
            rw [map_zero, ← eval_map_of_ringHom (algebraMap ℚ ℂ) h b0]
            exact hγ
          obtain ⟨h', hh'⟩ := Polynomial.dvd_iff_isRoot.mpr hev
          have h'_mon : h'.Monic := by
            have := hh' ▸ hmon
            rwa [Polynomial.Monic, Polynomial.leadingCoeff_mul,
              (Polynomial.monic_X_sub_C b0).leadingCoeff, one_mul] at this
          have h'_deg : h'.natDegree ≤ n := by
            have := congrArg Polynomial.natDegree hh'
            rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C b0).ne_zero h'_mon.ne_zero,
              Polynomial.natDegree_X_sub_C] at this
            omega
          have h'_sub : (h'.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {(a0 : ℂ), (b0 : ℂ)} := by
            intro x hx
            apply hsub'
            rw [hh', Polynomial.map_mul, Polynomial.roots_mul
              (mul_ne_zero ((Polynomial.monic_X_sub_C b0).map _).ne_zero (h'_mon.map _).ne_zero),
              Multiset.mem_toFinset, Multiset.mem_add]
            exact Or.inr (Multiset.mem_toFinset.mp hx)
          obtain ⟨d1, d2, hd⟩ := ih h' h'_deg h'_mon h'_sub
          exact ⟨d1, d2 + 1, by rw [hh', hd]; ring⟩
  exact haux q.natDegree q le_rfl hm hsub

/-- Case 2a (subcase 1): poles `{none, some (a0 : ℂ)}` contradict `u_x_tendsto`. -/
private theorem contradiction_of_two_rat_poles_inf_finite {k l : ℕ} {dir : OrderDir}
    {S : Set (ℕ × ℕ)} (d : RationalParamData k l dir S) {a0 : ℚ}
    (hP : polesP1 d.x_u ∪ polesP1 d.y_u = {none, some (a0 : ℂ)}) : False := by
  have hx_sub : finitePoles d.x_u ⊆ {(a0 : ℂ)} := by
    intro α hα
    have hmem : some α ∈ polesP1 d.x_u ∪ polesP1 d.y_u :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem some hα))
    rw [hP] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Option.some.injEq,
      false_or] at hmem
    exact Finset.mem_singleton.mpr hmem
  have hy_sub : finitePoles d.y_u ⊆ {(a0 : ℂ)} := by
    intro α hα
    have hmem : some α ∈ polesP1 d.x_u ∪ polesP1 d.y_u :=
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem some hα))
    rw [hP] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Option.some.injEq,
      false_or] at hmem
    exact Finset.mem_singleton.mpr hmem
  have hden_pow : ∀ (r : RatFunc ℚ), finitePoles r ⊆ {(a0 : ℂ)} →
      r.denom = (Polynomial.X - Polynomial.C a0) ^ r.denom.natDegree := by
    intro r hsub
    by_cases hd0 : r.denom.natDegree = 0
    · rw [hd0, pow_zero]
      exact Polynomial.eq_one_of_monic_natDegree_zero r.monic_denom hd0
    · obtain ⟨a', ha', hpow⟩ :=
        eq_X_sub_C_pow_of_monic_roots_subset_singleton r.monic_denom (by omega) hsub
      have haeq : a' = a0 := by
        apply (algebraMap ℚ ℂ).injective
        exact ha'.symm
      rw [← haeq]; exact hpow
  have hx_den : d.x_u.denom = (Polynomial.X - Polynomial.C a0) ^ d.x_u.denom.natDegree :=
    hden_pow d.x_u hx_sub
  have hy_den : d.y_u.denom = (Polynomial.X - Polynomial.C a0) ^ d.y_u.denom.natDegree :=
    hden_pow d.y_u hy_sub
  -- `u r ≠ a0` for all `r` since `some a0` is a pole of either `x_u` or `y_u`.
  have hu_ne : ∀ r : ℕ, d.u r - a0 ≠ 0 := by
    intro r h0
    have hua : d.u r = a0 := sub_eq_zero.mp h0
    have hmem : some (a0 : ℂ) ∈ polesP1 d.x_u ∪ polesP1 d.y_u := by rw [hP]; simp
    rcases Finset.mem_union.mp hmem with hx | hy
    · rw [mem_polesP1_some_iff] at hx
      have h0' : d.x_u.denom.eval a0 = 0 := by
        apply (algebraMap ℚ ℂ).injective
        rw [map_zero, ← eval_map_of_ringHom (algebraMap ℚ ℂ) d.x_u.denom a0]
        exact hx
      exact d.u_nonpole_x r (hua ▸ h0')
    · rw [mem_polesP1_some_iff] at hy
      have h0' : d.y_u.denom.eval a0 = 0 := by
        apply (algebraMap ℚ ℂ).injective
        rw [map_zero, ← eval_map_of_ringHom (algebraMap ℚ ℂ) d.y_u.denom a0]
        exact hy
      exact d.u_nonpole_y r (hua ▸ h0')
  -- Bound numerator of `z_r = u r - a0` from whichever coordinate has a pole at `a0`.
  have hA : ∃ A : ℕ, 0 < A ∧ ∀ r : ℕ, (d.u r - a0).num.natAbs ∣ A := by
    have hmem : some (a0 : ℂ) ∈ polesP1 d.x_u ∪ polesP1 d.y_u := by rw [hP]; simp
    have hshift : ∀ (r : RatFunc ℚ),
        r.denom = (Polynomial.X - Polynomial.C a0) ^ r.denom.natDegree →
        some (a0 : ℂ) ∈ polesP1 r →
        (∀ i, ∃ n : ℤ, ratFuncEvalQ r (d.u i) = (n : ℚ)) →
        ∃ A : ℕ, 0 < A ∧ ∀ i : ℕ, (d.u i - a0).num.natAbs ∣ A := by
      intro r hr_den hr_pole hr_int
      have ha_pos : 1 ≤ r.denom.natDegree := by
        by_contra h0
        have hr1 : r.denom = 1 := Polynomial.eq_one_of_monic_natDegree_zero r.monic_denom (by omega)
        rw [mem_polesP1_some_iff, hr1] at hr_pole
        simp at hr_pole
      let P := r.num.comp (Polynomial.X + Polynomial.C a0)
      have hP0 : P.coeff 0 ≠ 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
        intro hnum0
        obtain ⟨u1, u2, hu12⟩ := r.isCoprime_num_denom
        have h1 := congrArg (Polynomial.eval a0) hu12
        have hden0 : r.denom.eval a0 = 0 := by
          rw [hr_den, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, sub_self, zero_pow (by omega)]
        simp [Polynomial.eval_add, Polynomial.eval_mul, hnum0, hden0] at h1
      obtain ⟨A, hApos, hAdvd⟩ := rat_num_dvd_of_zero_pole (P := P) ha_pos hP0
      refine ⟨A, hApos, fun i => ?_⟩
      obtain ⟨n, hn⟩ := hr_int i
      apply hAdvd (d.u i - a0) n (hu_ne i)
      have hPeval : P.eval (d.u i - a0) = r.num.eval (d.u i) := by
        simp [P, Polynomial.eval_comp]
      have hdeval : r.denom.eval (d.u i) = (d.u i - a0) ^ r.denom.natDegree := by
        rw [hr_den]; simp
      rw [hPeval, ← hdeval]
      exact hn
    rcases Finset.mem_union.mp hmem with hx | hy
    · exact hshift d.x_u hx_den hx fun i => by
        obtain ⟨x, _, _, _, hx_eq, _⟩ := d.u_vals i
        exact ⟨((x + k - 1 : ℕ) : ℤ), by simpa using hx_eq⟩
    · exact hshift d.y_u hy_den hy fun i => by
        obtain ⟨_, y, _, _, _, hy_eq⟩ := d.u_vals i
        exact ⟨((y + l - 1 : ℕ) : ℤ), by simpa using hy_eq⟩
  -- Bound denominator of `z_r = u r - a0` from whichever coordinate has a pole at `∞`.
  have hB : ∃ B : ℕ, 0 < B ∧ ∀ r : ℕ, (d.u r - a0).den ∣ B := by
    have hmem : none ∈ polesP1 d.x_u ∪ polesP1 d.y_u := by rw [hP]; simp
    have hshift : ∀ (r : RatFunc ℚ),
        r.denom = (Polynomial.X - Polynomial.C a0) ^ r.denom.natDegree →
        none ∈ polesP1 r →
        (∀ i, ∃ n : ℤ, ratFuncEvalQ r (d.u i) = (n : ℚ)) →
        ∃ B : ℕ, 0 < B ∧ ∀ i : ℕ, (d.u i - a0).den ∣ B := by
      intro r hr_den hr_pole hr_int
      rw [mem_polesP1_none_iff] at hr_pole
      unfold hasInfPole at hr_pole
      let P := r.num.comp (Polynomial.X + Polynomial.C a0)
      have hPdeg : P.natDegree = r.num.natDegree := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
      obtain ⟨B, hBpos, hBdvd⟩ := rat_den_dvd_of_inf_pole (P := P) (a := r.denom.natDegree) (by omega)
      refine ⟨B, hBpos, fun i => ?_⟩
      obtain ⟨n, hn⟩ := hr_int i
      apply hBdvd (d.u i - a0) n (hu_ne i)
      have hPeval : P.eval (d.u i - a0) = r.num.eval (d.u i) := by
        simp [P, Polynomial.eval_comp]
      have hdeval : r.denom.eval (d.u i) = (d.u i - a0) ^ r.denom.natDegree := by
        rw [hr_den]; simp
      rw [hPeval, ← hdeval]
      exact hn
    rcases Finset.mem_union.mp hmem with hx | hy
    · exact hshift d.x_u hx_den hx fun i => by
        obtain ⟨x, _, _, _, hx_eq, _⟩ := d.u_vals i
        exact ⟨((x + k - 1 : ℕ) : ℤ), by simpa using hx_eq⟩
    · exact hshift d.y_u hy_den hy fun i => by
        obtain ⟨_, y, _, _, _, hy_eq⟩ := d.u_vals i
        exact ⟨((y + l - 1 : ℕ) : ℤ), by simpa using hy_eq⟩
  obtain ⟨A, hApos, hAdvd⟩ := hA
  obtain ⟨B, hBpos, hBdvd⟩ := hB
  have hfin_z : (Set.range (fun r => d.u r - a0)).Finite :=
    (finite_of_num_and_den_dvd hApos hBpos).subset (by rintro _ ⟨r, rfl⟩; exact ⟨hAdvd r, hBdvd r⟩)
  have hfin_u : (Set.range d.u).Finite := by
    have : Set.range d.u = (fun z : ℚ => z + a0) '' Set.range (fun r => d.u r - a0) := by
      ext q
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨d.u r - a0, ⟨r, rfl⟩, sub_add_cancel _ _⟩
      · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨r, (sub_add_cancel _ _).symm⟩
    rw [this]
    exact hfin_z.image _
  exact not_range_finite_of_tendsto d.u_x_tendsto hfin_u

/-- Case 2a (subcase 2): two distinct finite `ℚ`-rational poles `{some a0, some b0}` contradict
`u_x_tendsto`. -/
private theorem contradiction_of_two_rat_poles_both_finite {k l : ℕ} {dir : OrderDir}
    {S : Set (ℕ × ℕ)} (d : RationalParamData k l dir S) {a0 b0 : ℚ} (hne : a0 ≠ b0)
    (hP : polesP1 d.x_u ∪ polesP1 d.y_u = {some (a0 : ℂ), some (b0 : ℂ)}) : False := by
  have hno_inf : none ∉ polesP1 d.x_u ∪ polesP1 d.y_u := by rw [hP]; simp
  have hx_le : d.x_u.num.natDegree ≤ d.x_u.denom.natDegree := by
    have h := mt (Finset.mem_union_left (polesP1 d.y_u)) hno_inf
    rw [mem_polesP1_none_iff] at h
    unfold hasInfPole at h; omega
  have hy_le : d.y_u.num.natDegree ≤ d.y_u.denom.natDegree := by
    have h := mt (Finset.mem_union_right (polesP1 d.x_u)) hno_inf
    rw [mem_polesP1_none_iff] at h
    unfold hasInfPole at h; omega
  have hsub_fin : ∀ (r : RatFunc ℚ), polesP1 r ⊆ {some (a0 : ℂ), some (b0 : ℂ)} →
      finitePoles r ⊆ {(a0 : ℂ), (b0 : ℂ)} := by
    intro r hsub α hα
    have hmem := hsub (Finset.mem_union_left _ (Finset.mem_image_of_mem some hα))
    simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq] at hmem ⊢
    exact hmem
  obtain ⟨ax1, ax2, hxd⟩ := eq_X_sub_C_mul_pow_of_two_rat_roots d.x_u.monic_denom hne
    (hsub_fin d.x_u (hP ▸ Finset.subset_union_left))
  obtain ⟨ay1, ay2, hyd⟩ := eq_X_sub_C_mul_pow_of_two_rat_roots d.y_u.monic_denom hne
    (hsub_fin d.y_u (hP ▸ Finset.subset_union_right))
  have hx_deg_den : d.x_u.denom.natDegree = ax1 + ax2 := by
    rw [hxd, Polynomial.natDegree_mul
      ((Polynomial.monic_X_sub_C a0).pow ax1).ne_zero
      ((Polynomial.monic_X_sub_C b0).pow ax2).ne_zero,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, mul_one, mul_one]
  have hy_deg_den : d.y_u.denom.natDegree = ay1 + ay2 := by
    rw [hyd, Polynomial.natDegree_mul
      ((Polynomial.monic_X_sub_C a0).pow ay1).ne_zero
      ((Polynomial.monic_X_sub_C b0).pow ay2).ne_zero,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, mul_one, mul_one]
  -- `u r ≠ a0` and `u r ≠ b0` for all `r`.
  have hu_ne : ∀ r : ℕ, d.u r ≠ a0 ∧ d.u r ≠ b0 := by
    intro r
    have hpt : ∀ c : ℚ, some (c : ℂ) ∈ polesP1 d.x_u ∪ polesP1 d.y_u → d.u r ≠ c := by
      intro c hmem hEq
      rcases Finset.mem_union.mp hmem with hx | hy
      · rw [mem_polesP1_some_iff] at hx
        have h0' : d.x_u.denom.eval c = 0 := by
          apply (algebraMap ℚ ℂ).injective
          rw [map_zero, ← eval_map_of_ringHom (algebraMap ℚ ℂ) d.x_u.denom c]
          exact hx
        exact d.u_nonpole_x r (hEq ▸ h0')
      · rw [mem_polesP1_some_iff] at hy
        have h0' : d.y_u.denom.eval c = 0 := by
          apply (algebraMap ℚ ℂ).injective
          rw [map_zero, ← eval_map_of_ringHom (algebraMap ℚ ℂ) d.y_u.denom c]
          exact hy
        exact d.u_nonpole_y r (hEq ▸ h0')
    exact ⟨hpt a0 (by rw [hP]; simp), hpt b0 (by rw [hP]; simp)⟩
  let z : ℕ → ℚ := fun r => (d.u r - a0) / (d.u r - b0)
  have hz_ne : ∀ r : ℕ, z r ≠ 0 := fun r =>
    div_ne_zero (sub_ne_zero.mpr (hu_ne r).1) (sub_ne_zero.mpr (hu_ne r).2)
  have hba : b0 - a0 ≠ 0 := sub_ne_zero.mpr hne.symm
  -- Helper identity for `mobiusTwoPoleNum` on `r ∈ {x_u, y_u}`:
  have heval_mob : ∀ (r : RatFunc ℚ) (d1 d2 : ℕ),
      r.denom = (Polynomial.X - Polynomial.C a0) ^ d1 * (Polynomial.X - Polynomial.C b0) ^ d2 →
      r.num.natDegree ≤ d1 + d2 →
      ∀ i : ℕ,
        (mobiusTwoPoleNum r.num a0 b0 (d1 + d2)).eval (z i) / (z i) ^ d1 =
          ratFuncEvalQ r (d.u i) := by
    intro r d1 d2 hrd hdeg i
    rw [mobiusTwoPoleNum_eval r.num hdeg hba (hu_ne i).2]
    unfold ratFuncEvalQ
    rw [hrd]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, z, div_pow]
    have h1 : d.u i - a0 ≠ 0 := sub_ne_zero.mpr (hu_ne i).1
    have h2 : d.u i - b0 ≠ 0 := sub_ne_zero.mpr (hu_ne i).2
    rw [pow_add]
    field_simp [h1, h2]
  -- Bound `z_r.num.natAbs` using the coordinate with a pole at `a0`.
  have hA : ∃ A : ℕ, 0 < A ∧ ∀ i : ℕ, (z i).num.natAbs ∣ A := by
    have hmem : some (a0 : ℂ) ∈ polesP1 d.x_u ∪ polesP1 d.y_u := by rw [hP]; simp
    have hfrom : ∀ (r : RatFunc ℚ) (d1 d2 : ℕ),
        r.denom = (Polynomial.X - Polynomial.C a0) ^ d1 * (Polynomial.X - Polynomial.C b0) ^ d2 →
        r.num.natDegree ≤ d1 + d2 →
        some (a0 : ℂ) ∈ polesP1 r →
        (∀ i, ∃ n : ℤ, ratFuncEvalQ r (d.u i) = (n : ℚ)) →
        ∃ A : ℕ, 0 < A ∧ ∀ i : ℕ, (z i).num.natAbs ∣ A := by
      intro r d1 d2 hrd hdeg hp hr_int
      have hd1 : 1 ≤ d1 := by
        by_contra h0
        have hd10 : d1 = 0 := by omega
        rw [mem_polesP1_some_iff, hrd, hd10] at hp
        simp only [pow_zero, one_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at hp
        have hbaC : ((a0 : ℂ) - (b0 : ℂ)) ≠ 0 := by
          intro h; apply hne; exact (algebraMap ℚ ℂ).injective (sub_eq_zero.mp h)
        exact pow_ne_zero d2 hbaC hp
      let P := mobiusTwoPoleNum r.num a0 b0 (d1 + d2)
      have hP0 : P.coeff 0 ≠ 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, mobiusTwoPoleNum_eval_zero r.num hdeg]
        refine mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hba)) (pow_ne_zero _ (by norm_num))) ?_
        intro hnum0
        obtain ⟨u1, u2, hu12⟩ := r.isCoprime_num_denom
        have h1 := congrArg (Polynomial.eval a0) hu12
        have hden0 : r.denom.eval a0 = 0 := by
          rw [hrd]; simp [zero_pow (by omega : d1 ≠ 0)]
        simp [Polynomial.eval_add, Polynomial.eval_mul, hnum0, hden0] at h1
      obtain ⟨A, hApos, hAdvd⟩ := rat_num_dvd_of_zero_pole (P := P) hd1 hP0
      refine ⟨A, hApos, fun i => ?_⟩
      obtain ⟨n, hn⟩ := hr_int i
      exact hAdvd (z i) n (hz_ne i) ((heval_mob r d1 d2 hrd hdeg i).trans hn)
    rcases Finset.mem_union.mp hmem with hx | hy
    · exact hfrom d.x_u ax1 ax2 hxd (hx_deg_den ▸ hx_le) hx fun i => by
        obtain ⟨x, _, _, _, hx_eq, _⟩ := d.u_vals i
        exact ⟨((x + k - 1 : ℕ) : ℤ), by simpa using hx_eq⟩
    · exact hfrom d.y_u ay1 ay2 hyd (hy_deg_den ▸ hy_le) hy fun i => by
        obtain ⟨_, y, _, _, _, hy_eq⟩ := d.u_vals i
        exact ⟨((y + l - 1 : ℕ) : ℤ), by simpa using hy_eq⟩
  -- Bound `z_r.den` using the coordinate with a pole at `b0`.
  have hB : ∃ B : ℕ, 0 < B ∧ ∀ i : ℕ, (z i).den ∣ B := by
    have hmem : some (b0 : ℂ) ∈ polesP1 d.x_u ∪ polesP1 d.y_u := by rw [hP]; simp
    have hfrom : ∀ (r : RatFunc ℚ) (d1 d2 : ℕ),
        r.denom = (Polynomial.X - Polynomial.C a0) ^ d1 * (Polynomial.X - Polynomial.C b0) ^ d2 →
        r.num.natDegree ≤ d1 + d2 →
        some (b0 : ℂ) ∈ polesP1 r →
        (∀ i, ∃ n : ℤ, ratFuncEvalQ r (d.u i) = (n : ℚ)) →
        ∃ B : ℕ, 0 < B ∧ ∀ i : ℕ, (z i).den ∣ B := by
      intro r d1 d2 hrd hdeg hp hr_int
      have hd2 : 1 ≤ d2 := by
        by_contra h0
        have hd20 : d2 = 0 := by omega
        rw [mem_polesP1_some_iff, hrd, hd20] at hp
        simp only [pow_zero, mul_one, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at hp
        have hbaC : ((b0 : ℂ) - (a0 : ℂ)) ≠ 0 := by
          intro h; apply hne; exact ((algebraMap ℚ ℂ).injective (sub_eq_zero.mp h)).symm
        exact pow_ne_zero d1 hbaC hp
      let P := mobiusTwoPoleNum r.num a0 b0 (d1 + d2)
      have hPtop : P.coeff (d1 + d2) ≠ 0 := by
        rw [mobiusTwoPoleNum_coeff_top r.num hdeg]
        refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ hba)) ?_
        intro hnum0
        obtain ⟨u1, u2, hu12⟩ := r.isCoprime_num_denom
        have h1 := congrArg (Polynomial.eval b0) hu12
        have hden0 : r.denom.eval b0 = 0 := by
          rw [hrd]; simp [zero_pow (by omega : d2 ≠ 0)]
        simp [Polynomial.eval_add, Polynomial.eval_mul, hnum0, hden0] at h1
      have hPdeg : P.natDegree = d1 + d2 :=
        le_antisymm (mobiusTwoPoleNum_natDegree_le _ _ _ _)
          (Polynomial.le_natDegree_of_ne_zero hPtop)
      obtain ⟨B, hBpos, hBdvd⟩ := rat_den_dvd_of_inf_pole (P := P) (a := d1) (by omega)
      refine ⟨B, hBpos, fun i => ?_⟩
      obtain ⟨n, hn⟩ := hr_int i
      exact hBdvd (z i) n (hz_ne i) ((heval_mob r d1 d2 hrd hdeg i).trans hn)
    rcases Finset.mem_union.mp hmem with hx | hy
    · exact hfrom d.x_u ax1 ax2 hxd (hx_deg_den ▸ hx_le) hx fun i => by
        obtain ⟨x, _, _, _, hx_eq, _⟩ := d.u_vals i
        exact ⟨((x + k - 1 : ℕ) : ℤ), by simpa using hx_eq⟩
    · exact hfrom d.y_u ay1 ay2 hyd (hy_deg_den ▸ hy_le) hy fun i => by
        obtain ⟨_, y, _, _, _, hy_eq⟩ := d.u_vals i
        exact ⟨((y + l - 1 : ℕ) : ℤ), by simpa using hy_eq⟩
  obtain ⟨A, hApos, hAdvd⟩ := hA
  obtain ⟨B, hBpos, hBdvd⟩ := hB
  have hfin_z : (Set.range z).Finite :=
    (finite_of_num_and_den_dvd hApos hBpos).subset (by rintro _ ⟨i, rfl⟩; exact ⟨hAdvd i, hBdvd i⟩)
  -- Recover `u i` from `z i`: `u i = (b0 * z i - a0) / (z i - 1)`.
  have hrec : ∀ i : ℕ, d.u i = (b0 * z i - a0) / (z i - 1) := by
    intro i
    dsimp only [z]
    have h2 : d.u i - b0 ≠ 0 := sub_ne_zero.mpr (hu_ne i).2
    have hsub_ne : (d.u i - a0) / (d.u i - b0) - 1 ≠ 0 := by
      have : (d.u i - a0) / (d.u i - b0) - 1 = (b0 - a0) / (d.u i - b0) := by
        field_simp [h2]; ring
      rw [this]
      exact div_ne_zero hba h2
    rw [eq_div_iff hsub_ne]
    field_simp [h2]
    ring
  have hfin_u : (Set.range d.u).Finite := by
    have : Set.range d.u = (fun w : ℚ => (b0 * w - a0) / (w - 1)) '' Set.range z := by
      ext q
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨z i, ⟨i, rfl⟩, (hrec i).symm⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, hrec i⟩
    rw [this]
    exact hfin_z.image _
  exact not_range_finite_of_tendsto d.u_x_tendsto hfin_u

/-! ### Section 5: Case 1 (1 geometric pole ⇒ `OnePoleConfig`) -/

private theorem poly_eval_bound_on_ball_Q (f : Polynomial ℚ) (R : ℚ) (_hR : 1 ≤ R) :
    ∃ B : ℚ, ∀ z : ℚ, |z| ≤ R → |f.eval z| ≤ B := by
  refine ⟨∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| * R ^ i, fun z hz => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * z ^ i|
      ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i * z ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| * |z| ^ i := by
        refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_pow]
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| * R ^ i := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz i) (abs_nonneg _)

/-- Orient a polynomial pair `f, g ∈ ℚ[X]` (using `z ↦ ±z`) and extract a subsequence tending to
`+∞`, producing `OnePoleConfig k l dir S`. -/
private theorem onePole_orient {k l : ℕ} {dir : OrderDir} {S : Set (ℕ × ℕ)}
    (f g : Polynomial ℚ) (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    (hbirat :
      IntermediateField.adjoin ℂ
        ({algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.map (algebraMap ℚ ℂ)),
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (g.map (algebraMap ℚ ℂ))} : Set (RatFunc ℂ)) = ⊤)
    (hmis :
      (symmDiff (polyMarks (f.map (algebraMap ℚ ℂ)) k)
                (polyMarks (g.map (algebraMap ℚ ℂ)) l)).card ≤ 1)
    (z : ℕ → ℚ)
    (hvals : ∀ r : ℕ, ∃ x y : ℕ,
      OrderedStarts k l dir x y ∧ (x, y) ∈ S ∧
      f.eval (z r) = ((x + k - 1 : ℕ) : ℚ) ∧ g.eval (z r) = ((y + l - 1 : ℕ) : ℚ))
    (htend : ∀ M : ℚ, ∃ N : ℕ, ∀ r ≥ N, M < f.eval (z r)) :
    Nonempty (OnePoleConfig k l dir S) := by
  have hunb : (∀ M : ℚ, ∃ r : ℕ, M < z r) ∨ (∀ M : ℚ, ∃ r : ℕ, z r < -M) := by
    by_contra h
    push Not at h
    obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ := h
    let R : ℚ := max (max |M₁| |M₂|) 1
    have hR1 : 1 ≤ R := le_max_right _ _
    obtain ⟨B, hB⟩ := poly_eval_bound_on_ball_Q f R hR1
    obtain ⟨N, hN⟩ := htend B
    have hzR : |z N| ≤ R := by
      rw [abs_le]
      have h1 : |M₁| ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : |M₂| ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
      constructor
      · linarith [hM₂ N, le_abs_self M₂]
      · linarith [hM₁ N, le_abs_self M₁]
    have hlt := hN N le_rfl
    have hle := (abs_le.mp (hB (z N) hzR)).2
    linarith
  rcases hunb with hpos | hneg
  · let idx : ℕ → ℕ := fun n => Classical.choose (hpos (n : ℚ))
    have hidx : ∀ n : ℕ, (n : ℚ) < z (idx n) := fun n => Classical.choose_spec (hpos (n : ℚ))
    refine ⟨{
      f := f
      g := g
      hf_deg := hf
      hg_deg := hg
      birat := hbirat
      mismatch_le_one := hmis
      seq := fun n => z (idx n)
      seq_tendsto := fun M => by
        obtain ⟨N, hN⟩ := exists_nat_gt M
        refine ⟨N, fun n hn => ?_⟩
        have h1 : (N : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn
        linarith [hidx n]
      seq_vals := fun n => hvals (idx n)
    }⟩
  · -- Replace `z` by `-z`, i.e., `f' = f.comp (-X)`, `g' = g.comp (-X)`.
    let f' : Polynomial ℚ := f.comp (-Polynomial.X)
    let g' : Polynomial ℚ := g.comp (-Polynomial.X)
    have hf'_deg : 1 ≤ f'.natDegree := by
      simpa [f', Polynomial.natDegree_comp] using hf
    have hg'_deg : 1 ≤ g'.natDegree := by
      simpa [g', Polynomial.natDegree_comp] using hg
    have hmap_comp : ∀ p : Polynomial ℚ,
        (p.comp (-Polynomial.X)).map (algebraMap ℚ ℂ) =
          (p.map (algebraMap ℚ ℂ)).comp (-Polynomial.X) := fun p => by
      simp [Polynomial.map_comp]
    have hmob : mobiusEquiv (-1) 0 0 1 (by norm_num) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.map (algebraMap ℚ ℂ))) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (f'.map (algebraMap ℚ ℂ)) := by
      rw [mobiusEquiv_apply, mobiusAlgHom_algebraMap, hmap_comp]
      have harg : (RatFunc.C (-1 : ℂ) * RatFunc.X + RatFunc.C 0) /
          (RatFunc.C 0 * RatFunc.X + RatFunc.C 1) = -RatFunc.X := by
        simp [map_neg]
      rw [harg, ← RatFunc.algebraMap_X, ← map_neg, Polynomial.aeval_algebraMap_apply,
        aeval_poly_eq_comp]
    have hmob_g : mobiusEquiv (-1) 0 0 1 (by norm_num) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (g.map (algebraMap ℚ ℂ))) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (g'.map (algebraMap ℚ ℂ)) := by
      rw [mobiusEquiv_apply, mobiusAlgHom_algebraMap, hmap_comp]
      have harg : (RatFunc.C (-1 : ℂ) * RatFunc.X + RatFunc.C 0) /
          (RatFunc.C 0 * RatFunc.X + RatFunc.C 1) = -RatFunc.X := by
        simp [map_neg]
      rw [harg, ← RatFunc.algebraMap_X, ← map_neg, Polynomial.aeval_algebraMap_apply,
        aeval_poly_eq_comp]
    have hbirat' :
        IntermediateField.adjoin ℂ
          ({algebraMap (Polynomial ℂ) (RatFunc ℂ) (f'.map (algebraMap ℚ ℂ)),
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (g'.map (algebraMap ℚ ℂ))} : Set (RatFunc ℂ)) = ⊤ := by
      rw [← hmob, ← hmob_g]
      exact birat_of_algEquiv hbirat (mobiusEquiv (-1) 0 0 1 (by norm_num))
    have hmarks_neg : ∀ (p : Polynomial ℚ) (m : ℕ), 1 ≤ p.natDegree →
        polyMarks ((p.comp (-Polynomial.X)).map (algebraMap ℚ ℂ)) m =
          (polyMarks (p.map (algebraMap ℚ ℂ)) m).image Neg.neg := by
      intro p m hp
      have hgp_ne : (gridPoly ℂ m).comp (p.map (algebraMap ℚ ℂ)) ≠ 0 := by
        have hgrid_mon : (gridPoly ℂ m).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
        have hgrid_ne : gridPoly ℂ m ≠ 0 := hgrid_mon.ne_zero
        intro h0
        have hp_degC : 1 ≤ (p.map (algebraMap ℚ ℂ)).natDegree := by
          rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
        by_cases hm0 : m = 0
        · simp [gridPoly, hm0] at h0
        · have hgd : (gridPoly ℂ m).natDegree = m := by
            unfold gridPoly
            rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
            simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
              smul_eq_mul, mul_one]
          have := congrArg Polynomial.natDegree h0
          rw [Polynomial.natDegree_comp, hgd, Polynomial.natDegree_zero] at this
          have : m * (p.map (algebraMap ℚ ℂ)).natDegree ≥ 1 := Nat.mul_pos (by omega) hp_degC
          omega
      have hgp'_ne : (gridPoly ℂ m).comp ((p.comp (-Polynomial.X)).map (algebraMap ℚ ℂ)) ≠ 0 := by
        rw [hmap_comp, ← Polynomial.comp_assoc]
        intro h0
        have h1 := congrArg (fun q : Polynomial ℂ => q.comp (-Polynomial.X)) h0
        simp only [Polynomial.comp_assoc, Polynomial.zero_comp] at h1
        have hneg2 : (-Polynomial.X : Polynomial ℂ).comp (-Polynomial.X) = Polynomial.X := by simp
        rw [hneg2, Polynomial.comp_X] at h1
        exact hgp_ne h1
      ext w
      rw [polyMarks, polyMarks, Multiset.mem_toFinset, Finset.mem_image,
        Polynomial.mem_roots hgp'_ne, Polynomial.IsRoot.def, hmap_comp,
        Polynomial.eval_comp, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
      constructor
      · intro hw
        refine ⟨-w, ?_, neg_neg w⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hgp_ne, Polynomial.IsRoot.def,
          Polynomial.eval_comp]
        exact hw
      · rintro ⟨v, hv, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hgp_ne, Polynomial.IsRoot.def,
          Polynomial.eval_comp] at hv
        simpa using hv
    have hmis' :
        (symmDiff (polyMarks (f'.map (algebraMap ℚ ℂ)) k)
                  (polyMarks (g'.map (algebraMap ℚ ℂ)) l)).card ≤ 1 := by
      rw [hmarks_neg f k hf, hmarks_neg g l hg]
      have hsd : symmDiff ((polyMarks (f.map (algebraMap ℚ ℂ)) k).image Neg.neg)
          ((polyMarks (g.map (algebraMap ℚ ℂ)) l).image Neg.neg) =
          (symmDiff (polyMarks (f.map (algebraMap ℚ ℂ)) k)
                    (polyMarks (g.map (algebraMap ℚ ℂ)) l)).image Neg.neg := by
        ext w
        simp only [Finset.mem_symmDiff, Finset.mem_image]
        constructor
        · rintro (⟨⟨v, hv, rfl⟩, hnot⟩ | ⟨⟨v, hv, rfl⟩, hnot⟩)
          · exact ⟨v, Or.inl ⟨hv, fun h => hnot ⟨v, h, rfl⟩⟩, rfl⟩
          · exact ⟨v, Or.inr ⟨hv, fun h => hnot ⟨v, h, rfl⟩⟩, rfl⟩
        · rintro ⟨v, (⟨hv1, hv2⟩ | ⟨hv1, hv2⟩), rfl⟩
          · exact Or.inl ⟨⟨v, hv1, rfl⟩, fun ⟨u, hu, heq⟩ => hv2 ((neg_injective heq) ▸ hu)⟩
          · exact Or.inr ⟨⟨v, hv1, rfl⟩, fun ⟨u, hu, heq⟩ => hv2 ((neg_injective heq) ▸ hu)⟩
      rw [hsd, Finset.card_image_of_injective _ neg_injective]
      exact hmis
    let idx : ℕ → ℕ := fun n => Classical.choose (hneg (n : ℚ))
    have hidx : ∀ n : ℕ, z (idx n) < -(n : ℚ) := fun n => Classical.choose_spec (hneg (n : ℚ))
    refine ⟨{
      f := f'
      g := g'
      hf_deg := hf'_deg
      hg_deg := hg'_deg
      birat := hbirat'
      mismatch_le_one := hmis'
      seq := fun n => -z (idx n)
      seq_tendsto := fun M => by
        obtain ⟨N, hN⟩ := exists_nat_gt M
        refine ⟨N, fun n hn => ?_⟩
        have h1 : (N : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn
        linarith [hidx n]
      seq_vals := fun n => by
        obtain ⟨x, y, hord, hS, hfe, hge⟩ := hvals (idx n)
        refine ⟨x, y, hord, hS, ?_, ?_⟩
        · simp [f', Polynomial.eval_comp, hfe]
        · simp [g', Polynomial.eval_comp, hge]
    }⟩

private theorem polyMarks_eq_finiteMarks_of_denom_one {r : RatFunc ℚ} (hr : IsNonconst r)
    (hd : r.denom = 1) (k : ℕ) :
    polyMarks (r.num.map (algebraMap ℚ ℂ)) k = finiteMarks r k := by
  have hdegC : 1 ≤ (r.num.map (algebraMap ℚ ℂ)).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
    rcases hr with h1 | h2
    · exact h1
    · rw [hd, Polynomial.natDegree_one] at h2; omega
  have hgp_ne : (gridPoly ℂ k).comp (r.num.map (algebraMap ℚ ℂ)) ≠ 0 := by
    by_cases hk0 : k = 0
    · simp [gridPoly, hk0]
    · intro h0
      have hgd : (gridPoly ℂ k).natDegree = k := by
        unfold gridPoly
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one]
      have := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_comp, hgd, Polynomial.natDegree_zero] at this
      have : k * (r.num.map (algebraMap ℚ ℂ)).natDegree ≥ 1 := Nat.mul_pos (by omega) hdegC
      omega
  ext α
  rw [polyMarks, Multiset.mem_toFinset, Polynomial.mem_roots hgp_ne, Polynomial.IsRoot.def,
    mem_finiteMarks_iff hr]
  simp only [hd, Polynomial.map_one, Polynomial.eval_one, mul_one, Polynomial.eval_comp,
    gridPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff]

/-- Case 1a: unique pole at `∞` (`P = {none}`) gives `OnePoleConfig`. -/
private theorem onePole_of_inf_pole {k l : ℕ} {dir : OrderDir} {S : Set (ℕ × ℕ)}
    (d : RationalParamData k l dir S) (hP : polesP1 d.x_u ∪ polesP1 d.y_u = {none}) :
    Nonempty (OnePoleConfig k l dir S) := by
  have hfin_empty : ∀ r : RatFunc ℚ, polesP1 r ⊆ {none} → finitePoles r = ∅ := by
    intro r hsub
    ext α
    simp only [Finset.notMem_empty, iff_false]
    intro hα
    have hmem := hsub (Finset.mem_union_left _ (Finset.mem_image_of_mem some hα))
    simp at hmem
  have hx_den1 : d.x_u.denom = 1 :=
    eq_one_of_monic_roots_empty d.x_u.monic_denom (hfin_empty d.x_u (hP ▸ Finset.subset_union_left))
  have hy_den1 : d.y_u.denom = 1 :=
    eq_one_of_monic_roots_empty d.y_u.monic_denom (hfin_empty d.y_u (hP ▸ Finset.subset_union_right))
  have hx_deg : 1 ≤ d.x_u.num.natDegree := by
    rcases d.hx_nc with h1 | h2
    · exact h1
    · rw [hx_den1, Polynomial.natDegree_one] at h2; omega
  have hy_deg : 1 ≤ d.y_u.num.natDegree := by
    rcases d.hy_nc with h1 | h2
    · exact h1
    · rw [hy_den1, Polynomial.natDegree_one] at h2; omega
  have hbirat :
      IntermediateField.adjoin ℂ
        ({algebraMap (Polynomial ℂ) (RatFunc ℂ) (d.x_u.num.map (algebraMap ℚ ℂ)),
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (d.y_u.num.map (algebraMap ℚ ℂ))} : Set (RatFunc ℂ)) = ⊤ := by
    have hxC : ratFuncToC d.x_u =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (d.x_u.num.map (algebraMap ℚ ℂ)) := by
      rw [ratFuncToC_eq_num_div_denom, hx_den1]; simp
    have hyC : ratFuncToC d.y_u =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (d.y_u.num.map (algebraMap ℚ ℂ)) := by
      rw [ratFuncToC_eq_num_div_denom, hy_den1]; simp
    rw [← hxC, ← hyC]
    exact d.birat
  -- `none` is a pole of both `x_u` and `y_u`, so `none ∉ symmDiff (marksP1 x_u k) (marksP1 y_u l)`.
  have hdisj : Disjoint (polesP1 d.x_u ∪ polesP1 d.y_u)
      (symmDiff (marksP1 d.x_u k) (marksP1 d.y_u l)) := by
    have hxP : polesP1 d.x_u = {none} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨by
          rw [mem_polesP1_none_iff]; unfold hasInfPole; rw [hx_den1, Polynomial.natDegree_one]; omega,
         fun p hp => Finset.mem_singleton.mp (hP ▸ Finset.mem_union_left _ hp)⟩
    have hyP : polesP1 d.y_u = {none} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨by
          rw [mem_polesP1_none_iff]; unfold hasInfPole; rw [hy_den1, Polynomial.natDegree_one]; omega,
         fun p hp => Finset.mem_singleton.mp (hP ▸ Finset.mem_union_right _ hp)⟩
    rw [hP, Finset.disjoint_singleton_left]
    intro hmem
    have hdx := disjoint_polesP1_marksP1 d.hx_nc k
    have hdy := disjoint_polesP1_marksP1 d.hy_nc l
    rw [hxP, Finset.disjoint_singleton_left] at hdx
    rw [hyP, Finset.disjoint_singleton_left] at hdy
    rw [Finset.mem_symmDiff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hdx h1
    · exact hdy h2
  have hsd_card : (symmDiff (marksP1 d.x_u k) (marksP1 d.y_u l)).card ≤ 1 := by
    have hD := d.hD0
    unfold boundaryP1 at hD
    rw [Finset.card_union_of_disjoint hdisj, hP, Finset.card_singleton] at hD
    omega
  have hmarks_x : marksP1 d.x_u k = (polyMarks (d.x_u.num.map (algebraMap ℚ ℂ)) k).image some := by
    unfold marksP1
    have hni : ¬ hasInfMark d.x_u k := by
      unfold hasInfMark; rw [hx_den1, Polynomial.natDegree_one]; omega
    simp only [hni, ↓reduceIte, Finset.union_empty, polyMarks_eq_finiteMarks_of_denom_one d.hx_nc hx_den1]
  have hmarks_y : marksP1 d.y_u l = (polyMarks (d.y_u.num.map (algebraMap ℚ ℂ)) l).image some := by
    unfold marksP1
    have hni : ¬ hasInfMark d.y_u l := by
      unfold hasInfMark; rw [hy_den1, Polynomial.natDegree_one]; omega
    simp only [hni, ↓reduceIte, Finset.union_empty, polyMarks_eq_finiteMarks_of_denom_one d.hy_nc hy_den1]
  have hmis :
      (symmDiff (polyMarks (d.x_u.num.map (algebraMap ℚ ℂ)) k)
                (polyMarks (d.y_u.num.map (algebraMap ℚ ℂ)) l)).card ≤ 1 := by
    have himg : symmDiff (marksP1 d.x_u k) (marksP1 d.y_u l) =
        (symmDiff (polyMarks (d.x_u.num.map (algebraMap ℚ ℂ)) k)
                  (polyMarks (d.y_u.num.map (algebraMap ℚ ℂ)) l)).image some := by
      rw [hmarks_x, hmarks_y]
      ext p
      simp only [Finset.mem_symmDiff, Finset.mem_image]
      constructor
      · rintro (⟨⟨a, ha, rfl⟩, hnot⟩ | ⟨⟨a, ha, rfl⟩, hnot⟩)
        · exact ⟨a, Or.inl ⟨ha, fun h => hnot ⟨a, h, rfl⟩⟩, rfl⟩
        · exact ⟨a, Or.inr ⟨ha, fun h => hnot ⟨a, h, rfl⟩⟩, rfl⟩
      · rintro ⟨a, (⟨h1, h2⟩ | ⟨h1, h2⟩), rfl⟩
        · exact Or.inl ⟨⟨a, h1, rfl⟩, fun ⟨b, hb, heq⟩ => h2 ((Option.some.inj heq) ▸ hb)⟩
        · exact Or.inr ⟨⟨a, h1, rfl⟩, fun ⟨b, hb, heq⟩ => h2 ((Option.some.inj heq) ▸ hb)⟩
    rw [himg, Finset.card_image_of_injective _ (Option.some_injective ℂ)] at hsd_card
    exact hsd_card
  have heval_x : ∀ q : ℚ, d.x_u.num.eval q = ratFuncEvalQ d.x_u q := fun q => by
    unfold ratFuncEvalQ; rw [hx_den1]; simp
  have heval_y : ∀ q : ℚ, d.y_u.num.eval q = ratFuncEvalQ d.y_u q := fun q => by
    unfold ratFuncEvalQ; rw [hy_den1]; simp
  exact onePole_orient d.x_u.num d.y_u.num hx_deg hy_deg hbirat hmis d.u
    (fun r => by
      obtain ⟨x, y, hord, hS, hx, hy⟩ := d.u_vals r
      exact ⟨x, y, hord, hS, (heval_x _).trans hx, (heval_y _).trans hy⟩)
    (fun M => by
      obtain ⟨N, hN⟩ := d.u_x_tendsto M
      exact ⟨N, fun r hr => by rw [heval_x]; exact hN r hr⟩)

/-- Polynomial obtained from `P(u) / (u - a0)^d` (`deg P ≤ d`) under the Möbius substitution
`u = a0 + 1 / z` (`z = 1 / (u - a0)`): `f(z) = z^d * P(a0 + 1 / z)`. -/
private noncomputable def shiftInvertPoly (P : Polynomial ℚ) (a0 : ℚ) (d : ℕ) : Polynomial ℚ :=
  let P0 := P.comp (Polynomial.X + Polynomial.C a0)
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (P0.coeff j) * Polynomial.X ^ (d - j)

private theorem shiftInvertPoly_eval (P : Polynomial ℚ) (a0 : ℚ) {d : ℕ}
    (hdeg : P.natDegree ≤ d) {u : ℚ} (hu : u ≠ a0) :
    (shiftInvertPoly P a0 d).eval ((u - a0)⁻¹) = P.eval u / (u - a0) ^ d := by
  let P0 := P.comp (Polynomial.X + Polynomial.C a0)
  have hP0_deg : P0.natDegree ≤ d := by
    simpa [P0, Polynomial.natDegree_comp] using hdeg
  have hsub : u - a0 ≠ 0 := sub_ne_zero.mpr hu
  have hPeval : P.eval u = P0.eval (u - a0) := by
    simp [P0, Polynomial.eval_comp]
  rw [hPeval]
  conv_rhs => rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega), Finset.sum_div]
  unfold shiftInvertPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    inv_pow]
  have hpow : (u - a0) ^ d = (u - a0) ^ j * (u - a0) ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hpow]
  field_simp [hsub]
  rfl

private theorem shiftInvertPoly_eval_C (P : Polynomial ℚ) (a0 : ℚ) {d : ℕ}
    (hdeg : P.natDegree ≤ d) {z : ℂ} (hz : z ≠ 0) :
    ((shiftInvertPoly P a0 d).map (algebraMap ℚ ℂ)).eval z =
      (P.map (algebraMap ℚ ℂ)).eval ((a0 : ℂ) + z⁻¹) * z ^ d := by
  let P0 := P.comp (Polynomial.X + Polynomial.C a0)
  have hP0_deg : P0.natDegree ≤ d := by
    simpa [P0, Polynomial.natDegree_comp] using hdeg
  have hP0_degC : (P0.map (algebraMap ℚ ℂ)).natDegree ≤ d := by
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
  have hPeval : (P.map (algebraMap ℚ ℂ)).eval ((a0 : ℂ) + z⁻¹) =
      (P0.map (algebraMap ℚ ℂ)).eval z⁻¹ := by
    have hmap : P0.map (algebraMap ℚ ℂ) =
        (P.map (algebraMap ℚ ℂ)).comp (Polynomial.X + Polynomial.C (a0 : ℂ)) := by
      simp [P0, Polynomial.map_comp]
    rw [hmap, Polynomial.eval_comp]
    simp [add_comm]
  rw [hPeval]
  conv_rhs => rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega), Finset.sum_mul]
  unfold shiftInvertPoly
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.coeff_map, inv_pow]
  have hpow : z ^ d = z ^ j * z ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hpow]
  field_simp [hz]
  rfl

private theorem shiftInvertPoly_eval_zero (P : Polynomial ℚ) (a0 : ℚ) {d : ℕ}
    (hdeg : P.natDegree ≤ d) :
    (shiftInvertPoly P a0 d).eval 0 = P.coeff d := by
  let P0 := P.comp (Polynomial.X + Polynomial.C a0)
  unfold shiftInvertPoly
  rw [Polynomial.eval_finsetSum, Finset.sum_range_succ]
  have hrest : ∑ j ∈ Finset.range d,
      (Polynomial.C (P0.coeff j) * Polynomial.X ^ (d - j)).eval 0 = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp [zero_pow (by omega : d - j ≠ 0)]
  rw [hrest, zero_add]
  simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.eval_C]
  -- Show `P0.coeff d = P.coeff d` when `deg P ≤ d`.
  have hP0 : P0.coeff d = P.coeff d := by
    by_cases hlt : P.natDegree < d
    · have hP0lt : P0.natDegree < d := by
        simpa [P0, Polynomial.natDegree_comp] using hlt
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hP0lt,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    · have heq : P.natDegree = d := by omega
      have hP0eq : P0.natDegree = d := by
        simpa [P0, Polynomial.natDegree_comp] using heq
      conv_lhs => rw [← hP0eq, ← Polynomial.leadingCoeff]
      conv_rhs => rw [← heq, ← Polynomial.leadingCoeff]
      have hmon : (Polynomial.X + Polynomial.C a0).Monic := Polynomial.monic_X_add_C a0
      dsimp only [P0]
      rw [Polynomial.leadingCoeff_comp (by simp), hmon.leadingCoeff, one_pow, mul_one]
  exact hP0

private theorem shiftInvertPoly_coeff_top (P : Polynomial ℚ) (a0 : ℚ) (d : ℕ) :
    (shiftInvertPoly P a0 d).coeff d = P.eval a0 := by
  let P0 := P.comp (Polynomial.X + Polynomial.C a0)
  unfold shiftInvertPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [Polynomial.eval_comp]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show d ≠ d - j by omega]
  · intro h0; exfalso; apply h0; simp

private theorem shiftInvertPoly_natDegree (P : Polynomial ℚ) (a0 : ℚ) (d : ℕ)
    (heval : P.eval a0 ≠ 0) :
    (shiftInvertPoly P a0 d).natDegree = d := by
  apply le_antisymm
  · unfold shiftInvertPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]; omega
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [shiftInvertPoly_coeff_top]; exact heval)

private theorem mobius_shiftInvert_ratFunc (r : RatFunc ℚ) (a0 : ℚ)
    (hr_den : r.denom = (Polynomial.X - Polynomial.C a0) ^ r.denom.natDegree)
    (hdeg : r.num.natDegree ≤ r.denom.natDegree) :
    mobiusEquiv (a0 : ℂ) 1 1 0 (by norm_num) (ratFuncToC r) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ)
        ((shiftInvertPoly r.num a0 r.denom.natDegree).map (algebraMap ℚ ℂ)) := by
  set d := r.denom.natDegree
  have hdet : (a0 : ℂ) * 0 - 1 * 1 ≠ 0 := by norm_num
  set e := mobiusEquiv (a0 : ℂ) 1 1 0 hdet
  have heX : e RatFunc.X = RatFunc.C (a0 : ℂ) + RatFunc.X⁻¹ := by
    rw [mobiusEquiv_apply, mobiusAlgHom_X]
    have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
    simp only [map_one, map_zero, one_mul, add_zero]
    field_simp [hX]
  have he_sub : e (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C (a0 : ℂ))) =
      RatFunc.X⁻¹ := by
    simp only [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, heX]
    have heC : e (RatFunc.C (a0 : ℂ)) = RatFunc.C (a0 : ℂ) := mobiusAlgHom_C _ _ _ _ hdet _
    rw [heC]; ring
  rw [ratFuncToC_eq_num_div_denom, map_div₀]
  have hden_map : r.denom.map (algebraMap ℚ ℂ) = (Polynomial.X - Polynomial.C (a0 : ℂ)) ^ d := by
    rw [hr_den]; simp
  rw [hden_map, map_pow, map_pow, he_sub]
  -- Express `r.num` via `P0 = r.num.comp (X + C a0)` so `r.num = P0.comp (X - C a0)`.
  let P0 := r.num.comp (Polynomial.X + Polynomial.C a0)
  have hP0_deg : P0.natDegree ≤ d := by
    simpa [P0, Polynomial.natDegree_comp] using hdeg
  have hnum_eq : r.num.map (algebraMap ℚ ℂ) =
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C ((P0.coeff j : ℚ) : ℂ) * (Polynomial.X - Polynomial.C (a0 : ℂ)) ^ j := by
    have hrn : r.num = P0.comp (Polynomial.X - Polynomial.C a0) := by
      simp [P0, Polynomial.comp_assoc]
    rw [hrn]
    conv_lhs => rw [Polynomial.as_sum_range' P0 (d + 1) (by omega)]
    rw [Polynomial.sum_comp, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [hnum_eq, map_sum, map_sum]
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  rw [Finset.sum_div]
  unfold shiftInvertPoly
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, he_sub]
  have heC : e (RatFunc.C ((P0.coeff j : ℚ) : ℂ)) = RatFunc.C ((P0.coeff j : ℚ) : ℂ) :=
    mobiusAlgHom_C _ _ _ _ hdet _
  rw [heC, inv_pow, inv_pow]
  have hpow : (RatFunc.X : RatFunc ℂ) ^ d = RatFunc.X ^ j * RatFunc.X ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hpow]
  field_simp [hX]
  rfl

/-- Case 1b: unique finite pole `{some α}` gives `α ∈ ℚ` and `OnePoleConfig`. -/
private theorem onePole_of_finite_pole {k l : ℕ} {dir : OrderDir} {S : Set (ℕ × ℕ)}
    (d : RationalParamData k l dir S) {α : ℂ}
    (hP : polesP1 d.x_u ∪ polesP1 d.y_u = {some α}) :
    Nonempty (OnePoleConfig k l dir S) := by
  have hno_inf : none ∉ polesP1 d.x_u ∪ polesP1 d.y_u := by rw [hP]; simp
  have hx_le : d.x_u.num.natDegree ≤ d.x_u.denom.natDegree := by
    have h := mt (Finset.mem_union_left (polesP1 d.y_u)) hno_inf
    rw [mem_polesP1_none_iff] at h; unfold hasInfPole at h; omega
  have hy_le : d.y_u.num.natDegree ≤ d.y_u.denom.natDegree := by
    have h := mt (Finset.mem_union_right (polesP1 d.x_u)) hno_inf
    rw [mem_polesP1_none_iff] at h; unfold hasInfPole at h; omega
  have hx_dpos : 1 ≤ d.x_u.denom.natDegree := by rcases d.hx_nc with h1 | h2 <;> omega
  have hy_dpos : 1 ≤ d.y_u.denom.natDegree := by rcases d.hy_nc with h1 | h2 <;> omega
  have hx_sub : finitePoles d.x_u ⊆ {α} := by
    intro β hβ
    have hmem : some β ∈ polesP1 d.x_u ∪ polesP1 d.y_u :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem some hβ))
    rw [hP] at hmem
    exact Finset.mem_singleton.mpr (Option.some.inj (Finset.mem_singleton.mp hmem))
  have hy_sub : finitePoles d.y_u ⊆ {α} := by
    intro β hβ
    have hmem : some β ∈ polesP1 d.x_u ∪ polesP1 d.y_u :=
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem some hβ))
    rw [hP] at hmem
    exact Finset.mem_singleton.mpr (Option.some.inj (Finset.mem_singleton.mp hmem))
  obtain ⟨a0, hα, hx_den⟩ :=
    eq_X_sub_C_pow_of_monic_roots_subset_singleton d.x_u.monic_denom hx_dpos hx_sub
  obtain ⟨a0', hα', hy_den⟩ :=
    eq_X_sub_C_pow_of_monic_roots_subset_singleton d.y_u.monic_denom hy_dpos hy_sub
  have haeq : a0' = a0 := (algebraMap ℚ ℂ).injective (hα'.symm.trans hα)
  rw [haeq] at hy_den
  let f : Polynomial ℚ := shiftInvertPoly d.x_u.num a0 d.x_u.denom.natDegree
  let g : Polynomial ℚ := shiftInvertPoly d.y_u.num a0 d.y_u.denom.natDegree
  have hx_num_ne : d.x_u.num.eval a0 ≠ 0 := by
    intro h0
    obtain ⟨u1, u2, hu⟩ := d.x_u.isCoprime_num_denom
    have h1 := congrArg (Polynomial.eval a0) hu
    have hden0 : d.x_u.denom.eval a0 = 0 := by rw [hx_den]; simp [zero_pow (by omega : d.x_u.denom.natDegree ≠ 0)]
    simp [Polynomial.eval_add, Polynomial.eval_mul, h0, hden0] at h1
  have hy_num_ne : d.y_u.num.eval a0 ≠ 0 := by
    intro h0
    obtain ⟨u1, u2, hu⟩ := d.y_u.isCoprime_num_denom
    have h1 := congrArg (Polynomial.eval a0) hu
    have hden0 : d.y_u.denom.eval a0 = 0 := by rw [hy_den]; simp [zero_pow (by omega : d.y_u.denom.natDegree ≠ 0)]
    simp [Polynomial.eval_add, Polynomial.eval_mul, h0, hden0] at h1
  have hf_deg : 1 ≤ f.natDegree := by
    rw [shiftInvertPoly_natDegree _ _ _ hx_num_ne]; exact hx_dpos
  have hg_deg : 1 ≤ g.natDegree := by
    rw [shiftInvertPoly_natDegree _ _ _ hy_num_ne]; exact hy_dpos
  have hbirat :
      IntermediateField.adjoin ℂ
        ({algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.map (algebraMap ℚ ℂ)),
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (g.map (algebraMap ℚ ℂ))} : Set (RatFunc ℂ)) = ⊤ := by
    rw [← mobius_shiftInvert_ratFunc d.x_u a0 hx_den hx_le,
      ← mobius_shiftInvert_ratFunc d.y_u a0 hy_den hy_le]
    exact birat_of_algEquiv d.birat (mobiusEquiv (a0 : ℂ) 1 1 0 (by norm_num))
  -- Disjointness of `{some α}` and `symmDiff (marksP1 x_u k) (marksP1 y_u l)` gives `card ≤ 1`.
  have hxP : polesP1 d.x_u = {some α} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun p hp =>
      Finset.mem_singleton.mp (hP ▸ Finset.mem_union_left _ hp)⟩
    rw [mem_polesP1_some_iff, hx_den, hα]
    simp [zero_pow (by omega : d.x_u.denom.natDegree ≠ 0)]
  have hyP : polesP1 d.y_u = {some α} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun p hp =>
      Finset.mem_singleton.mp (hP ▸ Finset.mem_union_right _ hp)⟩
    rw [mem_polesP1_some_iff, hy_den, hα]
    simp [zero_pow (by omega : d.y_u.denom.natDegree ≠ 0)]
  have hdisj : Disjoint (polesP1 d.x_u ∪ polesP1 d.y_u)
      (symmDiff (marksP1 d.x_u k) (marksP1 d.y_u l)) := by
    rw [hP, Finset.disjoint_singleton_left]
    intro hmem
    have hdx := disjoint_polesP1_marksP1 d.hx_nc k
    have hdy := disjoint_polesP1_marksP1 d.hy_nc l
    rw [hxP, Finset.disjoint_singleton_left] at hdx
    rw [hyP, Finset.disjoint_singleton_left] at hdy
    rw [Finset.mem_symmDiff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hdx h1
    · exact hdy h2
  have hsd_card : (symmDiff (marksP1 d.x_u k) (marksP1 d.y_u l)).card ≤ 1 := by
    have hD := d.hD0
    unfold boundaryP1 at hD
    rw [Finset.card_union_of_disjoint hdisj, hP, Finset.card_singleton] at hD
    omega
  -- Map `polyMarks` injectively into `marksP1` via `φ(0) = none`, `φ(z) = some (a0 + z⁻¹)`.
  let φ : ℂ → Option ℂ := fun z => if z = 0 then none else some ((a0 : ℂ) + z⁻¹)
  have hφ_inj : Function.Injective φ := by
    intro z1 z2 h
    dsimp only [φ] at h
    by_cases h1 : z1 = 0 <;> by_cases h2 : z2 = 0
    · rw [h1, h2]
    · simp [h1, h2] at h
    · simp [h1, h2] at h
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
      exact inv_injective (add_left_cancel h)
  have hmem_mark : ∀ (r : RatFunc ℚ) (m : ℕ), IsNonconst r →
      r.denom = (Polynomial.X - Polynomial.C a0) ^ r.denom.natDegree →
      r.num.natDegree ≤ r.denom.natDegree →
      r.num.eval a0 ≠ 0 →
      1 ≤ r.denom.natDegree →
      ∀ z : ℂ, z ∈ polyMarks ((shiftInvertPoly r.num a0 r.denom.natDegree).map (algebraMap ℚ ℂ)) m ↔
        φ z ∈ marksP1 r m := by
    intro r m hr hr_den hle hne hdpos z
    set p := shiftInvertPoly r.num a0 r.denom.natDegree
    have hp_degC : 1 ≤ (p.map (algebraMap ℚ ℂ)).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
        shiftInvertPoly_natDegree _ _ _ hne]
      exact hdpos
    have hgp_ne : (gridPoly ℂ m).comp (p.map (algebraMap ℚ ℂ)) ≠ 0 := by
      by_cases hm0 : m = 0
      · simp [gridPoly, hm0]
      · intro h0
        have hgd : (gridPoly ℂ m).natDegree = m := by
          unfold gridPoly
          rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
          simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        have := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_comp, hgd, Polynomial.natDegree_zero] at this
        have : m * (p.map (algebraMap ℚ ℂ)).natDegree ≥ 1 := Nat.mul_pos (by omega) hp_degC
        omega
    rw [polyMarks, Multiset.mem_toFinset, Polynomial.mem_roots hgp_ne, Polynomial.IsRoot.def,
      Polynomial.eval_comp, gridPoly, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff]
    by_cases hz : z = 0
    · subst hz
      simp only [φ, ite_true, mem_marksP1_none_iff, hasInfMark, hle, true_and]
      have h0 : (p.map (algebraMap ℚ ℂ)).eval 0 = ((r.num.coeff r.denom.natDegree : ℚ) : ℂ) := by
        have h := congrArg (algebraMap ℚ ℂ) (shiftInvertPoly_eval_zero r.num a0 hle)
        rw [← map_zero (algebraMap ℚ ℂ), eval_map_of_ringHom]
        exact h
      rw [h0]
      constructor
      · rintro ⟨i, hi, heq⟩
        refine ⟨i, hi, ?_⟩
        apply (algebraMap ℚ ℂ).injective
        simpa using sub_eq_zero.mp heq
      · rintro ⟨i, hi, heq⟩
        refine ⟨i, hi, ?_⟩
        rw [heq]; simp
    · simp only [φ, hz, ↓reduceIte, mem_marksP1_some_iff hr]
      rw [shiftInvertPoly_eval_C r.num a0 hle hz]
      have hden_ev : (r.denom.map (algebraMap ℚ ℂ)).eval ((a0 : ℂ) + z⁻¹) = (z ^ r.denom.natDegree)⁻¹ := by
        rw [hr_den]
        simp [inv_pow]
      have hzp : z ^ r.denom.natDegree ≠ 0 := pow_ne_zero _ hz
      constructor
      · rintro ⟨i, hi, heq⟩
        refine ⟨i, hi, ?_⟩
        rw [hden_ev]
        have h1 : (r.num.map (algebraMap ℚ ℂ)).eval ((a0 : ℂ) + z⁻¹) * z ^ r.denom.natDegree = (i : ℂ) :=
          sub_eq_zero.mp heq
        have h2 : (r.num.map (algebraMap ℚ ℂ)).eval ((a0 : ℂ) + z⁻¹) = (i : ℂ) * (z ^ r.denom.natDegree)⁻¹ := by
          field_simp [hzp] at h1 ⊢; exact h1
        rw [h2, sub_self]
      · rintro ⟨i, hi, heq⟩
        refine ⟨i, hi, ?_⟩
        rw [hden_ev] at heq
        have h1 : (r.num.map (algebraMap ℚ ℂ)).eval ((a0 : ℂ) + z⁻¹) = (i : ℂ) * (z ^ r.denom.natDegree)⁻¹ :=
          sub_eq_zero.mp heq
        have h2 : (r.num.map (algebraMap ℚ ℂ)).eval ((a0 : ℂ) + z⁻¹) * z ^ r.denom.natDegree = (i : ℂ) := by
          rw [h1]; field_simp [hzp]
        rw [h2, sub_self]
  have hmis :
      (symmDiff (polyMarks (f.map (algebraMap ℚ ℂ)) k)
                (polyMarks (g.map (algebraMap ℚ ℂ)) l)).card ≤ 1 := by
    have hsub : (symmDiff (polyMarks (f.map (algebraMap ℚ ℂ)) k)
                          (polyMarks (g.map (algebraMap ℚ ℂ)) l)).image φ ⊆
        symmDiff (marksP1 d.x_u k) (marksP1 d.y_u l) := by
      intro p hp
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_symmDiff] at hz ⊢
      rw [hmem_mark d.x_u k d.hx_nc hx_den hx_le hx_num_ne hx_dpos z,
        hmem_mark d.y_u l d.hy_nc hy_den hy_le hy_num_ne hy_dpos z] at hz
      exact hz
    calc (symmDiff (polyMarks (f.map (algebraMap ℚ ℂ)) k)
                   (polyMarks (g.map (algebraMap ℚ ℂ)) l)).card
        = ((symmDiff (polyMarks (f.map (algebraMap ℚ ℂ)) k)
                     (polyMarks (g.map (algebraMap ℚ ℂ)) l)).image φ).card :=
          (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ (symmDiff (marksP1 d.x_u k) (marksP1 d.y_u l)).card := Finset.card_le_card hsub
      _ ≤ 1 := hsd_card
  have hu_ne : ∀ r : ℕ, d.u r ≠ a0 := by
    intro r hEq
    have hden0 : d.x_u.denom.eval a0 = 0 := by rw [hx_den]; simp [zero_pow (by omega : d.x_u.denom.natDegree ≠ 0)]
    exact d.u_nonpole_x r (hEq ▸ hden0)
  let z : ℕ → ℚ := fun r => (d.u r - a0)⁻¹
  have heval_f : ∀ r : ℕ, f.eval (z r) = ratFuncEvalQ d.x_u (d.u r) := fun r => by
    rw [shiftInvertPoly_eval d.x_u.num a0 hx_le (hu_ne r)]
    unfold ratFuncEvalQ; rw [hx_den]; simp
  have heval_g : ∀ r : ℕ, g.eval (z r) = ratFuncEvalQ d.y_u (d.u r) := fun r => by
    rw [shiftInvertPoly_eval d.y_u.num a0 hy_le (hu_ne r)]
    unfold ratFuncEvalQ; rw [hy_den]; simp
  exact onePole_orient f g hf_deg hg_deg hbirat hmis z
    (fun r => by
      obtain ⟨x, y, hord, hS, hx, hy⟩ := d.u_vals r
      exact ⟨x, y, hord, hS, (heval_f r).trans hx, (heval_g r).trans hy⟩)
    (fun M => by
      obtain ⟨N, hN⟩ := d.u_x_tendsto M
      exact ⟨N, fun r hr => by rw [heval_f]; exact hN r hr⟩)

/-! ### Section 6: Cases 2b & 2c (two quadratic conjugate poles) -/

/-- Case 2b: nonreal quadratic conjugate poles (`Δ < 0`) force `|x_u(u)|` to be uniformly bounded
on `ℚ`, contradicting `u_x_tendsto`. -/
private theorem contradiction_of_nonreal_quadratic_poles {k l : ℕ} {dir : OrderDir}
    {S : Set (ℕ × ℕ)} (d : RationalParamData k l dir S)
    {q0 : Polynomial ℚ} (hq0_mon : q0.Monic) (hq0_deg : q0.natDegree = 2)
    {a : ℕ} (hx_den : d.x_u.denom = q0 ^ a)
    (hx_le : d.x_u.num.natDegree ≤ 2 * a)
    (hΔ : (q0.coeff 1) ^ 2 - 4 * q0.coeff 0 < 0) : False := by
  let c1 : ℝ := (q0.coeff 1 : ℝ)
  let c0 : ℝ := (q0.coeff 0 : ℝ)
  let q0R : Polynomial ℝ := q0.map (algebraMap ℚ ℝ)
  let PR : Polynomial ℝ := d.x_u.num.map (algebraMap ℚ ℝ)
  have hq0R_eval : ∀ t : ℝ, q0R.eval t = (t + c1 / 2) ^ 2 + (c0 - c1 ^ 2 / 4) := by
    intro t
    have hq_eq : q0 = Polynomial.X ^ 2 + Polynomial.C (q0.coeff 1) * Polynomial.X +
        Polynomial.C (q0.coeff 0) := by
      ext n
      match n with
      | 0 => simp
      | 1 => simp
      | 2 =>
        have hlc : q0.coeff 2 = 1 := by rw [← hq0_deg]; exact hq0_mon.coeff_natDegree
        simp [hlc]
      | n + 3 =>
        have h0 : q0.coeff (n + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h0]
    have hqR_eq : q0R = Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
      dsimp only [q0R, c1, c0]
      conv_lhs => rw [hq_eq]
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X]
    rw [hqR_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  let δ : ℝ := c0 - c1 ^ 2 / 4
  have hδ : 0 < δ := by
    have hΔR : c1 ^ 2 - 4 * c0 < 0 := by dsimp only [c1, c0]; exact_mod_cast hΔ
    dsimp only [δ]; linarith
  -- Bound `|PR.eval t| ≤ B * (q0R.eval t)^a` for all `t : ℝ`.
  let P_shift : Polynomial ℝ := PR.comp (Polynomial.X - Polynomial.C (c1 / 2))
  have hPs_deg : P_shift.natDegree ≤ 2 * a := by
    have hPR_deg : PR.natDegree ≤ 2 * a := by
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    simpa [P_shift, Polynomial.natDegree_comp] using hPR_deg
  let K : ℝ := 2 / min 1 δ
  have hKpos : 0 < K := div_pos (by norm_num) (lt_min one_pos hδ)
  have h1_le : ∀ s : ℝ, (1 + |s|) ^ 2 ≤ K * (s ^ 2 + δ) := by
    intro s
    have h1 : (1 + |s|) ^ 2 ≤ 2 * (1 + s ^ 2) := by
      have : 0 ≤ (1 - |s|) ^ 2 := sq_nonneg _
      have hs : |s| ^ 2 = s ^ 2 := sq_abs s
      nlinarith
    have hmin_pos : 0 < min 1 δ := lt_min one_pos hδ
    have h2 : min 1 δ * (1 + s ^ 2) ≤ s ^ 2 + δ := by
      have hm1 : min 1 δ ≤ 1 := min_le_left 1 δ
      have hm2 : min 1 δ ≤ δ := min_le_right 1 δ
      nlinarith [sq_nonneg s]
    have h3 : 1 + s ^ 2 ≤ (s ^ 2 + δ) / min 1 δ := (le_div_iff₀ hmin_pos).mpr (by linarith)
    calc (1 + |s|) ^ 2 ≤ 2 * (1 + s ^ 2) := h1
      _ ≤ 2 * ((s ^ 2 + δ) / min 1 δ) := by linarith
      _ = K * (s ^ 2 + δ) := by dsimp only [K]; ring
  let B : ℝ := (∑ j ∈ Finset.range (2 * a + 1), |P_shift.coeff j|) * K ^ a
  have hbound : ∀ t : ℝ, |PR.eval t| / (q0R.eval t) ^ a ≤ B := by
    intro t
    let s : ℝ := t + c1 / 2
    have hq_pos : 0 < q0R.eval t := by
      rw [hq0R_eval]; positivity
    have hq_eq : q0R.eval t = s ^ 2 + δ := hq0R_eval t
    have hPR_eq : PR.eval t = P_shift.eval s := by
      simp [P_shift, Polynomial.eval_comp, s]
    rw [hPR_eq, hq_eq]
    rw [div_le_iff₀ (pow_pos (by positivity) a)]
    have hsum : |P_shift.eval s| ≤
        (∑ j ∈ Finset.range (2 * a + 1), |P_shift.coeff j|) * (1 + |s|) ^ (2 * a) := by
      rw [Polynomial.eval_eq_sum_range' (n := 2 * a + 1) (by omega), Finset.sum_mul]
      calc |∑ j ∈ Finset.range (2 * a + 1), P_shift.coeff j * s ^ j|
          ≤ ∑ j ∈ Finset.range (2 * a + 1), |P_shift.coeff j * s ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range (2 * a + 1), |P_shift.coeff j| * |s| ^ j := by
            refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_pow]
        _ ≤ ∑ j ∈ Finset.range (2 * a + 1), |P_shift.coeff j| * (1 + |s|) ^ (2 * a) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_range] at hj
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |s| ^ j ≤ (1 + |s|) ^ j := pow_le_pow_left₀ (abs_nonneg s) (by linarith) j
              _ ≤ (1 + |s|) ^ (2 * a) := pow_le_pow_right₀ (by linarith [abs_nonneg s]) (by omega)
    have hpow : (1 + |s|) ^ (2 * a) ≤ K ^ a * (s ^ 2 + δ) ^ a := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) (h1_le s) a
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (2 * a + 1), |P_shift.coeff j| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [B]
    calc |P_shift.eval s|
        ≤ (∑ j ∈ Finset.range (2 * a + 1), |P_shift.coeff j|) * (1 + |s|) ^ (2 * a) := hsum
      _ ≤ (∑ j ∈ Finset.range (2 * a + 1), |P_shift.coeff j|) * (K ^ a * (s ^ 2 + δ) ^ a) :=
          mul_le_mul_of_nonneg_left hpow hsum_nn
      _ = (∑ j ∈ Finset.range (2 * a + 1), |P_shift.coeff j|) * K ^ a * (s ^ 2 + δ) ^ a := by ring
  obtain ⟨M, hM⟩ := exists_nat_gt B
  obtain ⟨N, hN⟩ := d.u_x_tendsto (M : ℚ)
  have hltQ : (M : ℚ) < ratFuncEvalQ d.x_u (d.u N) := hN N le_rfl
  have hltR : (M : ℝ) < ((ratFuncEvalQ d.x_u (d.u N) : ℚ) : ℝ) := by exact_mod_cast hltQ
  have heval_cast : ((ratFuncEvalQ d.x_u (d.u N) : ℚ) : ℝ) =
      PR.eval (d.u N : ℝ) / (q0R.eval (d.u N : ℝ)) ^ a := by
    unfold ratFuncEvalQ
    rw [hx_den, Rat.cast_div]
    have hnum : ((d.x_u.num.eval (d.u N) : ℚ) : ℝ) = PR.eval (d.u N : ℝ) :=
      (eval_map_of_ringHom (algebraMap ℚ ℝ) d.x_u.num (d.u N)).symm
    have hden : (((q0 ^ a).eval (d.u N) : ℚ) : ℝ) = (q0R.eval (d.u N : ℝ)) ^ a := by
      rw [Polynomial.eval_pow, Rat.cast_pow]
      congr 1
      exact (eval_map_of_ringHom (algebraMap ℚ ℝ) q0 (d.u N)).symm
    rw [hnum, hden]
  have hq_pos : 0 < (q0R.eval (d.u N : ℝ)) ^ a :=
    pow_pos (by rw [hq0R_eval]; positivity) a
  have hleB : ((ratFuncEvalQ d.x_u (d.u N) : ℚ) : ℝ) ≤ B := by
    rw [heval_cast]
    calc PR.eval (d.u N : ℝ) / (q0R.eval (d.u N : ℝ)) ^ a
        ≤ |PR.eval (d.u N : ℝ)| / (q0R.eval (d.u N : ℝ)) ^ a :=
          div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hq_pos)
      _ ≤ B := hbound (d.u N : ℝ)
  linarith

/-- Reversed polynomial `z^{2a} * fNum(1 / z)` for the orientation transform `z ↦ 1 / z`. -/
private noncomputable def revLaurentPoly {K : Type*} [CommRing K] (p : Polynomial K) (d : ℕ) :
    Polynomial K :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ (d - j)

private theorem revLaurentPoly_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (p : Polynomial K) (d : ℕ) :
    (revLaurentPoly p d).map f = revLaurentPoly (p.map f) d := by
  unfold revLaurentPoly
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.coeff_map]

private theorem revLaurentPoly_eval {K : Type*} [Field K] (p : Polynomial K) {d : ℕ}
    (hdeg : p.natDegree ≤ d) {z : K} (hz : z ≠ 0) :
    (revLaurentPoly p d).eval z = z ^ d * p.eval z⁻¹ := by
  conv_rhs => rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega), Finset.mul_sum]
  unfold revLaurentPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, inv_pow]
  have hpow : z ^ d = z ^ j * z ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hpow]
  field_simp [hz]

private theorem revLaurentPoly_coeff {K : Type*} [CommRing K] (p : Polynomial K) {d j : ℕ}
    (hj : j ≤ d) :
    (revLaurentPoly p d).coeff j = p.coeff (d - j) := by
  unfold revLaurentPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (d - j)]
  · simp [Nat.sub_sub_self hj]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show j ≠ d - i by omega]
  · intro hnot
    exfalso; apply hnot; rw [Finset.mem_range]; omega

private theorem revLaurentPoly_natDegree {K : Type*} [Field K] (p : Polynomial K) {d : ℕ}
    (h0 : p.coeff 0 ≠ 0) :
    (revLaurentPoly p d).natDegree = d := by
  apply le_antisymm
  · unfold revLaurentPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]; omega
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [revLaurentPoly_coeff p le_rfl, Nat.sub_self]; exact h0)

private theorem mem_laurentMarks_iff {num : Polynomial ℂ} {a k : ℕ}
    (ha : 1 ≤ a) (hdeg : num.natDegree = 2 * a) {w : ℂ} :
    w ∈ laurentMarks num a k ↔
      ∃ i ∈ Finset.range k, num.eval w - (i : ℂ) * w ^ a = 0 := by
  have hne : laurentMarkPoly num a k ≠ 0 := by
    unfold laurentMarkPoly
    rw [Finset.prod_ne_zero_iff]
    intro i _ h0
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (2 * a)) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hcoeff
    rw [ite_eq_right_iff.mpr (fun h => by omega), mul_zero, sub_zero] at hcoeff
    have hlc : num.coeff (2 * a) ≠ 0 := by
      rw [← hdeg]
      exact Polynomial.leadingCoeff_ne_zero.mpr (by
        intro hn0; rw [hn0, Polynomial.natDegree_zero] at hdeg; omega)
    exact hlc hcoeff
  unfold laurentMarks
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, laurentMarkPoly,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]

private theorem twoPoles_flip_neg {k l : ℕ} {dir : OrderDir} {S : Set (ℕ × ℕ)}
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (fNum gNum : Polynomial ℝ) (hf_deg : fNum.natDegree = 2 * a) (hg_deg : gNum.natDegree = 2 * b)
    (hf_const : fNum.coeff 0 ≠ 0) (hg_const : gNum.coeff 0 ≠ 0)
    (hbirat :
      IntermediateField.adjoin ℂ
        ({laurentToRatFunc (fNum.map (algebraMap ℝ ℂ)) a,
          laurentToRatFunc (gNum.map (algebraMap ℝ ℂ)) b} : Set (RatFunc ℂ)) = ⊤)
    (hmarks :
      laurentMarks (fNum.map (algebraMap ℝ ℂ)) a k =
      laurentMarks (gNum.map (algebraMap ℝ ℂ)) b l)
    (z : ℕ → ℝ)
    (hvals : ∀ r : ℕ, ∃ x y : ℕ,
      OrderedStarts k l dir x y ∧ (x, y) ∈ S ∧
      laurentEval fNum a (z r) = ((x + k - 1 : ℕ) : ℝ) ∧
      laurentEval gNum b (z r) = ((y + l - 1 : ℕ) : ℝ))
    (hpos : ∀ M : ℝ, ∃ r : ℕ, M < -z r) :
    Nonempty (TwoPolesConfig k l dir S) := by
  let fNum' : Polynomial ℝ := Polynomial.C ((-1 : ℝ) ^ a) * fNum.comp (-Polynomial.X)
  let gNum' : Polynomial ℝ := Polynomial.C ((-1 : ℝ) ^ b) * gNum.comp (-Polynomial.X)
  have hneg1 : ∀ m : ℕ, ((-1 : ℝ) ^ m) ≠ 0 := fun m => pow_ne_zero m (by norm_num)
  have hf'_deg : fNum'.natDegree = 2 * a := by
    dsimp only [fNum']
    rw [Polynomial.natDegree_C_mul (hneg1 a), Polynomial.natDegree_comp,
      Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one, hf_deg]
  have hg'_deg : gNum'.natDegree = 2 * b := by
    dsimp only [gNum']
    rw [Polynomial.natDegree_C_mul (hneg1 b), Polynomial.natDegree_comp,
      Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one, hg_deg]
  have hf'_const : fNum'.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [fNum', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_neg, Polynomial.eval_X, neg_zero, ← Polynomial.coeff_zero_eq_eval_zero]
    exact mul_ne_zero (hneg1 a) hf_const
  have hg'_const : gNum'.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [gNum', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_neg, Polynomial.eval_X, neg_zero, ← Polynomial.coeff_zero_eq_eval_zero]
    exact mul_ne_zero (hneg1 b) hg_const
  have hmob_laur : ∀ (p : Polynomial ℝ) (m : ℕ),
      mobiusEquiv (-1) 0 0 1 (by norm_num) (laurentToRatFunc (p.map (algebraMap ℝ ℂ)) m) =
        laurentToRatFunc ((Polynomial.C ((-1 : ℝ) ^ m) * p.comp (-Polynomial.X)).map (algebraMap ℝ ℂ)) m := by
    intro p m
    unfold laurentToRatFunc
    rw [map_div₀, map_pow]
    simp only [mobiusEquiv_apply, mobiusAlgHom_algebraMap]
    have harg : (RatFunc.C (-1 : ℂ) * RatFunc.X + RatFunc.C 0) /
        (RatFunc.C 0 * RatFunc.X + RatFunc.C 1) = -RatFunc.X := by
      simp [map_neg]
    rw [harg, Polynomial.aeval_X, neg_pow]
    have hnum_eq : Polynomial.aeval (-RatFunc.X) (p.map (algebraMap ℝ ℂ)) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) ((p.comp (-Polynomial.X)).map (algebraMap ℝ ℂ)) := by
      rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
        ← RatFunc.algebraMap_X, ← map_neg, Polynomial.aeval_algebraMap_apply, aeval_poly_eq_comp]
    rw [hnum_eq]
    have hC_neg1 : algebraMap (Polynomial ℂ) (RatFunc ℂ)
        ((Polynomial.C ((-1 : ℝ) ^ m)).map (algebraMap ℝ ℂ)) = (-1 : RatFunc ℂ) ^ m := by
      rw [Polynomial.map_C, RatFunc.algebraMap_C]
      simp [map_pow, map_neg]
    rw [Polynomial.map_mul, map_mul, hC_neg1, RatFunc.algebraMap_X]
    have hne : ((-1 : RatFunc ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    have h1R : ((-1 : RatFunc ℂ) ^ m) * ((-1 : RatFunc ℂ) ^ m) = 1 := by
      rw [← mul_pow]; norm_num
    have hX : (RatFunc.X : RatFunc ℂ) ^ m ≠ 0 := pow_ne_zero m RatFunc.X_ne_zero
    field_simp [hne, hX]
    calc algebraMap (Polynomial ℂ) (RatFunc ℂ) ((p.comp (-Polynomial.X)).map (algebraMap ℝ ℂ))
        = algebraMap (Polynomial ℂ) (RatFunc ℂ) ((p.comp (-Polynomial.X)).map (algebraMap ℝ ℂ)) *
            ((-1 : RatFunc ℂ) ^ m * (-1 : RatFunc ℂ) ^ m) := by rw [h1R, mul_one]
      _ = _ := by ring
  have hbirat' :
      IntermediateField.adjoin ℂ
        ({laurentToRatFunc (fNum'.map (algebraMap ℝ ℂ)) a,
          laurentToRatFunc (gNum'.map (algebraMap ℝ ℂ)) b} : Set (RatFunc ℂ)) = ⊤ := by
    rw [← hmob_laur fNum a, ← hmob_laur gNum b]
    exact birat_of_algEquiv hbirat (mobiusEquiv (-1) 0 0 1 (by norm_num))
  have hmarks' :
      laurentMarks (fNum'.map (algebraMap ℝ ℂ)) a k =
      laurentMarks (gNum'.map (algebraMap ℝ ℂ)) b l := by
    have hdegfC : (fNum.map (algebraMap ℝ ℂ)).natDegree = 2 * a := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hf_deg]
    have hdeggC : (gNum.map (algebraMap ℝ ℂ)).natDegree = 2 * b := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hg_deg]
    have hdegfC' : (fNum'.map (algebraMap ℝ ℂ)).natDegree = 2 * a := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hf'_deg]
    have hdeggC' : (gNum'.map (algebraMap ℝ ℂ)).natDegree = 2 * b := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hg'_deg]
    have hflip_mem : ∀ (p : Polynomial ℝ) (m N : ℕ),
        1 ≤ m → (p.map (algebraMap ℝ ℂ)).natDegree = 2 * m →
        ((Polynomial.C ((-1 : ℝ) ^ m) * p.comp (-Polynomial.X)).map (algebraMap ℝ ℂ)).natDegree = 2 * m →
        ∀ w : ℂ, w ∈ laurentMarks ((Polynomial.C ((-1 : ℝ) ^ m) * p.comp (-Polynomial.X)).map (algebraMap ℝ ℂ)) m N ↔
          -w ∈ laurentMarks (p.map (algebraMap ℝ ℂ)) m N := by
      intro p m N hm hdp hdp' w
      rw [mem_laurentMarks_iff hm hdp', mem_laurentMarks_iff hm hdp]
      refine exists_congr fun i => and_congr_right fun _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, Polynomial.map_neg,
        Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_neg, Polynomial.eval_X, map_pow, map_neg, map_one, neg_pow w m]
      have h1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
      constructor
      · intro h
        have h' := congrArg (fun x : ℂ => (-1 : ℂ) ^ m * x) h
        simp only [mul_sub, mul_zero] at h'
        calc (p.map (algebraMap ℝ ℂ)).eval (-w) - (i : ℂ) * ((-1 : ℂ) ^ m * w ^ m)
            = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (p.map (algebraMap ℝ ℂ)).eval (-w) -
                (-1 : ℂ) ^ m * ((i : ℂ) * w ^ m) := by
              rw [h1, one_mul]; ring
          _ = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * (p.map (algebraMap ℝ ℂ)).eval (-w)) -
                (-1 : ℂ) ^ m * ((i : ℂ) * w ^ m) := by ring
          _ = 0 := h'
      · intro h
        have h' := congrArg (fun x : ℂ => (-1 : ℂ) ^ m * x) h
        simp only [mul_sub, mul_zero] at h'
        calc (-1 : ℂ) ^ m * (p.map (algebraMap ℝ ℂ)).eval (-w) - (i : ℂ) * w ^ m
            = (-1 : ℂ) ^ m * (p.map (algebraMap ℝ ℂ)).eval (-w) -
                (-1 : ℂ) ^ m * ((i : ℂ) * ((-1 : ℂ) ^ m * w ^ m)) := by
              have : (-1 : ℂ) ^ m * ((i : ℂ) * ((-1 : ℂ) ^ m * w ^ m)) =
                  ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((i : ℂ) * w ^ m) := by ring
              rw [this, h1, one_mul]
          _ = 0 := h'
    ext w
    rw [hflip_mem fNum a k ha hdegfC hdegfC' w, hflip_mem gNum b l hb hdeggC hdeggC' w, hmarks]
  let idx : ℕ → ℕ := fun n => Classical.choose (hpos (n : ℝ))
  have hidx : ∀ n : ℕ, (n : ℝ) < -z (idx n) := fun n => Classical.choose_spec (hpos (n : ℝ))
  refine ⟨{
    a := a
    b := b
    ha_pos := ha
    hb_pos := hb
    fNum := fNum'
    gNum := gNum'
    hf_deg := hf'_deg
    hg_deg := hg'_deg
    hf_const := hf'_const
    hg_const := hg'_const
    birat := hbirat'
    marks_eq := hmarks'
    seq := fun n => -z (idx n)
    seq_tendsto := fun M => by
      obtain ⟨N, hN⟩ := exists_nat_gt M
      refine ⟨N, fun n hn => ?_⟩
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith [hidx n]
    seq_vals := fun n => by
      obtain ⟨x, y, hord, hS, hf, hg⟩ := hvals (idx n)
      refine ⟨x, y, hord, hS, ?_, ?_⟩
      · unfold laurentEval at hf ⊢
        dsimp only [fNum']
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_neg, Polynomial.eval_X, neg_neg, neg_pow (z (idx n)) a]
        have hne : (-1 : ℝ) ^ a ≠ 0 := hneg1 a
        rw [mul_div_mul_left _ _ hne]
        exact hf
      · unfold laurentEval at hg ⊢
        dsimp only [gNum']
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_neg, Polynomial.eval_X, neg_neg, neg_pow (z (idx n)) b]
        have hne : (-1 : ℝ) ^ b ≠ 0 := hneg1 b
        rw [mul_div_mul_left _ _ hne]
        exact hg
  }⟩

/-- Helper: apply `z ↦ 1 / z` to a balanced two-pole configuration. -/
private theorem twoPoles_flip_inv {k l : ℕ} {dir : OrderDir} {S : Set (ℕ × ℕ)}
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (fNum gNum : Polynomial ℝ) (hf_deg : fNum.natDegree = 2 * a) (hg_deg : gNum.natDegree = 2 * b)
    (hf_const : fNum.coeff 0 ≠ 0) (hg_const : gNum.coeff 0 ≠ 0)
    (hbirat :
      IntermediateField.adjoin ℂ
        ({laurentToRatFunc (fNum.map (algebraMap ℝ ℂ)) a,
          laurentToRatFunc (gNum.map (algebraMap ℝ ℂ)) b} : Set (RatFunc ℂ)) = ⊤)
    (hmarks :
      laurentMarks (fNum.map (algebraMap ℝ ℂ)) a k =
      laurentMarks (gNum.map (algebraMap ℝ ℂ)) b l)
    (z : ℕ → ℝ) (hz_ne : ∀ r : ℕ, z r ≠ 0)
    (hvals : ∀ r : ℕ, ∃ x y : ℕ,
      OrderedStarts k l dir x y ∧ (x, y) ∈ S ∧
      laurentEval fNum a (z r) = ((x + k - 1 : ℕ) : ℝ) ∧
      laurentEval gNum b (z r) = ((y + l - 1 : ℕ) : ℝ))
    (hrec : (∀ M : ℝ, ∃ r : ℕ, M < (z r)⁻¹) ∨ (∀ M : ℝ, ∃ r : ℕ, M < -(z r)⁻¹)) :
    Nonempty (TwoPolesConfig k l dir S) := by
  let fNum' : Polynomial ℝ := revLaurentPoly fNum (2 * a)
  let gNum' : Polynomial ℝ := revLaurentPoly gNum (2 * b)
  have hf'_deg : fNum'.natDegree = 2 * a := revLaurentPoly_natDegree fNum hf_const
  have hg'_deg : gNum'.natDegree = 2 * b := revLaurentPoly_natDegree gNum hg_const
  have hf'_const : fNum'.coeff 0 ≠ 0 := by
    rw [revLaurentPoly_coeff fNum (Nat.zero_le _), Nat.sub_zero, ← hf_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega)
  have hg'_const : gNum'.coeff 0 ≠ 0 := by
    rw [revLaurentPoly_coeff gNum (Nat.zero_le _), Nat.sub_zero, ← hg_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, Polynomial.natDegree_zero] at hg_deg; omega)
  have hmob_inv : ∀ (p : Polynomial ℝ) (m : ℕ), p.natDegree = 2 * m →
      mobiusEquiv 0 1 1 0 (by norm_num) (laurentToRatFunc (p.map (algebraMap ℝ ℂ)) m) =
        laurentToRatFunc ((revLaurentPoly p (2 * m)).map (algebraMap ℝ ℂ)) m := by
    intro p m hpdeg
    unfold laurentToRatFunc
    rw [map_div₀, map_pow]
    simp only [mobiusEquiv_apply, mobiusAlgHom_algebraMap]
    have harg : (RatFunc.C (0 : ℂ) * RatFunc.X + RatFunc.C 1) /
        (RatFunc.C 1 * RatFunc.X + RatFunc.C 0) = RatFunc.X⁻¹ := by
      simp
    rw [harg, Polynomial.aeval_X, inv_pow]
    have hpdegC : (p.map (algebraMap ℝ ℂ)).natDegree = 2 * m := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hpdeg]
    rw [Polynomial.as_sum_range' (p.map (algebraMap ℝ ℂ)) (2 * m + 1) (by omega)]
    rw [map_sum, Finset.sum_div, revLaurentPoly_map]
    unfold revLaurentPoly
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X, inv_pow]
    have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
    have h1 : (RatFunc.X : RatFunc ℂ) ^ (2 * m) = RatFunc.X ^ j * RatFunc.X ^ (2 * m - j) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have h2 : (RatFunc.X : RatFunc ℂ) ^ (2 * m) = RatFunc.X ^ m * RatFunc.X ^ m := by
      rw [two_mul, pow_add]
    change RatFunc.C ((p.map (algebraMap ℝ ℂ)).coeff j) * ((RatFunc.X : RatFunc ℂ) ^ j)⁻¹ /
        ((RatFunc.X : RatFunc ℂ) ^ m)⁻¹ =
      RatFunc.C ((p.map (algebraMap ℝ ℂ)).coeff j) * (RatFunc.X : RatFunc ℂ) ^ (2 * m - j) /
        (RatFunc.X : RatFunc ℂ) ^ m
    field_simp [hX]
    calc RatFunc.C ((p.map (algebraMap ℝ ℂ)).coeff j) * ((RatFunc.X : RatFunc ℂ) ^ m) ^ 2
        = RatFunc.C ((p.map (algebraMap ℝ ℂ)).coeff j) * ((RatFunc.X : RatFunc ℂ) ^ m * (RatFunc.X : RatFunc ℂ) ^ m) := by ring
      _ = RatFunc.C ((p.map (algebraMap ℝ ℂ)).coeff j) * ((RatFunc.X : RatFunc ℂ) ^ j * (RatFunc.X : RatFunc ℂ) ^ (2 * m - j)) := by
          rw [← h2, h1]
      _ = _ := by ring
  have hbirat' :
      IntermediateField.adjoin ℂ
        ({laurentToRatFunc (fNum'.map (algebraMap ℝ ℂ)) a,
          laurentToRatFunc (gNum'.map (algebraMap ℝ ℂ)) b} : Set (RatFunc ℂ)) = ⊤ := by
    rw [← hmob_inv fNum a hf_deg, ← hmob_inv gNum b hg_deg]
    exact birat_of_algEquiv hbirat (mobiusEquiv 0 1 1 0 (by norm_num))
  have hmarks' :
      laurentMarks (fNum'.map (algebraMap ℝ ℂ)) a k =
      laurentMarks (gNum'.map (algebraMap ℝ ℂ)) b l := by
    have hdegfC : (fNum.map (algebraMap ℝ ℂ)).natDegree = 2 * a := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hf_deg]
    have hdeggC : (gNum.map (algebraMap ℝ ℂ)).natDegree = 2 * b := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hg_deg]
    have hdegfC' : (fNum'.map (algebraMap ℝ ℂ)).natDegree = 2 * a := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hf'_deg]
    have hdeggC' : (gNum'.map (algebraMap ℝ ℂ)).natDegree = 2 * b := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hg'_deg]
    have hinv_mem : ∀ (p : Polynomial ℝ) (m N : ℕ),
        1 ≤ m → (p.map (algebraMap ℝ ℂ)).natDegree = 2 * m →
        ((revLaurentPoly p (2 * m)).map (algebraMap ℝ ℂ)).natDegree = 2 * m →
        (revLaurentPoly p (2 * m)).coeff 0 ≠ 0 →
        ∀ w : ℂ, w ∈ laurentMarks ((revLaurentPoly p (2 * m)).map (algebraMap ℝ ℂ)) m N ↔
          w ≠ 0 ∧ w⁻¹ ∈ laurentMarks (p.map (algebraMap ℝ ℂ)) m N := by
      intro p m N hm hdp hdp' hc0 w
      rw [mem_laurentMarks_iff hm hdp', mem_laurentMarks_iff hm hdp]
      by_cases hw : w = 0
      · subst hw
        simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_exists, not_and]
        intro i _
        rw [zero_pow (by omega : m ≠ 0), mul_zero, sub_zero,
          ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
        exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap ℝ ℂ).injective
          (mem_nonZeroDivisors_of_ne_zero hc0)
      · simp only [ne_eq, hw, not_false_eq_true, true_and]
        rw [revLaurentPoly_map, revLaurentPoly_eval (p.map (algebraMap ℝ ℂ)) (le_of_eq hdp) hw]
        refine exists_congr fun i => and_congr_right fun _ => ?_
        have hpow2 : w ^ (2 * m) = w ^ m * w ^ m := by rw [two_mul, pow_add]
        have hwm : w ^ m ≠ 0 := pow_ne_zero m hw
        have hw2m : w ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) hw
        rw [inv_pow]
        constructor
        · intro h
          have h1 : w ^ (2 * m) * ((p.map (algebraMap ℝ ℂ)).eval w⁻¹ - (i : ℂ) * (w ^ m)⁻¹) = 0 := by
            rw [mul_sub, hpow2]
            have : w ^ m * w ^ m * ((i : ℂ) * (w ^ m)⁻¹) = (i : ℂ) * w ^ m := by field_simp [hwm]
            rw [this, ← hpow2]; exact h
          exact (mul_eq_zero.mp h1).resolve_left hw2m
        · intro h
          have h1 := congrArg (fun x : ℂ => w ^ (2 * m) * x) h
          rw [mul_zero, mul_sub] at h1
          have h2 : w ^ (2 * m) * ((i : ℂ) * (w ^ m)⁻¹) = (i : ℂ) * w ^ m := by
            rw [hpow2]; field_simp [hwm]
          rwa [h2] at h1
    ext w
    rw [hinv_mem fNum a k ha hdegfC hdegfC' hf'_const w,
      hinv_mem gNum b l hb hdeggC hdeggC' hg'_const w, hmarks]
  have hvals' : ∀ r : ℕ, ∃ x y : ℕ,
      OrderedStarts k l dir x y ∧ (x, y) ∈ S ∧
      laurentEval fNum' a ((z r)⁻¹) = ((x + k - 1 : ℕ) : ℝ) ∧
      laurentEval gNum' b ((z r)⁻¹) = ((y + l - 1 : ℕ) : ℝ) := by
    intro r
    obtain ⟨x, y, hord, hS, hf, hg⟩ := hvals r
    refine ⟨x, y, hord, hS, ?_, ?_⟩
    · unfold laurentEval at hf ⊢
      rw [revLaurentPoly_eval fNum (le_of_eq hf_deg) (inv_ne_zero (hz_ne r)), inv_inv,
        two_mul, pow_add, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero a (inv_ne_zero (hz_ne r))),
        inv_pow, inv_mul_eq_div]
      exact hf
    · unfold laurentEval at hg ⊢
      rw [revLaurentPoly_eval gNum (le_of_eq hg_deg) (inv_ne_zero (hz_ne r)), inv_inv,
        two_mul, pow_add, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero b (inv_ne_zero (hz_ne r))),
        inv_pow, inv_mul_eq_div]
      exact hg
  rcases hrec with hpos | hneg
  · let idx : ℕ → ℕ := fun n => Classical.choose (hpos (n : ℝ))
    have hidx : ∀ n : ℕ, (n : ℝ) < (z (idx n))⁻¹ := fun n => Classical.choose_spec (hpos (n : ℝ))
    refine ⟨{
      a := a
      b := b
      ha_pos := ha
      hb_pos := hb
      fNum := fNum'
      gNum := gNum'
      hf_deg := hf'_deg
      hg_deg := hg'_deg
      hf_const := hf'_const
      hg_const := hg'_const
      birat := hbirat'
      marks_eq := hmarks'
      seq := fun n => (z (idx n))⁻¹
      seq_tendsto := fun M => by
        obtain ⟨N, hN⟩ := exists_nat_gt M
        refine ⟨N, fun n hn => ?_⟩
        have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith [hidx n]
      seq_vals := fun n => hvals' (idx n)
    }⟩
  · exact twoPoles_flip_neg ha hb fNum' gNum' hf'_deg hg'_deg hf'_const hg'_const hbirat' hmarks'
      (fun r => (z r)⁻¹) hvals' hneg

/-- Four-way orientation transform `z ↦ ±z^{±1}` for balanced two-pole Laurent configurations. -/
private theorem twoPoles_orient {k l : ℕ} {dir : OrderDir} {S : Set (ℕ × ℕ)}
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (fNum gNum : Polynomial ℝ) (hf_deg : fNum.natDegree = 2 * a) (hg_deg : gNum.natDegree = 2 * b)
    (hf_const : fNum.coeff 0 ≠ 0) (hg_const : gNum.coeff 0 ≠ 0)
    (hbirat :
      IntermediateField.adjoin ℂ
        ({laurentToRatFunc (fNum.map (algebraMap ℝ ℂ)) a,
          laurentToRatFunc (gNum.map (algebraMap ℝ ℂ)) b} : Set (RatFunc ℂ)) = ⊤)
    (hmarks :
      laurentMarks (fNum.map (algebraMap ℝ ℂ)) a k =
      laurentMarks (gNum.map (algebraMap ℝ ℂ)) b l)
    (z : ℕ → ℝ) (hz_ne : ∀ r : ℕ, z r ≠ 0)
    (hvals : ∀ r : ℕ, ∃ x y : ℕ,
      OrderedStarts k l dir x y ∧ (x, y) ∈ S ∧
      laurentEval fNum a (z r) = ((x + k - 1 : ℕ) : ℝ) ∧
      laurentEval gNum b (z r) = ((y + l - 1 : ℕ) : ℝ))
    (htend : ∀ M : ℝ, ∃ N : ℕ, ∀ r ≥ N, M < laurentEval fNum a (z r)) :
    Nonempty (TwoPolesConfig k l dir S) := by
  have h4 :
      (∀ M : ℝ, ∃ r : ℕ, M < z r) ∨
      (∀ M : ℝ, ∃ r : ℕ, M < -z r) ∨
      (∀ M : ℝ, ∃ r : ℕ, M < (z r)⁻¹) ∨
      (∀ M : ℝ, ∃ r : ℕ, M < -(z r)⁻¹) := by
    by_contra h
    push Not at h
    obtain ⟨⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩, ⟨M₃, hM₃⟩⟩ := h
    let R : ℝ := max (max |M₀| |M₁|) 1
    let S_inv : ℝ := max (max |M₂| |M₃|) 1
    have hR : 1 ≤ R := le_max_right _ _
    have hS_inv : 1 ≤ S_inv := le_max_right _ _
    have hbd_z : ∀ r : ℕ, |z r| ≤ R ∧ |(z r)⁻¹| ≤ S_inv := by
      intro r
      constructor
      · rw [abs_le]
        have h1 : |M₀| ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
        have h2 : |M₁| ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
        constructor
        · linarith [hM₁ r, le_abs_self M₁]
        · linarith [hM₀ r, le_abs_self M₀]
      · rw [abs_le]
        have h1 : |M₂| ≤ S_inv := le_trans (le_max_left _ _) (le_max_left _ _)
        have h2 : |M₃| ≤ S_inv := le_trans (le_max_right _ _) (le_max_left _ _)
        constructor
        · linarith [hM₃ r, le_abs_self M₃]
        · linarith [hM₂ r, le_abs_self M₂]
    let B : ℝ := (∑ j ∈ Finset.range (2 * a + 1), |fNum.coeff j| * R ^ j) * S_inv ^ a
    obtain ⟨N, hN⟩ := htend B
    have hlt := hN N le_rfl
    have hnum_le : |fNum.eval (z N)| ≤ ∑ j ∈ Finset.range (2 * a + 1), |fNum.coeff j| * R ^ j := by
      rw [Polynomial.eval_eq_sum_range' (n := 2 * a + 1) (by omega)]
      calc |∑ j ∈ Finset.range (2 * a + 1), fNum.coeff j * (z N) ^ j|
          ≤ ∑ j ∈ Finset.range (2 * a + 1), |fNum.coeff j * (z N) ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range (2 * a + 1), |fNum.coeff j| * |z N| ^ j := by
            refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_pow]
        _ ≤ ∑ j ∈ Finset.range (2 * a + 1), |fNum.coeff j| * R ^ j :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hbd_z N).1 j) (abs_nonneg _)
    have hval_le : laurentEval fNum a (z N) ≤ B := by
      calc laurentEval fNum a (z N)
          ≤ |laurentEval fNum a (z N)| := le_abs_self _
        _ = |fNum.eval (z N)| * |(z N)⁻¹| ^ a := by
            unfold laurentEval
            rw [abs_div, div_eq_mul_inv, abs_pow, ← inv_pow, ← abs_inv]
        _ ≤ (∑ j ∈ Finset.range (2 * a + 1), |fNum.coeff j| * R ^ j) * S_inv ^ a := by
            refine mul_le_mul hnum_le (pow_le_pow_left₀ (abs_nonneg _) (hbd_z N).2 a)
              (pow_nonneg (abs_nonneg _) a)
              (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) j))
    linarith
  rcases h4 with hpos | hneg | hinv_pos | hinv_neg
  · let idx : ℕ → ℕ := fun n => Classical.choose (hpos (n : ℝ))
    have hidx : ∀ n : ℕ, (n : ℝ) < z (idx n) := fun n => Classical.choose_spec (hpos (n : ℝ))
    refine ⟨{
      a := a
      b := b
      ha_pos := ha
      hb_pos := hb
      fNum := fNum
      gNum := gNum
      hf_deg := hf_deg
      hg_deg := hg_deg
      hf_const := hf_const
      hg_const := hg_const
      birat := hbirat
      marks_eq := hmarks
      seq := fun n => z (idx n)
      seq_tendsto := fun M => by
        obtain ⟨N, hN⟩ := exists_nat_gt M
        refine ⟨N, fun n hn => ?_⟩
        have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith [hidx n]
      seq_vals := fun n => hvals (idx n)
    }⟩
  · exact twoPoles_flip_neg ha hb fNum gNum hf_deg hg_deg hf_const hg_const hbirat hmarks z hvals hneg
  · exact twoPoles_flip_inv ha hb fNum gNum hf_deg hg_deg hf_const hg_const hbirat hmarks z hz_ne hvals (Or.inl hinv_pos)
  · exact twoPoles_flip_inv ha hb fNum gNum hf_deg hg_deg hf_const hg_const hbirat hmarks z hz_ne hvals (Or.inr hinv_neg)

/-- Möbius `RatFunc ℂ` identity for `mobiusTwoPoleNum` sending `(r1, r2)` to `(0, ∞)`. -/
private theorem mobius_twoPole_ratFunc (r : RatFunc ℚ) {q0 : Polynomial ℚ} {a : ℕ}
    {r1 r2 : ℝ} (hr_den : r.denom = q0 ^ a) (hdeg : r.num.natDegree ≤ 2 * a)
    (hq0R : q0.map (algebraMap ℚ ℝ) = (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2))
    (hne : r2 - r1 ≠ 0) :
    mobiusEquiv (r2 : ℂ) (-(r1 : ℂ)) 1 (-1) (by
      have : (r2 : ℂ) * (-1) - (-(r1 : ℂ)) * 1 = -((r2 - r1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, neg_ne_zero]
      exact_mod_cast hne) (ratFuncToC r) =
      laurentToRatFunc
        ((mobiusTwoPoleNum (r.num.map (algebraMap ℚ ℝ)) r1 r2 (2 * a)).map (algebraMap ℝ ℂ)) a := by
  set r1C : ℂ := (r1 : ℂ)
  set r2C : ℂ := (r2 : ℂ)
  have hneC : r2C - r1C ≠ 0 := by
    have : r2C - r1C = ((r2 - r1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact_mod_cast hne
  have hdet : r2C * (-1) - (-r1C) * 1 ≠ 0 := by
    have : r2C * (-1) - (-r1C) * 1 = -(r2C - r1C) := by ring
    rw [this, neg_ne_zero]; exact hneC
  set e := mobiusEquiv r2C (-r1C) 1 (-1) hdet
  have hXsub1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := by
    intro h0
    have : (Polynomial.X - 1 : Polynomial ℂ) = 0 :=
      FaithfulSMul.algebraMap_injective (Polynomial ℂ) (RatFunc ℂ)
        (by simpa [RatFunc.algebraMap_X] using h0)
    have h1 := congrArg (fun p : Polynomial ℂ => p.coeff 1) this
    simp [Polynomial.coeff_one] at h1
  have heX : e RatFunc.X = (RatFunc.C r2C * RatFunc.X - RatFunc.C r1C) / (RatFunc.X - 1) := by
    rw [mobiusEquiv_apply, mobiusAlgHom_X]
    simp [map_neg, sub_eq_add_neg]
  have heC : ∀ c : ℂ, e (RatFunc.C c) = RatFunc.C c := fun c => mobiusAlgHom_C _ _ _ _ hdet c
  have he_sub1 : e (RatFunc.X - RatFunc.C r1C) = RatFunc.C (r2C - r1C) * RatFunc.X / (RatFunc.X - 1) := by
    rw [map_sub, heX, heC]
    field_simp [hXsub1]
    simp only [map_sub]
    ring
  have he_sub2 : e (RatFunc.X - RatFunc.C r2C) = RatFunc.C (r2C - r1C) / (RatFunc.X - 1) := by
    rw [map_sub, heX, heC]
    field_simp [hXsub1]
    simp only [map_sub]
    ring
  have hq0C : q0.map (algebraMap ℚ ℂ) = (Polynomial.X - Polynomial.C r1C) * (Polynomial.X - Polynomial.C r2C) := by
    have h1 : (q0.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) = q0.map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]; congr 1
    rw [← h1, hq0R]
    simp [r1C, r2C]
  have hden_img : e (algebraMap (Polynomial ℂ) (RatFunc ℂ) (r.denom.map (algebraMap ℚ ℂ))) =
      RatFunc.C ((r2C - r1C) ^ (2 * a)) * RatFunc.X ^ a / (RatFunc.X - 1) ^ (2 * a) := by
    rw [hr_den, Polynomial.map_pow, hq0C, map_pow, map_mul, map_pow, map_mul]
    rw [map_sub (algebraMap (Polynomial ℂ) (RatFunc ℂ)), map_sub (algebraMap (Polynomial ℂ) (RatFunc ℂ)),
      RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_C, he_sub1, he_sub2]
    have hpow2 : (r2C - r1C) ^ (2 * a) = ((r2C - r1C) * (r2C - r1C)) ^ a := by
      rw [two_mul, pow_add, mul_pow]
    rw [hpow2, map_pow, map_mul]
    have hX1_2a : (RatFunc.X - 1 : RatFunc ℂ) ^ (2 * a) = ((RatFunc.X - 1) ^ a) * ((RatFunc.X - 1) ^ a) := by
      rw [two_mul, pow_add]
    rw [hX1_2a]
    simp only [mul_pow, div_pow]
    field_simp [hXsub1]
  have hnum_img : e (algebraMap (Polynomial ℂ) (RatFunc ℂ) (r.num.map (algebraMap ℚ ℂ))) =
      RatFunc.C ((r2C - r1C) ^ (2 * a)) *
        algebraMap (Polynomial ℂ) (RatFunc ℂ)
          ((mobiusTwoPoleNum (r.num.map (algebraMap ℚ ℝ)) r1 r2 (2 * a)).map (algebraMap ℝ ℂ)) /
        (RatFunc.X - 1) ^ (2 * a) := by
    have hPC_eq : (r.num.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) = r.num.map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]; congr 1
    have hdegC : (r.num.map (algebraMap ℚ ℂ)).natDegree ≤ 2 * a := by
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
    rw [mobiusTwoPoleNum_map, hPC_eq]
    unfold mobiusTwoPoleNum
    rw [map_mul (algebraMap (Polynomial ℂ) (RatFunc ℂ)), RatFunc.algebraMap_C,
      ← mul_assoc, ← map_mul RatFunc.C]
    have hinv_cancel : (r2C - r1C) ^ (2 * a) * ((r2C - r1C) ^ (2 * a))⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ hneC)
    have hcast1 : (algebraMap ℝ ℂ) r1 = r1C := rfl
    have hcast2 : (algebraMap ℝ ℂ) r2 = r2C := rfl
    rw [hcast1, hcast2, hinv_cancel, map_one, one_mul, map_sum, Finset.sum_div]
    conv_lhs => rw [Polynomial.as_sum_range' (r.num.map (algebraMap ℚ ℂ)) (2 * a + 1) (by omega)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, map_sub,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_one, heC, heX]
    have hpow : (RatFunc.X - 1 : RatFunc ℂ) ^ (2 * a) =
        (RatFunc.X - 1) ^ j * (RatFunc.X - 1) ^ (2 * a - j) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow, div_pow]
    field_simp [hXsub1]
  rw [ratFuncToC_eq_num_div_denom, map_div₀, hnum_img, hden_img]
  unfold laurentToRatFunc
  rw [RatFunc.algebraMap_X]
  have hCne : RatFunc.C ((r2C - r1C) ^ (2 * a)) ≠ 0 := by
    intro h0
    apply pow_ne_zero (2 * a) hneC
    have h1 : Polynomial.C ((r2C - r1C) ^ (2 * a)) = 0 :=
      FaithfulSMul.algebraMap_injective (Polynomial ℂ) (RatFunc ℂ)
        (by simpa [RatFunc.algebraMap_C] using h0)
    exact Polynomial.C_eq_zero.mp h1
  have hX : (RatFunc.X : RatFunc ℂ) ^ a ≠ 0 := pow_ne_zero a RatFunc.X_ne_zero
  have hX1 : (RatFunc.X - 1 : RatFunc ℂ) ^ (2 * a) ≠ 0 := pow_ne_zero (2 * a) hXsub1
  field_simp [hCne, hX, hX1]

/-- Case 2c: real quadratic conjugate poles (`0 < Δ`) produce `TwoPolesConfig`. -/
private theorem twoPoles_of_real_quadratic_poles {k l : ℕ} {dir : OrderDir} {S : Set (ℕ × ℕ)}
    (d : RationalParamData k l dir S)
    {q0 : Polynomial ℚ} (hq0_mon : q0.Monic) (hq0_deg : q0.natDegree = 2)
    (hq0_irr : Irreducible q0)
    {α β : ℂ} (hP : polesP1 d.x_u ∪ polesP1 d.y_u = {some α, some β})
    (hq0_roots : (q0.map (algebraMap ℚ ℂ)).roots.toFinset = {α, β})
    {a b : ℕ} (hx_den : d.x_u.denom = q0 ^ a) (hy_den : d.y_u.denom = q0 ^ b)
    (hΔ : 0 < (q0.coeff 1) ^ 2 - 4 * q0.coeff 0) :
    Nonempty (TwoPolesConfig k l dir S) := by
  have hno_inf : none ∉ polesP1 d.x_u ∪ polesP1 d.y_u := by rw [hP]; simp
  have hx_le : d.x_u.num.natDegree ≤ 2 * a := by
    have h := mt (Finset.mem_union_left (polesP1 d.y_u)) hno_inf
    rw [mem_polesP1_none_iff] at h; unfold hasInfPole at h
    have hd : d.x_u.denom.natDegree = 2 * a := by
      rw [hx_den, Polynomial.natDegree_pow, hq0_deg]; ring
    omega
  have hy_le : d.y_u.num.natDegree ≤ 2 * b := by
    have h := mt (Finset.mem_union_right (polesP1 d.x_u)) hno_inf
    rw [mem_polesP1_none_iff] at h; unfold hasInfPole at h
    have hd : d.y_u.denom.natDegree = 2 * b := by
      rw [hy_den, Polynomial.natDegree_pow, hq0_deg]; ring
    omega
  have ha_pos : 1 ≤ a := by
    rcases d.hx_nc with h1 | h2
    · omega
    · rw [hx_den, Polynomial.natDegree_pow, hq0_deg] at h2; omega
  have hb_pos : 1 ≤ b := by
    rcases d.hy_nc with h1 | h2
    · omega
    · rw [hy_den, Polynomial.natDegree_pow, hq0_deg] at h2; omega
  -- Explicit real roots `r1, r2` of `q0`.
  let c1 : ℝ := (q0.coeff 1 : ℝ)
  let c0 : ℝ := (q0.coeff 0 : ℝ)
  let ΔR : ℝ := c1 ^ 2 - 4 * c0
  have hΔR : 0 < ΔR := by dsimp only [ΔR, c1, c0]; exact_mod_cast hΔ
  let r1 : ℝ := (-c1 - Real.sqrt ΔR) / 2
  let r2 : ℝ := (-c1 + Real.sqrt ΔR) / 2
  have hδ_pos : 0 < r2 - r1 := by
    have hs : 0 < Real.sqrt ΔR := Real.sqrt_pos.mpr hΔR
    dsimp only [r1, r2]; linarith
  have hne : r2 - r1 ≠ 0 := ne_of_gt hδ_pos
  have hq0_eq : q0 = Polynomial.X ^ 2 + Polynomial.C (q0.coeff 1) * Polynomial.X +
      Polynomial.C (q0.coeff 0) := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | 2 =>
      have hlc : q0.coeff 2 = 1 := by rw [← hq0_deg]; exact hq0_mon.coeff_natDegree
      simp [hlc]
    | n + 3 =>
      have h0 : q0.coeff (n + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
  have hq0R : q0.map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) := by
    have hsum : r1 + r2 = -c1 := by dsimp only [r1, r2]; ring
    have hprod : r1 * r2 = c0 := by
      dsimp only [r1, r2]
      have hsq : Real.sqrt ΔR * Real.sqrt ΔR = ΔR := Real.mul_self_sqrt (le_of_lt hΔR)
      have : ((-c1 - Real.sqrt ΔR) / 2) * ((-c1 + Real.sqrt ΔR) / 2) =
          (c1 ^ 2 - Real.sqrt ΔR * Real.sqrt ΔR) / 4 := by ring
      rw [this, hsq]
      dsimp only [ΔR]; ring
    conv_lhs => rw [hq0_eq]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    change Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0 =
      (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2)
    rw [show c1 = -(r1 + r2) by linarith, show c0 = r1 * r2 from hprod.symm]
    simp only [map_neg, map_add, map_mul]
    ring
  have hq0C : q0.map (algebraMap ℚ ℂ) =
      (Polynomial.X - Polynomial.C (r1 : ℂ)) * (Polynomial.X - Polynomial.C (r2 : ℂ)) := by
    have h1 : (q0.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) = q0.map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]; congr 1
    rw [← h1, hq0R]; simp
  -- Neither `r1` nor `r2` is rational since `q0` is irreducible of degree 2.
  have hrat_ne : ∀ u : ℚ, (u : ℝ) ≠ r1 ∧ (u : ℝ) ≠ r2 := by
    intro u
    have hnotroot : q0.eval u ≠ 0 := by
      intro h0
      obtain ⟨t, ht⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      have hunit := hq0_irr.isUnit_or_isUnit ht
      rcases hunit with hu1 | hu2
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
        rw [Polynomial.natDegree_X_sub_C] at this; omega
      · have hdeg2 : q0.natDegree = 1 + t.natDegree := by
          rw [ht, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C u).ne_zero hu2.ne_zero,
            Polynomial.natDegree_X_sub_C]
        have := Polynomial.natDegree_eq_zero_of_isUnit hu2
        omega
    have hRne : (q0.map (algebraMap ℚ ℝ)).eval (u : ℝ) ≠ 0 := by
      intro h0
      apply hnotroot
      apply (algebraMap ℚ ℝ).injective
      rw [map_zero, ← eval_map_of_ringHom (algebraMap ℚ ℝ) q0 u]
      exact h0
    rw [hq0R, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hRne
    exact ⟨sub_ne_zero.mp (left_ne_zero_of_mul hRne), sub_ne_zero.mp (right_ne_zero_of_mul hRne)⟩
  -- Build balanced real numerator polynomials `fNum`, `gNum`.
  let fNum : Polynomial ℝ := mobiusTwoPoleNum (d.x_u.num.map (algebraMap ℚ ℝ)) r1 r2 (2 * a)
  let gNum : Polynomial ℝ := mobiusTwoPoleNum (d.y_u.num.map (algebraMap ℚ ℝ)) r1 r2 (2 * b)
  have hnum_ne_at_roots : ∀ (r : RatFunc ℚ) (m : ℕ), r.denom = q0 ^ m → 1 ≤ m →
      (r.num.map (algebraMap ℚ ℝ)).eval r1 ≠ 0 ∧ (r.num.map (algebraMap ℚ ℝ)).eval r2 ≠ 0 := by
    intro r m hden hm
    obtain ⟨u1, u2, hu⟩ := r.isCoprime_num_denom
    have hR := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hu
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at hR
    have hdenR : r.denom.map (algebraMap ℚ ℝ) =
        ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2)) ^ m := by
      rw [hden, Polynomial.map_pow, hq0R]
    constructor
    · intro h0
      have h1 := congrArg (Polynomial.eval r1) hR
      rw [hdenR] at h1
      simp [Polynomial.eval_add, Polynomial.eval_mul, h0, zero_pow (by omega : m ≠ 0)] at h1
    · intro h0
      have h1 := congrArg (Polynomial.eval r2) hR
      rw [hdenR] at h1
      simp [Polynomial.eval_add, Polynomial.eval_mul, h0, zero_pow (by omega : m ≠ 0)] at h1
  have ⟨hfx1, hfx2⟩ := hnum_ne_at_roots d.x_u a hx_den ha_pos
  have ⟨hgy1, hgy2⟩ := hnum_ne_at_roots d.y_u b hy_den hb_pos
  have hx_leR : (d.x_u.num.map (algebraMap ℚ ℝ)).natDegree ≤ 2 * a := by
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
  have hy_leR : (d.y_u.num.map (algebraMap ℚ ℝ)).natDegree ≤ 2 * b := by
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
  have hf_const : fNum.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, mobiusTwoPoleNum_eval_zero _ hx_leR]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hne)) (pow_ne_zero _ (by norm_num))) hfx1
  have hg_const : gNum.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, mobiusTwoPoleNum_eval_zero _ hy_leR]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hne)) (pow_ne_zero _ (by norm_num))) hgy1
  have hf_deg : fNum.natDegree = 2 * a := by
    apply le_antisymm (mobiusTwoPoleNum_natDegree_le _ _ _ _)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [mobiusTwoPoleNum_coeff_top _ hx_leR]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hne)) hfx2
  have hg_deg : gNum.natDegree = 2 * b := by
    apply le_antisymm (mobiusTwoPoleNum_natDegree_le _ _ _ _)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [mobiusTwoPoleNum_coeff_top _ hy_leR]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hne)) hgy2
  have hbirat :
      IntermediateField.adjoin ℂ
        ({laurentToRatFunc (fNum.map (algebraMap ℝ ℂ)) a,
          laurentToRatFunc (gNum.map (algebraMap ℝ ℂ)) b} : Set (RatFunc ℂ)) = ⊤ := by
    rw [← mobius_twoPole_ratFunc d.x_u hx_den hx_le hq0R hne,
      ← mobius_twoPole_ratFunc d.y_u hy_den hy_le hq0R hne]
    exact birat_of_algEquiv d.birat (mobiusEquiv (r2 : ℂ) (-(r1 : ℂ)) 1 (-1) (by
      have : (r2 : ℂ) * (-1) - (-(r1 : ℂ)) * 1 = -((r2 - r1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, neg_ne_zero]; exact_mod_cast hne))
  -- Exact mark equality `marksP1 x_u k = marksP1 y_u l`.
  have hmarks_eq_P1 : marksP1 d.x_u k = marksP1 d.y_u l := by
    have hP_card : (polesP1 d.x_u ∪ polesP1 d.y_u).card = 2 := by
      have hαβ : α ≠ β := by
        intro hEq
        have hq0_r2 : (q0.map (algebraMap ℚ ℂ)).roots.toFinset = {(r1 : ℂ), (r2 : ℂ)} := by
          rw [hq0C, Polynomial.roots_mul
            (mul_ne_zero (Polynomial.monic_X_sub_C _).ne_zero (Polynomial.monic_X_sub_C _).ne_zero),
            Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
          ext w; simp
        have hcard2 : ({α, β} : Finset ℂ).card = 2 := by
          rw [← hq0_roots, hq0_r2, Finset.card_pair]
          intro h; apply hne; exact sub_eq_zero.mpr ((algebraMap ℝ ℂ).injective h).symm
        rw [hEq, Finset.pair_eq_singleton, Finset.card_singleton] at hcard2
        omega
      rw [hP, Finset.card_pair (by intro h; exact hαβ (Option.some.inj h))]
    have hsub_P : symmDiff (marksP1 d.x_u k) (marksP1 d.y_u l) ⊆ polesP1 d.x_u ∪ polesP1 d.y_u := by
      have hD := d.hD0
      unfold boundaryP1 at hD
      have hEq : polesP1 d.x_u ∪ polesP1 d.y_u =
          polesP1 d.x_u ∪ polesP1 d.y_u ∪ symmDiff (marksP1 d.x_u k) (marksP1 d.y_u l) :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      rw [hEq]; exact Finset.subset_union_right
    -- Both `x_u` and `y_u` have poles at BOTH `α` and `β`.
    have hxP : polesP1 d.x_u = {some α, some β} := by
      apply Finset.Subset.antisymm (hP ▸ Finset.subset_union_left)
      intro p hp
      have hmem : p = some α ∨ p = some β := by simpa using hp
      have hr_root : ∀ γ ∈ ({α, β} : Finset ℂ), (q0.map (algebraMap ℚ ℂ)).eval γ = 0 := by
        intro γ hγ
        rw [← hq0_roots, Multiset.mem_toFinset, Polynomial.mem_roots (hq0_mon.map _).ne_zero] at hγ
        exact hγ
      rcases hmem with rfl | rfl
      · rw [mem_polesP1_some_iff, hx_den, Polynomial.map_pow, Polynomial.eval_pow,
          hr_root α (by simp), zero_pow (by omega)]
      · rw [mem_polesP1_some_iff, hx_den, Polynomial.map_pow, Polynomial.eval_pow,
          hr_root β (by simp), zero_pow (by omega)]
    have hyP : polesP1 d.y_u = {some α, some β} := by
      apply Finset.Subset.antisymm (hP ▸ Finset.subset_union_right)
      intro p hp
      have hmem : p = some α ∨ p = some β := by simpa using hp
      have hr_root : ∀ γ ∈ ({α, β} : Finset ℂ), (q0.map (algebraMap ℚ ℂ)).eval γ = 0 := by
        intro γ hγ
        rw [← hq0_roots, Multiset.mem_toFinset, Polynomial.mem_roots (hq0_mon.map _).ne_zero] at hγ
        exact hγ
      rcases hmem with rfl | rfl
      · rw [mem_polesP1_some_iff, hy_den, Polynomial.map_pow, Polynomial.eval_pow,
          hr_root α (by simp), zero_pow (by omega)]
      · rw [mem_polesP1_some_iff, hy_den, Polynomial.map_pow, Polynomial.eval_pow,
          hr_root β (by simp), zero_pow (by omega)]
    have hdisj : Disjoint (polesP1 d.x_u ∪ polesP1 d.y_u)
        (symmDiff (marksP1 d.x_u k) (marksP1 d.y_u l)) := by
      rw [Finset.disjoint_left]
      intro p hp hsd
      rw [hP] at hp
      rw [Finset.mem_symmDiff] at hsd
      rcases hsd with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Finset.disjoint_left.mp (disjoint_polesP1_marksP1 d.hx_nc k) (hxP.symm ▸ hp) h1
      · exact Finset.disjoint_left.mp (disjoint_polesP1_marksP1 d.hy_nc l) (hyP.symm ▸ hp) h2
    have hsd_empty : symmDiff (marksP1 d.x_u k) (marksP1 d.y_u l) = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      exact Finset.disjoint_left.mp hdisj (hsub_P hp) hp
    exact symmDiff_eq_bot.mp hsd_empty
  -- Translate `marksP1 x_u k = marksP1 y_u l` into `laurentMarks fNum a k = laurentMarks gNum b l`.
  have hmarks_laur :
      laurentMarks (fNum.map (algebraMap ℝ ℂ)) a k =
      laurentMarks (gNum.map (algebraMap ℝ ℂ)) b l := by
    have hneC : (r2 : ℂ) - (r1 : ℂ) ≠ 0 := by
      have : (r2 : ℂ) - (r1 : ℂ) = ((r2 - r1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this]; exact_mod_cast hne
    have hchar : ∀ (r : RatFunc ℚ) (m N : ℕ), IsNonconst r →
        r.denom = q0 ^ m → 1 ≤ m → r.num.natDegree ≤ 2 * m →
        (mobiusTwoPoleNum (r.num.map (algebraMap ℚ ℝ)) r1 r2 (2 * m)).natDegree = 2 * m →
        (mobiusTwoPoleNum (r.num.map (algebraMap ℚ ℝ)) r1 r2 (2 * m)).coeff 0 ≠ 0 →
        ∀ w : ℂ,
          w ∈ laurentMarks ((mobiusTwoPoleNum (r.num.map (algebraMap ℚ ℝ)) r1 r2 (2 * m)).map (algebraMap ℝ ℂ)) m N ↔
            w ≠ 0 ∧ (if w = 1 then none else some (((r2 : ℂ) * w - (r1 : ℂ)) / (w - 1))) ∈ marksP1 r N := by
      intro r m N hr hrd hm hle hdegM hc0 w
      have hdegMC : ((mobiusTwoPoleNum (r.num.map (algebraMap ℚ ℝ)) r1 r2 (2 * m)).map (algebraMap ℝ ℂ)).natDegree = 2 * m := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hdegM]
      rw [mem_laurentMarks_iff hm hdegMC]
      have hmap_eq : (mobiusTwoPoleNum (r.num.map (algebraMap ℚ ℝ)) r1 r2 (2 * m)).map (algebraMap ℝ ℂ) =
          mobiusTwoPoleNum (r.num.map (algebraMap ℚ ℂ)) (r1 : ℂ) (r2 : ℂ) (2 * m) := by
        rw [mobiusTwoPoleNum_map, Polynomial.map_map]; congr 1
      have hleC : (r.num.map (algebraMap ℚ ℂ)).natDegree ≤ 2 * m := by
        rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
      have hden_deg : r.denom.natDegree = 2 * m := by
        rw [hrd, Polynomial.natDegree_pow, hq0_deg]; ring
      by_cases hw0 : w = 0
      · subst hw0
        simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_exists, not_and]
        intro i _
        rw [zero_pow (by omega : m ≠ 0), mul_zero, sub_zero,
          ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
        exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap ℝ ℂ).injective
          (mem_nonZeroDivisors_of_ne_zero hc0)
      · simp only [ne_eq, hw0, not_false_eq_true, true_and]
        by_cases hw1 : w = 1
        · subst hw1
          simp only [ite_true, mem_marksP1_none_iff, hasInfMark, hden_deg, hle, true_and,
            one_pow, mul_one, hmap_eq, mobiusTwoPoleNum_eval_one _ hneC, Polynomial.coeff_map]
          constructor
          · rintro ⟨i, hi, h0⟩
            refine ⟨i, hi, (algebraMap ℚ ℂ).injective ?_⟩
            simpa using sub_eq_zero.mp h0
          · rintro ⟨i, hi, h0⟩
            exact ⟨i, hi, by rw [h0]; simp⟩
        · simp only [hw1, ↓reduceIte, mem_marksP1_some_iff hr]
          let u : ℂ := ((r2 : ℂ) * w - (r1 : ℂ)) / (w - 1)
          have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
          have hu_sub1 : u - (r1 : ℂ) = ((r2 : ℂ) - (r1 : ℂ)) * w / (w - 1) := by
            dsimp only [u]; field_simp [hw1']; ring
          have hu_sub2 : u - (r2 : ℂ) = ((r2 : ℂ) - (r1 : ℂ)) / (w - 1) := by
            dsimp only [u]; field_simp [hw1']; ring
          have hu_ne2 : u ≠ (r2 : ℂ) := by
            intro h; apply div_ne_zero hneC hw1'; rw [← hu_sub2, h, sub_self]
          have hw_eq : (u - (r1 : ℂ)) / (u - (r2 : ℂ)) = w := by
            rw [hu_sub1, hu_sub2]; field_simp [hneC, hw1']
          have hnum_ev : (mobiusTwoPoleNum (r.num.map (algebraMap ℚ ℂ)) (r1 : ℂ) (r2 : ℂ) (2 * m)).eval w =
              (r.num.map (algebraMap ℚ ℂ)).eval u / (u - (r2 : ℂ)) ^ (2 * m) := by
            rw [← hw_eq]
            exact mobiusTwoPoleNum_eval (r.num.map (algebraMap ℚ ℂ)) hleC hneC hu_ne2
          have hden_ev : (r.denom.map (algebraMap ℚ ℂ)).eval u =
              w ^ m * (u - (r2 : ℂ)) ^ (2 * m) := by
            rw [hrd, Polynomial.map_pow, hq0C, Polynomial.eval_pow, Polynomial.eval_mul,
              Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
              Polynomial.eval_C]
            have h1 : u - (r1 : ℂ) = w * (u - (r2 : ℂ)) := by
              rw [← hw_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hu_ne2)]
            rw [h1, mul_assoc, ← sq, mul_pow, ← pow_mul, mul_comm 2 m]
          have hu2_pow : (u - (r2 : ℂ)) ^ (2 * m) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hu_ne2)
          rw [hmap_eq, hnum_ev, hden_ev]
          refine exists_congr fun i => and_congr_right fun _ => ?_
          constructor
          · intro h
            have h1 := congrArg (fun x : ℂ => x * (u - (r2 : ℂ)) ^ (2 * m)) h
            rw [zero_mul, sub_mul, div_mul_cancel₀ _ hu2_pow] at h1
            linear_combination h1
          · intro h
            have h1 : (r.num.map (algebraMap ℚ ℂ)).eval u = (i : ℂ) * (w ^ m * (u - (r2 : ℂ)) ^ (2 * m)) :=
              sub_eq_zero.mp h
            rw [h1]
            have : (i : ℂ) * (w ^ m * (u - (r2 : ℂ)) ^ (2 * m)) / (u - (r2 : ℂ)) ^ (2 * m) =
                (i : ℂ) * w ^ m := by
              field_simp [hu2_pow]
            rw [this, sub_self]
    ext w
    rw [hchar d.x_u a k d.hx_nc hx_den ha_pos hx_le hf_deg hf_const w,
      hchar d.y_u b l d.hy_nc hy_den hb_pos hy_le hg_deg hg_const w, hmarks_eq_P1]
  -- Evaluate along `z r = (u r - r1) / (u r - r2) ∈ ℝˣ`.
  let z : ℕ → ℝ := fun r => ((d.u r : ℝ) - r1) / ((d.u r : ℝ) - r2)
  have hz_ne : ∀ r : ℕ, z r ≠ 0 := fun r =>
    div_ne_zero (sub_ne_zero.mpr (hrat_ne (d.u r)).1) (sub_ne_zero.mpr (hrat_ne (d.u r)).2)
  have heval_laur : ∀ (r : RatFunc ℚ) (m : ℕ), r.denom = q0 ^ m → r.num.natDegree ≤ 2 * m →
      ∀ i : ℕ,
        laurentEval (mobiusTwoPoleNum (r.num.map (algebraMap ℚ ℝ)) r1 r2 (2 * m)) m (z i) =
          ((ratFuncEvalQ r (d.u i) : ℚ) : ℝ) := by
    intro r m hrd hle i
    unfold laurentEval ratFuncEvalQ
    have hleR : (r.num.map (algebraMap ℚ ℝ)).natDegree ≤ 2 * m := by
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    rw [mobiusTwoPoleNum_eval _ hleR hne (hrat_ne (d.u i)).2, Rat.cast_div]
    have hnumR : (r.num.map (algebraMap ℚ ℝ)).eval (d.u i : ℝ) = ((r.num.eval (d.u i) : ℚ) : ℝ) :=
      eval_map_of_ringHom (algebraMap ℚ ℝ) r.num (d.u i)
    have hdenR : ((r.denom.eval (d.u i) : ℚ) : ℝ) =
        (((d.u i : ℝ) - r1) * ((d.u i : ℝ) - r2)) ^ m := by
      have h1 : ((r.denom.eval (d.u i) : ℚ) : ℝ) = (r.denom.map (algebraMap ℚ ℝ)).eval (d.u i : ℝ) :=
        (eval_map_of_ringHom (algebraMap ℚ ℝ) r.denom (d.u i)).symm
      rw [h1, hrd, Polynomial.map_pow, hq0R]
      simp
    rw [hnumR, hdenR]
    dsimp only [z]
    rw [div_pow, mul_pow, two_mul, pow_add]
    have h1 : (d.u i : ℝ) - r1 ≠ 0 := sub_ne_zero.mpr (hrat_ne (d.u i)).1
    have h2 : (d.u i : ℝ) - r2 ≠ 0 := sub_ne_zero.mpr (hrat_ne (d.u i)).2
    field_simp [h1, h2]
  exact twoPoles_orient ha_pos hb_pos fNum gNum hf_deg hg_deg hf_const hg_const hbirat hmarks_laur
    z hz_ne
    (fun r => by
      obtain ⟨x, y, hord, hS, hx, hy⟩ := d.u_vals r
      refine ⟨x, y, hord, hS, ?_, ?_⟩
      · rw [heval_laur d.x_u a hx_den hx_le r, hx]; exact_mod_cast rfl
      · rw [heval_laur d.y_u b hy_den hy_le r, hy]; exact_mod_cast rfl)
    (fun M => by
      obtain ⟨N0, hN0⟩ := exists_nat_gt M
      obtain ⟨N, hN⟩ := d.u_x_tendsto (N0 : ℚ)
      refine ⟨N, fun r hr => ?_⟩
      rw [heval_laur d.x_u a hx_den hx_le r]
      have hltQ := hN r hr
      have hltR : ((N0 : ℚ) : ℝ) < ((ratFuncEvalQ d.x_u (d.u r) : ℚ) : ℝ) := by exact_mod_cast hltQ
      simp only [Rat.cast_natCast] at hltR
      linarith)

/-! ### Section 7: Master Pole-Case Classification Theorem -/

/-- Pure algebraic half of Proposition 2.1: any `RationalParamData k l dir S` produces a
normalized `GeomConfig k l dir S` (either `OnePoleConfig` over `ℚ[z]` or `TwoPolesConfig` over
`ℝ[z, z⁻¹]`). -/
theorem geomConfig_of_rationalParamData {k l : ℕ} {dir : OrderDir} {S : Set (ℕ × ℕ)}
    (d : RationalParamData k l dir S) :
    Nonempty (GeomConfig k l dir S) := by
  set P : Finset (Option ℂ) := polesP1 d.x_u ∪ polesP1 d.y_u
  have hP_pos : 1 ≤ P.card := by
    obtain ⟨p, hp⟩ := polesP1_nonempty d.hx_nc
    exact Finset.card_pos.mpr ⟨p, Finset.mem_union_left _ hp⟩
  have hP_le : P.card ≤ 2 := by
    calc P.card ≤ (boundaryP1 d.x_u d.y_u k l).card :=
          Finset.card_le_card Finset.subset_union_left
      _ ≤ 2 := d.hD0
  have hcard_cases : P.card = 1 ∨ P.card = 2 := by omega
  rcases hcard_cases with h1 | h2
  · -- Case 1: single geometric pole.
    obtain ⟨p0, hp0⟩ := Finset.card_eq_one.mp h1
    cases p0 with
    | none =>
      obtain ⟨cfg⟩ := onePole_of_inf_pole d hp0
      exact ⟨GeomConfig.onePole cfg⟩
    | some α =>
      obtain ⟨cfg⟩ := onePole_of_finite_pole d hp0
      exact ⟨GeomConfig.onePole cfg⟩
  · -- Case 2: two distinct geometric poles.
    obtain ⟨p1, p2, hp_ne, hp_eq⟩ := Finset.card_eq_two.mp h2
    -- Split on whether one of `p1, p2` is `none`.
    cases p1 with
    | none =>
      cases p2 with
      | none => exact absurd rfl hp_ne
      | some α =>
        -- `P = {none, some α}`; `D_poly = x_u.denom * y_u.denom` has sole complex root `α`.
        have hD_roots : ((d.x_u.denom * d.y_u.denom).map (algebraMap ℚ ℂ)).roots.toFinset = {α} := by
          rw [← finitePoles_union_eq_roots_mul]
          ext β
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro hβ
            have hmem : some β ∈ P := by
              rcases hβ with hx | hy
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem some hx))
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem some hy))
            rw [hp_eq] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Option.some.injEq,
              false_or] at hmem
            exact hmem
          · rintro rfl
            have hmem : some β ∈ P := by rw [hp_eq]; simp
            rcases Finset.mem_union.mp hmem with hx | hy
            · left; rw [mem_finitePoles_iff]; exact mem_polesP1_some_iff.mp hx
            · right; rw [mem_finitePoles_iff]; exact mem_polesP1_some_iff.mp hy
        have hD_mon : (d.x_u.denom * d.y_u.denom).Monic := d.x_u.monic_denom.mul d.y_u.monic_denom
        have hD_pos : 1 ≤ (d.x_u.denom * d.y_u.denom).natDegree := by
          by_contra h0
          have h1 : d.x_u.denom * d.y_u.denom = 1 :=
            Polynomial.eq_one_of_monic_natDegree_zero hD_mon (by omega)
          have := hD_roots
          rw [h1] at this
          simp at this
        obtain ⟨a0, hα_eq, _⟩ :=
          eq_X_sub_C_pow_of_monic_roots_subset_singleton hD_mon hD_pos (by rw [hD_roots])
        exact False.elim (contradiction_of_two_rat_poles_inf_finite d (hα_eq ▸ hp_eq))
    | some α =>
      cases p2 with
      | none =>
        have hp_swap : P = {none, some α} := by
          rw [hp_eq, Finset.pair_comm]
        have hD_roots : ((d.x_u.denom * d.y_u.denom).map (algebraMap ℚ ℂ)).roots.toFinset = {α} := by
          rw [← finitePoles_union_eq_roots_mul]
          ext β
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro hβ
            have hmem : some β ∈ P := by
              rcases hβ with hx | hy
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem some hx))
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem some hy))
            rw [hp_swap] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Option.some.injEq,
              false_or] at hmem
            exact hmem
          · rintro rfl
            have hmem : some β ∈ P := by rw [hp_swap]; simp
            rcases Finset.mem_union.mp hmem with hx | hy
            · left; rw [mem_finitePoles_iff]; exact mem_polesP1_some_iff.mp hx
            · right; rw [mem_finitePoles_iff]; exact mem_polesP1_some_iff.mp hy
        have hD_mon : (d.x_u.denom * d.y_u.denom).Monic := d.x_u.monic_denom.mul d.y_u.monic_denom
        have hD_pos : 1 ≤ (d.x_u.denom * d.y_u.denom).natDegree := by
          by_contra h0
          have h1 : d.x_u.denom * d.y_u.denom = 1 :=
            Polynomial.eq_one_of_monic_natDegree_zero hD_mon (by omega)
          have := hD_roots
          rw [h1] at this
          simp at this
        obtain ⟨a0, hα_eq, _⟩ :=
          eq_X_sub_C_pow_of_monic_roots_subset_singleton hD_mon hD_pos (by rw [hD_roots])
        exact False.elim (contradiction_of_two_rat_poles_inf_finite d (hα_eq ▸ hp_swap))
      | some β =>
        -- Both poles are finite: `P = {some α, some β}` with `α ≠ β`.
        have hαβ : α ≠ β := fun h => hp_ne (congrArg some h)
        have hD_roots : ((d.x_u.denom * d.y_u.denom).map (algebraMap ℚ ℂ)).roots.toFinset = {α, β} := by
          rw [← finitePoles_union_eq_roots_mul]
          ext γ
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hγ
            have hmem : some γ ∈ P := by
              rcases hγ with hx | hy
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem some hx))
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem some hy))
            rw [hp_eq] at hmem
            simpa using hmem
          · intro hγ
            have hmem : some γ ∈ P := by rw [hp_eq]; simpa using hγ
            rcases Finset.mem_union.mp hmem with hx | hy
            · left; rw [mem_finitePoles_iff]; exact mem_polesP1_some_iff.mp hx
            · right; rw [mem_finitePoles_iff]; exact mem_polesP1_some_iff.mp hy
        have hD_mon : (d.x_u.denom * d.y_u.denom).Monic := d.x_u.monic_denom.mul d.y_u.monic_denom
        rcases monic_two_roots_dichotomy hD_mon hαβ hD_roots with
          ⟨a0, b0, hα_eq, hβ_eq⟩ | ⟨q0, hq0_mon, hq0_deg, hq0_irr, hq0_roots, hq0_pow⟩
        · have hab : a0 ≠ b0 := fun h => hαβ (by rw [hα_eq, hβ_eq, h])
          exact False.elim (contradiction_of_two_rat_poles_both_finite d hab
            (by change P = _; rw [hp_eq, hα_eq, hβ_eq]))
        · -- `x_u.denom = q0^a`, `y_u.denom = q0^b`.
          have hx_sub : (d.x_u.denom.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {α, β} := by
            intro γ hγ
            have hmem : some γ ∈ P :=
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem some hγ))
            rw [hp_eq] at hmem; simpa using hmem
          have hy_sub : (d.y_u.denom.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {α, β} := by
            intro γ hγ
            have hmem : some γ ∈ P :=
              Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem some hγ))
            rw [hp_eq] at hmem; simpa using hmem
          obtain ⟨a, hxa⟩ := hq0_pow d.x_u.denom d.x_u.monic_denom hx_sub
          obtain ⟨b, hyb⟩ := hq0_pow d.y_u.denom d.y_u.monic_denom hy_sub
          have hno_inf : none ∉ P := by rw [hp_eq]; simp
          have hx_le : d.x_u.num.natDegree ≤ 2 * a := by
            have h := mt (Finset.mem_union_left (polesP1 d.y_u)) hno_inf
            rw [mem_polesP1_none_iff] at h; unfold hasInfPole at h
            have hd : d.x_u.denom.natDegree = 2 * a := by
              rw [hxa, Polynomial.natDegree_pow, hq0_deg]; ring
            omega
          -- Split on sign of the discriminant `Δ = c1^2 - 4 c0` (nonzero since `q0` is irreducible).
          rcases lt_trichotomy ((q0.coeff 1) ^ 2 - 4 * q0.coeff 0) 0 with hΔ_neg | hΔ_zero | hΔ_pos
          · exact False.elim (contradiction_of_nonreal_quadratic_poles d hq0_mon hq0_deg hxa hx_le hΔ_neg)
          · -- `Δ = 0` contradicts irreducibility of `q0`: `q0 = (X + c1 / 2)^2`.
            exfalso
            have hq0_sq : q0 = (Polynomial.X + Polynomial.C (q0.coeff 1 / 2)) ^ 2 := by
              have hq0_eq : q0 = Polynomial.X ^ 2 + Polynomial.C (q0.coeff 1) * Polynomial.X +
                  Polynomial.C (q0.coeff 0) := by
                ext n
                match n with
                | 0 => simp
                | 1 => simp
                | 2 =>
                  have hlc : q0.coeff 2 = 1 := by rw [← hq0_deg]; exact hq0_mon.coeff_natDegree
                  simp [hlc]
                | n + 3 =>
                  have h0 : q0.coeff (n + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                  simp [h0]
              have hc0 : q0.coeff 0 = (q0.coeff 1 / 2) ^ 2 := by linarith
              have hc1 : q0.coeff 1 = 2 * (q0.coeff 1 / 2) := by ring
              conv_lhs => rw [hq0_eq, hc0, hc1]
              simp only [map_pow, map_mul, map_ofNat]
              ring
            have hunit := hq0_irr.isUnit_or_isUnit (by rw [hq0_sq, sq] : q0 = _ * _)
            rcases hunit with hu | hu <;>
              (have := Polynomial.natDegree_eq_zero_of_isUnit hu;
               rw [Polynomial.natDegree_X_add_C] at this; omega)
          · obtain ⟨cfg⟩ := twoPoles_of_real_quadratic_poles d hq0_mon hq0_deg hq0_irr hp_eq
              hq0_roots hxa hyb hΔ_pos
            exact ⟨GeomConfig.twoPoles cfg⟩

end Arithmetic
end Erdos931
