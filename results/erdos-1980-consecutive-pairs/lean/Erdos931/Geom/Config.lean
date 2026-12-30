import Erdos931.Target
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Geometric Configuration Interface (`GeomConfig`)

Purely algebraic interface between the arithmetic reduction (`Bridge/`, using `openai/math`
EffectiveVojta/TruncatedVojta + Siegel/resolution) and all downstream geometric, differential-jet,
finite-certificate, and reverse-order modules.

Properties of the parametrizations:
- `OnePoleConfig` retains `f, g : Polynomial ℚ` (required by reverse-order `ℓ = 3, 4` leading-ratio
  rationality).
- `TwoPolesConfig` represents balanced real Laurent polynomials `f(z) = fNum(z) / z^a`,
  `g(z) = gNum(z) / z^b` via their numerator polynomials `fNum, gNum : Polynomial ℝ` of exact
  degrees `2a, 2b` with nonzero constant terms (`coeff 0 ≠ 0`), giving direct access to
  `Polynomial.roots`, `derivative`, and `resultant` with zero scheme-theory overhead.
- Unbounded ordered sequences are carried explicitly; leading-sign positivity (`lc > 0` at `+∞`),
  degree ordering (`m ≤ n` forward / `m ≥ n` reverse), and equal-degree leading-ratio bounds are
  proved as consequences rather than redundant axioms.
-/

namespace Erdos931

open Polynomial

/-- Direction of the disjoint block ordering.
- `forward`: Theorem A (`k ≥ l ≥ 3`, longer block first: `x + k ≤ y`, `f = x + K, g = y + L`).
- `reverse`: Theorem B (`k > l ≥ 3`, shorter block first: `y + l ≤ x`, `f = x + K, g = y + L`,
  where `x` is the later longer start and `y` is the earlier shorter start). -/
inductive OrderDir : Type
  | forward
  | reverse
  deriving DecidableEq, Repr

/-- Monic grid polynomial `∏_{i=0}^{k-1} (X - i)` over a commutative ring `R`. -/
noncomputable def gridPoly (R : Type*) [CommRing R] (k : ℕ) : Polynomial R :=
  ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : R))

/-- Marked preimages `f⁻¹({0, ..., k - 1}) ⊆ ℂ` of a polynomial `f : Polynomial ℂ`. -/
noncomputable def polyMarks (p : Polynomial ℂ) (k : ℕ) : Finset ℂ :=
  ((gridPoly ℂ k).comp p).roots.toFinset

/-- Numerator polynomial `∏_{i=0}^{k-1} (num - i * X^a)` cutting out finite marked preimages
of a balanced Laurent polynomial `num(z) / z^a`. -/
noncomputable def laurentMarkPoly (num : Polynomial ℂ) (a k : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range k, (num - Polynomial.C (i : ℂ) * Polynomial.X ^ a)

/-- Marked preimages `f⁻¹({0, ..., k - 1}) ⊆ ℂˣ` of a balanced Laurent polynomial `num(z) / z^a`. -/
noncomputable def laurentMarks (num : Polynomial ℂ) (a k : ℕ) : Finset ℂ :=
  (laurentMarkPoly num a k).roots.toFinset

/-- Embedding a balanced Laurent polynomial `num(z) / z^a` into `RatFunc ℂ`. -/
noncomputable def laurentToRatFunc (num : Polynomial ℂ) (a : ℕ) : RatFunc ℂ :=
  algebraMap (Polynomial ℂ) (RatFunc ℂ) num /
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) ^ a

/-- Real evaluation `num(z) / z^a` of a balanced Laurent polynomial. -/
noncomputable def laurentEval (num : Polynomial ℝ) (a : ℕ) (z : ℝ) : ℝ :=
  num.eval z / z ^ a

/-- Ordering predicate on integer block starts `(x, y)` (where `x` has length `k` and `y` has
length `l`). -/
def OrderedStarts (k l : ℕ) (dir : OrderDir) (x y : ℕ) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧
    match dir with
    | .forward => x + k ≤ y
    | .reverse => y + l ≤ x

/-- One-pole geometric configuration (Proposition 2.1, Case 1):
polynomial maps `f, g ∈ ℚ[z]` generating `ℂ(z)`, with `|f⁻¹(V) △ g⁻¹(H)| ≤ 1`,
and an unbounded rational sequence realizing pairs in `S`. -/
structure OnePoleConfig (k l : ℕ) (dir : OrderDir) (S : Set (ℕ × ℕ)) where
  f : Polynomial ℚ
  g : Polynomial ℚ
  hf_deg : 1 ≤ f.natDegree
  hg_deg : 1 ≤ g.natDegree
  birat :
    IntermediateField.adjoin ℂ
      ({algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.map (algebraMap ℚ ℂ)),
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (g.map (algebraMap ℚ ℂ))} : Set (RatFunc ℂ)) = ⊤
  mismatch_le_one :
    (symmDiff (polyMarks (f.map (algebraMap ℚ ℂ)) k)
              (polyMarks (g.map (algebraMap ℚ ℂ)) l)).card ≤ 1
  seq : ℕ → ℚ
  seq_tendsto : ∀ M : ℚ, ∃ N : ℕ, ∀ r ≥ N, M < seq r
  seq_vals : ∀ r : ℕ, ∃ x y : ℕ,
    OrderedStarts k l dir x y ∧
    (x, y) ∈ S ∧
    f.eval (seq r) = ((x + k - 1 : ℕ) : ℚ) ∧
    g.eval (seq r) = ((y + l - 1 : ℕ) : ℚ)

/-- Two-pole geometric configuration (Proposition 2.1, Case 2):
real balanced Laurent polynomials `f(z) = fNum(z)/z^a`, `g(z) = gNum(z)/z^b` generating `ℂ(z)`,
with exact marked preimage equality `f⁻¹(V) = g⁻¹(H)`, and an unbounded real sequence realizing
pairs in `S`. -/
structure TwoPolesConfig (k l : ℕ) (dir : OrderDir) (S : Set (ℕ × ℕ)) where
  a : ℕ
  b : ℕ
  ha_pos : 1 ≤ a
  hb_pos : 1 ≤ b
  fNum : Polynomial ℝ
  gNum : Polynomial ℝ
  hf_deg : fNum.natDegree = 2 * a
  hg_deg : gNum.natDegree = 2 * b
  hf_const : fNum.coeff 0 ≠ 0
  hg_const : gNum.coeff 0 ≠ 0
  birat :
    IntermediateField.adjoin ℂ
      ({laurentToRatFunc (fNum.map (algebraMap ℝ ℂ)) a,
        laurentToRatFunc (gNum.map (algebraMap ℝ ℂ)) b} : Set (RatFunc ℂ)) = ⊤
  marks_eq :
    laurentMarks (fNum.map (algebraMap ℝ ℂ)) a k =
    laurentMarks (gNum.map (algebraMap ℝ ℂ)) b l
  seq : ℕ → ℝ
  seq_tendsto : ∀ M : ℝ, ∃ N : ℕ, ∀ r ≥ N, M < seq r
  seq_vals : ∀ r : ℕ, ∃ x y : ℕ,
    OrderedStarts k l dir x y ∧
    (x, y) ∈ S ∧
    laurentEval fNum a (seq r) = ((x + k - 1 : ℕ) : ℝ) ∧
    laurentEval gNum b (seq r) = ((y + l - 1 : ℕ) : ℝ)

/-- Unified geometric configuration produced by Proposition 2.1. -/
inductive GeomConfig (k l : ℕ) (dir : OrderDir) (S : Set (ℕ × ℕ)) : Type
  | onePole (cfg : OnePoleConfig k l dir S)
  | twoPoles (cfg : TwoPolesConfig k l dir S)

/-- Arithmetic reduction interface (Proposition 2.1, discharged by `Bridge/` via
`openai/math` EffectiveVojta/TruncatedVojta + Siegel):
any infinite subset `S` of equal-prime-support disjoint pairs `(x, y)` (where `x` is the start
of the length-`k` block and `y` is the start of the length-`l` block, `k ≥ l ≥ 3`) yields a
`GeomConfig k l dir S` realizing infinitely many pairs from `S`. -/
def ArithmeticReduction : Prop :=
  ∀ (k l : ℕ) (dir : OrderDir) (S : Set (ℕ × ℕ)),
    3 ≤ l → l ≤ k →
    (∀ p ∈ S, OrderedStarts k l dir p.1 p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) →
    S.Infinite →
    Nonempty (GeomConfig k l dir S)

/-! ### Elementary asymptotic consequences of the unbounded ordered sequence -/

section Asymptotics

/-- Bound on lower-order terms of a real polynomial for `z ≥ 1`. -/
theorem poly_eval_sub_leading_le (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 ≤ z →
      |p.eval z - p.leadingCoeff * z ^ p.natDegree| ≤ C * z ^ (p.natDegree - 1) := by
  refine ⟨∑ i ∈ Finset.range p.natDegree, |p.coeff i|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro z hz
  have hsum : p.eval z =
      (∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i) +
      p.leadingCoeff * z ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
  rw [hsum, add_sub_cancel_right]
  calc |∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i|
      ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i * z ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * z ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : (0 : ℝ) ≤ z)]
    _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * z ^ (p.natDegree - 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hz (by omega)) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) * z ^ (p.natDegree - 1) := by
        rw [Finset.sum_mul]

/-- A real polynomial with positive leading coefficient is strictly positive for all large `z`. -/
theorem poly_eventually_pos {p : Polynomial ℝ} (hp : 0 < p.leadingCoeff) :
    ∃ M : ℝ, ∀ z : ℝ, M < z → 0 < p.eval z := by
  obtain ⟨C, hC0, hC⟩ := poly_eval_sub_leading_le p
  rcases eq_or_ne p.natDegree 0 with hd0 | hd0
  · refine ⟨1, fun z _ => ?_⟩
    have hpeq : p.eval z = p.leadingCoeff := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      rw [Polynomial.eval_C, Polynomial.leadingCoeff, hd0]
    linarith
  · refine ⟨max 1 (C / p.leadingCoeff + 1), fun z hz => ?_⟩
    have hz1 : 1 < z := lt_of_le_of_lt (le_max_left _ _) hz
    have hz2 : C / p.leadingCoeff + 1 < z := lt_of_le_of_lt (le_max_right _ _) hz
    have hbound := hC z (le_of_lt hz1)
    have hlow : p.leadingCoeff * z ^ p.natDegree - C * z ^ (p.natDegree - 1) ≤ p.eval z := by
      linarith [(abs_le.mp hbound).1]
    have hpow : z ^ p.natDegree = z * z ^ (p.natDegree - 1) := by
      conv_lhs => rw [show p.natDegree = (p.natDegree - 1) + 1 by omega, pow_succ']
    have hzpow_pos : 0 < z ^ (p.natDegree - 1) := pow_pos (by linarith) _
    have hdiff : 0 < p.leadingCoeff * z - C := by
      have hmul := mul_lt_mul_of_pos_left hz2 hp
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hp), mul_one] at hmul
      linarith
    have hprod : 0 < (p.leadingCoeff * z - C) * z ^ (p.natDegree - 1) :=
      mul_pos hdiff hzpow_pos
    rw [hpow] at hlow
    nlinarith

/-- If a nonzero real polynomial is nonnegative at arbitrarily large arguments, its leading
coefficient is strictly positive. -/
theorem poly_leadingCoeff_pos_of_large_nonneg {p : Polynomial ℝ} (hp : p ≠ 0)
    (hnonneg : ∀ M : ℝ, ∃ z : ℝ, M < z ∧ 0 ≤ p.eval z) :
    0 < p.leadingCoeff := by
  have hne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exfalso
    have hneg_pos : 0 < (-p).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg]; linarith
    obtain ⟨M, hM⟩ := poly_eventually_pos hneg_pos
    obtain ⟨z, hzM, hz0⟩ := hnonneg M
    have hlt := hM z hzM
    rw [Polynomial.eval_neg] at hlt
    linarith
  · exact hpos

/-- If `p(z) ≤ q(z)` at arbitrarily large `z` with `0 < lc(p)`, then `deg p ≤ deg q`. -/
theorem poly_natDegree_le_of_large_le {p q : Polynomial ℝ}
    (hp : 0 < p.leadingCoeff)
    (hle : ∀ M : ℝ, ∃ z : ℝ, M < z ∧ p.eval z ≤ q.eval z) :
    p.natDegree ≤ q.natDegree := by
  by_contra hlt
  push Not at hlt
  have hlc : (p - q).leadingCoeff = p.leadingCoeff :=
    Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt)
  have hpos : 0 < (p - q).leadingCoeff := by rw [hlc]; exact hp
  obtain ⟨M, hM⟩ := poly_eventually_pos hpos
  obtain ⟨z, hzM, hzle⟩ := hle M
  have hgt := hM z hzM
  rw [Polynomial.eval_sub] at hgt
  linarith

/-- If `p(z) ≤ q(z)` at arbitrarily large `z` with `deg p = deg q`, then `lc(p) ≤ lc(q)`. -/
theorem poly_leadingCoeff_le_of_large_le {p q : Polynomial ℝ}
    (hdeg : p.natDegree = q.natDegree)
    (hle : ∀ M : ℝ, ∃ z : ℝ, M < z ∧ p.eval z ≤ q.eval z) :
    p.leadingCoeff ≤ q.leadingCoeff := by
  by_contra hlt
  push Not at hlt
  have hsub_ne : p - q ≠ 0 := by
    intro h0
    have heq : p = q := sub_eq_zero.mp h0
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hcoeff : (p - q).coeff p.natDegree = p.leadingCoeff - q.leadingCoeff := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_natDegree, hdeg, Polynomial.coeff_natDegree]
  have hdeg_le : (p - q).natDegree ≤ p.natDegree := by
    calc (p - q).natDegree ≤ max p.natDegree q.natDegree := Polynomial.natDegree_sub_le p q
      _ = p.natDegree := by rw [hdeg, max_self]
  have hdeg_eq : (p - q).natDegree = p.natDegree := by
    apply le_antisymm hdeg_le
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; linarith)
  have hpos : 0 < (p - q).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff]
    linarith
  obtain ⟨M, hM⟩ := poly_eventually_pos hpos
  obtain ⟨z, hzM, hzle⟩ := hle M
  have hgt := hM z hzM
  rw [Polynomial.eval_sub] at hgt
  linarith

namespace OnePoleConfig

variable {k l : ℕ} {dir : OrderDir} {S : Set (ℕ × ℕ)} (cfg : OnePoleConfig k l dir S)

/-- Real polynomial view of `cfg.f`. -/
noncomputable def fR : Polynomial ℝ := cfg.f.map (algebraMap ℚ ℝ)

/-- Real polynomial view of `cfg.g`. -/
noncomputable def gR : Polynomial ℝ := cfg.g.map (algebraMap ℚ ℝ)

theorem fR_natDegree : cfg.fR.natDegree = cfg.f.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective _

theorem gR_natDegree : cfg.gR.natDegree = cfg.g.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective _

theorem fR_leadingCoeff : cfg.fR.leadingCoeff = (cfg.f.leadingCoeff : ℝ) :=
  Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℝ).injective _

theorem gR_leadingCoeff : cfg.gR.leadingCoeff = (cfg.g.leadingCoeff : ℝ) :=
  Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℝ).injective _

theorem f_ne_zero : cfg.f ≠ 0 := by
  intro h; have := cfg.hf_deg; rw [h, Polynomial.natDegree_zero] at this; omega

theorem g_ne_zero : cfg.g ≠ 0 := by
  intro h; have := cfg.hg_deg; rw [h, Polynomial.natDegree_zero] at this; omega

private theorem seq_large_real (M : ℝ) : ∃ r : ℕ, M < (cfg.seq r : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨N, hN⟩ := cfg.seq_tendsto (n : ℚ)
  refine ⟨N, ?_⟩
  have hlt : (n : ℚ) < cfg.seq N := hN N le_rfl
  have hltR : ((n : ℚ) : ℝ) < (cfg.seq N : ℝ) := by exact_mod_cast hlt
  simp only [Rat.cast_natCast] at hltR
  linarith

theorem fR_eval_cast (q : ℚ) : cfg.fR.eval (q : ℝ) = ((cfg.f.eval q : ℚ) : ℝ) := by
  rw [fR, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Polynomial.coeff_map]
  rfl

theorem gR_eval_cast (q : ℚ) : cfg.gR.eval (q : ℝ) = ((cfg.g.eval q : ℚ) : ℝ) := by
  rw [gR, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Polynomial.coeff_map]
  rfl

theorem lc_f_pos : 0 < cfg.f.leadingCoeff := by
  have hR : 0 < cfg.fR.leadingCoeff := by
    apply poly_leadingCoeff_pos_of_large_nonneg
    · intro h0
      have h1 := cfg.fR_natDegree
      rw [h0, Polynomial.natDegree_zero] at h1
      have h2 := cfg.hf_deg
      omega
    · intro M
      obtain ⟨r, hr⟩ := cfg.seq_large_real M
      obtain ⟨x, y, _, _, hf, _⟩ := cfg.seq_vals r
      refine ⟨(cfg.seq r : ℝ), hr, ?_⟩
      rw [cfg.fR_eval_cast, hf]
      positivity
  rw [cfg.fR_leadingCoeff] at hR
  exact_mod_cast hR

theorem lc_g_pos : 0 < cfg.g.leadingCoeff := by
  have hR : 0 < cfg.gR.leadingCoeff := by
    apply poly_leadingCoeff_pos_of_large_nonneg
    · intro h0
      have h1 := cfg.gR_natDegree
      rw [h0, Polynomial.natDegree_zero] at h1
      have h2 := cfg.hg_deg
      omega
    · intro M
      obtain ⟨r, hr⟩ := cfg.seq_large_real M
      obtain ⟨x, y, _, _, _, hg⟩ := cfg.seq_vals r
      refine ⟨(cfg.seq r : ℝ), hr, ?_⟩
      rw [cfg.gR_eval_cast, hg]
      positivity
  rw [cfg.gR_leadingCoeff] at hR
  exact_mod_cast hR

theorem deg_le_of_forward (hdir : dir = .forward) (hl : 1 ≤ l) :
    cfg.f.natDegree ≤ cfg.g.natDegree := by
  subst hdir
  rw [← cfg.fR_natDegree, ← cfg.gR_natDegree]
  apply poly_natDegree_le_of_large_le
  · rw [cfg.fR_leadingCoeff]; exact_mod_cast cfg.lc_f_pos
  · intro M
    obtain ⟨r, hr⟩ := cfg.seq_large_real M
    obtain ⟨x, y, ⟨_, _, hord⟩, _, hf, hg⟩ := cfg.seq_vals r
    refine ⟨(cfg.seq r : ℝ), hr, ?_⟩
    rw [cfg.fR_eval_cast, cfg.gR_eval_cast, hf, hg]
    have hnat : x + k - 1 ≤ y + l - 1 := by omega
    exact_mod_cast hnat

theorem deg_ge_of_reverse (hdir : dir = .reverse) (hk : 1 ≤ k) :
    cfg.g.natDegree ≤ cfg.f.natDegree := by
  subst hdir
  rw [← cfg.fR_natDegree, ← cfg.gR_natDegree]
  apply poly_natDegree_le_of_large_le
  · rw [cfg.gR_leadingCoeff]; exact_mod_cast cfg.lc_g_pos
  · intro M
    obtain ⟨r, hr⟩ := cfg.seq_large_real M
    obtain ⟨x, y, ⟨_, _, hord⟩, _, hf, hg⟩ := cfg.seq_vals r
    refine ⟨(cfg.seq r : ℝ), hr, ?_⟩
    rw [cfg.fR_eval_cast, cfg.gR_eval_cast, hf, hg]
    have hnat : y + l - 1 ≤ x + k - 1 := by omega
    exact_mod_cast hnat

theorem lc_le_of_forward_eq (hdir : dir = .forward) (hl : 1 ≤ l)
    (heq : cfg.f.natDegree = cfg.g.natDegree) :
    cfg.f.leadingCoeff ≤ cfg.g.leadingCoeff := by
  subst hdir
  have hR : cfg.fR.leadingCoeff ≤ cfg.gR.leadingCoeff := by
    apply poly_leadingCoeff_le_of_large_le
    · rw [cfg.fR_natDegree, cfg.gR_natDegree, heq]
    · intro M
      obtain ⟨r, hr⟩ := cfg.seq_large_real M
      obtain ⟨x, y, ⟨_, _, hord⟩, _, hf, hg⟩ := cfg.seq_vals r
      refine ⟨(cfg.seq r : ℝ), hr, ?_⟩
      rw [cfg.fR_eval_cast, cfg.gR_eval_cast, hf, hg]
      have hnat : x + k - 1 ≤ y + l - 1 := by omega
      exact_mod_cast hnat
  rw [cfg.fR_leadingCoeff, cfg.gR_leadingCoeff] at hR
  exact_mod_cast hR

theorem lc_ge_of_reverse_eq (hdir : dir = .reverse) (hk : 1 ≤ k)
    (heq : cfg.f.natDegree = cfg.g.natDegree) :
    cfg.g.leadingCoeff ≤ cfg.f.leadingCoeff := by
  subst hdir
  have hR : cfg.gR.leadingCoeff ≤ cfg.fR.leadingCoeff := by
    apply poly_leadingCoeff_le_of_large_le
    · rw [cfg.gR_natDegree, cfg.fR_natDegree, heq]
    · intro M
      obtain ⟨r, hr⟩ := cfg.seq_large_real M
      obtain ⟨x, y, ⟨_, _, hord⟩, _, hf, hg⟩ := cfg.seq_vals r
      refine ⟨(cfg.seq r : ℝ), hr, ?_⟩
      rw [cfg.fR_eval_cast, cfg.gR_eval_cast, hf, hg]
      have hnat : y + l - 1 ≤ x + k - 1 := by omega
      exact_mod_cast hnat
  rw [cfg.fR_leadingCoeff, cfg.gR_leadingCoeff] at hR
  exact_mod_cast hR

end OnePoleConfig

namespace TwoPolesConfig

variable {k l : ℕ} {dir : OrderDir} {S : Set (ℕ × ℕ)} (cfg : TwoPolesConfig k l dir S)

theorem fNum_ne_zero : cfg.fNum ≠ 0 := by
  intro h; have h1 := cfg.hf_deg; have h2 := cfg.ha_pos; rw [h, Polynomial.natDegree_zero] at h1; omega

theorem gNum_ne_zero : cfg.gNum ≠ 0 := by
  intro h; have h1 := cfg.hg_deg; have h2 := cfg.hb_pos; rw [h, Polynomial.natDegree_zero] at h1; omega

theorem lc_f_pos : 0 < cfg.fNum.leadingCoeff := by
  apply poly_leadingCoeff_pos_of_large_nonneg cfg.fNum_ne_zero
  intro M
  obtain ⟨N, hN⟩ := cfg.seq_tendsto (max M 1)
  obtain ⟨x, y, _, _, hf, _⟩ := cfg.seq_vals N
  have hz : max M 1 < cfg.seq N := hN N le_rfl
  have hzM : M < cfg.seq N := lt_of_le_of_lt (le_max_left _ _) hz
  have hzpos : 0 < cfg.seq N := by linarith [le_max_right M 1]
  refine ⟨cfg.seq N, hzM, ?_⟩
  have h0 : 0 ≤ laurentEval cfg.fNum cfg.a (cfg.seq N) := by rw [hf]; positivity
  rw [laurentEval, div_nonneg_iff] at h0
  have hpow : 0 < (cfg.seq N) ^ cfg.a := pow_pos hzpos _
  rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · linarith

theorem lc_g_pos : 0 < cfg.gNum.leadingCoeff := by
  apply poly_leadingCoeff_pos_of_large_nonneg cfg.gNum_ne_zero
  intro M
  obtain ⟨N, hN⟩ := cfg.seq_tendsto (max M 1)
  obtain ⟨x, y, _, _, _, hg⟩ := cfg.seq_vals N
  have hz : max M 1 < cfg.seq N := hN N le_rfl
  have hzM : M < cfg.seq N := lt_of_le_of_lt (le_max_left _ _) hz
  have hzpos : 0 < cfg.seq N := by linarith [le_max_right M 1]
  refine ⟨cfg.seq N, hzM, ?_⟩
  have h0 : 0 ≤ laurentEval cfg.gNum cfg.b (cfg.seq N) := by rw [hg]; positivity
  rw [laurentEval, div_nonneg_iff] at h0
  have hpow : 0 < (cfg.seq N) ^ cfg.b := pow_pos hzpos _
  rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · linarith

theorem halfDeg_le_of_forward (hdir : dir = .forward) (hl : 1 ≤ l) : cfg.a ≤ cfg.b := by
  subst hdir
  have hp_deg : (cfg.fNum * Polynomial.X ^ cfg.b).natDegree = 2 * cfg.a + cfg.b := by
    rw [Polynomial.natDegree_mul cfg.fNum_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
      cfg.hf_deg, Polynomial.natDegree_X_pow]
  have hq_deg : (cfg.gNum * Polynomial.X ^ cfg.a).natDegree = 2 * cfg.b + cfg.a := by
    rw [Polynomial.natDegree_mul cfg.gNum_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
      cfg.hg_deg, Polynomial.natDegree_X_pow]
  have hp_lc : (cfg.fNum * Polynomial.X ^ cfg.b).leadingCoeff = cfg.fNum.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow, mul_one]
  have hq_lc : (cfg.gNum * Polynomial.X ^ cfg.a).leadingCoeff = cfg.gNum.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow, mul_one]
  have hdeg := poly_natDegree_le_of_large_le (p := cfg.fNum * Polynomial.X ^ cfg.b)
    (q := cfg.gNum * Polynomial.X ^ cfg.a)
    (by rw [hp_lc]; exact cfg.lc_f_pos) ?_
  · rw [hp_deg, hq_deg] at hdeg; omega
  · intro M
    obtain ⟨N, hN⟩ := cfg.seq_tendsto (max M 1)
    obtain ⟨x, y, ⟨_, _, hord⟩, _, hf, hg⟩ := cfg.seq_vals N
    have hz : max M 1 < cfg.seq N := hN N le_rfl
    have hzM : M < cfg.seq N := lt_of_le_of_lt (le_max_left _ _) hz
    have hzpos : 0 < cfg.seq N := by linarith [le_max_right M 1]
    refine ⟨cfg.seq N, hzM, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hle : laurentEval cfg.fNum cfg.a (cfg.seq N) ≤ laurentEval cfg.gNum cfg.b (cfg.seq N) := by
      rw [hf, hg]
      have hnat : x + k - 1 ≤ y + l - 1 := by omega
      exact_mod_cast hnat
    unfold laurentEval at hle
    exact (div_le_div_iff₀ (pow_pos hzpos cfg.a) (pow_pos hzpos cfg.b)).mp hle

theorem halfDeg_ge_of_reverse (hdir : dir = .reverse) (hk : 1 ≤ k) : cfg.b ≤ cfg.a := by
  subst hdir
  have hp_deg : (cfg.gNum * Polynomial.X ^ cfg.a).natDegree = 2 * cfg.b + cfg.a := by
    rw [Polynomial.natDegree_mul cfg.gNum_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
      cfg.hg_deg, Polynomial.natDegree_X_pow]
  have hq_deg : (cfg.fNum * Polynomial.X ^ cfg.b).natDegree = 2 * cfg.a + cfg.b := by
    rw [Polynomial.natDegree_mul cfg.fNum_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
      cfg.hf_deg, Polynomial.natDegree_X_pow]
  have hp_lc : (cfg.gNum * Polynomial.X ^ cfg.a).leadingCoeff = cfg.gNum.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow, mul_one]
  have hq_lc : (cfg.fNum * Polynomial.X ^ cfg.b).leadingCoeff = cfg.fNum.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow, mul_one]
  have hdeg := poly_natDegree_le_of_large_le (p := cfg.gNum * Polynomial.X ^ cfg.a)
    (q := cfg.fNum * Polynomial.X ^ cfg.b)
    (by rw [hp_lc]; exact cfg.lc_g_pos) ?_
  · rw [hp_deg, hq_deg] at hdeg; omega
  · intro M
    obtain ⟨N, hN⟩ := cfg.seq_tendsto (max M 1)
    obtain ⟨x, y, ⟨_, _, hord⟩, _, hf, hg⟩ := cfg.seq_vals N
    have hz : max M 1 < cfg.seq N := hN N le_rfl
    have hzM : M < cfg.seq N := lt_of_le_of_lt (le_max_left _ _) hz
    have hzpos : 0 < cfg.seq N := by linarith [le_max_right M 1]
    refine ⟨cfg.seq N, hzM, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hle : laurentEval cfg.gNum cfg.b (cfg.seq N) ≤ laurentEval cfg.fNum cfg.a (cfg.seq N) := by
      rw [hf, hg]
      have hnat : y + l - 1 ≤ x + k - 1 := by omega
      exact_mod_cast hnat
    unfold laurentEval at hle
    exact (div_le_div_iff₀ (pow_pos hzpos cfg.b) (pow_pos hzpos cfg.a)).mp hle

theorem lc_le_of_forward_eq (hdir : dir = .forward) (hl : 1 ≤ l) (heq : cfg.a = cfg.b) :
    cfg.fNum.leadingCoeff ≤ cfg.gNum.leadingCoeff := by
  subst hdir
  apply poly_leadingCoeff_le_of_large_le (by rw [cfg.hf_deg, cfg.hg_deg, heq])
  intro M
  obtain ⟨N, hN⟩ := cfg.seq_tendsto (max M 1)
  obtain ⟨x, y, ⟨_, _, hord⟩, _, hf, hg⟩ := cfg.seq_vals N
  have hz : max M 1 < cfg.seq N := hN N le_rfl
  have hzM : M < cfg.seq N := lt_of_le_of_lt (le_max_left _ _) hz
  have hzpos : 0 < cfg.seq N := by linarith [le_max_right M 1]
  refine ⟨cfg.seq N, hzM, ?_⟩
  have hle : laurentEval cfg.fNum cfg.a (cfg.seq N) ≤ laurentEval cfg.gNum cfg.b (cfg.seq N) := by
    rw [hf, hg]
    have hnat : x + k - 1 ≤ y + l - 1 := by omega
    exact_mod_cast hnat
  unfold laurentEval at hle
  rw [← heq] at hle
  exact (div_le_div_iff_of_pos_right (pow_pos hzpos cfg.a)).mp hle

theorem lc_ge_of_reverse_eq (hdir : dir = .reverse) (hk : 1 ≤ k) (heq : cfg.a = cfg.b) :
    cfg.gNum.leadingCoeff ≤ cfg.fNum.leadingCoeff := by
  subst hdir
  apply poly_leadingCoeff_le_of_large_le (by rw [cfg.hg_deg, cfg.hf_deg, heq])
  intro M
  obtain ⟨N, hN⟩ := cfg.seq_tendsto (max M 1)
  obtain ⟨x, y, ⟨_, _, hord⟩, _, hf, hg⟩ := cfg.seq_vals N
  have hz : max M 1 < cfg.seq N := hN N le_rfl
  have hzM : M < cfg.seq N := lt_of_le_of_lt (le_max_left _ _) hz
  have hzpos : 0 < cfg.seq N := by linarith [le_max_right M 1]
  refine ⟨cfg.seq N, hzM, ?_⟩
  have hle : laurentEval cfg.gNum cfg.b (cfg.seq N) ≤ laurentEval cfg.fNum cfg.a (cfg.seq N) := by
    rw [hf, hg]
    have hnat : y + l - 1 ≤ x + k - 1 := by omega
    exact_mod_cast hnat
  unfold laurentEval at hle
  rw [← heq] at hle
  exact (div_le_div_iff_of_pos_right (pow_pos hzpos cfg.a)).mp hle

end TwoPolesConfig

end Asymptotics

end Erdos931
