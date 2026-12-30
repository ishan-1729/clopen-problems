import Erdos931.Geom.Config
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Purely Algebraic Riemann–Hurwitz, Simple-Branch Count, and Slope Interval (2.2)

Proves the marked-preimage cardinality bounds, simple-branch lower bound, forward slope
interval (2.2), and reverse-order collapse (`k = l + 1, m = n, N = l * m`) purely algebraically
via `Polynomial.roots`, `Polynomial.rootMultiplicity`, and `Polynomial.derivative` over `ℂ`
(zero scheme theory or Riemann surfaces required).
-/

namespace Erdos931

open Polynomial

section RootCounting

/-- General multiset-to-finset cardinality identity: `p.roots.card - p.roots.toFinset.card`
equals the sum of `(rootMultiplicity z p - 1)` over all distinct roots `z`. -/
theorem sum_rootMultiplicity_sub_one (p : Polynomial ℂ) :
    ∑ z ∈ p.roots.toFinset, (p.rootMultiplicity z - 1) + p.roots.toFinset.card = p.roots.card := by
  classical
  have hsum : ∑ z ∈ p.roots.toFinset, p.rootMultiplicity z = p.roots.card := by
    conv_rhs => rw [← Multiset.toFinset_sum_count_eq p.roots]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact (Polynomial.count_roots p).symm
  rw [← hsum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hpos : 1 ≤ p.rootMultiplicity z := by
    rw [← Polynomial.count_roots]
    exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz))
  omega

/-- Over `ℂ`, every polynomial `p` has `p.roots.card = p.natDegree`. -/
theorem complex_roots_card_eq_natDegree (p : Polynomial ℂ) :
    p.roots.card = p.natDegree :=
  (IsAlgClosed.splits p).natDegree_eq_card_roots.symm

/-- If `d` is a polynomial with `p.rootMultiplicity z - 1 ≤ d.rootMultiplicity z`
for every root `z` of `p`, then `p.roots.card ≤ p.roots.toFinset.card + d.natDegree`. -/
theorem roots_card_le_toFinset_add_natDegree {p d : Polynomial ℂ}
    (hram : ∀ z ∈ p.roots.toFinset, p.rootMultiplicity z - 1 ≤ d.rootMultiplicity z) :
    p.roots.card ≤ p.roots.toFinset.card + d.natDegree := by
  have h1 := sum_rootMultiplicity_sub_one p
  have h2 : ∑ z ∈ p.roots.toFinset, (p.rootMultiplicity z - 1) ≤
      ∑ z ∈ p.roots.toFinset, d.rootMultiplicity z :=
    Finset.sum_le_sum hram
  have h3 : ∑ z ∈ p.roots.toFinset, d.rootMultiplicity z ≤ d.roots.card := by
    have hsplit : ∑ z ∈ p.roots.toFinset, d.rootMultiplicity z =
        ∑ z ∈ p.roots.toFinset, Multiset.count z d.roots :=
      Finset.sum_congr rfl fun z _ => (Polynomial.count_roots d).symm
    rw [hsplit]
    calc ∑ z ∈ p.roots.toFinset, Multiset.count z d.roots
        ≤ ∑ z ∈ (p.roots.toFinset ∪ d.roots.toFinset), Multiset.count z d.roots :=
          Finset.sum_le_sum_of_subset Finset.subset_union_left
      _ = ∑ z ∈ d.roots.toFinset, Multiset.count z d.roots := by
          symm
          refine Finset.sum_subset Finset.subset_union_right fun z _ hz => ?_
          exact Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hz)
      _ = d.roots.card := Multiset.toFinset_sum_count_eq d.roots
  have h4 : d.roots.card ≤ d.natDegree := Polynomial.card_roots' d
  omega

/-- General algebraic multiplicity-derivative bound: for `p : Polynomial ℂ` and any `z`,
`p.rootMultiplicity z - 1 ≤ (derivative p).rootMultiplicity z`. -/
theorem rootMultiplicity_sub_one_le_derivative (p : Polynomial ℂ) (z : ℂ) :
    p.rootMultiplicity z - 1 ≤ (Polynomial.derivative p).rootMultiplicity z := by
  rcases eq_or_ne (Polynomial.derivative p) 0 with hd0 | hd0
  · -- If `derivative p = 0` over `ℂ` (`CharZero`), `p` is constant, so `rootMultiplicity ≤ 0` or `p = 0`
    have hdeg0 : p.natDegree = 0 := by
      by_contra hpos
      have h1 : 1 ≤ p.natDegree := Nat.pos_of_ne_zero hpos
      have hlc : (Polynomial.derivative p).coeff (p.natDegree - 1) ≠ 0 := by
        rw [Polynomial.coeff_derivative]
        have hidx : p.natDegree - 1 + 1 = p.natDegree := by omega
        rw [hidx, Polynomial.coeff_natDegree]
        have hp0 : p ≠ 0 := by
          intro h; rw [h, Polynomial.natDegree_zero] at hpos; exact hpos rfl
        have hlc0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
        have hcast : ((p.natDegree - 1 : ℕ) : ℂ) + 1 ≠ 0 := by norm_cast
        exact mul_ne_zero hlc0 hcast
      rw [hd0, Polynomial.coeff_zero] at hlc
      exact hlc rfl
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · have hle : p.rootMultiplicity z ≤ p.natDegree := by
        calc p.rootMultiplicity z = Multiset.count z p.roots := (Polynomial.count_roots p).symm
          _ ≤ p.roots.card := Multiset.count_le_card z p.roots
          _ ≤ p.natDegree := Polynomial.card_roots' p
      omega
  · -- For nonzero `derivative p`, use divisibility `(X - C z)^(r - 1) ∣ derivative p`
    set r := p.rootMultiplicity z
    rcases eq_or_ne r 0 with hr0 | hr0
    · simp [hr0]
    · have hdvd : (Polynomial.X - Polynomial.C z) ^ r ∣ p := Polynomial.pow_rootMultiplicity_dvd p z
      obtain ⟨q, hq⟩ := hdvd
      have hdvd' : (Polynomial.X - Polynomial.C z) ^ (r - 1) ∣ Polynomial.derivative p := by
        rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
        have hlin : Polynomial.derivative (Polynomial.X - Polynomial.C z) = 1 := by simp
        rw [hlin, mul_one]
        have h1 : (Polynomial.X - Polynomial.C z) ^ (r - 1) ∣
            (r : Polynomial ℂ) * (Polynomial.X - Polynomial.C z) ^ (r - 1) * q :=
          dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        have h2 : (Polynomial.X - Polynomial.C z) ^ (r - 1) ∣
            (Polynomial.X - Polynomial.C z) ^ r * Polynomial.derivative q := by
          apply dvd_mul_of_dvd_left
          exact pow_dvd_pow _ (Nat.sub_le r 1)
        exact dvd_add h1 h2
      exact (Polynomial.le_rootMultiplicity_iff hd0).mpr hdvd'

/-! ### Polynomial Case (`OnePole`) -/

/-- `(gridPoly ℂ k).comp p` is the product `∏ i ∈ Finset.range k, (p - C i)`. -/
theorem gridPoly_comp_eq (p : Polynomial ℂ) (k : ℕ) :
    (gridPoly ℂ k).comp p = ∏ i ∈ Finset.range k, (p - Polynomial.C (i : ℂ)) := by
  unfold gridPoly
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Polynomial.sub_comp, Polynomial.X_comp]

theorem gridPoly_comp_ne_zero {p : Polynomial ℂ} (hp : 1 ≤ p.natDegree) (k : ℕ) :
    (gridPoly ℂ k).comp p ≠ 0 := by
  rw [gridPoly_comp_eq]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  intro h0
  have hdeg : (p - Polynomial.C (i : ℂ)).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_sub_C]
  rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

theorem gridPoly_comp_natDegree {p : Polynomial ℂ} (hp : 1 ≤ p.natDegree) (k : ℕ) :
    ((gridPoly ℂ k).comp p).natDegree = k * p.natDegree := by
  rw [gridPoly_comp_eq]
  have hne : ∀ i ∈ Finset.range k, p - Polynomial.C (i : ℂ) ≠ 0 := by
    intro i _ h0
    have hdeg : (p - Polynomial.C (i : ℂ)).natDegree = p.natDegree := Polynomial.natDegree_sub_C
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  rw [Polynomial.natDegree_prod _ _ hne]
  simp only [Polynomial.natDegree_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- At every root `z` of `(gridPoly ℂ k).comp p`, its multiplicity equals `(p - C i).rootMultiplicity z`
for the unique `i < k` with `p.eval z = i`, hence `r - 1 ≤ (derivative p).rootMultiplicity z`. -/
theorem poly_mark_ramification {p : Polynomial ℂ} (hp : 1 ≤ p.natDegree) (k : ℕ)
    {z : ℂ} (hz : z ∈ polyMarks p k) :
    ((gridPoly ℂ k).comp p).rootMultiplicity z - 1 ≤ (Polynomial.derivative p).rootMultiplicity z := by
  classical
  have hPne : (gridPoly ℂ k).comp p ≠ 0 := gridPoly_comp_ne_zero hp k
  have hroot : ((gridPoly ℂ k).comp p).eval z = 0 :=
    (Polynomial.mem_roots hPne).mp (Multiset.mem_toFinset.mp hz)
  rw [gridPoly_comp_eq, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨i, hi, hzi⟩ := hroot
  have hzi' : p.eval z = (i : ℂ) := by simpa [Polynomial.eval_sub, sub_eq_zero] using hzi
  -- Factor out `i` from the product; the remaining factors do not vanish at `z`
  have hprod_eq : (gridPoly ℂ k).comp p =
      (p - Polynomial.C (i : ℂ)) *
      ∏ j ∈ (Finset.range k).erase i, (p - Polynomial.C (j : ℂ)) := by
    rw [gridPoly_comp_eq, ← Finset.mul_prod_erase _ _ hi]
  have hrest_eval : (∏ j ∈ (Finset.range k).erase i, (p - Polynomial.C (j : ℂ))).eval z ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hjne : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [Polynomial.eval_sub, Polynomial.eval_C, hzi', sub_ne_zero]
    exact_mod_cast hjne.symm
  have hrest_mult :
      (∏ j ∈ (Finset.range k).erase i, (p - Polynomial.C (j : ℂ))).rootMultiplicity z = 0 :=
    Polynomial.rootMultiplicity_eq_zero hrest_eval
  have hmult_eq :
      ((gridPoly ℂ k).comp p).rootMultiplicity z = (p - Polynomial.C (i : ℂ)).rootMultiplicity z := by
    rw [hprod_eq, Polynomial.rootMultiplicity_mul (by rwa [← hprod_eq]), hrest_mult, add_zero]
  rw [hmult_eq]
  have hderiv : Polynomial.derivative (p - Polynomial.C (i : ℂ)) = Polynomial.derivative p := by
    simp
  rw [← hderiv]
  exact rootMultiplicity_sub_one_le_derivative (p - Polynomial.C (i : ℂ)) z

/-- Algebraic Riemann–Hurwitz bound for a polynomial `p : Polynomial ℂ` of degree `m ≥ 1`:
`(k - 1) * m + 1 ≤ (polyMarks p k).card ≤ k * m`. -/
theorem polyMarks_card_bounds {p : Polynomial ℂ} (hp : 1 ≤ p.natDegree) (k : ℕ) (hk : 1 ≤ k) :
    (k - 1) * p.natDegree + 1 ≤ (polyMarks p k).card ∧ (polyMarks p k).card ≤ k * p.natDegree := by
  have hPcard : ((gridPoly ℂ k).comp p).roots.card = k * p.natDegree := by
    rw [complex_roots_card_eq_natDegree, gridPoly_comp_natDegree hp k]
  have hupper : (polyMarks p k).card ≤ k * p.natDegree := by
    unfold polyMarks
    rw [← hPcard]
    exact Multiset.toFinset_card_le _
  have hd_deg : (Polynomial.derivative p).natDegree ≤ p.natDegree - 1 :=
    Polynomial.natDegree_derivative_le p
  have hlower := roots_card_le_toFinset_add_natDegree (fun z hz => poly_mark_ramification hp k hz)
  rw [hPcard] at hlower
  have hkm : (k - 1) * p.natDegree + p.natDegree = k * p.natDegree := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.add_mul]
  exact ⟨by unfold polyMarks; omega, hupper⟩

/-! ### Balanced Laurent Case (`TwoPoles`) -/

/-- Logarithmic derivative numerator `X * num' - a * num` for a balanced Laurent polynomial
`num(z) / z^a`. -/
noncomputable def laurentLogDerivNum (num : Polynomial ℂ) (a : ℕ) : Polynomial ℂ :=
  Polynomial.X * Polynomial.derivative num - Polynomial.C (a : ℂ) * num

theorem laurent_factor_natDegree {num : Polynomial ℂ} {a : ℕ}
    (ha : 1 ≤ a) (hdeg : num.natDegree = 2 * a) (c : ℂ) :
    (num - Polynomial.C c * Polynomial.X ^ a).natDegree = 2 * a := by
  have hlt : (Polynomial.C c * Polynomial.X ^ a).natDegree < num.natDegree := by
    calc (Polynomial.C c * Polynomial.X ^ a).natDegree
        ≤ (Polynomial.C c).natDegree + (Polynomial.X ^ a).natDegree := Polynomial.natDegree_mul_le
      _ = 0 + a := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ < 2 * a := by omega
      _ = num.natDegree := hdeg.symm
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg]

theorem laurent_factor_ne_zero {num : Polynomial ℂ} {a : ℕ}
    (ha : 1 ≤ a) (hdeg : num.natDegree = 2 * a) (c : ℂ) :
    num - Polynomial.C c * Polynomial.X ^ a ≠ 0 := by
  intro h0
  have := laurent_factor_natDegree ha hdeg c
  rw [h0, Polynomial.natDegree_zero] at this
  omega

theorem laurentMarkPoly_ne_zero {num : Polynomial ℂ} {a : ℕ}
    (ha : 1 ≤ a) (hdeg : num.natDegree = 2 * a) (k : ℕ) :
    laurentMarkPoly num a k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => laurent_factor_ne_zero ha hdeg (i : ℂ)

theorem laurentMarkPoly_natDegree {num : Polynomial ℂ} {a : ℕ}
    (ha : 1 ≤ a) (hdeg : num.natDegree = 2 * a) (k : ℕ) :
    (laurentMarkPoly num a k).natDegree = k * (2 * a) := by
  unfold laurentMarkPoly
  rw [Polynomial.natDegree_prod (Finset.range k) (fun i => num - Polynomial.C (i : ℂ) * Polynomial.X ^ a)
    (fun i _ => laurent_factor_ne_zero ha hdeg (i : ℂ))]
  have hcongr : ∀ i ∈ Finset.range k,
      (num - Polynomial.C (i : ℂ) * Polynomial.X ^ a).natDegree = 2 * a :=
    fun i _ => laurent_factor_natDegree ha hdeg (i : ℂ)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Key cancellation identity: `X * (num - c * X^a)' - a * (num - c * X^a) = X * num' - a * num`. -/
theorem laurentLogDerivNum_sub_term (num : Polynomial ℂ) (a : ℕ) (c : ℂ) :
    Polynomial.X * Polynomial.derivative (num - Polynomial.C c * Polynomial.X ^ a) -
      Polynomial.C (a : ℂ) * (num - Polynomial.C c * Polynomial.X ^ a) =
    laurentLogDerivNum num a := by
  unfold laurentLogDerivNum
  rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
    zero_add, Polynomial.derivative_X_pow]
  cases a with
  | zero => simp
  | succ a' =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hpow : Polynomial.X * (Polynomial.C c * ((Polynomial.C (a' : ℂ) + 1) * Polynomial.X ^ a')) =
        (Polynomial.C (a' : ℂ) + 1) * (Polynomial.C c * Polynomial.X ^ (a' + 1)) := by
      rw [pow_succ']
      ring
    have hC : Polynomial.C ((a' : ℂ) + 1) = Polynomial.C (a' : ℂ) + 1 := by simp
    rw [hC, mul_sub, mul_sub]
    linear_combination -hpow

theorem laurentLogDerivNum_ne_zero {num : Polynomial ℂ} {a : ℕ}
    (ha : 1 ≤ a) (hconst : num.coeff 0 ≠ 0) :
    laurentLogDerivNum num a ≠ 0 := by
  intro h0
  have hc := congrArg (fun q => q.coeff 0) h0
  simp only [laurentLogDerivNum, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
    Polynomial.coeff_C_mul, Polynomial.coeff_zero, zero_sub, neg_eq_zero] at hc
  have ha0 : (a : ℂ) ≠ 0 := by norm_cast; omega
  exact mul_ne_zero ha0 hconst hc

theorem laurentLogDerivNum_natDegree_le {num : Polynomial ℂ} {a : ℕ}
    (ha : 1 ≤ a) (hdeg : num.natDegree = 2 * a) :
    (laurentLogDerivNum num a).natDegree ≤ 2 * a := by
  unfold laurentLogDerivNum
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · calc (Polynomial.X * Polynomial.derivative num).natDegree
        ≤ Polynomial.X.natDegree + (Polynomial.derivative num).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + (num.natDegree - 1) := by
          rw [Polynomial.natDegree_X]
          exact Nat.add_le_add_left (Polynomial.natDegree_derivative_le num) 1
      _ ≤ 2 * a := by rw [hdeg]; omega
  · calc (Polynomial.C (a : ℂ) * num).natDegree
        ≤ (Polynomial.C (a : ℂ)).natDegree + num.natDegree := Polynomial.natDegree_mul_le
      _ = 2 * a := by rw [Polynomial.natDegree_C, zero_add, hdeg]

/-- At every mark `z` of a balanced Laurent polynomial, `r - 1 ≤ (laurentLogDerivNum num a).rootMultiplicity z`. -/
theorem laurent_mark_ramification {num : Polynomial ℂ} {a : ℕ}
    (ha : 1 ≤ a) (hdeg : num.natDegree = 2 * a) (hconst : num.coeff 0 ≠ 0)
    (k : ℕ) {z : ℂ} (hz : z ∈ laurentMarks num a k) :
    (laurentMarkPoly num a k).rootMultiplicity z - 1 ≤
      (laurentLogDerivNum num a).rootMultiplicity z := by
  classical
  have hPne := laurentMarkPoly_ne_zero ha hdeg k
  have hroot : (laurentMarkPoly num a k).eval z = 0 :=
    (Polynomial.mem_roots hPne).mp (Multiset.mem_toFinset.mp hz)
  rw [laurentMarkPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨i, hi, hzi⟩ := hroot
  have hz_ne : z ≠ 0 := by
    intro hz0
    subst hz0
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow (by omega : a ≠ 0), mul_zero, sub_zero] at hzi
    rw [Polynomial.coeff_zero_eq_eval_zero] at hconst
    exact hconst hzi
  have hzi' : num.eval z = (i : ℂ) * z ^ a := by
    simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] using hzi
  have hprod_eq : laurentMarkPoly num a k =
      (num - Polynomial.C (i : ℂ) * Polynomial.X ^ a) *
      ∏ j ∈ (Finset.range k).erase i, (num - Polynomial.C (j : ℂ) * Polynomial.X ^ a) := by
    rw [laurentMarkPoly, ← Finset.mul_prod_erase _ _ hi]
  have hrest_eval :
      (∏ j ∈ (Finset.range k).erase i, (num - Polynomial.C (j : ℂ) * Polynomial.X ^ a)).eval z ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hjne : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hzi', ← sub_mul, mul_ne_zero_iff]
    refine ⟨?_, pow_ne_zero a hz_ne⟩
    rw [sub_ne_zero]
    exact_mod_cast hjne.symm
  have hmult_eq : (laurentMarkPoly num a k).rootMultiplicity z =
      (num - Polynomial.C (i : ℂ) * Polynomial.X ^ a).rootMultiplicity z := by
    rw [hprod_eq, Polynomial.rootMultiplicity_mul (by rwa [← hprod_eq]),
      Polynomial.rootMultiplicity_eq_zero hrest_eval, add_zero]
  rw [hmult_eq]
  set f_i := num - Polynomial.C (i : ℂ) * Polynomial.X ^ a
  set r := f_i.rootMultiplicity z
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [hr0]
  · have hdvd_f : (Polynomial.X - Polynomial.C z) ^ (r - 1) ∣ f_i :=
      dvd_trans (pow_dvd_pow _ (Nat.sub_le r 1)) (Polynomial.pow_rootMultiplicity_dvd f_i z)
    have hdvd_df : (Polynomial.X - Polynomial.C z) ^ (r - 1) ∣ Polynomial.derivative f_i := by
      have hrm := rootMultiplicity_sub_one_le_derivative f_i z
      exact dvd_trans (pow_dvd_pow _ hrm) (Polynomial.pow_rootMultiplicity_dvd _ z)
    have hdvd_log : (Polynomial.X - Polynomial.C z) ^ (r - 1) ∣ laurentLogDerivNum num a := by
      rw [← laurentLogDerivNum_sub_term num a (i : ℂ)]
      exact dvd_sub (dvd_mul_of_dvd_right hdvd_df _) (dvd_mul_of_dvd_right hdvd_f _)
    exact (Polynomial.le_rootMultiplicity_iff (laurentLogDerivNum_ne_zero ha hconst)).mpr hdvd_log

/-- Algebraic Riemann–Hurwitz bound for a balanced Laurent polynomial of degree `m = 2 * a`:
`(k - 1) * (2 * a) ≤ (laurentMarks num a k).card ≤ k * (2 * a)`. -/
theorem laurentMarks_card_bounds {num : Polynomial ℂ} {a : ℕ}
    (ha : 1 ≤ a) (hdeg : num.natDegree = 2 * a) (hconst : num.coeff 0 ≠ 0)
    (k : ℕ) (hk : 1 ≤ k) :
    (k - 1) * (2 * a) ≤ (laurentMarks num a k).card ∧
      (laurentMarks num a k).card ≤ k * (2 * a) := by
  have hPcard : (laurentMarkPoly num a k).roots.card = k * (2 * a) := by
    rw [complex_roots_card_eq_natDegree, laurentMarkPoly_natDegree ha hdeg k]
  have hupper : (laurentMarks num a k).card ≤ k * (2 * a) := by
    unfold laurentMarks
    rw [← hPcard]
    exact Multiset.toFinset_card_le _
  have hlower := roots_card_le_toFinset_add_natDegree
    (fun z hz => laurent_mark_ramification ha hdeg hconst k hz)
  rw [hPcard] at hlower
  have hd_le := laurentLogDerivNum_natDegree_le ha hdeg
  have hkm : (k - 1) * (2 * a) + 2 * a = k * (2 * a) := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.add_mul]
  exact ⟨by unfold laurentMarks; omega, hupper⟩

end RootCounting

/-! ### Common Mark Count `N`, Simple-Branch Budget, Slope Interval (2.2), and Reverse Collapse -/

section ConfigBounds

/-- Abstract common-mark count inequalities from `max((k-1)m, (l-1)n) ≤ N ≤ min(km, ln)`. -/
theorem forward_slope_interval {k l m n N : ℕ}
    (hl : 3 ≤ l) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hKm : (k - 1) * m ≤ N) (hLn : (l - 1) * n ≤ N)
    (hkm : N ≤ k * m) (hln : N ≤ l * n) :
    max (1 : ℚ) (((k - 1 : ℕ) : ℚ) / (l : ℚ)) ≤ (n : ℚ) / (m : ℚ) ∧
      (n : ℚ) / (m : ℚ) ≤ (k : ℚ) / ((l - 1 : ℕ) : ℚ) := by
  have hmQ : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlQ : (0 : ℚ) < l := by exact_mod_cast (by omega : 0 < l)
  have hLQ : (0 : ℚ) < ((l - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < l - 1)
  constructor
  · apply max_le
    · rw [one_le_div hmQ]
      exact_mod_cast hmn
    · rw [div_le_div_iff₀ hlQ hmQ]
      have h1 : (k - 1) * m ≤ n * l := by linarith [le_trans hKm hln]
      exact_mod_cast h1
  · rw [div_le_div_iff₀ hmQ hLQ]
    have h2 : (l - 1) * n ≤ k * m := le_trans hLn hkm
    have h2' : n * (l - 1) ≤ k * m := by linarith
    exact_mod_cast h2'

/-- Reverse-order collapse (Proposition 2.3 / `prop:reverse-collapse`):
when `3 ≤ l < k` and `n ≤ m`, the mark count forces `k = l + 1`, `m = n`, and `N = l * m`. -/
theorem reverse_order_collapse {k l m n N : ℕ}
    (hl : 3 ≤ l) (hlk : l < k) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hKm : (k - 1) * m ≤ N) (hln : N ≤ l * n) :
    k = l + 1 ∧ m = n ∧ N = l * m := by
  have hm : 1 ≤ m := le_trans hn hnm
  have h1 : (k - 1) * m ≤ l * m := by
    calc (k - 1) * m ≤ N := hKm
      _ ≤ l * n := hln
      _ ≤ l * m := Nat.mul_le_mul_left l hnm
  have hk_le : k - 1 ≤ l := Nat.le_of_mul_le_mul_right h1 (by omega)
  have hk_eq : k = l + 1 := by omega
  have hlm_le_ln : l * m ≤ l * n := by
    have : (k - 1) * m = l * m := by rw [hk_eq]; simp
    omega
  have hm_le_n : m ≤ n := Nat.le_of_mul_le_mul_left hlm_le_ln (by omega)
  have hmn_eq : m = n := le_antisymm hm_le_n hnm
  have hN_eq : N = l * m := by
    have : (k - 1) * m = l * m := by rw [hk_eq]; simp
    rw [← hmn_eq] at hln
    omega
  exact ⟨hk_eq, hmn_eq, hN_eq⟩

/-- Simple-branch counting inequality: for two polynomials `P, Q` with common-root set
`E = P.roots.toFinset ∩ Q.roots.toFinset`, the number of points in `E` that are simple
roots of both `P` and `Q` satisfies
`3 * E.card ≤ #{z ∈ E | mult_P z = 1 ∧ mult_Q z = 1} + P.roots.card + Q.roots.card`. -/
theorem simple_common_marks_lower_bound (P Q : Polynomial ℂ) :
    3 * (P.roots.toFinset ∩ Q.roots.toFinset).card ≤
      ((P.roots.toFinset ∩ Q.roots.toFinset).filter
        (fun z => P.rootMultiplicity z = 1 ∧ Q.rootMultiplicity z = 1)).card +
      P.roots.card + Q.roots.card := by
  classical
  set E := P.roots.toFinset ∩ Q.roots.toFinset
  have hP := sum_rootMultiplicity_sub_one P
  have hQ := sum_rootMultiplicity_sub_one Q
  have hEP : E ⊆ P.roots.toFinset := Finset.inter_subset_left
  have hEQ : E ⊆ Q.roots.toFinset := Finset.inter_subset_right
  have hbadP : (E.filter (fun z => P.rootMultiplicity z ≠ 1)).card ≤
      P.roots.card - P.roots.toFinset.card := by
    have h1 : (E.filter (fun z => P.rootMultiplicity z ≠ 1)).card ≤
        ∑ z ∈ E, (P.rootMultiplicity z - 1) := by
      rw [Finset.card_eq_sum_ones]
      calc ∑ _z ∈ E.filter (fun z => P.rootMultiplicity z ≠ 1), 1
          ≤ ∑ z ∈ E.filter (fun z => P.rootMultiplicity z ≠ 1), (P.rootMultiplicity z - 1) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hzE : z ∈ E := (Finset.mem_filter.mp hz).1
            have hne1 : P.rootMultiplicity z ≠ 1 := (Finset.mem_filter.mp hz).2
            have hpos : 1 ≤ P.rootMultiplicity z := by
              rw [← Polynomial.count_roots]
              exact Nat.succ_le_of_lt (Multiset.count_pos.mpr
                (Multiset.mem_toFinset.mp (hEP hzE)))
            omega
        _ ≤ ∑ z ∈ E, (P.rootMultiplicity z - 1) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h2 : ∑ z ∈ E, (P.rootMultiplicity z - 1) ≤
        ∑ z ∈ P.roots.toFinset, (P.rootMultiplicity z - 1) :=
      Finset.sum_le_sum_of_subset hEP
    omega
  have hbadQ : (E.filter (fun z => Q.rootMultiplicity z ≠ 1)).card ≤
      Q.roots.card - Q.roots.toFinset.card := by
    have h1 : (E.filter (fun z => Q.rootMultiplicity z ≠ 1)).card ≤
        ∑ z ∈ E, (Q.rootMultiplicity z - 1) := by
      rw [Finset.card_eq_sum_ones]
      calc ∑ _z ∈ E.filter (fun z => Q.rootMultiplicity z ≠ 1), 1
          ≤ ∑ z ∈ E.filter (fun z => Q.rootMultiplicity z ≠ 1), (Q.rootMultiplicity z - 1) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hzE : z ∈ E := (Finset.mem_filter.mp hz).1
            have hne1 : Q.rootMultiplicity z ≠ 1 := (Finset.mem_filter.mp hz).2
            have hpos : 1 ≤ Q.rootMultiplicity z := by
              rw [← Polynomial.count_roots]
              exact Nat.succ_le_of_lt (Multiset.count_pos.mpr
                (Multiset.mem_toFinset.mp (hEQ hzE)))
            omega
        _ ≤ ∑ z ∈ E, (Q.rootMultiplicity z - 1) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h2 : ∑ z ∈ E, (Q.rootMultiplicity z - 1) ≤
        ∑ z ∈ Q.roots.toFinset, (Q.rootMultiplicity z - 1) :=
      Finset.sum_le_sum_of_subset hEQ
    omega
  have hcov : E ⊆
      E.filter (fun z => P.rootMultiplicity z = 1 ∧ Q.rootMultiplicity z = 1) ∪
      (E.filter (fun z => P.rootMultiplicity z ≠ 1) ∪
       E.filter (fun z => Q.rootMultiplicity z ≠ 1)) := by
    intro z hz
    by_cases h1 : P.rootMultiplicity z = 1
    · by_cases h2 : Q.rootMultiplicity z = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h1, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h1⟩))
  have hcard_le : E.card ≤
      (E.filter (fun z => P.rootMultiplicity z = 1 ∧ Q.rootMultiplicity z = 1)).card +
      (E.filter (fun z => P.rootMultiplicity z ≠ 1)).card +
      (E.filter (fun z => Q.rootMultiplicity z ≠ 1)).card := by
    calc E.card
        ≤ (E.filter (fun z => P.rootMultiplicity z = 1 ∧ Q.rootMultiplicity z = 1) ∪
            (E.filter (fun z => P.rootMultiplicity z ≠ 1) ∪
             E.filter (fun z => Q.rootMultiplicity z ≠ 1))).card := Finset.card_le_card hcov
      _ ≤ (E.filter (fun z => P.rootMultiplicity z = 1 ∧ Q.rootMultiplicity z = 1)).card +
          (E.filter (fun z => P.rootMultiplicity z ≠ 1) ∪
           E.filter (fun z => Q.rootMultiplicity z ≠ 1)).card := Finset.card_union_le _ _
      _ ≤ (E.filter (fun z => P.rootMultiplicity z = 1 ∧ Q.rootMultiplicity z = 1)).card +
          ((E.filter (fun z => P.rootMultiplicity z ≠ 1)).card +
           (E.filter (fun z => Q.rootMultiplicity z ≠ 1)).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = _ := by omega
  have hEP_card : E.card ≤ P.roots.toFinset.card := Finset.card_le_card hEP
  have hEQ_card : E.card ≤ Q.roots.toFinset.card := Finset.card_le_card hEQ
  omega

/-- Common mark bounds for `OnePoleConfig`:
`max((k - 1) * m, (l - 1) * n) ≤ N ≤ min(k * m, l * n)`. -/
theorem OnePoleConfig.commonMarks_bounds {k l : ℕ} {dir : OrderDir} {S : Set (ℕ × ℕ)}
    (cfg : OnePoleConfig k l dir S) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    let E := polyMarks (cfg.f.map (algebraMap ℚ ℂ)) k ∩ polyMarks (cfg.g.map (algebraMap ℚ ℂ)) l
    (k - 1) * cfg.f.natDegree ≤ E.card ∧
    (l - 1) * cfg.g.natDegree ≤ E.card ∧
    E.card ≤ k * cfg.f.natDegree ∧
    E.card ≤ l * cfg.g.natDegree := by
  classical
  set fC := cfg.f.map (algebraMap ℚ ℂ)
  set gC := cfg.g.map (algebraMap ℚ ℂ)
  have hf_deg : fC.natDegree = cfg.f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective _
  have hg_deg : gC.natDegree = cfg.g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective _
  have hbf := polyMarks_card_bounds (p := fC) (by rw [hf_deg]; exact cfg.hf_deg) k hk
  have hbg := polyMarks_card_bounds (p := gC) (by rw [hg_deg]; exact cfg.hg_deg) l hl
  rw [hf_deg] at hbf
  rw [hg_deg] at hbg
  set A := polyMarks fC k
  set B := polyMarks gC l
  have hsymm : (symmDiff A B).card ≤ 1 := cfg.mismatch_le_one
  have hA_sub : A \ B ⊆ symmDiff A B := Finset.subset_union_left
  have hB_sub : B \ A ⊆ symmDiff A B := Finset.subset_union_right
  have hA_diff : (A \ B).card ≤ 1 := le_trans (Finset.card_le_card hA_sub) hsymm
  have hB_diff : (B \ A).card ≤ 1 := le_trans (Finset.card_le_card hB_sub) hsymm
  have hA_part : (A ∩ B).card + (A \ B).card = A.card := Finset.card_inter_add_card_sdiff A B
  have hB_part : (B ∩ A).card + (B \ A).card = B.card := Finset.card_inter_add_card_sdiff B A
  rw [Finset.inter_comm] at hB_part
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Common mark bounds for `TwoPolesConfig`:
`max((k - 1) * (2 * a), (l - 1) * (2 * b)) ≤ N ≤ min(k * (2 * a), l * (2 * b))`. -/
theorem TwoPolesConfig.commonMarks_bounds {k l : ℕ} {dir : OrderDir} {S : Set (ℕ × ℕ)}
    (cfg : TwoPolesConfig k l dir S) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    let E := laurentMarks (cfg.fNum.map (algebraMap ℝ ℂ)) cfg.a k
    (k - 1) * (2 * cfg.a) ≤ E.card ∧
    (l - 1) * (2 * cfg.b) ≤ E.card ∧
    E.card ≤ k * (2 * cfg.a) ∧
    E.card ≤ l * (2 * cfg.b) := by
  set fC := cfg.fNum.map (algebraMap ℝ ℂ)
  set gC := cfg.gNum.map (algebraMap ℝ ℂ)
  have hf_deg : fC.natDegree = 2 * cfg.a := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, cfg.hf_deg]
  have hg_deg : gC.natDegree = 2 * cfg.b := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, cfg.hg_deg]
  have hf_c0 : fC.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact fun h => cfg.hf_const ((algebraMap ℝ ℂ).injective (by simpa using h))
  have hg_c0 : gC.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact fun h => cfg.hg_const ((algebraMap ℝ ℂ).injective (by simpa using h))
  have hbf := laurentMarks_card_bounds cfg.ha_pos hf_deg hf_c0 k hk
  have hbg := laurentMarks_card_bounds cfg.hb_pos hg_deg hg_c0 l hl
  have heq : laurentMarks fC cfg.a k = laurentMarks gC cfg.b l := cfg.marks_eq
  rw [← heq] at hbg
  exact ⟨hbf.1, hbg.1, hbf.2, hbg.2⟩

/-- Forward slope interval (2.2) for `OnePoleConfig`. -/
theorem OnePoleConfig.slope_interval {k l : ℕ} {S : Set (ℕ × ℕ)}
    (cfg : OnePoleConfig k l .forward S) (hk : 1 ≤ k) (hl : 3 ≤ l) :
    max (1 : ℚ) (((k - 1 : ℕ) : ℚ) / (l : ℚ)) ≤ (cfg.g.natDegree : ℚ) / (cfg.f.natDegree : ℚ) ∧
      (cfg.g.natDegree : ℚ) / (cfg.f.natDegree : ℚ) ≤ (k : ℚ) / ((l - 1 : ℕ) : ℚ) := by
  have hb := cfg.commonMarks_bounds hk (by omega)
  exact forward_slope_interval hl cfg.hf_deg (cfg.deg_le_of_forward rfl (by omega))
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

/-- Forward slope interval (2.2) for `TwoPolesConfig`. -/
theorem TwoPolesConfig.slope_interval {k l : ℕ} {S : Set (ℕ × ℕ)}
    (cfg : TwoPolesConfig k l .forward S) (hk : 1 ≤ k) (hl : 3 ≤ l) :
    max (1 : ℚ) (((k - 1 : ℕ) : ℚ) / (l : ℚ)) ≤ ((2 * cfg.b : ℕ) : ℚ) / ((2 * cfg.a : ℕ) : ℚ) ∧
      ((2 * cfg.b : ℕ) : ℚ) / ((2 * cfg.a : ℕ) : ℚ) ≤ (k : ℚ) / ((l - 1 : ℕ) : ℚ) := by
  have hb := cfg.commonMarks_bounds hk (by omega)
  have hab := cfg.halfDeg_le_of_forward rfl (by omega)
  exact forward_slope_interval hl (by have := cfg.ha_pos; omega) (by omega)
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

/-- Reverse-order collapse for `OnePoleConfig`: `k = l + 1`, `deg f = deg g`, `N = l * deg f`. -/
theorem OnePoleConfig.reverse_collapse {k l : ℕ} {S : Set (ℕ × ℕ)}
    (cfg : OnePoleConfig k l .reverse S) (hl : 3 ≤ l) (hlk : l < k) :
    k = l + 1 ∧ cfg.f.natDegree = cfg.g.natDegree ∧
    (polyMarks (cfg.f.map (algebraMap ℚ ℂ)) k ∩
     polyMarks (cfg.g.map (algebraMap ℚ ℂ)) l).card = l * cfg.f.natDegree := by
  have hb := cfg.commonMarks_bounds (by omega) (by omega)
  exact reverse_order_collapse hl hlk cfg.hg_deg (cfg.deg_ge_of_reverse rfl (by omega))
    hb.1 hb.2.2.2

/-- Reverse-order collapse for `TwoPolesConfig`: `k = l + 1`, `a = b`, `N = l * (2 * a)`. -/
theorem TwoPolesConfig.reverse_collapse {k l : ℕ} {S : Set (ℕ × ℕ)}
    (cfg : TwoPolesConfig k l .reverse S) (hl : 3 ≤ l) (hlk : l < k) :
    k = l + 1 ∧ cfg.a = cfg.b ∧
    (laurentMarks (cfg.fNum.map (algebraMap ℝ ℂ)) cfg.a k).card = l * (2 * cfg.a) := by
  have hb := cfg.commonMarks_bounds (by omega) (by omega)
  have hba := cfg.halfDeg_ge_of_reverse rfl (by omega)
  have ⟨hk, h2, hN⟩ := reverse_order_collapse hl hlk (by have := cfg.hb_pos; omega) (by omega)
    hb.1 hb.2.2.2
  exact ⟨hk, by omega, hN⟩

end ConfigBounds

end Erdos931
