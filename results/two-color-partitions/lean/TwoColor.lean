import Mathlib

/-!
# The sign of the Andrews–El Bachraoui two-color series

Equation (1.2), k = 2. The final theorems are stated directly for the
integer coefficient of the truncated Pochhammer products, for every m > 4.

Portions of this file adapt trureturing (Apache 2.0), commit
4b2290b0087afb4fab2d64a39a920e84e56eafc7. The affected sections are
identified below. See the adjacent LICENSE and README for details.
-/

section BasicPart

/-!
The two-color series in Andrews and El Bachraoui, equation (1.2).
Definitions and geometric series lemma adapted from trureturing,
AndrewsElBachraouiDefs and AndrewsElBachraouiFiveReduction (Apache 2.0).
-/
namespace Andrews
open PowerSeries Finset
noncomputable section

/-- The power series `1 / (1 - q^d)`, written as its coefficient sequence. -/
noncomputable def geom (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun t => if d ∣ t then 1 else 0

/-- The `N`-truncation of `∑ⱼ q^{m(2j+1)} (q^{2j+2}, q^{2j+2k}; q²)_∞ / (q^{2j+1}; q²)_∞²`. -/
noncomputable def cTrunc (k m N : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range (N + 1), X ^ (m * (2 * j + 1)) *
    ∏ i ∈ Finset.range (N + 1),
      ((1 - X ^ (2 * j + 2 + 2 * i)) * (1 - X ^ (2 * j + 2 * k + 2 * i)) *
        geom (2 * j + 1 + 2 * i) ^ 2)

def cCoeff (k m n : ℕ) : ℤ := coeff n (cTrunc k m n)
def F (m : ℕ) : PowerSeries ℤ := mk (cCoeff 2 m)
def L : PowerSeries ℤ := mk fun n =>
  coeff n (∑ i ∈ range (n+1), X ^ i * geom (2*i+1))

/-- The coefficient-defined geometric series is the inverse of its binomial factor. -/
theorem geom_mul_one_sub (e : ℕ) (he : 0 < e) :
    geom e * (1 - X ^ e) = 1 := by
  apply PowerSeries.ext
  intro t
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']
  simp only [geom, coeff_mk]
  by_cases het : e ≤ t
  · rw [ite_eq_left het]
    have hdvd : e ∣ t - e ↔ e ∣ t := by
      constructor
      · intro h
        have := dvd_add h (dvd_refl e)
        simpa [Nat.sub_add_cancel het] using this
      · intro h
        exact Nat.dvd_sub h (dvd_refl e)
    have ht : t ≠ 0 := by omega
    simp [hdvd, coeff_one, ht]
  · rw [ite_eq_right het]
    by_cases ht : t = 0
    · simp [ht]
    · have hnot : ¬ e ∣ t := by
        intro h
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero ht) h
        omega
      simp [hnot, coeff_one, ht]

theorem map_geom_inverse {R : Type} [CommRing R]
    (F : PowerSeries ℤ →+* R) (e : ℕ) (he : 0 < e) :
    F (geom e) = Ring.inverse (1 - (F X) ^ e) := by
  have hmul := congrArg F (geom_mul_one_sub e he)
  simp only [map_mul, map_sub, map_one, map_pow] at hmul
  have hu : IsUnit (1 - F X ^ e) :=
    isUnit_iff_exists_inv.mpr ⟨F (geom e), by simpa [mul_comm] using hmul⟩
  apply hu.mul_right_cancel
  rw [Ring.inverse_mul_cancel _ hu]
  exact hmul

theorem coeff_eq_of_mod_X (n : ℕ) (a b : PowerSeries ℤ)
    (h : Ideal.Quotient.mk (Ideal.span ({X ^ (n + 1)} : Set (PowerSeries ℤ))) a =
      Ideal.Quotient.mk (Ideal.span ({X ^ (n + 1)} : Set (PowerSeries ℤ))) b) :
    coeff n a = coeff n b := by
  have hmem := Ideal.Quotient.eq.mp h
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp hmem
  have hc := congrArg (coeff n) hp
  rw [map_sub, coeff_X_pow_mul', ite_eq_right (by omega)] at hc
  exact sub_eq_zero.mp hc

end
end Andrews

end BasicPart

section HeinePart

/-!
Nilpotent Heine transformation. Adapted from trureturing,
AndrewsElBachraouiHeine and AndrewsElBachraouiFiveReduction (Apache 2.0).
The reduction here covers k = 2 and all positive m, with the
remaining odd factors in the denominator.
-/
namespace Andrews
open PowerSeries Finset
set_option maxHeartbeats 4000000

/-- The q-binomial identity in a nilpotent ring is an exact finite identity. -/
theorem nilpotent_q_binomial {R : Type*} [CommRing R] (a q z : R) (N : ℕ)
    (hq : q ^ N = 0) (hz : z ^ N = 0) :
    (∏ i ∈ Finset.range N,
      (1 - a * z * q ^ i) * Ring.inverse (1 - z * q ^ i)) =
    ∑ r ∈ Finset.range N, z ^ r *
      ∏ i ∈ Finset.range r, (1 - a * q ^ i) * Ring.inverse (1 - q ^ (i + 1)) := by
  classical
  by_cases hN : N = 0
  · subst N
    have hone : (1 : R) = 0 := by simpa using hq
    simp [hone]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  let A (r : ℕ) : R :=
    ∏ i ∈ Finset.range r, (1 - a * q ^ i) * Ring.inverse (1 - q ^ (i + 1))
  let F (t : R) : R :=
    ∏ i ∈ Finset.range N,
      (1 - a * t * q ^ i) * Ring.inverse (1 - t * q ^ i)
  let Q (t : R) : R := ∑ r ∈ Finset.range N, t ^ r * A r
  have hqunit (r : ℕ) : IsUnit (1 - q ^ (r + 1)) := by
    apply IsNilpotent.isUnit_one_sub
    refine ⟨N, ?_⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul, hq, zero_pow (by omega)]
  have hA (r : ℕ) :
      (1 - q ^ (r + 1)) * A (r + 1) = (1 - a * q ^ r) * A r := by
    dsimp only [A]
    rw [Finset.prod_range_succ]
    calc
      _ = (1 - a * q ^ r) *
          (∏ i ∈ Finset.range r,
            (1 - a * q ^ i) * Ring.inverse (1 - q ^ (i + 1))) *
          ((1 - q ^ (r + 1)) * Ring.inverse (1 - q ^ (r + 1))) := by ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ (hqunit r), mul_one]
  have hQ (t : R) (ht : t ^ N = 0) :
      (1 - t) * Q t = (1 - a * t) * Q (t * q) := by
    let B (r : ℕ) := t ^ r * (1 - q ^ r) * A r
    let C (r : ℕ) := t ^ (r + 1) * (1 - a * q ^ r) * A r
    have hBC (r : ℕ) : B (r + 1) = C r := by
      dsimp only [B, C]
      rw [mul_assoc, hA, mul_assoc]
    have hB0 : B 0 = 0 := by simp [B]
    have hCN : C (N - 1) = 0 := by
      simp only [C, show N - 1 + 1 = N by omega, ht, zero_mul]
    have hs : (∑ r ∈ Finset.range N, B r) = ∑ r ∈ Finset.range N, C r := by
      have hleft := Finset.sum_range_succ' B (N - 1)
      have hright := Finset.sum_range_succ C (N - 1)
      rw [show N - 1 + 1 = N by omega, hB0, add_zero] at hleft
      rw [show N - 1 + 1 = N by omega, hCN, add_zero] at hright
      rw [hleft, hright]
      exact Finset.sum_congr rfl (fun r _ => hBC r)
    have hdiff : Q t - Q (t * q) = ∑ r ∈ Finset.range N, B r := by
      dsimp only [Q, B]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [mul_pow]
      ring
    have hshift : t * Q t - a * t * Q (t * q) =
        ∑ r ∈ Finset.range N, C r := by
      dsimp only [Q, C]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [mul_pow, pow_succ]
      ring
    linear_combination hdiff - hshift + hs
  have htunit (t : R) (ht : t ^ N = 0) : IsUnit (1 - t) :=
    IsNilpotent.isUnit_one_sub ⟨N, ht⟩
  have hF (t : R) (ht : t ^ N = 0) :
      (1 - t) * F t = (1 - a * t) * F (t * q) := by
    let f (i : ℕ) := (1 - a * t * q ^ i) * Ring.inverse (1 - t * q ^ i)
    have hlast : f N = 1 := by simp [f, hq]
    have hshift (i : ℕ) : f (i + 1) =
        (1 - a * (t * q) * q ^ i) * Ring.inverse (1 - (t * q) * q ^ i) := by
      dsimp [f]
      congr 2 <;> rw [pow_succ] <;> ring
    have hstep : F t = f 0 * F (t * q) := by
      have hfirst := Finset.prod_range_succ' f N
      have hlast' := Finset.prod_range_succ f N
      rw [hlast, mul_one] at hlast'
      rw [hlast'] at hfirst
      simpa only [F, hshift, mul_comm] using hfirst
    rw [hstep]
    dsimp only [f]
    simp only [pow_zero, mul_one]
    calc
      _ = (1 - a * t) * F (t * q) * ((1 - t) * Ring.inverse (1 - t)) := by
        ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ (htunit t ht), mul_one]
  have hzero : F 0 = Q 0 := by
    dsimp only [Q]
    rw [Finset.sum_eq_single 0]
    · simp [F, A]
    · intro r _ hr
      simp [zero_pow hr]
    · simp [hNpos]
  have hback : ∀ k ≤ N, F (z * q ^ k) = Q (z * q ^ k) := by
    apply Nat.decreasingInduction
    · intro k hk ih
      have ht : (z * q ^ k) ^ N = 0 := by rw [mul_pow, hz, zero_mul]
      apply (htunit _ ht).mul_left_cancel
      rw [hF _ ht, hQ _ ht]
      have hnext : z * q ^ k * q = z * q ^ (k + 1) := by rw [pow_succ, mul_assoc]
      rw [hnext, ih]
    · simpa [hq] using hzero
  simpa only [pow_zero, mul_one, F, Q, A] using hback 0 (Nat.zero_le N)

theorem nilpotent_source_reduction {R : Type} [CommRing R]
    (q : R) (N k m : ℕ) (hq : q ^ N = 0)
    (hm : 1 ≤ m) (hk : k = 2) :
    (∑ j ∈ range N, q ^ (2 * m * j) *
      ∏ i ∈ range N,
        (1 - q ^ (2 * j + 2 + 2 * i)) *
        (1 - q ^ (2 * j + 2 * k + 2 * i)) *
        Ring.inverse (1 - q ^ (2 * j + 1 + 2 * i)) ^ 2) =
    (∑ r ∈ range N, q ^ r *
      (∏ i ∈ range (m - 1), (1 - q ^ (2 * r + 2 + 2 * i))) *
      (∏ i ∈ range (m - 1), Ring.inverse (1 - q ^ (2 * r + 3 + 2 * i)))) *
      ∏ i ∈ range (k - 1), Ring.inverse (1 - q ^ (2 * i + 1)) := by
  classical
  have hunit (e : ℕ) (he : 0 < e) : IsUnit (1 - q ^ e) := by
    apply IsNilpotent.isUnit_one_sub
    refine ⟨N, ?_⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul, hq, zero_pow (by omega)]
  let E (i : ℕ) : Rˣ := (hunit (2 * i + 2) (by omega)).unit
  let O (i : ℕ) : Rˣ := (hunit (2 * i + 1) (by omega)).unit
  have hE (i : ℕ) : (E i : R) = 1 - q ^ (2 * i + 2) :=
    (hunit (2 * i + 2) (by omega)).unit_spec
  have hO (i : ℕ) : (O i : R) = 1 - q ^ (2 * i + 1) :=
    (hunit (2 * i + 1) (by omega)).unit_spec
  have hqzero (e : ℕ) (he : N ≤ e) : q ^ e = 0 := by
    rw [show e = N + (e - N) by omega, pow_add, hq, zero_mul]
  have hlargeE (i : ℕ) (hi : N ≤ i) : E i = 1 := by
    apply Units.ext
    change (E i : R) = 1
    rw [hE, hqzero _ (by omega), sub_zero]
  have hlargeO (i : ℕ) (hi : N ≤ i) : O i = 1 := by
    apply Units.ext
    change (O i : R) = 1
    rw [hO, hqzero _ (by omega), sub_zero]
  let pre (f : ℕ → Rˣ) (j : ℕ) := ∏ i ∈ range j, f i
  let tail (f : ℕ → Rˣ) (j : ℕ) := ∏ i ∈ range N, f (j + i)
  have htail (f : ℕ → Rˣ) (hf : ∀ i, N ≤ i → f i = 1) (j : ℕ) :
      tail f j = pre f N * (pre f j)⁻¹ := by
    have heq : pre f (j + N) = pre f N := by
      dsimp only [pre]
      rw [show j + N = N + j by omega, prod_range_add]
      simp [hf, show ∀ i, N ≤ N + i by omega]
    have hadd := prod_range_add f j N
    change pre f (j + N) = pre f j * tail f j at hadd
    rw [heq] at hadd
    rw [hadd]
    simp [mul_comm, mul_left_comm]
  let A (r : ℕ) := pre O r * (pre E r)⁻¹
  let B (r : ℕ) := (∏ i ∈ range r, O (i + k - 1)) * (pre E r)⁻¹
  let P (j : ℕ) := tail E j * (tail O j)⁻¹
  let K := pre E N * (pre O N)⁻¹
  have hP (j : ℕ) : P j = K * A j := by
    dsimp only [P, K, A]
    rw [htail E hlargeE, htail O hlargeO]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  have hbase : (q ^ 2) ^ N = 0 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hq, zero_pow (by decide)]
  have harg (e : ℕ) (he : 0 < e) : (q ^ e) ^ N = 0 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hq, zero_pow (by omega)]
  have hfirst (j : ℕ) :
      ((tail E (j + k - 1) * (tail O j)⁻¹ : Rˣ) : R) =
        ∑ r ∈ range N, q ^ ((2 * j + 1) * r) * (B r : R) := by
    have hb := nilpotent_q_binomial (q ^ (2 * k - 1)) (q ^ 2)
      (q ^ (2 * j + 1)) N hbase (harg _ (by omega))
    have hprod : ((tail E (j + k - 1) * (tail O j)⁻¹ : Rˣ) : R) =
        ∏ i ∈ range N, (1 - q ^ (2 * (j + k - 1 + i) + 2)) *
          Ring.inverse (1 - q ^ (2 * (j + i) + 1)) := by
      dsimp only [tail]
      rw [← prod_inv_distrib, ← prod_mul_distrib, Units.coe_prod]
      simp only [Units.val_mul, ← Ring.inverse_unit, hE, hO]
    have hB (r : ℕ) : (B r : R) =
        ∏ i ∈ range r, (1 - q ^ (2 * (i + k - 1) + 1)) *
          Ring.inverse (1 - q ^ (2 * i + 2)) := by
      dsimp only [B, pre]
      rw [← prod_inv_distrib, ← prod_mul_distrib, Units.coe_prod]
      simp only [Units.val_mul, ← Ring.inverse_unit, hE, hO]
    rw [hprod]
    simp_rw [hB]
    simp only [← pow_mul, ← pow_add] at hb
    have hi1 (i : ℕ) : 2 * (j + k - 1 + i) + 2 = 2 * k - 1 + (2 * j + 1) + 2 * i := by omega
    have hi2 (i : ℕ) : 2 * (j + i) + 1 = 2 * j + 1 + 2 * i := by omega
    have hi3 (i : ℕ) : 2 * (i + k - 1) + 1 = 2 * k - 1 + 2 * i := by omega
    have hi4 (i : ℕ) : 2 * i + 2 = 2 * (i + 1) := by omega
    simp_rw [hi1, hi2, hi3, hi4]
    exact hb
  have hsecond (r : ℕ) :
      (∑ j ∈ range N, q ^ ((2 * r + 2 * m) * j) * (A j : R)) =
        ((tail O (r + m) * (tail E (r + m - 1))⁻¹ : Rˣ) : R) := by
    have hb := nilpotent_q_binomial (q ^ 1) (q ^ 2)
      (q ^ (2 * r + 2 * m)) N hbase (harg _ (by omega))
    have hprod : ((tail O (r + m) * (tail E (r + m - 1))⁻¹ : Rˣ) : R) =
        ∏ i ∈ range N, (1 - q ^ (2 * (r + m + i) + 1)) *
          Ring.inverse (1 - q ^ (2 * (r + m - 1 + i) + 2)) := by
      dsimp only [tail]
      rw [← prod_inv_distrib, ← prod_mul_distrib, Units.coe_prod]
      simp only [Units.val_mul, ← Ring.inverse_unit, hE, hO]
    have hA (j : ℕ) : (A j : R) =
        ∏ i ∈ range j, (1 - q ^ (2 * i + 1)) * Ring.inverse (1 - q ^ (2 * i + 2)) := by
      dsimp only [A, pre]
      rw [← prod_inv_distrib, ← prod_mul_distrib, Units.coe_prod]
      simp only [Units.val_mul, ← Ring.inverse_unit, hE, hO]
    rw [hprod]
    simp_rw [hA]
    simp only [← pow_mul, ← pow_add] at hb
    have hi1 (i : ℕ) : 2 * (r + m + i) + 1 = 1 + (2 * r + 2 * m) + 2 * i := by omega
    have hi2 (i : ℕ) : 2 * (r + m - 1 + i) + 2 = 2 * r + 2 * m + 2 * i := by omega
    have hi3 (i : ℕ) : 2 * i + 1 = 1 + 2 * i := by omega
    have hi4 (i : ℕ) : 2 * i + 2 = 2 * (i + 1) := by omega
    simp_rw [hi1, hi2, hi3, hi4]
    exact hb.symm
  have hcollapse (r : ℕ) :
      K * B r * tail O (r + m) * (tail E (r + m - 1))⁻¹ =
      (∏ i ∈ range (m - 1), E (r + i)) *
      (∏ i ∈ range (m - 1), O (r + 1 + i))⁻¹ * (pre O (k - 1))⁻¹ := by
    dsimp only [K, B]
    rw [htail O hlargeO, htail E hlargeE]
    have hEsplit : pre E (r + m - 1) =
        pre E r * ∏ i ∈ range (m - 1), E (r + i) := by
      exact (show r + m - 1 = r + (m - 1) by omega) ▸ prod_range_add E r (m - 1)
    have hOleft : pre O (r + (k - 1)) =
        pre O (k - 1) * ∏ i ∈ range r, O (i + k - 1) := by
      dsimp only [pre]
      rw [show r + (k - 1) = k - 1 + r by omega, prod_range_add]
      congr 1
      apply prod_congr rfl
      intro i _
      congr 1
      omega
    have hOright : pre O (r + m) =
        pre O (r + (k - 1)) * ∏ i ∈ range (m - 1), O (r + 1 + i) := by
      dsimp only [pre]
      rw [show r + m = (r+1)+(m-1) by omega, prod_range_add, hk]
    rw [hEsplit,hOright,hOleft]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  have hprod (j : ℕ) :
      (∏ i ∈ range N, (1 - q ^ (2 * j + 2 + 2 * i)) *
        (1 - q ^ (2 * j + 2 * k + 2 * i)) *
        Ring.inverse (1 - q ^ (2 * j + 1 + 2 * i)) ^ 2) =
      (P j : R) * ((tail E (j + k - 1) * (tail O j)⁻¹ : Rˣ) : R) := by
    have hp : P j * (tail E (j + k - 1) * (tail O j)⁻¹) =
        ∏ i ∈ range N, E (j + i) * E (j + k - 1 + i) * ((O (j + i))⁻¹) ^ 2 := by
      dsimp only [P, tail]
      rw [prod_mul_distrib, prod_mul_distrib, prod_pow, prod_inv_distrib, pow_two]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    rw [← Units.val_mul, hp, Units.coe_prod]
    apply prod_congr rfl
    intro i _
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, ← Ring.inverse_unit, hE, hO]
    rw [show 2 * (j + i) + 2 = 2 * j + 2 + 2 * i by omega,
      show 2 * (j + k - 1 + i) + 2 = 2 * j + 2 * k + 2 * i by omega,
      show 2 * (j + i) + 1 = 2 * j + 1 + 2 * i by omega]
  calc
    _ = ∑ j ∈ range N, q ^ (2 * m * j) * (K : R) * (A j : R) *
        (∑ r ∈ range N, q ^ ((2 * j + 1) * r) * (B r : R)) := by
      apply sum_congr rfl
      intro j _
      rw [hprod, hfirst, hP, Units.val_mul]
      ring
    _ = ∑ r ∈ range N, q ^ r * (K : R) * (B r : R) *
        (∑ j ∈ range N, q ^ ((2 * r + 2 * m) * j) * (A j : R)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro j _
      have hexp : 2 * m * j + (2 * j + 1) * r = r + (2 * r + 2 * m) * j := by ring
      calc
        _ = q ^ (2 * m * j + (2 * j + 1) * r) * (K : R) * (A j : R) * (B r : R) := by
          rw [pow_add]; ring
        _ = _ := by rw [hexp, pow_add]; ring
    _ = ∑ r ∈ range N, q ^ r *
        (((∏ i ∈ range (m - 1), E (r + i)) *
          (∏ i ∈ range (m - 1), O (r + 1 + i))⁻¹ * (pre O (k - 1))⁻¹ : Rˣ) : R) := by
      apply sum_congr rfl
      intro r _
      rw [hsecond]
      have hc := congrArg (fun u : Rˣ => (u : R)) (hcollapse r)
      simp only [Units.val_mul] at hc
      calc
        _ = q ^ r * ((K : R) * (B r : R) * (tail O (r + m) : R) *
            (((tail E (r + m - 1))⁻¹ : Rˣ) : R)) := by
          simp only [Units.val_mul]; ring
        _ = _ := by rw [hc]; simp only [Units.val_mul]
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro r _
      dsimp only [pre]
      simp only [Units.val_mul, Units.coe_prod, ← prod_inv_distrib,
        ← Ring.inverse_unit, hE, hO]
      simp_rw [show ∀ i, 2 * (r + i) + 2 = 2 * r + 2 + 2 * i by omega,
        show ∀ i, 2 * (r + 1 + i) + 1 = 2 * r + 3 + 2 * i by omega]
      ring

end Andrews

end HeinePart

section SourcePart

open PowerSeries Finset
namespace Andrews
noncomputable section

set_option maxHeartbeats 1600000
abbrev πn (n : ℕ) := Ideal.Quotient.mk
    (Ideal.span ({(X : PowerSeries ℤ) ^ (n + 1)} : Set (PowerSeries ℤ)))

theorem nil (n : ℕ) : πn n X ^ (n+1) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

variable {R : Type} [CommRing R]
def fac (q : R) (j : ℕ) :=
  (1-q^(2*j+2))*(1-q^(2*j+4))*Ring.inverse (1-q^(2*j+1))^2
def raw (q : R) (N j : ℕ) := ∏ i ∈ range N, fac q (j+i)

theorem fac_eq (q : R) {n : ℕ} (hn : q^(n+1)=0) (i : ℕ) (hi : n < i) :
    fac q i = 1 := by
  have hz (t) (ht : n < t) := pow_eq_zero_of_le (show n+1 ≤ t by omega) hn
  simp [fac, hz _ (show n < 2*i+2 by omega), hz _ (show n < 2*i+4 by omega),
    hz _ (show n < 2*i+1 by omega)]

theorem trunc_map (m N : ℕ) (p : PowerSeries ℤ →+* R) :
    p (cTrunc 2 m N) =
      ∑ j ∈ range (N+1), p X ^ (m*(2*j+1)) * raw (p X) (N+1) j := by
  simp only [cTrunc, map_sum, map_mul, map_pow, map_prod, map_sub, map_one]
  refine sum_congr rfl (fun j _ => ?_)
  congr 1
  refine prod_congr rfl (fun i _ => ?_)
  rw [map_geom_inverse p _ (by omega)]
  unfold fac
  rw [show 2*(j+i)+2 = 2*j+2+2*i by omega,show 2*(j+i)+4 = 2*j+2*2+2*i by omega,
    show 2*(j+i)+1 = 2*j+1+2*i by omega]

theorem trunc_stable (m : ℕ) (hm : 1 ≤ m) (n N : ℕ) (h : n ≤ N) :
    coeff n (cTrunc 2 m N) = cCoeff 2 m n := by
  apply coeff_eq_of_mod_X
  rw [trunc_map, trunc_map]
  let q := πn n X
  refine Eq.trans (sum_subset (s₁ := range (n+1)) (s₂ := range (N+1))
    (range_mono (Nat.succ_le_succ h)) ?_).symm ?_
  · intro j _ hj
    rw [mem_range] at hj
    have he : n+1 ≤ m*(2*j+1) :=
      le_trans (by omega : n+1 ≤ 2*j+1) (Nat.le_mul_of_pos_left _ hm)
    rw [pow_eq_zero_of_le he (nil n), zero_mul]
  · apply sum_congr rfl
    intro j _
    congr 1
    exact (prod_subset (range_mono (Nat.succ_le_succ h)) (fun i _ hi =>
      fac_eq q (nil n) (j+i) (by rw [mem_range] at hi; omega))).symm

theorem F_map (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    πn n (F m) = ∑ j ∈ range (n+1), πn n X ^ (m*(2*j+1)) * raw (πn n X) (n+1) j := by
  rw [← trunc_map]
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro t ht
  rw [map_sub,F,coeff_mk,trunc_stable m hm t n (by omega),sub_self]

theorem raw_shift (q : R) {n : ℕ} (hn : q^(n+1)=0) (j : ℕ) :
    (1-q^(2*j+2))*(1-q^(2*j+4))*raw q (n+1) (j+1) =
    (1-q^(2*j+1))^2 * raw q (n+1) j := by
  have hs : raw q (n+1) j = fac q j * raw q (n+1) (j+1) := by
    have h := prod_range_succ' (fun i => fac q (j+i)) (n+1)
    rw [prod_range_succ,fac_eq q hn _ (by omega : n < j + (n+1)), mul_one,add_zero] at h
    unfold raw
    rw [h, mul_comm]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [show j+(i+1)=j+1+i by omega]
  have hu : IsUnit (1-q^(2*j+1)) := by
    apply IsNilpotent.isUnit_one_sub
    refine ⟨n+1,?_⟩
    rw [← pow_mul,Nat.mul_comm,pow_mul,hn,zero_pow (by omega)]
  rw [hs]
  unfold fac
  linear_combination -(1-q^(2*j+2))*(1-q^(2*j+4))*raw q (n+1) (j+1) *
    (1 + (1-q^(2*j+1))*Ring.inverse (1-q^(2*j+1))) * Ring.mul_inverse_cancel _ hu

theorem recur (m : ℕ) (hm : 1 ≤ m) :
    X*(1-X^(2*m))*(F m + F (m+2)) = (X^2+1-2*X^(2*m+1))*F (m+1) := by
  ext n
  apply coeff_eq_of_mod_X
  let q := πn n X
  let B (j : ℕ) := q^(m*(2*j+1))*raw q (n+1) j
  let V (j : ℕ) := q*(1-q^(2*j))*(1-q^(2*j+2))*B j
  have ht (j : ℕ) : V (j+1) = q*q^(2*m)*(1-q^(2*j+1))^2*B j := by
    unfold V B
    rw [show 2*(j+1)=2*j+2 by omega,show 2*j+2+2=2*j+4 by omega,
      show m*(2*j+2+1) = 2*m + m*(2*j+1) by ring,pow_add q (2*m)]
    linear_combination q * q^(2*m)*q^(m*(2*j+1)) * raw_shift q (nil n) j
  have hz : V (n+1) = 0 := by
    have he : n+1 ≤ m * (2*(n+1)+1) :=
      le_trans (by omega : n+1 ≤ 2*(n+1)+1) (Nat.le_mul_of_pos_left _ hm)
    unfold V B
    rw [pow_eq_zero_of_le he (nil n),zero_mul,mul_zero]
  have sump : ∑ j ∈ range (n+1), (V j - V (j+1)) = 0 := by
    rw [←neg_eq_zero, ←sum_neg_distrib]
    simp only [neg_sub]
    rw [sum_range_sub,hz]
    simp [V]
  simp only [map_mul,map_pow,map_sub,map_one,map_add,map_ofNat,
    F_map m hm, F_map (m+2) (by omega), F_map (m+1) (by omega)]
  rw [← sum_add_distrib,mul_sum,mul_sum,← sub_eq_zero,← sum_sub_distrib]
  refine Eq.trans ?_ sump
  apply sum_congr rfl
  intro j _
  rw [ht]
  change q*(1-q^(2*m))*(B j+q^((m+2)*(2*j+1))*raw q (n+1) j) -
    (q^2+1-2*q^(2*m+1))*(q^((m+1)*(2*j+1))*raw q (n+1) j) =
    q*(1-q^(2*j))*(1-q^(2*j+2))*B j-q*q^(2*m)*(1-q^(2*j+1))^2*B j
  rw [add_mul m 2,add_mul m 1,pow_add q (m*(2*j+1)),pow_add q (m*(2*j+1)),
    one_mul,pow_mul q 2 (2*j+1)]
  unfold B
  ring

end
end Andrews

end SourcePart

section SeriesPart

open PowerSeries Finset
namespace Andrews
noncomputable section
set_option maxHeartbeats 1800000

theorem initial_formula (m n : ℕ) (hm : 1 ≤ m) :
    πn n (F m) = (πn n X)^m * ((∑ r ∈ range (n+1), (πn n X)^r *
       (∏ i ∈ range (m-1), (1-(πn n X)^(2*r+2+2*i))) *
       (∏ i ∈ range (m-1), Ring.inverse (1-(πn n X)^(2*r+3+2*i)))) *
       πn n (geom 1)) := by
  let q := πn n X
  rw [F_map m hm, map_geom_inverse _ _ (by decide)]
  have he := nilpotent_source_reduction q (n+1) 2 m (nil n) hm rfl
  simp only [show 2 - 1 = 1 from rfl, prod_range_one, Nat.mul_zero, Nat.zero_add] at he
  rw [← he,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc,← pow_add,show m + 2*m*j = m*(2*j+1) by ring]
  congr 1
  apply prod_congr rfl
  intro i _
  unfold fac
  rw [show 2*(j+i)+2 = 2*j+2+2*i by omega,show 2*(j+i)+4 = 2*j+2*2+2*i by omega,
    show 2*(j+i)+1 = 2*j+1+2*i by omega]

theorem geom_cut (n : ℕ) : ∑ j ∈ range (n+1), (πn n X)^j = πn n (geom 1) := by
  have h := congrArg (πn n) (geom_mul_one_sub 1 (by decide))
  simp only [map_mul,map_sub,map_one,pow_one] at h
  calc
    _ = (∑ j ∈ range (n+1), (πn n X)^j) * (πn n (geom 1) * (1-πn n X)) := by rw [h,mul_one]
    _ = (1-πn n X) * (∑ j ∈ range (n+1), (πn n X)^j) * πn n (geom 1) := by ring
    _ = _ := by rw [mul_neg_geom_sum, nil, sub_zero, one_mul]

theorem one : F 1 = X * geom 1 ^ 2 := by
  ext n
  apply coeff_eq_of_mod_X
  rw [initial_formula 1 n le_rfl]
  simp only [show 1-1 = 0 from rfl,range_zero,prod_empty,mul_one,map_mul,pow_one,geom_cut,sq]

theorem unit_geom (n e : ℕ) (he : 0 < e) :
    (1 - πn n X ^ e) * Ring.inverse (1 - πn n X ^ e) = 1 := by
  rw [← map_geom_inverse _ _ he, ← map_pow,← map_one (πn n), ← map_sub,
    ← map_mul,mul_comm,geom_mul_one_sub _ he]

theorem trans_term {R : Type} [CommRing R] (q g z w : R)
    (hg : (1-q)*g = 1) (hz : (1-q*z)*w = 1) :
    q^2*((1-z)*w*g) = q*g - q*w := by
  linear_combination q*g*hz - q*w*hg

theorem two : F 2 = geom 1 ^ 2 - L := by
  ext n
  rw [map_sub,L,coeff_mk,← map_sub]
  apply coeff_eq_of_mod_X
  rw [initial_formula 2 n (by decide)]
  let q := πn n X
  let g := πn n (geom 1)
  let b (r : ℕ) := q^r * πn n (geom (2*r+1))
  have hb : b (n+1) = 0 := by unfold b q; rw [nil,zero_mul]
  have hs := sum_range_succ' b (n+1)
  rw [sum_range_succ,hb,add_zero] at hs
  have hb0 : b 0 = g := by simp [b,g]
  rw [hb0] at hs
  have hg : (1-q)*g = 1 := by
    simpa [q,g,mul_comm] using congrArg (πn n) (geom_mul_one_sub 1 (by decide))
  have h (r : ℕ) :
      q^2 * (q^r*(1-q^(2*r+2))*Ring.inverse (1-q^(2*r+3))*g) =
      q*g*q^r - b (r+1) := by
    have hh := unit_geom n (2*r+3) (by omega)
    unfold b
    rw [show 2*(r+1)+1 = 2*r+3 by omega, map_geom_inverse _ (2*r+3) (by omega),pow_succ q r]
    rw [show 2*r+3 = 2*r+2+1 by omega, pow_succ (πn n X) (2*r+2),
       mul_comm ((πn n X)^(2*r+2))] at hh
    rw [show 2*r+3 = 2*r+2+1 by omega,pow_succ q (2*r+2),mul_comm (q^(2*r+2))]
    linear_combination q^r * trans_term q g (q^(2*r+2)) (Ring.inverse (1-q*q^(2*r+2))) hg hh
  simp only [show 2-1 = 1 from rfl,prod_range_one,Nat.mul_zero,Nat.add_zero,map_sub,
    map_sum,map_pow,map_mul]
  change q^2 * ((∑ r ∈ range (n+1), q^r*(1-q^(2*r+2))*Ring.inverse (1-q^(2*r+3)))*g) =
    g^2 - ∑ r ∈ range (n+1), b r
  rw [sum_mul,mul_sum]
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum, hs, show ∑ r ∈ range (n+1), q^r = g from geom_cut n]
  linear_combination -g*hg

end
end Andrews

end SeriesPart

section FivePart

namespace Andrews.Witness
open Finset PowerSeries

/-- Count divisors in a short interval. The second term counts their large partners. -/
def divisorCount (n d : ℕ) : ℕ :=
  Nat.rec 0 (fun i acc => acc + if n % i = 0 then if 38 ≤ n / i then 2 else 1 else 0) d

lemma divisorCount_eq (n d : ℕ) : divisorCount n d =
    ((range d).filter (· ∣ n)).card + ((range d).filter (fun i => i ∣ n ∧ 38 ≤ n/i)).card := by
  induction d with
  | zero => simp [divisorCount]
  | succ i ih =>
    rw [show divisorCount n (i+1) = divisorCount n i +
      (if n % i = 0 then if 38 ≤ n / i then 2 else 1 else 0) from rfl, ih, range_add_one]
    rw [filter_insert,filter_insert]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> simp <;> omega

lemma divisorCount_exact {n : ℕ} (hn : n ≠ 0) (hs : n < 38 * 38) :
    divisorCount n 38 = n.divisors.card := by
  have hsml : (range 38).filter (· ∣ n) = n.divisors.filter (· < 38) := by
    ext d
    simp only [mem_filter,mem_range,Nat.mem_divisors]
    tauto
  have hlarge : ((range 38).filter (fun i => i ∣ n ∧ 38 ≤ n/i)).card =
      (n.divisors.filter (fun i => ¬i < 38)).card := by
    apply card_bij (fun i _ => n / i)
    · intro i hi
      obtain ⟨_,hd,hq⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,hn⟩,not_lt.mpr hq⟩
    · intro i hi j hj he
      have := congrArg (fun z => n/z) he
      simpa only [Nat.div_div_self (mem_filter.mp hi).2.1 hn,
        Nat.div_div_self (mem_filter.mp hj).2.1 hn] using this
    · intro j hj
      obtain ⟨hj,hq⟩ := mem_filter.mp hj
      have hd := (Nat.mem_divisors.mp hj).1
      have he := Nat.div_div_self hd hn
      refine ⟨n/j,mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul (by omega)),
        Nat.div_dvd_of_dvd hd, by omega⟩,he⟩
  rw [divisorCount_eq _ _,hsml,hlarge,card_filter_add_card_filter_not]

def f1 (n : ℕ) : ℤ := n
def shift (f : ℕ → ℤ) (d n : ℕ) : ℤ := if d ≤ n then f (n-d) else 0

def check (p : ℕ → Bool) (N : ℕ) : Bool :=
  Nat.rec true (fun i b => p i && b) N

lemma check_sound {p : ℕ → Bool} {N : ℕ} (hc : check p N = true) :
    ∀ n < N, p n = true := by
  induction N with
  | zero => simp
  | succ N ih =>
    change (p N && check p N) = true at hc
    obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp hc
    intro n hn
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl|hlt
    · exact h1
    exact ih h2 _ hlt

def test (m : ℕ) (a b c : ℕ → ℤ) (n : ℕ) : Bool := decide
  (a n + c n - (shift a (2*m) n + shift c (2*m) n) =
    shift b 1 n + b (n+1) - 2 * shift b (2*m) n)

def start (f : ℕ → ℤ) (n : ℕ) : Bool := decide
  (f n = (n : ℤ) + 1 - divisorCount (2*n+1) 38)

end Andrews.Witness
namespace Andrews.Witness
open PowerSeries

/-- At coefficient n+1 the recurrence determines c n from previously available entries. -/
lemma coeff_rule (A B C : PowerSeries ℤ) (m n : ℕ)
    (hr : X*(1-X^(2*m))*(A+C) = (X^2+1-2*X^(2*m+1))*B) :
    let a := fun j => coeff j A
    let b := fun j => coeff j B
    let c := fun j => coeff j C
    a n + c n - (shift a (2*m) n + shift c (2*m) n) =
      shift b 1 n + b (n+1) - 2 * shift b (2*m) n := by
  have hh := congrArg (coeff (n+1)) hr
  rw [mul_assoc,show X * ((1-X^(2*m))*(A+C)) = X^1 * ((1-X^(2*m))*(A+C)) by
    rw [pow_one], coeff_X_pow_mul,sub_mul,one_mul,sub_mul,add_mul,one_mul,mul_assoc,
    two_mul ((X : PowerSeries ℤ)^(2*m+1)*B)] at hh
  simp only [map_add,map_sub,coeff_X_pow_mul'] at hh
  simp only [shift]
  simp only [show 2 ≤ n+1 ↔ 1 ≤ n by omega,show n+1-2 = n-1 by omega,
    Nat.add_le_add_iff_right, show n+1-(2*m+1) = n-2*m by omega] at hh
  split_ifs at hh ⊢ <;> omega

lemma apply_rule {A B C : PowerSeries ℤ} {a b c : ℕ → ℤ} {m N : ℕ}
    (hr : X*(1-X^(2*m))*(A+C) = (X^2+1-2*X^(2*m+1))*B) (hm : 1 ≤ m)
    (ha : ∀ n < N, coeff n A = a n) (hb : ∀ n < N+1, coeff n B = b n)
    (hc : check (test m a b c) N = true) :
    ∀ n < N, coeff n C = c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have form := coeff_rule A B C m n hr
    have chk := check_sound hc n hn
    simp only [test,decide_eq_true_eq] at chk
    simp only [shift,ha n hn,hb (n+1) (by omega)] at form
    simp only [shift] at chk
    by_cases h : 2*m ≤ n
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,ha _ (by omega),hb (n-2*m) (by omega),
        ih (n-2*m) (by omega) (by omega)] at form
      rw [ite_eq_left h,ite_eq_left h,ite_eq_left h] at chk
      rw [hb (n-1) (by omega)] at form
      omega
    · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,hb (n-1) (by omega)] at form
      rw [ite_eq_right h,ite_eq_right h,ite_eq_right h] at chk
      omega

end Andrews.Witness

namespace Andrews
open PowerSeries Finset

/-- Reindex the geometric terms by the first member of an odd factorization. -/
theorem L_coeff (n : ℕ) : coeff n L = ((2*n+1).divisors.card : ℤ) := by
  let D := (range (n+1)).filter (fun i => 2*i+1 ∣ n-i)
  have hcnt : D.card = (2*n+1).divisors.card := by
    apply card_bij (fun i _ => 2*i+1)
    · intro i hi
      obtain ⟨hi,⟨r,hr⟩⟩ := mem_filter.mp hi
      have hle := Nat.lt_succ_iff.mp (mem_range.mp hi)
      refine Nat.mem_divisors.mpr ⟨⟨2*r+1,?_⟩, by omega⟩
      nlinarith [Nat.sub_add_cancel hle]
    · intro i hi j hj he
      omega
    · intro d hd
      obtain ⟨⟨u,he⟩,_⟩ := Nat.mem_divisors.mp hd
      obtain ⟨i,hi⟩ : ∃ i, d = 2*i+1 := by
        have := congrArg (· % 2) he
        rw [Nat.mul_mod d] at this
        by_cases h : d % 2 = 0
        · rw [h,zero_mul] at this
          omega
        exact ⟨d/2,by omega⟩
      obtain ⟨j,hj⟩ : ∃ j, u = 2*j+1 := by
        have := congrArg (· % 2) he
        rw [Nat.mul_mod d] at this
        by_cases h : u % 2 = 0
        · rw [h,mul_zero] at this
          omega
        exact ⟨u/2,by omega⟩
      rw [hi,hj] at he
      have he' : n = (2*i+1)*j + i := by nlinarith
      refine ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),⟨j,by omega⟩⟩,hi.symm⟩
  rw [← hcnt, L, coeff_mk, map_sum]
  unfold D
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  have hle := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp [coeff_X_pow_mul',hle,geom,apply_ite]

theorem geom_sq (n : ℕ) : coeff n (geom 1 ^ 2) = (n : ℤ) + 1 := by
  simp [pow_two,coeff_mul,geom,Finset.Nat.card_antidiagonal]

end Andrews
/- Each proposed coefficient is stored as an unsigned 16-bit word offset
by 32768, with the constant coefficient in the low word. The checks use
integer arithmetic, including the recurrence, so clipping or wrapping a
coefficient would make the checks fail. -/
namespace Andrews.Witness

def f2 (n : ℕ) : ℤ := (((515362368615609582043548232480983233257348786873583539027427290667450729563603056697591511448442611115481391567546477731480641739835399077220490444951072464054034408640810611988806577910833538584199478620620945456614791825246890900722779174397887725822140744402419540176082638945183457836468983617415857009474937495850004619111919797644713595609531643609255468069673596738016565474507469782677710943604557256073280845962238916064046752672059706694087759947012058866618763209025613129511570538898171200799652475028713189530479193288315818138441188193952464988866973692568840403606958879950964507093543759275627964089216610877656175905220590683626409285834566945860784098046642725771692335369471516741970855671256524429039873339145053962859760825139825060144004419750148055424557762725434091781930412183922645035938167851417741644814502650452267618184681072498239534266935719613877734941905256000523644861008031582643930048136959947731327484763409679892168133687417295328735902278403156857777243727516017714672714151928638568326342440218165609230990744323415685672500737057315121661179059418688607196010455231480750315990204203011412330455698496054969091048392804228182192714422379138138094120387200773408078649973084763550820788221564054493641200549974146661246111199843235690104069197604651339767914744382317771651927569527248458596430607753519223335803663929158826922997010682962268528373196711151756578639108140645768357048591528139720038377777649611179110308301395070771778561736390784989457547557945192229077601957987307662482914838756669034737571288359864223711597724560409478209549210603828789190647401710124309047095917120074811075080236808866123179436364792695653990357243465629199430797883584396055572123259802755627981385503753029784729150486253616474944776265712387600224233308086068387837061975119908648136657107844640970631481071402831695624573278833214058317806059057013179899528117557464443677262614063849669600898392945923814347562248416652513245062253854139657031483147062277532519675186293193893454603417046656651978045723908551694095944823945786986847451009631742973239377632102691752601514105069855540362168162789373463787460323196563451214024774413473473274523946566834926910996882727618577823747761907449297961490240349293235194221963684556334047796499410448352175481433205343442762640071176166403437609537575393814678649166686996198066062762908371814115734189560707613004770221698033895615922466676897142155942181102135884897444087739323022030308397483344859819363537476687222489858313235856356964127904798445540561204063056800495322541487766365006964760157631764868152482384522791032930016063425996539301641545203472139506662899351703639458170392451222083381192539790433264929491696125537693643689854016508579593291270968568112244127185918595510876057991644999034209132187721698768110673019088088126714323884720356271309110032286233818696876005270817293086500742294535336326349614117675607326708378952485543594012936106316031587994297838403822685279690964036447434070522384472551968804221448387614354653975923335068412478006425624224054368054168953741967084908284881504246301082066676818104176257417284303506071524295924057199039169726646951254880263885081165680049517088536753214609658184972314797704778217499078883939934158668775434600097194982305809088313767371911486801944542572458353193441753657491095552 >>> (16*n)) % 65536 : ℕ) : ℤ) - 32768

def f3 (n : ℕ) : ℤ := (((7867096236574529409871489226988115878375870817584603764379617625534242183606800364925709707361779598513955390934002376049420230517607292873620606543921447098278388217981981126996101743633389769663304851492237842370995386000425417617994628052881433522888966890166464330854214035588803340703336652404951341997850927780822813570565821778682574800229167423718645477828344886877776954600862704131260340909295946363805846489027136914051437534137460446064675279715780153722776119469229903907361005485784815436918904885496022986208376813697499763057253705952174931983073391752495150585324512210117182800958330614440366896826391360344840847541700010060789587796723881518713335836044629552230161470231966153445076550152734315912875829453900532083724662507477433579916750922867942253956761418710503314532626425621862998419765488122121831309792237371586617593713940319474729839487366287678623552093642129461422087386088977638923061083186216592249455580181677712355690501252227349822175175190383967133664493513595917078163404120120195870017616658895719545404259963248968811567435089678271375281675765724674823091299034712571948943686046830007197255853846811213076702791523572022690927867664018717048812023990525924042309745863856426109073072924580552162518970926396827764443940620255689062972768949861734562119300076987080769673285485449498522177519752560378762812322080038727615888176959452612710683331280807586005011668303586794797456096747534264196226907908403082409798024602056145802908844155766623214816743101192410399690433808675734258803584006787697070903000355158068929091865111834994959664915621893957974801157394238456127776574022296188426244929788545726336879733183520197850001708043046731266802758344025268567032398064891360358587411474869907507640847421580578965229452313638650537993975554503561652313742933048621555881571289282113223698424841120216381889605925476921549745938881840904429247189180666189288371587219341437161991615347421529466268618428171000274037426327285126284118181999068456915156469431604260809610982794668440829197869034402742032009788381491086520819335241857426635456183234586858589203273226655136008647849606990387785052738789471689247604286816351183950664677342815139713254228712445589222375791815746110223979726422604174959979950779135846194604791742432013693844814372307709107895913895767581003410142454310082246721557054225695543829549961356630963878994089088060619163266407335443067468031119428766164322673914441149786064687270511794908962760477650058521205631358413577897771557610923411646262260529515462661076727153201015155093497037465274616957734235296713012925728258979763094716126348867402587675427044412975974952233504204100536679900161532128976137927722906143234451713762271372756285734587461688435375097055288036509486510693017642453865142251386516151475652640278695746789365404983704176095726657186128321407949389941975694217045997800437305436888362348774253786703956248231671025320418884340103170318606754968571009204924029449672986512693934836863608181600765012456186492118732695727384114880447056828284891932637309898501683654425237876084640047584672915382668724026315302095387702725937842639044852837964756624341400878221315206711349272716814672434987965272114571953888355684218379808055746070766613809023713833762559413392892389530640493315087127513948675400400651051720342106089226240 >>> (16*n)) % 65536 : ℕ) : ℤ) - 32768

def f4 (n : ℕ) : ℤ := (((119870211163826285994156033541971374426003330172108460468559181797433470033287833884718018029388995458774424434063584093479441755472332797126420037585292535971623249306589664345646149519520798129465051931117104154279709205937479998986648238732613763330242299714192866709435510459465709954601368204402250627790729487587230193564533918535552948946414829306812358711540117139797002124480290951721340780449931365903032173357859197375093169565632705299510410090042721154009998190943569362577032994774808839396888002871403843792423920497709118019270338124679607597544669269122554346204043834923125045577582576207410693320393864086370771357061360196378447562268963089822591967620871770433928189584475088178149586941208348195933194696074584268798927503988582390410155407088445629332112114146876752455096103413229753656523171506583211607170006707781732583743128759994767719877512507034457472520561651729601896099247007825783059966829977508720275983259298318084275209438199392853384059038253413277210226403589567941216330079876379167252270427809968773692113525541977604203612523157899067272853588269252812117495282043257198195177771403344069624132516825216477365451252765778852822624179077952917542586814458481734598941952498621295647982380387850803021529121159158997529228507807803584741036618250990685139017013847784652481435295835114974037177913733890254324969534068282903398097530788127533787359127309467540556204566610083562876020492438648201672520491421616577884013894295613880515337821896975076615195983862815989551195481219112193462790971859361656272529300146784767060964853332212793333268462997706093304749473155506215334051752767556167219797281899299562929379220207091796553011995888483540588973468239496861861375359225127358219677434186849945570989201579426104805539236914989947927663182004715994294426198297112368490265149171875406823034830873569501473372009981945313296692102186394018429087721089535378675878822818638362487856023602596906680662260352352869663342040218293403223453522638674463503823035816257910035271553574223827779414022452808275715524314742666245133912434705354870386922140989478339196015043367591845463292292046946567891785441229859330937127695500867618837722718000403384822179283910064181766017611727225738515916116286775881735277525598232216721008200069694447582655701296855976117786717169685671482421458295597457101475712133860482082249265127426554629891209590343607807882903312048816512453790152518557689139709781989465297833258871932896770744490233707776322765493217340288848426708572892865520088258827241278633767719636067238848017136168811901204398946146502257872892738542684995647015867899834876532860895631597656504483822000463300464978247028522137807909373893573900086993329699559561351122169306032031849089029520636754640863395108313428484729185430520959591459918426225511495618483762571032810399582092171057757817732715603903258955640542216576332034117575806213162621884223706083043276933640220832433525682442806378140673494199038085070115178126017981994769948243621689447677061700587521700150582326568695015922234121426163128421717470209696355557492852894977614600668037153940883592485595476803665259902754347716831528473212740867845611764848577647725093263479696170103585920021376170531154178484966248331515078299048994428075606711887263190805461963166251025895242148389049718261818621952 >>> (16*n)) % 65536 : ℕ) : ℤ) - 32768

def f5 (n : ℕ) : ℤ := (((1792846295129028929602170411188943690500931282762591445211151805101075430402021512787810922839275116318806090768398735083007417048205192126487146889742391688526506404098608669673229919792722662280941557111838226006285069914817958074646518658434244172986594476579199207984917892478177933781329048385623852814116358612664302877139967053816247214083512627508601031778182987209093364236219358988915035304820726943411482493901756173439715000647959888861649139375409998284415345308745796714534374622827605587869055470353168305358136036548266765807724910112928137085945399271715070380538178152150066474345346480499598483893777580127260950997181441467782511518819516676625289353037043141161163077623983921058288200737264125924833081599877862741620139552208930063964290740787233826785063916932509066712355626865340904666889445728805712484557829741114127411049307321988794481950504129154754848392522927095140090581404995001644521869555944528999024972393721177630549121876627559709175627182398317487403281562264547863786675328010546403216922036546219493483839189504274339054427362849066540762382482665474754209381218619107558917373049742952620552358172300178700618004914493722354896943383732563485034861614861329066240925216032964879366334784182279555220311204371912338460756076827546247612406010402152167549072422037718287757783153479115377138844904466802299034828563964694919457410491506676691286360369410365397806118763831044297392121045176952765000306342300367488957457286284075195436599041506589459796644763470979218991531657172121602019331395877495480985600838848314302664087084056506965367979582744845353263718180565441587125556308207004830660637504513822729648059396834050816261502337364004258695375524153857315672221957278090762288107001588979619877718319897712320232020503208081690424997693547634910702731721822011929639577147441851688386594727854306692308138840739980810251891228996235050102334320703731795682913595460613370846021140571751684260599202888690575004404416467169233265831279117028453396870240441183865620736951619949945200515836450251846833922766772908760960898865014891029308697885365710740129354987168605267645025390223254571706663784017008525678839387207247188442429978054181254036118714989260197509100349639681440805824963787106266705100311452858403136166412508081690065016689669863484579081148548424737873231834361658028829336197976763615056424505154282408010933687850224617779411577314799461178356053665580314735195100850809099582858766159032471899428045044007373265328590542840776275578844873172169690273046702242312802484916484381551742271569783585370811677192532324252928567114171208840934759629918163870464578596633263207143880734428779212859650104340091882946738240311522983013839060209817719748083937375106804148207996238125202053627468343252323415010168659592384632226989318935552553942432370139129226227365804111901967716114383010227801284834550477523571777907309961053243884858693832414631162802022750555807168914443378979446100678306184747358072287840889701615283404063198728063948773608386559763932925906697697769184916168400558026593120512709887518535086679838608872710122336385726158781227736056241121381662064966445451327668894997425301965380483875500287611128691608685606001104721243737860768388371260667736695791036997288365944401163686795296840318592870198707685018258832138736533504 >>> (16*n)) % 65536 : ℕ) : ℤ) - 32768

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem ch2 : check (start f2) 692 = true := by decide +kernel
theorem ch3 : check (test 1 f1 f2 f3) 691 = true := by decide +kernel
theorem ch4 : check (test 2 f2 f3 f4) 690 = true := by decide +kernel
theorem ch5 : check (test 3 f3 f4 f5) 689 = true := by decide +kernel
theorem negative : f5 688 = -8 := by decide +kernel

end Andrews.Witness

namespace Andrews
open PowerSeries Witness

/-- Exact negative coefficient for m=5. Each supplied identity is used via the
coefficient maps, and the finite integer calculations are checked in the kernel. -/
theorem five_exact
    (one : F 1 = X * geom 1 ^ 2)
    (two : F 2 = geom 1 ^ 2 - L)
    (recur : ∀ m : ℕ, 1 ≤ m →
      X*(1-X^(2*m))*(F m + F (m+2)) = (X^2+1-2*X^(2*m+1))*F (m+1)) :
    coeff 688 (F 5) = -8 := by
  have h1 (n : ℕ) (_ : n < 691) : coeff n (F 1) = f1 n := by
    rw [one,show X * geom 1 ^ 2 = X ^ 1 * geom 1 ^ 2 by rw [pow_one], coeff_X_pow_mul',geom_sq,f1]
    split <;> omega
  have h2 (n : ℕ) (hn : n < 692) : coeff n (F 2) = f2 n := by
    have hc := check_sound ch2 n hn
    rw [start,decide_eq_true_eq,divisorCount_exact (by omega) (by omega)] at hc
    rw [two,map_sub,geom_sq,L_coeff,hc]
  have h3 := apply_rule (recur 1 (by decide)) (by decide) h1 h2 ch3
  have h4 := apply_rule (recur 2 (by decide)) (by decide)
    (fun i hi => h2 i (by omega)) h3 ch4
  have h5 := apply_rule (recur 3 (by decide)) (by decide)
    (fun i hi => h3 i (by omega)) h4 ch5
  exact (h5 688 (by decide)).trans negative

theorem five
    (one : F 1 = X * geom 1 ^ 2)
    (two : F 2 = geom 1 ^ 2 - L)
    (recur : ∀ m : ℕ, 1 ≤ m →
      X*(1-X^(2*m))*(F m + F (m+2)) = (X^2+1-2*X^(2*m+1))*F (m+1)) :
    coeff 688 (F 5) < 0 := by
  rw [five_exact one two recur]
  decide

end Andrews

end FivePart

section LambertPart

namespace Andrews

noncomputable def lambert (q : ℂ) := ∑' n : ℕ, q^n / (1-q^(2*n+1))
end Andrews

end LambertPart

section LEvalPart

namespace Andrews
open PowerSeries Finset

/-- The Lambert expansion is absolutely summable on the open disk. The rows
are the finite formal coefficients and the columns are geometric series. -/
theorem L_hasSum (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => ((coeff n L : ℤ) : ℂ)*q^n) (lambert q) := by
  let e (n : ℕ × ℕ) := if n.2 ≤ n.1 ∧ 2*n.2+1 ∣ n.1-n.2 then q^n.1 else 0
  let M (n : ℕ × ℕ) := if n.2 ≤ n.1 then ‖q‖^n.1 else 0
  have hr : ‖(‖q‖ : ℝ)‖ < 1 := by simpa using hq
  have row (n : ℕ) : HasSum (fun i => M (n,i)) (((n:ℝ)+1)*‖q‖^n) := by
    have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (f := fun i => M (n,i)) (s := range (n+1)) (by
      intro i hi
      have : n < i := by simpa using hi
      simp [M,this.not_ge])
    have hv : ∑ i ∈ range (n+1), M (n,i) = ((n:ℝ)+1)*‖q‖^n := by
      calc
        _ = ∑ _i ∈ range (n+1), ‖q‖^n :=
          sum_congr rfl (fun i hi => ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hi)))
        _ = _ := by simp
    rwa [hv] at hs
  have hM : Summable M := by
    apply (summable_prod_of_nonneg (f := M) (by
      intro p
      change 0 ≤ M p
      unfold M
      split <;> positivity)).mpr
    refine ⟨fun n => (row n).summable, ?_⟩
    simp_rw [fun n => (row n).tsum_eq]
    simpa [add_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
        (summable_geometric_of_norm_lt_one hr)
  have he : Summable e := Summable.of_norm_bounded hM (by
    rintro ⟨n,i⟩
    simp only [M,e]
    by_cases hle : i ≤ n
    · rw [ite_eq_left hle]
      split <;> simp [pow_nonneg]
    · simp [hle])
  have hrow (n : ℕ) : HasSum (fun i => e (n,i)) (((coeff n L : ℤ) : ℂ)*q^n) := by
    rw [L,coeff_mk,map_sum,Int.cast_sum,Finset.sum_mul]
    have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (f := fun i => e (n,i)) (s := range (n+1)) (by
      intro i hi
      have : n < i := by simpa using hi
      simp [e,this.not_ge])
    refine (sum_congr (s₁ := range (n+1)) (s₂ := range (n+1)) rfl ?_ : (∑ i ∈ range (n+1), e (n,i)) =
      ∑ i ∈ range (n+1), ((coeff n (X ^ i * geom (2*i+1)) : ℤ) : ℂ) * q^n) ▸ hs
    intro i hi
    have hle := Nat.lt_succ_iff.mp (mem_range.mp hi)
    simp [coeff_X_pow_mul',geom,hle,e,ite_mul]
  have hcol (i : ℕ) : HasSum (fun n => e (n,i)) (q^i/(1-q^(2*i+1))) := by
    let g := fun k : ℕ => i + (2*i+1)*k
    have hi : Function.Injective g := by
      intro a b h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*i+1) (Nat.add_left_cancel h)
    apply (hi.hasSum_iff (f := fun n => e (n,i)) (by
      intro n hn
      simp only [e]
      apply ite_eq_right
      rintro ⟨hni,k,hk⟩
      exact hn ⟨k,by unfold g; omega⟩)).mp
    have hq' : ‖q^(2*i+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hs := (hasSum_geometric_of_norm_lt_one hq').mul_left (q^i)
    have heq : (fun n => e (n,i)) ∘ g = fun k => q^i*(q^(2*i+1))^k := by
      ext k : 1
      simp [Function.comp,e,g,pow_add,pow_mul]
    rw [heq,div_eq_mul_inv]
    exact hs
  have h := ((Equiv.prodComm ℕ ℕ).hasSum_iff (f := e)).mpr he.hasSum
  have hv := (h.prod_fiberwise hcol).tsum_eq
  unfold lambert
  rw [hv]
  exact he.hasSum.prod_fiberwise hrow

end Andrews

end LEvalPart

section EvalPart

namespace Andrews
open PowerSeries Finset

/-- Absolute evaluation of a formal series at a complex argument. -/
def Ev (q : ℂ) (f : PowerSeries ℤ) (x : ℂ) : Prop :=
  HasSum (fun n : ℕ => ((coeff n f : ℤ) : ℂ)*q^n) x

variable {q : ℂ} {f g : PowerSeries ℤ} {x y : ℂ}

theorem Ev.add (hf : Ev q f x) (hg : Ev q g y) : Ev q (f+g) (x+y) := by
  unfold Ev at *
  simpa only [map_add,Int.cast_add, add_mul] using hf.add hg

theorem Ev.sub (hf : Ev q f x) (hg : Ev q g y) : Ev q (f-g) (x-y) := by
  unfold Ev at *
  simpa only [map_sub,Int.cast_sub, sub_mul] using hf.sub hg

theorem Ev.mul (hf : Ev q f x) (hg : Ev q g y) : Ev q (f*g) (x*y) := by
  unfold Ev at *
  have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    hf.summable.norm hg.summable.norm
  rw [hf.tsum_eq, hg.tsum_eq] at he
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm
    hf.summable.norm hg.summable.norm).of_norm.hasSum
  rw [← he] at hs
  refine hs.congr_fun ?_
  intro n
  rw [coeff_mul,Int.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have he : k.1+k.2=n := by simpa using hk
  rw [Int.cast_mul,← he,pow_add]
  ring

theorem ev_one (q : ℂ) : Ev q 1 1 := by
  unfold Ev
  apply (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun
  intro n
  by_cases hn : n = 0 <;> simp [coeff_one,hn]

theorem ev_X (q : ℂ) : Ev q X q := by
  unfold Ev
  apply (hasSum_ite_eq (1:ℕ) q).congr_fun
  intro n
  by_cases hn : n = 1 <;> simp [coeff_X,hn]

theorem Ev.pow (hf : Ev q f x) (n : ℕ) : Ev q (f^n) (x^n) := by
  induction n with
  | zero => simpa using ev_one q
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hf

theorem ev_geom (q : ℂ) (hq : ‖q‖ < 1) (d : ℕ) (hd : 0 < d) :
    Ev q (geom d) (1 / (1-q^d)) := by
  unfold Ev
  have hi : Function.Injective (fun i => d*i) := by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left hd h
  apply (hi.hasSum_iff (f := fun n : ℕ => ((coeff n (geom d) : ℤ) : ℂ)*q^n) (by
    intro i hi
    have hdv : ¬ d ∣ i := fun ⟨k,hk⟩ => hi ⟨k,hk.symm⟩
    simp [geom,hdv])).mp
  have hq' : ‖q^d‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hd.ne'
  rw [one_div]
  apply (hasSum_geometric_of_norm_lt_one hq').congr_fun
  intro i
  simp [geom,pow_mul]

/-- A nonnegative coefficient sequence is bounded on each circle by its value
on the positive axis. -/
theorem radial (m : ℕ) (h : ∀ n, 0 ≤ cCoeff 2 m n) {q x y : ℂ}
    (hx : Ev q (F m) x) (hy : Ev (‖q‖:ℂ) (F m) y) : ‖x‖ ≤ ‖y‖ := by
  unfold Ev at hx hy
  let f := fun n : ℕ => ((coeff n (F m) : ℤ) : ℂ) * q ^ n
  have he : y = ((∑' n, ‖f n‖ : ℝ) : ℂ) := by
    rw [← hy.tsum_eq, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    have hn : 0 ≤ (cCoeff 2 m n : ℝ) := by exact_mod_cast h n
    have hc : ‖(cCoeff 2 m n : ℂ)‖ = (cCoeff 2 m n : ℝ) := by
      simpa using Complex.norm_of_nonneg hn
    simp only [f,F,coeff_mk,norm_mul,norm_pow,hc,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_intCast]
  rw [he, Complex.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _), ← hx.tsum_eq]
  exact norm_tsum_le_tsum_norm hx.summable.norm

end Andrews

end EvalPart

section LimitPart

namespace Andrews

/-- The Lambert summands have a geometric majorant on each circle. -/
private theorem lambert_le (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖q^n / (1-q^(2*n+1))‖ ≤ ‖q‖^n / (1-‖q‖) := by
  rw [norm_div, norm_pow]
  apply div_le_div_of_nonneg_left (by positivity) (by linarith)
  have he := norm_sub_norm_le (1 : ℂ) (q^(2*n+1))
  rw [norm_one,norm_pow] at he
  exact le_trans (sub_le_sub_left (pow_le_of_le_one (norm_nonneg q) hq.le (by omega : 2*n+1 ≠ 0)) _) he

theorem lambert_hasSum (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => q ^ n / (1 - q ^ (2*n+1))) (lambert q) := by
  have hg := (hasSum_geometric_of_lt_one (norm_nonneg q) hq).div_const (1-‖q‖)
  exact (Summable.of_norm_bounded hg.summable (lambert_le q hq)).hasSum

private theorem lambert_weighted (q : ℂ) (hq : ‖q‖ < 1) :
    (1-‖q‖)^2 * ‖lambert q‖ ≤ 1 := by
  have hg := (hasSum_geometric_of_lt_one (norm_nonneg q) hq).div_const (1-‖q‖)
  have hsum := (lambert_hasSum q hq).summable.norm
  have hp : 0 < 1 - ‖q‖ := by linarith
  have hl : ‖lambert q‖ ≤ (1-‖q‖)⁻¹ / (1-‖q‖) := by
    rw [← hg.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum (lambert_le q hq) hg.summable)
  calc
    _ ≤ (1-‖q‖)^2 * ((1-‖q‖)⁻¹ / (1-‖q‖)) := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
    _ = 1 := by field_simp

/-- Bound a recurrence step on the positive axis. -/
private theorem axisStep {r : ℝ} (h0 : 1/2 ≤ r) (h1 : r < 1)
    {n : ℕ} (hn : n ≠ 0) {A B C : ℂ}
    (h : (1-(r:ℂ)^n)*(A+C) = ((r:ℂ) + (r:ℂ)⁻¹ - 2*(r:ℂ)^n)*B) :
    ‖C‖ ≤ ‖A‖ + 4 * ‖B‖ := by
  have hr : 0 < r := by linarith
  have hx := pow_le_of_le_one hr.le h1.le hn
  have hd : 0 < 1-r^n := by linarith
  have hr1 : 1 ≤ r⁻¹ := by rw [← one_div,le_div_iff₀ hr];linarith
  have hr2 : r⁻¹ ≤ 3-2*r := by
    rw [← one_div,div_le_iff₀ hr]
    nlinarith [mul_nonneg (show 0 ≤ 2*r-1 by linarith) (show 0 ≤ 1-r by linarith)]
  have hden : ‖1-(r:ℂ)^n‖ = 1-r^n := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow] using
      Complex.norm_of_nonneg hd.le
  have hnum : ‖(r:ℂ) + (r:ℂ)⁻¹ - 2*(r:ℂ)^n‖ = r+r⁻¹-2*r^n := by
    have ha : 0 ≤ r+r⁻¹-2*r^n := by linarith
    simpa using Complex.norm_of_nonneg ha
  have he := congrArg norm h
  rw [norm_mul,norm_mul,hden,hnum] at he
  have hs : ‖A+C‖ ≤ 4*‖B‖ := by
    apply le_of_mul_le_mul_left _ hd
    rw [he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hm := norm_sub_le (A+C) A
  rw [add_sub_cancel_left] at hm
  linarith

theorem axisBound (F : ℕ → ℂ → ℂ)
    (h1 : ∀ q : ℂ, 1/2 ≤ ‖q‖ → ‖q‖ < 1 → F 1 q = q / (1-q)^2)
    (h2 : ∀ q : ℂ, 1/2 ≤ ‖q‖ → ‖q‖ < 1 → F 2 q = 1 / (1-q)^2 - lambert q)
    (hr : ∀ (m : ℕ), 1 ≤ m → ∀ q : ℂ, 1/2 ≤ ‖q‖ → ‖q‖ < 1 →
      (1-q^(2*m))*(F m q + F (m+2) q) = (q + q⁻¹ - 2*q^(2*m))*F (m+1) q)
    (r : ℝ) (hr0 : 1/2 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (1-r)^2 * ‖F (n+1) (r:ℂ)‖ ≤ 5^(n+1) := by
  have hd : 0 < 1-r := by linarith
  have hn := Complex.norm_of_nonneg (by linarith : 0 ≤ r)
  have hk : ‖1-(r:ℂ)‖ = 1-r := by simpa using Complex.norm_of_nonneg hd.le
  have ha : 1/2 ≤ ‖(r:ℂ)‖ := by rwa [hn]
  have hb : ‖(r:ℂ)‖ < 1 := by rwa [hn]
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [h1 _ ha hb, norm_div,norm_pow,hn,hk,mul_div_cancel₀ _ (pow_ne_zero _ hd.ne')]
    norm_num
    linarith
  | one =>
    rw [h2 _ ha hb]
    have hL := lambert_weighted _ hb
    rw [hn] at hL
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _))
    rw [mul_add,norm_div,norm_one,norm_pow,hk,mul_div_cancel₀ _ (pow_ne_zero _ hd.ne')]
    norm_num
    linarith
  | more n ih ih' =>
    have hs := axisStep hr0 hr1 (by omega : 2*(n+1) ≠ 0) (hr (n+1) (by omega) _ ha hb)
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg (1-r))).trans (by
      rw [show 5^(n+2+1) = (5:ℝ)^(n+1)*5*5 by ring]
      rw [show 5^(n+1+1) = (5:ℝ)^(n+1)*5 by ring] at ih'
      nlinarith [show 0 ≤ (5:ℝ)^(n+1) by positivity])

/-- Radial dominance and the three relations force a uniform weighted bound. -/
theorem comparisonBound (F : ℕ → ℂ → ℂ)
    (h1 : ∀ q : ℂ, 1/2 ≤ ‖q‖ → ‖q‖ < 1 → F 1 q = q / (1-q)^2)
    (h2 : ∀ q : ℂ, 1/2 ≤ ‖q‖ → ‖q‖ < 1 → F 2 q = 1 / (1-q)^2 - lambert q)
    (hr : ∀ (m : ℕ), 1 ≤ m → ∀ q : ℂ, 1/2 ≤ ‖q‖ → ‖q‖ < 1 →
      (1-q^(2*m))*(F m q + F (m+2) q) = (q + q⁻¹ - 2*q^(2*m))*F (m+1) q)
    (m : ℕ) (hm : 1 ≤ m)
    (hdom : ∀ q : ℂ, 1/2 ≤ ‖q‖ → ‖q‖ < 1 → ‖F m q‖ ≤ ‖F m (‖q‖:ℂ)‖) :
    ∃ C : ℝ, ∀ q : ℂ, 1/2 ≤ ‖q‖ → ‖q‖ < 1 → (1-‖q‖)^2 * ‖F m q‖ ≤ C := by
  refine ⟨5^m,?_⟩
  intro q hq0 hq1
  apply le_trans (mul_le_mul_of_nonneg_left (hdom q hq0 hq1) (sq_nonneg _))
  simpa only [Nat.sub_add_cancel hm] using axisBound F h1 h2 hr ‖q‖ hq0 hq1 (m-1)

end Andrews

end LimitPart

section ValuesPart

namespace Andrews
open PowerSeries
noncomputable section
set_option maxHeartbeats 1200000

theorem Ev.unique {q x y : ℂ} {f : PowerSeries ℤ}
    (hx : Ev q f x) (hy : Ev q f y) : x = y :=
  HasSum.unique hx hy

private theorem drop_X {q x : ℂ} {f : PowerSeries ℤ}
    (hq : q ≠ 0) (hx : Ev q (X*f) x) : ∃ y, Ev q f y := by
  unfold Ev at *
  have h := ((hasSum_nat_add_iff' 1).mpr hx).div_const q
  refine ⟨_,h.congr_fun ?_⟩
  intro n
  rw [show X * f = X^1 * f by rw [pow_one],coeff_X_pow_mul f 1 n, pow_succ,
    ← mul_assoc,mul_div_cancel_right₀ _ hq]

private theorem ev_recur_op (q : ℂ) (m : ℕ) :
    Ev q (X^2+1-2*X^(2*m+1)) (q^2+1-2*q^(2*m+1)) := by
  have e2 : Ev q 2 2 := by simpa only [one_add_one_eq_two] using (ev_one q).add (ev_one q)
  exact (((ev_X q).pow 2).add (ev_one q)).sub (e2.mul ((ev_X q).pow _))

private theorem init1 (q : ℂ) (hq : ‖q‖ < 1) : Ev q (F 1) (q/(1-q)^2) := by
  rw [one]
  simpa only [pow_one,div_pow,one_pow,mul_one_div] using
    (ev_X q).mul ((ev_geom q hq 1 (by decide)).pow 2)

private theorem init2 (q : ℂ) (hq : ‖q‖ < 1) : Ev q (F 2) (1/(1-q)^2-lambert q) := by
  rw [two]
  have hl : Ev q L (lambert q) := L_hasSum q hq
  simpa only [pow_one,div_pow,one_pow] using ((ev_geom q hq 1 (by decide)).pow 2).sub hl

/-- The formal recurrence gives absolute convergence by induction at every
nonzero argument in the open unit disk. -/
theorem exists_eval (q : ℂ) (hn : q ≠ 0) (hq : ‖q‖ < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ x, Ev q (F m) x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | _ | n
    · omega
    · exact ⟨_,init1 q hq⟩
    · exact ⟨_,init2 q hq⟩
    obtain ⟨x,hx⟩ := ih (n+1) (by omega) (by omega)
    obtain ⟨y,hy⟩ := ih (n+2) (by omega) (by omega)
    have h := (ev_geom q hq (2*(n+1)) (by omega)).mul ((ev_recur_op q (n+1)).mul hy)
    rw [← recur _ (by omega),show geom (2*(n+1)) * (X*(1-X^(2*(n+1)))*(F (n+1)+F (n+1+2))) =
        geom (2*(n+1))*(1-X^(2*(n+1))) * (X*(F (n+1)+F (n+1+2))) by ring,
        geom_mul_one_sub _ (by omega),one_mul] at h
    obtain ⟨v,hv⟩ := drop_X hn h
    exact ⟨_,by simpa only [add_sub_cancel_left] using hv.sub hx⟩

def value (m : ℕ) (q : ℂ) := ∑' n : ℕ, (cCoeff 2 m n : ℂ)*q^n

theorem ev_value (m : ℕ) (hm : 1 ≤ m) (q : ℂ) (h : 1/2 ≤ ‖q‖) (hq : ‖q‖ < 1) :
    Ev q (F m) (value m q) := by
  obtain ⟨x,hx⟩ := exists_eval q (norm_pos_iff.mp (by linarith)) hq m hm
  unfold Ev at *
  simpa only [value,F,coeff_mk] using hx.summable.hasSum

theorem v1 (q : ℂ) (h : 1/2 ≤ ‖q‖) (hq : ‖q‖ < 1) :
    value 1 q = q / (1-q)^2 := (ev_value 1 le_rfl q h hq).unique (init1 q hq)
theorem v2 (q : ℂ) (h : 1/2 ≤ ‖q‖) (hq : ‖q‖ < 1) :
    value 2 q = 1 / (1-q)^2 - lambert q := (ev_value 2 (by decide) q h hq).unique (init2 q hq)

theorem vr (m : ℕ) (hm : 1 ≤ m) (q : ℂ) (h : 1/2 ≤ ‖q‖) (hq : ‖q‖ < 1) :
    (1-q^(2*m))*(value m q + value (m+2) q) =
      (q + q⁻¹ - 2*q^(2*m))*value (m+1) q := by
  have a := ((ev_X q).mul ((ev_one q).sub ((ev_X q).pow (2*m)))).mul
    ((ev_value m hm q h hq).add (ev_value (m+2) (by omega) q h hq))
  rw [recur m hm] at a
  have eq := a.unique ((ev_recur_op q m).mul (ev_value (m+1) (by omega) q h hq))
  have nz : q ≠ 0 := norm_pos_iff.mp (by linarith)
  field_simp
  rw [pow_succ q (2*m)] at eq
  linear_combination eq

theorem negative_five : cCoeff 2 5 688 = -8 := by
  simpa only [F,coeff_mk] using five_exact one two recur

theorem positive_bound (m : ℕ) (hm : 1 ≤ m) (hp : ∀ n, 0 ≤ cCoeff 2 m n) :
    ∃ C : ℝ, ∀ q : ℂ, 1/2 ≤ ‖q‖ → ‖q‖ < 1 → (1-‖q‖)^2 * ‖value m q‖ ≤ C := by
  apply comparisonBound value v1 v2 vr m hm
  intro q h hq
  apply radial m hp (ev_value m hm q h hq)
  exact ev_value m hm _ (by simpa using h) (by simpa using hq)
end
end Andrews

end ValuesPart

section AnalyticPart

/-!
# Growth on a sequence approaching −1

We rearrange the odd-factor Lambert series by the smaller factor.
For odd x take p = x^8, r = exp(−1/(p² x⁴)) and q = −r exp(π i/p).
In each p-term block one index has the same phase and positive weight.
The first such index alone contributes at least p x⁴ / 2. The remaining
indices of all blocks cost at most 32 e p x³ in norm. Four iterations of
the recurrence then defeat every fixed multiple of (1 − r)⁻².

Neither primality of p nor an asymptotic expansion is required.
-/
/-! ## Splitting the odd-factor sum along its diagonal -/
namespace Andrews
noncomputable section
set_option maxHeartbeats 1000000
open Finset

def termD (n : ℕ) := 2*n*(n+1)
def kernel (q : ℂ) (n : ℕ) := q^termD n * ((1+q^(2*n+1))/(1-q^(2*n+1)))

theorem split_odd (q : ℂ) (hq : ‖q‖ < 1) : HasSum (kernel q) (lambert q) := by
  let f (z : ℕ × ℕ) := q^(z.1 + (2*z.1+1)*z.2)
  let g (k : ℕ) (z : ℕ × ℕ) := if z.1+k ≤ z.2 then f z else 0
  have hs : Summable (fun z : ℕ × ℕ => ‖q‖^z.1*‖q‖^z.2) :=
    let h := summable_geometric_of_lt_one (norm_nonneg q) hq
    h.mul_of_nonneg h (fun i => by positivity) (fun i => by positivity)
  have hf : Summable f := by
    apply hs.of_norm_bounded
    rintro ⟨a,b⟩
    simp only [f,norm_pow,← pow_add]
    apply pow_le_pow_of_le_one (norm_nonneg _) hq.le
    nlinarith
  have hg (k : ℕ) : Summable (g k) := by
    apply hf.norm.of_norm_bounded
    intro z
    unfold g
    split
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (f z)
  have hk (n : ℕ) : ‖q^(2*n+1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  have hv : lambert q = ∑' z, f z := by
    rw [hf.tsum_prod]
    apply tsum_congr
    intro n
    simp only [f,pow_add q n,pow_mul q (2*n+1)]
    rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (hk n),div_eq_mul_inv]
  have hgk (n k : ℕ) :
      (∑' j, g k (n,j)) = q^(n+(2*n+1)*(n+k))/(1-q^(2*n+1)) := by
    rw [← ((hg k).prod_factor n).sum_add_tsum_nat_add (n+k)]
    rw [sum_eq_zero (fun j hj => by simp [g,not_le.mpr (mem_range.mp hj)]), zero_add]
    have step (j : ℕ) : g k (n,j+(n+k)) = q^(n+(2*n+1)*(n+k))*(q^(2*n+1))^j := by
      simp only [g,Nat.le_add_left,ite_true,f,←pow_mul,←pow_add]
      congr 1; ring
    simp_rw [step]
    rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (hk n),div_eq_mul_inv]
  have hswap : Summable (fun z => g 1 (Equiv.prodComm ℕ ℕ z)) := (hg 1).comp_injective (Equiv.prodComm ℕ ℕ).injective
  have he : f = (fun z => g 0 z + g 1 (Equiv.prodComm ℕ ℕ z)) := by
    funext ⟨i,j⟩
    by_cases h : i ≤ j
    · simp [g,h,show ¬j+1 ≤ i by omega]
    · simp [g,h,show j+1 ≤ i by omega,f,show j+(2*j+1)*i = i+(2*i+1)*j by ring]
  rw [hv, he]
  dsimp only
  rw [ (hg 0).tsum_add hswap, Equiv.tsum_eq, (hg 0).tsum_prod, (hg 1).tsum_prod]
  convert ((hg 0).prod.hasSum.add (hg 1).prod.hasSum) using 1
  funext n
  rw [hgk,hgk]
  unfold kernel termD
  rw [show n+(2*n+1)*(n+0) = 2*n*(n+1) by ring,
      show n+(2*n+1)*(n+1) = 2*n*(n+1)+(2*n+1) by ring,pow_add]
  ring
end
end Andrews

/-! ## Spacing of the root phases -/
namespace Andrews
noncomputable section
set_option maxHeartbeats 1200000
open Finset

open Real
def phase (p : ℕ) := -Complex.exp (Complex.I * ((π / p : ℝ) : ℂ))

theorem norm_phase (p : ℕ) : ‖phase p‖ = 1 := by
  unfold phase
  rw [norm_neg,mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem phase_near (p : ℕ) (_hp : 0 < p) : ‖phase p+1‖ ≤ π / p := by
  unfold phase
  rw [neg_add_eq_sub,norm_sub_rev]
  simpa [Real.norm_eq_abs,abs_of_pos (show 0 < π / (p:ℝ) by positivity)]
    using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := π / p))

theorem phase_pow (p h : ℕ) (hp : p = 2*h+1) (j : ℕ) :
    phase p ^ (2*j+1) = Complex.exp
      (Complex.I * (((2*((j:ℝ)-h)*π / p : ℝ)) : ℂ)) := by
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hp'' : (p:ℂ) = 2*h+1 := by exact_mod_cast hp
  unfold phase
  rw [neg_pow,show (-1:ℂ)^(2*j+1) = -1 by rw [pow_succ,pow_mul]; simp,
    ← Complex.exp_nat_mul]
  have he : Complex.I * (((2*((j:ℝ)-h)*π / p : ℝ)) : ℂ) =
      ((2*j+1 : ℕ) : ℂ)*(Complex.I * ((π / p : ℝ) : ℂ)) - (π : ℂ) * Complex.I := by
    push_cast
    field_simp
    rw [hp'']; ring
  rw [he,Complex.exp_sub,Complex.exp_pi_mul_I]; ring

theorem phase_one (p h : ℕ) (hp : p = 2*h+1) : phase p ^ p = 1 := by
  rw [show phase p^p = phase p^(2*h+1) by congr 1,phase_pow p h hp h]
  simp

theorem phase_gap (p h : ℕ) (hp : p=2*h+1) (j : ℕ) (hj : j < p) :
    4*|(j:ℝ)-h|/p ≤ ‖1 - phase p ^ (2*j+1)‖ := by
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [phase_pow p h hp j,norm_sub_rev,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  rw [show 2*((j:ℝ)-h)*π/p/2 = ((j:ℝ)-h)*π/p by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hb : 2*|(j:ℝ)-h| ≤ p := by
    rw [← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul,abs_le]
    constructor <;> linarith [show (p:ℝ) = 2*h+1 by exact_mod_cast hp,
      show (j:ℝ)+1 ≤ p by exact_mod_cast hj, Nat.cast_nonneg (α := ℝ) j]
  have hb' : |((j:ℝ)-h)*π/p| ≤ π/2 := by
    rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos hp']
    field_simp
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hb') (by norm_num : 0 ≤ (2:ℝ)))
  rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos hp']
  field_simp; linarith

theorem radial_gap (z : ℂ) (hz : ‖z‖=1) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ‖1-z‖ ≤ 2*‖1-(r:ℂ)*z‖ := by
  have hd : ‖(r:ℂ)*z-z‖ = 1-r := by
    rw [←sub_one_mul,norm_mul,hz,mul_one,←Complex.ofReal_one,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    ring
  have hl := norm_sub_norm_le (1:ℂ) ((r:ℂ)*z)
  rw [norm_one,norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at hl
  have ht := dist_triangle (1:ℂ) ((r:ℂ)*z) z
  simp only [dist_eq_norm] at ht
  linarith

end
end Andrews

/-! ## Radial estimates -/
namespace Andrews
noncomputable section
set_option maxHeartbeats 1200000
open Finset
open Real
def rho (p x : ℝ) := exp (-(1/(p^2*x^4)))
def slope (x : ℝ) := exp (-(1/x^2))

theorem exp_gaps (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    t/2 ≤ 1 - exp (-t) ∧ 1 - exp (-t) ≤ t := by
  constructor
  · rw [exp_neg]
    have h := add_one_le_exp t
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 1-t/2 by linarith)]
  · linarith [add_one_le_exp (-t)]

theorem rho_gaps {p x : ℝ} (hp : 1 ≤ p) (hx : 2 ≤ x) :
    1/(2*p^2*x^4) ≤ 1-rho p x ∧ 1-rho p x ≤ 1/(p^2*x^4) := by
  obtain ⟨h,h'⟩ := exp_gaps (1/(p^2*x^4)) (by positivity)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hp) (one_le_pow₀ (by linarith : 1 ≤ x))) |>.trans (by norm_num))
  exact ⟨by rw [show 1/(2*p^2*x^4) = 1/(p^2*x^4)/2 by ring]; exact h, h'⟩

theorem rho_bounds {p x : ℝ} (hp : 1 ≤ p) (hx : 2 ≤ x) :
    1/2 ≤ rho p x ∧ rho p x < 1 := by
  obtain ⟨h,h'⟩ := rho_gaps hp hx
  have hb : (2:ℝ) ≤ p^2*x^4 := by
    calc
      _ ≤ (1:ℝ)^2*2^4 := by norm_num
      _ ≤ p^2*x^4 := by gcongr
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hb
  exact ⟨by linarith, by linarith [show (0:ℝ) < 1/(2*p^2*x^4) by positivity]⟩

theorem slope_sum {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    (∑ i ∈ range n, slope x ^ i) ≤ 2*x^2 := by
  have ha : 0 < slope x := exp_pos _
  have hb : slope x < 1 := by unfold slope; rw [exp_lt_one_iff]; exact neg_neg_of_pos (by positivity)
  have hc : 1/x^2/2 ≤ 1 - slope x :=
    (exp_gaps (1/x^2) (by positivity) (by
      rw [div_le_iff₀ (by positivity : (0:ℝ)<x^2)]
      nlinarith)).1
  refine ((summable_geometric_of_lt_one ha.le hb).sum_le_tsum _
    (fun i _ => by positivity)).trans ?_
  rw [tsum_geometric_of_lt_one ha.le hb, inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - slope x)]
  field_simp at hc
  linarith

theorem rho_kernel_main {p x : ℝ} (hp : 1 ≤ p) (hx : 2 ≤ x)
    (h D : ℕ) (he : (2*h+1:ℝ) = p) (hD : (D:ℝ) ≤ p^2) :
    p*x^4/2 ≤ rho p x ^ D * ((1+rho p x^(2*h+1))/(1-rho p x^(2*h+1))) := by
  have hr := rho_bounds hp hx
  have hr' : 0 < rho p x := by linarith
  have hb : 0 < 1 - rho p x^(2*h+1) :=
    sub_pos.mpr (pow_lt_one₀ hr'.le hr.2 (by omega))
  have hh : 1 - rho p x^(2*h+1) ≤ 1/(p*x^4) := by
    unfold rho; rw [← exp_nat_mul]; push_cast; rw [he]
    have h' := add_one_le_exp (p* -(1/(p^2*x^4)))
    field_simp at h' ⊢
    linarith
  have hd : 1/2 ≤ rho p x ^ D := by
    unfold rho; rw [← exp_nat_mul]
    have hx' : 2 ≤ x^4 := by calc
      _ ≤ (2:ℝ)^4 := by norm_num
      _ ≤ x^4 := by gcongr
    have h' : -(1/2) ≤ (D:ℝ)* -(1/(p^2*x^4)) := by
      field_simp; nlinarith [mul_le_mul_of_nonneg_left hx' (sq_nonneg p)]
    linarith [add_one_le_exp ((D:ℝ)* -(1/(p^2*x^4)))]
  rw [←mul_div_assoc,le_div_iff₀ hb]
  field_simp at hh
  nlinarith [show 0 ≤ rho p x ^ D * rho p x^(2*h+1) by positivity]

theorem rho_kernel_tail {p k j x : ℝ} (hp : 1 ≤ p) (hx : 2 ≤ x) (hk : 0 ≤ k) (hj : 0 ≤ j)
    (n d : ℕ) (hd : (d:ℝ) = 2*(k*p+j)*(k*p+j+1)) (hn : (n:ℝ) = k) :
    rho p x ^ d ≤ exp 1 * slope x ^ n := by
  unfold rho slope
  rw [← exp_nat_mul,← exp_nat_mul,←exp_add,exp_le_exp,hd,hn]
  field_simp
  nlinarith [sq_nonneg (k*p+j-p*x^2),show 0 ≤ j*p*x^2 by positivity, sq_nonneg (k*p+j),
    show 0 ≤ k*p+j by positivity]

end
end Andrews

/-! ## Weight of nonresonant indices in one block -/
namespace Andrews
noncomputable section
set_option maxHeartbeats 800000
open Finset

def weight (h j : ℕ) : ℝ := |(j:ℝ)-h|⁻¹

theorem weight_sum (p h x : ℕ) (hp : p=2*h+1) (hx : p = x^8) (hx' : 2 ≤ x) :
    (∑ j ∈ range p, weight h j) ≤ 16*(x:ℝ) := by
  have hx'' : 2 ≤ (x:ℝ) := by exact_mod_cast hx'
  have hleft : (∑ j ∈ range h, weight h j) = (harmonic h : ℝ) := by
    rw [← sum_range_reflect]
    unfold harmonic
    rw [Rat.cast_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    simp only [weight, Rat.cast_inv,Rat.cast_natCast]
    rw [show h-1-j = h-(j+1) by omega, Nat.cast_sub hj']
    rw [show (h:ℝ) - ↑(j+1) - h = -↑(j+1) by ring, abs_neg,abs_of_nonneg (by positivity)]
  have hright : (∑ j ∈ range h, weight h (h+1+j)) = (harmonic h : ℝ) := by
    unfold harmonic; rw [Rat.cast_sum]
    apply sum_congr rfl
    intro j hj
    simp only [weight, Rat.cast_inv,Rat.cast_natCast]
    rw [show ((h+1+j:ℕ):ℝ)-h = ↑(j+1) by push_cast; ring,abs_of_nonneg (by positivity)]
  rw [show p=h+1+h by omega,sum_range_add,sum_range_succ,hleft,hright,
    show weight h h = 0 by simp [weight]]
  have hh : 0 < h := by
    have h' : 2^8 ≤ x^8 := Nat.pow_le_pow_left hx' _
    omega
  have hl := Real.log_le_log (by positivity : 0 < (h:ℝ))
    (show (h:ℝ) ≤ x^8 by exact_mod_cast (show h ≤ x^8 by omega))
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith [harmonic_le_one_add_log h,Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<x)]

theorem sector_gap (p h k j : ℕ) (hp : p=2*h+1) (hj : j < p) (hne : j ≠ h)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ‖(1+((r:ℂ)*phase p)^(2*(k*p+j)+1))/(1-((r:ℂ)*phase p)^(2*(k*p+j)+1))‖ ≤
      (p:ℝ) * weight h j := by
  let d := 2*(k*p+j)+1
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hj' : 0 < |(j:ℝ)-h| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hpow : phase p^d = phase p^(2*j+1) := by
    rw [show d=p*(2*k)+(2*j+1) by unfold d; ring, pow_add,pow_mul,phase_one p h hp,one_pow,one_mul]
  have hrp : r^d ≤ 1 := pow_le_one₀ hr hr'
  have hz : ‖phase p ^ (2*j+1)‖ = 1 := by rw [norm_pow,norm_phase,one_pow]
  have hl := (phase_gap p h hp j hj).trans
    (radial_gap _ hz (r^d) (by positivity) hrp)
  have hd : 0 < ‖1 - (↑(r^d):ℂ)*phase p^(2*j+1)‖ := by
    linarith [show 0 < 4*|(j:ℝ)-h|/p by positivity]
  change ‖(1+((r:ℂ)*phase p)^d)/(1-((r:ℂ)*phase p)^d)‖ ≤ _
  rw [norm_div,mul_pow,hpow,← Complex.ofReal_pow,div_le_iff₀ hd]
  apply le_trans (norm_add_le _ _)
  rw [norm_one,norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  unfold weight
  field_simp at hl ⊢
  nlinarith

end
end Andrews

/-! ## Projection onto the common phase -/
namespace Andrews
noncomputable section
set_option maxHeartbeats 1200000
open Finset

def probe (p x : ℕ) : ℂ := ↑(rho p x)*phase p

theorem probe_norm (p x : ℕ) : ‖probe p x‖ = rho p x := by
  rw [probe,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < rho p x from Real.exp_pos _)]

theorem resonance (p h k : ℕ) (hp : p=2*h+1) (r : ℝ) :
    (kernel ((r:ℂ)*phase p) (k*p+h) / phase p^termD h).re =
    r^termD (k*p+h)*((1+r^(2*(k*p+h)+1))/(1-r^(2*(k*p+h)+1))) := by
  have hpow : phase p^(2*(k*p+h)+1) = 1 := by
    rw [show 2*(k*p+h)+1 = p*(2*k+1) by rw [hp]; ring,pow_mul,phase_one p h hp,one_pow]
  have hd : phase p^termD (k*p+h) = phase p^termD h := by
    rw [show termD (k*p+h) = p*(2*k*(k*p+2*h+1))+termD h by unfold termD; ring,
      pow_add,pow_mul,phase_one p h hp,one_pow,one_mul]
  have hne : phase p ^ termD h ≠ 0 := by
    have he : ‖phase p ^ termD h‖ = 1 := by rw [norm_pow,norm_phase,one_pow]
    exact norm_ne_zero_iff.mp (by rw [he]; norm_num)
  unfold kernel
  rw [mul_pow,mul_pow,hpow,hd,mul_one,mul_right_comm, mul_div_cancel_right₀ _ hne]
  norm_cast

def project (p h x n : ℕ) : ℝ := (kernel (probe p x) n / phase p ^ termD h).re

theorem project_bound (p h x k j : ℕ) (hp : p = 2*h+1) (hx : 2 ≤ x) (hj : j < p) :
    (if k=0 ∧ j=h then (p:ℝ)*x^4/2 else 0) -
      Real.exp 1 * slope x ^ k * p * weight h j ≤ project p h x (k*p+j) := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hx' : 2 ≤ (x:ℝ) := by exact_mod_cast hx
  obtain ⟨hr,hr'⟩ := rho_bounds hp' hx'
  have hr0 : 0 ≤ rho p x := by linarith
  by_cases he : j = h
  · subst j
    unfold project probe
    rw [resonance p h k hp,show weight h h = 0 by simp [weight],mul_zero,sub_zero]
    split
    · next H =>
        rw [H.1, zero_mul,zero_add]
        exact rho_kernel_main hp' hx' _ _ (by exact_mod_cast hp.symm)
          (by exact_mod_cast (show termD h ≤ p^2 by unfold termD; rw [hp]; nlinarith))
    · have hb := sub_pos.mpr (pow_lt_one₀ hr0 hr' (show 2*(k*p+h)+1 ≠ 0 by omega))
      positivity
  · rw [ite_eq_right (fun h' => he h'.2), zero_sub]
    unfold project
    have hl := Complex.abs_re_le_norm (kernel (probe p x) (k*p+j) / phase p ^ termD h)
    apply (abs_le.mp (hl.trans ?_)).1
    rw [norm_div,norm_pow,norm_phase,one_pow,div_one,kernel,norm_mul,norm_pow,probe_norm]
    rw [mul_assoc _ (p:ℝ)]
    refine mul_le_mul ?_ (sector_gap p h k j hp hj he _ hr0 hr'.le) (norm_nonneg _)
      (by have : 0 < slope x := Real.exp_pos _; positivity)
    refine rho_kernel_tail (k := k) (j := j) hp' hx' (by positivity) (by positivity) _ _ ?_ rfl
    unfold termD; push_cast; ring

end
end Andrews

/-! ## Summing over blocks -/
namespace Andrews
noncomputable section
set_option maxHeartbeats 1200000
open Finset Filter

theorem block_sum (f : ℕ → ℝ) (n p : ℕ) :
    (∑ i ∈ range (n*p), f i) = ∑ k ∈ range n, ∑ j ∈ range p, f (k*p+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem project_partial (p h x n : ℕ) (hp : p=2*h+1) (hxp : p=x^8) (hx : 2 ≤ x)
    (hlarge : 128*Real.exp 1 ≤ (x:ℝ)) (hn : 0<n) :
    (p:ℝ)*x^4/4 ≤ ∑ i ∈ range (n*p), project p h x i := by
  rw [block_sum]
  refine le_trans ?_ (sum_le_sum (s:=range n) (fun k _ =>
    sum_le_sum (s:=range p) (fun j hj => project_bound p h x k j hp hx (mem_range.mp hj))))
  simp only [sum_sub_distrib,←mul_sum]
  have hh : h ∈ range p := mem_range.mpr (by omega)
  have h0 : 0 ∈ range n := mem_range.mpr hn
  simp_rw [ite_and,sum_ite_irrel,sum_const_zero]
  simp only [sum_ite_eq', ite_true, hh,h0]
  rw [←sum_mul,←sum_mul,←mul_sum]
  have hw := weight_sum p h x hp hxp hx
  have hs := slope_sum (x:=x) (by exact_mod_cast hx) n
  have hint : 0 ≤ ∑ j ∈ range p, weight h j := sum_nonneg (fun _ _ => by unfold weight; positivity)
  have hle : Real.exp 1 * (∑ i ∈ range n, slope x ^ i) * p * (∑ j ∈ range p, weight h j) ≤
             Real.exp 1 * (2*(x:ℝ)^2) * p * (16*x) := by gcongr
  linarith [mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (p:ℝ)*x^3 by positivity)]

theorem lambert_big (p h x : ℕ) (hp : p=2*h+1) (hxp : p=x^8) (hx : 2 ≤ x)
    (hlarge : 128*Real.exp 1 ≤ (x:ℝ)) :
    (p:ℝ)*x^4/4 ≤ ‖lambert (probe p x)‖ := by
  have hq : ‖probe p x‖ < 1 := by
    rw [probe_norm]
    exact (rho_bounds (by exact_mod_cast (show 1 ≤ p by omega)) (by exact_mod_cast hx)).2
  have hp' : 0 < p := by omega
  have hm : Tendsto (fun n : ℕ => n*p) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right i hp') tendsto_id
  let d := phase p ^ termD h
  have hd : ‖d‖ = 1 := by unfold d; rw [norm_pow,norm_phase,one_pow]
  have hs := ((split_odd _ hq).div_const d).tendsto_sum_nat
  have ht := (Complex.continuous_re.tendsto _).comp (hs.comp hm)
  have hb : (p:ℝ)*x^4/4 ≤ (lambert (probe p x)/d).re := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [Function.comp_apply,Complex.re_sum]
    exact project_partial p h x n hp hxp hx hlarge hn
  have hu := Complex.re_le_norm (lambert (probe p x)/d)
  rw [norm_div,hd,div_one] at hu
  exact hb.trans hu

end
end Andrews

/-! ## Growth forced by the recurrence -/
namespace Andrews
noncomputable section
set_option maxHeartbeats 1200000
open Finset

theorem sub_even_power_le (q : ℂ) (hq : ‖q‖ ≤ 1) (j : ℕ) :
    ‖1-q^(2*j)‖ ≤ 2*(j:ℝ)*‖q+1‖ := by
  have hadd : ‖q-1‖ ≤ 2 := by
    have h := norm_sub_le q 1
    rw [norm_one] at h; linarith
  have hsq : ‖1-q^2‖ ≤ 2*‖q+1‖ := by
    rw [norm_sub_rev,show q^2-1 = (q-1)*(q+1) by ring,norm_mul]
    gcongr
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 1-q^(2*(j+1)) = (1-q^(2*j))+q^(2*j)*(1-q^2) by rw [Nat.mul_succ,pow_add]; ring]
    apply le_trans (norm_add_le _ _)
    rw [norm_mul,norm_pow]
    push_cast
    have hk := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg q) hq (n:=2*j))
      (norm_nonneg (1-q^2))
    linarith

theorem grow_step (q A B C : ℂ) (j : ℕ) (D : ℝ) (hD : 1 ≤ D)
    (hq : ‖q‖ ≤ 1) (hq' : 1/2 ≤ ‖q‖) (hle : ‖A‖ ≤ ‖B‖)
    (hu : 16*D*(j+1)*‖q+1‖ ≤ 1)
    (hr : (1-q^(2*j))*(A+C) = (q+q⁻¹-2*q^(2*j))*B) :
    D*‖B‖ ≤ ‖C‖ := by
  have hu' : 16*((j:ℝ)+1)*‖q+1‖ ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hD (show 0 ≤ 16*((j:ℝ)+1)*‖q+1‖ by positivity)]
  have hi : ‖q⁻¹+1‖ ≤ 2*‖q+1‖ := by
    have hne : q ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [show q⁻¹+1 = q⁻¹*(q+1) by rw [mul_add,inv_mul_cancel₀ hne,mul_one,add_comm], norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖q‖)).mpr
      (by linarith)) (norm_nonneg _)
  have hc : 1 ≤ ‖q+q⁻¹-2*q^(2*j)‖ := by
    let z := q+q⁻¹-2*q^(2*j)
    have h := norm_add_le ((q+1)+(q⁻¹+1)) (2*(1-q^(2*j)))
    rw [show (q+1)+(q⁻¹+1)+2*(1-q^(2*j)) = z + 4 by unfold z; ring, norm_mul,Complex.norm_ofNat] at h
    have h'' := norm_sub_norm_le (4:ℂ) (z+4)
    rw [show (4:ℂ)-(z+4) = -z by ring,norm_neg,Complex.norm_ofNat] at h''
    change 1 ≤ ‖z‖
    linarith [norm_add_le (q+1) (q⁻¹+1), sub_even_power_le q hq j, norm_nonneg (q+1),
      show 0 ≤ (j:ℝ)*‖q+1‖ by positivity]
  by_contra! hn
  have hb : 0 < ‖B‖ := pos_of_mul_pos_right (lt_of_le_of_lt (norm_nonneg _) hn) (by linarith)
  have ht : ‖A+C‖ ≤ (2*D)*‖B‖ := by
    nlinarith [norm_add_le A C]
  have he := congrArg norm hr
  rw [norm_mul,norm_mul] at he
  have h := mul_le_mul (sub_even_power_le q hq j) ht (norm_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hc hb.le,mul_le_mul_of_nonneg_right hu hb.le,
    show 0 ≤ D*‖q+1‖*‖B‖ by positivity]

theorem grow_many (F : ℕ → ℂ) (q : ℂ) (m : ℕ) (D : ℝ) (hD : 1 ≤ D)
    (hq : ‖q‖ ≤ 1) (hq' : 1/2 ≤ ‖q‖) (hle : ‖F 1‖ ≤ ‖F 2‖)
    (hu : 16*D*(m+1)*‖q+1‖ ≤ 1)
    (hr : ∀ j : ℕ, 1 ≤ j → (1-q^(2*j))*(F j + F (j+2)) = (q+q⁻¹-2*q^(2*j))*F (j+1))
    (hm : 6 ≤ m) : D^4*‖F 2‖ ≤ ‖F m‖ := by
  have key (i : ℕ) (hi : i ≤ m) : ‖F (i+1)‖ ≤ ‖F (i+2)‖ ∧ D^i*‖F 2‖ ≤ ‖F (i+2)‖ := by
    induction i with
    | zero => simpa using hle
    | succ i ih =>
      obtain ⟨h,h'⟩ := ih (by omega)
      have hh : 16*D*((↑(i+1:ℕ):ℝ)+1)*‖q+1‖ ≤ 1 := by
        apply le_trans _ hu; gcongr
      have hg := grow_step _ _ _ _ _ _ hD hq hq' h hh (hr (i+1) (by omega))
      constructor
      · exact le_trans (le_mul_of_one_le_left (norm_nonneg _) hD) hg
      · rw [pow_succ',mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left h' (by linarith)) hg
  have h := (key (m-2) (by omega)).2
  rw [Nat.sub_add_cancel (show 2 ≤ m by omega)] at h
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (show 4 ≤ m-2 by omega))
    (norm_nonneg _)) h

end
end Andrews

/-! ## The unbounded normalized values -/
namespace Andrews
noncomputable section
set_option maxHeartbeats 1500000
open Real

theorem probe_near (p x : ℕ) (hp : 1 ≤ p) (hx : 2 ≤ x) :
    ‖probe p x+1‖ ≤ (1+π)/p := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hg := (rho_gaps hp' hx').2
  have hb := (rho_bounds hp' hx').2
  have hd : ‖probe p x - phase p‖ = 1-rho p x := by
    rw [probe,←sub_one_mul,norm_mul,norm_phase,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    ring
  have h := norm_add_le (probe p x - phase p) (phase p+1)
  rw [←add_assoc,sub_add_cancel,hd] at h
  have hu : 1/((p:ℝ)^2*x^4) ≤ 1/p := by
    apply one_div_le_one_div_of_le (by positivity)
    exact le_trans (le_self_pow₀ hp' (show 2 ≠ 0 by decide))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith : 1 ≤ (x:ℝ))))
  rw [add_div]
  linarith [phase_near p hp]

theorem base_lower (q a b : ℂ) (L : ℝ) (hl : 2 ≤ L)
    (hq : ‖q‖ ≤ 1) (hq' : ‖q+1‖ ≤ 1)
    (h1 : a = q / (1-q)^2) (h2 : b = 1 / (1-q)^2 - lambert q)
    (hb : L ≤ ‖lambert q‖) : ‖a‖ ≤ ‖b‖ ∧ L/2 ≤ ‖b‖ := by
  have hd : 1 ≤ ‖1-q‖ := by
    have hh := norm_add_le (1-q) (q+1)
    rw [show (1:ℂ)-q+(q+1) = 2 by ring,Complex.norm_ofNat] at hh
    linarith
  have he := one_le_pow₀ (n:=2) hd
  have hA : ‖a‖ ≤ 1 := by
    rw [h1,norm_div,norm_pow,div_le_iff₀ (by linarith : 0 < ‖1-q‖^2)]
    linarith
  have hB : 1/(‖1-q‖^2) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : 0 < ‖1-q‖^2)]; linarith
  have hw := norm_sub_norm_le (lambert q) (1/(1-q)^2)
  rw [norm_sub_rev,← h2,norm_div,norm_one,norm_pow] at hw
  constructor <;> linarith

theorem choose_odd (C : ℝ) :
    ∃ p h x : ℕ, p=2*h+1 ∧ p=x^8 ∧ 2 ≤ x ∧ C < x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max C 2)
  let x := 2*n+1
  have hx : Odd x := ⟨n,rfl⟩
  obtain ⟨h,hh⟩ := hx.pow (n:=8)
  refine ⟨x^8,h,x,hh,rfl,?_,?_⟩
  · have : (2:ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    have h' : 2 < n := by exact_mod_cast this
    unfold x; omega
  · unfold x; push_cast
    linarith [lt_of_le_of_lt (le_max_left _ _) hn]

theorem no_bound (F : ℕ → ℂ → ℂ)
    (h1 : ∀ q : ℂ, 1/2 ≤ ‖q‖ → ‖q‖ < 1 → F 1 q = q / (1-q)^2)
    (h2 : ∀ q : ℂ, 1/2 ≤ ‖q‖ → ‖q‖ < 1 → F 2 q = 1 / (1-q)^2 - lambert q)
    (hr : ∀ (m : ℕ), 1 ≤ m → ∀ q : ℂ, 1/2 ≤ ‖q‖ → ‖q‖ < 1 →
      (1-q^(2*m))*(F m q + F (m+2) q) = (q + q⁻¹ - 2*q^(2*m))*F (m+1) q)
    (m : ℕ) (hm : 6 ≤ m) (C : ℝ) :
    ∃ q : ℂ, 1/2 ≤ ‖q‖ ∧ ‖q‖ < 1 ∧ C < (1-‖q‖)^2*‖F m q‖ := by
  let B := 16*((m:ℝ)+1)*(1+π)
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨p,h,x,hp,hxp,hx,hl⟩ := choose_odd (max (max B (128*exp 1)) (C*(32*B^4)))
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hxp' : (p:ℝ) = (x:ℝ)^8 := by exact_mod_cast hxp
  have hpx : (x:ℝ) ≤ p := hxp'.symm ▸ le_self_pow₀ (by linarith : (1:ℝ) ≤ x) (by decide : 8 ≠ 0)
  have hp' : 1 ≤ p := by omega
  have hp'' : (1:ℝ) ≤ p := by exact_mod_cast hp'
  simp only [max_lt_iff] at hl
  let q := probe p x
  have hnorm : ‖q‖ = rho p x := probe_norm _ _
  obtain ⟨hq,hq'⟩ : 1/2 ≤ ‖q‖ ∧ ‖q‖ < 1 := by rw [hnorm]; exact rho_bounds hp'' hx'
  have hnear := probe_near p x hp' hx
  have hu : ‖q+1‖ ≤ 1 := by
    apply hnear.trans
    rw [div_le_iff₀ (by positivity : (0:ℝ)<p)]
    have hb : 1+π ≤ B := le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
    linarith [hl.1.1]
  have ht : 2 ≤ (p:ℝ)*x^4/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
    calc
      _ ≤ (1:ℝ)*2^4 := by norm_num
      _ ≤ (p:ℝ)*x^4 := by gcongr
  obtain ⟨ha,hb⟩ := base_lower q _ _ _ ht hq'.le hu (h1 _ hq hq') (h2 _ hq hq')
    (lambert_big p h x hp hxp hx hl.1.2.le)
  let D := (p:ℝ)/B
  have hD : 1 ≤ D := by unfold D; rw [le_div_iff₀ hB]; linarith [hl.1.1]
  have hd : 16*D*(m+1)*‖q+1‖ ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left hnear (by positivity : 0 ≤ 16*D*((m:ℝ)+1)))
    unfold D B; field_simp; exact le_rfl
  have hg := grow_many (fun n => F n q) q m D hD hq'.le hq ha hd
    (fun j hj => hr j hj q hq hq') hm
  have hg' := (rho_gaps hp'' hx').1
  rw [← hnorm] at hg'
  refine ⟨q,hq,hq',?_⟩
  calc
    C < (x:ℝ)^4/(32*B^4) := by
      rw [lt_div_iff₀ (by positivity : 0 < 32*B^4)]
      exact lt_of_lt_of_le hl.2 (le_self_pow₀ (by linarith : (1:ℝ) ≤ x) (by decide : 4 ≠ 0))
    _ = (1/(2*(p:ℝ)^2*x^4))^2 * (D^4 * ((p:ℝ)*x^4/4/2)) := by
      unfold D
      field_simp
      rw [hxp']; ring
    _ ≤ (1-‖q‖)^2*‖F m q‖ := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hg' 2)
        ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ D^4)).trans hg)
        (by positivity) (sq_nonneg _)

end
end Andrews

end AnalyticPart

section EventualPart

namespace Andrews
open PowerSeries Finset
noncomputable section

/-- Total allowance for the finitely many exceptional signs. -/
def allowance (m N n : ℕ) := if n < N then 2 * ‖(cCoeff 2 m n : ℂ)‖ else 0

theorem eventual_radial {m N : ℕ} (h : ∀ n, N ≤ n → 0 ≤ cCoeff 2 m n)
    {q x y : ℂ} (hq : ‖q‖ < 1) (hx : Ev q (F m) x) (hy : Ev (‖q‖:ℂ) (F m) y) :
    ‖x‖ ≤ ‖y‖ + ∑' n, allowance m N n := by
  have hs : Summable (allowance m N) := summable_of_ne_finset_zero (s:=range N)
    (fun n hn => by simp [allowance,show ¬n<N by simpa using hn])
  unfold Ev at hx hy
  have hxy := Complex.hasSum_re hy
  have hfx := hx.summable.norm
  have hx' := norm_tsum_le_tsum_norm hfx
  rw [hx.tsum_eq] at hx'
  refine hx'.trans ((hasSum_le ?_ hfx.hasSum (hxy.add hs.hasSum)).trans
    (add_le_add (Complex.re_le_norm y) le_rfl))
  intro n
  simp only [F,coeff_mk,norm_mul,norm_pow, ← Complex.ofReal_pow, ← Complex.ofReal_intCast,
    ← Complex.ofReal_mul,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
  by_cases hn : n < N
  · rw [allowance,ite_eq_left hn,←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    have hh := pow_le_one₀ (norm_nonneg q) hq.le (n:=n)
    nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs ((cCoeff 2 m n):ℝ))
      (pow_nonneg (norm_nonneg q) n),abs_nonneg ((cCoeff 2 m n):ℝ)]
  · have hp : 0 ≤ (cCoeff 2 m n : ℝ) := by exact_mod_cast h n (le_of_not_gt hn)
    rw [allowance,ite_eq_right hn,abs_of_nonneg hp,add_zero]

/-- Every parameter m at least six has negative coefficients arbitrarily far out. -/
theorem infinitely_many_negative (m : ℕ) (hm : 6 ≤ m) (N : ℕ) :
    ∃ n ≥ N, cCoeff 2 m n < 0 := by
  by_contra! h
  let E := ∑' n, allowance m N n
  have he : 0 ≤ E := tsum_nonneg (fun n => by unfold allowance; split <;> positivity)
  obtain ⟨q,hq0,hq1,hq⟩ := no_bound value v1 v2 vr m hm (5^m + E)
  have hd := eventual_radial h hq1 (ev_value m (by omega) q hq0 hq1)
    (ev_value m (by omega) _ (by simpa using hq0) (by simpa using hq1))
  have hb := axisBound value v1 v2 vr ‖q‖ hq0 hq1 (m-1)
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hb
  have hh : (1-‖q‖)^2*E ≤ E :=
    mul_le_of_le_one_left he (by nlinarith [norm_nonneg q])
  apply hq.not_ge
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans
    (by rw [mul_add]; exact add_le_add hb hh)

end
end Andrews

end EventualPart

namespace Andrews

/-- For each m greater than four, the original C' series of equation
(1.2) has a negative coefficient. -/
theorem negative (m : ℕ) (hm : 4 < m) : ∃ n : ℕ, cCoeff 2 m n < 0 := by
  by_cases e : m = 5
  · subst m
    exact ⟨688,by rw [negative_five]; decide⟩
  by_contra! h
  obtain ⟨C,hC⟩ := positive_bound m (by omega) h
  obtain ⟨q,hq,hq',hbad⟩ := no_bound value v1 v2 vr m (by omega) C
  exact (not_lt_of_ge (hC q hq hq')) hbad

/-- Andrews and El Bachraoui, Open Problem 1. -/
theorem open_problem_one :
    ¬ ∃ m : ℕ, 4 < m ∧ ∀ n : ℕ, 0 ≤ cCoeff 2 m n := by
  rintro ⟨m,hm,h⟩
  obtain ⟨n,hn⟩ := negative m hm
  exact (h n).not_gt hn

end Andrews
#print axioms Andrews.one
#print axioms Andrews.two
#print axioms Andrews.recur
#print axioms Andrews.negative_five
#print axioms Andrews.infinitely_many_negative
#print axioms Andrews.negative
#print axioms Andrews.open_problem_one
