import Erdos931.Geom.RiemannHurwitz
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Purely Algebraic Companion-Matrix Fibre Traces

Proves the exact fibre-mean identities needed for Proposition 3.3 (`prop:equal-poly`) and
Proposition 3.4 (`prop:equal-laurent`) purely algebraically via companion-matrix traces,
with zero complex analysis, zero Puiseux series, and zero Jordan normal form:

- `mulMat_trace_eq_sum_roots`: for any monic `P : Polynomial ℂ` of degree `d` and any
  `h : Polynomial ℂ`, `(mulMat P h d).trace = (P.roots.map h.eval).sum` (arbitrary root
  multiplicities, proved by elementary 1-step triangularization on `P = (X - C α) * Q`).
- `poly_fibre_mean_affine`: for real polynomials `f, g : Polynomial ℝ` of the same degree `m ≥ 1`,
  there exists `b : ℝ` such that for every `x₀ : ℂ`,
  `((fC - C x₀).roots.map gC.eval).sum = m * (a * x₀ + b)` where `a = g.leadingCoeff / f.leadingCoeff`.
- `laurent_fibre_mean_quadratic`: for balanced real Laurent numerators `fNum, gNum : Polynomial ℝ`
  of equal degree `2 * q` (`q ≥ 1`, nonzero constant terms), there exist real scalars
  `c₁, c₀, d₁, d₀ : ℝ` such that for every `x₀ : ℂ`:
  1. `((fNumC - C x₀ * X^q).roots.map (fun z => gNumC.eval z / z^q)).sum = 2q * (c₁ * x₀ + c₀)`
  2. `((fNumC - C x₀ * X^q).roots.map (fun z => (gNumC.eval z / z^q)^2)).sum = 2q * (((r_+^2 + r_-^2) / 2) * x₀^2 + d₁ * x₀ + d₀)`
  where `r_+ = gNum.coeff (2*q) / fNum.coeff (2*q)` and `r_- = gNum.coeff 0 / fNum.coeff 0`.
-/

namespace Erdos931

open Polynomial

section CompanionTrace

/-- Matrix of multiplication by `h` modulo a monic polynomial `P` of degree `d` in the monomial
basis `{1, X, ..., X^{d-1}}`: entry `(i, j)` is the `i`-th coefficient of `(h * X^j) %ₘ P`. -/
noncomputable def mulMat {R : Type*} [CommRing R] (P h : Polynomial R) (d : ℕ) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => ((h * Polynomial.X ^ (j : ℕ)) %ₘ P).coeff (i : ℕ)

private lemma C_mul_modByMonic {R : Type*} [CommRing R] (c : R) (p q : Polynomial R) :
    (Polynomial.C c * p) %ₘ q = Polynomial.C c * (p %ₘ q) := by
  simpa [Polynomial.smul_eq_C_mul] using Polynomial.smul_modByMonic (q := q) c p

/-- Reconstruct a polynomial of degree `< d` from its `Fin d` coefficients. -/
private lemma poly_eq_sum_fin {R : Type*} [CommRing R] {r : Polynomial R} {d : ℕ}
    (hdeg : ∀ k ≥ d, r.coeff k = 0) :
    r = ∑ i : Fin d, Polynomial.C (r.coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ) := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne
      have : (i : ℕ) ≠ k := fun h => hne (Fin.ext h)
      simp [Ne.symm this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hdeg k (not_lt.mp hk)]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have : k ≠ (i : ℕ) := by omega
    simp [this]

private lemma modByMonic_coeff_ge_eq_zero {R : Type*} [CommRing R]
    {P r : Polynomial R} {d : ℕ} (hP : P.Monic) (hd : P.natDegree = d) {k : ℕ} (hk : d ≤ k) :
    (r %ₘ P).coeff k = 0 := by
  rcases eq_or_ne (r %ₘ P) 0 with h0 | hne
  · simp [h0]
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hlt := Polynomial.natDegree_modByMonic_lt r hP (by
      intro h1
      have hdeg0 : P.natDegree = 0 := by rw [h1, Polynomial.natDegree_one]
      have hrem0 : r %ₘ P = 0 := by rw [h1, Polynomial.modByMonic_one]
      exact hne hrem0)
    omega

theorem mulMat_mul_eq {R : Type*} [CommRing R] {P : Polynomial R} {d : ℕ}
    (hP : P.Monic) (hd : P.natDegree = d) (h₁ h₂ : Polynomial R) :
    mulMat P (h₁ * h₂) d = mulMat P h₁ d * mulMat P h₂ d := by
  ext i j
  simp only [mulMat, Matrix.of_apply, Matrix.mul_apply]
  set r₂ := (h₂ * Polynomial.X ^ (j : ℕ)) %ₘ P
  have hr₂ : r₂ = ∑ k : Fin d, Polynomial.C (r₂.coeff (k : ℕ)) * Polynomial.X ^ (k : ℕ) :=
    poly_eq_sum_fin (fun k hk => modByMonic_coeff_ge_eq_zero hP hd hk)
  have hmod_eq : (h₁ * h₂ * Polynomial.X ^ (j : ℕ)) %ₘ P = (h₁ * r₂) %ₘ P := by
    have hdiv := Polynomial.modByMonic_add_div (h₂ * Polynomial.X ^ (j : ℕ)) P
    have heq : h₁ * h₂ * Polynomial.X ^ (j : ℕ) =
        h₁ * r₂ + P * (h₁ * ((h₂ * Polynomial.X ^ (j : ℕ)) /ₘ P)) := by
      calc h₁ * h₂ * Polynomial.X ^ (j : ℕ)
          = h₁ * (h₂ * Polynomial.X ^ (j : ℕ)) := by ring
        _ = h₁ * (r₂ + P * ((h₂ * Polynomial.X ^ (j : ℕ)) /ₘ P)) := by congr 1; exact hdiv.symm
        _ = h₁ * r₂ + P * (h₁ * ((h₂ * Polynomial.X ^ (j : ℕ)) /ₘ P)) := by ring
    rw [heq, Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic hP, add_zero]
  rw [hmod_eq]
  conv_lhs => rw [hr₂, Finset.mul_sum]
  have hmod_sum : (∑ k : Fin d, h₁ * (Polynomial.C (r₂.coeff (k : ℕ)) * Polynomial.X ^ (k : ℕ))) %ₘ P =
      ∑ k : Fin d, Polynomial.C (r₂.coeff (k : ℕ)) * ((h₁ * Polynomial.X ^ (k : ℕ)) %ₘ P) := by
    have h1 : ∀ (s : Finset (Fin d)) (f : Fin d → Polynomial R),
        (∑ k ∈ s, f k) %ₘ P = ∑ k ∈ s, (f k %ₘ P) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [Polynomial.zero_modByMonic]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcomm : h₁ * (Polynomial.C (r₂.coeff (k : ℕ)) * Polynomial.X ^ (k : ℕ)) =
        Polynomial.C (r₂.coeff (k : ℕ)) * (h₁ * Polynomial.X ^ (k : ℕ)) := by ring
    rw [hcomm, C_mul_modByMonic]
  rw [hmod_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_C_mul, mul_comm]

theorem mulMat_one {R : Type*} [CommRing R] {P : Polynomial R} {d : ℕ}
    (hP : P.Monic) (hd : P.natDegree = d) :
    mulMat P 1 d = 1 := by
  ext i j
  simp only [mulMat, Matrix.of_apply, one_mul, Matrix.one_apply]
  by_cases h0 : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one h0.symm
    exact Subsingleton.elim _ _
  · have : Nontrivial R := ⟨1, 0, h0⟩
    have hlt : (Polynomial.X ^ (j : ℕ) : Polynomial R).natDegree < P.natDegree := by
      rw [Polynomial.natDegree_X_pow, hd]; exact j.2
    have hrem : (Polynomial.X ^ (j : ℕ) : Polynomial R) %ₘ P = Polynomial.X ^ (j : ℕ) :=
      (Polynomial.modByMonic_eq_self_iff hP).mpr (by
        rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_pow (j : ℕ)).ne_zero,
          Polynomial.degree_eq_natDegree hP.ne_zero]
        exact WithBot.coe_lt_coe.mpr hlt)
    rw [hrem, Polynomial.coeff_X_pow]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      simp [hij, hne]

/-- If `mulMat P h` is mapped along a ring homomorphism `φ`, it commutes with `map φ` for monic `P`. -/
theorem mulMat_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {P : Polynomial R} (hP : P.Monic) (h : Polynomial R) (d : ℕ) :
    (mulMat P h d).map φ = mulMat (P.map φ) (h.map φ) d := by
  ext i j
  simp only [Matrix.map_apply, mulMat, Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic φ hP,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

/-- **Companion-Matrix Trace Theorem**: For any monic complex polynomial `P` of degree `d` and
any `h : Polynomial ℂ`, `(mulMat P h d).trace = (P.roots.map h.eval).sum`. -/
theorem mulMat_trace_eq_sum_roots (d : ℕ) :
    ∀ (P : Polynomial ℂ), P.Monic → P.natDegree = d →
      ∀ (h : Polynomial ℂ), (mulMat P h d).trace = (P.roots.map h.eval).sum := by
  induction d with
  | zero =>
    intro P hP hd h
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP hd
    subst hP1
    simp [Matrix.trace]
  | succ d' ih =>
    intro P hP hd h
    -- Extract a root `α : ℂ` of `P` via `IsAlgClosed`
    have hdeg_pos : 0 < P.natDegree := by omega
    have hcards : P.roots.card = d' + 1 := by
      rw [complex_roots_card_eq_natDegree, hd]
    have hroots_ne : P.roots ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hcards; omega
    obtain ⟨α, hα_mem⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    have hα_root : P.IsRoot α := (Polynomial.mem_roots hP.ne_zero).mp hα_mem
    obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hα_root
    have hQ_mon : Q.Monic := by
      have h1 : P.leadingCoeff = (Polynomial.X - Polynomial.C α).leadingCoeff * Q.leadingCoeff := by
        rw [hPQ, Polynomial.leadingCoeff_mul]
      rw [hP.leadingCoeff, (Polynomial.monic_X_sub_C α).leadingCoeff, one_mul] at h1
      exact h1.symm
    have hQ_deg : Q.natDegree = d' := by
      have h1 : P.natDegree = (Polynomial.X - Polynomial.C α).natDegree + Q.natDegree := by
        rw [hPQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hQ_mon.ne_zero]
      rw [Polynomial.natDegree_X_sub_C, hd] at h1
      omega
    have hP_roots : P.roots = α ::ₘ Q.roots := by
      rw [hPQ, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero α) hQ_mon.ne_zero),
        Polynomial.roots_X_sub_C, Multiset.singleton_add]
    -- Change of basis `B` from `{1, X, ..., X^{d'}}` to `{1, (X-α), (X-α)X, ..., (X-α)X^{d'-1}}`
    let B : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℂ := Matrix.of fun i j =>
      if j.1 = 0 then (if i.1 = 0 then 1 else 0)
      else if i.1 + 1 = j.1 then -α
      else if i.1 = j.1 then 1
      else 0
    let Binv : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℂ := Matrix.of fun r i =>
      if r.1 = 0 then α ^ i.1
      else if r.1 ≤ i.1 then α ^ (i.1 - r.1)
      else 0
    have hBBinv : B * Binv = 1 := by
      ext i j
      simp only [Matrix.mul_apply, B, Binv, Matrix.of_apply, Matrix.one_apply]
      by_cases hi0 : i.1 = 0
      · have hi : i = 0 := Fin.ext hi0
        subst hi
        cases d' with
        | zero =>
          have hj : j = 0 := Fin.ext (by omega)
          subst hj
          simp
        | succ d'' =>
          have hsum : ∑ k : Fin (d'' + 2),
              (if k.1 = 0 then (1 : ℂ) else if 0 + 1 = k.1 then -α else if 0 = k.1 then 1 else 0) *
              (if k.1 = 0 then α ^ j.1 else if k.1 ≤ j.1 then α ^ (j.1 - k.1) else 0) =
              1 * α ^ j.1 + (-α) * (if 1 ≤ j.1 then α ^ (j.1 - 1) else 0) := by
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp only [Fin.val_zero, Fin.val_succ, zero_add, ↓reduceIte,
              add_eq_zero, one_ne_zero, and_false]
            have hrest : ∑ x : Fin d'',
                (if 1 = x.1 + 1 + 1 then (-α : ℂ) else if 0 = x.1 + 1 + 1 then 1 else 0) *
                (if x.1 + 1 + 1 ≤ j.1 then α ^ (j.1 - (x.1 + 1 + 1)) else 0) = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              simp only [show ¬ 1 = x.1 + 1 + 1 by omega, show ¬ 0 = x.1 + 1 + 1 by omega,
                ↓reduceIte, zero_mul]
            rw [hrest, add_zero]
          trans (1 * α ^ j.1 + (-α) * (if 1 ≤ j.1 then α ^ (j.1 - 1) else 0))
          · exact hsum
          by_cases hj0 : j.1 = 0
          · have hj : j = 0 := Fin.ext hj0
            subst hj; simp
          · have hne : (0 : Fin (d'' + 2)) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
            simp only [hne, show 1 ≤ j.1 by omega, ↓reduceIte, one_mul]
            have : (-α) * α ^ (j.1 - 1) = -(α ^ j.1) := by
              rw [neg_mul, ← pow_succ', show j.1 - 1 + 1 = j.1 by omega]
            rw [this, add_neg_cancel]
      · -- `i.1 ≥ 1`
        have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
        by_cases hi_last : i.1 = d'
        · -- Only `k = i` contributes
          rw [Finset.sum_eq_single i]
          · simp only [hi0, show ¬ i.1 + 1 = i.1 by omega, ↓reduceIte, one_mul]
            by_cases hij : i = j
            · subst hij; simp [hi_last]
            · have hlt : ¬ i.1 ≤ j.1 := by
                have hj2 := j.2
                intro hle
                apply hij
                ext; omega
              simp [hij, hlt]
          · intro k _ hki
            have hne : k.1 ≠ i.1 := fun h => hki (Fin.ext h)
            have hlt : i.1 + 1 ≠ k.1 := by have hk2 := k.2; omega
            by_cases hk0 : k.1 = 0
            · simp [hk0, hi0]
            · simp [hk0, hlt, hne.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        · -- Both `k = i` and `k = ⟨i.1 + 1, _⟩` contribute
          let i1 : Fin (d' + 1) := ⟨i.1 + 1, by omega⟩
          have hii1 : i ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1] at this
          have hsub : ({i, i1} : Finset (Fin (d' + 1))) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair hii1]
            simp only [i1, hi0, show ¬ i.1 + 1 = i.1 by omega, show ¬ i.1 + 1 = 0 by omega,
              ↓reduceIte, one_mul]
            by_cases hij : i = j
            · subst hij
              simp [show ¬ i.1 + 1 ≤ i.1 by omega]
            · by_cases hle : i.1 ≤ j.1
              · have hle1 : i.1 + 1 ≤ j.1 := by
                  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
                  omega
                simp only [hij, hle, hle1, ↓reduceIte]
                have : (-α) * α ^ (j.1 - (i.1 + 1)) = -(α ^ (j.1 - i.1)) := by
                  rw [neg_mul, ← pow_succ', show j.1 - (i.1 + 1) + 1 = j.1 - i.1 by omega]
                rw [this, add_neg_cancel]
              · simp [hij, hle, show ¬ i.1 + 1 ≤ j.1 by omega]
          · intro k _ hk_not
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
            have hne1 : k.1 ≠ i.1 := fun h => hk_not.1 (Fin.ext h)
            have hne2 : k.1 ≠ i.1 + 1 := fun h => hk_not.2 (Fin.ext h)
            by_cases hk0 : k.1 = 0
            · simp [hk0, hi0]
            · simp [hk0, hne2.symm, hne1.symm]
    have hBinvB : Binv * B = 1 := by
      ext r c
      simp only [Matrix.mul_apply, B, Binv, Matrix.of_apply, Matrix.one_apply]
      by_cases hc0 : c.1 = 0
      · have hc : c = 0 := Fin.ext hc0
        subst hc
        rw [Finset.sum_eq_single (0 : Fin (d' + 1))]
        · simp only [Fin.val_zero, ↓reduceIte, mul_one]
          by_cases hr0 : r.1 = 0
          · have hr : r = 0 := Fin.ext hr0; subst hr; simp
          · have hne : r ≠ 0 := fun h => hr0 (congrArg Fin.val h)
            simp [hr0, hne, show ¬ r.1 ≤ 0 by omega]
        · intro k _ hk0
          have hne : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- `c.1 ≥ 1`: only `k = ⟨c.1 - 1, _⟩` and `k = c` contribute
        have hc_pos : 1 ≤ c.1 := Nat.pos_of_ne_zero hc0
        let c0 : Fin (d' + 1) := ⟨c.1 - 1, by omega⟩
        have hc0c : c0 ≠ c := fun h => by have := congrArg Fin.val h; simp [c0] at this; omega
        rw [← Finset.sum_subset (Finset.subset_univ ({c0, c} : Finset (Fin (d' + 1))))]
        · rw [Finset.sum_pair hc0c]
          simp only [c0, hc0, show c.1 - 1 + 1 = c.1 by omega, show ¬ c.1 + 1 = c.1 by omega,
            ↓reduceIte, mul_one]
          by_cases hr0 : r.1 = 0
          · have hne : r ≠ c := fun h => hc0 (by rw [← h, hr0])
            simp only [hr0, hne, ↓reduceIte]
            have : α ^ (c.1 - 1) * (-α) = -(α ^ c.1) := by
              rw [mul_neg, ← pow_succ, show c.1 - 1 + 1 = c.1 by omega]
            rw [this, neg_add_cancel]
          · simp only [hr0, ↓reduceIte]
            by_cases hrc : r = c
            · subst hrc
              simp [show ¬ r.1 ≤ r.1 - 1 by omega]
            · by_cases hle : r.1 ≤ c.1 - 1
              · simp only [hrc, hle, show r.1 ≤ c.1 by omega, ↓reduceIte]
                have : α ^ (c.1 - 1 - r.1) * (-α) = -(α ^ (c.1 - r.1)) := by
                  rw [mul_neg, ← pow_succ, show c.1 - 1 - r.1 + 1 = c.1 - r.1 by omega]
                rw [this, neg_add_cancel]
              · have hgt : ¬ r.1 ≤ c.1 := by
                  have hne : r.1 ≠ c.1 := fun h => hrc (Fin.ext h)
                  omega
                simp [hrc, hle, hgt]
        · intro k _ hk_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
          have hne1 : k.1 ≠ c.1 - 1 := fun h => hk_not.1 (Fin.ext h)
          have hne2 : k.1 ≠ c.1 := fun h => hk_not.2 (Fin.ext h)
          simp [hc0, show ¬ k.1 + 1 = c.1 by omega, hne2]
    -- Define the block-lower-triangular matrix `M_block`
    obtain ⟨q₀, hq₀⟩ : (Polynomial.X - Polynomial.C α) ∣ (h - Polynomial.C (h.eval α)) := by
      rw [Polynomial.dvd_iff_isRoot]
      simp
    set r₀ := q₀ %ₘ Q
    let M_block : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℂ := Matrix.of fun i j =>
      if hj : j.1 = 0 then
        if i.1 = 0 then h.eval α else r₀.coeff (i.1 - 1)
      else
        if hi : i.1 = 0 then 0
        else mulMat Q h d' ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
    -- Prove `mulMat P h (d' + 1) * B = B * M_block`
    have hconj : mulMat P h (d' + 1) * B = B * M_block := by
      -- For each basis vector `b_j` (polynomial corresponding to column `j` of `B`),
      -- `(h * b_j) %ₘ P = ∑_k M_block k j * b_k`.
      let bPoly : Fin (d' + 1) → Polynomial ℂ := fun j =>
        if j.1 = 0 then 1 else (Polynomial.X - Polynomial.C α) * Polynomial.X ^ (j.1 - 1)
      have hb_coeff : ∀ (i j : Fin (d' + 1)), (bPoly j).coeff i.1 = B i j := by
        intro i j
        simp only [bPoly, B, Matrix.of_apply]
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceIte, Polynomial.coeff_one]
        · simp only [hj0, ↓reduceIte]
          rw [sub_mul, Polynomial.coeff_sub, ← pow_succ', Polynomial.coeff_X_pow,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show j.1 - 1 + 1 = j.1 by omega]
          split_ifs <;> first | omega | ring
      have hb_eq : ∀ j : Fin (d' + 1),
          bPoly j = ∑ i : Fin (d' + 1), Polynomial.C (B i j) * Polynomial.X ^ i.1 := by
        intro j
        have hdeg : ∀ k ≥ d' + 1, (bPoly j).coeff k = 0 := by
          intro k hk
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          simp only [bPoly]
          split_ifs with hj0
          · simp; omega
          · calc ((Polynomial.X - Polynomial.C α) * Polynomial.X ^ (j.1 - 1)).natDegree
                ≤ (Polynomial.X - Polynomial.C α).natDegree + (Polynomial.X ^ (j.1 - 1)).natDegree :=
                  Polynomial.natDegree_mul_le
              _ = 1 + (j.1 - 1) := by rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow]
              _ < d' + 1 := by have := j.2; omega
              _ ≤ k := hk
        rw [poly_eq_sum_fin hdeg]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb_coeff]
      have hrem_poly : ∀ j : Fin (d' + 1),
          (h * bPoly j) %ₘ P = ∑ k : Fin (d' + 1), Polynomial.C (M_block k j) * bPoly k := by
        intro j
        by_cases hj0 : j.1 = 0
        · have hmod : (h * bPoly j) %ₘ P =
              Polynomial.C (h.eval α) + (Polynomial.X - Polynomial.C α) * r₀ := by
            simp only [bPoly, hj0, ↓reduceIte, mul_one]
            have hr0_div := Polynomial.modByMonic_add_div q₀ Q
            have hh_eq : h = Polynomial.C (h.eval α) + (Polynomial.X - Polynomial.C α) * r₀ +
                P * (q₀ /ₘ Q) := by
              calc h = Polynomial.C (h.eval α) + (Polynomial.X - Polynomial.C α) * q₀ := by
                    linear_combination hq₀
                _ = Polynomial.C (h.eval α) + (Polynomial.X - Polynomial.C α) * (r₀ + Q * (q₀ /ₘ Q)) := by
                    congr 2; exact hr0_div.symm
                _ = Polynomial.C (h.eval α) + (Polynomial.X - Polynomial.C α) * r₀ + P * (q₀ /ₘ Q) := by
                    rw [hPQ]; ring
            have hdeg_lt : (Polynomial.C (h.eval α) + (Polynomial.X - Polynomial.C α) * r₀).degree < P.degree := by
              rw [Polynomial.degree_eq_natDegree hP.ne_zero, hd]
              refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
              · refine lt_of_le_of_lt Polynomial.degree_C_le ?_
                rw [← Nat.cast_zero]
                exact Nat.cast_lt.mpr (Nat.zero_lt_succ d')
              · rcases eq_or_ne r₀ 0 with hr00 | hr0ne
                · simp [hr00]
                · rw [Polynomial.degree_mul, Polynomial.degree_X_sub_C,
                    Polynomial.degree_eq_natDegree hr0ne]
                  have hr0_lt : r₀.natDegree < d' := by
                    rw [← hQ_deg]
                    exact Polynomial.natDegree_modByMonic_lt q₀ hQ_mon (by
                      intro h1; apply hr0ne; simp [r₀, h1])
                  exact_mod_cast (by omega : 1 + r₀.natDegree < d' + 1)
            conv_lhs => rw [hh_eq]
            rw [Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic hP, add_zero,
              (Polynomial.modByMonic_eq_self_iff hP).mpr hdeg_lt]
          rw [hmod]
          rw [Fin.sum_univ_succ]
          simp only [M_block, Matrix.of_apply, hj0, ↓reduceDIte, ↓reduceIte, Fin.val_zero, bPoly,
            mul_one, Fin.val_succ, Nat.add_sub_cancel, Nat.succ_ne_zero]
          congr 1
          have hr0_sum : r₀ = ∑ k : Fin d', Polynomial.C (r₀.coeff k.1) * Polynomial.X ^ k.1 :=
            poly_eq_sum_fin (fun k hk => modByMonic_coeff_ge_eq_zero hQ_mon hQ_deg hk)
          conv_lhs => rw [hr0_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        · -- `j.1 ≥ 1`
          let j' : Fin d' := ⟨j.1 - 1, by omega⟩
          set rj := (h * Polynomial.X ^ j'.1) %ₘ Q
          have hmod : (h * bPoly j) %ₘ P = (Polynomial.X - Polynomial.C α) * rj := by
            simp only [bPoly, hj0, ↓reduceIte]
            have hrj_div := Polynomial.modByMonic_add_div (h * Polynomial.X ^ j'.1) Q
            have heq : h * ((Polynomial.X - Polynomial.C α) * Polynomial.X ^ (j.1 - 1)) =
                (Polynomial.X - Polynomial.C α) * rj + P * ((h * Polynomial.X ^ j'.1) /ₘ Q) := by
              calc h * ((Polynomial.X - Polynomial.C α) * Polynomial.X ^ (j.1 - 1))
                  = (Polynomial.X - Polynomial.C α) * (h * Polynomial.X ^ j'.1) := by ring
                _ = (Polynomial.X - Polynomial.C α) * (rj + Q * ((h * Polynomial.X ^ j'.1) /ₘ Q)) := by
                    congr 1; exact hrj_div.symm
                _ = (Polynomial.X - Polynomial.C α) * rj + P * ((h * Polynomial.X ^ j'.1) /ₘ Q) := by
                    rw [hPQ]; ring
            have hdeg_lt : ((Polynomial.X - Polynomial.C α) * rj).degree < P.degree := by
              rw [Polynomial.degree_eq_natDegree hP.ne_zero, hd]
              rcases eq_or_ne rj 0 with hrj0 | hrjne
              · simp [hrj0]
              · rw [Polynomial.degree_mul, Polynomial.degree_X_sub_C,
                  Polynomial.degree_eq_natDegree hrjne]
                have hrj_lt : rj.natDegree < d' := by
                  rw [← hQ_deg]
                  exact Polynomial.natDegree_modByMonic_lt _ hQ_mon (by
                    intro h1; apply hrjne; simp [rj, h1])
                exact_mod_cast (by omega : 1 + rj.natDegree < d' + 1)
            rw [heq, Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic hP, add_zero,
              (Polynomial.modByMonic_eq_self_iff hP).mpr hdeg_lt]
          rw [hmod, Fin.sum_univ_succ]
          simp only [M_block, Matrix.of_apply, hj0, ↓reduceDIte, ↓reduceIte, Fin.val_zero, map_zero,
            zero_mul, zero_add, Fin.val_succ, Nat.succ_ne_zero, bPoly, Nat.add_sub_cancel]
          have hrj_sum : rj = ∑ k : Fin d', Polynomial.C (rj.coeff k.1) * Polynomial.X ^ k.1 :=
            poly_eq_sum_fin (fun k hk => modByMonic_coeff_ge_eq_zero hQ_mon hQ_deg hk)
          conv_lhs => rw [hrj_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [mulMat, Matrix.of_apply, rj, j']
          ring
      ext i j
      -- LHS `(i, j)` is coeff `i` of `(h * bPoly j) %ₘ P`; RHS `(i, j)` is coeff `i` of `∑_k M_block k j * bPoly k`
      have hlhs : (mulMat P h (d' + 1) * B) i j = ((h * bPoly j) %ₘ P).coeff i.1 := by
        rw [hb_eq j, Finset.mul_sum]
        have hmod_sum : (∑ k : Fin (d' + 1), h * (Polynomial.C (B k j) * Polynomial.X ^ k.1)) %ₘ P =
            ∑ k : Fin (d' + 1), Polynomial.C (B k j) * ((h * Polynomial.X ^ k.1) %ₘ P) := by
          have h1 : ∀ (s : Finset (Fin (d' + 1))) (f : Fin (d' + 1) → Polynomial ℂ),
              (∑ k ∈ s, f k) %ₘ P = ∑ k ∈ s, (f k %ₘ P) := by
            intro s f
            classical
            induction s using Finset.induction_on with
            | empty => simp [Polynomial.zero_modByMonic]
            | insert a s ha ihs =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ihs]
          rw [h1]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show h * (Polynomial.C (B k j) * Polynomial.X ^ k.1) =
            Polynomial.C (B k j) * (h * Polynomial.X ^ k.1) by ring, C_mul_modByMonic]
        rw [hmod_sum, Polynomial.finsetSum_coeff, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mulMat, Matrix.of_apply, Polynomial.coeff_C_mul]
        ring
      have hrhs : (B * M_block) i j =
          (∑ k : Fin (d' + 1), Polynomial.C (M_block k j) * bPoly k).coeff i.1 := by
        rw [Polynomial.finsetSum_coeff, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coeff_C_mul, hb_coeff, mul_comm]
      rw [hlhs, hrhs, hrem_poly j]
    -- Take traces using `B * Binv = 1` and `Binv * B = 1`
    have htr : (mulMat P h (d' + 1)).trace = M_block.trace := by
      calc (mulMat P h (d' + 1)).trace
          = (mulMat P h (d' + 1) * (B * Binv)).trace := by rw [hBBinv, Matrix.mul_one]
        _ = ((mulMat P h (d' + 1) * B) * Binv).trace := by rw [Matrix.mul_assoc]
        _ = ((B * M_block) * Binv).trace := by rw [hconj]
        _ = (B * (M_block * Binv)).trace := by rw [Matrix.mul_assoc]
        _ = ((M_block * Binv) * B).trace := Matrix.trace_mul_comm _ _
        _ = (M_block * (Binv * B)).trace := by rw [Matrix.mul_assoc]
        _ = M_block.trace := by rw [hBinvB, Matrix.mul_one]
    rw [htr, hP_roots, Multiset.map_cons, Multiset.sum_cons, ← ih Q hQ_mon hQ_deg h]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, M_block, Matrix.of_apply,
      Fin.val_zero, ↓reduceDIte, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]

end CompanionTrace

section OnePoleFibreMean

/-- **One-pole affine fibre mean**: For real polynomials `f, g : Polynomial ℝ` of the same degree
`m ≥ 1`, let `a = g.leadingCoeff / f.leadingCoeff`. Then there exists `b : ℝ` such that for EVERY
`x₀ : ℂ`,
`((fC - C x₀).roots.map gC.eval).sum = (m : ℂ) * ((a : ℂ) * x₀ + (b : ℂ))`. -/
theorem poly_fibre_mean_affine {f g : Polynomial ℝ}
    (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree) :
    ∃ b : ℝ, ∀ x₀ : ℂ,
      (((f.map (algebraMap ℝ ℂ) - Polynomial.C x₀).roots).map
        (g.map (algebraMap ℝ ℂ)).eval).sum =
      (f.natDegree : ℂ) * (((g.leadingCoeff / f.leadingCoeff : ℝ) : ℂ) * x₀ + (b : ℂ)) := by
  have hf0 : f ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hf; omega
  set m := f.natDegree
  set a : ℝ := g.leadingCoeff / f.leadingCoeff
  have hflc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  set hR : Polynomial ℝ := g - Polynomial.C a * f
  have hhR_deg : hR.natDegree < m ∨ hR = 0 := by
    by_cases h0 : hR = 0
    · right; exact h0
    · left
      have hle : hR.natDegree ≤ m := by
        calc hR.natDegree ≤ max g.natDegree (Polynomial.C a * f).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ m := max_le (le_of_eq hdeg) (by
              calc (Polynomial.C a * f).natDegree
                  ≤ (Polynomial.C a).natDegree + f.natDegree := Polynomial.natDegree_mul_le
                _ = m := by rw [Polynomial.natDegree_C, zero_add])
      have hcm : hR.coeff m = 0 := by
        simp only [hR, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hgm : g.coeff m = g.leadingCoeff := by rw [← hdeg, Polynomial.coeff_natDegree]
        have hfm : f.coeff m = f.leadingCoeff := Polynomial.coeff_natDegree
        rw [hgm, hfm, show a = g.leadingCoeff / f.leadingCoeff from rfl]
        field_simp [hflc]
        ring
      by_contra hge
      have heq : hR.natDegree = m := by omega
      have hlc : hR.coeff m ≠ 0 := by
        rw [← heq, Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr h0
      exact hlc hcm
  set P₀ : Polynomial ℝ := Polynomial.C f.leadingCoeff⁻¹ * f
  have hP₀_mon : P₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hflc]
  have hP₀_deg : P₀.natDegree = m := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hflc)]
  refine ⟨(mulMat P₀ hR m).trace / (m : ℝ), fun x₀ => ?_⟩
  set fC := f.map (algebraMap ℝ ℂ)
  set gC := g.map (algebraMap ℝ ℂ)
  set hC := hR.map (algebraMap ℝ ℂ)
  set P₀C := P₀.map (algebraMap ℝ ℂ)
  set Px := Polynomial.C ((f.leadingCoeff⁻¹ : ℝ) : ℂ) * (fC - Polynomial.C x₀)
  have hflcC : ((f.leadingCoeff : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hflc
  have hPx_eq : Px = P₀C - Polynomial.C (((f.leadingCoeff⁻¹ : ℝ) : ℂ) * x₀) := by
    simp only [Px, P₀C, P₀, Polynomial.map_mul, Polynomial.map_C, mul_sub, ← Polynomial.C_mul]
    rfl
  have hPx_mon : Px.Monic := by
    rw [hPx_eq]
    have hP₀C_mon : P₀C.Monic := hP₀_mon.map _
    have hP₀C_deg : P₀C.natDegree = m := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hP₀_deg]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_sub_of_degree_lt]
    · exact hP₀C_mon.leadingCoeff
    · rw [Polynomial.degree_eq_natDegree hP₀C_mon.ne_zero, hP₀C_deg]
      refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      rw [← Nat.cast_zero]
      exact Nat.cast_lt.mpr (by omega)
  have hPx_deg : Px.natDegree = m := by
    have hP₀C_deg : P₀C.natDegree = m := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hP₀_deg]
    rw [hPx_eq, Polynomial.natDegree_sub_C, hP₀C_deg]
  have hroots_eq : (fC - Polynomial.C x₀).roots = Px.roots := by
    have hcne : ((f.leadingCoeff⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hflc
    symm
    exact Polynomial.roots_C_mul _ hcne
  -- Diagonal entries of `mulMat Px hC m` equal those of `mulMat P₀C hC m`
  have hdiag : ∀ j : Fin m, mulMat Px hC m j j = mulMat P₀C hC m j j := by
    intro j
    simp only [mulMat, Matrix.of_apply]
    set q := (hC * Polynomial.X ^ j.1) /ₘ P₀C
    set r := (hC * Polynomial.X ^ j.1) %ₘ P₀C
    set c : ℂ := ((f.leadingCoeff⁻¹ : ℝ) : ℂ) * x₀
    have hP₀C_mon : P₀C.Monic := hP₀_mon.map _
    have hP₀C_deg : P₀C.natDegree = m := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hP₀_deg]
    have hdiv := Polynomial.modByMonic_add_div (hC * Polynomial.X ^ j.1) P₀C
    have hq_deg : q = 0 ∨ q.natDegree < j.1 := by
      by_cases hq0 : q = 0
      · left; exact hq0
      · right
        have hP₀C_ne : P₀C ≠ 0 := hP₀C_mon.ne_zero
        have hr_lt : r.natDegree < m := by
          rcases eq_or_ne r 0 with hr0 | hrne
          · simp [hr0]; omega
          · rw [← hP₀C_deg]
            exact Polynomial.natDegree_modByMonic_lt _ hP₀C_mon (by
              intro h1; apply hrne; simp [r, h1])
        have hprod_eq : P₀C * q = hC * Polynomial.X ^ j.1 - r := by
          change r + P₀C * q = hC * Polynomial.X ^ j.1 at hdiv
          linear_combination hdiv
        have hprod_deg : (P₀C * q).natDegree = m + q.natDegree := by
          rw [Polynomial.natDegree_mul hP₀C_ne hq0, hP₀C_deg]
        have hhC_lt : hC = 0 ∨ hC.natDegree < m := by
          rcases hhR_deg with hlt | h0
          · right
            rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; exact hlt
          · left; simp [hC, h0]
        have hsub_lt : (hC * Polynomial.X ^ j.1 - r).natDegree < m + j.1 := by
          refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ (by omega))
          rcases hhC_lt with h0 | hlt
          · simp [h0]; omega
          · calc (hC * Polynomial.X ^ j.1).natDegree
                ≤ hC.natDegree + (Polynomial.X ^ j.1).natDegree := Polynomial.natDegree_mul_le
              _ = hC.natDegree + j.1 := by rw [Polynomial.natDegree_X_pow]
              _ < m + j.1 := by omega
        rw [hprod_eq] at hprod_deg
        omega
    have heq_rem : hC * Polynomial.X ^ j.1 = (r + Polynomial.C c * q) + Px * q := by
      have h1 : P₀C = Px + Polynomial.C c := by rw [hPx_eq]; ring
      calc hC * Polynomial.X ^ j.1 = r + P₀C * q := hdiv.symm
        _ = r + (Px + Polynomial.C c) * q := by rw [h1]
        _ = (r + Polynomial.C c * q) + Px * q := by ring
    have hdeg_rem : (r + Polynomial.C c * q).degree < Px.degree := by
      rw [Polynomial.degree_eq_natDegree hPx_mon.ne_zero, hPx_deg]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · rcases eq_or_ne r 0 with hr0 | hrne
        · simp [hr0]
        · rw [Polynomial.degree_eq_natDegree hrne]
          have hr_lt : r.natDegree < m := by
            rw [← hP₀C_deg]
            exact Polynomial.natDegree_modByMonic_lt _ hP₀C_mon (by
              intro h1; apply hrne; simp [r, h1])
          exact WithBot.coe_lt_coe.mpr hr_lt
      · rcases eq_or_ne (Polynomial.C c * q) 0 with h0 | hne
        · simp [h0]
        · rw [Polynomial.degree_eq_natDegree hne]
          have hqne : q ≠ 0 := fun h0 => hne (by simp [h0])
          have hqlt : q.natDegree < j.1 := hq_deg.resolve_left hqne
          have hle : (Polynomial.C c * q).natDegree ≤ q.natDegree := by
            calc (Polynomial.C c * q).natDegree
                ≤ (Polynomial.C c).natDegree + q.natDegree := Polynomial.natDegree_mul_le
              _ = q.natDegree := by rw [Polynomial.natDegree_C, zero_add]
          exact Nat.cast_lt.mpr (by have := j.2; omega)
    have hrem : (hC * Polynomial.X ^ j.1) %ₘ Px = r + Polynomial.C c * q := by
      rw [heq_rem, Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic hPx_mon, add_zero,
        (Polynomial.modByMonic_eq_self_iff hPx_mon).mpr hdeg_rem]
    rw [hrem, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hqj : q.coeff j.1 = 0 := by
      rcases hq_deg with h0 | hlt
      · simp [h0]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    rw [hqj, mul_zero, add_zero]
  have htr_eq : (mulMat Px hC m).trace = ((mulMat P₀ hR m).trace : ℂ) := by
    have h1 : (mulMat Px hC m).trace = (mulMat P₀C hC m).trace :=
      Finset.sum_congr rfl fun j _ => hdiag j
    rw [h1]
    have hmap : mulMat P₀C hC m = (mulMat P₀ hR m).map (algebraMap ℝ ℂ) :=
      (mulMat_map (algebraMap ℝ ℂ) hP₀_mon hR m).symm
    rw [hmap]
    simp [Matrix.trace, Matrix.diag]
  have hsum_h : (Px.roots.map hC.eval).sum = ((mulMat P₀ hR m).trace : ℂ) := by
    rw [← htr_eq]
    exact (mulMat_trace_eq_sum_roots m Px hPx_mon hPx_deg hC).symm
  have hg_split : ∀ z ∈ Px.roots, gC.eval z = ((a : ℂ) * x₀) + hC.eval z := by
    intro z hz
    have hz_f : fC.eval z = x₀ := by
      rw [← hroots_eq] at hz
      have hne : fC - Polynomial.C x₀ ≠ 0 := by
        intro h0
        have hd : (fC - Polynomial.C x₀).natDegree = m := by
          rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
        rw [h0, Polynomial.natDegree_zero] at hd; omega
      have hroot := (Polynomial.mem_roots hne).mp hz
      simpa [Polynomial.eval_sub, sub_eq_zero] using hroot
    have hh_eval : hC.eval z = gC.eval z - (a : ℂ) * fC.eval z := by
      simp [hC, hR, fC, gC]
    rw [hh_eval, hz_f]
    ring
  rw [hroots_eq]
  have hmap_eq : Px.roots.map gC.eval = Px.roots.map (fun z => (a : ℂ) * x₀ + hC.eval z) :=
    Multiset.map_congr rfl hg_split
  rw [hmap_eq]
  have hsum_add : (Px.roots.map (fun z => (a : ℂ) * x₀ + hC.eval z)).sum =
      (Px.roots.card : ℂ) * ((a : ℂ) * x₀) + (Px.roots.map hC.eval).sum := by
    have : ∀ (s : Multiset ℂ), (s.map (fun z => (a : ℂ) * x₀ + hC.eval z)).sum =
        (s.card : ℂ) * ((a : ℂ) * x₀) + (s.map hC.eval).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons w s ihs =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one, ihs]
        ring
    exact this Px.roots
  rw [hsum_add, complex_roots_card_eq_natDegree, hPx_deg, hsum_h]
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  push_cast
  field_simp [hm0]

end OnePoleFibreMean

section TwoPolesFibreMean

/-- Recursive downward reduction step for `j < q`: given `u` of degree `≤ 2q` and `s` steps,
produces `(cs : Fin s → ℝ, rem : Polynomial ℝ)` with `rem.natDegree < 2q` such that
`u - (∑ t : Fin s, C (cs t) * X^t) * fNum = X^s * rem`. -/
private noncomputable def laurentLowerReduce (fNum : Polynomial ℝ) (u : Polynomial ℝ) :
    (s : ℕ) → (Fin s → ℝ) × Polynomial ℝ
  | 0 => (Fin.elim0, u)
  | s + 1 =>
    let c₀ : ℝ := u.coeff 0 / fNum.coeff 0
    let u₁ : Polynomial ℝ := (u - Polynomial.C c₀ * fNum) /ₘ Polynomial.X
    let res := laurentLowerReduce fNum u₁ s
    (Fin.cons c₀ res.1, res.2)

private lemma laurentLowerReduce_spec {fNum : Polynomial ℝ} {q : ℕ}
    (hf0 : fNum.coeff 0 ≠ 0) (hfdeg : fNum.natDegree ≤ 2 * q) :
    ∀ (s : ℕ) (u : Polynomial ℝ), u.natDegree ≤ 2 * q →
      let res := laurentLowerReduce fNum u s
      (1 ≤ s → res.2.natDegree < 2 * q ∨ res.2 = 0) ∧
      u - (∑ t : Fin s, Polynomial.C (res.1 t) * Polynomial.X ^ t.1) * fNum =
        Polynomial.X ^ s * res.2 := by
  intro s
  induction s with
  | zero =>
    intro u _
    refine ⟨by omega, ?_⟩
    simp [laurentLowerReduce]
  | succ s ih =>
    intro u hu
    simp only [laurentLowerReduce]
    set c₀ : ℝ := u.coeff 0 / fNum.coeff 0
    set diff := u - Polynomial.C c₀ * fNum
    have hdiff0 : diff.coeff 0 = 0 := by
      simp only [diff, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c₀]
      field_simp [hf0]
      ring
    have hX_dvd : Polynomial.X ∣ diff := by
      rw [Polynomial.X_dvd_iff]; exact hdiff0
    have hdiff_eq : diff = Polynomial.X * (diff /ₘ Polynomial.X) := by
      have hdiv := Polynomial.modByMonic_add_div diff Polynomial.X
      have hmod0 : diff %ₘ Polynomial.X = 0 := by
        rw [Polynomial.modByMonic_X, ← Polynomial.coeff_zero_eq_eval_zero, hdiff0, map_zero]
      rw [hmod0, zero_add] at hdiv
      exact hdiv.symm
    set u₁ := diff /ₘ Polynomial.X
    have hdiff_deg : diff.natDegree ≤ 2 * q := by
      calc diff.natDegree ≤ max u.natDegree (Polynomial.C c₀ * fNum).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 2 * q := max_le hu (by
            calc (Polynomial.C c₀ * fNum).natDegree
                ≤ (Polynomial.C c₀).natDegree + fNum.natDegree := Polynomial.natDegree_mul_le
              _ = fNum.natDegree := by rw [Polynomial.natDegree_C, zero_add]
              _ ≤ 2 * q := hfdeg)
    have hu₁_lt : u₁.natDegree < 2 * q ∨ u₁ = 0 := by
      by_cases hu₁0 : u₁ = 0
      · right; exact hu₁0
      · left
        have h1 : diff.natDegree = 1 + u₁.natDegree := by
          rw [hdiff_eq, Polynomial.natDegree_mul Polynomial.X_ne_zero hu₁0, Polynomial.natDegree_X]
        omega
    have hu₁_le : u₁.natDegree ≤ 2 * q := by
      rcases hu₁_lt with h | h
      · omega
      · simp [h]
    obtain ⟨hdeg_rec, hid_rec⟩ := ih u₁ hu₁_le
    refine ⟨fun _ => ?_, ?_⟩
    · cases s with
      | zero => simpa [laurentLowerReduce] using hu₁_lt
      | succ s' => exact hdeg_rec (by omega)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ]
      have hsum_X : (∑ x : Fin s, Polynomial.C ((laurentLowerReduce fNum u₁ s).1 x) *
          Polynomial.X ^ (x.1 + 1)) =
          Polynomial.X * ∑ x : Fin s, Polynomial.C ((laurentLowerReduce fNum u₁ s).1 x) *
            Polynomial.X ^ x.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [pow_succ']; ring
      rw [hsum_X, add_mul, mul_assoc, pow_succ']
      calc u - (Polynomial.C c₀ * fNum + Polynomial.X *
              ((∑ x : Fin s, Polynomial.C ((laurentLowerReduce fNum u₁ s).1 x) * Polynomial.X ^ x.1) *
                fNum))
          = diff - Polynomial.X * ((∑ x : Fin s, Polynomial.C ((laurentLowerReduce fNum u₁ s).1 x) *
              Polynomial.X ^ x.1) * fNum) := by simp only [diff]; ring
        _ = Polynomial.X * (u₁ - (∑ x : Fin s, Polynomial.C ((laurentLowerReduce fNum u₁ s).1 x) *
              Polynomial.X ^ x.1) * fNum) := by rw [hdiff_eq]; ring
        _ = Polynomial.X * (Polynomial.X ^ s * (laurentLowerReduce fNum u₁ s).2) := by rw [hid_rec]
        _ = Polynomial.X * Polynomial.X ^ s * (laurentLowerReduce fNum u₁ s).2 := by ring

/-- Recursive upward reduction step for `j = q + s` (`0 ≤ s < q`): given `u` of degree `≤ 2q + s`,
reduces modulo `fNum` from the top so `u - (∑ t : Fin (s+1), C (ds t) * X^t) * fNum = rem` with
`rem.natDegree < 2q`. -/
private noncomputable def laurentUpperReduce (fNum : Polynomial ℝ) (q : ℕ) (u : Polynomial ℝ) :
    (s : ℕ) → (Fin (s + 1) → ℝ) × Polynomial ℝ
  | 0 =>
    let d₀ : ℝ := u.coeff (2 * q) / fNum.coeff (2 * q)
    (fun _ => d₀, u - Polynomial.C d₀ * fNum)
  | s + 1 =>
    let ds : ℝ := u.coeff (2 * q + s + 1) / fNum.coeff (2 * q)
    let u₁ : Polynomial ℝ := u - Polynomial.C ds * Polynomial.X ^ (s + 1) * fNum
    let res := laurentUpperReduce fNum q u₁ s
    (Fin.snoc res.1 ds, res.2)

private lemma laurentUpperReduce_spec {fNum : Polynomial ℝ} {q : ℕ}
    (hfdeg : fNum.natDegree = 2 * q) (hq : 1 ≤ q) :
    ∀ (s : ℕ) (u : Polynomial ℝ), u.natDegree ≤ 2 * q + s →
      let res := laurentUpperReduce fNum q u s
      (res.2.natDegree < 2 * q ∨ res.2 = 0) ∧
      u - (∑ t : Fin (s + 1), Polynomial.C (res.1 t) * Polynomial.X ^ t.1) * fNum = res.2 := by
  have hf0 : fNum ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hfdeg; omega
  have hftop : fNum.coeff (2 * q) ≠ 0 := by
    rw [← hfdeg, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  intro s
  induction s with
  | zero =>
    intro u hu
    simp only [laurentUpperReduce]
    set d₀ := u.coeff (2 * q) / fNum.coeff (2 * q)
    set rem := u - Polynomial.C d₀ * fNum
    have hrem_le : rem.natDegree ≤ 2 * q := by
      calc rem.natDegree ≤ max u.natDegree (Polynomial.C d₀ * fNum).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 2 * q := max_le hu (by
            calc (Polynomial.C d₀ * fNum).natDegree
                ≤ (Polynomial.C d₀).natDegree + fNum.natDegree := Polynomial.natDegree_mul_le
              _ = 2 * q := by rw [Polynomial.natDegree_C, zero_add, hfdeg])
    have hrem_top : rem.coeff (2 * q) = 0 := by
      simp only [rem, Polynomial.coeff_sub, Polynomial.coeff_C_mul, d₀]
      field_simp [hftop]; ring
    refine ⟨?_, by simp [rem]⟩
    by_cases hr0 : rem = 0
    · right; exact hr0
    · left
      by_contra hge
      have heq : rem.natDegree = 2 * q := by omega
      have hlc : rem.coeff (2 * q) ≠ 0 := by
        rw [← heq, Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr hr0
      exact hlc hrem_top
  | succ s ih =>
    intro u hu
    simp only [laurentUpperReduce]
    set ds := u.coeff (2 * q + s + 1) / fNum.coeff (2 * q)
    set u₁ := u - Polynomial.C ds * Polynomial.X ^ (s + 1) * fNum
    have hu₁_le' : u₁.natDegree ≤ 2 * q + s + 1 := by
      calc u₁.natDegree ≤ max u.natDegree (Polynomial.C ds * Polynomial.X ^ (s + 1) * fNum).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 2 * q + s + 1 := max_le hu (by
            calc (Polynomial.C ds * Polynomial.X ^ (s + 1) * fNum).natDegree
                ≤ (Polynomial.C ds * Polynomial.X ^ (s + 1)).natDegree + fNum.natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ ((Polynomial.C ds).natDegree + (Polynomial.X ^ (s + 1)).natDegree) + fNum.natDegree := by
                  gcongr; exact Polynomial.natDegree_mul_le
              _ = 2 * q + s + 1 := by
                  rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow, hfdeg]; omega)
    have hu₁_top : u₁.coeff (2 * q + s + 1) = 0 := by
      simp only [u₁, Polynomial.coeff_sub]
      have hc : (Polynomial.C ds * Polynomial.X ^ (s + 1) * fNum).coeff (2 * q + s + 1) =
          ds * fNum.coeff (2 * q) := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        simp only [show s + 1 ≤ 2 * q + s + 1 by omega, ↓reduceIte,
          show 2 * q + s + 1 - (s + 1) = 2 * q by omega]
      rw [hc]
      simp only [ds]
      field_simp [hftop]; ring
    have hu₁_le : u₁.natDegree ≤ 2 * q + s := by
      by_cases h0 : u₁ = 0
      · simp [h0]
      · by_contra hgt
        have heq : u₁.natDegree = 2 * q + s + 1 := by omega
        have hlc : u₁.coeff (2 * q + s + 1) ≠ 0 := by
          rw [← heq, Polynomial.coeff_natDegree]
          exact Polynomial.leadingCoeff_ne_zero.mpr h0
        exact hlc hu₁_top
    obtain ⟨hdeg_rec, hid_rec⟩ := ih u₁ hu₁_le
    refine ⟨hdeg_rec, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
    calc u - ((∑ i : Fin (s + 1), Polynomial.C ((laurentUpperReduce fNum q u₁ s).1 i) *
            Polynomial.X ^ i.1 + Polynomial.C ds * Polynomial.X ^ (s + 1)) * fNum)
        = u₁ - (∑ i : Fin (s + 1), Polynomial.C ((laurentUpperReduce fNum q u₁ s).1 i) *
            Polynomial.X ^ i.1) * fNum := by simp only [u₁]; ring
      _ = (laurentUpperReduce fNum q u₁ s).2 := hid_rec

private noncomputable def laurentMatA₁ (fNum gNum : Polynomial ℝ) (q : ℕ) :
    Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ :=
  Matrix.of fun i j =>
    if hj : j.1 < q then
      if hij : j.1 ≤ i.1 ∧ i.1 < q then
        (laurentLowerReduce fNum gNum (q - j.1)).1 ⟨i.1 - j.1, by omega⟩
      else 0
    else
      if hij : q ≤ i.1 ∧ i.1 ≤ j.1 then
        (laurentUpperReduce fNum q (gNum * Polynomial.X ^ (j.1 - q)) (j.1 - q)).1
          ⟨i.1 - q, by omega⟩
      else 0

private noncomputable def laurentMatA₀ (fNum gNum : Polynomial ℝ) (q : ℕ) :
    Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ :=
  Matrix.of fun i j =>
    if j.1 < q then
      (laurentLowerReduce fNum gNum (q - j.1)).2.coeff i.1
    else
      (laurentUpperReduce fNum q (gNum * Polynomial.X ^ (j.1 - q)) (j.1 - q)).2.coeff i.1

private lemma laurentMatA₁_diag_lo (fNum gNum : Polynomial ℝ) (q : ℕ) (j : Fin (2 * q))
    (hj : j.1 < q) :
    laurentMatA₁ fNum gNum q j j = gNum.coeff 0 / fNum.coeff 0 := by
  simp only [laurentMatA₁, Matrix.of_apply, dite_eq_left hj,
    dite_eq_left (⟨le_refl _, hj⟩ : j.1 ≤ j.1 ∧ j.1 < q), Nat.sub_self]
  obtain ⟨s, hs⟩ : ∃ s, q - j.1 = s + 1 := ⟨q - j.1 - 1, by omega⟩
  have hcons : ∀ (n : ℕ) (hn : n = s + 1) (h0 : 0 < n),
      (laurentLowerReduce fNum gNum n).1 ⟨0, h0⟩ = gNum.coeff 0 / fNum.coeff 0 := by
    intro n hn h0
    subst hn
    rfl
  exact hcons (q - j.1) hs (by omega)

private lemma laurentMatA₁_diag_hi (fNum gNum : Polynomial ℝ) (q : ℕ) (j : Fin (2 * q))
    (hj : ¬ j.1 < q) :
    laurentMatA₁ fNum gNum q j j = gNum.coeff (2 * q) / fNum.coeff (2 * q) := by
  simp only [laurentMatA₁, Matrix.of_apply, dite_eq_right hj,
    dite_eq_left (by omega : q ≤ j.1 ∧ j.1 ≤ j.1)]
  have hlast : ∀ (s : ℕ) (u : Polynomial ℝ),
      (laurentUpperReduce fNum q u s).1 ⟨s, Nat.lt_succ_self s⟩ =
        u.coeff (2 * q + s) / fNum.coeff (2 * q) := by
    intro s u
    cases s with
    | zero => simp [laurentUpperReduce]
    | succ s' =>
      simp only [laurentUpperReduce]
      rw [show (⟨s' + 1, Nat.lt_succ_self (s' + 1)⟩ : Fin (s' + 2)) = Fin.last (s' + 1) from rfl,
        Fin.snoc_last, add_assoc]
  rw [hlast (j.1 - q) (gNum * Polynomial.X ^ (j.1 - q))]
  have hc : (gNum * Polynomial.X ^ (j.1 - q)).coeff (2 * q + (j.1 - q)) = gNum.coeff (2 * q) := by
    rw [mul_comm, Polynomial.coeff_X_pow_mul']
    simp only [show j.1 - q ≤ 2 * q + (j.1 - q) by omega, ↓reduceIte,
      show 2 * q + (j.1 - q) - (j.1 - q) = 2 * q by omega]
  rw [hc]

private lemma laurentMatA₁_sq_trace (fNum gNum : Polynomial ℝ) (q : ℕ) :
    (laurentMatA₁ fNum gNum q * laurentMatA₁ fNum gNum q).trace =
      (q : ℝ) * ((gNum.coeff (2 * q) / fNum.coeff (2 * q)) ^ 2 +
        (gNum.coeff 0 / fNum.coeff 0) ^ 2) := by
  set A₁ := laurentMatA₁ fNum gNum q
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hdiag_sq : ∀ i : Fin (2 * q), ∑ k : Fin (2 * q), A₁ i k * A₁ k i = (A₁ i i) ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · ring
    · intro k _ hki
      have hne : k.1 ≠ i.1 := fun h => hki (Fin.ext h)
      by_cases hi : i.1 < q
      · by_cases hk : k.1 < q
        · by_cases hlt : k.1 < i.1
          · have : A₁ k i = 0 := by
              simp only [A₁, laurentMatA₁, Matrix.of_apply, dite_eq_left hi,
                dite_eq_right (by omega : ¬ (i.1 ≤ k.1 ∧ k.1 < q))]
            rw [this, mul_zero]
          · have : A₁ i k = 0 := by
              simp only [A₁, laurentMatA₁, Matrix.of_apply, dite_eq_left hk,
                dite_eq_right (by omega : ¬ (k.1 ≤ i.1 ∧ i.1 < q))]
            rw [this, zero_mul]
        · have : A₁ i k = 0 := by
            simp only [A₁, laurentMatA₁, Matrix.of_apply, dite_eq_right hk,
              dite_eq_right (by omega : ¬ (q ≤ i.1 ∧ i.1 ≤ k.1))]
          rw [this, zero_mul]
      · by_cases hk : k.1 < q
        · have : A₁ i k = 0 := by
            simp only [A₁, laurentMatA₁, Matrix.of_apply, dite_eq_left hk,
              dite_eq_right (by omega : ¬ (k.1 ≤ i.1 ∧ i.1 < q))]
          rw [this, zero_mul]
        · by_cases hlt : k.1 < i.1
          · have : A₁ i k = 0 := by
              simp only [A₁, laurentMatA₁, Matrix.of_apply, dite_eq_right hk,
                dite_eq_right (by omega : ¬ (q ≤ i.1 ∧ i.1 ≤ k.1))]
            rw [this, zero_mul]
          · have : A₁ k i = 0 := by
              simp only [A₁, laurentMatA₁, Matrix.of_apply, dite_eq_right hi,
                dite_eq_right (by omega : ¬ (q ≤ k.1 ∧ k.1 ≤ i.1))]
            rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl fun i _ => hdiag_sq i]
  have hsplit : (Finset.univ : Finset (Fin (2 * q))) =
      Finset.univ.filter (fun i : Fin (2 * q) => i.1 < q) ∪
      Finset.univ.filter (fun i : Fin (2 * q) => ¬ i.1 < q) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em (i.1 < q)
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (2 * q) => i.1 < q))
      (Finset.univ.filter (fun i : Fin (2 * q) => ¬ i.1 < q)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2; exact hi2.2 hi1.2
  rw [hsplit, Finset.sum_union hdisj]
  have hcard_lo : (Finset.univ.filter (fun i : Fin (2 * q) => i.1 < q)).card = q := by
    have : (Finset.univ.filter (fun i : Fin (2 * q) => i.1 < q)).card = (Finset.range q).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2
      · intro a _ b _ h; exact Fin.ext h
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨⟨r, by omega⟩, by simp [hr], rfl⟩
    rw [this, Finset.card_range]
  have hcard_hi : (Finset.univ.filter (fun i : Fin (2 * q) => ¬ i.1 < q)).card = q := by
    have htot := Finset.card_union_of_disjoint hdisj
    rw [← hsplit, Finset.card_univ, Fintype.card_fin, hcard_lo] at htot
    omega
  have hsum_lo : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * q) => i.1 < q), (A₁ i i) ^ 2 =
      (q : ℝ) * (gNum.coeff 0 / fNum.coeff 0) ^ 2 := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * q) => i.1 < q), (A₁ i i) ^ 2 =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * q) => i.1 < q),
          (gNum.coeff 0 / fNum.coeff 0) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by
        simp only [Finset.mem_filter] at hi
        exact congrArg (· ^ 2) (laurentMatA₁_diag_lo fNum gNum q i hi.2)
    rw [hcongr, Finset.sum_const, hcard_lo, nsmul_eq_mul]
  have hsum_hi : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * q) => ¬ i.1 < q), (A₁ i i) ^ 2 =
      (q : ℝ) * (gNum.coeff (2 * q) / fNum.coeff (2 * q)) ^ 2 := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * q) => ¬ i.1 < q), (A₁ i i) ^ 2 =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * q) => ¬ i.1 < q),
          (gNum.coeff (2 * q) / fNum.coeff (2 * q)) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by
        simp only [Finset.mem_filter] at hi
        exact congrArg (· ^ 2) (laurentMatA₁_diag_hi fNum gNum q i hi.2)
    rw [hcongr, Finset.sum_const, hcard_hi, nsmul_eq_mul]
  rw [hsum_lo, hsum_hi]
  ring

private lemma laurentMat_mul_X_pow {fNum gNum : Polynomial ℝ} {q : ℕ}
    (hq : 1 ≤ q)
    (hfdeg : fNum.natDegree = 2 * q) (hgdeg : gNum.natDegree = 2 * q)
    (hf0 : fNum.coeff 0 ≠ 0) (x₀ : ℂ) :
    let fNumC := fNum.map (algebraMap ℝ ℂ)
    let gNumC := gNum.map (algebraMap ℝ ℂ)
    let Fx := fNumC - Polynomial.C x₀ * Polynomial.X ^ q
    let Px := Polynomial.C ((fNum.leadingCoeff⁻¹ : ℝ) : ℂ) * Fx
    let M : Matrix (Fin (2 * q)) (Fin (2 * q)) ℂ :=
      x₀ • (laurentMatA₁ fNum gNum q).map (algebraMap ℝ ℂ) +
        (laurentMatA₀ fNum gNum q).map (algebraMap ℝ ℂ)
    mulMat Px (Polynomial.X ^ q) (2 * q) * M = mulMat Px gNumC (2 * q) := by
  intro fNumC gNumC Fx Px M
  set A₁ := laurentMatA₁ fNum gNum q
  set A₀ := laurentMatA₀ fNum gNum q
  set A₁C := A₁.map (algebraMap ℝ ℂ)
  set A₀C := A₀.map (algebraMap ℝ ℂ)
  have hf_ne : fNum ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hfdeg; omega
  have hflc : fNum.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hPx_mon : Px.Monic := by
    have hFx_lc : Fx.leadingCoeff = ((fNum.leadingCoeff : ℝ) : ℂ) := by
      have hfC_deg : fNumC.natDegree = 2 * q := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hfdeg]
      have hlt : (Polynomial.C x₀ * Polynomial.X ^ q).degree < fNumC.degree := by
        conv_rhs =>
          rw [Polynomial.degree_eq_natDegree (by intro h; rw [h, Polynomial.natDegree_zero] at hfC_deg; omega),
            hfC_deg]
        rcases eq_or_ne (Polynomial.C x₀ * Polynomial.X ^ q) 0 with h0 | hne
        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe (2 * q)
        · rw [Polynomial.degree_eq_natDegree hne]
          have hle : (Polynomial.C x₀ * Polynomial.X ^ q).natDegree ≤ q := by
            calc (Polynomial.C x₀ * Polynomial.X ^ q).natDegree
                ≤ (Polynomial.C x₀).natDegree + (Polynomial.X ^ q).natDegree :=
                  Polynomial.natDegree_mul_le
              _ = q := by rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
          exact Nat.cast_lt.mpr (by omega)
      rw [Polynomial.leadingCoeff_sub_of_degree_lt hlt]
      simp [fNumC, Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hFx_lc]
    exact_mod_cast inv_mul_cancel₀ hflc
  have hPx_dvd_Fx : Px ∣ Fx := ⟨Polynomial.C ((fNum.leadingCoeff : ℝ) : ℂ), by
    dsimp only [Px]
    rw [mul_right_comm, ← Polynomial.C_mul]
    have : ((fNum.leadingCoeff⁻¹ : ℝ) : ℂ) * ((fNum.leadingCoeff : ℝ) : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ hflc
    rw [this, map_one, one_mul]⟩
  have hcol : ∀ j : Fin (2 * q),
      (Polynomial.X ^ q * (∑ i : Fin (2 * q), Polynomial.C (M i j) * Polynomial.X ^ i.1)) %ₘ Px =
        (gNumC * Polynomial.X ^ j.1) %ₘ Px := by
    intro j
    set wj : Polynomial ℂ := ∑ i : Fin (2 * q), Polynomial.C (M i j) * Polynomial.X ^ i.1
    suffices hdvd : Fx ∣ gNumC * Polynomial.X ^ j.1 - Polynomial.X ^ q * wj by
      obtain ⟨k, hk⟩ := dvd_trans hPx_dvd_Fx hdvd
      have heq : gNumC * Polynomial.X ^ j.1 = Polynomial.X ^ q * wj + Px * k := by
        linear_combination hk
      rw [heq, Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic hPx_mon, add_zero]
    by_cases hj : j.1 < q
    · obtain ⟨hrem_deg, hid⟩ :=
        laurentLowerReduce_spec hf0 (le_of_eq hfdeg) (q - j.1) gNum (le_of_eq hgdeg)
      set cs := (laurentLowerReduce fNum gNum (q - j.1)).1
      set rem := (laurentLowerReduce fNum gNum (q - j.1)).2
      have hrem_poly : rem = ∑ i : Fin (2 * q), Polynomial.C (rem.coeff i.1) * Polynomial.X ^ i.1 :=
        poly_eq_sum_fin fun k hk => by
          rcases hrem_deg (by omega) with hlt | h0
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          · simp [h0]
      have hwj_eq : wj =
          Polynomial.C x₀ * (∑ t : Fin (q - j.1), Polynomial.C ((cs t : ℝ) : ℂ) *
            Polynomial.X ^ (j.1 + t.1)) + rem.map (algebraMap ℝ ℂ) := by
        have h1 : wj = Polynomial.C x₀ * (∑ i : Fin (2 * q), Polynomial.C (A₁C i j) * Polynomial.X ^ i.1) +
            (∑ i : Fin (2 * q), Polynomial.C (A₀C i j) * Polynomial.X ^ i.1) := by
          simp only [wj, M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
            add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1]
        congr 1
        · congr 1
          have hfilter : ∑ i : Fin (2 * q), Polynomial.C (A₁C i j) * Polynomial.X ^ i.1 =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * q) => j.1 ≤ i.1 ∧ i.1 < q),
                Polynomial.C (A₁C i j) * Polynomial.X ^ i.1 := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [A₁C, Matrix.map_apply, A₁, laurentMatA₁, Matrix.of_apply,
              dite_eq_left hj, dite_eq_right hi, map_zero, zero_mul]
          rw [hfilter]
          refine Finset.sum_bij (fun i hi => ⟨i.1 - j.1, by
            simp only [Finset.mem_filter] at hi; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb heq
            simp only [Finset.mem_filter] at ha hb
            have hval := congrArg Fin.val heq
            simp only at hval
            ext; omega
          · intro t _
            refine ⟨⟨j.1 + t.1, by have := t.2; omega⟩, ?_, by ext; simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := t.2; omega
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [A₁C, Matrix.map_apply, A₁, laurentMatA₁, Matrix.of_apply,
              dite_eq_left hj, dite_eq_left hi, cs]
            rw [show j.1 + (i.1 - j.1) = i.1 by omega]
            rfl
        · conv_rhs => rw [hrem_poly, Polynomial.map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [A₀C, A₀, laurentMatA₀, hj, rem]
      have hidC := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hid
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X] at hidC
      set S_poly : Polynomial ℂ :=
        ∑ t : Fin (q - j.1), Polynomial.C ((cs t : ℝ) : ℂ) * Polynomial.X ^ t.1
      have hS_shift : ∑ t : Fin (q - j.1), Polynomial.C ((cs t : ℝ) : ℂ) * Polynomial.X ^ (j.1 + t.1) =
          Polynomial.X ^ j.1 * S_poly := by
        simp only [S_poly, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by rw [pow_add]; ring
      have hpow_q : (Polynomial.X : Polynomial ℂ) ^ q = Polynomial.X ^ j.1 * Polynomial.X ^ (q - j.1) := by
        rw [← pow_add, show j.1 + (q - j.1) = q by omega]
      refine ⟨Polynomial.X ^ j.1 * S_poly, ?_⟩
      have h1 : gNumC = S_poly * fNumC + Polynomial.X ^ (q - j.1) * rem.map (algebraMap ℝ ℂ) := by
        linear_combination hidC
      rw [hwj_eq, hS_shift, h1, mul_add]
      have hterm : Polynomial.X ^ q * rem.map (algebraMap ℝ ℂ) =
          Polynomial.X ^ (q - j.1) * rem.map (algebraMap ℝ ℂ) * Polynomial.X ^ j.1 := by
        rw [hpow_q]; ring
      rw [hterm]
      ring
    · have hdeg_gj : (gNum * Polynomial.X ^ (j.1 - q)).natDegree ≤ 2 * q + (j.1 - q) := by
        calc (gNum * Polynomial.X ^ (j.1 - q)).natDegree
            ≤ gNum.natDegree + (Polynomial.X ^ (j.1 - q)).natDegree := Polynomial.natDegree_mul_le
          _ = 2 * q + (j.1 - q) := by rw [hgdeg, Polynomial.natDegree_X_pow]
      obtain ⟨hrem_deg, hid⟩ :=
        laurentUpperReduce_spec hfdeg hq (j.1 - q) (gNum * Polynomial.X ^ (j.1 - q)) hdeg_gj
      set ds := (laurentUpperReduce fNum q (gNum * Polynomial.X ^ (j.1 - q)) (j.1 - q)).1
      set rem := (laurentUpperReduce fNum q (gNum * Polynomial.X ^ (j.1 - q)) (j.1 - q)).2
      have hrem_poly : rem = ∑ i : Fin (2 * q), Polynomial.C (rem.coeff i.1) * Polynomial.X ^ i.1 :=
        poly_eq_sum_fin fun k hk => by
          rcases hrem_deg with hlt | h0
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          · simp [h0]
      have hwj_eq : wj =
          Polynomial.C x₀ * (∑ t : Fin (j.1 - q + 1), Polynomial.C ((ds t : ℝ) : ℂ) *
            Polynomial.X ^ (q + t.1)) + rem.map (algebraMap ℝ ℂ) := by
        have h1 : wj = Polynomial.C x₀ * (∑ i : Fin (2 * q), Polynomial.C (A₁C i j) * Polynomial.X ^ i.1) +
            (∑ i : Fin (2 * q), Polynomial.C (A₀C i j) * Polynomial.X ^ i.1) := by
          simp only [wj, M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
            add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1]
        congr 1
        · congr 1
          have hfilter : ∑ i : Fin (2 * q), Polynomial.C (A₁C i j) * Polynomial.X ^ i.1 =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * q) => q ≤ i.1 ∧ i.1 ≤ j.1),
                Polynomial.C (A₁C i j) * Polynomial.X ^ i.1 := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [A₁C, Matrix.map_apply, A₁, laurentMatA₁, Matrix.of_apply,
              dite_eq_right hj, dite_eq_right hi, map_zero, zero_mul]
          rw [hfilter]
          refine Finset.sum_bij (fun i hi => ⟨i.1 - q, by
            simp only [Finset.mem_filter] at hi; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb heq
            simp only [Finset.mem_filter] at ha hb
            have hval := congrArg Fin.val heq
            simp only at hval
            ext; omega
          · intro t _
            refine ⟨⟨q + t.1, by have := t.2; have := j.2; omega⟩, ?_, by ext; simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := t.2; omega
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [A₁C, Matrix.map_apply, A₁, laurentMatA₁, Matrix.of_apply,
              dite_eq_right hj, dite_eq_left hi, ds]
            rw [show q + (i.1 - q) = i.1 by omega]
            rfl
        · conv_rhs => rw [hrem_poly, Polynomial.map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [A₀C, A₀, laurentMatA₀, hj, rem]
      have hidC := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hid
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X] at hidC
      set S_poly : Polynomial ℂ :=
        ∑ t : Fin (j.1 - q + 1), Polynomial.C ((ds t : ℝ) : ℂ) * Polynomial.X ^ t.1
      have hS_shift : ∑ t : Fin (j.1 - q + 1), Polynomial.C ((ds t : ℝ) : ℂ) * Polynomial.X ^ (q + t.1) =
          Polynomial.X ^ q * S_poly := by
        simp only [S_poly, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by rw [pow_add]; ring
      have hpow_j : (Polynomial.X : Polynomial ℂ) ^ j.1 = Polynomial.X ^ q * Polynomial.X ^ (j.1 - q) := by
        rw [← pow_add, show q + (j.1 - q) = j.1 by omega]
      refine ⟨Polynomial.X ^ q * S_poly, ?_⟩
      rw [hwj_eq, hS_shift, hpow_j]
      have h1 : gNumC * Polynomial.X ^ (j.1 - q) = S_poly * fNumC + rem.map (algebraMap ℝ ℂ) := by
        linear_combination hidC
      calc gNumC * (Polynomial.X ^ q * Polynomial.X ^ (j.1 - q)) -
            Polynomial.X ^ q * (Polynomial.C x₀ * (Polynomial.X ^ q * S_poly) +
              rem.map (algebraMap ℝ ℂ))
          = Polynomial.X ^ q * (gNumC * Polynomial.X ^ (j.1 - q) -
              (Polynomial.C x₀ * (Polynomial.X ^ q * S_poly) + rem.map (algebraMap ℝ ℂ))) := by ring
        _ = Polynomial.X ^ q * (S_poly * fNumC - Polynomial.C x₀ * Polynomial.X ^ q * S_poly) := by
              rw [h1]; ring
        _ = (fNumC - Polynomial.C x₀ * Polynomial.X ^ q) * (Polynomial.X ^ q * S_poly) := by ring
  ext i j
  have hmod_sum :
      (Polynomial.X ^ q * (∑ k : Fin (2 * q), Polynomial.C (M k j) * Polynomial.X ^ k.1)) %ₘ Px =
        ∑ k : Fin (2 * q), Polynomial.C (M k j) * ((Polynomial.X ^ q * Polynomial.X ^ k.1) %ₘ Px) := by
    rw [Finset.mul_sum]
    have h1 : ∀ (s : Finset (Fin (2 * q))) (f : Fin (2 * q) → Polynomial ℂ),
        (∑ k ∈ s, f k) %ₘ Px = ∑ k ∈ s, (f k %ₘ Px) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [Polynomial.zero_modByMonic]
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ihs]
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show Polynomial.X ^ q * (Polynomial.C (M k j) * Polynomial.X ^ k.1) =
      Polynomial.C (M k j) * (Polynomial.X ^ q * Polynomial.X ^ k.1) by ring,
      C_mul_modByMonic]
  have hcolj := hcol j
  rw [hmod_sum] at hcolj
  have hcoeff := congrArg (fun p => p.coeff i.1) hcolj
  rw [Polynomial.finsetSum_coeff] at hcoeff
  simp only [mulMat, Matrix.mul_apply, Matrix.of_apply]
  rw [← hcoeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_C_mul, mul_comm]

/-- **Two-poles quadratic fibre mean**: For real balanced Laurent numerators `fNum, gNum` of
equal degree `2 * q` (`q ≥ 1`) with nonzero constant terms, let `r_+ = gNum.coeff (2q) / fNum.coeff (2q)`
and `r_- = gNum.coeff 0 / fNum.coeff 0`. Then there exist real scalars `c₁, c₀, d₁, d₀ : ℝ` such
that for EVERY `x₀ : ℂ`, setting `F_x₀ = fNumC - C x₀ * X^q`:
1. `(F_x₀.roots.map (fun z => gNumC.eval z / z^q)).sum = 2q * (c₁ * x₀ + c₀)`
2. `(F_x₀.roots.map (fun z => (gNumC.eval z / z^q)^2)).sum = 2q * (((r_+^2 + r_-^2) / 2) * x₀^2 + d₁ * x₀ + d₀)`. -/
theorem laurent_fibre_mean_quadratic {fNum gNum : Polynomial ℝ} {q : ℕ}
    (hq : 1 ≤ q)
    (hfdeg : fNum.natDegree = 2 * q) (hgdeg : gNum.natDegree = 2 * q)
    (hf0 : fNum.coeff 0 ≠ 0) :
    let rPos : ℝ := gNum.coeff (2 * q) / fNum.coeff (2 * q)
    let rNeg : ℝ := gNum.coeff 0 / fNum.coeff 0
    ∃ c₁ c₀ d₁ d₀ : ℝ, ∀ x₀ : ℂ,
      let fNumC := fNum.map (algebraMap ℝ ℂ)
      let gNumC := gNum.map (algebraMap ℝ ℂ)
      let Fx := fNumC - Polynomial.C x₀ * Polynomial.X ^ q
      (Fx.roots.map (fun z => gNumC.eval z / z ^ q)).sum =
        ((2 * q : ℕ) : ℂ) * ((c₁ : ℂ) * x₀ + (c₀ : ℂ)) ∧
      (Fx.roots.map (fun z => (gNumC.eval z / z ^ q) ^ 2)).sum =
        ((2 * q : ℕ) : ℂ) * ((((rPos ^ 2 + rNeg ^ 2) / 2 : ℝ) : ℂ) * x₀ ^ 2 +
          (d₁ : ℂ) * x₀ + (d₀ : ℂ)) := by
  intro rPos rNeg
  set A₁ := laurentMatA₁ fNum gNum q
  set A₀ := laurentMatA₀ fNum gNum q
  have hA₁_sq_trace : (A₁ * A₁).trace = (q : ℝ) * (rPos ^ 2 + rNeg ^ 2) :=
    laurentMatA₁_sq_trace fNum gNum q
  refine ⟨A₁.trace / (2 * q : ℝ), A₀.trace / (2 * q : ℝ),
          (A₁ * A₀ + A₀ * A₁).trace / (2 * q : ℝ), (A₀ * A₀).trace / (2 * q : ℝ), fun x₀ => ?_⟩
  set fNumC := fNum.map (algebraMap ℝ ℂ)
  set gNumC := gNum.map (algebraMap ℝ ℂ)
  set Fx := fNumC - Polynomial.C x₀ * Polynomial.X ^ q
  have hf_ne : fNum ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hfdeg; omega
  have hflc : fNum.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  set Px := Polynomial.C ((fNum.leadingCoeff⁻¹ : ℝ) : ℂ) * Fx
  have hFx_deg : Fx.natDegree = 2 * q := by
    have hfC_deg : fNumC.natDegree = 2 * q := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hfdeg]
    exact laurent_factor_natDegree hq hfC_deg x₀
  have hPx_mon : Px.Monic := by
    have hFx_lc : Fx.leadingCoeff = ((fNum.leadingCoeff : ℝ) : ℂ) := by
      have hfC_deg : fNumC.natDegree = 2 * q := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hfdeg]
      have hlt : (Polynomial.C x₀ * Polynomial.X ^ q).degree < fNumC.degree := by
        conv_rhs =>
          rw [Polynomial.degree_eq_natDegree (by intro h; rw [h, Polynomial.natDegree_zero] at hfC_deg; omega),
            hfC_deg]
        rcases eq_or_ne (Polynomial.C x₀ * Polynomial.X ^ q) 0 with h0 | hne
        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe (2 * q)
        · rw [Polynomial.degree_eq_natDegree hne]
          have hle : (Polynomial.C x₀ * Polynomial.X ^ q).natDegree ≤ q := by
            calc (Polynomial.C x₀ * Polynomial.X ^ q).natDegree
                ≤ (Polynomial.C x₀).natDegree + (Polynomial.X ^ q).natDegree :=
                  Polynomial.natDegree_mul_le
              _ = q := by rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
          exact Nat.cast_lt.mpr (by omega)
      rw [Polynomial.leadingCoeff_sub_of_degree_lt hlt]
      simp [fNumC, Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hFx_lc]
    exact_mod_cast inv_mul_cancel₀ hflc
  have hPx_deg : Px.natDegree = 2 * q := by
    rw [Polynomial.natDegree_C_mul (by exact_mod_cast inv_ne_zero hflc), hFx_deg]
  have hroots_eq : Fx.roots = Px.roots :=
    (Polynomial.roots_C_mul Fx (by exact_mod_cast inv_ne_zero hflc)).symm
  have hPx_c0 : Px.coeff 0 ≠ 0 := by
    simp only [Px, Fx, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      show ¬ (0 : ℕ) = q by omega, ↓reduceIte, mul_zero, sub_zero]
    have hfC0 : fNumC.coeff 0 ≠ 0 := by
      simp only [fNumC, Polynomial.coeff_map]
      exact (map_ne_zero (algebraMap ℝ ℂ)).mpr hf0
    exact mul_ne_zero (by exact_mod_cast inv_ne_zero hflc) hfC0
  have hcop : IsCoprime (Polynomial.X ^ q : Polynomial ℂ) Px := by
    have hX_cop : IsCoprime (Polynomial.X : Polynomial ℂ) Px := by
      have h1 : Px = Polynomial.C (Px.coeff 0) + Polynomial.X * (Px /ₘ Polynomial.X) := by
        have hdiv := Polynomial.modByMonic_add_div Px Polynomial.X
        rw [Polynomial.modByMonic_X, ← Polynomial.coeff_zero_eq_eval_zero] at hdiv
        exact hdiv.symm
      refine ⟨-Polynomial.C (Px.coeff 0)⁻¹ * (Px /ₘ Polynomial.X), Polynomial.C (Px.coeff 0)⁻¹, ?_⟩
      calc -Polynomial.C (Px.coeff 0)⁻¹ * (Px /ₘ Polynomial.X) * Polynomial.X +
            Polynomial.C (Px.coeff 0)⁻¹ * Px
          = Polynomial.C (Px.coeff 0)⁻¹ * (Px - Polynomial.X * (Px /ₘ Polynomial.X)) := by ring
        _ = Polynomial.C (Px.coeff 0)⁻¹ * Polynomial.C (Px.coeff 0) := by
            congr 1; linear_combination h1
        _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hPx_c0, map_one]
    exact hX_cop.pow_left
  obtain ⟨invXq, uP, hbez⟩ := hcop
  set A₁C := A₁.map (algebraMap ℝ ℂ)
  set A₀C := A₀.map (algebraMap ℝ ℂ)
  set M : Matrix (Fin (2 * q)) (Fin (2 * q)) ℂ := x₀ • A₁C + A₀C
  have hXM_eq : mulMat Px (Polynomial.X ^ q) (2 * q) * M = mulMat Px gNumC (2 * q) :=
    laurentMat_mul_X_pow hq hfdeg hgdeg hf0 x₀
  have hinv_mul : mulMat Px invXq (2 * q) * mulMat Px (Polynomial.X ^ q) (2 * q) = 1 := by
    rw [← mulMat_mul_eq hPx_mon hPx_deg, ← mulMat_one hPx_mon hPx_deg]
    ext i j
    simp only [mulMat, Matrix.of_apply]
    have heq : invXq * Polynomial.X ^ q * Polynomial.X ^ j.1 =
        1 * Polynomial.X ^ j.1 + Px * (-uP * Polynomial.X ^ j.1) := by
      have : invXq * Polynomial.X ^ q = 1 - uP * Px := by linear_combination hbez
      rw [this]; ring
    rw [heq, Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic hPx_mon, add_zero]
  have hM_eq : M = mulMat Px (invXq * gNumC) (2 * q) := by
    calc M = 1 * M := (Matrix.one_mul M).symm
      _ = (mulMat Px invXq (2 * q) * mulMat Px (Polynomial.X ^ q) (2 * q)) * M := by rw [hinv_mul]
      _ = mulMat Px invXq (2 * q) * (mulMat Px (Polynomial.X ^ q) (2 * q) * M) := by rw [Matrix.mul_assoc]
      _ = mulMat Px invXq (2 * q) * mulMat Px gNumC (2 * q) := by rw [hXM_eq]
      _ = mulMat Px (invXq * gNumC) (2 * q) := (mulMat_mul_eq hPx_mon hPx_deg _ _).symm
  have hM2_eq : M * M = mulMat Px ((invXq * gNumC) * (invXq * gNumC)) (2 * q) := by
    rw [hM_eq, ← mulMat_mul_eq hPx_mon hPx_deg]
  have heval_root : ∀ z ∈ Px.roots, (invXq * gNumC).eval z = gNumC.eval z / z ^ q := by
    intro z hz
    have hPz : Px.eval z = 0 := (Polynomial.mem_roots hPx_mon.ne_zero).mp hz
    have h1 := congrArg (fun p => p.eval z) hbez
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, hPz, mul_zero, add_zero] at h1
    have hzq : z ^ q ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h1; exact zero_ne_one h1
    rw [Polynomial.eval_mul, eq_div_iff hzq]
    calc invXq.eval z * gNumC.eval z * z ^ q = (invXq.eval z * z ^ q) * gNumC.eval z := by ring
      _ = gNumC.eval z := by rw [h1, one_mul]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have htr_map : ∀ (B : Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ),
      (B.map (algebraMap ℝ ℂ)).trace = (B.trace : ℂ) := fun B => by
    simp [Matrix.trace, Matrix.diag]
  constructor
  · rw [hroots_eq, ← Multiset.map_congr rfl heval_root,
      ← mulMat_trace_eq_sum_roots (2 * q) Px hPx_mon hPx_deg (invXq * gNumC), ← hM_eq]
    simp only [M, A₁C, A₀C, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr_map]
    push_cast
    field_simp [hq0]
  · have hsq_congr : ∀ z ∈ Px.roots, ((invXq * gNumC) * (invXq * gNumC)).eval z =
        (gNumC.eval z / z ^ q) ^ 2 := fun z hz => by
      rw [Polynomial.eval_mul, heval_root z hz, sq]
    rw [hroots_eq, ← Multiset.map_congr rfl hsq_congr,
      ← mulMat_trace_eq_sum_roots (2 * q) Px hPx_mon hPx_deg ((invXq * gNumC) * (invXq * gNumC)),
      ← hM2_eq]
    have hM2_expand : M * M =
        (x₀ ^ 2) • (A₁C * A₁C) + x₀ • (A₁C * A₀C + A₀C * A₁C) + (A₀C * A₀C) := by
      simp only [M, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, smul_add]
      abel
    have hmap_mul : ∀ (B₁ B₂ : Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ),
        (B₁.map (algebraMap ℝ ℂ)) * (B₂.map (algebraMap ℝ ℂ)) = (B₁ * B₂).map (algebraMap ℝ ℂ) := by
      intro B₁ B₂; ext i j; simp [Matrix.mul_apply]
    have hmap_add : ∀ (B₁ B₂ : Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ),
        (B₁.map (algebraMap ℝ ℂ)) + (B₂.map (algebraMap ℝ ℂ)) = (B₁ + B₂).map (algebraMap ℝ ℂ) := by
      intro B₁ B₂; ext i j; simp
    rw [hM2_expand]
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, A₁C, A₀C, hmap_mul, hmap_add,
      htr_map, hA₁_sq_trace]
    push_cast
    field_simp [hq0]

end TwoPolesFibreMean

end Erdos931
