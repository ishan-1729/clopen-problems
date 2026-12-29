import Mathlib

/- Adapted to Lean 4.34.1 from the author’s original formalization.
   Combined into one verification unit. Apache-2.0. -/


/-! A monic quartic can factor only through a linear or a monic quadratic divisor. -/
namespace Cyclovariety.Quartic
open Polynomial

noncomputable def polynomial {R : Type*} [CommRing R] (s t u v : R) : R[X] :=
  X^4 + C s * X^3 + C t * X^2 + C u * X + C v

private theorem monic_quadratic {R : Type*} [CommRing R] {q : R[X]} (hq : q.Monic)
    (hd : q.natDegree = 2) : q = X^2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  conv_lhs => rw [hq.as_sum]
  simp only [hd, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
    zero_add]
  ring

private theorem quadratic_mul {R : Type*} [CommRing R] (a b c d : R) :
    (X^2 + C a * X + C b) * (X^2 + C c * X + C d) =
      X^4 + C (a+c) * X^3 + C (b+d+a*c) * X^2 + C (a*d+b*c) * X + C (b*d) := by
  simp only [C_add, C_mul]
  ring

theorem irreducible_of_tests {R : Type*} [Field R] (s t u v : R)
    (noRoot : ∀ b : R, (-b)^4 + s*(-b)^3 + t*(-b)^2 + u*(-b) + v ≠ 0)
    (noPair : ∀ a b c d : R, v = b*d → u = a*d+b*c → t = b+d+a*c → s = a+c → False) :
    Irreducible (polynomial s t u v) := by
  set p := polynomial s t u v with hp
  have hm : p.Monic := by rw [hp]; unfold polynomial; monicity!
  have hd : p.natDegree = 4 := by rw [hp]; unfold polynomial; compute_degree!
  have h1 : p ≠ 1 := fun e => by rw [e] at hd; simp at hd
  rw [hm.irreducible_iff_lt_natDegree_lt h1]
  intro q hq hqd hdvd
  rw [hd] at hqd
  simp only [Finset.mem_Ioc] at hqd
  obtain ⟨r, hr⟩ := hdvd
  have hrm : r.Monic := hq.of_mul_monic_left (hr ▸ hm)
  have hrd : r.natDegree = 4 - q.natDegree := by
    have := congrArg natDegree hr
    rw [hq.natDegree_mul hrm, hd] at this
    omega
  obtain ⟨h0, h2⟩ := hqd
  have hcases : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hcases with hq1 | hq2
  · have hq' := hq.eq_X_add_C hq1
    generalize q.coeff 0 = u at hq'
    rw [hq'] at hr
    have h := congrArg (eval (-u)) hr
    simp only [hp, polynomial, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      neg_add_cancel, zero_mul] at h
    exact noRoot u h
  · have hr2 : r.natDegree = 2 := by omega
    have hq' := monic_quadratic hq hq2
    have hr' := monic_quadratic hrm hr2
    generalize q.coeff 1 = a at hq'
    generalize q.coeff 0 = b at hq'
    generalize r.coeff 1 = c at hr'
    generalize r.coeff 0 = d at hr'
    rw [hq', hr', quadratic_mul] at hr
    have e0 := congrArg (coeff · 0) hr
    have e1 := congrArg (coeff · 1) hr
    have e2 := congrArg (coeff · 2) hr
    have e3 := congrArg (coeff · 3) hr
    simp only [hp, polynomial, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at e0 e1 e2 e3
    norm_num at e0 e1 e2 e3
    exact noPair a b c d e0 e1 e2 e3

end Cyclovariety.Quartic


/-! Computing the polynomial of the critical values at conductor 30. -/

namespace Cyclovariety.ConductorThirty

def curve [CommRing K] (z : K) := z^8 - 8*z^6 + 22*z^4 - 20*z^2 + 8*z - 2
def criticalPoint [CommRing K] (z : K) := z^4 - 2*z^3 - 2*z^2 + 5*z - 1
def criticalValue [CommRing K] (v : K) := v^4 - 12*v^3 - 180*v^2 + 2147*v + 2705

theorem curve_at_root {K : Type*} [CommRing K] {z : K} (h : criticalPoint z = 0) :
    curve z = z^2 + 8*z - 3 := by
  unfold curve criticalPoint at *
  linear_combination (z^4 + 2*z^3 - 2*z^2 - 5*z - 1) * h

theorem value_at_root {K : Type*} [CommRing K] {z : K} (h : criticalPoint z = 0) :
    criticalValue (curve z) = 0 := by
  rw [curve_at_root h]
  unfold criticalValue criticalPoint at *
  linear_combination (z^4 + 34*z^3 + 430*z^2 + 2395*z + 4951) * h

private def constantTerm [CommRing K] (r s : K) := r^2+r*s+s^2 - 12*(r+s) - 180

private theorem factor_at_roots {K : Type*} [CommRing K] [IsDomain K] {r s : K}
    (hr : criticalValue r = 0) (hs : criticalValue s = 0) (hrs : r ≠ s) (x : K) :
    criticalValue x = (x-r)*(x-s)*(x^2+(r+s-12)*x+constantTerm r s) := by
  let d := r^3 + r^2*s + r*s^2 + s^3 - 12*(r^2+r*s+s^2) - 180*(r+s) + 2147
  have hprod : (r-s)*d = 0 := by
    unfold criticalValue at hr hs
    dsimp [d]
    linear_combination hr - hs
  have he := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hrs)
  dsimp [d] at he
  unfold criticalValue at hr ⊢
  unfold constantTerm
  linear_combination hr + (x-r)*he

private theorem discriminant_neg {r s : ℝ} (hr : r < -13) (hs : s < -1) :
    (r+s-12)^2 < 4 * constantTerm r s := by
  unfold constantTerm
  nlinarith only [hr, hs, sq_nonneg (r+13), sq_nonneg (s+1),
    mul_nonneg_of_nonpos_of_nonpos (show r+13 ≤ 0 by linarith) (show s+1 ≤ 0 by linarith)]

/-- The real critical-value quartic has exactly two real roots, one in each stated interval. -/
theorem real_roots :
    ∃ r ∈ Set.Ioo (-14 : ℝ) (-13), ∃ s ∈ Set.Ioo (-2 : ℝ) (-1),
      ∀ x : ℝ, criticalValue x = 0 ↔ x = r ∨ x = s := by
  have hc : Continuous (criticalValue : ℝ → ℝ) := by unfold criticalValue; fun_prop
  obtain ⟨r,hr,hr0⟩ := intermediate_value_Ioo' (show (-14 : ℝ) ≤ -13 by norm_num)
      hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo (criticalValue (-13)) (criticalValue (-14))
        by norm_num [Set.mem_Ioo, criticalValue])
  obtain ⟨s,hs,hs0⟩ := intermediate_value_Ioo (show (-2 : ℝ) ≤ -1 by norm_num)
      hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo (criticalValue (-2)) (criticalValue (-1))
        by norm_num [Set.mem_Ioo, criticalValue])
  refine ⟨r, hr, s, hs, ?_⟩
  intro x
  have hfac := factor_at_roots hr0 hs0 (show r ≠ s by linarith [hr.2, hs.1]) x
  have hd := discriminant_neg hr.2 hs.2
  have hq : 0 < x^2+(r+s-12)*x+constantTerm r s := by
    nlinarith only [hd, sq_nonneg (2*x+(r+s-12))]
  rw [hfac]
  simp [mul_eq_zero, hq.ne', sub_eq_zero]


/-- All four complex roots, with the two nonreal ones distinguished by their imaginary parts. -/
theorem complex_roots :
    ∃ r ∈ Set.Ioo (-14 : ℝ) (-13), ∃ s ∈ Set.Ioo (-2 : ℝ) (-1),
      ∃ u : ℂ, 0 < u.im ∧ ∀ z : ℂ,
        criticalValue z = 0 ↔ z = r ∨ z = s ∨ z = u ∨ z = star u := by
  obtain ⟨r,hr,s,hs,hroots⟩ := real_roots
  have hr0 := (hroots r).mpr (Or.inl rfl)
  have hs0 := (hroots s).mpr (Or.inr rfl)
  have hrC : criticalValue (r : ℂ) = 0 := by unfold criticalValue at hr0 ⊢; exact_mod_cast hr0
  have hsC : criticalValue (s : ℂ) = 0 := by unfold criticalValue at hs0 ⊢; exact_mod_cast hs0
  have hrs : (r : ℂ) ≠ s := by exact_mod_cast (show r ≠ s by linarith [hr.2,hs.1])
  let b := r+s-12
  let c := constantTerm r s
  let t := Real.sqrt (4*c-b^2)
  have hd := discriminant_neg hr.2 hs.2
  have ht : 0 < 4*c-b^2 := sub_pos.mpr hd
  have ht2 : t^2 = 4*c-b^2 := Real.sq_sqrt ht.le
  let u : ℂ := ⟨-b/2,t/2⟩
  refine ⟨r,hr,s,hs,u,half_pos (Real.sqrt_pos.2 ht), ?_⟩
  intro z
  have hbC : (b : ℂ) = (r : ℂ)+s-12 := by dsimp [b]; push_cast; ring
  have hcC : (c : ℂ) = constantTerm (r : ℂ) (s : ℂ) := by
    dsimp [c, constantTerm]; push_cast; ring
  have hadd : u + star u = -(b : ℂ) := by
    apply Complex.ext <;> simp [u]
  have hmul : u * star u = (c : ℂ) := by
    apply Complex.ext <;> simp [u, Complex.mul_re, Complex.mul_im]
    all_goals first | linear_combination ht2 / 4 | ring
  have hq : z^2+((r : ℂ)+s-12)*z+constantTerm (r : ℂ) (s : ℂ) =
      (z-u)*(z-star u) := by
    rw [← hbC, ← hcC, ← hmul]
    linear_combination z*hadd
  rw [factor_at_roots hrC hsC hrs, hq]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

/-- The reduced diagonal Hessian factors in the four contrast spaces are nonzero
at every critical-point quartic root. The integer Bézout identities apply over ℂ. -/
theorem hessian_residues_ne_zero {z : ℂ} (h : criticalPoint z = 0) :
    z ≠ 0 ∧ 32*z^3-32*z^2-76*z+48 ≠ 0 ∧ 4*z^2+2*z-8 ≠ 0 ∧
      -192*z^3+16*z^2+488*z ≠ 0 := by
  unfold criticalPoint at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hz
  · subst z; norm_num at h
  · have : (16180 : ℂ) = 0 := by
      linear_combination -(27*z^3+374*z^2-118*z-537)*hz + 4*(216*z^2+3208*z+2399)*h
    norm_num at this
  · have : (62 : ℂ) = 0 := by
      linear_combination -(5*z^3+2*z^2-30*z+15)*hz + 2*(10*z+29)*h
    norm_num at this
  · have : (172120 : ℂ) = 0 := by
      linear_combination (439*z^3+1338*z^2-4906*z+2621)*hz + 8*(10536*z^2+52306*z-21515)*h
    norm_num at this

open Polynomial

/-- All four critical values belong to one rational conjugacy class. The reduction
of their polynomial modulo two is X^4+X+1. -/
theorem criticalValue_irreducible : Irreducible (criticalValue (X : ℚ[X])) := by
  let P := criticalValue (X : ℤ[X])
  have hm : P.Monic := by dsimp [P,criticalValue]; monicity!
  have irr := Quartic.irreducible_of_tests (0 : ZMod 2) 0 1 1 (by decide) (by decide)
  have h2 : P.map (Int.castRingHom (ZMod 2)) = Quartic.polynomial 0 0 1 1 := by
    have coeff (n m : ℕ) (h : (n : ZMod 2) = m) :
        (n : (ZMod 2)[X]) = m := by simpa using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) h
    simp only [P, criticalValue, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_ofNat, Quartic.polynomial]
    have h12 : (12 : (ZMod 2)[X]) = 0 := (coeff 12 0 (by decide)).trans Nat.cast_zero
    have h180 : (180 : (ZMod 2)[X]) = 0 := (coeff 180 0 (by decide)).trans Nat.cast_zero
    have h2147 : (2147 : (ZMod 2)[X]) = 1 := coeff 2147 1 (by decide)
    have h2705 : (2705 : (ZMod 2)[X]) = 1 := coeff 2705 1 (by decide)
    simp [h12, h180, h2147, h2705]
  have hP := hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) P (h2 ▸ irr)
  simpa [P,criticalValue] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hP

theorem criticalValue_minpoly {v : ℂ} (hv : criticalValue v = 0) :
    minpoly ℚ v = criticalValue (X : ℚ[X]) := by
  apply (minpoly.eq_of_irreducible_of_monic criticalValue_irreducible _ _).symm
  · simpa [criticalValue, map_ofNat] using hv
  · unfold criticalValue; monicity!

private theorem reciprocal_root {v : ℂ} (hv : v ≠ 0) (p : ℚ[X]) :
    aeval v p.reverse = 0 ↔ aeval v⁻¹ p = 0 := by
  let := invertibleOfNonzero (inv_ne_zero hv)
  simpa [aeval_def, invOf_eq_inv] using
    eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) v⁻¹ p

/-- Any rational polynomial vanishing at one reciprocal critical value must
vanish at every reciprocal critical value. -/
theorem reciprocal_propagation {v w : ℂ} (hv : criticalValue v = 0)
    (hw : criticalValue w = 0) (p : ℚ[X]) (hp : aeval v⁻¹ p = 0) : aeval w⁻¹ p = 0 := by
  have nonzero {z : ℂ} (h : criticalValue z = 0) : z ≠ 0 := by
    rintro rfl
    norm_num [criticalValue] at h
  apply (reciprocal_root (nonzero hw) p).mp
  apply aeval_eq_zero_of_dvd_aeval_eq_zero (p := criticalValue (X : ℚ[X]))
  · rw [← criticalValue_minpoly hv]
    exact minpoly.dvd ℚ v ((reciprocal_root (nonzero hv) p).mpr hp)
  · simpa [criticalValue, map_ofNat] using hw

end Cyclovariety.ConductorThirty


/-! Polynomial-coefficient differential relations under extension of the coefficient field.
The order descends to the base field, and Galois conjugation transports formal Taylor solutions. -/
noncomputable section
namespace Cyclovariety.AnnihilatorDescent
open Polynomial PowerSeries
open scoped Polynomial

variable {K E : Type*} [Field K] [Field E]
variable [Algebra K E]

/-- Apply a polynomial-coefficient differential operator to a formal series.
Index `i` multiplies the `i`th formal derivative. -/
def action {R : Type*} [Field R] {r : ℕ} (p : Fin (r+1) → R[X])
    (f : PowerSeries R) : PowerSeries R :=
  ∑ i, (p i : PowerSeries R) * (PowerSeries.derivative (R := R))^[i.val] f

omit [Algebra K E] in
private theorem derivative_map (φ : K →+* E) (f : PowerSeries K) (i : ℕ) :
    (PowerSeries.derivative (R := E))^[i] (PowerSeries.map φ f) =
      PowerSeries.map φ ((PowerSeries.derivative (R := K))^[i] f) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext n
    simp [PowerSeries.coeff_derivative,PowerSeries.coeff_map]

private def project (l : E →ₗ[K] K) (p : E[X]) : K[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange l l.map_zero⟩

private theorem coeff_project (l : E →ₗ[K] K) (p : E[X]) (n : ℕ) :
    (project l p).coeff n = l (p.coeff n) := rfl

private theorem project_action (l : E →ₗ[K] K) {r : ℕ} (p : Fin (r+1) → E[X])
    (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (action (fun i => project l (p i)) f) =
      l (PowerSeries.coeff n (action p (PowerSeries.map (algebraMap K E) f))) := by
  simp only [action,map_sum,PowerSeries.coeff_mul,Polynomial.coeff_coe,coeff_project,
    derivative_map,PowerSeries.coeff_map]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm (Polynomial.coeff _ _), ← Algebra.smul_def, map_smul,smul_eq_mul,mul_comm]

/-- A complex relation for a rational series descends with the same highest
derivative. The argument applies to every field extension. -/
theorem descend {r : ℕ} {p : Fin (r+1) → E[X]} (f : PowerSeries K)
    (htop : p (Fin.last r) ≠ 0)
    (h : action p (PowerSeries.map (algebraMap K E) f) = 0) :
    ∃ q : Fin (r+1) → K[X], q (Fin.last r) ≠ 0 ∧ action q f = 0 := by
  let a := (p (Fin.last r)).leadingCoeff
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr htop
  have hsep : ∃ l : E →ₗ[K] K, l a ≠ 0 := by
    by_contra! hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K a).mp hn)
  obtain ⟨l,hl⟩ := hsep
  refine ⟨fun i => project l (p i), ?_, ?_⟩
  · intro hzero
    have e := congrArg (fun q : K[X] => q.coeff (p (Fin.last r)).natDegree) hzero
    exact hl (by simpa only [coeff_project,Polynomial.coeff_natDegree,Polynomial.coeff_zero] using e)
  · ext n
    rw [project_action,h,map_zero,map_zero,map_zero]

omit [Algebra K E] in
private theorem map_action (φ : K →+* E) {r : ℕ} (p : Fin (r+1) → K[X]) (f : PowerSeries K) :
    action (fun i => (p i).map φ) (PowerSeries.map φ f) = PowerSeries.map φ (action p f) := by
  ext n
  simp [action,PowerSeries.coeff_mul,Polynomial.coeff_coe,
    PowerSeries.coeff_map,derivative_map]

/-- After clearing denominators, the same orders occur over the original and
extended fields. In particular the minimal order is invariant. -/
theorem order_iff (E : Type*) [Field E] [Algebra K E] (r : ℕ) (f : PowerSeries K) :
    (∃ p : Fin (r+1) → E[X], p (Fin.last r) ≠ 0 ∧
      action p (PowerSeries.map (algebraMap K E) f) = 0) ↔
    ∃ q : Fin (r+1) → K[X], q (Fin.last r) ≠ 0 ∧ action q f = 0 := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact descend f hp h
  · rintro ⟨q,hq,h⟩
    refine ⟨fun i => (q i).map (algebraMap K E), ?_, ?_⟩
    · simpa using hq
    · rw [map_action,h,map_zero]

/-- A polynomial-coefficient operator after translating the origin to `a`. -/
def atCenter {r : ℕ} (p : Fin (r+1) → K[X]) (a : E) (i : Fin (r+1)) : E[X] :=
  Polynomial.taylor a ((p i).map (algebraMap K E))

/-- The vector space of formal Taylor solutions at the specified center. -/
def solutions {r : ℕ} (p : Fin (r+1) → K[X]) (a : E) : Submodule E (PowerSeries E) :=
  LinearMap.ker (∑ i : Fin (r+1),
    (LinearMap.mulLeft E (atCenter p a i : PowerSeries E)).comp
      ((PowerSeries.derivative (R := E)).toLinearMap ^ i.val))

private theorem mem_solutions {r : ℕ} (p : Fin (r+1) → K[X]) (a : E) (f : PowerSeries E) :
    f ∈ solutions p a ↔ action (atCenter p a) f = 0 := by
  simp [solutions,action,LinearMap.mem_ker,LinearMap.sum_apply,Module.End.pow_apply]

theorem map_center {r : ℕ} (p : Fin (r+1) → K[X]) (a : E) (σ : E ≃ₐ[K] E)
    (i : Fin (r+1)) : (atCenter p a i).map σ.toRingEquiv.toRingHom = atCenter p (σ a) i := by
  have eq : (σ : E →+* E).comp (algebraMap K E) = algebraMap K E := by
    ext x
    exact σ.commutes x
  simp [atCenter,Polynomial.taylor_apply,Polynomial.map_comp,Polynomial.map_map,eq]

private theorem transport {r : ℕ} (p : Fin (r+1) → K[X]) (a : E) (σ : E ≃ₐ[K] E)
    {f : PowerSeries E} (hf : f ∈ solutions p a) :
    PowerSeries.map σ.toRingEquiv.toRingHom f ∈ solutions p (σ a) := by
  rw [mem_solutions] at hf ⊢
  have h := map_action σ.toRingEquiv.toRingHom (atCenter p a) f
  simpa only [map_center,hf,map_zero] using h

private def transportAddEquiv {r : ℕ} (p : Fin (r+1) → K[X]) (a : E) (σ : E ≃ₐ[K] E) :
    solutions p a ≃+ solutions p (σ a) where
  toFun f := ⟨_,transport p a σ f.property⟩
  invFun f := ⟨PowerSeries.map σ.symm.toRingEquiv.toRingHom f.val, by
    simpa only [AlgEquiv.symm_apply_apply] using transport p (σ a) σ.symm f.property⟩
  left_inv f := by
    apply Subtype.ext
    ext n
    exact σ.symm_apply_apply _
  right_inv f := by
    apply Subtype.ext
    ext n
    exact σ.apply_symm_apply _
  map_add' f g := Subtype.ext (map_add _ _ _)

/-- Coefficientwise Galois transport preserves the full dimension of the
formal Taylor solution space of a polynomial-coefficient operator. -/
theorem rank_at_conjugate {r : ℕ} (p : Fin (r+1) → K[X]) (a : E) (σ : E ≃ₐ[K] E) :
    Module.rank E (solutions p a) = Module.rank E (solutions p (σ a)) := by
  apply rank_eq_of_equiv_equiv (⇑σ) (transportAddEquiv p a σ) σ.bijective
  intro c f
  apply Subtype.ext
  ext n
  change PowerSeries.coeff n (PowerSeries.map σ.toRingEquiv.toRingHom (c • f.val)) =
    PowerSeries.coeff n (σ c • PowerSeries.map σ.toRingEquiv.toRingHom f.val)
  simp

/-- Extend a coefficient-field automorphism across an arbitrary algebraically
closed extension by fixing a transcendence basis. -/
private theorem extend_automorphism (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] (σ : F ≃+* F) :
    ∃ τ : Ω ≃+* Ω, ∀ x, τ (algebraMap F Ω x) = algebraMap F Ω (σ x) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F Ω
  let A := Algebra.adjoin F (Set.range ((↑) : s → Ω))
  let e := hs.1.aevalEquiv
  let g : A ≃+* A := (e.symm.toRingEquiv.trans (MvPolynomial.mapEquiv s σ)).trans e.toRingEquiv
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : s → Ω) hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω g, fun x => ?_⟩
  have hg : g (algebraMap F A x) = algebraMap F A (σ x) := by
    change e ((MvPolynomial.mapEquiv s σ) (e.symm (algebraMap F A x))) = _
    rw [e.symm.commutes]
    change e (MvPolynomial.map (σ : F →+* F) (MvPolynomial.C x)) = _
    rw [MvPolynomial.map_C]
    exact e.commutes (σ x)
  exact (IsAlgClosure.equivOfEquiv_algebraMap Ω Ω g (algebraMap F A x)).trans
    (congrArg (algebraMap A Ω) hg)

/-- The algebraically closed ambient field need not be algebraic over the
coefficient field. In particular this applies to complex solutions over ℚ. -/
theorem automorphism_of_conjugates [IsAlgClosed E]
    {a b : E} (ha : IsIntegral K a) (hb : IsIntegral K b) (hab : IsConjRoot K a b) :
    ∃ e : E ≃ₐ[K] E, e a = b := by
  let F := algebraicClosure K E
  let u : F := ⟨a,mem_algebraicClosure_iff'.mpr ha⟩
  let v : F := ⟨b,mem_algebraicClosure_iff'.mpr hb⟩
  have hvu : IsConjRoot K v u := (isConjRoot_algHom_iff F.val).mp hab.symm
  obtain ⟨σ,hσ⟩ := hvu.exists_algEquiv
  obtain ⟨τ,hτ⟩ := extend_automorphism F E σ.toRingEquiv
  let e : E ≃ₐ[K] E := { τ with
    commutes' x := by
      exact (hτ (algebraMap K F x)).trans (congrArg (algebraMap F E) (σ.commutes x)) }
  exact ⟨e,(hτ u).trans (congrArg (algebraMap F E) hσ)⟩

theorem rank_at_algebraic_conjugates [IsAlgClosed E] {r : ℕ} (p : Fin (r+1) → K[X])
    {a b : E} (ha : IsIntegral K a) (hb : IsIntegral K b) (hab : IsConjRoot K a b) :
    Module.rank E (solutions p a) = Module.rank E (solutions p b) := by
  obtain ⟨σ,rfl⟩ := automorphism_of_conjugates ha hb hab
  exact rank_at_conjugate p a σ

end Cyclovariety.AnnihilatorDescent

end


/-! Formal meromorphic solutions at a singular point of the differential equation. -/
noncomputable section
namespace Cyclovariety.AnnihilatorDescent
open Polynomial PowerSeries
open scoped Polynomial
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

omit [Algebra K E] in
private def leftMul (q : LaurentSeries E) : Module.End E (LaurentSeries E) where
  toFun f := q * f
  map_add' f g := mul_add q f g
  map_smul' c f := by
    change q * (c • f) = c • (q * f)
    rw [← HahnSeries.single_zero_mul_eq_smul, ← HahnSeries.single_zero_mul_eq_smul]
    ac_rfl

private def term {r : ℕ} (p : Fin (r+1) → K[X]) (a : E) (i : Fin (r+1)) :
    Module.End E (LaurentSeries E) :=
  let q : LaurentSeries E := HahnSeries.ofPowerSeries ℤ E (atCenter p a i : PowerSeries E)
  let m : Module.End E (LaurentSeries E) := leftMul q
  let d : Module.End E (LaurentSeries E) := LaurentSeries.derivative E
  m.comp (d ^ i.val)

/-- The space of formal Laurent solutions, allowing any finite pole order. -/
def laurentSolutions {r : ℕ} (p : Fin (r+1) → K[X]) (a : E) : Submodule E (LaurentSeries E) :=
  LinearMap.ker (∑ i, term p a i)

private def mapLaurent (σ : E ≃ₐ[K] E) : LaurentSeries E →+* LaurentSeries E where
  toFun f := f.map σ.toRingEquiv.toRingHom
  map_zero' := by ext; exact σ.map_zero
  map_one' := HahnSeries.map_one σ.toRingEquiv.toRingHom.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add σ.toRingEquiv.toRingHom.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul σ.toRingEquiv.toRingHom.toNonUnitalRingHom

private theorem laurent_map_poly (σ : E ≃ₐ[K] E) (q : E[X]) :
    mapLaurent σ ((q : PowerSeries E) : LaurentSeries E) =
      (((q.map σ.toRingEquiv.toRingHom : E[X]) : PowerSeries E) : LaurentSeries E) := by
  ext n
  change σ (((q : PowerSeries E) : LaurentSeries E).coeff n) = _
  simp only [PowerSeries.coeff_coe,Polynomial.coeff_coe,Polynomial.coeff_map]
  split_ifs <;> simp

private theorem laurent_map_diff (σ : E ≃ₐ[K] E) (i : ℕ) (f : LaurentSeries E) :
    mapLaurent σ ((LaurentSeries.derivative (V := E) E)^[i] f) =
      (LaurentSeries.derivative (V := E) E)^[i] (mapLaurent σ f) := by
  ext n
  change σ (((LaurentSeries.derivative (V := E) E)^[i] f).coeff n) = _
  simp only [LaurentSeries.derivative_iterate_coeff, map_zsmul]
  rfl

private theorem laurent_mem {r : ℕ} (p : Fin (r+1) → K[X]) (a : E) (f : LaurentSeries E) :
    f ∈ laurentSolutions p a ↔
      ∑ i : Fin (r+1), ((atCenter p a i : PowerSeries E) : LaurentSeries E) *
        (LaurentSeries.derivative (V := E) E)^[i.val] f = 0 := by
  simp [laurentSolutions,term,leftMul,LinearMap.mem_ker,LinearMap.sum_apply,Module.End.pow_apply]

private theorem laurent_transport {r : ℕ} (p : Fin (r+1) → K[X]) (a : E) (σ : E ≃ₐ[K] E)
    {f : LaurentSeries E} (hf : f ∈ laurentSolutions p a) :
    mapLaurent σ f ∈ laurentSolutions p (σ a) := by
  rw [laurent_mem] at hf ⊢
  simpa only [map_sum,map_mul,laurent_map_poly,map_center,laurent_map_diff,map_zero] using
    congrArg (mapLaurent σ) hf

private def laurentAddEquiv {r : ℕ} (p : Fin (r+1) → K[X]) (a : E) (σ : E ≃ₐ[K] E) :
    laurentSolutions p a ≃+ laurentSolutions p (σ a) where
  toFun f := ⟨_,laurent_transport p a σ f.property⟩
  invFun f := ⟨mapLaurent σ.symm f.val, by
    simpa only [AlgEquiv.symm_apply_apply] using laurent_transport p (σ a) σ.symm f.property⟩
  left_inv f := by
    apply Subtype.ext
    ext n
    exact σ.symm_apply_apply _
  right_inv f := by
    apply Subtype.ext
    ext n
    exact σ.apply_symm_apply _
  map_add' f g := Subtype.ext (map_add _ _ _)

/-- Equality of formal meromorphic solution dimensions under coefficient transport. -/
theorem laurent_rank {r : ℕ} (p : Fin (r+1) → K[X]) (a : E) (σ : E ≃ₐ[K] E) :
    Module.rank E (laurentSolutions p a) = Module.rank E (laurentSolutions p (σ a)) := by
  apply rank_eq_of_equiv_equiv (⇑σ) (laurentAddEquiv p a σ) σ.bijective
  intro c f
  apply Subtype.ext
  ext n
  change σ (c * f.val.coeff n) = σ c * σ (f.val.coeff n)
  exact σ.map_mul _ _

/-- Formal meromorphic solutions at any two algebraic conjugates have the same dimension. -/
theorem laurent_rank_at_conjugates [IsAlgClosed E] {r : ℕ} (p : Fin (r+1) → K[X])
    {a b : E} (ha : IsIntegral K a) (hb : IsIntegral K b) (hab : IsConjRoot K a b) :
    Module.rank E (laurentSolutions p a) = Module.rank E (laurentSolutions p b) := by
  obtain ⟨σ,rfl⟩ := automorphism_of_conjugates ha hb hab
  exact laurent_rank p a σ

/-- At any two of the four actual reciprocal critical values, both formal solution
dimensions agree for every rational polynomial-coefficient differential operator. -/
theorem critical_reciprocal_ranks {r : ℕ} (p : Fin (r+1) → ℚ[X]) {v w : ℂ}
    (hv : ConductorThirty.criticalValue v = 0) (hw : ConductorThirty.criticalValue w = 0) :
    Module.rank ℂ (solutions p v⁻¹) = Module.rank ℂ (solutions p w⁻¹) ∧
    Module.rank ℂ (laurentSolutions p v⁻¹) = Module.rank ℂ (laurentSolutions p w⁻¹) := by
  have integral {z : ℂ} (hz : ConductorThirty.criticalValue z = 0) : IsIntegral ℚ z := by
    apply minpoly.ne_zero_iff.mp
    rw [ConductorThirty.criticalValue_minpoly hz]
    exact ConductorThirty.criticalValue_irreducible.ne_zero
  have hconj : IsConjRoot ℚ v w :=
    (ConductorThirty.criticalValue_minpoly hv).trans (ConductorThirty.criticalValue_minpoly hw).symm
  obtain ⟨σ,rfl⟩ := automorphism_of_conjugates (integral hv) (integral hw) hconj
  rw [← map_inv₀]
  exact ⟨rank_at_conjugate p v⁻¹ σ,laurent_rank p v⁻¹ σ⟩

end Cyclovariety.AnnihilatorDescent

end

#print axioms Cyclovariety.ConductorThirty.complex_roots
#print axioms Cyclovariety.ConductorThirty.criticalValue_irreducible
#print axioms Cyclovariety.ConductorThirty.reciprocal_propagation
#print axioms Cyclovariety.AnnihilatorDescent.order_iff
#print axioms Cyclovariety.AnnihilatorDescent.critical_reciprocal_ranks

namespace Cyclovariety.AnnihilatorDescent
open Polynomial
open scoped Polynomial
/-- A common zero of every rational projection is a zero of the original
complex polynomial. Only finitely many basis elements are used. -/
private theorem eval_zero_of_projections (p : ℂ[X]) (z : ℂ)
    (h : ∀ l : ℂ →ₗ[ℚ] ℚ, aeval z (project l p) = 0) : p.eval z = 0 := by
  classical
  let b := Module.Free.chooseBasis ℚ ℂ
  let I := Finset.range (p.natDegree+1)
  let S := I.biUnion fun n => (b.repr (p.coeff n)).support
  have expand (n : ℕ) (hn : n ∈ I) :
      ∑ i ∈ S, b.coord i (p.coeff n) • b i = p.coeff n := by
    have hh : (b.repr (p.coeff n)).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun j => (b.repr (p.coeff j)).support) hn
    have e := b.linearCombination_repr (p.coeff n)
    rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ hh _ (by simp)] at e
    exact e
  have every (l : ℂ →ₗ[ℚ] ℚ) :
      ∑ n ∈ I, l (p.coeff n) • z^n = 0 := by
    have d : (project l p).natDegree ≤ p.natDegree := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      rw [coeff_project, coeff_eq_zero_of_natDegree_lt hn, map_zero]
    have he := h l
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le d)] at he
    exact he
  rw [eval_eq_sum_range]
  calc
    _ = ∑ n ∈ I, ∑ i ∈ S, (b.coord i (p.coeff n) • b i) * z^n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← Finset.sum_mul,expand n hn]
    _ = ∑ i ∈ S, b i * (∑ n ∈ I, b.coord i (p.coeff n) • z^n) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm]
    _ = 0 := by simp only [every,mul_zero,Finset.sum_const_zero]

/-- It suffices to detect one reciprocal value for rational operators.
This transfers vanishing of the leading coefficient at that point to
*every complex operator* at all conjugate points, even in higher order. -/
theorem all_complex_operators {f : PowerSeries ℚ} {v : ℂ}
    (hv : ConductorThirty.criticalValue v = 0)
    (detect : ∀ (r : ℕ) (q : Fin (r+1) → ℚ[X]), action q f = 0 →
      aeval v⁻¹ (q (Fin.last r)) = 0)
    {r : ℕ} (p : Fin (r+1) → ℂ[X])
    (hp : action p (PowerSeries.map (algebraMap ℚ ℂ) f) = 0)
    {w : ℂ} (hw : ConductorThirty.criticalValue w = 0) :
    (p (Fin.last r)).eval w⁻¹ = 0 := by
  apply eval_zero_of_projections
  intro l
  apply ConductorThirty.reciprocal_propagation hv hw
  apply detect r (fun i => project l (p i))
  ext n
  rw [project_action, hp, map_zero, map_zero, map_zero]
end Cyclovariety.AnnihilatorDescent
#print axioms Cyclovariety.AnnihilatorDescent.all_complex_operators

namespace Cyclovariety.AnnihilatorDescent
open Polynomial
open scoped Polynomial

/-- A point detected by every rational annihilator is detected by
every complex annihilator, without a hypothesis on its degree. -/
theorem all_complex_at {f : PowerSeries ℚ} {z : ℂ}
    (detect : ∀ (r : ℕ) (q : Fin (r+1) → ℚ[X]), action q f = 0 →
      aeval z (q (Fin.last r)) = 0)
    {r : ℕ} (p : Fin (r+1) → ℂ[X])
    (hp : action p (PowerSeries.map (algebraMap ℚ ℂ) f) = 0) :
    (p (Fin.last r)).eval z = 0 := by
  apply eval_zero_of_projections
  intro l
  apply detect r (fun i => project l (p i))
  ext n
  rw [project_action, hp, map_zero, map_zero, map_zero]

end Cyclovariety.AnnihilatorDescent
