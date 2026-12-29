import Asymptotic

/-!
# Total variation for cyclotomic character sums

The real and imaginary parts give a plane of eigenfunctions of the
translation Laplacian. We use the adjugate of their Gram matrix to
isolate one ordinary derivative at a time. This avoids differentiating
the test in the other coordinate. Both centered Gram entries and
their directional derivatives reduce to Fourier sums over signed
pairs of roots. The final comparison covers every Borel set.
-/

noncomputable section
namespace Cyclovariety.Stein.Normal
open Real MeasureTheory ProbabilityTheory Filter Set

def ρ (x : ℝ) := Real.exp (-(1/2) * x^2)
def partialMass (f : ℝ → ℝ) (x : ℝ) := ∫ t in Iic x, ρ t * f t
def solve (f : ℝ → ℝ) (x : ℝ) := Real.exp (x^2/2) * partialMass f x
def N := gaussianReal 0 1
instance : IsProbabilityMeasure N := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
theorem pos (x) : 0 < ρ x := Real.exp_pos _
theorem intρ : Integrable ρ := integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))
variable {f : ℝ → ℝ} (hc : Continuous f) (hb : ∀ x, |f x| ≤ 2)
    (hz : (∫ x, f x ∂N) = 0)

include hc hb in
theorem intf : Integrable (fun t => ρ t * f t) := by
  apply (intρ.mul_const 2).mono' (intρ.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards with t
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pos t)]
  exact mul_le_mul_of_nonneg_left (hb _) (pos t).le

include hz in
theorem mean_zero : (∫ t, ρ t * f t) = 0 := by
  rw [N,integral_gaussianReal_eq_integral_smul one_ne_zero] at hz
  have h (t : ℝ) : gaussianPDFReal 0 1 t • f t = (Real.sqrt (2 * π))⁻¹ * (ρ t * f t) := by
    simp only [gaussianPDFReal,smul_eq_mul,NNReal.coe_one,sub_zero,mul_one,ρ]
    rw [show -(t^2)/2 = -(1/2)*t^2 by ring,mul_assoc]
  simp_rw [h,integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

include hc hb in
theorem solve_deriv (x : ℝ) : HasDerivAt (solve f) (f x + x*solve f x) x := by
  let h (t) := ρ t * f t
  have c : Continuous h := by unfold h ρ; fun_prop
  have e : partialMass f = fun y => (∫ t in (0:ℝ)..y, h t) + partialMass f 0 := by
    ext y
    rw [← sub_eq_iff_eq_add]
    exact intervalIntegral.integral_Iic_sub_Iic (intf hc hb).integrableOn (intf hc hb).integrableOn
  have d : HasDerivAt (partialMass f) (ρ x * f x) x := by
    rw [e]
    exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
      ⟨univ,univ_mem,c.aestronglyMeasurable⟩ c.continuousAt).add_const _
  have w := ((((hasDerivAt_id' x).pow 2).div_const (2:ℝ)).exp).fun_mul d
  convert w using 1
  · rfl
  · have p : Real.exp (x^2/2) * ρ x = 1 := by
      rw [ρ,← Real.exp_add,show x^2/2 + -(1/2)*x^2 = 0 by ring,Real.exp_zero]
    unfold solve
    linear_combination -f x * p

theorem major (x y : ℝ) : ρ y ≤ Real.exp (x^2/2) * Real.exp (-x*y) := by
  rw [ρ,← Real.exp_add,Real.exp_le_exp]
  nlinarith [sq_nonneg (x-y)]

include hb in
theorem area_bound (s : Set ℝ) :
    |∫ t in s, ρ t * f t| ≤ (∫ t in s, ρ t) * 2 := by
  rw [← Real.norm_eq_abs,← integral_mul_const]
  apply norm_integral_le_of_norm_le (intρ.integrableOn.mul_const _)
  filter_upwards with y
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pos y)]
  exact mul_le_mul_of_nonneg_left (hb _) (pos y).le

include hc hb hz in
theorem xsolve (x : ℝ) : |x * solve f x| ≤ 2 := by
  rw [solve,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  have p : Real.exp (x^2/2) * (Real.exp (x^2/2) * Real.exp (-x*x)) = 1 := by
    rw [← Real.exp_add,← Real.exp_add,show x^2/2 + (x^2/2 + -x*x) = 0 by ring,Real.exp_zero]
  rcases lt_trichotomy x 0 with h | rfl | h
  · have l : |partialMass f x| ≤ Real.exp (x^2/2) * (Real.exp (-x*x) / (-x)) * 2 := by
      apply (area_bound hb (Iic x)).trans
      gcongr
      rw [← integral_exp_mul_Iic (neg_pos.mpr h),← integral_const_mul]
      apply integral_mono intρ.integrableOn _ (major x)
      exact (integrableOn_exp_mul_Iic (neg_pos.mpr h) _).const_mul _
    rw [abs_of_neg h]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (Real.exp_pos _).le) (neg_pos.mpr h).le).trans
    have nz := h.ne
    apply le_of_eq
    refine Eq.trans ?_ (show 2 * (Real.exp (x^2/2) * (Real.exp (x^2/2) * Real.exp (-x*x))) = 2 by rw [p,mul_one])
    field_simp
  · simp
  · have q := intervalIntegral.integral_Iic_add_Ioi
        ((intf hc hb).integrableOn (s:=Iic x)) (intf hc hb).integrableOn
    rw [mean_zero hz] at q
    have l : |partialMass f x| ≤ Real.exp (x^2/2) * (-Real.exp (-x*x) / (-x)) * 2 := by
      rw [partialMass,eq_neg_of_add_eq_zero_left q,abs_neg]
      apply (area_bound hb (Ioi x)).trans
      gcongr
      rw [← integral_exp_mul_Ioi (neg_neg_of_pos h),← integral_const_mul]
      apply integral_mono intρ.integrableOn _ (major x)
      exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos h) _).const_mul _
    rw [abs_of_pos h]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (Real.exp_pos _).le) h.le).trans
    have nz := h.ne'
    apply le_of_eq
    refine Eq.trans ?_ (show 2 * (Real.exp (x^2/2) * (Real.exp (x^2/2) * Real.exp (-x*x))) = 2 by rw [p,mul_one])
    field_simp

include hc hb hz in
theorem solve_bound (x : ℝ) : |solve f x| ≤ 18 := by
  by_cases h : |x| ≤ 1
  · have e : Real.exp (x^2/2) ≤ 3 := (Real.exp_le_exp.mpr
        (show x^2/2 ≤ 1 by nlinarith [sq_abs x,abs_nonneg x])).trans (by linarith [Real.exp_one_lt_d9])
    have m : (∫ t in Iic x, ρ t) ≤ 3 := by
      refine (setIntegral_le_integral intρ (Eventually.of_forall fun t => (pos t).le)).trans ?_
      unfold ρ
      rw [integral_gaussian]
      exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_lt_four]⟩)
    rw [solve,abs_mul,abs_of_pos (Real.exp_pos _)]
    apply (mul_le_mul e (area_bound hb (Iic x)) (abs_nonneg _) (by norm_num)).trans
    linarith
  · have q := xsolve hc hb hz x
    rw [abs_mul] at q
    nlinarith [abs_nonneg (solve f x)]

structure Solution (h : ℝ → ℝ) where
  g : ℝ → ℝ
  dg : ℝ → ℝ
  deriv : ∀ x, HasDerivAt g (dg x) x
  cd : Continuous dg
  eqn : ∀ x, dg x - x*g x = h x - ∫ t, h t ∂N
  bg : ∀ x, |g x| ≤ 18
  bd : ∀ x, |dg x| ≤ 4

def solution {h : ℝ → ℝ} (c : Continuous h) (b : ∀ x, |h x| ≤ 1) : Solution h := by
  let u := ∫ x, h x ∂N
  have i : Integrable h N := (integrable_const (1:ℝ)).mono' c.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using b x)
  have bu : |u| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    simpa [u] using (norm_integral_le_of_norm_le_const (μ:=N) (C:=1)
      (f:=h) (Eventually.of_forall fun x => by simpa using b x))
  let f x := h x - u
  have cf : Continuous f := c.sub continuous_const
  have bf (x) : |f x| ≤ 2 := (abs_sub _ _).trans (by linarith [b x])
  have mf : (∫ x, f x ∂N) = 0 := by
    unfold f
    rw [integral_sub i (integrable_const _)]
    simp [u]
  have cg : Continuous (solve f) := continuous_iff_continuousAt.mpr
    fun x => (solve_deriv cf bf x).continuousAt
  exact ⟨solve f,fun x => f x + x*solve f x,solve_deriv cf bf,cf.add (continuous_id.mul cg),
    fun x => add_sub_cancel_right _ _,solve_bound cf bf mf,
    fun x => (abs_add_le _ _).trans (by linarith [bf x,xsolve cf bf mf x])⟩
end Cyclovariety.Stein.Normal
end
#print axioms Cyclovariety.Stein.Normal.solution

noncomputable section
namespace Cyclovariety.Stein.Normal
open MeasureTheory Finset Filter Set ProbabilityTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {k : ℕ}
def tr (r : Axis k) (t : ℝ) := shift r (t / Real.sqrt k.totient)

theorem haar {g dg : Tor k → ℝ} (r : Axis k) (cg : Continuous g) (cdg : Continuous dg)
    (diff : ∀ x t, HasDerivAt (fun s => g (x + tr r s)) (dg (x + tr r t)) t) :
    (∫ x, dg x) = 0 := by
  have eq := haar_diff (tr r) (by simp [tr,shift_zero])
    (fun x => Complex.I * (g x : ℂ)) (fun x => (dg x : ℂ))
    (continuous_const.mul (Complex.continuous_ofReal.comp cg)) (Complex.continuous_ofReal.comp cdg)
    (fun x t => (diff x t).ofReal_comp.const_mul _)
  simpa [integral_complex_ofReal] using eq

def along (f : Tor k → ℝ) (D : Axis k → Tor k → ℝ) :=
  ∀ r x t, HasDerivAt (fun s => f (x + tr r s)) (D r (x + tr r t)) t

/-- A pair of real coordinates X and Z on the character torus.
U and V are their directional gradients. The two summation conditions
on R and S are the eigenfunction identities. M and P are the errors of
the two diagonal Gram entries, Q the mixed entry. The condition on
the second diagonal is multiplied by Q, permitting Z to vanish. -/
structure Plane (k : ℕ) where
  X : Tor k → ℝ
  Z : Tor k → ℝ
  U : Axis k → Tor k → ℝ
  V : Axis k → Tor k → ℝ
  R : Axis k → Tor k → ℝ
  S : Axis k → Tor k → ℝ
  M : Tor k → ℝ
  P : Tor k → ℝ
  Q : Tor k → ℝ
  W : Axis k → Tor k → ℝ
  Y : Axis k → Tor k → ℝ
  cx : Continuous X
  cz : Continuous Z
  cu : ∀ r, Continuous (U r)
  cv : ∀ r, Continuous (V r)
  cr : ∀ r, Continuous (R r)
  cs : ∀ r, Continuous (S r)
  cm : Continuous M
  cp : Continuous P
  cq : Continuous Q
  cw : ∀ r, Continuous (W r)
  cy : ∀ r, Continuous (Y r)
  dx : along X U
  dz : along Z V
  dp : along P W
  dq : along Q Y
  du : ∀ r x t, HasDerivAt (fun s => U r (x + tr r s)) (R r (x + tr r t)) t
  dv : ∀ r x t, HasDerivAt (fun s => V r (x + tr r s)) (S r (x + tr r t)) t
  rsum : ∀ x, (∑ r, R r x) = -X x
  ssum : ∀ x, (∑ r, S r x) = -Z x
  usq : ∀ x, (∑ r, U r x ^ 2) = 1 + M x
  cross : ∀ x, (∑ r, U r x * V r x) = Q x
  vsq : ∀ x, Q x * (∑ r, V r x ^ 2) = Q x * (1 + P x)

namespace Plane
variable (p : Plane k)

def det (x : Tor k) := (1+p.M x)*(1+p.P x)-p.Q x^2
def drift (x : Tor k) := -(p.P x * p.X x) + p.Q x * p.Z x +
  (∑ r, p.U r x * p.W r x) - ∑ r, p.V r x * p.Y r x
def err (x : Tor k) := 4 * |p.det x - 1| + 18 * |p.drift x|

attribute [local fun_prop] Plane.cx Plane.cz Plane.cu Plane.cv Plane.cr Plane.cs Plane.cm
  Plane.cp Plane.cq Plane.cw Plane.cy

theorem cerr : Continuous p.err := by
  unfold err det drift
  fun_prop

variable {h : ℝ → ℝ} (g : Solution h) (w w' : ℝ → ℝ)

/-- The first row of the adjugate applied to the gradients. -/
def H (r : Axis k) (x : Tor k) := (1+p.P x)*p.U r x - p.Q x * p.V r x
def J (r : Axis k) (x : Tor k) := (1+p.P x)*p.R r x - p.Q x * p.S r x +
  p.U r x * p.W r x - p.V r x * p.Y r x
def test (r : Axis k) (x : Tor k) := p.H r x * g.g (p.X x) * w (p.Z x)
def delta (r : Axis k) (x : Tor k) :=
  p.J r x * (g.g (p.X x) * w (p.Z x)) +
  p.H r x * p.U r x * (g.dg (p.X x) * w (p.Z x)) +
  p.H r x * p.V r x * (g.g (p.X x) * w' (p.Z x))

theorem Jsum (x : Tor k) : ∑ r, p.J r x = -p.X x + p.drift x := by
  unfold J drift
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,p.rsum,p.ssum]
  ring

theorem HUsum (x : Tor k) : ∑ r, p.H r x * p.U r x = p.det x := by
  have e (r : Axis k) : p.H r x * p.U r x =
      (1+p.P x)*p.U r x^2 - p.Q x * (p.U r x * p.V r x) := by unfold H; ring
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,p.usq,p.cross,det]
  ring

theorem HVsum (x : Tor k) : ∑ r, p.H r x * p.V r x = 0 := by
  have e (r : Axis k) : p.H r x * p.V r x =
      (1+p.P x)*(p.U r x*p.V r x) - p.Q x * p.V r x^2 := by unfold H; ring
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,p.cross,p.vsq]
  ring

theorem delta_sum (x : Tor k) :
    ∑ r, p.delta g w w' r x =
      (h (p.X x) - ∫ t, h t ∂N) * w (p.Z x) +
      ((p.det x - 1) * g.dg (p.X x) + p.drift x * g.g (p.X x)) * w (p.Z x) := by
  unfold delta
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,
    p.Jsum,p.HUsum,p.HVsum,← g.eqn]
  ring

theorem delta_zero (cw : Continuous (w ∘ p.Z)) (cw' : Continuous (w' ∘ p.Z))
    (dw : ∀ x, HasDerivAt w (w' (p.Z x)) (p.Z x)) :
    (∫ x, ∑ r, p.delta g w w' r x) = 0 := by
  have cg : Continuous g.g := continuous_iff_continuousAt.mpr fun x => (g.deriv x).continuousAt
  have cw0 : Continuous fun x => w (p.Z x) := cw
  have cw1 : Continuous fun x => w' (p.Z x) := cw'
  have ch (r) : Continuous (p.H r) := by unfold H; fun_prop
  have cj (r) : Continuous (p.J r) := by unfold J; fun_prop
  have cd (r) : Continuous (p.delta g w w' r) :=
    (((cj r).mul ((cg.comp p.cx).mul cw0)).add
      (((ch r).mul (p.cu r)).mul ((g.cd.comp p.cx).mul cw0))).add
        (((ch r).mul (p.cv r)).mul ((cg.comp p.cx).mul cw1))
  have z (r) : (∫ x, p.delta g w w' r x) = 0 := by
    refine haar (g:=p.test g w r) r ?_ (cd r) ?_
    · exact ((ch r).mul (cg.comp p.cx)).mul cw0
    intro x t
    have v := (((p.dp r x t).const_add 1).fun_mul (p.du r x t)).sub
      ((p.dq r x t).fun_mul (p.dv r x t))
    have a := (g.deriv _).comp t (p.dx r x t)
    have b := (dw (x + tr r t)).comp t (p.dz r x t)
    convert (v.fun_mul a).fun_mul b using 1
    · rfl
    · simp only [delta,H,J,Function.comp_apply,Pi.sub_apply]
      ring
  rw [integral_finsetSum _ (fun r _ =>
    (cd r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [z,sum_const_zero]

include g in
theorem weighted (ch : Continuous h)
    (cw : Continuous (w ∘ p.Z)) (cw' : Continuous (w' ∘ p.Z))
    (dw : ∀ x, HasDerivAt w (w' (p.Z x)) (p.Z x)) (nw : ∀ x, 0 ≤ w (p.Z x)) :
    |∫ x, (h (p.X x) - ∫ t, h t ∂N) * w (p.Z x)| ≤
      ∫ x, p.err x * w (p.Z x) := by
  have z := p.delta_zero g w w' cw cw' dw
  simp_rw [p.delta_sum] at z
  let e (x) := ((p.det x - 1) * g.dg (p.X x) + p.drift x * g.g (p.X x)) * w (p.Z x)
  have cg : Continuous g.g := continuous_iff_continuousAt.mpr fun x => (g.deriv x).continuousAt
  have cw0 : Continuous fun x => w (p.Z x) := cw
  have ce : Continuous e := by
    have base : Continuous fun x => ((p.det x - 1) * g.dg (p.X x) + p.drift x * g.g (p.X x)) := by
      have d := g.cd
      unfold det drift
      fun_prop
    exact base.mul cw0
  have ci : Continuous (fun x => (h (p.X x) - ∫ t, h t ∂N) * w (p.Z x)) :=
    ((ch.comp p.cx).sub continuous_const).mul cw0
  rw [integral_add (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ce.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at z
  rw [eq_neg_of_add_eq_zero_left z,abs_neg,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((p.cerr.mul cw0).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nw x)]
  apply mul_le_mul_of_nonneg_right _ (nw x)
  apply (abs_add_le _ _).trans
  unfold err
  rw [abs_mul,abs_mul,mul_comm (4:ℝ),mul_comm (18:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (g.bd _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (g.bg _) (abs_nonneg _))
end Plane
end Cyclovariety.Stein.Normal
end
#print axioms Cyclovariety.Stein.Normal.Plane.weighted

noncomputable section
namespace Cyclovariety.Stein.Normal
open MeasureTheory Finset Filter Set ProbabilityTheory
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {k : ℕ}

def partialMean (h : ℝ × ℝ → ℝ) (z : ℝ) := ∫ x, h (x,z) ∂N

theorem mean_cont {h : ℝ × ℝ → ℝ} (c : Continuous h) (b : ∀ x, |h x| ≤ 1) :
    Continuous (partialMean h) := by
  apply continuous_of_dominated (bound:=fun _ => (1:ℝ))
  · intro z
    exact (c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · intro z
    filter_upwards with x
    simpa using b (x,z)
  · exact integrable_const _
  · filter_upwards with x
    exact c.comp (continuous_const.prodMk continuous_id)

theorem mean_bdd {h : ℝ × ℝ → ℝ} (b : ∀ x, |h x| ≤ 1) (z : ℝ) :
    |partialMean h z| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  simpa [partialMean] using (norm_integral_le_of_norm_le_const (μ:=N) (C:=1)
    (f:=fun x => h (x,z)) (Eventually.of_forall fun x => by simpa using b (x,z)))

namespace Plane
variable (p : Plane k)

theorem partition {ε : ℝ} (ep : 0 < ε) :
    ∃ (s : Finset (Tor k)) (w : Tor k → ℝ → ℝ),
      (∀ i x, 0 ≤ w i (p.Z x)) ∧
      (∀ i x, ContDiffAt ℝ 1 (w i) (p.Z x)) ∧
      (∀ x, ∑ i ∈ s, w i (p.Z x) = 1) ∧
      (∀ i x, w i (p.Z x) ≠ 0 → dist (p.Z x) (p.Z i) < ε) := by
  let b (i : Tor k) : ContDiffBump (p.Z i) := ⟨ε/2, ε, by positivity, by linarith⟩
  obtain ⟨s,hs⟩ := (isCompact_range p.cz).elim_finite_subcover
    (fun i => Metric.ball (p.Z i) (ε/2)) (fun _ => Metric.isOpen_ball)
    (by rintro _ ⟨i,rfl⟩; exact mem_iUnion.mpr ⟨i,Metric.mem_ball_self (by positivity)⟩)
  let D (z : ℝ) := ∑ i ∈ s, b i z
  have d (x) : 0 < D (p.Z x) := by
    obtain ⟨i,ii,hi⟩ := mem_iUnion₂.mp (hs (mem_range_self x))
    apply sum_pos' (fun j _ => (b j).nonneg)
    exact ⟨i,ii,by rw [(b i).one_of_mem_closedBall (Metric.ball_subset_closedBall hi)]; norm_num⟩
  refine ⟨s,fun i z => b i z / D z,fun i x => div_nonneg (b i).nonneg (d x).le,?_,?_,?_⟩
  · intro i x
    exact (b i).contDiffAt.div
      ((ContDiff.sum (fun j (_ : j ∈ s) => (b j).contDiff)).contDiffAt) (d x).ne'
  · intro x
    rw [← sum_div]
    exact div_self (d x).ne'
  · intro i x hn
    by_contra! h
    exact hn (by dsimp only; rw [(b i).zero_of_le_dist h,zero_div])

end Plane
end Cyclovariety.Stein.Normal
end

noncomputable section
namespace Cyclovariety.Stein.Normal
open MeasureTheory Finset Filter Set ProbabilityTheory
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {k : ℕ}

namespace Plane
variable (p : Plane k)

/-- Smooth partitions of unity in the second coordinate extend the
weighted one-dimensional estimates to all continuous bounded tests. -/
theorem comparison {h : ℝ × ℝ → ℝ} (c : Continuous h) (b : ∀ x, |h x| ≤ 1) :
    |(∫ x, h (p.X x,p.Z x)) - (∫ x, partialMean h (p.Z x))| ≤ ∫ x, p.err x := by
  let J (y : ℝ × ℝ) := h y - partialMean h y.2
  have m := mean_cont c b
  have cj : Continuous J := c.sub (m.comp continuous_snd)
  let goal (x) := J (p.X x, p.Z x)
  have cg : Continuous goal := cj.comp (p.cx.prodMk p.cz)
  have cg1 : Continuous fun x => h (p.X x,p.Z x) := c.comp (p.cx.prodMk p.cz)
  have cg2 := m.comp p.cz
  have ci (f : Tor k → ℝ) (cf : Continuous f) : Integrable f :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub (ci _ cg1) (ci (fun x => partialMean h (p.Z x)) cg2)]
  change |∫ x, goal x| ≤ _
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨δ,dp,hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (((isCompact_range p.cx).prod (isCompact_range p.cz)).uniformContinuousOn_of_continuous
        cj.continuousOn) ε ep
  obtain ⟨s,w,wn,wc,ws,supp⟩ := p.partition dp
  let f (i : Tor k) (x : ℝ) := h (x,p.Z i)
  have cf (i) : Continuous (f i) := c.comp (continuous_id.prodMk continuous_const)
  have cw (i) : Continuous (w i ∘ p.Z) := continuous_iff_continuousAt.mpr fun x =>
    (wc i x).continuousAt.comp p.cz.continuousAt
  let approx (i : Tor k) (x : Tor k) := J (p.X x,p.Z i) * w i (p.Z x)
  have ca (i) : Continuous (approx i) :=
    (cj.comp (p.cx.prodMk continuous_const)).mul (cw i)
  have term (i) : |∫ x, approx i x| ≤ ∫ x, p.err x * w i (p.Z x) := by
    let g := solution (cf i) (fun x => b (x,p.Z i))
    refine p.weighted g (w i) (deriv (w i)) (cf i) (cw i) ?_ ?_ (wn i)
    · exact continuous_iff_continuousAt.mpr fun x =>
        ((wc i x).derivWithin (m:=0) (by simp)).continuousAt.comp p.cz.continuousAt
    · exact fun x => ((wc i x).differentiableAt one_ne_zero).hasDerivAt
  have weighted_sum : |∫ x, ∑ i ∈ s, approx i x| ≤ ∫ x, p.err x := by
    rw [integral_finsetSum _ (fun i _ => ci _ (ca i))]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun i (_ : i ∈ s) => term i)).trans
    rw [← integral_finsetSum _ (fun i _ => ci (fun x => p.err x * w i (p.Z x)) (p.cerr.mul (cw i)))]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with x
    rw [← mul_sum,ws,mul_one]
  have err : |(∫ x, goal x) - (∫ x, ∑ i ∈ s, approx i x)| ≤ ε := by
    rw [← integral_sub (ci _ cg) (ci _ (continuous_finsetSum s (fun i _ => ca i))),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C:=ε) ?_).trans_eq (by simp)
    filter_upwards with x
    rw [Real.norm_eq_abs]
    have eq : goal x - ∑ i ∈ s, approx i x =
        ∑ i ∈ s, (goal x - J (p.X x,p.Z i)) * w i (p.Z x) := by
      simp_rw [sub_mul]
      rw [sum_sub_distrib,← mul_sum,ws,mul_one]
    rw [eq]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i ∈ s, ε * w i (p.Z x) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (wn i x)]
        by_cases ew : w i (p.Z x) = 0
        · simp [ew]
        apply mul_le_mul_of_nonneg_right _ (wn i x)
        rw [← Real.dist_eq]
        apply le_of_lt
        apply hδ _ (show (p.X x,p.Z x) ∈ range p.X ×ˢ range p.Z from
          ⟨mem_range_self _,mem_range_self _⟩) _ ⟨mem_range_self _,mem_range_self _⟩
        rw [Prod.dist_eq]
        exact max_lt (by simpa using dp) (supp i x ew)
      _ = _ := by rw [← mul_sum,ws,mul_one]
  have a := abs_sub_le (∫ x, goal x) (∫ x, ∑ i ∈ s, approx i x) 0
  rw [sub_zero,sub_zero] at a
  linarith
end Plane
end Cyclovariety.Stein.Normal
end
#print axioms Cyclovariety.Stein.Normal.Plane.comparison

noncomputable section
namespace Cyclovariety.Stein.Normal
open Complex Finset MeasureTheory UnitAddTorus Filter Set
open scoped ComplexConjugate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {k : ℕ} (hk : 0 < k)
def d (k : ℕ) := Real.sqrt k.totient
include hk in
theorem dpos : 0 < d k := Real.sqrt_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hk)
theorem dsq (k : ℕ) : d k^2 = k.totient := Real.sq_sqrt (by positivity)

def coeff (r : Axis k) (b : Bool) (p : Fin k × Fin k) :=
  weight r p.1 + if b then weight r p.2 else -weight r p.2

def nd (b : Bool) (r : Axis k) (x : Tor k) :=
  I * ∑ p ∈ nzPairs hk b, ((gram p.1 p.2 * coeff r b p / d k:ℝ):ℂ) *
    mFourier (freq hk b p) x

theorem nd_cont (b) (r) : Continuous (nd hk b r) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_const.mul (mFourier _).continuous)

theorem noise_deriv (b) (r : Axis k) (x : Tor k) (t : ℝ) :
    HasDerivAt (fun s => noise hk b (x + tr r s)) (nd hk b r (x + tr r t)) t := by
  unfold noise nd
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro p _
  have phase (s : ℝ) : mFourier (freq hk b p) (x + shift r s) =
      mFourier (freq hk b p) x * Complex.exp ((s:ℂ) * (coeff r b p:ℂ) * I) := by
    rw [monomial_add]
    congr 1
    have u := z_shift hk p.1 r s
    have v' := z_shift hk p.2 r s
    unfold z at u v'
    cases b <;> simp only [freq,coeff,Bool.false_eq_true,ite_false,ite_true,
      mFourier_add,mFourier_neg,u,v',Complex.ofReal_add,Complex.ofReal_neg,
      mul_add,add_mul,Complex.exp_add]
    rw [← Complex.exp_conj]
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring_nf
  have a := (((hasDerivAt_id' t).div_const (d k)).ofReal_comp.mul_const
    (coeff r b p:ℂ)).mul_const I
  have h := (a.cexp.const_mul (mFourier (freq hk b p) x)).const_mul (gram p.1 p.2:ℂ)
  change HasDerivAt (fun s => (gram p.1 p.2:ℂ) * mFourier (freq hk b p) (x + shift r (s / d k)))
    (_ * (_ * mFourier (freq hk b p) (x + shift r (t / d k)))) t
  simp_rw [phase]
  convert h using 1
  push_cast
  ring

include hk in
theorem weight_abs (r : Axis k) (j : Fin k) : |weight r j| ≤ 1 := by
  have e : ‖r.1.val ^ j.val‖ = 1 := by simp [(place hk r.1).norm'_eq_one hk.ne']
  unfold weight scale
  split
  · exact (Complex.abs_re_le_norm _).trans_eq e
  · exact (Complex.abs_im_le_norm _).trans_eq e

include hk in
theorem coeff_abs (r : Axis k) (b : Bool) (p : Fin k × Fin k) :
    |coeff r b p| ≤ 2 := by
  apply (abs_add_le _ _).trans
  split
  · linarith [weight_abs hk r p.1,weight_abs hk r p.2]
  · rw [abs_neg]; linarith [weight_abs hk r p.1,weight_abs hk r p.2]

theorem nd_sq (b) (r) : (∫ x, ‖nd hk b r x‖^2) ≤ 8 * (k:ℝ)^2 := by
  unfold nd
  simp only [norm_mul,norm_I,one_mul]
  have dp := dpos hk
  apply (sparse_parseval (nzPairs hk b) (fun p => gram p.1 p.2 * coeff r b p / d k)
    (freq hk b) (freq_card hk b)).trans
  calc
    _ ≤ 2 * ∑ p ∈ nzPairs hk b, gram p.1 p.2 ^ 2 * (4 / (d k)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro p _
      rw [div_pow,mul_pow,mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [coeff_abs hk r b p,sq_abs (coeff r b p),abs_nonneg (coeff r b p)]
    _ ≤ 2 * ((k:ℝ)^2 * k.totient) * (4 / (d k)^2) := by
      rw [← sum_mul,← mul_assoc]
      gcongr
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
        (gram_total hk)
    _ = _ := by rw [← dsq k]; field_simp; ring
end Cyclovariety.Stein.Normal
end
#print axioms Cyclovariety.Stein.Normal.noise_deriv
#print axioms Cyclovariety.Stein.Normal.nd_sq

noncomputable section
namespace Cyclovariety.Stein.Normal
open Complex Finset MeasureTheory UnitAddTorus Filter Set LogTransfer
open scoped ComplexConjugate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {k : ℕ} (hk : 0 < k)

def amp (k : ℕ) := Real.sqrt (2/(factor k*k))
def coefN (k : ℕ) := (amp k / d k)^2 / 2
def pr (b : Bool) : ℂ →L[ℝ] ℝ := if b then Complex.reCLM else Complex.imCLM
def coord (b) (x : Tor k) := amp k * pr b (F k hk x)
def grad (b) (r : Axis k) (x : Tor k) := amp k / d k * pr b (I * A hk r x)
def lap (b) (r : Axis k) (x : Tor k) := -(amp k / d k ^ 2) * pr b (B hk r x)

def sgn (b : Bool) : ℝ := if b then -1 else 1
def diagE (b) (x : Tor k) :=
  coefN k * ((noise hk false x).re + sgn b * (noise hk true x).re)
def offE (x : Tor k) := -coefN k * (noise hk true x).im
def diagD (b) (r : Axis k) (x : Tor k) :=
  coefN k * ((nd hk false r x).re + sgn b * (nd hk true r x).re)
def offD (r : Axis k) (x : Tor k) := -coefN k * (nd hk true r x).im

include hk in
theorem posk : 0 < (k:ℝ) := by exact_mod_cast hk

theorem amp_sq (k : ℕ) : amp k ^ 2 = 2 / (factor k*k) := by
  have := factor_pos k
  exact Real.sq_sqrt (by positivity)

theorem coefN_eq (k : ℕ) : coefN k = 1 / (factor k * k * k.totient) := by
  rw [coefN,div_pow,amp_sq,dsq]
  ring

theorem dcoord (b) : along (coord hk b) (grad hk b) := by
  intro r x t
  have p := (F_deriv hk r x (t / d k)).scomp t ((hasDerivAt_id' t).div_const (d k))
  have q := ((pr b).hasFDerivAt.comp_hasDerivAt t p).const_mul (amp k)
  convert q using 1
  · rfl
  · unfold grad tr
    change (amp k / d k) * pr b (I * A hk r (x + shift r (t / d k))) = _
    cases b <;> simp [pr] <;> ring

theorem dgrad (b) (r : Axis k) (x : Tor k) (t : ℝ) :
    HasDerivAt (fun s => grad hk b r (x + tr r s)) (lap hk b r (x + tr r t)) t := by
  have p := ((A_deriv hk r x (t / d k)).scomp t ((hasDerivAt_id' t).div_const (d k))).const_mul I
  have q := ((pr b).hasFDerivAt.comp_hasDerivAt t p).const_mul (amp k / d k)
  convert q using 1
  · rfl
  · unfold lap tr
    change -(amp k / d k ^ 2) * pr b (B hk r (x + shift r (t / d k))) = _
    cases b <;> simp [pr] <;> ring

theorem ddiag (b) : along (diagE hk b) (diagD hk b) := by
  intro r x t
  have h (c) := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (noise_deriv hk c r x t)
  exact ((h false).add ((h true).const_mul (sgn b))).const_mul _

theorem doff : along (offE hk) (offD hk) := by
  intro r x t
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (noise_deriv hk true r x t)).const_mul _

theorem lap_sum (b) (x : Tor k) : ∑ r, lap hk b r x = -coord hk b x := by
  unfold lap coord
  rw [← mul_sum,← map_sum,B_sum,dsq]
  have td : 0 < (k.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk
  cases b <;> simp [pr] <;> field_simp

theorem squares (b : Bool) (x : Tor k) :
    ∑ r, grad hk b r x ^ 2 = (if b = true ∨ ¬Even k then (1:ℝ) else 0) + diagE hk b x := by
  have point (r : Axis k) : grad hk b r x ^ 2 =
      coefN k * ((A hk r x * conj (A hk r x)).re + sgn b * (A hk r x * A hk r x).re) := by
    cases b <;> simp only [grad,pr,coefN,sgn,Bool.false_eq_true,ite_false,ite_true,
      Complex.reCLM_apply,Complex.imCLM_apply,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im] <;> ring
  simp_rw [point]
  rw [← mul_sum,sum_add_distrib,← mul_sum,← Complex.re_sum,← Complex.re_sum]
  change coefN k * ((raw hk false x).re + sgn b * (raw hk true x).re) = _
  rw [raw_eq,raw_eq,diagE,coefN_eq]
  have td : 0 < (k.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  by_cases he : Even k <;> cases b <;>
    simp [sgn,he,factor,parity] <;> field_simp <;> ring_nf
  simp

theorem mixed (b : Bool) (x : Tor k) :
    ∑ r, grad hk b r x * grad hk (!b) r x = offE hk x := by
  have point (r : Axis k) : grad hk b r x * grad hk (!b) r x =
      -coefN k * (A hk r x * A hk r x).im := by
    cases b <;> simp [grad,pr,coefN] <;> ring
  simp_rw [point]
  rw [← mul_sum,← Complex.im_sum]
  change -coefN k * (raw hk true x).im = _
  rw [raw_eq,offE]
  split_ifs <;> simp

theorem imag_zero (he : Even k) (x : Tor k) : coord hk false x = 0 := by
  have h := congrArg Complex.im (real_even hk he x)
  rw [Complex.conj_im] at h
  simp [coord,pr,show (F k hk x).im = 0 by linarith]

theorem cross_zero (he : Even k) (x : Tor k) : offE hk x = 0 := by
  have z (r) : grad hk false r x = 0 := by
    have h := dcoord hk false r x 0
    simp_rw [imag_zero hk he] at h
    simpa [tr,shift_zero] using h.unique (hasDerivAt_const _ _)
  rw [← mixed hk false]
  simp [z]
end Cyclovariety.Stein.Normal
end
#print axioms Cyclovariety.Stein.Normal.squares
#print axioms Cyclovariety.Stein.Normal.mixed

noncomputable section
namespace Cyclovariety.Stein.Normal
open Complex Finset MeasureTheory UnitAddTorus Filter Set LogTransfer
open scoped ComplexConjugate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {k : ℕ} (hk : 0 < k)

theorem integ {f : Tor k → ℝ} (c : Continuous f) : Integrable f :=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem ccoord (b) : Continuous (coord hk b) :=
  continuous_const.mul ((pr b).continuous.comp (F_cont hk))
theorem cgrad (b) (r) : Continuous (grad hk b r) :=
  continuous_const.mul ((pr b).continuous.comp (continuous_const.mul (A_cont hk r)))
theorem clap (b) (r) : Continuous (lap hk b r) :=
  continuous_const.mul ((pr b).continuous.comp (B_cont hk r))
theorem cdiag (b) : Continuous (diagE hk b) :=
  continuous_const.mul ((continuous_re.comp (noise_cont hk false)).add
    (continuous_const.mul (continuous_re.comp (noise_cont hk true))))
theorem coff : Continuous (offE hk) :=
  continuous_const.mul (continuous_im.comp (noise_cont hk true))
theorem cddiag (b) (r) : Continuous (diagD hk b r) :=
  continuous_const.mul ((continuous_re.comp (nd_cont hk false r)).add
    (continuous_const.mul (continuous_re.comp (nd_cont hk true r))))
theorem cdoff (r) : Continuous (offD hk r) :=
  continuous_const.mul (continuous_im.comp (nd_cont hk true r))

def plane (b : Bool) (ok : b = true ∨ ¬Even k) : Plane k where
  X := coord hk b
  Z := coord hk (!b)
  U := grad hk b
  V := grad hk (!b)
  R := lap hk b
  S := lap hk (!b)
  M := diagE hk b
  P := diagE hk (!b)
  Q := offE hk
  W := diagD hk (!b)
  Y := offD hk
  cx := ccoord hk b
  cz := ccoord hk (!b)
  cu := cgrad hk b
  cv := cgrad hk (!b)
  cr := clap hk b
  cs := clap hk (!b)
  cm := cdiag hk b
  cp := cdiag hk (!b)
  cq := coff hk
  cw := cddiag hk (!b)
  cy := cdoff hk
  dx := dcoord hk b
  dz := dcoord hk (!b)
  dp := ddiag hk (!b)
  dq := doff hk
  du := dgrad hk b
  dv := dgrad hk (!b)
  rsum := lap_sum hk b
  ssum := lap_sum hk (!b)
  usq := fun x => by rw [squares,ite_eq_left ok]
  cross := mixed hk b
  vsq := fun x => by
    by_cases he : Even k
    · simp [cross_zero hk he]
    · simp [squares,he]

theorem coord_sq (b) : (∫ x, coord hk b x ^ 2) ≤ 2 := by
  have i : Integrable (fun x => ‖F k hk x‖^2) := integ ((F_cont hk).norm.pow 2)
  have direct : (∫ x, ‖F k hk x‖^2) = k := HaarMoments.second_moment (prim hk) hk
  have c1 : 1 ≤ factor k := by unfold factor; split <;> norm_num
  have kp := posk hk
  apply (integral_mono (integ ((ccoord hk b).pow 2)) (i.const_mul (amp k ^ 2)) ?_).trans
  · rw [integral_const_mul,direct,amp_sq,div_mul_eq_mul_div,div_le_iff₀
      (mul_pos (factor_pos k) kp)]
    nlinarith
  intro x
  have q : |pr b (F k hk x)| ≤ ‖F k hk x‖ := by
    cases b
    · exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _
  change coord hk b x ^ 2 ≤ amp k ^ 2 * ‖F k hk x‖ ^ 2
  rw [coord,mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (q.trans_eq (abs_of_nonneg (norm_nonneg _)).symm))
    (sq_nonneg _)

include hk in
theorem dread : 1 ≤ d k := by
  have td : 1 ≤ (k.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk
  nlinarith [dpos hk,dsq k]

include hk in
theorem mult_bound : coefN k ^ 2 * ((k:ℝ) ^ 2) ≤ 1 / (d k ^ 2) ^ 2 := by
  have c1 : 1 ≤ factor k := by unfold factor; split <;> norm_num
  have kp := posk hk
  have td : 0 < (k.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk
  rw [coefN_eq,dsq]
  have fp := factor_pos k
  field_simp
  nlinarith

include hk in
theorem sum_energy {W : Bool → Tor k → ℂ} {f : Tor k → ℝ} {a : ℝ}
    (cf : Continuous f) (cw : ∀ b, Continuous (W b)) (an : 0 ≤ a)
    (bound : ∀ b, (∫ x, ‖W b x‖^2) ≤ (k:ℝ)^2*a)
    (point : ∀ x, f x ^ 2 ≤ coefN k ^ 2 * (2 * (‖W false x‖^2 + ‖W true x‖^2))) :
    (∫ x, f x ^ 2) ≤ 4*a / (d k^2)^2 := by
  have i (b) : Integrable fun x => ‖W b x‖ ^ 2 := integ ((cw b).norm.pow 2)
  have t : Integrable (fun x => coefN k^2 * (2 * (‖W false x‖^2 + ‖W true x‖^2))) :=
    (((i false).add (i true)).const_mul _).const_mul _
  apply (integral_mono (integ (cf.pow 2)) t point).trans
  rw [integral_const_mul,integral_const_mul,integral_add (i false) (i true)]
  calc
    _ ≤ coefN k ^ 2 * (2 * ((k:ℝ)^2*a + k^2*a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (bound false) (bound true))
        (by norm_num)) (sq_nonneg _)
    _ = 4*a * (coefN k ^ 2 * (k:ℝ)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mult_bound hk) (by positivity : 0 ≤ 4*a)).trans_eq (by ring)

theorem diag_point (b : Bool) (u v : ℂ) :
    (coefN k * (u.re + sgn b * v.re))^2 ≤ coefN k ^ 2 * (2 * (‖u‖^2 + ‖v‖^2)) := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have l (z : ℂ) : z.re^2 ≤ ‖z‖^2 :=
    sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans_eq (abs_of_nonneg (norm_nonneg _)).symm)
  cases b <;> simp [sgn] <;> nlinarith [l u,l v,sq_nonneg (u.re-v.re),sq_nonneg (u.re+v.re)]

theorem off_point (u v : ℂ) :
    (-coefN k * v.im)^2 ≤ coefN k ^ 2 * (2 * (‖u‖^2 + ‖v‖^2)) := by
  rw [mul_pow,neg_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have l : v.im^2 ≤ ‖v‖^2 :=
    sq_le_sq.mpr ((Complex.abs_im_le_norm _).trans_eq (abs_of_nonneg (norm_nonneg _)).symm)
  nlinarith

theorem diag_sq (b) : (∫ x, diagE hk b x ^ 2) ≤ 8 / d k ^ 2 := by
  have q (i) : (∫ x, ‖noise hk i x‖^2) ≤ (k:ℝ)^2*(2*k.totient) :=
    (noise_energy hk i).trans_eq (by ring)
  apply (sum_energy hk (cdiag hk b) (noise_cont hk) (by positivity) q (fun x => diag_point b _ _)).trans
  have dp := dpos hk
  rw [← dsq k]
  field_simp
  norm_num

theorem off_sq : (∫ x, offE hk x ^ 2) ≤ 8 / d k ^ 2 := by
  have q (i) : (∫ x, ‖noise hk i x‖^2) ≤ (k:ℝ)^2*(2*k.totient) :=
    (noise_energy hk i).trans_eq (by ring)
  apply (sum_energy hk (coff hk) (noise_cont hk) (by positivity) q (fun x => off_point _ _)).trans
  have dp := dpos hk
  rw [← dsq k]
  field_simp
  norm_num
end Cyclovariety.Stein.Normal
end
#print axioms Cyclovariety.Stein.Normal.plane
#print axioms Cyclovariety.Stein.Normal.diag_sq
#print axioms Cyclovariety.Stein.Normal.off_sq

noncomputable section
namespace Cyclovariety.Stein.Normal
open Complex Finset MeasureTheory UnitAddTorus Filter Set LogTransfer
open scoped ComplexConjugate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {k : ℕ} (hk : 0 < k)
include hk in
theorem derr {W : Axis k → Tor k → ℝ} (cw : ∀ r, Continuous (W r))
    (pt : ∀ r x, W r x ^ 2 ≤ coefN k^2 * (2*(‖nd hk false r x‖^2+‖nd hk true r x‖^2))) :
    (∫ x, ∑ r, W r x ^ 2) ≤ 64 / d k ^ 2 := by
  have e (r : Axis k) : (∫ x, W r x ^ 2) ≤ 4*8/(d k ^ 2)^2 := by
    apply sum_energy hk (cw r) (fun b => nd_cont hk b r) (by norm_num) _ (pt r)
    intro b
    exact (nd_sq hk b r).trans_eq (by ring)
  rw [integral_finsetSum _ (fun r _ => integ (f:=fun x => W r x^2) ((cw r).pow 2))]
  apply (sum_le_sum (fun r _ => e r)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  have card : Fintype.card (Axis k) = k.totient*2 := by
    simp [Axis,Places,(prim hk).card_primitiveRoots]
  rw [card]
  push_cast
  have dp := dpos hk
  rw [← dsq k]
  field_simp
  norm_num

theorem grad_sq (b) : (∫ x, ∑ r, grad hk b r x ^ 2) ≤ 10 := by
  let a : ℝ := if b = true ∨ ¬Even k then 1 else 0
  have a1 : a ≤ 1 := by unfold a; split <;> norm_num
  have c := cdiag hk b
  have i : Integrable (fun x => 2 + diagE hk b x ^ 2) :=
    (integrable_const _).add (integ (c.pow 2))
  have j : Integrable (fun x => ∑ r, grad hk b r x ^ 2) :=
    integ (continuous_finsetSum _ fun r _ => (cgrad hk b r).pow 2)
  apply (integral_mono j i ?_).trans
  · rw [integral_add (integrable_const _) (integ (f:=fun x => diagE hk b x ^ 2) (c.pow 2))]
    have t : 8 / d k ^ 2 ≤ 8 := (div_le_iff₀ (pow_pos (dpos hk) 2)).mpr (by nlinarith [dread hk])
    rw [show (∫ _ : Tor k, (2:ℝ)) = 2 by simp]
    linarith [diag_sq hk b]
  intro x
  dsimp only
  rw [squares]
  change a + diagE hk b x ≤ _
  nlinarith [sq_nonneg (diagE hk b x - 1/2)]

end Cyclovariety.Stein.Normal
end

noncomputable section
namespace Cyclovariety.Stein.Normal
open Finset MeasureTheory UnitAddTorus Filter Set LogTransfer
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {k : ℕ}

theorem young {s : ℝ} (sp : 0 < s) (x y : ℝ) :
    |x*y| ≤ s*x^2 + y^2 / s := by
  rw [abs_mul]
  rw [← sub_le_iff_le_add',le_div_iff₀ sp]
  nlinarith [sq_nonneg (s * |x| - |y|), sq_abs x, sq_abs y,
    mul_nonneg (mul_nonneg sp.le (abs_nonneg x)) (abs_nonneg y),
    congrArg (fun t : ℝ => s^2*t) (sq_abs x)]

theorem young_sum {s : ℝ} (sp : 0 < s) (u v : Axis k → ℝ) :
    |∑ r, u r * v r| ≤ s * (∑ r, v r ^ 2) + (∑ r, u r ^ 2) / s := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [mul_sum,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  rw [mul_comm]
  exact young sp _ _

namespace Plane
variable (p : Plane k)

def small (x : Tor k) := p.M x ^ 2 + p.P x ^ 2 + p.Q x ^ 2 +
  (∑ r, p.W r x ^ 2) + ∑ r, p.Y r x ^ 2
def large (x : Tor k) := 1 + p.X x ^ 2 + p.Z x ^ 2 +
  (∑ r, p.U r x ^ 2) + ∑ r, p.V r x ^ 2

theorem err_major (x : Tor k) {s : ℝ} (sp : 1 ≤ s) :
    p.err x ≤ 30 * (s * p.small x + p.large x / s) := by
  have zp : 0 < s := by linarith
  have bound (a b c e : ℝ) :
      |a + b + c - e| ≤ |a| + |b| + |c| + |e| := by
    exact (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have z (a : ℝ) : |a| ≤ s * a^2 + 1/s := by simpa using young zp a 1
  have a (v : ℝ) : v^2 ≤ s * v^2 := le_mul_of_one_le_left (sq_nonneg _) sp
  have h1 : |p.det x - 1| ≤
      2*s*(p.M x ^ 2 + p.P x ^ 2) + s*p.Q x ^ 2 + 2 / s := by
    rw [show p.det x - 1 = p.M x + p.P x + p.M x * p.P x - p.Q x ^ 2 by unfold det; ring]
    apply (bound _ _ _ _).trans
    rw [abs_of_nonneg (sq_nonneg (p.Q x))]
    have xy := young zero_lt_one (p.M x) (p.P x)
    rw [one_mul,div_one] at xy
    exact (add_le_add (add_le_add (add_le_add (z (p.M x)) (z (p.P x)))
      (xy.trans (add_le_add (a (p.M x)) (a (p.P x))))) (a (p.Q x))).trans_eq (by ring)
  have h2 : |p.drift x| ≤ s * (p.P x ^ 2 + p.Q x ^ 2 +
       (∑ r, p.W r x ^ 2) + ∑ r, p.Y r x ^ 2) +
       (p.X x ^ 2 + p.Z x ^ 2 + (∑ r, p.U r x ^ 2) + ∑ r, p.V r x ^ 2) / s := by
    unfold drift
    apply (bound _ _ _ _).trans
    rw [abs_neg]
    have hw := young_sum zp (fun r => p.U r x) (fun r => p.W r x)
    have hy := young_sum zp (fun r => p.V r x) (fun r => p.Y r x)
    simp only [add_div]
    linarith only [hw,hy,young zp (p.P x) (p.X x),young zp (p.Q x) (p.Z x)]
  have t : 2*s*(p.M x ^ 2 + p.P x ^ 2) + s*p.Q x ^ 2 + 2/s ≤
      2*(s*p.small x + p.large x / s) := by
    unfold small large
    rw [mul_add (2:ℝ)]
    apply add_le_add
    · have hm : 0 ≤ s * p.Q x^2 := by positivity
      have hy : 0 ≤ s * ∑ r, p.Y r x^2 := by positivity
      have hw : 0 ≤ s * ∑ r, p.W r x^2 := by positivity
      linarith
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ zp.le
    have hu : 0 ≤ ∑ r, p.U r x^2 := by positivity
    have hv : 0 ≤ ∑ r, p.V r x^2 := by positivity
    nlinarith [sq_nonneg (p.X x),sq_nonneg (p.Z x)]
  unfold err
  suffices |p.drift x| ≤ s*p.small x + p.large x / s by
    linarith [abs_nonneg (p.drift x)]
  apply h2.trans
  unfold small large
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ zp.le
    linarith [sq_nonneg (p.M x)]
  apply div_le_div_of_nonneg_right _ zp.le
  linarith
end Plane
end Cyclovariety.Stein.Normal
end

noncomputable section
namespace Cyclovariety.Stein.Normal
open Finset MeasureTheory UnitAddTorus Filter Set LogTransfer
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {k : ℕ} (hk : 0 < k)

theorem integral5 (a b c e f : Tor k → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (he : Continuous e) (hf : Continuous f) :
    (∫ x, a x + b x + c x + e x + f x) =
      (∫ x, a x) + (∫ x, b x) + (∫ x, c x) + (∫ x, e x) + ∫ x, f x := by
  rw [integral_add,integral_add,integral_add,integral_add] <;> apply integ <;> fun_prop

theorem err_integral (b : Bool) (ok : b = true ∨ ¬Even k) :
    (∫ x, (plane hk b ok).err x) ≤ 5310 / d k := by
  let p := plane hk b ok
  have dp := dpos hk
  have dW : (∫ x, ∑ r, p.W r x ^ 2) ≤ 64 / d k ^ 2 :=
    derr hk p.cw (fun r x => diag_point (!b) _ _)
  have dY : (∫ x, ∑ r, p.Y r x ^ 2) ≤ 64 / d k ^ 2 :=
    derr hk p.cy (fun r x => off_point _ _)
  have dM : (∫ x, p.M x ^ 2) ≤ 8 / d k ^ 2 := diag_sq hk b
  have dP : (∫ x, p.P x ^ 2) ≤ 8 / d k ^ 2 := diag_sq hk (!b)
  have dQ : (∫ x, p.Q x ^ 2) ≤ 8 / d k ^ 2 := off_sq hk
  have dU : (∫ x, ∑ r, p.U r x ^ 2) ≤ 10 := grad_sq hk b
  have dV : (∫ x, ∑ r, p.V r x ^ 2) ≤ 10 := grad_sq hk (!b)
  have dX : (∫ x, p.X x ^ 2) ≤ 2 := coord_sq hk b
  have dZ : (∫ x, p.Z x ^ 2) ≤ 2 := coord_sq hk (!b)
  have cA {W : Axis k → Tor k → ℝ} (cw : ∀ r, Continuous (W r)) :
      Continuous fun x => ∑ r, W r x^2 := continuous_finsetSum _ (fun r _ => (cw r).pow 2)
  have a : (∫ x, p.small x) ≤ 152 / d k^2 := by
    unfold Plane.small
    rw [integral5 (fun x => p.M x^2) (fun x => p.P x^2) (fun x => p.Q x^2) _ _
      (p.cm.pow 2) (p.cp.pow 2) (p.cq.pow 2) (cA p.cw) (cA p.cy)]
    exact (add_le_add (add_le_add (add_le_add (add_le_add dM dP) dQ) dW) dY).trans_eq (by ring)
  have l : (∫ x, p.large x) ≤ 25 := by
    unfold Plane.large
    rw [integral5 (fun _ => 1) (fun x => p.X x^2) (fun x => p.Z x^2) _ _
      continuous_const (p.cx.pow 2) (p.cz.pow 2) (cA p.cu) (cA p.cv)]
    rw [show (∫ _ : Tor k, (1:ℝ)) = 1 by simp]
    linarith only [dX,dZ,dU,dV]
  have ca : Continuous p.small :=
    ((((p.cm.pow 2).add (p.cp.pow 2)).add (p.cq.pow 2)).add (cA p.cw)).add (cA p.cy)
  have cl : Continuous p.large :=
    (((continuous_const.add (p.cx.pow 2)).add (p.cz.pow 2)).add (cA p.cu)).add (cA p.cv)
  have ai : Integrable (fun x => d k * p.small x) := (integ ca).const_mul _
  have li : Integrable (fun x => p.large x / d k) := (integ cl).div_const _
  have ei : Integrable (fun x => 30*(d k*p.small x + p.large x / d k)) :=
    (ai.add li).const_mul _
  apply (integral_mono (integ p.cerr) ei (fun x => p.err_major x (dread hk))).trans
  rw [integral_const_mul,integral_add ai li,integral_const_mul,integral_div]
  calc
    _ ≤ 30 * (d k * (152/d k^2) + 25/d k) := by gcongr
    _ = _ := by field_simp; ring

theorem one_step (b : Bool) (ok : b = true ∨ ¬Even k)
    {h : ℝ × ℝ → ℝ} (c : Continuous h) (bh : ∀ x, |h x| ≤ 1) :
    |(∫ x, h (coord hk b x,coord hk (!b) x)) -
      (∫ x, partialMean h (coord hk (!b) x))| ≤ 5310 / d k :=
  ((plane hk b ok).comparison c bh).trans (err_integral hk b ok)
end Cyclovariety.Stein.Normal
end
#print axioms Cyclovariety.Stein.Normal.one_step

noncomputable section
namespace Cyclovariety.Stein.Normal
open Finset MeasureTheory UnitAddTorus Filter Set LogTransfer
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem inner (μ : Measure ℂ) [IsProbabilityMeasure μ] {s : Set ℂ}
    (hs : MeasurableSet s) {ε : ℝ} (ep : 0 < ε) :
    ∃ K ⊆ s, IsClosed K ∧ μ.real s < μ.real K + ε := by
  obtain ⟨K,hK,cK,l⟩ := hs.exists_isClosed_lt_add (measure_ne_top μ s)
    (ENNReal.ofReal_pos.mpr ep).ne'
  refine ⟨K,hK,cK,?_⟩
  have t := (ENNReal.toReal_lt_toReal (measure_ne_top μ s)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ K,ENNReal.ofReal_ne_top⟩)).mpr l
  rw [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ep.le] at t
  exact t

private theorem one_direction (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : ℝ} (cf : ∀ h : ℂ → ℝ, Continuous h → (∀ z, |h z| ≤ 1) →
       (∫ z, h z ∂μ) - (∫ z, h z ∂ν) ≤ C)
    {s : Set ℂ} (hs : MeasurableSet s) :
    μ.real s - ν.real s ≤ C := by
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨K,hK,cK,mK⟩ := inner μ hs (half_pos ep)
  obtain ⟨L,hL,cL,mL⟩ := inner ν hs.compl (half_pos ep)
  obtain ⟨f,fL,fK,hf⟩ := exists_continuous_zero_one_of_isClosed cL cK
    (disjoint_left.mpr fun _ hx hy => hL hx (hK hy))
  have b (z) : |f z| ≤ 1 := by rw [abs_of_nonneg (hf z).1]; exact (hf z).2
  have i (ξ : Measure ℂ) [IsProbabilityMeasure ξ] : Integrable (fun z => f z) ξ :=
    (integrable_const (1:ℝ)).mono' f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa using b z)
  have lower : μ.real K ≤ ∫ z, f z ∂μ := by
    rw [← integral_indicator_one cK.measurableSet]
    apply integral_mono ((integrable_const _).indicator cK.measurableSet) (i μ)
    intro z
    by_cases h : z ∈ K
    · dsimp only
      rw [indicator_of_mem h,fK h]
      exact le_rfl
    · rw [indicator_of_notMem h]; exact (hf z).1
  have upper : (∫ z, f z ∂ν) ≤ ν.real Lᶜ := by
    rw [← integral_indicator_one cL.measurableSet.compl]
    apply integral_mono (i ν) ((integrable_const _).indicator cL.measurableSet.compl)
    intro z
    by_cases h : z ∈ L
    · dsimp only
      rw [indicator_of_notMem (notMem_compl_iff.mpr h),fL h]
      exact le_rfl
    · rw [indicator_of_mem (show z ∈ Lᶜ from h)]; exact (hf z).2
  rw [measureReal_compl hs] at mL
  rw [measureReal_compl cL.measurableSet] at upper
  linarith [cf f f.continuous b]

theorem borel (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : ℝ} (cf : ∀ h : ℂ → ℝ, Continuous h → (∀ z, |h z| ≤ 1) →
       |(∫ z, h z ∂μ) - (∫ z, h z ∂ν)| ≤ C)
    {s : Set ℂ} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ C := by
  rw [abs_le]
  constructor
  · rw [neg_le,neg_sub]
    exact one_direction ν μ (fun h c b => by
      apply (le_abs_self _).trans
      rw [abs_sub_comm]
      exact cf h c b) hs
  exact one_direction μ ν (fun h c b => (le_abs_self _).trans (cf h c b)) hs

variable {k : ℕ} (hk : 0 < k)

/-- Independent standard normals, scaled to agree with the character sum's covariance. -/
def model (k : ℕ) (y : ℝ × ℝ) : ℂ :=
  if Even k then (y.1:ℂ) else ((y.1:ℂ) + (y.2:ℂ)*Complex.I) / (Real.sqrt 2:ℂ)
def normalized (x : Tor k) := F k hk x / (Real.sqrt k : ℂ)

theorem model_cont (k : ℕ) : Continuous (model k) := by
  unfold model
  by_cases h : Even k <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem model_eq (x : Tor k) : model k (coord hk true x,coord hk false x) = normalized hk x := by
  have kp := posk hk
  have e : (Real.sqrt (k:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr kp).ne'
  have e2 : (Real.sqrt 2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have q : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold coord model normalized
  by_cases he : Even k
  · have va : amp k = 1 / Real.sqrt k := by
      simp [amp,factor,parity,he,show (2:ℝ) / (2*k) = 1/k by field_simp]
    have vr : ((F k hk x).re:ℂ) = F k hk x := by
      rw [Complex.re_eq_add_conj,real_even hk he]
      ring
    simp only [ite_eq_left he,va,Complex.ofReal_mul,pr,ite_true,Complex.reCLM_apply,vr,
      Complex.ofReal_div,Complex.ofReal_one]
    ring
  · have va : amp k = Real.sqrt 2 / Real.sqrt k := by
      simp [amp,factor,parity,he,Real.sqrt_div]
    rw [ite_eq_right he,va]
    simp only [pr,Bool.false_eq_true,ite_false,ite_true,Complex.reCLM_apply,Complex.imCLM_apply,
      Complex.ofReal_mul,Complex.ofReal_div]
    rw [mul_assoc,← mul_add,Complex.re_add_im]
    field_simp

theorem compare_model (h : ℂ → ℝ) (c : Continuous h) (b : ∀ z, |h z| ≤ 1) :
    |(∫ x, h (normalized hk x)) - (∫ y, h (model k y) ∂N.prod N)| ≤ 10620 / d k := by
  let H := h ∘ model k
  have ch : Continuous H := c.comp (model_cont k)
  have bh (y) : |H y| ≤ 1 := b _
  have i : Integrable H (N.prod N) := (integrable_const (1:ℝ)).mono' ch.aestronglyMeasurable
    (Eventually.of_forall fun y => by simpa using bh y)
  have fst := one_step hk true (Or.inl rfl) ch bh
  have eq (x) : H (coord hk true x,coord hk (!true) x) = h (normalized hk x) :=
    congrArg h (model_eq hk x)
  simp_rw [eq] at fst
  have snd : |(∫ x, partialMean H (coord hk (!true) x)) -
      (∫ y, partialMean H y ∂N)| ≤ 5310 / d k := by
    by_cases he : Even k
    · have mh (z) : partialMean H z = ∫ t : ℝ, h (t:ℂ) ∂N := by
        simp [H,partialMean,model,he]
      simp only [mh,integral_const,probReal_univ,one_smul,sub_self,abs_zero]
      exact div_nonneg (by norm_num) (dpos hk).le
    let K (y : ℝ × ℝ) := partialMean H y.1
    have ck : Continuous K := (mean_cont ch bh).comp continuous_fst
    have bk (y) : |K y| ≤ 1 := mean_bdd bh _
    have l := one_step hk false (Or.inr he) ck bk
    have pm (z) : partialMean K z = ∫ y, partialMean H y ∂N := rfl
    simp_rw [pm,integral_const,probReal_univ,one_smul] at l
    exact l
  change |(∫ x, h (normalized hk x)) - ∫ y, H y ∂N.prod N| ≤ _
  rw [integral_prod_symm H i]
  exact (abs_sub_le _ _ _).trans ((add_le_add fst snd).trans_eq (by ring))

/-- Uniform error in total variation, including every measurable
convex set in the real or complex span. -/
theorem total_variation (s : Set ℂ) (hs : MeasurableSet s) :
    |volume.real {x | normalized hk x ∈ s} -
      (N.prod N).real {y | model k y ∈ s}| ≤ 10620 / Real.sqrt k.totient := by
  have cm := (model_cont k).measurable
  have cn : Measurable (normalized hk) := ((F_cont hk).div_const (Real.sqrt k:ℂ)).measurable
  have r := borel (volume.map (normalized hk)) ((N.prod N).map (model k))
    (C:=10620 / d k) (fun h c b => by
      rw [integral_map cn.aemeasurable c.aestronglyMeasurable,
        integral_map cm.aemeasurable c.aestronglyMeasurable]
      exact compare_model hk h c b) hs
  unfold Measure.real at r
  rw [Measure.map_apply cn hs,Measure.map_apply cm hs] at r
  exact r

/-- The rate in equation (2.2) of the manuscript, uniformly for all
Borel sets in place of the subclass of measurable convex sets. -/
theorem gaussian_approximation (s : Set ℂ) (hs : MeasurableSet s) :
    |volume.real {x | normalized hk x ∈ s} -
      (N.prod N).real {y | model k y ∈ s}| ≤ 10620 * (boxBound k / Real.sqrt k) := by
  apply (total_variation hk s hs).trans
  calc
    _ = (531/2) * (40 / Real.sqrt k.totient) := by ring
    _ ≤ (531/2) * (40 * (boxBound k / Real.sqrt k)) :=
      mul_le_mul_of_nonneg_left (cost_div hk) (by norm_num)
    _ = _ := by ring

end Cyclovariety.Stein.Normal
end
#print axioms Cyclovariety.Stein.Normal.borel
#print axioms Cyclovariety.Stein.Normal.compare_model
#print axioms Cyclovariety.Stein.Normal.total_variation
#print axioms Cyclovariety.Stein.Normal.gaussian_approximation
