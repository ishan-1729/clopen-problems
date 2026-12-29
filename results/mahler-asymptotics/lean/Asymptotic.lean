import Mathlib

/-!
# Mahler measure on the cyclotomic character torus

For every positive conductor the Laurent polynomial, Jensen reduction,
second and fourth moments, and two-sided logarithmic bounds are explicit.
A separate theorem answers CHR §10(iii) with the first coordinate fixed to −1.
The final sections prove the two parity constants and the all-conductor
asymptotic with an explicit error. The proof of the uniform radial
estimate uses torus differentiation and the gamma Stein equation. It is
independent of the alternative conditional reduction via `FiberEstimate`.

The power basis, Haar moments, torus construction, circle integral and bounds
adapt the author's earlier Lean proofs to Lean 4.34.1 (Apache-2.0).
-/

section
open Filter MeasureTheory Set Finset
open scoped Topology
noncomputable section

namespace Cyclovariety.LogTransfer

/-- The largest number of summands per box. -/
def boxBound (k : ℕ) : ℝ := 3 ^ k.primeFactors.card

/-- Fourth-power estimate sufficient to make the logarithmic error vanish,
including along primorial conductors. -/
theorem boxBound_fourth {k : ℕ} (hk : 0 < k) :
    boxBound k ^ 4 ≤ ((3 : ℝ)^81)^4 * k := by
  let s := k.primeFactors
  let a := s.filter (· < 81)
  let b := s.filter (fun p => ¬ p < 81)
  have small : a.card ≤ 81 := by
    have sub : a ⊆ Finset.range 81 := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp hp).2
    simpa using Finset.card_le_card sub
  have large : 81 ^ b.card ≤ k := by
    calc
      81 ^ b.card = ∏ _p ∈ b, (81 : ℕ) := by simp
      _ ≤ ∏ p ∈ b, p := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        intro p hp
        exact le_of_not_gt (mem_filter.mp hp).2
      _ ≤ k := by
        apply Nat.le_of_dvd hk
        exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
          k.prod_primeFactors_dvd
  have cards : a.card + b.card = s.card := Finset.card_filter_add_card_filter_not ..
  have small' : (3 : ℝ)^a.card ≤ 3^81 := pow_le_pow_right₀ (by norm_num) small
  have large' : ((3 : ℝ)^b.card)^4 ≤ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    exact_mod_cast large
  change ((3 : ℝ)^s.card)^4 ≤ _
  rw [← cards, pow_add, mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) small' 4) large'
    (by positivity) (by positivity)

/-- Uniform decay after multiplication by the length of the logarithmic window. -/
theorem box_tends_to_zero :
    Tendsto (fun k : ℕ => (boxBound k / Real.sqrt k) * Real.log k) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => Real.log k / (k : ℝ) ^ (1/4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (r := (1/4 : ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun k : ℕ => (3 : ℝ)^81 * (Real.log k / (k : ℝ)^(1/4 : ℝ)))
      atTop (𝓝 0) := by simpa using ht.const_mul ((3 : ℝ)^81)
  apply squeeze_zero' _ _ hm
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
    unfold boxBound
    positivity
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have kpos : 0 < (k : ℝ) := by exact_mod_cast hk
    have u : boxBound k ≤ (3 : ℝ)^81 * (k : ℝ)^(1/4 : ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
      rw [mul_pow, ← Real.rpow_mul_natCast kpos.le]
      rw [show (1/4 : ℝ) * (↑(4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      exact boxBound_fourth hk
    have v : Real.sqrt k = (k : ℝ)^(1/4 : ℝ) * (k : ℝ)^(1/4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add kpos]
      norm_num
    calc
      _ ≤ ((3 : ℝ)^81 * (k : ℝ)^(1/4 : ℝ) / Real.sqrt k) * Real.log k :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right u (by positivity))
          (Real.log_nonneg (by exact_mod_cast hk))
      _ = _ := by rw [v]; field_simp

/-- The radial tail integral with lower cutoff ε=1/√k and upper cutoff √k. -/
def window (k : ℕ) (T : ℝ → ℝ) : ℝ :=
  Real.log (Real.sqrt k)⁻¹ +
    ∫ x in (Real.sqrt k)⁻¹..Real.sqrt k, T x * x⁻¹

theorem window_compare {k : ℕ} (hk : 0 < k) {T G : ℝ → ℝ} {δ : ℝ}
    (it : IntervalIntegrable (fun x => T x * x⁻¹) volume (Real.sqrt k)⁻¹ (Real.sqrt k))
    (ig : IntervalIntegrable (fun x => G x * x⁻¹) volume (Real.sqrt k)⁻¹ (Real.sqrt k))
    (balls : ∀ x > 0, |T x - G x| ≤ δ) :
    |window k T - window k G| ≤ δ * Real.log k := by
  have kpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hR := Real.sqrt_pos.2 kpos
  have hab : (Real.sqrt k)⁻¹ ≤ Real.sqrt k := by
    rwa [inv_le_iff_one_le_mul₀ hR, Real.mul_self_sqrt kpos.le, Nat.one_le_cast]
  have hbi : IntervalIntegrable (fun x : ℝ => δ * x⁻¹) volume
      (Real.sqrt k)⁻¹ (Real.sqrt k) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx => (lt_of_lt_of_le
      (inv_pos.mpr hR) hx.1).ne'))
  unfold window
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub it ig, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ hbi).trans_eq ?_
  · apply Filter.Eventually.of_forall
    intro x hx
    have hx' := lt_trans (inv_pos.mpr hR) hx.1
    simp only [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos (inv_pos.mpr hx')]
    exact mul_le_mul_of_nonneg_right (balls x hx') (inv_pos.mpr hx').le
  · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (inv_pos.mpr hR) hR,
        div_inv_eq_mul, Real.mul_self_sqrt kpos.le]

/-- Constant supplied by the absolute Gaussian logarithmic moment. -/
def parityTerm (γ : ℝ) (k : ℕ) : ℝ :=
  if Even k then -(γ + Real.log 2) / 2 else -γ / 2

/-- Transfer from the radial approximation to the parity-dependent asymptotic
through all positive conductors. The tails of the normalized torus sum and
Gaussian are represented by T and G respectively. The Jensen identity and
the logarithmic moment of the comparison Gaussian are hypotheses. -/
theorem all_conductors (m : ℕ → ℝ) (γ C : ℝ) (T G : ℕ → ℝ → ℝ)
    (it : ∀ᶠ k in atTop, IntervalIntegrable (fun x => T k x * x⁻¹) volume
      (Real.sqrt k)⁻¹ (Real.sqrt k))
    (ig : ∀ᶠ k in atTop, IntervalIntegrable (fun x => G k x * x⁻¹) volume
      (Real.sqrt k)⁻¹ (Real.sqrt k))
    (jensen : ∀ᶠ k in atTop, m k - Real.log k / 2 = window k (T k))
    (radial : ∀ᶠ k in atTop, ∀ x > 0, |T k x - G k x| ≤
      C * (boxBound k / Real.sqrt k))
    (gaussian : Tendsto (fun k => window k (G k) - parityTerm γ k) atTop (𝓝 0)) :
    Tendsto (fun k => m k - Real.log k / 2 - parityTerm γ k) atTop (𝓝 0) := by
  have h : Tendsto (fun k => window k (T k) - window k (G k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have h0 := box_tends_to_zero.const_mul C
    rw [mul_zero] at h0
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop 1, it, ig, radial] with k hk ht hg hd
    rw [← mul_assoc]
    exact window_compare hk ht hg hd
  have sum := h.add gaussian
  rw [zero_add] at sum
  refine sum.congr' ?_
  filter_upwards [jensen] with k hk
  rw [hk, sub_add_sub_cancel]

end Cyclovariety.LogTransfer

namespace Cyclovariety.LogTransfer
open scoped ComplexConjugate

private theorem chord_identity {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    conj (u + v) * (u * v) = u + v := by
  have h1 : conj u * u = 1 := by simp [Complex.conj_mul', hu]
  have h2 : conj v * v = 1 := by simp [Complex.conj_mul', hv]
  rw [map_add]
  linear_combination v * h1 + u * h2

/-- A nonzero sum of two points of the complex unit circle determines the
unordered pair, including when the two points coincide. -/
theorem chord_unique {u v x y : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hn : u + v ≠ 0) (he : u + v = x + y) :
    (x, y) = (u, v) ∨ (x, y) = (v, u) := by
  have hprod : u * v = x * y := by
    have hc : conj (u + v) ≠ 0 := by
      intro hz
      apply hn
      exact (chord_identity hu hv).symm.trans (by rw [hz, zero_mul])
    apply mul_left_cancel₀ hc
    rw [chord_identity hu hv, he, chord_identity hx hy]
  have h : (x - u) * (x - v) = 0 := by linear_combination hprod - x * he
  rcases mul_eq_zero.mp h with h | h
  · left
    exact Prod.ext (sub_eq_zero.mp h) (by change y = v; linear_combination -h - he)
  · right
    exact Prod.ext (sub_eq_zero.mp h) (by change y = u; linear_combination -h - he)

/-- Once the image points are fixed, two independent signs contribute
at most four lifts. This accounts for the factor eight in the covariance bound. -/
theorem signed_multiplicity (S : Finset ((ℂ × ℂ) × (Bool × Bool))) {s : ℂ}
    (hs : s ≠ 0)
    (hp : ∀ q ∈ S, ‖q.1.1‖ = 1 ∧ ‖q.1.2‖ = 1 ∧ q.1.1 + q.1.2 = s) :
    S.card ≤ 8 := by
  classical
  rcases S.eq_empty_or_nonempty with h | ⟨q, hq⟩
  · simp [h]
  let P : Finset (ℂ × ℂ) := {q.1, (q.1.2, q.1.1)}
  have sub : S ⊆ P ×ˢ (Finset.univ : Finset (Bool × Bool)) := by
    intro z hz
    obtain ⟨hu, hv, he⟩ := hp q hq
    obtain ⟨hx, hy, hf⟩ := hp z hz
    rw [mem_product]
    refine ⟨?_, mem_univ _⟩
    simpa [P] using chord_unique hu hv hx hy (ne_of_eq_of_ne he hs) (he.trans hf.symm)
  refine (Finset.card_le_card sub).trans ?_
  have hc : P.card ≤ 2 := by
    unfold P
    rcases Finset.card_pair_eq_one_or_two (a := q.1) (b := (q.1.2,q.1.1)) with h | h <;> omega
  rw [Finset.card_product]
  simpa using Nat.mul_le_mul_right 4 hc

end Cyclovariety.LogTransfer
end
end

section
namespace Cyclovariety.LargeSieve
noncomputable def sieveHalfPhase (t : ℝ) : ℂ :=
  Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)

@[simp] theorem sieveHalfPhase_zero : sieveHalfPhase 0 = 1 := by simp [sieveHalfPhase]

theorem sieveHalfPhase_add (s t : ℝ) :
    sieveHalfPhase (s + t) = sieveHalfPhase s * sieveHalfPhase t := by
  simp only [sieveHalfPhase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] theorem sieveHalfPhase_norm (t : ℝ) : ‖sieveHalfPhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem sieveHalfPhase_sine (t : ℝ) :
    (2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ) =
      sieveHalfPhase t - sieveHalfPhase (-t) := by
  unfold sieveHalfPhase
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem sieveHalfPhase_two_step (s t : ℝ) :
    ((2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ)) * sieveHalfPhase s =
      sieveHalfPhase (s + t) - sieveHalfPhase (s - t) := by
  rw [sieveHalfPhase_sine, sieveHalfPhase_add, sub_eq_add_neg s t, sieveHalfPhase_add]
  ring
end Cyclovariety.LargeSieve

/-! Jensen's formula for a linear factor on the unit circle. The proof uses
Haar invariance under rotations and doubling. -/
noncomputable section
namespace Cyclovariety.CircleLogMean
open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

def unitPoint (x : UnitAddCircle) : ℂ := AddCircle.toCircle x
private def potential (c : ℂ) (x : UnitAddCircle) : ℝ := Real.log ‖unitPoint x-c‖
private def mean (c : ℂ) : ℝ := ∫ x, potential c x

private theorem unit_norm (x : UnitAddCircle) : ‖unitPoint x‖=1 := (AddCircle.toCircle x).norm_coe
private theorem unit_cont : Continuous unitPoint := continuous_subtype_val.comp AddCircle.continuous_toCircle
private theorem unit_add (x y : UnitAddCircle) : unitPoint (x+y)=unitPoint x*unitPoint y := by
  simp [unitPoint,AddCircle.toCircle_add]
private theorem meas (c : ℂ) : Measurable (potential c) := Real.measurable_log.comp (unit_cont.sub continuous_const).norm.measurable

private theorem realize {c : ℂ} (hc : ‖c‖=1) : ∃ x, unitPoint x = c := by
  let u : Circle := ⟨c,mem_sphere_zero_iff_norm.mpr hc⟩
  obtain ⟨x,hx⟩ := (AddCircle.homeomorphCircle (one_ne_zero: (1:ℝ)≠0)).surjective u
  rw [AddCircle.homeomorphCircle_apply] at hx
  exact ⟨x,congrArg Subtype.val hx⟩

private theorem centered_chord (t : ℝ) (ht : |t| ≤ 1/2) :
    |t| ≤ ‖unitPoint (t:UnitAddCircle)-1‖ := by
  have phase : unitPoint (t:UnitAddCircle) = LargeSieve.sieveHalfPhase (t+t) := by
    simp only [unitPoint,AddCircle.toCircle_apply_mk,Circle.coe_exp,LargeSieve.sieveHalfPhase,div_one]
    congr 2
    ring_nf
  have e := congrArg norm (LargeSieve.sieveHalfPhase_two_step t t)
  rw [sub_self,LargeSieve.sieveHalfPhase_zero,← phase] at e
  simp only [_root_.norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,Complex.norm_real,
    Real.norm_eq_abs,LargeSieve.sieveHalfPhase_norm] at e
  have bound : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  have v := Real.mul_abs_le_abs_sin bound
  rw [abs_mul,abs_of_pos Real.pi_pos] at v
  rw [show 2/Real.pi*(Real.pi*|t|)=2*|t| by field_simp] at v
  linarith only [v,e,abs_nonneg t]

private theorem integrable_one : Integrable (potential 1) := by
  let b := -(1/2:ℝ)
  have mp := UnitAddCircle.measurePreserving_mk b
  apply (mp.integrable_comp (meas 1).aestronglyMeasurable).mp
  have hi : IntegrableOn Real.log (Ioc b (b+1)) := (intervalIntegral.intervalIntegrable_log' (a:=b) (b:=b+1)).1
  have hc : IntegrableOn (fun _ : ℝ => Real.log 2) (Ioc b (b+1)) := integrableOn_const (by simp)
  apply (hc.add hi.abs).mono' ((meas 1).comp AddCircle.measurable_mk').aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  change ‖Real.log ‖unitPoint (t:UnitAddCircle)-1‖‖ ≤ Real.log 2 + |Real.log t|
  rw [Real.norm_eq_abs]
  by_cases h0 : t=0
  · simp [h0,unitPoint,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  have h := centered_chord t (abs_le.mpr ⟨(mem_Ioc.mp ht).1.le,by dsimp [b] at ht; linarith [(mem_Ioc.mp ht).2]⟩)
  have upr : ‖unitPoint (t:UnitAddCircle)-1‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by norm_num [unit_norm])
  have lp := Real.log_le_log (abs_pos.mpr h0) h
  have up := Real.log_le_log ((abs_pos.mpr h0).trans_le h) upr
  rw [Real.log_abs] at lp
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log t),Real.log_nonneg (by norm_num : (1:ℝ)≤2)],
    by linarith [abs_nonneg (Real.log t)]⟩

private theorem rotate (c : ℂ) (a x : UnitAddCircle) :
    potential (unitPoint a*c) (x+a) = potential c x := by
  simp only [potential,unit_add]
  rw [show unitPoint x*unitPoint a-unitPoint a*c = unitPoint a*(unitPoint x-c) by ring,
    _root_.norm_mul,unit_norm,one_mul]

private theorem mean_rotate (c : ℂ) (a : UnitAddCircle) : mean (unitPoint a*c)=mean c := by
  unfold mean
  rw [← integral_add_right_eq_self (potential (unitPoint a*c)) a]
  simp_rw [rotate]

theorem circle_log_integrable (c : ℂ) : Integrable (fun x : UnitAddCircle => Real.log ‖unitPoint x-c‖) := by
  change Integrable (potential c)
  by_cases hc : ‖c‖=1
  · obtain ⟨a,ha⟩ := realize hc
    have rot (x : UnitAddCircle) : potential c (x+a) = potential 1 x := by simpa only [mul_one,ha] using rotate 1 a x
    apply ((measurePreserving_add_right volume a).integrable_comp (meas c).aestronglyMeasurable).mp
    simpa only [Function.comp_def,rot] using integrable_one
  · have nn (x : UnitAddCircle) : ‖unitPoint x-c‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hc (h ▸ unit_norm x)))
    exact ((unit_cont.sub continuous_const).norm.log nn).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem ae_avoid (c : ℂ) : ∀ᵐ x : UnitAddCircle, unitPoint x ≠ c := by
  let : NullSingletonClass (volume : Measure UnitAddCircle) := ⟨fun x => by
    have h := AddCircle.volume_closedBall (T:=1) (x:=x) 0
    simpa using h⟩
  have inj : Function.Injective unitPoint := Subtype.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  exact ((Set.countable_singleton c).preimage inj).ae_notMem volume

private theorem double (c : ℂ) : mean (c^2)=2*mean c := by
  let f (x : UnitAddCircle) := (2:ℤ) • x
  have mp : MeasurePreserving f volume volume := Measure.measurePreserving_zsmul volume (by decide : (2:ℤ)≠0)
  have tr : mean (c^2) = ∫ x, potential (c^2) (f x) := by
    have eqn := integral_map mp.measurable.aemeasurable ((meas (c^2)).aestronglyMeasurable (μ:=Measure.map f volume))
    rwa [mp.map_eq] at eqn
  obtain ⟨a,ha⟩ := realize (c:=-1) (by simp)
  have sign : mean (-c)=mean c := by simpa only [ha,neg_one_mul] using mean_rotate c a
  have eqn : (fun x => potential (c^2) (f x)) =ᵐ[volume] fun x => potential c x+potential (-c) x := by
    filter_upwards [ae_avoid c,ae_avoid (-c)] with x h₁ h₂
    have fx : unitPoint (f x)=unitPoint x^2 := by
      dsimp only [f]; norm_num [two_smul,unit_add,pow_two]
    simp only [potential,fx]
    rw [show unitPoint x^2-c^2=(unitPoint x-c)*(unitPoint x- -c) by ring,_root_.norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h₁)) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h₂))]
  have ic : Integrable (potential c) := circle_log_integrable _
  have im : Integrable (potential (-c)) := circle_log_integrable _
  rw [tr,integral_congr_ae eqn,integral_add ic im]
  change mean c+mean (-c)=_
  rw [sign,two_mul]

private theorem mean_inside {c : ℂ} (hc : ‖c‖<1) : mean c=0 := by
  classical
  have iter (j : ℕ) : mean (c^(2^j)) = (2:ℝ)^j*mean c := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,pow_mul,double,ih,pow_succ]; ring
  let B := |Real.log (1-‖c‖)|+Real.log 2
  have bounds (j : ℕ) : ‖mean (c^(2^j))‖ ≤ B := by
    have cp : ‖c^(2^j)‖ ≤ ‖c‖ := by rw [_root_.norm_pow]; exact pow_le_of_le_one (norm_nonneg _) hc.le (by positivity)
    have h (x : UnitAddCircle) : ‖potential (c^(2^j)) x‖ ≤ B := by
      let r := ‖unitPoint x-c^(2^j)‖
      have lp : 1-‖c‖ ≤ r := by
        have h := norm_sub_norm_le (unitPoint x) (c^(2^j))
        rw [unit_norm] at h; exact (sub_le_sub_left cp _).trans h
      have up : r ≤ 2 := (norm_sub_le _ _).trans (by rw [unit_norm]; linarith)
      have lo := Real.log_le_log (sub_pos.mpr hc) lp
      have hi := Real.log_le_log ((sub_pos.mpr hc).trans_le lp) up
      change |Real.log r| ≤ _
      exact abs_le.mpr ⟨by dsimp [B]; linarith [neg_abs_le (Real.log (1-‖c‖)),Real.log_nonneg (by norm_num : (1:ℝ)≤2)],
        by dsimp [B]; linarith [abs_nonneg (Real.log (1-‖c‖))]⟩
    simpa only [mean,Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using
      (norm_integral_le_of_norm_le_const (μ:=volume) (Filter.Eventually.of_forall h))
  by_contra h
  have hp := abs_pos.mpr h
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (B/|mean c|) (by norm_num : (1:ℝ)<2)
  have large := (div_lt_iff₀ hp).mp hj
  have small := bounds j
  rw [iter,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos (by norm_num : (0:ℝ)<2) j)] at small
  exact (not_lt_of_ge small) large

private theorem mean_outside {c : ℂ} (hc : 1<‖c‖) : mean c=Real.log ‖c‖ := by
  let d := (conj c)⁻¹
  have cp : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hc)
  have dp : ‖d‖ < 1 := by dsimp [d]; rw [_root_.norm_inv,Complex.norm_conj]; exact inv_lt_one_of_one_lt₀ hc
  have row (x : UnitAddCircle) : potential c x = Real.log ‖c‖ + potential d x := by
    let z := unitPoint x
    have zz : z*conj z=1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_norm,pow_two,one_mul,Complex.ofReal_one]
    have cd : c*conj d=1 := by simp [d,cp]
    have fact : z-c=(-c)*z*conj (z-d) := by
      rw [map_sub]
      linear_combination c*zz - z*cd
    have nonzero : z-d≠0 := sub_ne_zero.mpr (fun h => by have e : ‖d‖=1 := h ▸ unit_norm x; linarith)
    change Real.log ‖z-c‖ = _+Real.log ‖z-d‖
    rw [fact,_root_.norm_mul,_root_.norm_mul,_root_.norm_neg,unit_norm,mul_one,Complex.norm_conj,
      Real.log_mul (norm_ne_zero_iff.mpr cp) (norm_ne_zero_iff.mpr nonzero)]
  unfold mean
  simp_rw [row]
  have hd : Integrable (potential d) := circle_log_integrable _
  rw [integral_add (integrable_const _) hd,integral_const]
  change _+mean d=_
  simp [mean_inside dp,Measure.real]

/-- Jensen's linear-factor identity, including roots on the circle. -/
theorem circle_log_mean (c : ℂ) :
    (∫ x : UnitAddCircle, Real.log ‖unitPoint x-c‖) = Real.log (max 1 ‖c‖) := by
  change mean c = _
  rcases lt_trichotomy ‖c‖ 1 with h|h|h
  · rw [mean_inside h,max_eq_left h.le,Real.log_one]
  · have once := double (1:ℂ)
    rw [one_pow] at once
    obtain ⟨a,ha⟩ := realize h
    have same := mean_rotate 1 a
    rw [mul_one,ha] at same
    rw [h,max_self,Real.log_one]; linarith
  · rw [mean_outside h,max_eq_right h.le]

/-- Integrability on the full product torus follows from the one-variable formula.
The positive part is uniformly bounded, and the average of each slice is nonnegative. -/
theorem product_log_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ℂ) (hF : Measurable F) (M : ℝ) (hp : 0≤M) (hb : ∀ x, ‖F x‖≤M) :
    Integrable (fun z : Ω × UnitAddCircle => Real.log ‖unitPoint z.2+F z.1‖) (μ.prod volume) := by
  let G (z : Ω × UnitAddCircle) := Real.log ‖unitPoint z.2+F z.1‖
  have gmeas : Measurable G := Real.measurable_log.comp
    ((unit_cont.measurable.comp measurable_snd).add (hF.comp measurable_fst)).norm
  have inner (x : Ω) : Integrable (fun y => G (x,y)) := by
    simpa only [G,sub_neg_eq_add] using circle_log_integrable (-F x)
  have eqn (x : Ω) : (∫ y, G (x,y)) = Real.log (max 1 ‖F x‖) := by
    simpa only [G,sub_neg_eq_add,_root_.norm_neg] using circle_log_mean (-F x)
  let U := Real.log (1+M)
  have up : 0≤U := Real.log_nonneg (by linarith)
  have point (x : Ω) (y : UnitAddCircle) : G (x,y) ≤ U := by
    by_cases h : unitPoint y+F x=0
    · simpa only [G,h,norm_zero,Real.log_zero] using up
    apply Real.log_le_log (norm_pos_iff.mpr h)
    exact (norm_add_le _ _).trans (by rw [unit_norm]; linarith [hb x])
  apply (integrable_prod_iff gmeas.aestronglyMeasurable).mpr ⟨.of_forall inner,?_⟩
  apply (integrable_const (μ:=μ) (2*U)).mono' (gmeas.aestronglyMeasurable.norm.integral_prod_right')
  apply Filter.Eventually.of_forall
  intro x
  have le : (∫ y, ‖G (x,y)‖) ≤ ∫ y : UnitAddCircle, 2*U-G (x,y) := by
    apply integral_mono (inner x).norm ((integrable_const _).sub (inner x))
    intro y
    change |G (x,y)| ≤ 2*U-G (x,y)
    exact abs_le.mpr ⟨by linarith,by linarith [point x y]⟩
  rw [integral_sub (integrable_const _) (inner x),integral_const,eqn] at le
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at le
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact le.trans (sub_le_self _ (Real.log_nonneg (le_max_left _ _)))

/-- Fubini and linear Jensen for a bounded measurable family. The circle measure
is the Haar probability used by the Fourier formalization. -/
theorem product_log_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ℂ) (hF : Measurable F) (M : ℝ) (hp : 0≤M) (hb : ∀ x, ‖F x‖≤M) :
    (∫ z : Ω × UnitAddCircle, Real.log ‖unitPoint z.2+F z.1‖ ∂μ.prod AddCircle.haarAddCircle) =
      ∫ x, Real.log (max 1 ‖F x‖) ∂μ := by
  have eqn : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa only [ENNReal.ofReal_one,one_smul] using (AddCircle.volume_eq_smul_haarAddCircle (T:=1))
  rw [← eqn,integral_prod _ (product_log_integrable μ F hF M hp hb)]
  apply integral_congr_ae
  exact .of_forall fun x => by simpa only [sub_neg_eq_add,_root_.norm_neg] using circle_log_mean (-F x)

end Cyclovariety.CircleLogMean
end
end

section
section
open Module
/-! The integral power basis of ℤ[ζ] and multiplication by ζ on all k roots. -/
noncomputable section

open Matrix
open scoped Matrix

namespace Cyclovariety

abbrev Lattice (ζ : ℂ) := Algebra.adjoin ℤ ({ζ} : Set ℂ)

def generator (ζ : ℂ) : Lattice ζ := ⟨ζ, Algebra.subset_adjoin (Set.mem_singleton ζ)⟩

variable {k : ℕ} {ζ : ℂ}

private theorem basisDim (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    (Algebra.adjoin.powerBasis' (hζ.isIntegral hk)).dim = k.totient := by
  rw [Algebra.adjoin.powerBasis'_dim, ← Polynomial.cyclotomic_eq_minpoly hζ hk,
    Polynomial.natDegree_cyclotomic]

def powerBasis (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    Basis (Fin k.totient) ℤ (Lattice ζ) :=
  (Algebra.adjoin.powerBasis' (hζ.isIntegral hk)).basis.reindex (finCongr (basisDim hζ hk))

theorem powerBasis_apply (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) (i : Fin k.totient) :
    powerBasis hζ hk i = generator ζ ^ (i : ℕ) := by
  unfold powerBasis
  rw [Basis.reindex_apply, PowerBasis.basis_eq_pow, Algebra.adjoin.powerBasis'_gen]
  rfl

/-- The coefficients of ζʲ in the ordered integral basis 1, ζ, …, ζ^(φ(k)−1). -/
def exponents (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) (j : Fin k) : Fin k.totient → ℤ :=
  (powerBasis hζ hk).equivFun (generator ζ ^ (j : ℕ))

theorem expand_root (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) (j : Fin k) :
    ∑ i : Fin k.totient, exponents hζ hk j i • generator ζ ^ (i : ℕ)
      = generator ζ ^ (j : ℕ) := by
  simpa only [exponents, Basis.equivFun_apply, ← powerBasis_apply hζ hk]
    using (powerBasis hζ hk).sum_repr (generator ζ ^ (j : ℕ))

/-- Each complex kth root occurs exactly once in the index set of the Laurent sum. -/
theorem root_index_unique (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) {ξ : ℂ} (hξ : ξ ^ k = 1) :
    ∃! j : Fin k, ζ ^ (j : ℕ) = ξ := by
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one hξ
  exact ⟨⟨i, hi⟩, h, fun j hj => Fin.ext (hζ.pow_inj j.isLt hi (hj.trans h.symm))⟩
end Cyclovariety
end
end
noncomputable section
namespace Cyclovariety

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- Evaluation of the Laurent polynomial with its given integral exponent vectors. -/
def laurent (a : α → ι → ℤ) (z : ι → ℂ) : ℂ := ∑ j, ∏ i, z i ^ a j i
end Cyclovariety
end
namespace Cyclovariety.Supplement
variable {k : ℕ} {ζ : ℂ}

/-! ### 1. The exponent family is injective, so the Lean sum is CHR's sum over the set A_k. -/

theorem exponents_injective (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    Function.Injective (exponents hζ hk) := by
  intro i j h
  have h1 : generator ζ ^ (i : ℕ) = generator ζ ^ (j : ℕ) :=
    (powerBasis hζ hk).equivFun.injective h
  have h2 : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := congrArg Subtype.val h1
  exact Fin.ext (hζ.pow_inj i.isLt j.isLt h2)
end Cyclovariety.Supplement
/-! The unit-vector rigidity lemmas used for the low moments. -/

namespace Cyclovariety.UnitVectors

open Complex
open scoped ComplexConjugate

private theorem unit_mul_conj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

private theorem product_conj_sum {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    (z*w) * conj (z+w) = z+w := by
  rw [map_add]
  linear_combination w * unit_mul_conj hz + z * unit_mul_conj hw

/-- Lemma 2.1. The two unordered pairs agree unless both sums are antipodal. -/
theorem four {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (hs : a+b = c+d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨ (b = -a ∧ d = -c) := by
  by_cases hz : a+b = 0
  · exact Or.inr (Or.inr ⟨by linear_combination hz, by linear_combination hz - hs⟩)
  have hp : a*b = c*d := by
    apply mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hz)
    rw [product_conj_sum ha hb, hs, product_conj_sum hc hd]
  have he : (a-c)*(a-d) = 0 := by linear_combination a*hs - hp
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩
  · exact Or.inr (Or.inl ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩)

/-- Lemma 2.2. Either order of the other two vertices of an equilateral triangle is allowed. -/
theorem three {a b c ρ : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hr : IsPrimitiveRoot ρ 3) :
    a+b+c = 0 ↔ (b=a*ρ ∧ c=a*ρ^2) ∨ (b=a*ρ^2 ∧ c=a*ρ) := by
  have hrel : 1+ρ+ρ^2 = 0 := by
    simpa [Finset.sum_range_succ] using hr.geom_sum_eq_zero (by decide)
  have hu : ‖ρ‖ = 1 := hr.norm'_eq_one (by decide)
  have hu₁ : ‖a*ρ‖ = 1 := by simp [ha, hu]
  have hu₂ : ‖a*ρ^2‖ = 1 := by simp [norm_pow, ha, hu]
  constructor
  · intro hs
    have he : b+c = a*ρ + a*ρ^2 := by linear_combination hs - a*hrel
    rcases four hb hc hu₁ hu₂ he with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · have hz : a = 0 := by linear_combination hs - h.1
      simp [hz] at ha
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> linear_combination a*hrel

end Cyclovariety.UnitVectors
/-! Haar moments of the cyclotomic Laurent sum. -/
noncomputable section
namespace Cyclovariety.HaarMoments
open Finset MeasureTheory UnitAddTorus Complex
open scoped ComplexConjugate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d α β : Type*} [Fintype d] [Fintype α] [Fintype β]

/-- The paper's Laurent sum in additive coordinates on the probability torus. -/
def characterSum (a : α → d → ℤ) (x : UnitAddTorus d) : ℂ := ∑ i, mFourier (a i) x

theorem characterSum_eq_laurent (a : α → d → ℤ) (x : UnitAddTorus d) :
    characterSum a x = Cyclovariety.laurent a (fun i => (AddCircle.toCircle (x i) : ℂ)) := by
  apply sum_congr rfl
  intro j _
  apply prod_congr rfl
  intro i _
  rw [_root_.fourier_apply]
  have h := AddCircle.toCircle_addChar.map_zsmul_eq_zpow (a j i) (x i)
  change (AddCircle.toCircle_addChar (a j i • x i) : ℂ) = _
  rw [h]
  exact Metric.unitSphere.coe_zpow _ _

private theorem mono_pair (u v : d → ℤ) :
    (∫ x : UnitAddTorus d, mFourier u x * conj (mFourier v x)) =
      if u=v then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d:=d))) v u
  simpa only [ContinuousMap.inner_toLp, eq_comm] using h

/-- The Haar pairing counts equal frequencies, including multiplicities. -/
theorem characterSum_pair (a : α → d → ℤ) (b : β → d → ℤ) :
    (∫ x : UnitAddTorus d, characterSum a x * conj (characterSum b x)) =
      ∑ i, ∑ j, (if a i=b j then 1 else 0 : ℂ) := by
  classical
  have ig (i : α) (j : β) : Integrable (fun x : UnitAddTorus d => mFourier (a i) x * conj (mFourier (b j) x)) :=
    ((mFourier (a i)).continuous.mul (continuous_conj.comp (mFourier (b j)).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [characterSum,map_sum]
  simp_rw [sum_mul]
  simp_rw [mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ig i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => ig i j)]
  exact sum_congr rfl fun j _ => mono_pair _ _

private def tupleFreq (a : α → d → ℤ) (j : Fin m → α) : d → ℤ := ∑ i, a (j i)

private theorem characterSum_pow (a : α → d → ℤ) (m : ℕ) (x : UnitAddTorus d) :
    characterSum a x ^ m = characterSum (tupleFreq (m:=m) a) x := by
  classical
  have sumMon (s : Finset (Fin m)) (j : Fin m → α) :
      (∏ i ∈ s, mFourier (a (j i)) x) = mFourier (∑ i ∈ s, a (j i)) x := by
    induction s using Finset.induction_on with
    | empty => simp [mFourier_zero]
    | insert i s hi ih => rw [prod_insert hi,sum_insert hi,mFourier_add,ih]
  calc
    _ = ∏ _i : Fin m, ∑ j, mFourier (a j) x := by simp [characterSum]
    _ = ∑ j : Fin m → α, ∏ i, mFourier (a (j i)) x := Fintype.prod_sum _
    _ = _ := sum_congr rfl fun j _ => sumMon univ j

variable {k : ℕ} {ζ : ℂ}

private theorem freq_eq (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k)
    (u : Fin m → Fin k) (v : Fin n → Fin k) :
    tupleFreq (exponents hζ hk) u = tupleFreq (exponents hζ hk) v ↔
      ∑ i, ζ^((u i):ℕ) = ∑ j, ζ^((v j):ℕ) := by
  let b := powerBasis hζ hk
  change (∑ i, b.equivFun (generator ζ^((u i):ℕ))) =
    (∑ j, b.equivFun (generator ζ^((v j):ℕ))) ↔ _
  rw [← map_sum,← map_sum,b.equivFun.injective.eq_iff]
  exact ⟨fun h => by simpa [generator] using congrArg (fun t : Lattice ζ => (t:ℂ)) h,
    fun h => Subtype.ext (by simpa [generator] using h)⟩

/-- A counting formula for every mixed moment, with the same primitive root and
integral power basis as the original Laurent polynomial. -/
theorem mixed_moment (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) (m n : ℕ) :
    (∫ x : UnitAddTorus (Fin k.totient),
      characterSum (exponents hζ hk) x ^ m * conj (characterSum (exponents hζ hk) x ^ n)) =
    ∑ u : Fin m → Fin k, ∑ v : Fin n → Fin k,
      (if ∑ i, ζ ^ ((u i):ℕ) = ∑ j, ζ ^ ((v j):ℕ) then 1 else 0 : ℂ) := by
  classical
  simp only [characterSum_pow,characterSum_pair]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp only [freq_eq hζ hk]

/-- The second absolute moment as a real Haar integral. -/
theorem second_moment (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    (∫ x : UnitAddTorus (Fin k.totient), ‖characterSum (exponents hζ hk) x‖^2) = k := by
  have h := characterSum_pair (exponents hζ hk) (exponents hζ hk)
  have inj := Supplement.exponents_injective hζ hk
  simp only [inj.eq_iff] at h
  simp at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow] using h

end Cyclovariety.HaarMoments
end

/-! The remaining low moments. -/
noncomputable section
namespace Cyclovariety.HaarMoments
open Finset MeasureTheory Complex
open scoped ComplexConjugate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem split_tuple {m : ℕ} {α : Type*} [Fintype α] (f : (Fin (m+1) → α) → ℂ) :
    ∑ u, f u = ∑ a, ∑ b : Fin m → α, f (Fin.cons a b) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => α)
  calc
    _ = ∑ t : α × (Fin m → α), f (e t) := (e.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

variable {k : ℕ} {ζ : ℂ}

private def root (ζ : ℂ) (a : Fin k) := ζ^a.val

private theorem root_pow (hζ : IsPrimitiveRoot ζ k) (a : Fin k) : (root ζ a)^k = 1 := by
  rw [root,← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]

private theorem root_inj (hζ : IsPrimitiveRoot ζ k) : Function.Injective (root (k:=k) ζ) :=
  fun i j h => Fin.ext (hζ.pow_inj i.isLt j.isLt h)

private theorem root_unit (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) (a : Fin k) : ‖root ζ a‖ = 1 := by
  simp [root,norm_pow,hζ.norm'_eq_one hk.ne']

private theorem root_hits (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) (w : ℂ) :
    (∑ a : Fin k, (if root ζ a = w then 1 else 0 : ℂ)) = if w^k=1 then 1 else 0 := by
  classical
  split_ifs with hw
  · obtain ⟨j,hj,unique⟩ := root_index_unique hζ hk hw
    have iff (i : Fin k) : root ζ i=w ↔ i=j := ⟨fun h => unique i h,fun h => h ▸ hj⟩
    simp [iff]
  · apply sum_eq_zero
    intro a _
    apply ite_eq_right
    intro h
    exact hw (h ▸ root_pow hζ a)

private theorem neg_root_pow (hζ : IsPrimitiveRoot ζ k) (a : Fin k) :
    (-root ζ a)^k = 1 ↔ Even k := by
  by_cases h : Even k
  · simp [h,h.neg_pow,root_pow hζ a]
  · norm_num [h,(Nat.not_even_iff_odd.mp h).neg_pow,root_pow hζ a]

private theorem antiHits (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) (a : Fin k) :
    (∑ b : Fin k, (if root ζ b = -root ζ a then 1 else 0 : ℂ)) = if Even k then 1 else 0 := by
  simp only [root_hits hζ hk,neg_root_pow hζ]

private theorem zeroPairs (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    (∑ a : Fin k, ∑ b : Fin k, (if root ζ a+root ζ b=0 then 1 else 0 : ℂ)) =
      if Even k then (k:ℂ) else 0 := by
  have iff (a b : Fin k) : root ζ a+root ζ b=0 ↔ root ζ b = -root ζ a := by constructor <;> intro h <;> linear_combination h
  simp_rw [iff,antiHits hζ hk]
  split_ifs <;> simp

private theorem pairRow (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) (a b : Fin k) :
    (∑ c : Fin k, ∑ d : Fin k,
      (if root ζ a+root ζ b=root ζ c+root ζ d then 1 else 0 : ℂ)) =
      if root ζ b = -root ζ a then (k:ℂ) else if a=b then 1 else 2 := by
  by_cases h0 : root ζ b = -root ζ a
  · have he := (neg_root_pow hζ a).mp (h0 ▸ root_pow hζ b)
    have iff (c d : Fin k) : root ζ a +root ζ b=root ζ c+root ζ d ↔ root ζ d = -root ζ c := by
      rw [h0,add_neg_cancel]
      constructor <;> intro h <;> linear_combination -h
    simp_rw [iff,antiHits hζ hk]
    simp [h0,he]
  · have iff (c d : Fin k) : root ζ a+root ζ b=root ζ c+root ζ d ↔
        (c=a ∧ d=b) ∨ (c=b ∧ d=a) := by
      constructor
      · intro h
        rcases UnitVectors.four (root_unit hζ hk a) (root_unit hζ hk b)
          (root_unit hζ hk c) (root_unit hζ hk d) h with ab|ba|opp
        · exact Or.inl ⟨root_inj hζ ab.1.symm,root_inj hζ ab.2.symm⟩
        · exact Or.inr ⟨root_inj hζ ba.2.symm,root_inj hζ ba.1.symm⟩
        · exact (h0 opp.1).elim
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> ring
    rw [ite_eq_right h0]
    simp_rw [iff]
    by_cases hab : a=b
    · subst b
      simp only [or_self,ite_and]
      simp
    · have entry (c d : Fin k) :
          (if (c=a ∧ d=b) ∨ (c=b ∧ d=a) then 1 else 0 : ℂ) =
          (if c=a then (if d=b then 1 else 0) else 0) +
          (if c=b then (if d=a then 1 else 0) else 0) := by
        split_ifs <;> simp_all
      simp_rw [entry,sum_add_distrib]
      norm_num [hab]

private theorem quadCount (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k,
      (if root ζ a+root ζ b=root ζ c+root ζ d then 1 else 0 : ℂ)) =
      if Even k then 3*(k:ℂ)^2-3*k else 2*(k:ℂ)^2-k := by
  simp_rw [pairRow hζ hk]
  have row (a b : Fin k) :
      (if root ζ b = -root ζ a then (k:ℂ) else if a=b then 1 else 2) =
      2 - (if b=a then 1 else 0) + (k-2)*(if root ζ b = -root ζ a then 1 else 0 : ℂ) := by
    have hn : root ζ a ≠ -root ζ a := by
      intro h
      have hz : root ζ a=0 := by linear_combination h/2
      have hu := root_unit hζ hk a
      simp [hz] at hu
    by_cases hab : a=b
    · subst b; norm_num [hn]
    · by_cases opp : root ζ b = -root ζ a <;> simp [hab,Ne.symm hab,opp]
  have total (a : Fin k) : (∑ b : Fin k, if root ζ b = -root ζ a then (k:ℂ) else if a=b then 1 else 2) =
      k*2-1+(k-2)*(if Even k then 1 else 0 : ℂ) := by
    simp only [row,sum_add_distrib,sum_sub_distrib]
    rw [← mul_sum,antiHits hζ hk]
    simp
  simp only [total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  split_ifs <;> ring

/-- The fourth-moment count before integration, with the root exponents explicit. -/
theorem quadruple_count (hζ : IsPrimitiveRoot ζ k) (hk : 0<k) :
    (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k,
      (if ζ^a.val+ζ^b.val=ζ^c.val+ζ^d.val then 1 else 0 : ℂ)) =
      if Even k then 3*(k:ℂ)^2-3*k else 2*(k:ℂ)^2-k := quadCount hζ hk

private theorem threeCount (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ 3) :
    (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, (if root ζ a+root ζ b+root ζ c=0 then 1 else 0 : ℂ)) =
      if 3 ∣ k then 2*(k:ℂ) else 0 := by
  have row (a : Fin k) : (∑ b : Fin k, ∑ c : Fin k,
      (if root ζ a+root ζ b+root ζ c=0 then 1 else 0 : ℂ)) = if 3 ∣ k then 2 else 0 := by
    let u := root ζ a * ρ
    let v := root ζ a * ρ^2
    have nz : root ζ a ≠ 0 := by intro h; have h' := root_unit hζ hk a; simp [h] at h'
    have uv : u ≠ v := by
      intro eqn
      have rr := mul_left_cancel₀ nz eqn
      have bad := hρ.pow_inj (by decide : 1 < 3) (by decide : 2 < 3) (by simpa only [pow_one] using rr)
      omega
    have hu : u^k=1 ↔ 3∣k := by simp only [u,mul_pow,root_pow hζ,one_mul,hρ.pow_eq_one_iff_dvd]
    have hv : v^k=1 ↔ 3∣k := by
      simp only [v,mul_pow,root_pow hζ,one_mul,← pow_mul,hρ.pow_eq_one_iff_dvd]
      omega
    let hit (z : ℂ) (i : Fin k) : ℂ := if root ζ i = z then 1 else 0
    have entry (b c : Fin k) :
        (if root ζ a+root ζ b+root ζ c=0 then 1 else 0 : ℂ) =
        hit u b * hit v c + hit v b * hit u c := by
      have iff := UnitVectors.three (root_unit hζ hk a) (root_unit hζ hk b) (root_unit hζ hk c) hρ
      change _ ↔ (root ζ b=u ∧ root ζ c=v) ∨ (root ζ b=v ∧ root ζ c=u) at iff
      simp only [iff,hit]
      split_ifs <;> simp_all
    simp_rw [entry,sum_add_distrib,← mul_sum]
    rw [← sum_mul,← sum_mul]
    change (∑ b, if root ζ b=u then (1:ℂ) else 0)*_ + (∑ b, if root ζ b=v then (1:ℂ) else 0)*_ = _
    dsimp only [hit]
    simp only [root_hits hζ hk,hu,hv]
    split_ifs <;> norm_num
  simp only [row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  split_ifs <;> ring

/-- The exact fourth absolute moment for every positive conductor. -/
theorem fourth_moment (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    (∫ x : UnitAddTorus (Fin k.totient), ‖characterSum (exponents hζ hk) x‖^4) =
      if Even k then 3*(k:ℝ)^2-3*k else 2*(k:ℝ)^2-k := by
  have form (z : ℂ) : z^2 * conj (z^2) = ((‖z‖^4 : ℝ):ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul]
  have h := mixed_moment hζ hk 2 2
  simp only [form,integral_complex_ofReal, split_tuple (m:=1),split_tuple (m:=0),Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,Fintype.sum_unique,show (default : Fin 1) = 0 by rfl] at h
  apply Complex.ofReal_injective
  rw [h]
  simpa only [root,apply_ite,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_ofNat] using! quadCount hζ hk

/-- The character sum is centered. -/
theorem mean_zero (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    (∫ x : UnitAddTorus (Fin k.totient), characterSum (exponents hζ hk) x) = 0 := by
  have h := mixed_moment hζ hk 1 0
  have nz (j : Fin k) := pow_ne_zero j.val (hζ.ne_zero hk.ne')
  simpa [nz] using h

/-- The nonconjugated second moment counts antipodal ordered pairs. -/
theorem second_harmonic (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    (∫ x : UnitAddTorus (Fin k.totient), characterSum (exponents hζ hk) x ^ 2) =
      if Even k then (k:ℂ) else 0 := by
  have h := mixed_moment hζ hk 2 0
  simp only [pow_zero,map_one,mul_one,split_tuple (m:=1),split_tuple (m:=0),Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,Fintype.sum_unique,Fintype.sum_empty,
    show (default : Fin 1) = 0 by rfl] at h
  rw [h]
  exact zeroPairs hζ hk

/-- All three real entries of the covariance matrix, including the vanishing
off-diagonal entry, in the canonical complex embedding. -/
theorem covariance (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    let f := characterSum (exponents hζ hk)
    (∫ x, (f x).re ^ 2) = (if Even k then (k:ℝ) else k / (2:ℝ)) ∧
    (∫ x, (f x).im ^ 2) = (if Even k then 0 else k / (2:ℝ)) ∧
    (∫ x, (f x).re * (f x).im) = 0 := by
  let f := characterSum (exponents hζ hk)
  have fc : Continuous f := continuous_finsetSum _ fun _j _ => (UnitAddTorus.mFourier _).continuous
  have i : Integrable (fun x => f x ^ 2) := (fc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ir : Integrable (fun x => (f x).re ^ 2) := ((Complex.continuous_re.comp fc).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ii : Integrable (fun x => (f x).im ^ 2) := ((Complex.continuous_im.comp fc).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have total : (∫ x, (f x).re ^ 2) + (∫ x, (f x).im ^ 2) = (k:ℝ) := by
    rw [← integral_add ir ii, ← second_moment hζ hk]
    apply integral_congr_ae
    filter_upwards with x
    change (f x).re ^ 2 + (f x).im ^ 2 = ‖f x‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have dif : (∫ x, (f x).re ^ 2) - (∫ x, (f x).im ^ 2) = if Even k then (k:ℝ) else 0 := by
    have re : (∫ x, (f x ^ 2).re) = (∫ x, f x ^ 2).re := integral_re i
    have e : (∫ x, f x ^ 2) = if Even k then (k:ℂ) else 0 := second_harmonic hζ hk
    rw [e] at re
    rw [← integral_sub ir ii]
    rw [← show (∫ x, (f x ^ 2).re) = if Even k then (k:ℝ) else 0 by rw [re]; split <;> simp]
    apply integral_congr_ae
    filter_upwards with x
    simp only [sq, Complex.mul_re]
  have di : (∫ x, (f x).re * (f x).im) = 0 := by
    have im : (∫ x, (f x ^ 2).im) = (∫ x, f x ^ 2).im := integral_im i
    have e : (∫ x, f x ^ 2) = if Even k then (k:ℂ) else 0 := second_harmonic hζ hk
    have eq (x) : (f x ^ 2).im = 2 * ((f x).re * (f x).im) := by rw [sq, Complex.mul_im]; ring
    rw [e] at im
    simp_rw [eq] at im
    rw [integral_const_mul] at im
    split at im <;> simp only [Complex.natCast_im,Complex.zero_im] at im <;> linarith
  exact ⟨by split_ifs at * <;> linarith, by split_ifs at * <;> linarith, di⟩
end Cyclovariety.HaarMoments
end

/-! Lower bounds for the Haar logarithmic integral. -/
noncomputable section
namespace Cyclovariety.HaarMoments
open Finset MeasureTheory UnitAddTorus
open scoped Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {k : ℕ} {ζ : ℂ}

/-- The Haar logarithmic expectation. -/
def haarLogMean (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) : ℝ :=
  ∫ x : UnitAddTorus (Fin k.totient), Real.log (max 1 ‖characterSum (exponents hζ hk) x‖)

/-- A pointwise polynomial lower bound for the clipped logarithm.
The chord on [1,b] supplies the logarithm and the quadratic controls r²>b. -/
theorem log_chord (r b : ℝ) (hr : 0 ≤ r) (hb : 1 < b) :
    (Real.log b/(2*(b-1)))*(r^2-1-r^4/(4*b)) ≤ Real.log (max 1 r) := by
  let z := max 1 (min (r^2) b)
  let t := (z-1)/(b-1)
  have bp : 0<b := by linarith
  have zp : 1≤z := le_max_left _ _
  have zb : z≤b := max_le hb.le (min_le_right _ _)
  have tp : 0≤t := div_nonneg (sub_nonneg.mpr zp) (by linarith)
  have tl : t≤1 := (div_le_one (by linarith : 0<b-1)).mpr (by linarith)
  have center : (1-t)*1+t*b=z := by dsimp [t]; field_simp [(sub_pos.mpr hb).ne']; ring
  have chord := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Set.Ioi 0 by exact (zero_lt_one : (0:ℝ)<1)) (show b ∈ Set.Ioi 0 from bp)
    (sub_nonneg.mpr tl) tp (show 1-t+t=1 by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,zero_add,center] at chord
  have rz : z ≤ (max 1 r)^2 := by
    apply max_le
    · simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (le_max_left 1 r) 2
    · exact (min_le_left _ _).trans (pow_le_pow_left₀ hr (le_max_right 1 r) 2)
  have logz := Real.log_le_log (zero_lt_one.trans_le zp) rz
  rw [Real.log_pow] at logz
  norm_num only [Nat.cast_ofNat] at logz
  have low : r^2-1-r^4/(4*b) ≤ z-1 := by
    rw [show r^2-1-r^4/(4*b)=r^2-r^4/(4*b)-1 by ring]
    apply sub_le_sub_right
    apply le_trans _ (le_max_right _ _)
    apply le_min (sub_le_self _ (by positivity))
    apply sub_le_iff_le_add.mpr
    have sq : r^2-b ≤ r^4/(4*b) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [sq_nonneg (r^2-2*b)])
    linarith
  have scale : 0 ≤ Real.log b/(2*(b-1)) := div_nonneg (Real.log_nonneg hb.le) (by linarith)
  apply (mul_le_mul_of_nonneg_left low scale).trans
  have e : (Real.log b/(2*(b-1)))*(z-1) = t*Real.log b/2 := by dsimp [t]; field_simp [(sub_pos.mpr hb).ne']
  rw [e]
  linarith

private theorem haar_log_chord_lower (hζ : IsPrimitiveRoot ζ k) (hk : 0<k) (hk2 : 2≤k)
    (b : ℝ) (hb : 1<b) :
    (Real.log b/(2*(b-1)))*((k:ℝ)-1-3*k*(k-1)/(4*b)) ≤ haarLogMean hζ hk := by
  let F := characterSum (exponents hζ hk)
  let L (x : UnitAddTorus (Fin k.totient)) := Real.log (max 1 ‖F x‖)
  have fc : Continuous F := continuous_finsetSum _ fun j _ => (mFourier _).continuous
  have lc : Continuous L := (continuous_const.max fc.norm).log fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hi {f : UnitAddTorus (Fin k.totient) → ℝ} (hf : Continuous f) : Integrable f :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have kr : (2:ℝ)≤k := by exact_mod_cast hk2
  have kp : 1<(k:ℝ) := by linarith
  let c := Real.log b/(2*(b-1))
  have cp : 0 ≤ c := div_nonneg (Real.log_nonneg hb.le) (by linarith)
  have f2 : Integrable fun x => ‖F x‖^2 := hi (fc.norm.pow 2)
  have f4 : Integrable fun x => ‖F x‖^4 := hi (fc.norm.pow 4)
  have integ : Integrable (fun x => c*(‖F x‖^2-1-‖F x‖^4/(4*b))) :=
    ((f2.sub (integrable_const _)).sub (f4.div_const _)).const_mul _
  have e := integral_mono integ (hi lc) (fun x => log_chord ‖F x‖ b (norm_nonneg _) hb)
  have f2m : Integrable (fun x => ‖F x‖^2-1) := f2.sub (integrable_const _)
  have f4d : Integrable (fun x => ‖F x‖^4/(4*b)) := f4.div_const _
  rw [integral_const_mul,integral_sub f2m f4d,
    integral_sub f2 (integrable_const _),integral_const,integral_div] at e
  have m2 : (∫ x, ‖F x‖^2) = k := second_moment hζ hk
  have m4 : (∫ x, ‖F x‖^4) ≤ 3*(k:ℝ)*(k-1) := by
    rw [show (∫ x, ‖F x‖^4) = _ from fourth_moment hζ hk]
    split_ifs <;> nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-2 by linarith) (show 0 ≤ (k:ℝ) by positivity)]
  rw [m2] at e
  have one : volume.real (Set.univ : Set (UnitAddTorus (Fin k.totient))) = 1 := by simp [Measure.real]
  simp only [one,one_smul] at e
  apply le_trans _ e
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right m4 (by positivity)) _) cp

/-- Taking the chord endpoint at 3k/2 gives a uniform sixth of log k. -/
theorem haar_log_sixth (hζ : IsPrimitiveRoot ζ k) (hk : 0<k) :
    Real.log k/6 ≤ haarLogMean hζ hk := by
  by_cases h1 : k=1
  · rw [show Real.log k/6=0 by simp [h1]]
    exact integral_nonneg fun x => Real.log_nonneg (le_max_left _ _)
  have h2 : 2≤k := by omega
  have kr : (2:ℝ)≤k := by exact_mod_cast h2
  have kp : 0<(k:ℝ) := by linarith
  let b := (3/2:ℝ)*k
  have bp : 1<b := by dsimp [b]; linarith
  apply le_trans _ (haar_log_chord_lower hζ hk h2 b bp)
  have ev : (Real.log b/(2*(b-1)))*((k:ℝ)-1-3*k*(k-1)/(4*b)) =
      ((k:ℝ)-1)*Real.log b/(4*(b-1)) := by
    have simpfrac : 3*(k:ℝ)*(k-1)/(4*b) = ((k:ℝ)-1)/2 := by
      apply (div_eq_iff (by dsimp [b]; positivity : 4*b≠0)).mpr
      dsimp [b]; ring
    rw [simpfrac]
    field_simp [(sub_pos.mpr bp).ne']; ring
  rw [ev,le_div_iff₀ (by linarith : 0<4*(b-1))]
  have logs : Real.log b = Real.log (3/2)+Real.log k := Real.log_mul (by norm_num) kp.ne'
  have lb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3/2)
  norm_num at lb
  have lb' := mul_le_mul_of_nonneg_right lb (show 0 ≤ (k:ℝ)-1 by linarith)
  have lk := Real.log_le_sub_one_of_pos kp
  rw [logs]; dsimp [b]; nlinarith only [lb',lk]

/-- The choice b=k also gives an eighth of log k. -/
theorem haar_log_eighth (hζ : IsPrimitiveRoot ζ k) (hk : 0<k) :
    Real.log k/8 ≤ haarLogMean hζ hk := by
  have pos := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  exact le_trans (by linarith : Real.log k/8 ≤ Real.log k/6) (haar_log_sixth hζ hk)

end Cyclovariety.HaarMoments
end
end

section
/-! The logarithmic Mahler measure of the cyclovariety, its Jensen reduction,
and the pointwise form of Conjecture 9.2.1. -/
noncomputable section
namespace Cyclovariety.HaarMoments
open Finset MeasureTheory UnitAddTorus Complex Filter
open scoped Topology
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {ζ : ℂ} {k : ℕ}

/-- The product-torus integral of log |x₀+Fₖ| with the exponent family of Cₖ. -/
def logMahler (hζ : IsPrimitiveRoot ζ k) (hk : 0<k) : ℝ :=
  ∫ p : UnitAddTorus (Fin k.totient) × UnitAddCircle, Real.log ‖CircleLogMean.unitPoint p.2 +
      laurent (exponents hζ hk) (fun i => (AddCircle.toCircle (p.1 i):ℂ))‖
        ∂(volume.prod AddCircle.haarAddCircle)

/-- Jensen reduction for the cyclotomic Laurent polynomial. -/
theorem logMahler_eq_haar (hζ : IsPrimitiveRoot ζ k) (hk : 0<k) :
    logMahler hζ hk = haarLogMean hζ hk := by
  let F := characterSum (exponents hζ hk)
  have fc : Continuous F := continuous_finsetSum _ fun j _ => (mFourier _).continuous
  obtain ⟨M,hM,hb⟩ := (isCompact_range fc).isBounded.exists_pos_norm_le
  have e := CircleLogMean.product_log_mean volume F fc.measurable M hM.le (fun x => hb _ ⟨x,rfl⟩)
  simpa only [F,characterSum_eq_laurent,logMahler,haarLogMean] using e

theorem logMahler_lower (hζ : IsPrimitiveRoot ζ k) (hk : 0<k) :
    Real.log k/6 ≤ logMahler hζ hk := by rw [logMahler_eq_haar]; exact haar_log_sixth hζ hk

theorem logMahler_upper (hζ : IsPrimitiveRoot ζ k) (hk : 0<k) :
    logMahler hζ hk ≤ Real.log (1+k)/2 := by
  let F := characterSum (exponents hζ hk)
  let L (x : UnitAddTorus (Fin k.totient)) := Real.log (max 1 ‖F x‖)
  let b := 1+(k:ℝ)
  have bp : 0<b := by dsimp [b]; positivity
  have fc : Continuous F := continuous_finsetSum _ fun j _ => (mFourier _).continuous
  have lc : Continuous L := (continuous_const.max fc.norm).log fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have int {f : UnitAddTorus (Fin k.totient) → ℝ} (hf : Continuous f) : Integrable f :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have point (x : UnitAddTorus (Fin k.totient)) :
      2*L x ≤ Real.log b + ((1+‖F x‖^2)/b-1) := by
    let t := 1+‖F x‖^2
    have tp : 0<t := by dsimp [t]; positivity
    have bound : (max 1 ‖F x‖)^2 ≤ t := by
      rcases le_total 1 ‖F x‖ with h|h <;> simp [t,max_eq_right h,max_eq_left h]
    have ln := Real.log_le_log (by positivity : 0 < (max 1 ‖F x‖)^2) bound
    rw [Real.log_pow,Nat.cast_ofNat] at ln
    have tau := Real.log_le_sub_one_of_pos (div_pos tp bp)
    rw [Real.log_div tp.ne' bp.ne'] at tau
    change 2*Real.log (max 1 ‖F x‖) ≤ Real.log b+(t/b-1)
    linarith
  let g (x : UnitAddTorus (Fin k.totient)) := (1+‖F x‖^2)/b
  have gI : Integrable g := ((integrable_const (1:ℝ)).add (int (fc.norm.pow 2))).div_const _
  have cI (v : ℝ) : Integrable (fun _ : UnitAddTorus (Fin k.totient) => v) := integrable_const _
  have h := integral_mono ((int lc).const_mul 2) ((cI (Real.log b)).add (gI.sub (cI 1))) point
  change (∫ x, 2*L x) ≤ ∫ x, Real.log b + (g x-1) at h
  rw [integral_const_mul,integral_add (cI _) (show Integrable (fun x => g x-1) from gI.sub (cI _)),
    integral_sub gI (cI 1)] at h
  have gm : (∫ x, g x)=1 := by
    unfold g
    rw [integral_div,integral_add (cI 1) (show Integrable (fun x => ‖F x‖^2) from int (fc.norm.pow 2)),
      show (∫ x, ‖F x‖^2) = k from second_moment hζ hk]
    simp [b,Measure.real,bp.ne']
  rw [gm] at h
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,sub_self,add_zero] at h
  rw [logMahler_eq_haar]
  change (∫ x, L x) ≤ Real.log b/2
  linarith

/-- Use the standard primitive root for the conductor-indexed Mahler measure. -/
def conductorMahler (k : ℕ) : ℝ :=
  if hk : 0<k then logMahler (Complex.isPrimitiveRoot_exp k hk.ne') hk else 0

theorem conductor_lower (k : ℕ) (hk : 0<k) : Real.log k/6 ≤ conductorMahler k := by
  rw [conductorMahler,dite_eq_left hk]; exact logMahler_lower _ _

/-- Two logarithmic upper bounds. -/
theorem conductor_upper_sharp {k : ℕ} (hk : 2≤k) :
    conductorMahler k ≤ Real.log (1+k)/2 ∧
      Real.log (1+k)/2 ≤ Real.log 3/(2*Real.log 2)*Real.log k := by
  have kp : 0<k := by omega
  have kr : (2:ℝ)≤k := by exact_mod_cast hk
  have pos : 0<(k:ℝ) := by linarith
  have lg := Real.log_le_log (by norm_num : (0:ℝ)<2) kr
  have lt := Real.log_pos (by norm_num : (1:ℝ)<2)
  have u := Real.log_nonneg (by norm_num : (1:ℝ)≤3/2)
  have v := mul_le_mul_of_nonneg_left lg u
  have w := Real.log_le_log (show 0<(1:ℝ)+k by positivity) (show (1:ℝ)+k ≤ 3/2*k by linarith)
  rw [Real.log_mul (by norm_num) pos.ne'] at w
  rw [Real.log_div (by norm_num) (by norm_num)] at v w
  constructor
  · rw [conductorMahler,dite_eq_left kp]; exact logMahler_upper _ _
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right w lt.le]

set_option exponentiation.threshold 400 in
/-- A strict numerical upper bound. -/
theorem conductor_upper {k : ℕ} (hk : 2≤k) : conductorMahler k < (317/400:ℝ)*Real.log k := by
  have kp : 0<k := by omega
  have kr : (2:ℝ)≤k := by exact_mod_cast hk
  have pos : 0<(k:ℝ) := by linarith
  have ratio : Real.log (3/2:ℝ) < (117/200:ℝ)*Real.log 2 := by
    have exactPow : (3:ℝ)^200 < 2^317 := by exact_mod_cast (by decide : (3:ℕ)^200 < 2^317)
    have l := Real.log_lt_log (by positivity) exactPow
    rw [Real.log_pow,Real.log_pow] at l
    norm_num only [Nat.cast_ofNat] at l
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith
  have logk := Real.log_le_log (by norm_num : (0:ℝ)<2) kr
  have major := Real.log_le_log (show 0<(1:ℝ)+k by positivity) (show (1:ℝ)+k ≤ 3/2*k by linarith)
  rw [Real.log_mul (by norm_num) pos.ne'] at major
  rw [conductorMahler,dite_eq_left kp]
  apply (logMahler_upper _ _).trans_lt
  linarith

theorem conductorMahler_tendsto : Tendsto conductorMahler atTop atTop := by
  apply tendsto_atTop_mono' atTop ((eventually_gt_atTop 0).mono fun k hk => conductor_lower k hk)
  exact (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_div_const (by norm_num : (0:ℝ)<6)

theorem conductor_liminf : (1/6:ℝ) ≤ liminf (fun k : ℕ => conductorMahler k/Real.log k) atTop := by
  have lp (k : ℕ) (hk : 2≤k) : 0<Real.log k := Real.log_pos (by exact_mod_cast (show 1<k by omega))
  apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop (x:=1) ?_)
  · filter_upwards [eventually_ge_atTop 2] with k hk
    rw [le_div_iff₀ (lp k hk)]
    linarith [conductor_lower k (by omega)]
  · filter_upwards [eventually_ge_atTop 2] with k hk
    rw [div_le_one (lp k hk)]
    linarith [conductor_upper hk,lp k hk]

private theorem prime_multiplier_exists (n : ℕ) (hn : 0<n) :
    ∃ a : ℕ, 0<a ∧ (a*n+1).Prime := by
  obtain ⟨p,hp,gt,eqn⟩ := Nat.exists_prime_gt_modEq_one (k:=n) 1 hn.ne'
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' gt.le).mp eqn.symm
  have e : a*n+1=p := by rw [Nat.mul_comm]; omega
  exact ⟨a,by by_contra! h; simp [Nat.le_zero.mp h] at e; omega,e ▸ hp⟩

/-- The actual least positive multiplier producing a prime, as used in CHR. -/
def leastPrimeMultiplier (n : ℕ) (hn : 0<n) := Nat.find (prime_multiplier_exists n hn)

theorem leastPrimeMultiplier_spec (n : ℕ) (hn : 0<n) :
    0<leastPrimeMultiplier n hn ∧ ((leastPrimeMultiplier n hn)*n+1).Prime :=
  Nat.find_spec (prime_multiplier_exists n hn)

theorem leastPrimeMultiplier_minimal (n : ℕ) (hn : 0<n) {a : ℕ} (ha : 0<a) (hp : (a*n+1).Prime) :
    leastPrimeMultiplier n hn ≤ a := Nat.find_min' _ ⟨ha,hp⟩

/-- A pointwise bound for CHR 9.2.1 for every positive degree, with coefficient 1/6. -/
theorem conjecture_9_2_1 (n : ℕ) (hn : 0<n) :
    Real.log (leastPrimeMultiplier n hn)/6 ≤ conductorMahler (leastPrimeMultiplier n hn) :=
  conductor_lower _ (leastPrimeMultiplier_spec n hn).1

end Cyclovariety.HaarMoments
end
end

section
namespace Cyclovariety.HaarMoments

/-- Both inequalities for every odd degree greater than one. -/
theorem conjecture_9_2_1_pointwise (n : ℕ) (hn : 1 < n) (ho : Odd n) :
    let k := leastPrimeMultiplier n (by omega)
    Real.log k / 6 ≤ conductorMahler k ∧ conductorMahler k ≤ Real.log (1+k) / 2 ∧
      Real.log (1+k) / 2 ≤ Real.log 3 / (2*Real.log 2) * Real.log k := by
  have pos : 0 < n := by omega
  obtain ⟨hk,hp⟩ := leastPrimeMultiplier_spec n pos
  have big : 2 ≤ leastPrimeMultiplier n pos := by
    by_contra! small
    rw [show leastPrimeMultiplier n pos = 1 from by omega, one_mul] at hp
    obtain ⟨d,hd⟩ := ho
    rcases hp.eq_two_or_odd with he | hu <;> omega
  exact ⟨conjecture_9_2_1 n pos, conductor_upper_sharp big⟩

end Cyclovariety.HaarMoments
end

section
noncomputable section
open Complex Matrix
open scoped BigOperators Matrix ComplexConjugate

namespace Cyclovariety

variable {ι α : Type*} [Fintype ι] [Fintype α]

def period : ℂ := 2 * Real.pi * I
def realVec (v : ι → ℤ) : ι → ℝ := fun i => v i
def point (x : ι → ℝ) (i : ι) : ℂ := exp ((x i : ℂ) * period)

omit [Fintype ι] in
theorem norm_point (x : ι → ℝ) (i : ι) : ‖point x i‖ = 1 := by
  simp [point, period, norm_exp, mul_re, mul_im]

def frequency (a : ι → ℤ) (x : ι → ℝ) : ℂ := ((x ⬝ᵥ realVec a : ℝ) : ℂ) * period

def fourier (a : α → ι → ℤ) (x : ι → ℝ) : ℂ := ∑ j, exp (frequency (a j) x)

theorem laurent_point (a : α → ι → ℤ) (x : ι → ℝ) :
    laurent a (point x) = fourier a x := by
  unfold laurent fourier
  apply Finset.sum_congr rfl
  intro j _
  simp only [point, ← exp_int_mul, ← exp_sum, frequency, dotProduct, realVec,
    ofReal_sum, ofReal_mul, ofReal_intCast, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fourier_zero (a : α → ι → ℤ) : fourier a 0 = Fintype.card α := by
  simp [fourier, frequency]
def unitTorus (ι : Type*) : Set (ι → ℂ) := {z | ∀ i, ‖z i‖ = 1}
variable {k : ℕ} {ζ : ℂ}
/-- The affine hypersurface x₀ + Fₖ(x) = 0 inside the multiplicative torus. -/
def cyclovariety (hk : 0 < k) (hζ : IsPrimitiveRoot ζ k) :
    Set (Fin (k.totient + 1) → ℂ) :=
  {z | (∀ i, z i ≠ 0) ∧ z 0 + laurent (exponents hζ hk) (fun i => z i.succ) = 0}
end Cyclovariety
end
set_option autoImplicit false
noncomputable section

open Complex Matrix
open scoped BigOperators Matrix ComplexConjugate

namespace Cyclovariety.Elementary

open Cyclovariety

/-! ### The Averaging Lemma: discrete averaging and the real intermediate value theorem -/

section LemmaE

variable {α : Type*} [Fintype α]

/-- The trigonometric sum `h(s) = ∑ⱼ exp(2πi mⱼ s)`. -/
def wave (m : α → ℤ) (s : ℝ) : ℂ := ∑ j, exp (((s * m j : ℝ) : ℂ) * period)

theorem wave_continuous (m : α → ℤ) : Continuous (wave m) := by
  unfold wave
  fun_prop

theorem wave_zero (m : α → ℤ) : wave m 0 = Fintype.card α := by
  simp [wave]

theorem conj_period : conj period = -period := by
  simp only [period, map_mul, conj_ofReal, conj_I, map_ofNat]
  ring

/-- Frequencies closed under negation make the sum real. -/
theorem wave_im (m : α → ℤ) (τ : Equiv.Perm α) (hτ : ∀ j, m (τ j) = -m j) (s : ℝ) :
    (wave m s).im = 0 := by
  rw [← conj_eq_iff_im]
  calc conj (wave m s) = ∑ j, exp (((s * m (τ j) : ℝ) : ℂ) * period) := by
        simp only [wave, map_sum, ← exp_conj, map_mul, conj_ofReal, conj_period, hτ]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        push_cast
        ring
    _ = wave m s := Equiv.sum_comp τ (fun j => exp (((s * m j : ℝ) : ℂ) * period))

/-- Orthogonality of characters of `ℤ/N`: the average of `exp(2πi m r/N)` over `r < N`
detects `m = 0` when `|m| < N`. -/
theorem sum_roots (N : ℕ) (hN : 0 < N) (m : ℤ) (hm : m.natAbs < N) :
    ∑ r ∈ Finset.range N, exp ((((r : ℝ) / N * m : ℝ) : ℂ) * period)
      = if m = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hμ : IsPrimitiveRoot (exp (period / N)) N := by
      simpa [period] using Complex.isPrimitiveRoot_exp N hN.ne'
    have hterm (r : ℕ) : exp ((((r : ℝ) / N * m : ℝ) : ℂ) * period)
        = (exp (period / N) ^ m) ^ r := by
      rw [← zpow_natCast, ← _root_.zpow_mul, ← exp_int_mul]
      congr 1
      push_cast
      field_simp
    have hω1 : exp (period / N) ^ m ≠ 1 := fun e =>
      h (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((hμ.zpow_eq_one_iff_dvd m).mp e)
        (by simpa using hm))
    have hωN : (exp (period / N) ^ m) ^ N = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hμ.pow_eq_one, _root_.one_zpow]
    simp_rw [hterm]
    have hg := geom_sum_mul (exp (period / N) ^ m) N
    rw [hωN, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hω1)

/-- **Averaging Lemma.** Let `m : α → ℤ` be at least two integer frequencies, closed under negation
via a permutation `τ`, with at most one of them zero. Then `∑ⱼ exp(2πi mⱼ s) = 1` for some
real `s`. -/
theorem wave_eq_one (m : α → ℤ) (τ : Equiv.Perm α) (hτ : ∀ j, m (τ j) = -m j)
    (hcard : 2 ≤ Fintype.card α)
    (hzero : (Finset.univ.filter fun j => m j = 0).card ≤ 1) :
    ∃ s : ℝ, wave m s = 1 := by
  classical
  set N : ℕ := ∑ j, (m j).natAbs + 1 with hN
  have hNpos : 0 < N := Nat.succ_pos _
  have hlt (j : α) : (m j).natAbs < N :=
    Nat.lt_succ_of_le (Finset.single_le_sum (fun i _ => Nat.zero_le ((m i).natAbs))
      (Finset.mem_univ j))
  have havg : ∑ r ∈ Finset.range N, wave m (r / N)
      = (N : ℂ) * (Finset.univ.filter fun j => m j = 0).card := by
    simp only [wave]
    rw [Finset.sum_comm]
    simp_rw [sum_roots N hNpos _ (hlt _)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  have hex : ∃ r ∈ Finset.range N, (wave m (r / N)).re ≤ 1 := by
    by_contra! hc
    have h1 := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hNpos.ne') hc
    have h2 := congrArg re havg
    rw [re_sum] at h2
    rw [h2] at h1
    have h3 : ((Finset.univ.filter fun j => m j = 0).card : ℝ) ≤ 1 := by exact_mod_cast hzero
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_re, natCast_re,
      natCast_im, mul_zero, sub_zero] at h1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
    nlinarith
  obtain ⟨r, -, hr⟩ := hex
  have hb : (0 : ℝ) ≤ r / N := by positivity
  have hcont : ContinuousOn (fun s => (wave m s).re) (Set.Icc 0 (r / N)) :=
    (continuous_re.comp (wave_continuous m)).continuousOn
  have hmem : (1 : ℝ) ∈ Set.Icc (wave m (r / N)).re (wave m 0).re := by
    refine ⟨hr, ?_⟩
    rw [wave_zero, natCast_re]
    exact_mod_cast (by omega : 1 ≤ Fintype.card α)
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' hb hcont hmem
  exact ⟨s, Complex.ext (by simpa using hs) (by rw [wave_im m τ hτ s]; simp)⟩

end LemmaE

/-! ### Restriction of a Laurent sum to a line through the origin -/

section Line

variable {α ι : Type*} [Fintype α] [Fintype ι]

theorem realVec_dotProduct (v w : ι → ℤ) : realVec v ⬝ᵥ realVec w = ((v ⬝ᵥ w : ℤ) : ℝ) := by
  simp [dotProduct, realVec]

/-- On the line `s ↦ s • ℓ`, the Fourier sum is the one-variable sum with frequencies `ℓ ⬝ aⱼ`. -/
theorem fourier_line (a : α → ι → ℤ) (ℓ : ι → ℤ) (s : ℝ) :
    fourier a (s • realVec ℓ) = wave (fun j => ℓ ⬝ᵥ a j) s := by
  simp only [fourier, frequency, wave, smul_dotProduct, realVec_dotProduct, smul_eq_mul]

/-- The Averaging Lemma transported to a Laurent sum via an integral functional `ℓ`. -/
theorem fourier_eq_one (a : α → ι → ℤ) (ℓ : ι → ℤ) (τ : Equiv.Perm α)
    (hτ : ∀ j, ℓ ⬝ᵥ a (τ j) = -(ℓ ⬝ᵥ a j)) (hcard : 2 ≤ Fintype.card α)
    (hzero : (Finset.univ.filter fun j => ℓ ⬝ᵥ a j = 0).card ≤ 1) :
    ∃ x, fourier a x = 1 := by
  obtain ⟨s, hs⟩ := wave_eq_one (fun j => ℓ ⬝ᵥ a j) τ hτ hcard hzero
  exact ⟨s • realVec ℓ, (fourier_line a ℓ s).trans hs⟩

end Line

/-! ### Generic integral functionals -/

/-- Finitely many nonzero integer vectors are all detected by one integer vector
`t = (1, N, N², …)`, `N` avoiding the roots of the associated polynomials. -/
theorem exists_generic {β : Type*} [Fintype β] {d : ℕ} (w : β → Fin d → ℤ)
    (hw : ∀ b, w b ≠ 0) : ∃ t : Fin d → ℤ, ∀ b, t ⬝ᵥ w b ≠ 0 := by
  classical
  let p : β → Polynomial ℤ := fun b =>
    ∑ i : Fin d, Polynomial.C (w b i) * Polynomial.X ^ (i : ℕ)
  have hcoeff (b : β) (i : Fin d) : (p b).coeff i = w b i := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [ite_eq_right]
      exact fun e => hj (Fin.ext e.symm)
    · simp
  have hp (b : β) : p b ≠ 0 := by
    intro h
    apply hw b
    funext i
    rw [← hcoeff b i, h, Polynomial.coeff_zero]
    rfl
  obtain ⟨N, hN⟩ :=
    Infinite.exists_notMem_finset (Finset.univ.biUnion fun b => (p b).roots.toFinset)
  refine ⟨fun i => N ^ (i : ℕ), fun b hb => hN ?_⟩
  refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hp b)).mpr ?_)⟩
  simp only [Polynomial.IsRoot, p, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simpa [dotProduct, mul_comm] using hb

/-! ### The cyclotomic exponent vectors -/

variable {k : ℕ} {ζ : ℂ}

theorem coe_generator_pow (n : ℕ) : ((generator ζ ^ n : Lattice ζ) : ℂ) = ζ ^ n := by
  rw [SubmonoidClass.coe_pow]
  rfl

theorem pow_mod_order (hζ : IsPrimitiveRoot ζ k) (n : ℕ) : ζ ^ (n % k) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n k, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

theorem exponents_ne_zero (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) (j : Fin k) :
    exponents hζ hk j ≠ 0 := by
  intro h
  have h' : generator ζ ^ (j : ℕ) = 0 :=
    (powerBasis hζ hk).equivFun.injective (by rw [map_zero]; exact h)
  have h2 : ζ ^ (j : ℕ) = 0 := by
    rw [← coe_generator_pow]
    exact congrArg Subtype.val h'
  exact pow_ne_zero _ (hζ.ne_zero hk.ne') h2

theorem exponents_eq_of (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) {i j : Fin k}
    (h : ζ ^ (i : ℕ) = ζ ^ (j : ℕ)) : exponents hζ hk i = exponents hζ hk j := by
  have h' : generator ζ ^ (i : ℕ) = generator ζ ^ (j : ℕ) :=
    Subtype.ext (by rw [coe_generator_pow, coe_generator_pow]; exact h)
  simp only [exponents, h']

/-! ### Even `k`: a generic functional -/

/-- When the conductor is even, negation permutes all the exponent vectors. -/
theorem even_neg_perm (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) (he : Even k) :
    ∃ τ : Equiv.Perm (Fin k), ∀ j, exponents hζ hk (τ j) = -exponents hζ hk j := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨q, hq⟩ := he
  have hq0 : 0 < q := by omega
  have hqk : q < k := by omega
  have hζq : ζ ^ q = -1 := by
    have h2 : ζ ^ q * ζ ^ q = 1 := by rw [← pow_add, ← hq, hζ.pow_eq_one]
    exact (mul_self_eq_one_iff.mp h2).resolve_left (hζ.pow_ne_one_of_pos_of_lt hq0.ne' hqk)
  let τ : Equiv.Perm (Fin k) := Equiv.addRight ⟨q, hqk⟩
  have hτ (j : Fin k) : exponents hζ hk (τ j) = -exponents hζ hk j := by
    have hpow : generator ζ ^ ((τ j : Fin k) : ℕ) = -(generator ζ ^ (j : ℕ)) := by
      apply Subtype.ext
      rw [coe_generator_pow]
      change ζ ^ ((τ j : Fin k) : ℕ) = -((generator ζ ^ (j : ℕ) : Lattice ζ) : ℂ)
      rw [coe_generator_pow]
      simp only [τ, Equiv.coe_addRight, Fin.val_add]
      rw [pow_mod_order hζ, pow_add, hζq, mul_neg_one]
    simp only [exponents, hpow, map_neg]
  exact ⟨τ, hτ⟩

theorem even_case (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) (he : Even k) :
    ∃ x, fourier (exponents hζ hk) x = 1 := by
  classical
  obtain ⟨τ, hτ⟩ := even_neg_perm hζ hk he
  obtain ⟨q, hq⟩ := he
  obtain ⟨t, ht⟩ := exists_generic (exponents hζ hk) (exponents_ne_zero hζ hk)
  refine fourier_eq_one _ t τ (fun j => by rw [hτ, dotProduct_neg])
    (by rw [Fintype.card_fin]; omega) ?_
  simp [ht]

/-! ### Odd `k`: complex conjugation on `ℤ[ζ]` -/

theorem conj_mul_self (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) : conj ζ * ζ = 1 := by
  rw [conj_mul', hζ.norm'_eq_one hk.ne']
  simp

theorem conj_mem (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) {v : ℂ} (hv : v ∈ Lattice ζ) :
    conj v ∈ Lattice ζ := by
  have hc : conj ζ = ζ ^ (k - 1) := mul_right_cancel₀ (hζ.ne_zero hk.ne')
    (by rw [conj_mul_self hζ hk, pow_sub_one_mul hk.ne', hζ.pow_eq_one])
  have hζmem : conj ζ ∈ Lattice ζ := by
    rw [hc]
    exact pow_mem (Algebra.subset_adjoin (Set.mem_singleton ζ)) _
  have hle : (Lattice ζ).map (starRingEnd ℂ).toIntAlgHom ≤ Lattice ζ := by
    rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff]
    exact hζmem
  exact hle (Subalgebra.mem_map.mpr ⟨v, hv, rfl⟩)

/-- Complex conjugation, as a `ℤ`-linear endomorphism of `ℤ[ζ]`. -/
def conjMap (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) : Lattice ζ →ₗ[ℤ] Lattice ζ where
  toFun v := ⟨conj (v : ℂ), conj_mem hζ hk v.2⟩
  map_add' v w := Subtype.ext (map_add _ _ _)
  map_smul' n v := Subtype.ext (by simp)

theorem pow_neg_mul [NeZero k] (hζ : IsPrimitiveRoot ζ k) (j : Fin k) :
    ζ ^ ((-j : Fin k) : ℕ) * ζ ^ (j : ℕ) = 1 := by
  rw [← pow_add]
  refine (hζ.pow_eq_one_iff_dvd _).mpr (Nat.dvd_of_mod_eq_zero ?_)
  rw [← Fin.val_add, neg_add_cancel, Fin.val_zero]

theorem conj_pow_eq [NeZero k] (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) (j : Fin k) :
    conj (ζ ^ (j : ℕ)) = ζ ^ ((-j : Fin k) : ℕ) := by
  apply mul_right_cancel₀ (pow_ne_zero (j : ℕ) (hζ.ne_zero hk.ne'))
  rw [map_pow, ← mul_pow, conj_mul_self hζ hk, one_pow, pow_neg_mul hζ j]

/-- The integral matrix of complex conjugation sends the exponents of `ζʲ` to those of `ζ⁻ʲ`. -/
theorem conj_matrix [NeZero k] (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    ∃ M : Matrix (Fin k.totient) (Fin k.totient) ℤ,
      ∀ j, M *ᵥ exponents hζ hk j = exponents hζ hk (-j) := by
  let b := powerBasis hζ hk
  let C := conjMap hζ hk
  refine ⟨LinearMap.toMatrix b b C, fun j => ?_⟩
  refine (C.toMatrix_mulVec_repr b b (generator ζ ^ (j : ℕ))).trans
    (congrArg b.equivFun (Subtype.ext ?_))
  change conj ((generator ζ ^ (j : ℕ) : Lattice ζ) : ℂ)
    = ((generator ζ ^ ((-j : Fin k) : ℕ) : Lattice ζ) : ℂ)
  rw [coe_generator_pow, coe_generator_pow]
  exact conj_pow_eq hζ hk j

theorem odd_case (hζ : IsPrimitiveRoot ζ k) (hk : 0 < k) (ho : Odd k) (hk1 : 1 < k) :
    ∃ x, fourier (exponents hζ hk) x = 1 := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨M, hM⟩ := conj_matrix hζ hk
  have hw (j : {j : Fin k // j ≠ 0}) : exponents hζ hk j - exponents hζ hk (-j) ≠ 0 := by
    intro h
    apply j.2
    have h1 : generator ζ ^ (j.1 : ℕ) = generator ζ ^ ((-j.1 : Fin k) : ℕ) :=
      (powerBasis hζ hk).equivFun.injective (sub_eq_zero.mp h)
    have h2 : ζ ^ (j.1 : ℕ) = ζ ^ ((-j.1 : Fin k) : ℕ) := by
      have := congrArg Subtype.val h1
      rwa [coe_generator_pow, coe_generator_pow] at this
    have h3 : ζ ^ (2 * (j.1 : ℕ)) = 1 := by
      rw [two_mul, pow_add]
      nth_rewrite 1 [h2]
      exact pow_neg_mul hζ j.1
    have h4 : k ∣ (j.1 : ℕ) :=
      Nat.Coprime.dvd_of_dvd_mul_left ho.coprime_two_right ((hζ.pow_eq_one_iff_dvd _).mp h3)
    exact Fin.ext (Nat.eq_zero_of_dvd_of_lt h4 j.1.isLt)
  obtain ⟨t, ht⟩ := exists_generic
    (fun j : {j : Fin k // j ≠ 0} => exponents hζ hk j - exponents hζ hk (-j)) hw
  let ℓ := t - t ᵥ* M
  have hℓ (j : Fin k) : ℓ ⬝ᵥ exponents hζ hk j
      = t ⬝ᵥ (exponents hζ hk j - exponents hζ hk (-j)) := by
    rw [sub_dotProduct, ← dotProduct_mulVec, hM, dotProduct_sub]
  refine fourier_eq_one _ ℓ (Equiv.neg (Fin k)) (fun j => ?_)
    (by rw [Fintype.card_fin]; omega) ?_
  · rw [Equiv.neg_apply, hℓ, hℓ, neg_neg, dotProduct_sub, dotProduct_sub]
    ring
  · apply Finset.card_le_one.mpr
    have key (x : Fin k) (hx : ℓ ⬝ᵥ exponents hζ hk x = 0) : x = 0 := by
      by_contra hne
      exact ht ⟨x, hne⟩ ((hℓ x).symm.trans hx)
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rw [key i hi, key j hj]

/-! ### The headline theorem -/

/-- For every `k ≥ 1`, `F_k` takes the value `1` on the unit torus. -/
theorem exists_fourier_eq_one (hk : 0 < k) (hζ : IsPrimitiveRoot ζ k) :
    ∃ x, fourier (exponents hζ hk) x = 1 := by
  rcases Nat.even_or_odd k with he | ho
  · exact even_case hζ hk he
  · by_cases hk1 : k = 1
    · subst hk1
      exact ⟨0, by rw [fourier_zero]; simp⟩
    · exact odd_case hζ hk ho (by omega)

/-- Elementary proof of the unit-torus intersection: `C_k` contains a point of the unit torus
with `x₀ = -1`. -/
theorem cyclovariety_point_neg_one {k : ℕ} {ζ : ℂ} (hk : 0 < k) (hζ : IsPrimitiveRoot ζ k) :
    ∃ z ∈ cyclovariety hk hζ ∩ unitTorus (Fin (k.totient + 1)), z 0 = -1 := by
  obtain ⟨x, hx⟩ := exists_fourier_eq_one hk hζ
  let z : Fin (k.totient + 1) → ℂ := Fin.cons (-1) (point x)
  have hz : ∀ i, ‖z i‖ = 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [z]
    · simpa [z] using norm_point x j
  refine ⟨z, ⟨⟨fun i hi => ?_, ?_⟩, hz⟩, rfl⟩
  · simpa [hi] using hz i
  · simp [z, laurent_point, hx]

/-- Section 10(iii) with `x₀ = -1`, for the standard primitive root `exp(2πi/k)`. -/
theorem torus_intersection (k : ℕ) (hk : 0 < k) :
    ∃ z ∈ cyclovariety hk (Complex.isPrimitiveRoot_exp k hk.ne') ∩
      unitTorus (Fin (k.totient + 1)), z 0 = -1 :=
  cyclovariety_point_neg_one hk _

end Cyclovariety.Elementary
end
end

section
open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Topology

noncomputable section
namespace Cyclovariety.LogTransfer

/-- On the positive real axis the gamma density at unit rate converts
the Mellin derivative into the logarithmic moment. -/
theorem gamma_integral {a d : ℝ} (ha : 0 < a)
    (hd : HasDerivAt Complex.Gamma (d : ℂ) (a : ℂ)) :
    (∫ x, Real.log x ∂gammaMeasure a 1) = (Real.Gamma a)⁻¹ * d := by
  have h : 0 < (a:ℂ).re := ha
  have hM := Complex.hasDerivAt_GammaIntegral h
  have eq : Complex.GammaIntegral =ᶠ[𝓝 (a:ℂ)] Complex.Gamma := by
    filter_upwards [(Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds h))] with z hz
    exact (Complex.Gamma_eq_integral hz).symm
  have hInt := hM.unique (hd.congr_of_eventuallyEq eq)
  have re : (∫ x : ℝ in Ioi 0, x ^ (a - 1) * (Real.log x * Real.exp (-x))) = d := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,← hInt]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow (show 0 < x from hx).le,
      Complex.ofReal_sub,Complex.ofReal_one]
  rw [gammaMeasure]
  unfold gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_gammaPDFReal a 1).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← re,← integral_Ici_eq_integral_Ioi,← integral_const_mul,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha zero_lt_one _)]
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem (mem_Ici.mpr hx),gammaPDFReal,ite_eq_left hx,one_rpow,one_mul]
    ring
  · simp [gammaPDFReal,hx,indicator_of_notMem]

/-- Shape-one squared radius of a circular complex standard Gaussian. -/
theorem log_gamma_one :
    (∫ x, Real.log x ∂gammaMeasure 1 1) = -Real.eulerMascheroniConstant := by
  have h := gamma_integral (d:= -Real.eulerMascheroniConstant) zero_lt_one
    (by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using Complex.hasDerivAt_Gamma_one)
  simpa using h

/-- The square of a real standard Gaussian divided by two has shape one half. -/
theorem log_gamma_half :
    (∫ x, Real.log x ∂gammaMeasure (1/2) 1) =
      -(Real.eulerMascheroniConstant + 2*Real.log 2) := by
  have h := gamma_integral (a:=1/2) (d:= -Real.sqrt Real.pi *
    (Real.eulerMascheroniConstant + 2*Real.log 2)) one_half_pos
    (by simpa only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]
      using Complex.hasDerivAt_Gamma_one_half)
  rw [h, Real.Gamma_one_half_eq]
  field_simp

end Cyclovariety.LogTransfer
end
end

section
open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Topology
noncomputable section
namespace Cyclovariety.LogTransfer

def clip (q y : ℝ) : ℝ := max (-q) (min q y)

theorem clip_le_abs {q : ℝ} (hq : 0 ≤ q) (y : ℝ) : ‖clip q y‖ ≤ ‖y‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  refine ⟨le_max_of_le_right (le_min ?_ (neg_abs_le y)), max_le ?_ ((min_le_right _ _).trans (le_abs_self _))⟩
  · linarith [abs_nonneg y]
  · linarith [abs_nonneg y]

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → ℝ} {g : Ω' → ℝ}

theorem clip_converges (hf : Integrable f μ) :
    Tendsto (fun k : ℕ => ∫ x, clip (Real.log k / 2) (f x) ∂μ)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) ?_ hf.norm ?_ ?_
  · intro k
    exact (show Continuous (clip (Real.log k / 2)) by unfold clip; fun_prop).comp_aestronglyMeasurable hf.aestronglyMeasurable
  · intro k
    have h : 0 ≤ Real.log k := by
      cases k with
      | zero => simp
      | succ n => exact Real.log_nonneg (by simp)
    exact Eventually.of_forall fun x => clip_le_abs (by linarith) (f x)
  · apply Eventually.of_forall
    intro x
    have ht : Tendsto (fun k : ℕ => Real.log k / 2) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (eventually_ge_atTop |f x|)] with k hk
    obtain ⟨lo, hi⟩ := abs_le.mp hk
    exact (show clip _ _ = f x by rw [clip,min_eq_right hi,max_eq_right lo]).symm

/-- Layer-cake comparison in logarithmic coordinates, on an arbitrary pair of
probability spaces. Only thresholds in the finite positive window are needed. -/
theorem bounded_comparison [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf : Integrable f μ) (hg : Integrable g ν)
    {M δ : ℝ} (hM : 0 ≤ M)
    (bf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (bg : ∀ x, 0 ≤ g x ∧ g x ≤ M)
    (tails : ∀ t ∈ Ioc 0 M, |μ.real {x | t ≤ f x} - ν.real {x | t ≤ g x}| ≤ δ) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂ν)| ≤ δ * M := by
  have at₁ : Antitone fun t => μ.real {x | t ≤ f x} :=
    fun _ _ h => measureReal_mono (fun _ hx => h.trans hx)
  have at₂ : Antitone fun t => ν.real {x | t ≤ g x} :=
    fun _ _ h => measureReal_mono (fun _ hx => h.trans hx)
  rw [hf.integral_eq_integral_Ioc_meas_le (M:=M) (Eventually.of_forall fun x => (bf x).1)
       (Eventually.of_forall fun x => (bf x).2),
      hg.integral_eq_integral_Ioc_meas_le (M:=M) (Eventually.of_forall fun x => (bg x).1)
       (Eventually.of_forall fun x => (bg x).2),
      ← integral_sub at₁.intervalIntegrable.1 at₂.intervalIntegrable.1, ← Real.norm_eq_abs]
  have : IsFiniteMeasure (volume.restrict (Ioc 0 M)) := by infer_instance
  refine (norm_integral_le_of_norm_le_const (C:=δ) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact tails t ht
  · simp [measureReal_restrict_apply,Real.volume_real_Ioc,max_eq_left hM]

def radiusLaw (even : Bool) := gammaMeasure (if even then 1/2 else 1) 1

def logRadius (even : Bool) (x : ℝ) :=
  (Real.log x + (if even then Real.log 2 else 0)) / 2

instance probRadius (b : Bool) : IsProbabilityMeasure (radiusLaw b) :=
  isProbabilityMeasure_gammaMeasure (by split <;> norm_num) zero_lt_one

private theorem log_integrable (b : Bool) : Integrable Real.log (radiusLaw b) := by
  by_contra bad
  have e := integral_undef bad
  have pos := Real.one_half_lt_eulerMascheroniConstant
  have lp := Real.log_pos (show (1:ℝ)<2 by norm_num)
  cases b with
  | false =>
    change (∫ x, Real.log x ∂gammaMeasure 1 1) = 0 at e
    rw [log_gamma_one] at e
    linarith
  | true =>
    change (∫ x, Real.log x ∂gammaMeasure (1/2) 1) = 0 at e
    rw [log_gamma_half] at e
    linarith

theorem radius_integrable (b : Bool) : Integrable (logRadius b) (radiusLaw b) :=
  ((log_integrable b).add (integrable_const _)).div_const _

theorem radius_mean (b : Bool) :
    (∫ x, logRadius b x ∂radiusLaw b) =
    if b then -(Real.eulerMascheroniConstant + Real.log 2)/2 else -Real.eulerMascheroniConstant/2 := by
  have h := log_integrable b
  unfold logRadius
  rw [integral_div,integral_add h (integrable_const _),integral_const]
  simp only [Measure.real,measure_univ, ENNReal.toReal_one, one_smul]
  cases b with
  | false =>
    change ((∫ x, Real.log x ∂gammaMeasure 1 1) + 0)/2 = -Real.eulerMascheroniConstant/2
    rw [log_gamma_one,add_zero]
  | true =>
    change ((∫ x, Real.log x ∂gammaMeasure (1/2) 1) + Real.log 2)/2 =
      -(Real.eulerMascheroniConstant + Real.log 2)/2
    rw [log_gamma_half]
    ring

theorem clip_integrable {q : ℝ} (hq : 0 ≤ q) (hf : Integrable f μ) :
    Integrable (fun x => clip q (f x)) μ :=
  hf.mono ((show Continuous (clip q) by unfold clip; fun_prop).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => clip_le_abs hq (f x))

end Cyclovariety.LogTransfer
end
end

section
open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Topology
noncomputable section
namespace Cyclovariety.LogTransfer

/-- On the lower clipped interval the gamma density is at most 1/√x.
Trade a quarter power against the logarithmic singularity. -/
private def leftEnvelope (t : ℝ) :=
  (Ioo (0:ℝ) t).indicator fun x => (2 * t ^ (1/4 : ℝ)) * x ^ (-3/4 : ℝ)

private theorem left_pos (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    0 ≤ leftEnvelope t x := by
  unfold leftEnvelope
  by_cases h : x ∈ Ioo 0 t
  · rw [indicator_of_mem h]
    positivity
  · rw [indicator_of_notMem h]

private theorem left_small {x t a : ℝ} (ht : t ≤ 1) (h : 0 < x) (l : x < t)
    (ha : 1/2 ≤ a) (ga : 1 ≤ Real.Gamma a) :
    gammaPDFReal a 1 x * ((Real.log t - Real.log x) / 2) ≤ leftEnvelope t x := by
  have tp : 0 < t := h.trans l
  have hx : x ≤ 1 := l.le.trans ht
  have density : gammaPDFReal a 1 x ≤ x ^ (-1/2 : ℝ) := by
    rw [gammaPDFReal,ite_eq_left h.le,one_rpow,one_mul]
    calc
      _ ≤ 1 * x ^ (-1/2 : ℝ) * 1 := by
        apply mul_le_mul _ (Real.exp_le_one_iff.mpr (by linarith)) (by positivity) (by positivity)
        exact mul_le_mul (div_le_one_of_le₀ ga (by linarith))
          (Real.rpow_le_rpow_of_exponent_ge h hx (by linarith)) (by positivity) zero_le_one
      _ = _ := by ring
  have u := Real.log_le_rpow_div (show 0 ≤ t / x by positivity) (show (0:ℝ) < 1/4 by norm_num)
  rw [Real.log_div tp.ne' h.ne', Real.div_rpow tp.le h.le, div_eq_mul_inv (t ^ (1/4 : ℝ))] at u
  rw [leftEnvelope,indicator_of_mem (show x ∈ Ioo 0 t from ⟨h,l⟩)]
  calc
    _ ≤ x ^ (-1/2 : ℝ) * (2 * t ^ (1/4 : ℝ) * (x ^ (1/4 : ℝ))⁻¹) := by
      apply mul_le_mul density _ _ (by positivity)
      · linarith
      · linarith [Real.log_le_log h l.le]
    _ = _ := by
      rw [← Real.rpow_neg h.le]
      rw [show (-3/4:ℝ) = -1/2 + -(1/4) by norm_num, Real.rpow_add h]
      ring

private theorem absolute_error {x t a : ℝ} (ht : t ≤ 1) (tp : 0 < t) (h : 0 < x)
    (ha : 1/2 ≤ a) (ga : 1 ≤ Real.Gamma a) (b : Bool) :
    ‖gammaPDFReal a 1 x * (clip (-Real.log t / 2) (logRadius b x) - logRadius b x)‖ ≤
      leftEnvelope t x + t * (gammaPDFReal a 1 x * x) := by
  have ag : 0 < a := by linarith
  have dp := gammaPDFReal_nonneg ag zero_lt_one x
  have lp := left_pos t x tp h
  have rp : 0 ≤ t * (gammaPDFReal a 1 x * x) := by positivity
  let q := -Real.log t / 2
  let y := logRadius b x
  have qp : 0 ≤ q := by unfold q; linarith [Real.log_nonpos tp.le ht]
  have lo : Real.log x / 2 ≤ y := by
    unfold y logRadius
    split <;> linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  have hi : y ≤ (Real.log x + Real.log 2) / 2 := by
    unfold y logRadius
    split <;> linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg dp]
  by_cases yl : y < -q
  · have small : x < t := by
      apply (Real.log_lt_log_iff h tp).mp
      unfold q at yl
      linarith
    have e : clip q y = -q := max_eq_left ((min_le_right q y).trans yl.le)
    change gammaPDFReal a 1 x * |clip q y - y| ≤ _
    rw [e,abs_of_nonneg (by linarith)]
    apply le_add_of_le_of_nonneg _ rp
    apply le_trans _ (left_small ht h small ha ga)
    exact mul_le_mul_of_nonneg_left (by unfold q; linarith) dp
  by_cases yh : q < y
  · have e : clip q y = q := by
      rw [clip, min_eq_left yh.le, max_eq_right (by linarith)]
    change gammaPDFReal a 1 x * |clip q y - y| ≤ _
    rw [e,abs_of_nonpos (by linarith)]
    apply le_add_of_nonneg_of_le lp
    rw [show t * (gammaPDFReal a 1 x * x) = gammaPDFReal a 1 x * (2*x*t/2) by ring]
    apply mul_le_mul_of_nonneg_left _ dp
    have u := Real.log_le_sub_one_of_pos (show 0 < 2*x*t by positivity)
    rw [Real.log_mul (by positivity) tp.ne',Real.log_mul (by norm_num) h.ne'] at u
    unfold q
    linarith
  have e : clip q y = y := by
    rw [clip, min_eq_right (not_lt.mp yh), max_eq_right (not_lt.mp yl)]
  change gammaPDFReal a 1 x * |clip q y - y| ≤ _
  rw [e,sub_self,abs_zero,mul_zero]
  exact add_nonneg lp rp

private theorem left_area {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ in Ioi 0, leftEnvelope t x) = 8 * Real.sqrt t := by
  have sub : Ioo 0 t ⊆ Ioi 0 := fun _ h => h.1
  unfold leftEnvelope
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right sub,
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    integral_rpow (Or.inl (by norm_num)), show (-3/4:ℝ)+1 = 1/4 by norm_num,
    Real.zero_rpow (by norm_num),sub_zero,Real.sqrt_eq_rpow, show (1/2:ℝ) = 1/4 + 1/4 by norm_num,
    Real.rpow_add ht]
  ring

private theorem right_area {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), gammaPDFReal a 1 x * x) = a := by
  have eq : (∫ x in Ioi (0:ℝ), gammaPDFReal a 1 x * x) =
      (1 / Real.Gamma a) * Real.Gamma (a+1) := by
    rw [Real.Gamma_eq_integral (show 0 < a+1 by linarith), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have xp : 0 < x := hx
    change gammaPDFReal a 1 x * x = 1 / Real.Gamma a * (Real.exp (-x) * x ^ ((a + 1) - 1))
    rw [gammaPDFReal,ite_eq_left xp.le,Real.one_rpow,one_mul,add_sub_cancel_right,
      show x ^ a = x ^ (a-1) * x by rw [← Real.rpow_add_one xp.ne', sub_add_cancel]]
    ring
  rw [eq,Real.Gamma_add_one ha.ne']
  have := Real.Gamma_pos_of_pos ha
  field_simp

private theorem density_integral (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ x, f x ∂gammaMeasure a 1) = ∫ x in Ioi (0:ℝ), gammaPDFReal a 1 x * f x := by
  rw [gammaMeasure]
  unfold gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_gammaPDFReal a 1).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha zero_lt_one _)]
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem (mem_Ici.mpr hx)]
  · simp [gammaPDFReal,hx,indicator_of_notMem]

/-- Quantitative loss in the two gamma laws. The lower envelope contributes
8√t and the upper envelope contributes at most t. -/
theorem truncation_bound (b : Bool) {t : ℝ} (tp : 0 < t) (ht : t ≤ 1) :
    |(∫ x, clip (-Real.log t / 2) (logRadius b x) ∂radiusLaw b) -
      (∫ x, logRadius b x ∂radiusLaw b)| ≤ 9 * Real.sqrt t := by
  let a : ℝ := if b then 1/2 else 1
  have ha : 1/2 ≤ a := by unfold a; split <;> norm_num
  have a1 : a ≤ 1 := by unfold a; split <;> norm_num
  have ap : 0 < a := by linarith
  have ga : 1 ≤ Real.Gamma a := by
    unfold a
    split
    · rw [Real.Gamma_one_half_eq, Real.one_le_sqrt]
      linarith [Real.pi_gt_three]
    · simp
  have hq : 0 ≤ -Real.log t / 2 := by linarith [Real.log_nonpos tp.le ht]
  rw [← integral_sub (clip_integrable hq (radius_integrable b)) (radius_integrable b),
    radiusLaw,density_integral _ ap, ← Real.norm_eq_abs]
  have il : Integrable (leftEnvelope t) (volume.restrict (Ioi 0)) := by
    by_contra neg
    have := integral_undef neg
    rw [left_area tp] at this
    exact (show 0 < 8 * Real.sqrt t by positivity).ne' this
  have ir : Integrable (fun x => gammaPDFReal a 1 x * x) (volume.restrict (Ioi 0)) := by
    by_contra neg
    have := integral_undef neg
    rw [right_area ap] at this
    exact ap.ne' this
  apply le_trans (norm_integral_le_of_norm_le (il.add (ir.const_mul t)) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add il (ir.const_mul t),left_area tp,integral_const_mul, right_area ap]
    have lt : t ≤ Real.sqrt t := by nlinarith [Real.sq_sqrt tp.le, Real.sqrt_nonneg t]
    nlinarith
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact absolute_error ht tp hx ha ga b

end Cyclovariety.LogTransfer
end
end

section
noncomputable section
namespace Cyclovariety.LogTransfer
open MeasureTheory UnitAddTorus Finset Complex
open scoped ComplexConjugate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {ι d : Type*} [Fintype d]

private theorem weighted_pair (S : Finset ι) (a : ι → ℂ) (v : ι → d → ℤ)
    [DecidableEq (d → ℤ)] :
    (∫ x : UnitAddTorus d, ((‖∑ p ∈ S, a p * mFourier (v p) x‖ ^ 2 : ℝ) : ℂ)) =
      ∑ p ∈ S, ∑ q ∈ S, if v p = v q then a p * conj (a q) else 0 := by
  classical
  have pair (u w : d → ℤ) :
      (∫ x : UnitAddTorus d, mFourier u x * conj (mFourier w x)) =
        if u=w then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d:=d))) w u
    simpa only [ContinuousMap.inner_toLp, eq_comm] using h
  let g (p : ι) (x : UnitAddTorus d) := a p * mFourier (v p) x
  have gc (p : ι) : Continuous (g p) := continuous_const.mul (mFourier _).continuous
  have gi (p q : ι) : Integrable (fun x => g p x * conj (g q x)) :=
    ((gc p).mul (continuous_conj.comp (gc q))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ x : UnitAddTorus d, ((‖∑ p ∈ S, g p x‖ ^ 2 : ℝ) : ℂ)) = _
  simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum]
  simp_rw [sum_mul]
  simp_rw [mul_sum]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => gi p q))]
  apply sum_congr rfl
  intro p _
  rw [integral_finsetSum _ (fun q _ => gi p q)]
  apply sum_congr rfl
  intro q _
  have point (x : UnitAddTorus d) : g p x * conj (g q x) =
      a p * conj (a q) * (mFourier (v p) x * conj (mFourier (v q) x)) := by
    simp only [g, map_mul]
    ring
  simp_rw [point]
  rw [integral_const_mul,pair]
  split <;> simp

abbrev SignedPair := (ℂ × ℂ) × (Bool × Bool)

/-- Parseval bound for a centered covariance entry expanded into signed pairs.
Two roots with their signs specify a term. The representation can use any
integral basis as long as equal frequencies have equal sums in the plane. -/
theorem signed_covariance_bound (S : Finset SignedPair) (a : SignedPair → ℂ)
    (v : SignedPair → d → ℤ) (k M : ℕ) (size : S.card ≤ 4*k*M)
    (unit : ∀ p ∈ S, ‖p.1.1‖ = 1 ∧ ‖p.1.2‖ = 1)
    (nz : ∀ p ∈ S, p.1.1 + p.1.2 ≠ 0)
    (sound : ∀ p ∈ S, ∀ q ∈ S, v p = v q → p.1.1 + p.1.2 = q.1.1 + q.1.2)
    (coeff : ∀ p ∈ S, ‖a p‖ ≤ 1) :
    (∫ x : UnitAddTorus d, ‖∑ p ∈ S, a p * mFourier (v p) x‖ ^ 2) ≤ 32*k*M := by
  classical
  have row (p : SignedPair) (hp : p ∈ S) :
      ‖∑ q ∈ S, if v p = v q then a p * conj (a q) else 0‖ ≤ 8 := by
    rw [← sum_filter]
    let T := S.filter fun q => v p = v q
    have c : T.card ≤ 8 := by
      apply signed_multiplicity T (nz p hp)
      intro q hq
      obtain ⟨h,e⟩ := mem_filter.mp hq
      exact ⟨(unit q h).1, (unit q h).2,(sound p hp q h e).symm⟩
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _q ∈ T, (1:ℝ) := by
        apply sum_le_sum
        intro q hq
        rw [norm_mul, RCLike.norm_conj]
        simpa using mul_le_mul (coeff p hp) (coeff q (mem_filter.mp hq).1) (norm_nonneg _) zero_le_one
      _ ≤ _ := by simpa using c
  have est := weighted_pair S a v
  rw [integral_complex_ofReal] at est
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs, ← Complex.norm_real, est]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p ∈ S, (8:ℝ) := sum_le_sum row
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      have h : (S.card : ℝ) ≤ 4*k*M := by exact_mod_cast size
      linarith

end Cyclovariety.LogTransfer
end
end

section
noncomputable section
namespace Cyclovariety.LogTransfer
open MeasureTheory UnitAddTorus Set Filter Real HaarMoments
open scoped Topology
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def F (k : ℕ) (hk : 0 < k) : UnitAddTorus (Fin k.totient) → ℂ :=
  characterSum (exponents (Complex.isPrimitiveRoot_exp k hk.ne') hk)

theorem F_le {k : ℕ} (hk : 0 < k) (x : UnitAddTorus (Fin k.totient)) : ‖F k hk x‖ ≤ k := by
  unfold F characterSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin k, (1:ℝ) := Finset.sum_le_sum fun _ _ =>
      (ContinuousMap.norm_coe_le_norm _ x).trans_eq mFourier_norm
    _ = _ := by simp

def parity (k : ℕ) := decide (Even k)

/-- The logarithmic transfer uses a bound on the radii of the actual
character sum. The reference radius is the square root of a unit-rate
gamma variable, scaled by √2 in the even case. -/
def BallEstimate (C : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ hk : 0 < k, ∀ r : ℝ, 0 < r →
    |volume.real {x | r * Real.sqrt k ≤ ‖F k hk x‖} -
      (radiusLaw (parity k)).real {x | r ≤ Real.exp (logRadius (parity k) x)}| ≤
      C * (boxBound k / Real.sqrt k)

theorem gap_integral {k : ℕ} (hk : 0 < k) {δ : ℝ}
    (balls : ∀ r : ℝ, 0 < r →
      |volume.real {x | r * Real.sqrt k ≤ ‖F k hk x‖} -
        (radiusLaw (parity k)).real {x | r ≤ Real.exp (logRadius (parity k) x)}| ≤ δ) :
    |conductorMahler k - Real.log k / 2 -
      (∫ x, clip (Real.log k / 2) (logRadius (parity k) x) ∂radiusLaw (parity k))| ≤
        δ * Real.log k := by
  let q := Real.log k / 2
  let ν := radiusLaw (parity k)
  let g := logRadius (parity k)
  let f (x : UnitAddTorus (Fin k.totient)) := Real.log (max 1 ‖F k hk x‖)
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have kl := Real.log_nonneg k1
  have qp : 0 ≤ q := by exact div_nonneg kl (by norm_num)
  have q2 : q + q = Real.log k := by unfold q; ring
  have fc : Continuous (F k hk) := by
    unfold F characterSum
    exact continuous_finsetSum _ fun j _ => (mFourier _).continuous
  have hc : Continuous f := (continuous_const.max fc.norm).log fun x =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hf : Integrable f := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun x => clip q (g x)) ν :=
    clip_integrable qp (radius_integrable (parity k))
  have hg : Integrable (fun x => clip q (g x) + q) ν := hi.add (integrable_const q)
  have bf (x : UnitAddTorus (Fin k.totient)) : 0 ≤ f x ∧ f x ≤ Real.log k :=
    ⟨Real.log_nonneg (le_max_left _ _), Real.log_le_log (by positivity) (max_le k1 (F_le hk x))⟩
  have bg (x : ℝ) : 0 ≤ clip q (g x) + q ∧ clip q (g x) + q ≤ Real.log k := by
    have h : -q ≤ clip q (g x) := le_max_left _ _
    have h' : clip q (g x) ≤ q := max_le (by linarith) (min_le_left _ _)
    constructor <;> linarith
  have tails (t : ℝ) (ht : t ∈ Ioc 0 (Real.log k)) :
      |volume.real {x | t ≤ f x} - ν.real {x | t ≤ clip q (g x) + q}| ≤ δ := by
    have e : Real.exp q = Real.sqrt k := by
      rw [show q = Real.log (Real.sqrt k) from (Real.log_sqrt (by positivity)).symm,
        Real.exp_log (by positivity)]
    specialize balls (Real.exp (t-q)) (Real.exp_pos _)
    have e₁ : {x | t ≤ f x} = {x | Real.exp (t-q) * Real.sqrt k ≤ ‖F k hk x‖} := by
      ext x
      change t ≤ Real.log (max 1 ‖F k hk x‖) ↔ _
      rw [← e,← Real.exp_add,sub_add_cancel,← Real.exp_le_exp, Real.exp_log (by positivity),
        le_max_iff, or_iff_right (not_le.mpr (Real.one_lt_exp_iff.mpr ht.1))]
      rfl
    have e₂ : {x | t ≤ clip q (g x) + q} = {x | Real.exp (t-q) ≤ Real.exp (g x)} := by
      ext x
      simp only [mem_ofPred_eq,clip,← sub_le_iff_le_add,le_max_iff,le_min_iff,Real.exp_le_exp]
      constructor
      · rintro (h|h)
        · linarith [ht.1]
        · exact h.2
      · exact fun h => Or.inr ⟨by linarith [ht.2],h⟩
    rw [e₁,e₂]
    exact balls
  have est := bounded_comparison hf hg kl bf bg tails
  rw [integral_add hi (integrable_const q), integral_const] at est
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at est
  rw [conductorMahler,dite_eq_left hk,logMahler_eq_haar]
  change |(∫ x, f x) - q - (∫ x, clip q (g x) ∂ν)| ≤ δ * Real.log k
  rw [sub_sub,add_comm q]
  exact est

theorem clip_limit :
    Tendsto (fun k : ℕ => (∫ x, clip (Real.log k / 2) (logRadius (parity k) x) ∂radiusLaw (parity k)) -
      parityTerm Real.eulerMascheroniConstant k) atTop (𝓝 0) := by
  have h (b : Bool) := (clip_converges (radius_integrable b)).sub_const
    (∫ x, logRadius b x ∂radiusLaw b)
  simp only [sub_self, radius_mean] at h
  apply tendsto_def.mpr
  intro s hs
  filter_upwards [h true hs, h false hs] with k ht hf
  by_cases e : Even k
  · simpa only [Set.mem_preimage,parity,decide_eq_true e,parityTerm,ite_eq_left e,ite_true] using ht
  · simpa only [Set.mem_preimage,parity,decide_eq_false e,parityTerm,ite_eq_right e,Bool.false_eq_true,ite_false] using hf

/-- Jensen, integrability, Gaussian logarithmic constants, truncation and passage to
all conductors with their correct parity. Only the radial estimate is assumed. -/
theorem asymptotic_of_balls {C : ℝ} (balls : BallEstimate C) :
    Tendsto (fun k : ℕ => conductorMahler k - Real.log k / 2 -
      parityTerm Real.eulerMascheroniConstant k) atTop (𝓝 0) := by
  have err : Tendsto (fun k : ℕ => conductorMahler k - Real.log k / 2 -
      (∫ x, clip (Real.log k / 2) (logRadius (parity k) x) ∂radiusLaw (parity k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have h0 := box_tends_to_zero.const_mul C
    rw [mul_zero] at h0
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop 1, balls] with k hk h
    rw [← mul_assoc]
    exact gap_integral hk (h hk)
  have h := err.add clip_limit
  rw [zero_add] at h
  exact h.congr (fun _ => sub_add_sub_cancel _ _ _)

end Cyclovariety.LogTransfer
end
end

section
open MeasureTheory Filter Real
noncomputable section
namespace Cyclovariety.LogTransfer
open HaarMoments

/-- Uniform all-conductor error, with explicit dependence on the constant
in the radial approximation. The numerical 9 comes from truncation. -/
theorem quantitative_of_balls {C : ℝ} (balls : BallEstimate C) :
    ∀ᶠ k : ℕ in atTop,
      |conductorMahler k - Real.log k / 2 - parityTerm Real.eulerMascheroniConstant k| ≤
        (C * boxBound k * Real.log k + 9) / Real.sqrt k := by
  filter_upwards [eventually_ge_atTop 1, balls] with k hk h
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₂ := truncation_bound (parity k) (inv_pos.mpr kp) (inv_le_one_of_one_le₀ h1)
  have eq : (∫ x, logRadius (parity k) x ∂radiusLaw (parity k)) =
      parityTerm Real.eulerMascheroniConstant k := by
    rw [radius_mean, parity, parityTerm]
    simp
  rw [Real.log_inv, neg_neg, Real.sqrt_inv, eq, ← div_eq_mul_inv] at h₂
  have h₁ := gap_integral hk (h hk)
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

end Cyclovariety.LogTransfer
end
end

section
noncomputable section
open MeasureTheory UnitAddTorus Set Filter
namespace Cyclovariety.LogTransfer
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {d : Type*} [Fintype d] {k M : ℕ}

/-- A centered entry of a conditional second-moment matrix, recorded by
its signed-pair expansion in the original character variable. -/
structure Expansion (d : Type*) (k M : ℕ) where
  S : Finset SignedPair
  a : SignedPair → ℂ
  v : SignedPair → d → ℤ
  size : S.card ≤ 4*k*M
  unit : ∀ p ∈ S, ‖p.1.1‖ = 1 ∧ ‖p.1.2‖ = 1
  nz : ∀ p ∈ S, p.1.1 + p.1.2 ≠ 0
  sound : ∀ p ∈ S, ∀ q ∈ S, v p = v q → p.1.1 + p.1.2 = q.1.1 + q.1.2
  coeff : ∀ p ∈ S, ‖a p‖ ≤ 1

def Expansion.value (e : Expansion d k M) (x : UnitAddTorus d) :=
  ∑ p ∈ e.S, e.a p * mFourier (e.v p) x

theorem Expansion.continuous (e : Expansion d k M) : Continuous e.value :=
  continuous_finsetSum _ fun _p _ => continuous_const.mul (mFourier _).continuous

theorem Expansion.mean (e : Expansion d k M) (hk : 0 < k) (hm : 0 < M) :
    (∫ x : UnitAddTorus d, ‖e.value x‖) ≤ 6 * M * Real.sqrt k := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have mp : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  have sp : 0 < Real.sqrt k := Real.sqrt_pos.mpr kp
  have vn : Integrable (fun x => ‖e.value x‖) :=
    e.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have vs : Integrable (fun x => ‖e.value x‖ ^ 2) :=
    (e.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : (∫ x, ‖e.value x‖ ^ 2) ≤ 32 * k * M :=
    signed_covariance_bound e.S e.a e.v k M e.size e.unit e.nz e.sound e.coeff
  have point : (∫ x, 12 * Real.sqrt k * ‖e.value x‖)
      ≤ ∫ x, ‖e.value x‖ ^ 2 + 36 * (k:ℝ) := by
    apply integral_mono (vn.const_mul _) (vs.add (integrable_const _))
    intro x
    change 12 * Real.sqrt k * ‖e.value x‖ ≤ ‖e.value x‖ ^ 2 + 36 * (k:ℝ)
    nlinarith [sq_nonneg (‖e.value x‖ - 6*Real.sqrt k), Real.sq_sqrt kp.le]
  rw [integral_const_mul, integral_add vs (integrable_const _), integral_const] at point
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at point
  apply le_of_mul_le_mul_left _ (show 0 < 12 * Real.sqrt k by positivity)
  rw [show 12 * Real.sqrt k * (6 * (M:ℝ) * Real.sqrt k) = 72*k*M by
        rw [show 12 * Real.sqrt k * (6 * (M:ℝ) * Real.sqrt k) =
          72 * (Real.sqrt k)^2 * M by ring, Real.sq_sqrt kp.le]]
  nlinarith

def deviation (e : Fin 3 → Expansion d k M) (x : UnitAddTorus d) :=
  ∑ i, ‖(e i).value x‖

theorem deviation_mean (e : Fin 3 → Expansion d k M) (hk : 0 < k) (hm : 0 < M) :
    (∫ x, deviation e x) ≤ 18 * M * Real.sqrt k := by
  unfold deviation
  rw [integral_finsetSum _ (fun i _ =>
    (e i).continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply le_trans (Finset.sum_le_sum fun i _ => (e i).mean hk hm)
  simp
  exact le_of_eq (by ring)
end Cyclovariety.LogTransfer
end

noncomputable section
open MeasureTheory UnitAddTorus Set Filter
namespace Cyclovariety.LogTransfer
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {d : Type*} [Fintype d] {k M n : ℕ}

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- Averaging any continuous family of twists preserves the law of a Haar
character. In particular no choice of coordinates on a fiber affects it. -/
theorem twist_probability (u : UnitAddTorus (Fin n) → UnitAddTorus d) (cu : Continuous u)
    (s : Set (UnitAddTorus d)) (hs : MeasurableSet s) :
    Integrable (fun x : UnitAddTorus d => volume.real {z | x + u z ∈ s}) ∧
    (∫ x : UnitAddTorus d, volume.real {z | x + u z ∈ s}) = volume.real s := by
  let f (x : UnitAddTorus d) (z : UnitAddTorus (Fin n)) := s.indicator (1 : UnitAddTorus d → ℝ) (x + u z)
  have hf : Integrable (Function.uncurry f) (volume.prod volume) := by
    let t : Set (UnitAddTorus d × UnitAddTorus (Fin n)) := {p | p.1 + u p.2 ∈ s}
    have mt : MeasurableSet t := hs.preimage (continuous_fst.add (cu.comp continuous_snd)).measurable
    have eq : Function.uncurry f = t.indicator (fun _ => (1:ℝ)) := by
      ext p
      by_cases h : p.1 + u p.2 ∈ s <;> simp [Function.uncurry, f,t, h]
    rw [eq]
    exact (integrable_const _).indicator mt
  have fix (x : UnitAddTorus d) : volume.real {z | x + u z ∈ s} = ∫ z, f x z := by
    have mt : MeasurableSet {z | x + u z ∈ s} := hs.preimage (continuous_const.add cu).measurable
    rw [← integral_indicator_one mt]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : x + u z ∈ s <;> simp [f,h]
  simp_rw [fix]
  refine ⟨hf.integral_prod_left, ?_⟩
  rw [integral_integral_swap hf]
  have yz (z : UnitAddTorus (Fin n)) : (∫ x, f x z) = volume.real s :=
    (integral_add_right_eq_self (s.indicator (1 : UnitAddTorus d → ℝ)) (u z)).trans
      (integral_indicator_one hs)
  simp_rw [yz]
  simp

theorem average_good_event {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hk : 0 < k) (hm : 0 < M)
    (e : Fin 3 → Expansion d k M) (g : UnitAddTorus d → ℝ)
    (ig : Integrable g) (bg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (good : ∀ x, deviation e x ≤ k / (64:ℝ) →
      |g x - p| ≤ A * (M / Real.sqrt k) + (B / k) * deviation e x) :
    |(∫ x, g x) - p| ≤ (A + 18 * (B + 64)) * (M / Real.sqrt k) := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have sp : 0 < Real.sqrt k := Real.sqrt_pos.mpr kp
  have idev : Integrable (deviation e) :=
    (show Continuous (deviation e) from continuous_finsetSum _ fun i _ =>
      (e i).continuous.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have idm := idev.const_mul ((B+64)/k)
  have ip : (∫ _x : UnitAddTorus d, p) = p := by simp
  rw [← ip, ← integral_sub ig (integrable_const _)]
  apply abs_integral_le_integral_abs.trans
  apply le_trans (integral_mono (ig.sub (integrable_const p)).abs
    ((integrable_const (A*(M / Real.sqrt k))).add idm) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) idm, integral_const_mul ((B+64)/k), integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (deviation_mean e hk hm)
      (show (0:ℝ) ≤ (B+64)/k by positivity)) _)
    apply le_of_eq
    rw [add_mul A]
    congr 1
    have eq : (B+64)/(k:ℝ) * (18 * M * Real.sqrt k) =
        18 * (B+64) * (M / Real.sqrt k) * ((Real.sqrt k)^2 / k) := by
      field_simp
    rw [eq, Real.sq_sqrt kp.le, div_self kp.ne', mul_one]
  · intro x
    change |g x - p| ≤ A * (M / Real.sqrt k) + ((B + 64) / k) * deviation e x
    have nn : 0 ≤ deviation e x := Finset.sum_nonneg fun i _ => norm_nonneg _
    by_cases h : deviation e x ≤ k / (64:ℝ)
    · exact (good x h).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) kp.le) nn) _)
    apply le_trans (b:=(1:ℝ)) (abs_le.mpr ⟨by linarith [(bg x).1], by linarith [(bg x).2]⟩)
    apply le_add_of_nonneg_of_le (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ kp]
    nlinarith
end Cyclovariety.LogTransfer
end

noncomputable section
open MeasureTheory UnitAddTorus Set Filter
namespace Cyclovariety.LogTransfer
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {k : ℕ}

/-- The two coordinate projections and the diagonal unit projection. -/
def sqProjection (i : Fin 3) (z : ℂ) : ℝ :=
  if i = 0 then z.re ^ 2 else if i = 1 then z.im ^ 2 else (z.re + z.im)^2 / 2

def conditionalGap {n : ℕ} (hk : 0 < k)
    (u : UnitAddTorus (Fin n) → UnitAddTorus (Fin k.totient))
    (i : Fin 3) (x : UnitAddTorus (Fin k.totient)) :=
  (∫ z, sqProjection i (F k hk (x + u z))) - ∫ y, sqProjection i (F k hk y)

/-- It suffices to compare the conditional law on fibers with small
covariance error. The remaining inputs include the construction of the
twists, their signed expansions and the conditional Gaussian comparison. -/
def FiberEstimate (A B : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ hk : 0 < k, ∃ (n : ℕ)
    (u : UnitAddTorus (Fin n) → UnitAddTorus (Fin k.totient))
    (e : Fin 3 → Expansion (Fin k.totient) k (3^k.primeFactors.card)),
    Continuous u ∧
    (∀ i x, (e i).value x = (conditionalGap hk u i x : ℂ)) ∧
    ∀ r : ℝ, 0 < r → ∀ x : UnitAddTorus (Fin k.totient),
      (∑ i, |conditionalGap hk u i x|) ≤ k / (64:ℝ) →
      |volume.real {z | r * Real.sqrt k ≤ ‖F k hk (x + u z)‖} -
        (radiusLaw (parity k)).real {z | r ≤ Real.exp (logRadius (parity k) z)}| ≤
        A * (boxBound k / Real.sqrt k) + (B / k) * ∑ i, |conditionalGap hk u i x|

theorem balls_of_fibers {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (h : FiberEstimate A B) :
    BallEstimate (A + 18 * (B + 64)) := by
  filter_upwards [h] with k hf
  intro hk r hr
  obtain ⟨n,u,e,cu,coeff,good⟩ := hf hk
  have fc : Continuous (F k hk) := by
    unfold F HaarMoments.characterSum
    exact continuous_finsetSum _ fun _ _ => (mFourier _).continuous
  let s := {x | r * Real.sqrt k ≤ ‖F k hk x‖}
  let p := (radiusLaw (parity k)).real {z | r ≤ Real.exp (logRadius (parity k) z)}
  have hs : MeasurableSet s := measurableSet_le measurable_const fc.norm.measurable
  obtain ⟨ig,law⟩ := twist_probability u cu s hs
  have eq (x) : deviation e x = ∑ i, |conditionalGap hk u i x| := by
    simp only [deviation,coeff,Complex.norm_real,Real.norm_eq_abs]
  have be := average_good_event ha hb hk (by positivity : 0 < 3^k.primeFactors.card) e _
    ig (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) p measureReal_nonneg measureReal_le_one
  have mass : ((3^k.primeFactors.card:ℕ):ℝ) = boxBound k := by simp [boxBound]
  rw [law,mass] at be
  apply be
  intro x hsmall
  rw [eq] at hsmall ⊢
  exact good r hr x hsmall

theorem quantitative_of_fibers {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (h : FiberEstimate A B) :
    ∀ᶠ k : ℕ in atTop,
      |HaarMoments.conductorMahler k - Real.log k / 2 - parityTerm Real.eulerMascheroniConstant k| ≤
        ((A + 18 * (B + 64)) * boxBound k * Real.log k + 9) / Real.sqrt k :=
  quantitative_of_balls (balls_of_fibers ha hb h)

end Cyclovariety.LogTransfer
end
end

#print axioms Cyclovariety.LogTransfer.boxBound_fourth
#print axioms Cyclovariety.LogTransfer.box_tends_to_zero
#print axioms Cyclovariety.LogTransfer.window_compare
#print axioms Cyclovariety.LogTransfer.all_conductors
#print axioms Cyclovariety.LogTransfer.chord_unique
#print axioms Cyclovariety.LogTransfer.signed_multiplicity
#print axioms Cyclovariety.CircleLogMean.circle_log_integrable
#print axioms Cyclovariety.CircleLogMean.circle_log_mean
#print axioms Cyclovariety.CircleLogMean.product_log_integrable
#print axioms Cyclovariety.CircleLogMean.product_log_mean
#print axioms Cyclovariety.expand_root
#print axioms Cyclovariety.Supplement.exponents_injective
#print axioms Cyclovariety.HaarMoments.mixed_moment
#print axioms Cyclovariety.HaarMoments.second_moment
#print axioms Cyclovariety.HaarMoments.fourth_moment
#print axioms Cyclovariety.HaarMoments.haar_log_sixth
#print axioms Cyclovariety.HaarMoments.mean_zero
#print axioms Cyclovariety.HaarMoments.second_harmonic
#print axioms Cyclovariety.HaarMoments.covariance
#print axioms Cyclovariety.HaarMoments.logMahler_eq_haar
#print axioms Cyclovariety.HaarMoments.conductor_lower
#print axioms Cyclovariety.HaarMoments.conductor_upper_sharp
#print axioms Cyclovariety.HaarMoments.conductor_upper
#print axioms Cyclovariety.HaarMoments.conductorMahler_tendsto
#print axioms Cyclovariety.HaarMoments.conductor_liminf
#print axioms Cyclovariety.HaarMoments.leastPrimeMultiplier_spec
#print axioms Cyclovariety.HaarMoments.leastPrimeMultiplier_minimal
#print axioms Cyclovariety.HaarMoments.conjecture_9_2_1_pointwise
#print axioms Cyclovariety.Elementary.wave_eq_one
#print axioms Cyclovariety.Elementary.cyclovariety_point_neg_one
#print axioms Cyclovariety.Elementary.torus_intersection
#print axioms Cyclovariety.LogTransfer.log_gamma_one
#print axioms Cyclovariety.LogTransfer.log_gamma_half
#print axioms Cyclovariety.LogTransfer.bounded_comparison
#print axioms Cyclovariety.LogTransfer.radius_integrable
#print axioms Cyclovariety.LogTransfer.radius_mean
#print axioms Cyclovariety.LogTransfer.clip_converges
#print axioms Cyclovariety.LogTransfer.truncation_bound
#print axioms Cyclovariety.LogTransfer.signed_covariance_bound
#print axioms Cyclovariety.LogTransfer.gap_integral
#print axioms Cyclovariety.LogTransfer.clip_limit
#print axioms Cyclovariety.HaarMoments.conjecture_9_2_1
#print axioms Cyclovariety.LogTransfer.asymptotic_of_balls
#print axioms Cyclovariety.LogTransfer.quantitative_of_balls
#print axioms Cyclovariety.LogTransfer.Expansion.mean
#print axioms Cyclovariety.LogTransfer.deviation_mean
#print axioms Cyclovariety.LogTransfer.twist_probability
#print axioms Cyclovariety.LogTransfer.average_good_event
#print axioms Cyclovariety.LogTransfer.balls_of_fibers
#print axioms Cyclovariety.LogTransfer.quantitative_of_fibers

/-!
## Torus derivatives in the cyclotomic embeddings

Each complex embedding supplies two real directions. The mixed second
moments of their weights form a Gram matrix. Its trace and squared norm
control the two quadratic forms in the Stein identity.
-/

noncomputable section
namespace Cyclovariety.Stein
open Complex Finset MeasureTheory UnitAddTorus
open scoped ComplexConjugate
variable {k : ℕ}
abbrev Places (k : ℕ) := ↥(primitiveRoots k ℂ)
abbrev Axis (k : ℕ) := Places k × Bool
abbrev Tor (k : ℕ) := UnitAddTorus (Fin k.totient)
def zeta (k : ℕ) := Complex.exp (2 * Real.pi * I / k)
theorem prim (hk : 0 < k) : IsPrimitiveRoot (zeta k) k :=
  Complex.isPrimitiveRoot_exp k hk.ne'
def v (hk : 0 < k) := exponents (prim hk) hk
def z (hk : 0 < k) (j : Fin k) (x : Tor k) := mFourier (v hk j) x
def scale (b : Bool) (w : ℂ) : ℝ := if b then w.re else w.im
def weight (r : Axis k) (j : Fin k) := scale r.2 (r.1.val ^ j.val)
def gram (i j : Fin k) : ℝ := ∑ r : Axis k, weight r i * weight r j

theorem place (hk : 0 < k) (r : Places k) : IsPrimitiveRoot r.val k :=
  (mem_primitiveRoots hk).mp r.property

theorem degree (hk : 0 < k) : Fintype.card (Places k) = k.totient := by
  rw [Fintype.card_coe, (prim hk).card_primitiveRoots]

theorem place_lift (hk : 0 < k) (r : Places k) :
    ∃ f : Lattice (zeta k) →ₐ[ℤ] ℂ, f (generator (zeta k)) = r.val := by
  let pb := Algebra.adjoin.powerBasis' ((prim hk).isIntegral hk)
  have eq : pb.gen = generator (zeta k) := Algebra.adjoin.powerBasis'_gen _
  have m : minpoly ℤ pb.gen = minpoly ℤ (zeta k) := by
    rw [eq,← minpoly.algebraMap_eq (B':=ℂ) (show Function.Injective
      (algebraMap (Lattice (zeta k)) ℂ) from Subtype.coe_injective)]
    rfl
  have e : Polynomial.aeval r.val (minpoly ℤ pb.gen) = 0 := by
    rw [m, ← Polynomial.cyclotomic_eq_minpoly (prim hk) hk,
      Polynomial.cyclotomic_eq_minpoly (place hk r) hk]
    exact minpoly.aeval _ _
  exact ⟨pb.lift r.val e, by rw [← eq]; exact pb.lift_gen _ e⟩

theorem coordinates (hk : 0 < k) (r : Places k) (j : Fin k) :
    ∑ a, (v hk j a : ℂ) * r.val ^ a.val = r.val ^ j.val := by
  obtain ⟨f,hf⟩ := place_lift hk r
  have h := congrArg f (expand_root (prim hk) hk j)
  simpa only [map_sum,map_mul,map_intCast,map_pow,hf,zsmul_eq_mul,v] using h

def phase (r : Axis k) (i : Fin k.totient) := scale r.2 (r.1.val ^ i.val)
theorem direction (hk : 0 < k) (r : Axis k) (j : Fin k) :
    ∑ a, (v hk j a : ℝ) * phase r a = weight r j := by
  unfold phase weight scale
  cases b : r.2
  · simpa using congrArg Complex.im (coordinates hk r.1 j)
  · simpa using congrArg Complex.re (coordinates hk r.1 j)

theorem gram_form (i j : Fin k) :
    gram i j = (∑ r : Places k, r.val ^ i.val * conj (r.val ^ j.val)).re := by
  rw [gram,Fintype.sum_prod_type,Complex.re_sum]
  apply sum_congr rfl
  intro r _
  simp only [Fintype.sum_bool,weight,scale,ite_true,Bool.false_eq_true,ite_false,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

private theorem unitpow (hk : 0 < k) (r : Places k) (m : ℕ) :
    (r.val ^ m) * conj (r.val ^ m) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,(place hk r).norm'_eq_one hk.ne']
  simp

theorem gram_self (hk : 0 < k) (i : Fin k) : gram i i = k.totient := by
  rw [gram_form]
  simp_rw [unitpow hk]
  simp [(prim hk).card_primitiveRoots]

private theorem orthogonal (hk : 0 < k) (r s : Places k) :
    ∑ j : Fin k, conj (r.val ^ j.val) * s.val ^ j.val =
    if r=s then (k:ℂ) else 0 := by
  split_ifs with eq
  · subst s
    simp_rw [mul_comm (conj _), unitpow hk]
    simp
  have nz : conj r.val * s.val ≠ 1 := by
    intro e
    have u := unitpow hk r 1
    rw [pow_one] at u
    apply eq
    apply Subtype.ext
    calc
      _ = r.val * (conj r.val * s.val) := by rw [e,mul_one]
      _ = _ := by rw [← mul_assoc,u,one_mul]
  simp_rw [map_pow, ← mul_pow]
  rw [Fin.sum_univ_eq_sum_range]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr nz)
  rw [geom_sum_mul,mul_pow, ← map_pow,(place hk r).pow_eq_one,(place hk s).pow_eq_one]
  simp

theorem gram_energy (hk : 0 < k) (i : Fin k) :
    ∑ j, gram i j ^ 2 ≤ (k : ℝ) * k.totient := by
  let f (j : Fin k) := ∑ r : Places k, r.val ^ i.val * conj (r.val ^ j.val)
  have aux (r s : Places k) :
      (∑ j : Fin k, (r.val^i.val * conj (r.val^j.val)) * conj (s.val^i.val * conj (s.val^j.val))) =
      if r=s then (k:ℂ) else 0 := by
    calc
      _ = r.val ^ i.val * conj (s.val ^ i.val) *
          ∑ j : Fin k, conj (r.val ^ j.val) * s.val ^ j.val := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [map_mul,starRingEnd_self_apply]
        ring
      _ = _ := by
        rw [orthogonal hk]; split_ifs with e
        · rw [e, unitpow hk, one_mul]
        · rw [mul_zero]
  have eq : (∑ j, ‖f j‖^2) = (k:ℝ) * k.totient := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,f,map_sum]
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s:=univ (α:=Fin k)) (t:=univ (α:=Places k)),aux]
    simp [(prim hk).card_primitiveRoots]
    ring
  rw [← eq]
  apply sum_le_sum
  intro j _
  rw [gram_form]
  exact sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans_eq (abs_of_nonneg (norm_nonneg _)).symm)

theorem gram_total (hk : 0 < k) :
    ∑ p : Fin k × Fin k, gram p.1 p.2 ^ 2 ≤ (k:ℝ)^2 * k.totient := by
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum fun i _ => gram_energy hk i).trans
  simp
  exact le_of_eq (by ring)
end Cyclovariety.Stein
end
#print axioms Cyclovariety.Stein.gram_total
#print axioms Cyclovariety.Stein.direction

noncomputable section
namespace Cyclovariety.Stein
open MeasureTheory UnitAddTorus Finset Complex
open scoped ComplexConjugate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {ι d : Type*} [Fintype d]

theorem sparse_parseval (S : Finset ι) (a : ι → ℝ) (v : ι → d → ℤ)
    [DecidableEq (d → ℤ)] (mul : ∀ p ∈ S, (S.filter fun q => v p = v q).card ≤ 2) :
    (∫ x : UnitAddTorus d, ‖∑ p ∈ S, (a p : ℂ) * mFourier (v p) x‖ ^ 2) ≤
      2 * ∑ p ∈ S, (a p)^2 := by
  classical
  let f (p q : ι) : ℝ := if v p = v q then a p ^ 2 else 0
  have row : (∑ p ∈ S, ∑ q ∈ S, f p q) ≤ 2 * ∑ p ∈ S, (a p)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    unfold f
    rw [← sum_filter, sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast mul p hp) (sq_nonneg _)
  have h := LogTransfer.weighted_pair S (fun p => (a p:ℂ)) v
  rw [integral_complex_ofReal] at h
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, (f p q + f q p) / 2 := by
      apply sum_le_sum
      intro p _
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro q _
      by_cases e : v p = v q
      · simp only [e,ite_true,f,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs]
        nlinarith [sq_nonneg (|a p| - |a q|), sq_abs (a p), sq_abs (a q)]
      · simp [e, f, Ne.symm e]
    _ ≤ _ := by
      simp_rw [← sum_div,sum_add_distrib]
      have eq : (∑ p ∈ S, ∑ q ∈ S, f q p) = ∑ p ∈ S, ∑ q ∈ S, f p q := sum_comm
      rw [eq]
      linarith

end Cyclovariety.Stein
end
#print axioms Cyclovariety.Stein.sparse_parseval

noncomputable section
namespace Cyclovariety.Stein
open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Topology
variable {a B : ℝ} {f : ℝ → ℝ}

/-!
## Gamma Stein equation

For a centered test f the integrating factor gives a bounded solution
to yg′ + (a − y)g = f. The test is constant near zero. In particular
g extends continuously and yg′ vanishes at zero. These are exactly
the endpoint properties needed in the torus identity.
-/

def ker (a x : ℝ) := x ^ (a-1) * Real.exp (-x)

theorem ker_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ ker a x := by unfold ker; positivity
theorem ker_int (ha : 0 < a) : IntegrableOn (ker a) (Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  have he : (∫ x in Ioi (0:ℝ), ker a x) = Real.Gamma a := by
    rw [Real.Gamma_eq_integral ha]
    simp only [ker,mul_comm]
  exact (Real.Gamma_pos_of_pos ha).ne' (he.symm.trans hz)

theorem weighted_int (ha : 0 < a) (hc : Continuous f) (hb : ∀ x, |f x| ≤ B) :
    IntegrableOn (fun x => ker a x * f x) (Ioi 0) := by
  have h := ker_int ha
  apply (h.mul_const B).mono' (h.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  rw [Pi.mul_apply,norm_mul, Real.norm_eq_abs,abs_of_nonneg (ker_nonneg hx),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb x) (ker_nonneg hx)

theorem weighted_integral (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ x in Ioi (0:ℝ), ker a x * f x) =
      Real.Gamma a * ∫ x, f x ∂gammaMeasure a 1 := by
  rw [gammaMeasure]
  unfold gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_gammaPDFReal a 1).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha zero_lt_one _)]
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem (mem_Ici.mpr hx),gammaPDFReal,ite_eq_left hx,one_rpow,one_mul,ker]
    have := Real.Gamma_pos_of_pos ha
    field_simp
  · simp [gammaPDFReal,hx,indicator_of_notMem]

def low (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, ker a t * f t
def green (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if 0 < x then Real.exp x / x^a * low a f x else f 0 / a

theorem green_deriv (ha : 0 < a) (hc : Continuous f) (hb : ∀ x, |f x| ≤ B)
    {x : ℝ} (hp : 0 < x) : HasDerivAt (green a f) ((f x + (x-a)*green a f x) / x) x := by
  have fi : IntervalIntegrable (fun t => ker a t * f t) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).mpr
      ((weighted_int ha hc hb).mono_set Ioc_subset_Ioi_self)
  have fm : Measurable (fun t => ker a t * f t) := by unfold ker; fun_prop
  have fc : ContinuousAt (fun t => ker a t * f t) x := by
    unfold ker
    exact ((continuousAt_id.rpow_const (p:=a-1) (Or.inl hp.ne')).mul continuousAt_id.neg.rexp).mul hc.continuousAt
  have df : HasDerivAt (low a f) (ker a x * f x) x :=
    intervalIntegral.integral_hasDerivAt_right fi ⟨univ, univ_mem, fm.aestronglyMeasurable⟩ fc
  have rp := Real.rpow_pos_of_pos hp a
  have d := ((Real.hasDerivAt_exp x).div (Real.hasDerivAt_rpow_const
    (p:=a) (Or.inl hp.ne')) rp.ne').fun_mul df
  have eq : green a f =ᶠ[𝓝 x] fun t => Real.exp t/t^a * low a f t := by
    filter_upwards [lt_mem_nhds hp] with t ht
    simp only [green, ite_eq_left ht]
  refine HasDerivAt.congr_of_eventuallyEq ?_ eq
  rw [eq.eq_of_nhds]
  convert d using 1
  simp only [ker,Real.rpow_sub_one hp.ne',Real.exp_neg,Pi.div_apply]
  field_simp
  ring

theorem power_area (ha : 0 < a) {x : ℝ} (hp : 0 < x) :
    (∫ y in Ioc 0 x, y^(a-1)) = x^a / a := by
  rw [← intervalIntegral.integral_of_le hp.le,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

theorem power_int (ha : 0 < a) {x : ℝ} (hp : 0 < x) :
    IntegrableOn (fun y => y^(a-1)) (Ioc 0 x) := by
  by_contra h
  have := integral_undef h
  rw [power_area ha hp] at this
  exact (show 0 < x^a/a by positivity).ne' this

theorem low_abs (ha : 0 < a) (hb : ∀ x, |f x| ≤ B) {x : ℝ} (hp : 0 < x) :
    |green a f x| ≤ Real.exp x * B / a := by
  have bp := (abs_nonneg (f 0)).trans (hb 0)
  have bound : |low a f x| ≤ x^a/a * B := by
    rw [low,intervalIntegral.integral_of_le hp.le,← Real.norm_eq_abs]
    apply le_trans (norm_integral_le_of_norm_le ((power_int ha hp).mul_const B) ?_)
    · rw [integral_mul_const, power_area ha hp]
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
      have tp : 0 < t := ht.1
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ker_nonneg tp)]
      apply mul_le_mul _ (hb _) (abs_nonneg _) (by positivity)
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
  rw [green,ite_eq_left hp,abs_mul,abs_of_pos (by positivity : 0 < Real.exp x / x^a)]
  apply (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ Real.exp x/x^a)).trans_eq
  field_simp

theorem high_abs (ha : 0 < a) (a1 : a ≤ 1) (hc : Continuous f) (hb : ∀ x, |f x| ≤ B)
    (mean : (∫ t, f t ∂gammaMeasure a 1) = 0) {x : ℝ} (hp : 0 < x) :
    |green a f x| ≤ B / x := by
  have bp := (abs_nonneg (f 0)).trans (hb 0)
  have eq : low a f x = -(∫ t in Ioi x, ker a t * f t) := by
    have u : Ioc 0 x ∪ Ioi x = Ioi 0 := by
      ext z
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · rintro (h|h) <;> linarith
      · intro hz; exact (le_or_gt z x).imp (fun e => ⟨hz,e⟩) id
    have ds : Disjoint (Ioc 0 x) (Ioi x) :=
      disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
    have fi := weighted_int ha hc hb
    rw [low,intervalIntegral.integral_of_le hp.le,eq_neg_iff_add_eq_zero,
        ← setIntegral_union ds measurableSet_Ioi (fi.mono_set Ioc_subset_Ioi_self)
          (fi.mono_set (Ioi_subset_Ioi hp.le)),u,weighted_integral ha,mean,mul_zero]
  have bound : |low a f x| ≤ x^(a-1) * Real.exp (-x) * B := by
    rw [eq,abs_neg,← Real.norm_eq_abs]
    apply le_trans (norm_integral_le_of_norm_le
      (((integrableOn_exp_neg_Ioi x).const_mul (x^(a-1))).mul_const B) ?_)
    · rw [integral_mul_const,integral_const_mul,integral_exp_neg_Ioi]
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      have tp : 0 < t := hp.trans ht
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ker_nonneg tp)]
      apply mul_le_mul _ (hb _) (abs_nonneg _) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact Real.rpow_le_rpow_of_nonpos hp (show x < t from ht).le (by linarith)
  rw [green,ite_eq_left hp,abs_mul,abs_of_pos (by positivity : 0 < Real.exp x / x^a)]
  apply (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ Real.exp x/x^a)).trans_eq
  rw [Real.rpow_sub_one hp.ne',Real.exp_neg]
  field_simp

private theorem mass_bounds (ha : 0 < a) {x : ℝ} (hp : 0 < x) :
    1/a ≤ Real.exp x / x^a * (∫ y in Ioc 0 x, ker a y) ∧
    Real.exp x / x^a * (∫ y in Ioc 0 x, ker a y) ≤ Real.exp x / a := by
  have p := power_int ha hp
  have k := (ker_int ha).mono_set (Ioc_subset_Ioi_self (a:=x))
  have w : 0 < Real.exp x / x^a := by positivity
  constructor
  · have lo : (∫ y in Ioc 0 x, y^(a-1) * Real.exp (-x)) ≤ ∫ y in Ioc 0 x, ker a y := by
      apply integral_mono_ae (p.mul_const _) k
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hy.2))
        (Real.rpow_nonneg hy.1.le _)
    rw [integral_mul_const,power_area ha hp, Real.exp_neg] at lo
    apply le_trans _ (mul_le_mul_of_nonneg_left lo w.le)
    exact le_of_eq (by field_simp)
  · have hi : (∫ y in Ioc 0 x, ker a y) ≤ ∫ y in Ioc 0 x, y^(a-1) := by
      apply integral_mono_ae k p
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
      exact mul_le_of_le_one_right (Real.rpow_nonneg hy.1.le _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.1.le))
    rw [power_area ha hp] at hi
    exact (mul_le_mul_of_nonneg_left hi w.le).trans_eq (by field_simp)

theorem green_cont (ha : 0 < a) (hc : Continuous f) (hb : ∀ x, |f x| ≤ B)
    (flat : ∃ u : ℝ, 0 < u ∧ ∀ y, y ≤ u → f y = f 0) : Continuous (green a f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_trichotomy x 0 with neg | zero | pos
  · apply (continuousAt_const (y:=f 0 / a)).congr
    filter_upwards [gt_mem_nhds neg] with t ht
    simp [green,not_lt.mpr ht.le]
  · subst x
    obtain ⟨u,hu,flat⟩ := flat
    have ht : Tendsto (fun x : ℝ => (Real.exp |x| - 1) / a * |f 0|) (𝓝 0) (𝓝 0) := by
      have ct : Continuous fun x : ℝ => (Real.exp |x| - 1) / a * |f 0| := by fun_prop
      simpa using (ct.tendsto 0)
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun x => dist_nonneg) ?_ ht
    · filter_upwards [gt_mem_nhds hu] with y hy
      rw [Real.dist_eq,show green a f 0 = f 0/a by simp [green]]
      by_cases yp : 0 < y
      · have ll : low a f y = (∫ t in Ioc 0 y, ker a t) * f 0 := by
          rw [low, intervalIntegral.integral_of_le yp.le,← integral_mul_const]
          apply setIntegral_congr_fun measurableSet_Ioc
          intro t h
          dsimp only
          rw [flat t (h.2.trans hy.le)]
        have ⟨h1,h2⟩ := mass_bounds ha yp
        rw [green,ite_eq_left yp,ll,← mul_assoc,show f 0/a = (1/a)*f 0 by ring,
          ← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h1)]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        rw [abs_of_pos yp,sub_div]
        linarith
      · rw [green,ite_eq_right yp,sub_self,abs_zero]
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))) ha.le) (abs_nonneg _)

  · exact (green_deriv ha hc hb pos).continuousAt

theorem green_bounds (ha : 1/2 ≤ a) (a1 : a ≤ 1) (hc : Continuous f) (hb : ∀ x, |f x| ≤ B)
    (mean : (∫ t, f t ∂gammaMeasure a 1) = 0) {x : ℝ} (hx : 0 ≤ x) :
    |green a f x| ≤ 6*B ∧ |f x + (x-a) * green a f x| ≤ 7*B := by
  have ap : 0 < a := by linarith
  have bp := (abs_nonneg (f 0)).trans (hb 0)
  suffices H : |green a f x| ≤ 6*B ∧ |x-a| * |green a f x| ≤ 6*B by
    refine ⟨H.1,(abs_add_le _ _).trans ?_⟩
    rw [abs_mul]
    linarith [hb x,H.2]
  by_cases xl : x ≤ 1
  · have gp : |green a f x| ≤ 6*B := by
      by_cases xp : 0 < x
      · apply (low_abs ap hb xp).trans
        rw [div_le_iff₀ ap]
        have e : Real.exp x ≤ 3 := (Real.exp_le_exp.mpr xl).trans (by linarith [Real.exp_one_lt_d9])
        nlinarith
      · rw [green,ite_eq_right xp,abs_div,abs_of_pos ap,div_le_iff₀ ap]
        nlinarith [hb 0]
    exact ⟨gp,(mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨by linarith, by linarith⟩)).trans gp⟩
  · have xp : 0 < x := by linarith
    have bound := high_abs ap a1 hc hb mean xp
    have xb : x * |green a f x| ≤ B := by rw [mul_comm]; exact (le_div_iff₀ xp).mp bound
    have y := abs_nonneg (green a f x)
    rw [abs_of_pos (show 0 < x-a by linarith)]
    constructor <;> nlinarith

end Cyclovariety.Stein
end
#print axioms Cyclovariety.Stein.green_deriv
#print axioms Cyclovariety.Stein.high_abs
#print axioms Cyclovariety.Stein.green_bounds
#print axioms Cyclovariety.Stein.green_cont

noncomputable section
namespace Cyclovariety.Stein
open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate
/-- The class of tests used for radial gamma approximation. No derivative
bound at zero is required, only boundedness of the logarithmic derivative. -/
structure Test (a M : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  cf : Continuous f
  cg : Continuous g
  g0 : f 0 = a * g 0
  dg : ∀ y, 0 < y → HasDerivAt g ((f y + (y-a)*g y) / y) y
  abs_g : ∀ y, 0 ≤ y → |g y| ≤ 6*M
  abs_v : ∀ y, 0 ≤ y → |f y + (y-a)*g y| ≤ 7*M

def radial (h : ℝ) (u : ℂ) := ‖u‖^2 / h

variable {a M h : ℝ}
namespace Test
variable (T : Test a M)
def V (y : ℝ) := T.f y + (y-a)*T.g y
def D (h : ℝ) (u : ℂ) := conj u / u * (T.V (radial h u) : ℂ)
def test (h : ℝ) (u w : ℂ) := w * conj u * (T.g (radial h u) : ℂ)
def out (h : ℝ) (u w b : ℂ) :=
  (b * conj u - w * conj w) * (T.g (radial h u) : ℂ) +
  w^2 * T.D h u - w * conj w * (T.V (radial h u) : ℂ)

theorem V0 : T.V 0 = 0 := by rw [V,T.g0]; ring

theorem D_bound (hp : 0 < h) (u : ℂ) : ‖T.D h u‖ ≤ 7*M := by
  rw [D,norm_mul,norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (T.abs_v (radial h u) (by unfold radial; positivity))
  exact mul_le_of_le_one_left (abs_nonneg _) (div_self_le_one _)

private theorem prod_deriv_zero {u v : ℝ → ℂ} {du : ℂ} {t : ℝ} (dh : HasDerivAt u du t)
    (hz : u t = 0) (cv : ContinuousAt v t) :
    HasDerivAt (fun s => u s * v s) (du * v t) t := by
  rw [hasDerivAt_iff_tendsto_slope] at dh ⊢
  have lim := dh.mul (cv.tendsto.mono_left (nhdsWithin_le_nhds (s:={t}ᶜ)))
  simpa only [slope_fun_def,vsub_eq_sub,hz,zero_mul,sub_zero,smul_mul_assoc] using lim

theorem out_deriv (hp : 0 < h) {u w : ℝ → ℂ} {t : ℝ} {b : ℂ}
    (du : HasDerivAt u (I * w t) t) (dw : HasDerivAt w (I * b) t) :
    HasDerivAt (fun s => T.test h (u s) (w s)) (I * T.out h (u t) (w t) b) t := by
  have dc : HasDerivAt (fun s => conj (u s)) (-I * conj (w t)) t := by
    have l := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t du
    simpa [Function.comp_def] using l
  have cp := dw.fun_mul dc
  let y := fun s => radial h (u s)
  have cy : ContinuousAt y t := (du.continuousAt.norm.pow 2).div_const h
  by_cases zero : u t = 0
  · have cg : ContinuousAt (fun s => (T.g (y s):ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp ((T.cg.continuousAt).comp cy)
    have d := prod_deriv_zero cp (by simp [zero]) cg
    convert d using 1
    · rfl
    simp [out,D,y,zero,radial,V0]
    ring
  let Y := radial h (u t)
  have yp : 0 < Y := div_pos (pow_pos (norm_pos_iff.mpr zero) 2) hp
  have dy := du.norm_sq.div_const h
  have dv := ((T.dg Y yp).comp t dy).ofReal_comp
  have eqn : ((2 * inner ℝ (u t) (I * w t) / h : ℝ) : ℂ) =
      (I * w t * conj (u t) + u t * (-I * conj (w t))) / h := by
    have left := dy.ofReal_comp
    have eq (s : ℝ) : ((‖u s‖^2/h : ℝ) : ℂ) = u s * conj (u s) / h := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_div]
    simp_rw [eq] at left
    exact left.unique ((du.fun_mul dc).div_const _)
  have de := cp.fun_mul dv
  change HasDerivAt (fun s => w s * conj (u s) * (T.g (y s):ℂ)) _ t
  convert de using 1
  · rfl
  change _ = (I * b * conj (u t) + w t * (-I * conj (w t))) * (T.g Y : ℂ) + w t * conj (u t) *
      (((T.V Y / Y : ℝ) * (2 * inner ℝ (u t) (I * w t) / h) : ℝ) : ℂ)
  rw [Complex.ofReal_mul,eqn, Complex.ofReal_div]
  have e : (Y:ℂ) = u t * conj (u t) / h := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_div _ _
  unfold out D
  change I * ((b * conj (u t) - w t * conj (w t)) * (T.g Y:ℂ) + w t ^ 2 * (conj (u t) / u t * (T.V Y:ℂ)) -
    w t * conj (w t) * (T.V Y:ℂ)) = _
  have nz : conj (u t) ≠ 0 := by simpa using zero
  rw [e]
  have hp' : (h : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring
end Test
end Cyclovariety.Stein
end
#print axioms Cyclovariety.Stein.Test.out_deriv

noncomputable section
namespace Cyclovariety.Stein
open Complex MeasureTheory UnitAddTorus Set Filter
open scoped Topology ComplexConjugate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

theorem haar_diff {d : Type*} [Fintype d] (u : ℝ → UnitAddTorus d) (u0 : u 0 = 0)
    (g dg : UnitAddTorus d → ℂ) (cg : Continuous g) (cdg : Continuous dg)
    (diff : ∀ x t, HasDerivAt (fun s => g (x + u s)) (I * dg (x + u t)) t) :
    (∫ x, dg x) = 0 := by
  let H (t : ℝ) (x : UnitAddTorus d) := g (x + u t)
  let H' (t : ℝ) (x : UnitAddTorus d) := I * dg (x + u t)
  have ct (t : ℝ) : Continuous (H t) := cg.comp (continuous_id.add continuous_const)
  have ht : Continuous (H' 0) := continuous_const.mul (cdg.comp (continuous_id.add continuous_const))
  obtain ⟨C,_,hC⟩ := (isCompact_range cdg).isBounded.exists_pos_norm_le
  have h : ∀ᵐ x ∂volume, ∀ t ∈ (univ:Set ℝ), ‖H' t x‖ ≤ C := by
    filter_upwards with x t _
    simp only [H',norm_mul,norm_I,one_mul]
    exact hC _ ⟨_,rfl⟩
  have l := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=H) (F':=H') (x₀:=0) (s:=univ) univ_mem
    (Eventually.of_forall fun t => (ct t).aestronglyMeasurable)
    ((ct 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ht.aestronglyMeasurable h (integrable_const C)
    (Eventually.of_forall fun x t _ => diff x t)).2
  have eq (t) : (∫ x, H t x) = ∫ x, g x := integral_add_right_eq_self _ _
  simp_rw [eq] at l
  have e := l.unique (hasDerivAt_const _ _)
  simp only [H',u0,add_zero,integral_const_mul] at e
  exact (mul_eq_zero.mp e).resolve_left I_ne_zero

theorem radial_cont (h : ℝ) : Continuous (radial h) := by unfold radial; fun_prop
namespace Test
variable {a M h : ℝ} (T : Test a M)
theorem V_cont : Continuous T.V := T.cf.add ((continuous_id.sub continuous_const).mul T.cg)

theorem D_norm (h : ℝ) (u : ℂ) : ‖T.D h u‖ = |T.V (radial h u)| := by
  by_cases e : u = 0
  · simp [e,D,radial,V0]
  rw [D,norm_mul,norm_div,RCLike.norm_conj,div_self (norm_ne_zero_iff.mpr e),
    one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem D_cont (h : ℝ) : Continuous (T.D h) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases e : u = 0
  · subst u
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have h0 : T.D h 0 = 0 := by simp [D]
    simp_rw [h0,dist_zero_right,D_norm]
    simpa only [Function.comp_apply,radial,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      zero_div,V0,abs_zero] using ((T.V_cont.comp (radial_cont h)).abs.tendsto 0)
  · exact ((continuous_conj.continuousAt.div continuousAt_id e).mul
      (Complex.continuous_ofReal.comp (T.V_cont.comp (radial_cont h))).continuousAt)
end Test
end Cyclovariety.Stein
end
#print axioms Cyclovariety.Stein.haar_diff

noncomputable section
namespace Cyclovariety.Stein
open MeasureTheory UnitAddTorus Complex Finset
open scoped ComplexConjugate Topology
variable {k : ℕ}

/-- Move along the real or imaginary component of an archimedean embedding. -/
def shift (r : Axis k) (t : ℝ) : Tor k :=
  fun i => ↑(t * phase r i / (2 * Real.pi) : ℝ)

theorem shift_zero (r : Axis k) : shift r 0 = 0 := by ext; simp [shift]

theorem monomial_add {d : Type*} [Fintype d] (u : d → ℤ) (x y : UnitAddTorus d) :
    mFourier u (x + y) = mFourier u x * mFourier u y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,_root_.fourier_apply,
    smul_add,AddCircle.toCircle_add,Circle.coe_mul,prod_mul_distrib]

theorem z_shift (hk : 0 < k) (j : Fin k) (r : Axis k) (t : ℝ) :
    z hk j (shift r t) = Complex.exp ((t:ℂ) * (weight r j : ℂ) * Complex.I) := by
  simp only [z,mFourier,ContinuousMap.coe_mk,_root_.fourier_apply,shift,
    ← AddCircle.coe_zsmul,AddCircle.toCircle_apply_mk,Circle.coe_exp]
  rw [← Complex.exp_sum, ← direction hk,Complex.ofReal_sum,mul_sum,sum_mul]
  apply congrArg Complex.exp
  apply sum_congr rfl
  intro i _
  have h := Real.pi_ne_zero
  simp only [zsmul_eq_mul]
  push_cast
  field_simp

theorem z_deriv (hk : 0 < k) (j : Fin k) (r : Axis k) (x : Tor k) (t : ℝ) :
    HasDerivAt (fun s => z hk j (x + shift r s))
      (I * (weight r j : ℂ) * z hk j (x + shift r t)) t := by
  have eq (s : ℝ) : z hk j (x + shift r s) =
      z hk j x * Complex.exp ((s:ℂ) * (weight r j : ℂ) * Complex.I) :=
    (monomial_add _ _ _).trans (congrArg (z hk j x * ·) (z_shift hk j r s))
  simp_rw [eq]
  convert (((hasDerivAt_id' t).ofReal_comp.mul_const
    (weight r j : ℂ)).mul_const I).cexp.const_mul (z hk j x) using 1
  push_cast
  ring

def A (hk : 0 < k) (r : Axis k) (x : Tor k) :=
  ∑ j, (weight r j : ℂ) * z hk j x

def B (hk : 0 < k) (r : Axis k) (x : Tor k) :=
  ∑ j, (weight r j : ℂ)^2 * z hk j x

theorem z_cont (hk : 0 < k) (j : Fin k) : Continuous (z hk j) :=
  (mFourier _).continuous

theorem F_cont (hk : 0 < k) : Continuous (LogTransfer.F k hk) :=
  by
    change Continuous (fun x => ∑ j : Fin k, z hk j x)
    exact continuous_finsetSum _ fun j _ => z_cont hk j

theorem A_cont (hk : 0 < k) (r : Axis k) : Continuous (A hk r) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (z_cont hk j)

theorem B_cont (hk : 0 < k) (r : Axis k) : Continuous (B hk r) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (z_cont hk j)

theorem F_deriv (hk : 0 < k) (r : Axis k) (x : Tor k) (t : ℝ) :
    HasDerivAt (fun s => LogTransfer.F k hk (x + shift r s))
      (I * A hk r (x + shift r t)) t := by
  rw [A,mul_sum]
  change HasDerivAt (fun s => ∑ j : Fin k, z hk j (x + shift r s)) _ t
  apply HasDerivAt.fun_sum
  intro j _
  rw [← mul_assoc]
  exact z_deriv hk j r x t

theorem A_deriv (hk : 0 < k) (r : Axis k) (x : Tor k) (t : ℝ) :
    HasDerivAt (fun s => A hk r (x + shift r s))
      (I * B hk r (x + shift r t)) t := by
  rw [B,mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  convert (z_deriv hk j r x t).const_mul (weight r j : ℂ) using 1
  ring

theorem B_sum (hk : 0 < k) (x : Tor k) :
    ∑ r, B hk r x = (k.totient : ℂ) * LogTransfer.F k hk x := by
  change (∑ r : Axis k, ∑ j, (weight r j : ℂ)^2 * z hk j x) =
    _ * ∑ j, z hk j x
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]
  apply congrArg (· * z hk j x)
  simpa only [gram,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,sq] using
    congrArg Complex.ofReal (gram_self hk j)
end Cyclovariety.Stein
end
#print axioms Cyclovariety.Stein.F_deriv
#print axioms Cyclovariety.Stein.B_sum

noncomputable section
namespace Cyclovariety.Stein
open Complex Finset MeasureTheory UnitAddTorus
open scoped ComplexConjugate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {k : ℕ}

def freq (hk : 0 < k) (b : Bool) (p : Fin k × Fin k) :=
  v hk p.1 + if b then v hk p.2 else -v hk p.2
def pair (b : Bool) (p : Fin k × Fin k) : ℂ × ℂ :=
  (zeta k ^ p.1.val, if b then zeta k ^ p.2.val else -zeta k ^ p.2.val)
def nzPairs (hk : 0 < k) (b : Bool) :=
  univ.filter fun p => freq hk b p ≠ 0

theorem pair_inj (hk : 0 < k) (b : Bool) : Function.Injective (pair (k:=k) b) := by
  intro p q e
  apply Prod.ext <;> apply Fin.ext
  · exact (prim hk).pow_inj p.1.isLt q.1.isLt (congrArg Prod.fst e)
  · have h := congrArg Prod.snd e
    apply (prim hk).pow_inj p.2.isLt q.2.isLt
    cases b <;> simpa [pair] using h

theorem pair_unit (hk : 0 < k) (b : Bool) (p : Fin k × Fin k) :
    ‖(pair b p).1‖ = 1 ∧ ‖(pair b p).2‖ = 1 := by
  cases b <;> simp [pair,norm_pow,(prim hk).norm'_eq_one hk.ne']

theorem freq_cast (hk : 0 < k) (b : Bool) (p : Fin k × Fin k) :
    ((↑((powerBasis (prim hk) hk).equivFun.symm (freq hk b p))) : ℂ) =
      (pair b p).1 + (pair b p).2 := by
  cases b <;> simp only [freq,v,exponents,pair,Bool.false_eq_true,ite_false,ite_true,map_add,map_neg,LinearEquiv.symm_apply_apply] <;> simp [generator]

theorem freq_card (hk : 0 < k) (b : Bool) (p : Fin k × Fin k) (hp : p ∈ nzPairs hk b) :
    ((nzPairs hk b).filter fun q => freq hk b p = freq hk b q).card ≤ 2 := by
  classical
  let S := (nzPairs hk b).filter fun q => freq hk b p = freq hk b q
  have ne : (pair b p).1 + (pair b p).2 ≠ 0 := by
    rw [← freq_cast hk]
    intro e
    have h : (powerBasis (prim hk) hk).equivFun.symm (freq hk b p) = 0 := Subtype.ext e
    exact (mem_filter.mp hp).2 ((powerBasis (prim hk) hk).equivFun.symm.injective
      (by rw [h,map_zero]))
  have sub : S.image (pair b) ⊆ {pair b p,(pair b p).swap} := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    have e : (pair b p).1 + (pair b p).2 = (pair b q).1 + (pair b q).2 := by
      rw [← freq_cast hk,← freq_cast hk,(mem_filter.mp hq).2]
    have u := pair_unit hk b p
    have w := pair_unit hk b q
    rw [mem_insert,mem_singleton]
    exact LogTransfer.chord_unique u.1 u.2 w.1 w.2 ne e
  rw [← card_image_of_injective S (pair_inj hk b)]
  exact (card_le_card sub).trans (card_le_two)

def noise (hk : 0 < k) (b : Bool) (x : Tor k) :=
  ∑ p ∈ nzPairs hk b, (gram p.1 p.2 : ℂ) * mFourier (freq hk b p) x

theorem noise_energy (hk : 0 < k) (b : Bool) :
    (∫ x, ‖noise hk b x‖ ^ 2) ≤ 2 * ((k:ℝ)^2 * k.totient) := by
  apply (sparse_parseval (nzPairs hk b) (fun p => gram p.1 p.2)
    (freq hk b) (freq_card hk b)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (gram_total hk)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem noise_cont (hk : 0 < k) (b : Bool) : Continuous (noise hk b) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (mFourier _).continuous

theorem noise_mean (hk : 0 < k) (b : Bool) :
    (∫ x, ‖noise hk b x‖) ≤ 2 * k * Real.sqrt k.totient := by
  have kd : 0 < (k:ℝ) := by exact_mod_cast hk
  have td : 0 < (k.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk
  let u := (k:ℝ) * Real.sqrt k.totient
  have up : 0 < u := by unfold u; positivity
  have ue : u^2 = (k:ℝ)^2 * k.totient := by unfold u; rw [mul_pow,Real.sq_sqrt td.le]
  have hn : Integrable (fun x => ‖noise hk b x‖) :=
    (noise_cont hk b).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Integrable (fun x => ‖noise hk b x‖ ^ 2) :=
    ((noise_cont hk b).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : (∫ x, (2*u)*‖noise hk b x‖) ≤ ∫ x, ‖noise hk b x‖ ^ 2 + u^2 := by
    apply integral_mono (hn.const_mul _) (hs.add (integrable_const _))
    intro x
    change 2*u*‖noise hk b x‖ ≤ ‖noise hk b x‖ ^ 2 + u^2
    nlinarith [sq_nonneg (‖noise hk b x‖ - u)]
  rw [integral_const_mul,integral_add hs (integrable_const _),integral_const] at h
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
  rw [mul_assoc 2 (k:ℝ)]
  change _ ≤ 2*u
  apply le_of_mul_le_mul_left _ (show 0 < 2*u by positivity)
  nlinarith [noise_energy hk b]

end Cyclovariety.Stein
end
#print axioms Cyclovariety.Stein.noise_mean

noncomputable section
namespace Cyclovariety.Stein
open MeasureTheory UnitAddTorus Complex Finset
open scoped ComplexConjugate Topology
variable {k : ℕ}

def raw (hk : 0 < k) (b : Bool) (x : Tor k) : ℂ :=
  ∑ r, A hk r x * (if b then A hk r x else conj (A hk r x))

theorem raw_fourier (hk : 0 < k) (b : Bool) (x : Tor k) :
    raw hk b x = ∑ p : Fin k × Fin k, (gram p.1 p.2:ℂ) * mFourier (freq hk b p) x := by
  have inner (r : Axis k) : A hk r x * (if b then A hk r x else conj (A hk r x)) =
      ∑ p : Fin k × Fin k, (weight r p.1 : ℂ) * weight r p.2 * mFourier (freq hk b p) x := by
    have eq : (if b then A hk r x else conj (A hk r x)) =
        ∑ j, (weight r j : ℂ) * (if b then z hk j x else conj (z hk j x)) := by
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,A,map_sum,map_mul,Complex.conj_ofReal]
    rw [eq,A,Fintype.sum_prod_type,sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    cases b <;> simp only [z,freq,Bool.false_eq_true,ite_false,ite_true,
      mFourier_add,mFourier_neg] <;> ring
  simp only [raw,inner]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_mul,gram,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]

theorem v_inj (hk : 0 < k) : Function.Injective (v hk) :=
  Supplement.exponents_injective (prim hk) hk

theorem gram_anti (hk : 0 < k) (i j : Fin k) (e : v hk j = -v hk i) :
    gram i j = -(k.totient:ℝ) := by
  have aux (r : Axis k) : weight r j = -weight r i := by
    rw [← direction hk r j,e,← direction hk r i]
    simp only [Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib]
  rw [← gram_self hk i]
  simp only [gram,aux,mul_neg,sum_neg_distrib]

/-- The constant Fourier coefficient of the bilinear directional statistic. -/
theorem gram_row (hk : 0 < k) (i : Fin k) (b : Bool) :
    ∑ j, (if freq hk b (i,j) = 0 then (gram i j : ℂ) else 0) =
      if b then (if Even k then -(k.totient:ℂ) else 0) else (k.totient:ℂ) := by
  cases b
  · have cond (j : Fin k) : freq hk false (i,j) = 0 ↔ i = j := by
      simp only [freq,Bool.false_eq_true,ite_false,← sub_eq_add_neg,sub_eq_zero,(v_inj hk).eq_iff]
    simp [cond,gram_self hk]
  · have cond (j : Fin k) : freq hk true (i,j) = 0 ↔ v hk j = -v hk i := by
      simp only [freq,ite_true,add_eq_zero_iff_neg_eq,eq_comm]
    by_cases he : Even k
    · obtain ⟨τ,hτ⟩ := Elementary.even_neg_perm (prim hk) hk he
      have e : v hk (τ i) = -v hk i := hτ i
      have uniq (j : Fin k) : freq hk true (i,j) = 0 ↔ j = τ i := by
        rw [cond,← e,(v_inj hk).eq_iff]
      simp [uniq,he,gram_anti hk i (τ i) e]
    · have ne (j : Fin k) : freq hk true (i,j) ≠ 0 := by
        intro hz
        have h := freq_cast hk true (i,j)
        rw [hz,map_zero] at h
        have sumzero : zeta k ^ i.val + zeta k ^ j.val = 0 := h.symm
        have eq : zeta k ^ j.val = -zeta k ^ i.val := by linear_combination sumzero
        have pow (n : ℕ) : (zeta k ^ n)^k = 1 := by
          rw [← pow_mul,mul_comm,pow_mul,(prim hk).pow_eq_one,one_pow]
        have h' := pow j.val
        rw [eq,(Nat.not_even_iff_odd.mp he).neg_pow,pow] at h'
        norm_num at h'
      simp [ne,he]

theorem raw_eq (hk : 0 < k) (b : Bool) (x : Tor k) :
    raw hk b x = noise hk b x + k * (if b then
      (if Even k then -(k.totient:ℂ) else 0) else (k.totient:ℂ)) := by
  classical
  let f (p : Fin k × Fin k) := (gram p.1 p.2 : ℂ) * mFourier (freq hk b p) x
  have point (p : Fin k × Fin k) : f p = (if freq hk b p ≠ 0 then f p else 0) +
      (if freq hk b p = 0 then (gram p.1 p.2:ℂ) else 0) := by
    by_cases h : freq hk b p = 0 <;> simp [h,f,mFourier_zero]
  rw [raw_fourier]
  change (∑ p, f p) = _
  rw [sum_congr rfl (fun p _ => point p),sum_add_distrib,← sum_filter]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [gram_row hk, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem real_even (hk : 0 < k) (he : Even k) (x : Tor k) :
    conj (LogTransfer.F k hk x) = LogTransfer.F k hk x := by
  obtain ⟨τ,hτ⟩ := Elementary.even_neg_perm (prim hk) hk he
  change conj (∑ j, z hk j x) = ∑ j, z hk j x
  rw [map_sum,← Equiv.sum_comp τ (fun j => z hk j x)]
  apply sum_congr rfl
  intro j _
  change conj (mFourier (v hk j) x) = mFourier (v hk (τ j)) x
  rw [show v hk (τ j) = -v hk j from hτ j,mFourier_neg]

end Cyclovariety.Stein
end
#print axioms Cyclovariety.Stein.raw_eq
#print axioms Cyclovariety.Stein.real_even

noncomputable section
namespace Cyclovariety.Stein
open MeasureTheory Set Filter ProbabilityTheory LogTransfer
open scoped Topology
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {k : ℕ} {r t : ℝ}

def shape (k : ℕ) : ℝ := if parity k then 1/2 else 1
def factor (k : ℕ) : ℝ := if parity k then 2 else 1

theorem factor_pos (k : ℕ) : 0 < factor k := by unfold factor; split <;> norm_num
theorem shape_pos (k : ℕ) : 0 < shape k := by unfold shape; split <;> norm_num
theorem shape_mul (k : ℕ) : shape k * factor k = 1 := by
  unfold shape factor
  split <;> norm_num

def ramp (t : ℝ) (n : ℕ) (y : ℝ) :=
  max 0 (min 1 (1 + (n+2:ℝ)*(y/t-1)))

theorem ramp_cont (t : ℝ) (n : ℕ) : Continuous (ramp t n) := by unfold ramp; fun_prop

theorem ramp_bounds (t : ℝ) (n : ℕ) (y : ℝ) :
    0 ≤ ramp t n y ∧ ramp t n y ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_flat (ht : 0 < t) (n : ℕ) (y : ℝ) (hy : y ≤ t/2) :
    ramp t n y = 0 := by
  apply max_eq_left
  apply min_le_of_right_le
  have h : y/t ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith)
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem ramp_converges (ht : 0 < t) (y : ℝ) :
    Tendsto (fun n => ramp t n y) atTop (𝓝 (if t ≤ y then 1 else 0)) := by
  by_cases e : t ≤ y
  · rw [ite_eq_left e]
    apply tendsto_const_nhds.congr
    intro n
    have h : 0 ≤ y/t-1 := sub_nonneg.mpr ((one_le_div ht).mpr e)
    rw [ramp,min_eq_left (le_add_of_nonneg_right (by positivity)),max_eq_right zero_le_one]
  · rw [ite_eq_right e]
    have h : 0 < 1-y/t := sub_pos.mpr ((div_lt_one ht).mpr (not_le.mp e))
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1/(1-y/t)))] with n hn
    have k' := (div_le_iff₀ h).mp hn
    symm
    apply max_eq_left
    apply min_le_of_right_le
    linarith

theorem ramp_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (ht : 0 < t) :
    Tendsto (fun n => ∫ x, ramp t n (f x) ∂μ) atTop (𝓝 (μ.real {x | t ≤ f x})) := by
  have ms : MeasurableSet {x | t ≤ f x} := measurableSet_le measurable_const hf
  rw [← integral_indicator_one ms]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun n => ((ramp_cont t n).measurable.comp hf).aestronglyMeasurable
  · exact integrable_const 1
  · intro n
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (ramp_bounds t n (f x)).1]
    exact (ramp_bounds t n (f x)).2
  · apply Eventually.of_forall
    intro x
    simpa only [Set.indicator, Pi.one_apply,Set.mem_ofPred_eq] using ramp_converges ht (f x)

theorem gamma_positive (a : ℝ) : ∀ᵐ x ∂gammaMeasure a 1, 0 < x := by
  rw [ae_iff]
  change gammaMeasure a 1 {x | ¬ 0 < x} = 0
  simp only [not_lt,gammaMeasure]
  change (volume.withDensity (gammaPDF a 1)) (Iic 0) = 0
  rw [withDensity_apply _ measurableSet_Iic,Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
    lintegral_gammaPDF_of_nonpos le_rfl]

theorem radius_cut (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    r^2 / factor k ≤ x ↔ r ≤ Real.exp (logRadius (parity k) x) := by
  have eq : Real.exp (logRadius (parity k) x)^2 = factor k * x := by
    rw [sq, ← Real.exp_add, logRadius,add_halves, Real.exp_add,Real.exp_log hx]
    unfold factor
    split <;> simp [Real.exp_log (show (0:ℝ)<2 by norm_num),mul_comm]
  rw [div_le_iff₀ (factor_pos k), mul_comm x,← eq]
  exact sq_le_sq₀ hr.le (Real.exp_pos _).le

theorem gamma_cut (hr : 0 < r) :
    (radiusLaw (parity k)).real {x | r^2 / factor k ≤ x} =
      (radiusLaw (parity k)).real {x | r ≤ Real.exp (logRadius (parity k) x)} := by
  apply measureReal_congr
  filter_upwards [gamma_positive (shape k)] with x hx
  exact propext (radius_cut hr hx)

def energy (hk : 0 < k) (x : UnitAddTorus (Fin k.totient)) :=
  ‖F k hk x‖^2 / (factor k * k)

theorem energy_cut (hk : 0 < k) (hr : 0 < r) :
    {x | r^2 / factor k ≤ energy hk x} =
      {x | r * Real.sqrt k ≤ ‖F k hk x‖} := by
  ext x
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have cp := factor_pos k
  simp only [Set.mem_ofPred_eq,energy]
  rw [div_le_div_iff₀ cp (mul_pos cp kp)]
  rw [← sq_le_sq₀ (show 0 ≤ r * Real.sqrt k by positivity) (norm_nonneg _),
    mul_pow,Real.sq_sqrt kp.le]
  rw [show r ^ 2 * (factor k * k) = r ^ 2 * k * factor k by ring]
  exact mul_le_mul_iff_left₀ cp

theorem pointwise_balls (hk : 0 < k) (hr : 0 < r)
    (estimate : ∀ n, |(∫ x, ramp (r^2 / factor k) n (energy hk x)) -
      (∫ y, ramp (r^2 / factor k) n y ∂radiusLaw (parity k))| ≤
        40 / Real.sqrt k.totient) :
    |volume.real {x | r * Real.sqrt k ≤ ‖F k hk x‖} -
      (radiusLaw (parity k)).real {x | r ≤ Real.exp (logRadius (parity k) x)}| ≤
        40 / Real.sqrt k.totient := by
  have tp : 0 < r^2/factor k := div_pos (pow_pos hr _) (factor_pos k)
  have fc : Continuous (F k hk) := by
    unfold F HaarMoments.characterSum
    exact continuous_finsetSum _ fun _ _ => (UnitAddTorus.mFourier _).continuous
  have ec : Continuous (energy hk) := (fc.norm.pow 2).div_const _
  have u := ramp_limit volume _ ec.measurable tp
  have v := ramp_limit (radiusLaw (parity k)) (fun y => y) measurable_id tp
  rw [energy_cut hk hr] at u
  rw [gamma_cut hr] at v
  exact le_of_tendsto' ((u.sub v).abs) estimate
end Cyclovariety.Stein
end
#print axioms Cyclovariety.Stein.pointwise_balls

noncomputable section
namespace Cyclovariety.Stein
open MeasureTheory Set Filter ProbabilityTheory LogTransfer Finset
open scoped Topology
variable {k : ℕ}

theorem totient_cost (_hk : 0 < k) : (k:ℝ) ≤ (k.totient:ℝ) * (boxBound k)^2 := by
  let V := ∏ p ∈ k.primeFactors, (p-1)
  have vp : 0 < V := prod_pos fun _ h =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  have cost : k ≤ k.totient * (3^k.primeFactors.card)^2 := by
    apply Nat.le_of_mul_le_mul_right _ vp
    unfold V
    rw [← Nat.totient_mul_prod_primeFactors,mul_assoc]
    apply Nat.mul_le_mul_left
    rw [← pow_mul,mul_comm k.primeFactors.card,pow_mul,← prod_const,← prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  unfold boxBound
  exact_mod_cast cost

theorem cost_div (hk : 0 < k) :
    (40:ℝ) / Real.sqrt k.totient ≤ 40 * (boxBound k / Real.sqrt k) := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have td : 0 < (k.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk
  have bp : 0 < boxBound k := by unfold boxBound; positivity
  have l := Real.sqrt_le_sqrt (totient_cost hk)
  rw [Real.sqrt_mul td.le,Real.sqrt_sq bp.le] at l
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
end Cyclovariety.Stein
end
#print axioms Cyclovariety.Stein.cost_div

noncomputable section
namespace Cyclovariety.Stein
open Complex MeasureTheory UnitAddTorus Set Filter Finset LogTransfer ProbabilityTheory
open scoped Topology ComplexConjugate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {k : ℕ} (hk : 0 < k) (T : Test (shape k) 1)

/-!
## The radial discrepancy and the logarithmic asymptotic

The integrated derivatives vanish by Haar invariance. Summing over the
embedding directions then yields the gamma Stein identity up to two
centered Fourier sums. Parseval controls both remainders uniformly in
the test. Continuous one-sided ramps recover closed radial tails.
-/

def output (r : Axis k) (x : Tor k) :=
  T.out (factor k * k) (F k hk x) (A hk r x) (B hk r x)

def total (x : Tor k) := ∑ r : Axis k, output hk T r x

theorem energy_cont : Continuous (energy hk) :=
  (radial_cont (factor k*k)).comp (F_cont hk)

theorem output_cont (r : Axis k) : Continuous (output hk T r) := by
  have cu := F_cont hk
  have cw := A_cont hk r
  have c1 := continuous_conj.comp cu
  have c2 := cw.mul (continuous_conj.comp cw)
  have c3 := Complex.continuous_ofReal.comp (T.cg.comp (energy_cont hk))
  have c4 := Complex.continuous_ofReal.comp (T.V_cont.comp (energy_cont hk))
  have c5 := (T.D_cont (factor k * k)).comp cu
  exact ((((B_cont hk r).mul c1).sub c2).mul c3 |>.add ((cw.pow 2).mul c5)).sub (c2.mul c4)

theorem total_cont : Continuous (total hk T) :=
  continuous_finsetSum _ fun r _ => output_cont hk T r

theorem total_zero : (∫ x, total hk T x) = 0 := by
  have h (r : Axis k) : (∫ x, output hk T r x) = 0 := by
    have hpos : 0 < factor k * k := mul_pos (factor_pos _) (by exact_mod_cast hk)
    refine haar_diff (shift r) (shift_zero r)
      (fun x => T.test (factor k * k) (F k hk x) (A hk r x)) _ ?_ (output_cont hk T r) ?_
    · exact ((A_cont hk r).mul (continuous_conj.comp (F_cont hk))).mul
        (Complex.continuous_ofReal.comp (T.cg.comp (energy_cont hk)))
    · intro x t
      exact T.out_deriv hpos (u:=fun s => F k hk (x + shift r s))
        (w:=fun s => A hk r (x + shift r s)) (F_deriv hk r x t) (A_deriv hk r x t)
  unfold total
  rw [integral_finsetSum]
  · simp_rw [h, sum_const_zero]
  exact fun r _ => (output_cont hk T r).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem total_eq (x : Tor k) :
    total hk T x = ((k.totient:ℂ) * F k hk x * conj (F k hk x) - raw hk false x) *
      (T.g (energy hk x):ℂ) + raw hk true x * T.D (factor k * k) (F k hk x)
      - raw hk false x * (T.V (energy hk x):ℂ) := by
  unfold total output Test.out
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,
      sum_sub_distrib,← sum_mul,B_sum]
  simp only [raw,Bool.false_eq_true,ite_false,ite_true,sq]
  rfl

theorem even_D (he : Even k) (x : Tor k) :
    T.D (factor k * k) (F k hk x) = (T.V (energy hk x) : ℂ) := by
  rw [Test.D,real_even hk he]
  by_cases e : F k hk x = 0
  · simp [e,radial,energy,T.V0]
  rw [div_self e,one_mul]
  rfl

/-- The two centered quadratic forms account for the entire Stein error.
For even k the field is real, so that the second form supplies a second
copy of the logarithmic derivative term. -/
theorem stein_eq (x : Tor k) :
    total hk T x + (((factor k * k * k.totient:ℝ) : ℂ) * (T.f (energy hk x) : ℂ)) =
      -noise hk false x * ((T.g (energy hk x):ℂ) + (T.V (energy hk x):ℂ)) +
      noise hk true x * T.D (factor k * k) (F k hk x) := by
  have yp : (F k hk x * conj (F k hk x)) =
      ((factor k * k:ℝ):ℂ) * (energy hk x:ℂ) := by
    have ap := factor_pos k
    have kp : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,energy,
      mul_div_cancel₀ _ (mul_pos ap kp).ne']
  rw [total_eq, mul_assoc (k.totient:ℂ),yp, raw_eq,raw_eq]
  by_cases he : Even k
  · rw [even_D hk T he,Test.V]
    norm_num [shape, factor, parity, he]
    ring
  · rw [Test.V]
    norm_num [shape, factor, parity, he]
    ring

theorem stein_bound (x : Tor k) :
    ‖total hk T x + (((factor k * k * k.totient:ℝ) : ℂ) * (T.f (energy hk x) : ℂ))‖ ≤
      13 * ‖noise hk false x‖ + 7 * ‖noise hk true x‖ := by
  have hp := mul_pos (factor_pos k) (show 0 < (k:ℝ) by exact_mod_cast hk)
  have y : 0 ≤ energy hk x := div_nonneg (sq_nonneg _) hp.le
  rw [stein_eq]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul,norm_neg,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    unfold Test.V
    linarith [T.abs_g _ y,T.abs_v _ y]
  · rw [norm_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa using T.D_bound hp (F k hk x)

private theorem cancel_cost {z : ℝ} (hz : 0 ≤ z)
    (est : factor k * k * k.totient * z ≤ 40 * k * Real.sqrt k.totient)
    (hk' : 0 < k) : z ≤ 40 / Real.sqrt k.totient := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk'
  have td : 0 < (k.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk'
  have a1 : 1 ≤ factor k := by unfold factor; split <;> norm_num
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ) * Real.sqrt k.totient by positivity)
  calc
    _ = 1 * k * (k.totient:ℝ) * z := by
      rw [show z * Real.sqrt k.totient * ((k:ℝ) * Real.sqrt k.totient) =
            1 * k * Real.sqrt k.totient ^ 2 * z by ring,Real.sq_sqrt td.le]
    _ ≤ factor k * k * k.totient * z := by gcongr
    _ ≤ _ := est.trans_eq (by ring)

theorem stein_estimate : |∫ x, T.f (energy hk x)| ≤ 40 / Real.sqrt k.totient := by
  have ni (b) : Integrable (fun x => ‖noise hk b x‖) :=
    (noise_cont hk b).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ti : Integrable (total hk T) :=
    (total_cont hk T).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have fi : Integrable (fun x => (T.f (energy hk x) : ℂ)) :=
    (Complex.continuous_ofReal.comp (T.cf.comp (energy_cont hk))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have est := norm_integral_le_of_norm_le
    (((ni false).const_mul 13).add ((ni true).const_mul 7)) (Eventually.of_forall (stein_bound hk T))
  have hp : 0 < factor k * k * k.totient :=
    mul_pos (mul_pos (factor_pos k) (by exact_mod_cast hk)) (by exact_mod_cast Nat.totient_pos.mpr hk)
  simp only [Pi.add_apply] at est
  rw [integral_add ti (fi.const_mul _),total_zero,zero_add,integral_const_mul,integral_complex_ofReal,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,Complex.norm_real,Real.norm_eq_abs,
    integral_add ((ni false).const_mul 13) ((ni true).const_mul 7),integral_const_mul,
    integral_const_mul] at est
  apply cancel_cost (abs_nonneg _) _ hk
  linarith [noise_mean hk false,noise_mean hk true]

theorem ramp_estimate {t : ℝ} (ht : 0 < t) (n : ℕ) :
    |(∫ x, ramp t n (energy hk x)) -
      (∫ y, ramp t n y ∂radiusLaw (parity k))| ≤
        40 / Real.sqrt k.totient := by
  let m := ∫ y, ramp t n y ∂radiusLaw (parity k)
  let f (y) := ramp t n y - m
  have ri : Integrable (ramp t n) (radiusLaw (parity k)) := by
    apply (integrable_const (1:ℝ)).mono' (ramp_cont t n).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (ramp_bounds t n x).1]
    exact (ramp_bounds t n x).2
  have ml : 0 ≤ m := integral_nonneg fun x => (ramp_bounds t n x).1
  have mu : m ≤ 1 := by
    have q := integral_mono ri (integrable_const (1:ℝ)) (fun x => (ramp_bounds t n x).2)
    simpa using q
  have cf : Continuous f := (ramp_cont t n).sub continuous_const
  have bf (x : ℝ) : |f x| ≤ 1 := by
    have ⟨l,u⟩ := ramp_bounds t n x
    unfold f
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have zf : (∫ y, f y ∂gammaMeasure (shape k) 1) = 0 := by
    change (∫ y, ramp t n y - m ∂radiusLaw (parity k)) = 0
    rw [integral_sub ri (integrable_const _)]
    simp [m]
  have ff : ∃ u : ℝ, 0 < u ∧ ∀ y, y ≤ u → f y = f 0 := by
    refine ⟨t/2,by positivity,fun y hy => ?_⟩
    unfold f
    rw [ramp_flat ht n y hy,ramp_flat ht n 0 (by positivity)]
  have ap := shape_pos k
  have al : 1/2 ≤ shape k := by unfold shape; split <;> norm_num
  have au : shape k ≤ 1 := by unfold shape; split <;> norm_num
  have gb {y : ℝ} (hy : 0 ≤ y) := green_bounds al au cf bf zf hy
  let U : Test (shape k) 1 :=
    { f := f, g := green (shape k) f, cf := cf, cg := green_cont ap cf bf ff
      g0 := by simp [green,mul_div_cancel₀ _ ap.ne']
      dg := fun _ hp => green_deriv ap cf bf hp
      abs_g := fun _ hy => (gb hy).1
      abs_v := fun _ hy => (gb hy).2 }
  have q := stein_estimate hk U
  change |∫ x, ramp t n (energy hk x) - m| ≤ _ at q
  have ir : Integrable (fun x => ramp t n (energy hk x)) :=
    ((ramp_cont t n).comp (energy_cont hk)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub ir (integrable_const _)] at q
  simpa [m] using q

theorem radial_discrepancy {r : ℝ} (hr : 0 < r) :
    |volume.real {x | r * Real.sqrt k ≤ ‖F k hk x‖} -
      (radiusLaw (parity k)).real {x | r ≤ Real.exp (logRadius (parity k) x)}| ≤
        40 / Real.sqrt k.totient :=
  pointwise_balls hk hr (ramp_estimate hk (div_pos (pow_pos hr _) (factor_pos k)))

theorem balls : BallEstimate 40 :=
  Eventually.of_forall fun _ hk' _ hr => (radial_discrepancy hk' hr).trans (cost_div hk')

open HaarMoments

/-- The pointwise error retains φ(k), and holds from k = 1 onward. -/
theorem effective (hk' : 0 < k) :
    |conductorMahler k - Real.log k / 2 - parityTerm Real.eulerMascheroniConstant k| ≤
      40 / Real.sqrt k.totient * Real.log k + 9 / Real.sqrt k := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk'
  have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk'
  have h₂ := truncation_bound (parity k) (inv_pos.mpr kp) (inv_le_one_of_one_le₀ h1)
  have eq : (∫ x, logRadius (parity k) x ∂radiusLaw (parity k)) =
      parityTerm Real.eulerMascheroniConstant k := by
    rw [radius_mean, parity, parityTerm]
    simp
  rw [Real.log_inv, neg_neg, Real.sqrt_inv, eq, ← div_eq_mul_inv] at h₂
  have h₁ := gap_integral hk' (fun _ hr => radial_discrepancy hk' hr)
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

/-- The logarithmic Mahler expansion, with a uniform effective remainder. -/
theorem quantitative :
    ∀ᶠ k : ℕ in atTop,
      |conductorMahler k - Real.log k / 2 - parityTerm Real.eulerMascheroniConstant k| ≤
        (40 * boxBound k * Real.log k + 9) / Real.sqrt k :=
  quantitative_of_balls balls

/-- The parity-dependent all-conductor limit, without a distribution hypothesis. -/
theorem asymptotic :
    Tendsto (fun k : ℕ => conductorMahler k - Real.log k / 2 -
      parityTerm Real.eulerMascheroniConstant k) atTop (𝓝 0) :=
  asymptotic_of_balls balls
end Cyclovariety.Stein
end
#print axioms Cyclovariety.Stein.total_zero
#print axioms Cyclovariety.Stein.stein_eq
#print axioms Cyclovariety.Stein.stein_estimate
#print axioms Cyclovariety.Stein.ramp_estimate
#print axioms Cyclovariety.Stein.radial_discrepancy
#print axioms Cyclovariety.Stein.balls
#print axioms Cyclovariety.Stein.effective
#print axioms Cyclovariety.Stein.quantitative
#print axioms Cyclovariety.Stein.asymptotic
