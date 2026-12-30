import Erdos931.Target
import Erdos931.Translation
import Erdos931.Geom.Config
import OAI.NumberTheory.Vojta.Geometry.TruncatedBound
import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting
import OAI.NumberTheory.Vojta.Geometry.Height.LinearSystems
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SimpleCrossings
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Cotangent
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.JacobianScalar
import OAI.NumberTheory.Vojta.Geometry.Lang.CurveDegree
import OAI.NumberTheory.Vojta.Geometry.Marking.ProjectiveModels
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic

/-!
# Truncated Vojta Bound on `ℙ¹_ℚ × ℙ¹_ℚ`

This module constructs the surface `P1ProdQ := ℙ¹_ℚ ×_ℚ ℙ¹_ℚ` (realized as the relative
projective line `ProjectiveLine (ProjectiveLine (Sp ℚ))`), equips it with the marked SNC boundary
divisor

`D = p₂⁻¹({∞, 0, 1, …, l - 1}) ∪ p₁⁻¹({∞, 0, 1, …, k - 1})`

and the explicit proper `ℤ`-model `M = ℙ¹_{R₀} ×_{R₀} ℙ¹_{R₀}` (over `R₀ = countingBase ∅ ≅ ℤ`),
and applies `OAI.NumberTheory.Vojta.Geometry.closedPointTruncatedBound` at degree `r = 1` and
`ε = (1 - 1/k - 1/l) / 4`.

For every equal-prime-support pair `(x, y)` (`1 ≤ x, 1 ≤ y`, `k, l ≥ 2`, `1/k + 1/l < 1`), writing
the block endpoints `X = x + k - 1` and `Y = y + l - 1`, the rational point
`([1 : X], [1 : Y]) ∈ (ℙ¹ × ℙ¹)(ℚ)` satisfies:
* `h_{K + D}(z) = (k - 1) log X + (l - 1) log Y + O(1)`,
* `h_A(z) = log X + log Y + O(1)` for the ample Segre bundle `A = p₁* 𝒪(1) ⊗ p₂* 𝒪(1)`,
* `M.count D z ≤ log rad(blockProd k x) ≤ min(k log X, l log Y)`.

A convex combination of the two bounds on `M.count D z` forces `log X + log Y ≤ O(1)` off the
exceptional proper Zariski-closed locus `Z ⊊ P1ProdQ`. Hence all but finitely many equal-support
pairs lie in `Z`.
-/

noncomputable section

namespace Bridge

open CategoryTheory Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open Erdos931
open scoped Classical

/-! ### Section 1: Geometry of `ℙ¹_ℚ` and `ℙ¹_ℚ × ℙ¹_ℚ` -/

/-- The projective line over `ℚ`. -/
abbrev P1Q : Scheme.{0} := ProjectiveLine (Sp ℚ)

/-- Structural projection `ℙ¹_ℚ ⟶ Sp ℚ`. -/
abbrev π1 : P1Q ⟶ Sp ℚ := ProjectiveLine.π (Sp ℚ)

/-- The product surface `ℙ¹_ℚ ×_ℚ ℙ¹_ℚ`, realized as `ProjectiveLine P1Q`. -/
abbrev P1ProdQ : Scheme.{0} := ProjectiveLine P1Q

/-- First projection `p₁ : ℙ¹_ℚ × ℙ¹_ℚ ⟶ ℙ¹_ℚ`. -/
abbrev p1 : P1ProdQ ⟶ P1Q := ProjectiveLine.π P1Q

/-- Second projection `p₂ : ℙ¹_ℚ × ℙ¹_ℚ ⟶ ℙ¹_ℚ`. -/
abbrev p2 : P1ProdQ ⟶ P1Q := ProjectiveLine.map π1

/-- Structural morphism `π : ℙ¹_ℚ × ℙ¹_ℚ ⟶ Sp ℚ`. -/
abbrev π : P1ProdQ ⟶ Sp ℚ := p1 ≫ π1

/-- Relative `𝒪(1)` on `ℙ¹_ℚ`. -/
abbrev O1_P1 : P1Q.Line := PSpace.relO1 (Sp ℚ) (Fin 2)

/-- The Segre ample line bundle `𝒪(1, 1) = p₁* 𝒪(1) ⊗ p₂* 𝒪(1)` on `ℙ¹_ℚ × ℙ¹_ℚ`. -/
abbrev segreAmple : P1ProdQ.Line := p1.lineMap O1_P1 * p2.lineMap O1_P1

/-- The rational point `[1 : a] ∈ ℙ¹(ℚ)` for an integer `a`. -/
def pt1 (a : ℤ) : P1Q.pt ℚ :=
  ProjectiveLine.mkPt 0 (Sp.pt (RingHom.id ℚ)) (a : ℚ)

/-- The rational point `([1 : a], [1 : b]) ∈ (ℙ¹ × ℙ¹)(ℚ)` for integers `a, b`. -/
def ptOfInts (a b : ℤ) : P1ProdQ.pt ℚ :=
  ProjectiveLine.mkPt 0 (pt1 a) (b : ℚ)

/-- The rational point `([1 : x + k - 1], [1 : y + l - 1]) ∈ (ℙ¹ × ℙ¹)(ℚ)` attached to block
starts `(x, y)` of lengths `(k, l)`. -/
def ptOfEnds (k l x y : ℕ) : P1ProdQ.pt ℚ :=
  ptOfInts ((x + k - 1 : ℕ) : ℤ) ((y + l - 1 : ℕ) : ℤ)

@[simp] theorem p1_pt_ptOfInts (a b : ℤ) : p1.pt (ptOfInts a b) = pt1 a :=
  ProjectiveLine.π_pt_mkPt 0 (pt1 a) (b : ℚ)

@[simp] theorem p2_pt_ptOfInts (a b : ℤ) : p2.pt (ptOfInts a b) = pt1 b := by
  unfold p2 ptOfInts pt1
  rw [ProjectiveLine.map_pt_mkPt, ProjectiveLine.π_pt_mkPt]

@[simp] theorem π_pt_ptOfInts (a b : ℤ) : π.pt (ptOfInts a b) = Sp.pt (RingHom.id ℚ) := by
  unfold π
  rw [Scheme.pt.pt_comp, p1_pt_ptOfInts]
  exact ProjectiveLine.π_pt_mkPt 0 (Sp.pt (RingHom.id ℚ)) (a : ℚ)

instance mono_ptOfInts (a b : ℤ) : Mono (ptOfInts a b).hom := by
  have hfac : (ptOfInts a b).hom ≫ π = 𝟙 (Sp ℚ) := by
    have h := congrArg Scheme.pt.hom (π_pt_ptOfInts a b)
    simpa only [Scheme.pt.hom_pt, Sp.hom_pt, Sp.map_id] using h
  have : IsSplitMono (ptOfInts a b).hom := ⟨⟨⟨π, hfac⟩⟩⟩
  infer_instance

instance mono_ptOfEnds (k l x y : ℕ) : Mono (ptOfEnds k l x y).hom :=
  mono_ptOfInts _ _

/-! ### Section 2: Smoothness, relative dimension, and integrality of `ProjectiveLine` -/

lemma projectiveLine_chart_of_mem {S : Scheme.{0}} (i : Fin 2) {x : ProjectiveLine S}
    (hx : x ∈ ProjectiveLine.chart S i) :
    ∃ y : 𝔸(Unit; S), ProjectiveLine.ofAffine S i y = x ∧
      (ProjectiveLine.π S).Chart x
        (fun _ : Unit => (ProjectiveLine S).germOs (ProjectiveLine.chart S i) x hx
          (ProjectiveLine.ratio S i)) := by
  have hrange : x ∈ Set.range (ProjectiveLine.ofAffine S i) := by
    rwa [ProjectiveLine.range_ofAffine]
  obtain ⟨y, hy⟩ := hrange
  refine ⟨y, hy, ?_⟩
  subst hy
  have hchart : (ProjectiveLine.ofAffine S i ≫ ProjectiveLine.π S).Chart y
      (fun u : Unit => AffineSpace.raw S u y) := by
    rw [ProjectiveLine.ofAffine_π]
    exact AffineSpace.chart y
  have hcomp :
      (ProjectiveLine.ofAffine S i).mapOs y ∘
        (fun _ : Unit => (ProjectiveLine S).germOs (ProjectiveLine.chart S i)
          (ProjectiveLine.ofAffine S i y) hx (ProjectiveLine.ratio S i)) =
      (fun u : Unit => AffineSpace.raw S u y) := by
    funext u
    cases u
    change ((ProjectiveLine.ofAffine S i).mapOs y)
      ((ProjectiveLine S).germOs (ProjectiveLine.chart S i) _ hx (ProjectiveLine.ratio S i)) = _
    have hle : (⊤ : 𝔸(Unit; S).Opens) ≤ ProjectiveLine.ofAffine S i ⁻¹ᵁ ProjectiveLine.chart S i :=
      ProjectiveLine.lands_ofAffine S i
    have h1 := RingHom.congr_fun
      (Scheme.Hom.comp_germOs_appLE (ProjectiveLine.ofAffine S i) hle (x := y) trivial)
      (ProjectiveLine.ratio S i)
    simp only [RingHom.comp_apply] at h1
    rw [h1]
    change 𝔸(Unit; S).germOs ⊤ y trivial (ProjectiveLine.lands_ofAffine S i).coord =
      AffineSpace.raw S () y
    rw [ProjectiveLine.coord_ofAffine, AffineSpace.raw_apply]
  rw [← hcomp] at hchart
  exact Scheme.Hom.Chart.of_open hchart

theorem projectiveLine_smooth (S : Scheme.{0}) : Smooth (ProjectiveLine.π S) := by
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  intro x
  obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart x
  obtain ⟨_, _, hc⟩ := projectiveLine_chart_of_mem i hi
  exact hc.smoothAt

theorem projectiveLine_rdim (S : Scheme.{0}) (x : ProjectiveLine S) :
    (ProjectiveLine.π S).rdim x = 1 := by
  obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart x
  obtain ⟨_, _, hc⟩ := projectiveLine_chart_of_mem i hi
  simpa using hc.rdim

theorem projectiveLine_smoothOfRelativeDimension (S : Scheme.{0}) :
    SmoothOfRelativeDimension 1 (ProjectiveLine.π S) :=
  Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr
    ⟨projectiveLine_smooth S, projectiveLine_rdim S⟩

instance (S : Scheme.{0}) : Smooth (ProjectiveLine.π S) := projectiveLine_smooth S
instance (S : Scheme.{0}) : SmoothOfRelativeDimension 1 (ProjectiveLine.π S) :=
  projectiveLine_smoothOfRelativeDimension S

theorem projectiveLine_constRdim (S : Scheme.{0}) : ConstRdim (ProjectiveLine.π S) :=
  ⟨1, projectiveLine_rdim S⟩

theorem projectiveLine_isIntegral (K : Type) [Field K] : IsIntegral (ProjectiveLine (Sp K)) := by
  have : IsReduced (ProjectiveLine (Sp K)) := Smooth.isReduced (ProjectiveLine.π (Sp K))
  have hdense : Dense (Set.range (ProjectiveLine.ofPoly K 0)) := by
    rw [ProjectiveLine.range_ofPoly]
    intro x
    rcases ProjectiveLine.exists_mem_chart x with ⟨i, hi⟩
    fin_cases i
    · exact subset_closure hi
    · have hrange : x ∈ Set.range (ProjectiveLine.ofPoly K 1) := by
        rwa [ProjectiveLine.range_ofPoly]
      obtain ⟨y, rfl⟩ := hrange
      have hopen : IsOpen ((ProjectiveLine.ofPoly K 1) ⁻¹'
          (ProjectiveLine.chart (Sp K) 0 : Set (ProjectiveLine (Sp K)))) :=
        (ProjectiveLine.chart (Sp K) 0).isOpen.preimage (ProjectiveLine.ofPoly K 1).continuous
      have hne : ((ProjectiveLine.ofPoly K 1) ⁻¹'
          (ProjectiveLine.chart (Sp K) 0 : Set (ProjectiveLine (Sp K)))).Nonempty := by
        have hpt : (ProjectiveLine.mkPt 1 (Sp.pt (RingHom.id K)) (1 : K)).support ∈
            ProjectiveLine.chart (Sp K) 0 := by
          rw [ProjectiveLine.support_mkPt_iff one_ne_zero]
          exact isUnit_one
        have hpt1 : (ProjectiveLine.mkPt 1 (Sp.pt (RingHom.id K)) (1 : K)).support ∈
            Set.range (ProjectiveLine.ofPoly K 1) := by
          rw [ProjectiveLine.range_ofPoly]
          exact ProjectiveLine.support_mkPt 1 _ _
        obtain ⟨z, hz⟩ := hpt1
        exact ⟨z, show ProjectiveLine.ofPoly K 1 z ∈
          (ProjectiveLine.chart (Sp K) 0 : Set (ProjectiveLine (Sp K))) by rwa [hz]⟩
      have hy_cl : y ∈ closure ((ProjectiveLine.ofPoly K 1) ⁻¹'
          (ProjectiveLine.chart (Sp K) 0 : Set (ProjectiveLine (Sp K)))) :=
        (hopen.dense hne) y
      have hsub : (ProjectiveLine.ofPoly K 1) '' ((ProjectiveLine.ofPoly K 1) ⁻¹'
          (ProjectiveLine.chart (Sp K) 0 : Set (ProjectiveLine (Sp K)))) ⊆
          (ProjectiveLine.chart (Sp K) 0 : Set (ProjectiveLine (Sp K))) :=
        Set.image_preimage_subset _ _
      exact closure_mono hsub
        (mem_closure_image (ProjectiveLine.ofPoly K 1).continuous.continuousAt hy_cl)
  have hirr : IsIrreducible (Set.univ : Set (ProjectiveLine (Sp K))) := by
    rw [← hdense.closure_eq]
    have h0 : IsIrreducible (Set.range (ProjectiveLine.ofPoly K 0)) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ (X := Sp (Polynomial K))).image _
        (ProjectiveLine.ofPoly K 0).continuous.continuousOn
    exact h0.closure
  have : IrreducibleSpace (ProjectiveLine (Sp K)) :=
    { toPreirreducibleSpace := ⟨hirr.isPreirreducible⟩
      toNonempty := ⟨hirr.nonempty.some⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem projectiveLine_geomIntegral (S : Scheme.{0}) :
    GeometricallyIntegral (ProjectiveLine.π S) := by
  constructor
  intro K _ z P fst snd hp
  have hp' := ProjectiveLine.isPullback_map z
  have : IsIntegral (ProjectiveLine (Sp K)) := projectiveLine_isIntegral K
  let e := hp.isoPullback ≪≫ hp'.isoPullback.symm
  have : Nonempty P := Nonempty.map e.inv inferInstance
  exact isIntegral_of_isOpenImmersion e.hom

instance : GeometricallyIntegral (ProjectiveLine.π (Sp ℚ)) := projectiveLine_geomIntegral (Sp ℚ)
instance : GeometricallyIntegral p1 := projectiveLine_geomIntegral P1Q
instance : IsIntegral P1Q := projectiveLine_isIntegral ℚ
instance : IsIntegral P1ProdQ := Mark.isIntegral_of_flatGeomIntegral p1

/-! ### Section 3: Canonical bundle of `ℙ¹_ℚ` (`canonical π1 ≅ O1_P1 ^ (-2)`) -/

private lemma cotangent_dx_mul {k : Type} [Field k] (f : ProjectiveLine (Sp k) ⟶ Sp k)
    (x : ProjectiveLine (Sp k)) (a b : (ProjectiveLine (Sp k)).Os x) :
    cotangent.dx f x (a * b) = a • cotangent.dx f x b + b • cotangent.dx f x a :=
  Diff.dx_mul ((cotangent.family f).diff.stalk x) a b

private lemma cotangent_dx_one {k : Type} [Field k] (f : ProjectiveLine (Sp k) ⟶ Sp k)
    (x : ProjectiveLine (Sp k)) :
    cotangent.dx f x 1 = 0 := by
  have h := cotangent_dx_mul f x 1 1
  rw [mul_one, one_smul] at h
  exact add_right_cancel (by simpa using h.symm :
    cotangent.dx f x 1 + cotangent.dx f x 1 = 0 + cotangent.dx f x 1)

private lemma germ_ratio_mul_rev {k : Type} [Field k] (x : ProjectiveLine (Sp k))
    (h0 : x ∈ ProjectiveLine.chart (Sp k) 0)
    (h1 : x ∈ ProjectiveLine.chart (Sp k) 1) :
    (ProjectiveLine (Sp k)).germOs (ProjectiveLine.chart (Sp k) 0) x h0 (ProjectiveLine.ratio (Sp k) 0) *
      (ProjectiveLine (Sp k)).germOs (ProjectiveLine.chart (Sp k) 1) x h1 (ProjectiveLine.ratio (Sp k) 1) = 1 := by
  have h0u : IsUnit (PSpace.relX (Sp k) (0 : Fin 2) x) :=
    (PSpace.isUnit_relX (Sp k) 0 x).mpr h0
  have e0 : PSpace.relX (Sp k) 0 x *
      (ProjectiveLine (Sp k)).germOs (ProjectiveLine.chart (Sp k) 0) x h0 (ProjectiveLine.ratio (Sp k) 0) =
      PSpace.relX (Sp k) 1 x :=
    PSpace.relX_mul_relRatio (Sp k) (0 : Fin 2) (1 : Fin 2) x h0
  have e1 : PSpace.relX (Sp k) 1 x *
      (ProjectiveLine (Sp k)).germOs (ProjectiveLine.chart (Sp k) 1) x h1 (ProjectiveLine.ratio (Sp k) 1) =
      PSpace.relX (Sp k) 0 x :=
    PSpace.relX_mul_relRatio (Sp k) (1 : Fin 2) (0 : Fin 2) x h1
  apply h0u.mul_left_cancel
  calc PSpace.relX (Sp k) 0 x *
        ((ProjectiveLine (Sp k)).germOs (ProjectiveLine.chart (Sp k) 0) x h0 (ProjectiveLine.ratio (Sp k) 0) *
          (ProjectiveLine (Sp k)).germOs (ProjectiveLine.chart (Sp k) 1) x h1 (ProjectiveLine.ratio (Sp k) 1))
      = (PSpace.relX (Sp k) 0 x *
          (ProjectiveLine (Sp k)).germOs (ProjectiveLine.chart (Sp k) 0) x h0 (ProjectiveLine.ratio (Sp k) 0)) *
          (ProjectiveLine (Sp k)).germOs (ProjectiveLine.chart (Sp k) 1) x h1 (ProjectiveLine.ratio (Sp k) 1) := by
          rw [mul_assoc]
    _ = PSpace.relX (Sp k) 1 x *
          (ProjectiveLine (Sp k)).germOs (ProjectiveLine.chart (Sp k) 1) x h1 (ProjectiveLine.ratio (Sp k) 1) := by
          rw [e0]
    _ = PSpace.relX (Sp k) 0 x := e1
    _ = PSpace.relX (Sp k) 0 x * 1 := (mul_one _).symm

/-- Canonical bundle of `ℙ¹_k` over any field `k`: `canonical (ProjectiveLine.π (Sp k)) ≅ 𝒪(-2)`,
witnessed by the nowhere vanishing Euler/Wronskian section `X₀² d(X₁/X₀) = -X₁² d(X₀/X₁)` of
`canonical * 𝒪(2)`. -/
theorem canonical_P1 (k : Type) [Field k] :
    (canonical (ProjectiveLine.π (Sp k))).Isomorphic (PSpace.relO1 (Sp k) (Fin 2) ^ (-2 : ℤ)) := by
  let P := ProjectiveLine (Sp k)
  let πk : P ⟶ Sp k := ProjectiveLine.π (Sp k)
  let O1 : P.Line := PSpace.relO1 (Sp k) (Fin 2)
  have hvb : (cotangent πk).VBOfRank 1 := cotangent.vb (projectiveLine_rdim (Sp k))
  let t0 : P.Raw := P.rawOf (ProjectiveLine.chart (Sp k) 0) (ProjectiveLine.ratio (Sp k) 0)
  let t1 : P.Raw := P.rawOf (ProjectiveLine.chart (Sp k) 1) (ProjectiveLine.ratio (Sp k) 1)
  let w0 : P.Raw := fun y =>
    (PSpace.relX (Sp k) (0 : Fin 2) y) ^ 2 *
      hvb.volume y (fun _ : Fin 1 => cotangent.dx πk y (t0 y))
  let w1 : P.Raw := fun y =>
    -((PSpace.relX (Sp k) (1 : Fin 2) y) ^ 2 *
      hvb.volume y (fun _ : Fin 1 => cotangent.dx πk y (t1 y)))
  have hoverlap : ∀ y, y ∈ ProjectiveLine.chart (Sp k) 0 → y ∈ ProjectiveLine.chart (Sp k) 1 →
      w0 y = w1 y := by
    intro y hy0 hy1
    have hprod : t0 y * t1 y = 1 := by
      simp only [t0, t1, P.rawOf_apply _ hy0, P.rawOf_apply _ hy1]
      exact germ_ratio_mul_rev y hy0 hy1
    have hleib : t0 y • cotangent.dx πk y (t1 y) + t1 y • cotangent.dx πk y (t0 y) = 0 := by
      rw [← cotangent_dx_mul, hprod, cotangent_dx_one]
    have hdx : t0 y • cotangent.dx πk y (t1 y) = -(t1 y • cotangent.dx πk y (t0 y)) :=
      eq_neg_of_add_eq_zero_left hleib
    have hdx' : cotangent.dx πk y (t1 y) = (-(t1 y ^ 2)) • cotangent.dx πk y (t0 y) := by
      calc cotangent.dx πk y (t1 y)
          = (t1 y * t0 y) • cotangent.dx πk y (t1 y) := by rw [mul_comm, hprod, one_smul]
        _ = t1 y • (t0 y • cotangent.dx πk y (t1 y)) := mul_smul _ _ _
        _ = t1 y • (-(t1 y • cotangent.dx πk y (t0 y))) := by rw [hdx]
        _ = -(t1 y • (t1 y • cotangent.dx πk y (t0 y))) := smul_neg _ _
        _ = -((t1 y * t1 y) • cotangent.dx πk y (t0 y)) := by rw [smul_smul]
        _ = (-(t1 y ^ 2)) • cotangent.dx πk y (t0 y) := by rw [sq, neg_smul]
    have hvol :
        hvb.volume y (fun _ : Fin 1 => cotangent.dx πk y (t1 y)) =
          (-(t1 y ^ 2)) * hvb.volume y (fun _ : Fin 1 => cotangent.dx πk y (t0 y)) := by
      have hmap :
          (fun _ : Fin 1 => cotangent.dx πk y (t1 y)) =
            Function.update (fun _ : Fin 1 => cotangent.dx πk y (t0 y)) (0 : Fin 1)
              ((-(t1 y ^ 2)) • cotangent.dx πk y (t0 y)) := by
        funext i
        fin_cases i
        simpa using hdx'
      rw [hmap, AlternatingMap.map_update_smul, Function.update_eq_self]
      rfl
    have he1 : PSpace.relX (Sp k) (1 : Fin 2) y * t1 y = PSpace.relX (Sp k) (0 : Fin 2) y := by
      simp only [t1, P.rawOf_apply _ hy1]
      exact PSpace.relX_mul_relRatio (Sp k) (1 : Fin 2) (0 : Fin 2) y hy1
    dsimp only [w0, w1]
    rw [hvol]
    calc (PSpace.relX (Sp k) (0 : Fin 2) y) ^ 2 *
          hvb.volume y (fun _ : Fin 1 => cotangent.dx πk y (t0 y))
        = (PSpace.relX (Sp k) (1 : Fin 2) y * t1 y) ^ 2 *
          hvb.volume y (fun _ : Fin 1 => cotangent.dx πk y (t0 y)) := by rw [he1]
      _ = -((PSpace.relX (Sp k) (1 : Fin 2) y) ^ 2 *
          (-(t1 y ^ 2) * hvb.volume y (fun _ : Fin 1 => cotangent.dx πk y (t0 y)))) := by ring
  let uRaw : P.Raw := fun y =>
    if y ∈ ProjectiveLine.chart (Sp k) 0 then w0 y else w1 y
  have hu_unit : ∀ y : P, IsUnit (uRaw y) := by
    intro y
    by_cases hy0 : y ∈ ProjectiveLine.chart (Sp k) 0
    · simp only [uRaw, hy0, ↓reduceIte, w0]
      have hx0 : IsUnit (PSpace.relX (Sp k) (0 : Fin 2) y) :=
        (PSpace.isUnit_relX (Sp k) 0 y).mpr hy0
      obtain ⟨_, _, hc⟩ := projectiveLine_chart_of_mem (0 : Fin 2) hy0
      let eqU : Unit ≃ Fin 1 :=
        ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun i => Subsingleton.elim _ _⟩
      let b : Module.Basis (Fin 1) (P.Os y) (cotangent πk y) :=
        (cotangent.basis hc).reindex eqU
      have hb : (fun _ : Fin 1 => cotangent.dx πk y (t0 y)) = ⇑b := by
        funext i
        fin_cases i
        simp only [b, Module.Basis.coe_reindex, Function.comp_apply, cotangent.basis_apply, t0,
          P.rawOf_apply _ hy0]
        rfl
      rw [hb]
      exact (hx0.pow 2).mul (hvb.isUnit_volume_basis b)
    · have hy1 : y ∈ ProjectiveLine.chart (Sp k) 1 := by
        obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart y
        fin_cases i
        · exact (hy0 hi).elim
        · exact hi
      simp only [uRaw, hy0, ↓reduceIte, w1]
      have hx1 : IsUnit (PSpace.relX (Sp k) (1 : Fin 2) y) :=
        (PSpace.isUnit_relX (Sp k) 1 y).mpr hy1
      obtain ⟨_, _, hc⟩ := projectiveLine_chart_of_mem (1 : Fin 2) hy1
      let eqU : Unit ≃ Fin 1 :=
        ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun i => Subsingleton.elim _ _⟩
      let b : Module.Basis (Fin 1) (P.Os y) (cotangent πk y) :=
        (cotangent.basis hc).reindex eqU
      have hb : (fun _ : Fin 1 => cotangent.dx πk y (t1 y)) = ⇑b := by
        funext i
        fin_cases i
        simp only [b, Module.Basis.coe_reindex, Function.comp_apply, cotangent.basis_apply, t1,
          P.rawOf_apply _ hy1]
        rfl
      rw [hb]
      exact ((hx1.pow 2).mul (hvb.isUnit_volume_basis b)).neg
  have hu_reg : (O1 ^ 2 * canonical πk).Reg uRaw := by
    intro x
    obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart x
    fin_cases i
    · have hw0 : (O1 ^ 2 * canonical πk).RegAt x w0 := by
        have h1 : (O1 ^ 2).RegAt x ((PSpace.relX (Sp k) (0 : Fin 2)) ^ 2) :=
          ((PSpace.reg_relX (Sp k) (0 : Fin 2)).pow 2) x
        have h2 : (canonical πk).RegAt x
            (fun y => hvb.volume y (fun _ : Fin 1 => cotangent.dx πk y (t0 y))) :=
          hvb.regAt_volume fun _ =>
            cotangent.regAt_dx πk (P.regOn_rawOf (ProjectiveLine.chart (Sp k) 0) _ x hi)
        exact h1.mul h2
      refine hw0.congr ?_
      filter_upwards [(ProjectiveLine.chart (Sp k) 0).isOpen.mem_nhds hi] with y hy
      have hy' : y ∈ ProjectiveLine.chart (Sp k) 0 := hy
      simp only [uRaw, hy', ↓reduceIte]
    · have hw1 : (O1 ^ 2 * canonical πk).RegAt x w1 := by
        have h1 : (O1 ^ 2).RegAt x (-((PSpace.relX (Sp k) (1 : Fin 2)) ^ 2)) :=
          (((PSpace.reg_relX (Sp k) (1 : Fin 2)).pow 2) x).neg
        have h2 : (canonical πk).RegAt x
            (fun y => hvb.volume y (fun _ : Fin 1 => cotangent.dx πk y (t1 y))) :=
          hvb.regAt_volume fun _ =>
            cotangent.regAt_dx πk (P.regOn_rawOf (ProjectiveLine.chart (Sp k) 1) _ x hi)
        have hmul := h1.mul h2
        refine hmul.congr (Filter.Eventually.of_forall fun y => ?_)
        change -((PSpace.relX (Sp k) (1 : Fin 2) y) ^ 2) * _ = _
        rw [neg_mul]
      refine hw1.congr ?_
      filter_upwards [(ProjectiveLine.chart (Sp k) 1).isOpen.mem_nhds hi] with y hy
      by_cases hy0 : y ∈ ProjectiveLine.chart (Sp k) 0
      · simp only [uRaw, hy0, ↓reduceIte]
        exact (hoverlap y hy0 hy).symm
      · simp [uRaw, hy0]
  let u : P.Rawˣ := (Pi.isUnit_iff.mpr hu_unit).unit
  have heq : O1 ^ 2 * canonical πk = P.principalLine u :=
    LineBundle.Reg.eq_principalLine hu_reg
  refine ⟨u⁻¹, ?_⟩
  have h1 : P.principalLine u⁻¹ * (O1 ^ 2 * canonical πk) = 1 := by
    rw [heq, ← map_mul, inv_mul_cancel, map_one]
  calc P.principalLine u⁻¹ * canonical πk
      = (O1 ^ 2)⁻¹ * (P.principalLine u⁻¹ * (O1 ^ 2 * canonical πk)) := by
        rw [mul_left_comm (O1 ^ 2)⁻¹, inv_mul_cancel_left]
    _ = (O1 ^ 2)⁻¹ * 1 := by rw [h1]
    _ = O1 ^ (-2 : ℤ) := by rw [mul_one, zpow_neg, zpow_ofNat]

/-- Canonical bundle of `ℙ¹_ℚ`: `canonical π1 ≅ O1_P1 ^ (-2 : ℤ)`. -/
theorem canonical_P1Q : (canonical π1).Isomorphic (O1_P1 ^ (-2 : ℤ)) :=
  canonical_P1 ℚ

/-! ### Section 4: Evaluating homogeneous polynomials at `mkPt 0` -/

/-- For any local ring point `mkPt 0 s a` on `ℙ¹_R`, the coordinate `X₁` equals `a` times the unit
coordinate `X₀`. -/
lemma eval_relX_mkPt_zero {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]
    (s : (Sp R).pt A) (a : A) :
    IsUnit ((ProjectiveLine.mkPt 0 s a).eval (PSpace.relX (Sp R) (0 : Fin 2))) ∧
    (ProjectiveLine.mkPt 0 s a).eval (PSpace.relX (Sp R) (1 : Fin 2)) =
      (ProjectiveLine.mkPt 0 s a).eval (PSpace.relX (Sp R) (0 : Fin 2)) * a := by
  let x := ProjectiveLine.mkPt 0 s a
  have hx0 : x.support ∈ ProjectiveLine.chart (Sp R) 0 := ProjectiveLine.support_mkPt 0 s a
  have hunit : IsUnit (x.eval (PSpace.relX (Sp R) (0 : Fin 2))) := by
    rw [Scheme.pt.eval_def, isUnit_map_iff, PSpace.isUnit_relX]
    exact hx0
  refine ⟨hunit, ?_⟩
  let q : 𝔸(Unit; Sp R).pt A := AffineSpace.pt s (fun _ => a)
  have hxq : (ProjectiveLine.ofAffine (Sp R) 0).pt q = x := by
    rw [ProjectiveLine.ofAffine_pt, AffineSpace.pt_over]
    congr 1
    rw [← Scheme.pt.eval_rawOf_top]
    exact AffineSpace.eval_pt_raw s (fun _ => a) ()
  have hratio_raw :
      x.eval ((ProjectiveLine (Sp R)).rawOf (ProjectiveLine.chart (Sp R) 0)
        (ProjectiveLine.ratio (Sp R) 0)) = a := by
    rw [← hxq, Scheme.pt.eval_pt, Scheme.pt.eval_def, Scheme.Hom.rawMap_apply]
    have hle : (⊤ : 𝔸(Unit; Sp R).Opens) ≤
        ProjectiveLine.ofAffine (Sp R) 0 ⁻¹ᵁ ProjectiveLine.chart (Sp R) 0 :=
      ProjectiveLine.lands_ofAffine (Sp R) 0
    have hq0 : ProjectiveLine.ofAffine (Sp R) 0 q.support ∈ ProjectiveLine.chart (Sp R) 0 :=
      hle (show q.support ∈ (⊤ : 𝔸(Unit; Sp R).Opens) from trivial)
    rw [(ProjectiveLine (Sp R)).rawOf_apply _ hq0]
    have hc := RingHom.congr_fun
      (Scheme.Hom.comp_germOs_appLE (ProjectiveLine.ofAffine (Sp R) 0) hle
        (x := q.support) trivial)
      (ProjectiveLine.ratio (Sp R) 0)
    simp only [RingHom.comp_apply] at hc
    rw [hc]
    change q.evalOs (𝔸(Unit; Sp R).germOs ⊤ q.support trivial
      (ProjectiveLine.lands_ofAffine (Sp R) 0).coord) = a
    rw [ProjectiveLine.coord_ofAffine, Scheme.pt.evalOs_germOs_top, ← Scheme.pt.eval_rawOf_top]
    exact AffineSpace.eval_pt_raw s (fun _ => a) ()
  have hratio :
      x.evalOs ((ProjectiveLine (Sp R)).germOs (ProjectiveLine.chart (Sp R) 0) x.support hx0
        (ProjectiveLine.ratio (Sp R) 0)) = a := by
    rwa [Scheme.pt.eval_def, (ProjectiveLine (Sp R)).rawOf_apply _ hx0] at hratio_raw
  have hrel : PSpace.relX (Sp R) (0 : Fin 2) x.support *
      (ProjectiveLine (Sp R)).germOs (ProjectiveLine.chart (Sp R) 0) x.support hx0
        (ProjectiveLine.ratio (Sp R) 0) =
      PSpace.relX (Sp R) (1 : Fin 2) x.support :=
    PSpace.relX_mul_relRatio (Sp R) (0 : Fin 2) (1 : Fin 2) x.support hx0
  have heval := congrArg x.evalOs hrel
  rw [map_mul, hratio] at heval
  exact heval.symm

/-- Evaluation of a homogeneous binary polynomial `p` of degree `d` at `mkPt 0 s a`. -/
lemma eval_poly_mkPt_zero {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]
    {d : ℕ} {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous d)
    (s : (Sp R).pt A) (a : A) :
    (ProjectiveLine.mkPt 0 s a).eval (PSpace.poly p) =
      ((ProjectiveLine.mkPt 0 s a).eval (PSpace.relX (Sp R) (0 : Fin 2))) ^ d *
        MvPolynomial.eval₂Hom s.toRingHom (fun i : Fin 2 => if i = 0 then (1 : A) else a) p := by
  let x := ProjectiveLine.mkPt 0 s a
  obtain ⟨_, hX1⟩ := eval_relX_mkPt_zero s a
  have hpi : (prod.fst : ProjectiveLine (Sp R) ⟶ Sp R).pt x = s := ProjectiveLine.π_pt_mkPt 0 s a
  rw [PSpace.eval_poly, hpi]
  have hcoords : (fun i : Fin 2 => x.eval (PSpace.relX (Sp R) i)) =
      fun i : Fin 2 => x.eval (PSpace.relX (Sp R) 0) * (if i = 0 then (1 : A) else a) := by
    funext i
    fin_cases i
    · simp
    · simpa using hX1
  rw [hcoords]
  exact PSpace.hom_eval_scale hp _ _ _ (fun _ => by simp) (fun _ => by simp [x])

/-! ### Section 5: Marked boundary divisor on `ℙ¹_ℚ` and `ℙ¹_ℚ × ℙ¹_ℚ` -/

/-- The degree `k + 1` homogeneous polynomial `X₀ ∏_{j < k} (X₁ - j X₀)` cutting out
`{∞, 0, 1, …, k - 1}` on `ℙ¹_R`. -/
def markedPoly (R : Type) [CommRing R] (k : ℕ) : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 *
    ∏ j ∈ Finset.range k, (MvPolynomial.X 1 - MvPolynomial.C (j : R) * MvPolynomial.X 0)

lemma markedPoly_isHomogeneous (R : Type) [CommRing R] (k : ℕ) :
    (markedPoly R k).IsHomogeneous (k + 1) := by
  unfold markedPoly
  have hprod : (∏ j ∈ Finset.range k,
      (MvPolynomial.X (R := R) (1 : Fin 2) - MvPolynomial.C (j : R) * MvPolynomial.X 0)).IsHomogeneous k := by
    simpa using MvPolynomial.IsHomogeneous.prod (Finset.range k)
      (fun j => MvPolynomial.X (R := R) (1 : Fin 2) - MvPolynomial.C (j : R) * MvPolynomial.X 0)
      (fun _ => 1) fun j _ =>
      (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).sub
        (MvPolynomial.isHomogeneous_C_mul_X (j : R) (0 : Fin 2))
  simpa [add_comm] using (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).mul hprod

lemma markedPoly_map {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (k : ℕ) :
    MvPolynomial.map f (markedPoly R k) = markedPoly A k := by
  simp [markedPoly, map_mul, map_prod, map_sub, map_natCast]

/-- Evaluation of `markedPoly R k` at `(1, a)` equals `∏_{j < k} (a - j)`. -/
lemma eval₂_markedPoly {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (k : ℕ) (a : A) :
    MvPolynomial.eval₂Hom f (fun i : Fin 2 => if i = 0 then (1 : A) else a) (markedPoly R k) =
      ∏ j ∈ Finset.range k, (a - (j : A)) := by
  simp [markedPoly, map_mul, map_prod, map_sub, map_natCast]

/-- For block start `x ≥ 1` and length `k ≥ 1`, evaluating `∏_{j < k} ((x + k - 1) - j)` recovers
`blockProd k x`. -/
lemma prod_end_sub_eq_blockProd {k x : ℕ} (hk : 1 ≤ k) :
    (∏ j ∈ Finset.range k, (((x + k - 1 : ℕ) : ℤ) - (j : ℤ))) = (blockProd k x : ℤ) := by
  unfold blockProd
  rw [Nat.cast_prod]
  refine Finset.prod_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_range] at hj₁ hj₂
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨k - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have h1 : j ≤ x + k - 1 := by omega
    have h2 : (x + k - 1) - j = x + (k - 1 - j) := by omega
    zify [h1] at h2 ⊢
    omega

/-- The defining raw section of `{∞, 0, 1, …, k - 1}` on `ℙ¹_ℚ`. -/
def markedSection (k : ℕ) : P1Q.Raw :=
  PSpace.poly (markedPoly ℚ k)

lemma reg_markedSection (k : ℕ) : (O1_P1 ^ (k + 1)).Reg (markedSection k) :=
  PSpace.reg_poly (markedPoly_isHomogeneous ℚ k)

/-- The marked reduced divisor `{∞, 0, 1, …, k - 1} ⊂ ℙ¹_ℚ`. -/
def markedP1 (k : ℕ) : Set P1Q :=
  (P1Q.unitOpen (markedSection k) : Set P1Q)ᶜ

lemma markedP1_isClosed (k : ℕ) : IsClosed (markedP1 k) :=
  (P1Q.unitOpen (markedSection k)).isOpen.isClosed_compl

lemma pt1_notMem_markedP1 {k : ℕ} {a : ℤ} (ha : (k : ℤ) ≤ a) :
    (pt1 a).support ∉ markedP1 k := by
  unfold markedP1
  rw [Set.mem_compl_iff, not_not]
  change (pt1 a).support ∈ P1Q.unitOpen (markedSection k)
  rw [(reg_markedSection k).mem_unitOpen, ← isUnit_map_iff (pt1 a).evalOs, ← Scheme.pt.eval_def]
  rw [pt1, markedSection, eval_poly_mkPt_zero (markedPoly_isHomogeneous ℚ k), eval₂_markedPoly]
  obtain ⟨h0, _⟩ := eval_relX_mkPt_zero (Sp.pt (RingHom.id ℚ)) (a : ℚ)
  refine (h0.pow (k + 1)).mul (isUnit_iff_ne_zero.mpr ?_)
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  have hlt : ((j : ℚ)) < (a : ℚ) := by
    have : (j : ℤ) < a := by omega
    exact_mod_cast this
  exact sub_ne_zero.mpr hlt.ne'

lemma markedP1_ne_univ (k : ℕ) : markedP1 k ≠ Set.univ := fun h =>
  pt1_notMem_markedP1 (a := (k : ℤ)) le_rfl (h.symm ▸ Set.mem_univ _)

lemma markedP1_snc (k : ℕ) : SNC π1 (markedP1 k) :=
  Lang.curve_snc π1 (markedP1_isClosed k) (markedP1_ne_univ k)

/-- Local-ring sandwich criterion: if a regular section `s` of `L` has `Ideal.span {s x} = maximalIdeal`
at every point `x` where `s` vanishes, then `s` cuts out the reduced boundary ideal of its zero locus. -/
private lemma cuts_boundary_of_span_eq_maximal {X : Scheme.{0}} {L : X.Line} {s : X.Raw}
    (hs : L.Reg s)
    (hmax : ∀ x, ¬ IsUnit (s x) → Ideal.span {s x} = IsLocalRing.maximalIdeal (X.Os x)) :
    Cuts (boundaryIdeal ((X.unitOpen s : Set X)ᶜ)) L s := by
  refine ⟨hs, fun x => ?_⟩
  obtain ⟨I, hI⟩ := Scheme.IdealSheafData.exists_ideal_line hs
  have hZ_closed : IsClosed ((X.unitOpen s : Set X)ᶜ) := (X.unitOpen s).isOpen.isClosed_compl
  have hle_I : I ≤ boundaryIdeal ((X.unitOpen s : Set X)ᶜ) := by
    rw [le_boundaryIdeal_iff]
    intro y hy
    change y ∈ I.support
    rw [Scheme.IdealSheafData.mem_support_iff_stalk_ne_top, hI]
    exact fun h => hy (hs.mem_unitOpen.mpr (Ideal.span_singleton_eq_top.mp h))
  have hle_stalk : Ideal.span {s x} ≤ (boundaryIdeal ((X.unitOpen s : Set X)ᶜ)).stalk x := by
    rw [← hI x]
    exact Scheme.IdealSheafData.stalk_mono hle_I x
  refine le_antisymm ?_ hle_stalk
  by_cases hu : IsUnit (s x)
  · rw [Ideal.span_singleton_eq_top.mpr hu]
    exact le_top
  · rw [hmax x hu]
    have hmem : x ∈ (boundaryIdeal ((X.unitOpen s : Set X)ᶜ)).support := by
      rw [mem_support_boundaryIdeal hZ_closed]
      exact fun hx => hu (hs.mem_unitOpen.mp hx)
    have hne_top : (boundaryIdeal ((X.unitOpen s : Set X)ᶜ)).stalk x ≠ ⊤ := by
      rwa [Scheme.IdealSheafData.mem_support_iff_stalk_ne_top] at hmem
    exact IsLocalRing.le_maximalIdeal hne_top

private lemma span_X_sub_C_isMaximal (c : ℚ) :
    (Ideal.span ({Polynomial.X - Polynomial.C c} : Set (Polynomial ℚ))).IsMaximal := by
  have hirr : Irreducible (Polynomial.X - Polynomial.C c : Polynomial ℚ) :=
    Polynomial.irreducible_X_sub_C c
  exact PrincipalIdealRing.isMaximal_of_irreducible hirr

private lemma ofPoly_rawMap_markedSection_zero (k : ℕ) (y : Sp (Polynomial ℚ)) :
    ∃ u : ((Sp (Polynomial ℚ)).Os y)ˣ,
      (ProjectiveLine.ofPoly ℚ 0).rawMap (markedSection k) y =
        u.val * (Sp (Polynomial ℚ)).germOs ⊤ y trivial
          (Sp.global (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ)))) := by
  let x := ProjectiveLine.ofPoly ℚ 0 y
  have hx0 : x ∈ ProjectiveLine.chart (Sp ℚ) 0 := by
    change x ∈ (ProjectiveLine.chart (Sp ℚ) 0 : Set _)
    rw [← ProjectiveLine.range_ofPoly ℚ 0]
    exact ⟨y, rfl⟩
  have hpoly : PSpace.poly (markedPoly ℚ k) x =
      PSpace.relX (Sp ℚ) (0 : Fin 2) x ^ (k + 1) *
        (ProjectiveLine (Sp ℚ)).germOs (ProjectiveLine.chart (Sp ℚ) 0) x hx0
          (PSpace.chartPoly (0 : Fin 2) (markedPoly ℚ k)) :=
    PSpace.poly_eq (0 : Fin 2) (markedPoly_isHomogeneous ℚ k) x hx0
  have hu0 : IsUnit (PSpace.relX (Sp ℚ) (0 : Fin 2) x) :=
    (PSpace.isUnit_relX (Sp ℚ) 0 x).mpr hx0
  have hu : IsUnit ((ProjectiveLine.ofPoly ℚ 0).mapOs y ((PSpace.relX (Sp ℚ) (0 : Fin 2) x) ^ (k + 1))) :=
    (hu0.pow (k + 1)).map _
  refine ⟨hu.unit, ?_⟩
  change (ProjectiveLine.ofPoly ℚ 0).mapOs y (PSpace.poly (markedPoly ℚ k) x) = _
  rw [hpoly, map_mul]
  congr 1
  have hle : (⊤ : (Sp (Polynomial ℚ)).Opens) ≤
      ProjectiveLine.ofPoly ℚ 0 ⁻¹ᵁ ProjectiveLine.chart (Sp ℚ) 0 :=
    ProjectiveLine.lands_ofPoly ℚ 0
  have hcg : (ProjectiveLine.ofPoly ℚ 0).mapOs y
      ((ProjectiveLine (Sp ℚ)).germOs (ProjectiveLine.chart (Sp ℚ) 0) x hx0
        (PSpace.chartPoly (0 : Fin 2) (markedPoly ℚ k))) =
      (Sp (Polynomial ℚ)).germOs ⊤ y trivial
        (((ProjectiveLine.ofPoly ℚ 0).appLE (ProjectiveLine.chart (Sp ℚ) 0) ⊤ hle)
          (PSpace.chartPoly (0 : Fin 2) (markedPoly ℚ k))) :=
    RingHom.congr_fun
      (Scheme.Hom.comp_germOs_appLE (ProjectiveLine.ofPoly ℚ 0) hle (x := y) trivial)
      (PSpace.chartPoly (0 : Fin 2) (markedPoly ℚ k))
  rw [hcg]
  congr 1
  have happ : ((ProjectiveLine.ofPoly ℚ 0).appLE (ProjectiveLine.chart (Sp ℚ) 0) ⊤ hle)
      (PSpace.chartPoly (0 : Fin 2) (markedPoly ℚ k)) =
      Sp.global (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ))) := by
    let f : Γ(Sp ℚ ⨯ PSpace (Fin 2), PSpace.relChart (Sp ℚ) 0) →+* Γ(Sp (Polynomial ℚ), ⊤) :=
      ((ProjectiveLine.ofPoly ℚ 0).appLE (ProjectiveLine.chart (Sp ℚ) 0) ⊤ hle).hom
    have hX0 : f (PSpace.relRatio (Sp ℚ) (0 : Fin 2) (0 : Fin 2)) = 1 := by
      rw [PSpace.relRatio_self, map_one]
    have hX1 : f (PSpace.relRatio (Sp ℚ) (0 : Fin 2) (1 : Fin 2)) = Sp.global Polynomial.X :=
      ProjectiveLine.coord_ofPoly ℚ 0
    change f (PSpace.chartPoly (0 : Fin 2) (markedPoly ℚ k)) = _
    simp only [markedPoly, map_mul, map_prod, map_sub, PSpace.chartPoly_X, hX0, hX1,
      one_mul, mul_one, map_natCast]
  exact happ

private lemma ofPoly_rawMap_markedSection_one (k : ℕ) (y : Sp (Polynomial ℚ)) :
    ∃ u : ((Sp (Polynomial ℚ)).Os y)ˣ,
      (ProjectiveLine.ofPoly ℚ 1).rawMap (markedSection k) y =
        u.val * (Sp (Polynomial ℚ)).germOs ⊤ y trivial
          (Sp.global (Polynomial.X * ∏ j ∈ Finset.range k, (1 - Polynomial.C (j : ℚ) * Polynomial.X))) := by
  let x := ProjectiveLine.ofPoly ℚ 1 y
  have hx1 : x ∈ ProjectiveLine.chart (Sp ℚ) 1 := by
    change x ∈ (ProjectiveLine.chart (Sp ℚ) 1 : Set _)
    rw [← ProjectiveLine.range_ofPoly ℚ 1]
    exact ⟨y, rfl⟩
  have hpoly : PSpace.poly (markedPoly ℚ k) x =
      PSpace.relX (Sp ℚ) (1 : Fin 2) x ^ (k + 1) *
        (ProjectiveLine (Sp ℚ)).germOs (ProjectiveLine.chart (Sp ℚ) 1) x hx1
          (PSpace.chartPoly (1 : Fin 2) (markedPoly ℚ k)) :=
    PSpace.poly_eq (1 : Fin 2) (markedPoly_isHomogeneous ℚ k) x hx1
  have hu1 : IsUnit (PSpace.relX (Sp ℚ) (1 : Fin 2) x) :=
    (PSpace.isUnit_relX (Sp ℚ) 1 x).mpr hx1
  have hu : IsUnit ((ProjectiveLine.ofPoly ℚ 1).mapOs y ((PSpace.relX (Sp ℚ) (1 : Fin 2) x) ^ (k + 1))) :=
    (hu1.pow (k + 1)).map _
  refine ⟨hu.unit, ?_⟩
  change (ProjectiveLine.ofPoly ℚ 1).mapOs y (PSpace.poly (markedPoly ℚ k) x) = _
  rw [hpoly, map_mul]
  congr 1
  have hle : (⊤ : (Sp (Polynomial ℚ)).Opens) ≤
      ProjectiveLine.ofPoly ℚ 1 ⁻¹ᵁ ProjectiveLine.chart (Sp ℚ) 1 :=
    ProjectiveLine.lands_ofPoly ℚ 1
  have hcg : (ProjectiveLine.ofPoly ℚ 1).mapOs y
      ((ProjectiveLine (Sp ℚ)).germOs (ProjectiveLine.chart (Sp ℚ) 1) x hx1
        (PSpace.chartPoly (1 : Fin 2) (markedPoly ℚ k))) =
      (Sp (Polynomial ℚ)).germOs ⊤ y trivial
        (((ProjectiveLine.ofPoly ℚ 1).appLE (ProjectiveLine.chart (Sp ℚ) 1) ⊤ hle)
          (PSpace.chartPoly (1 : Fin 2) (markedPoly ℚ k))) :=
    RingHom.congr_fun
      (Scheme.Hom.comp_germOs_appLE (ProjectiveLine.ofPoly ℚ 1) hle (x := y) trivial)
      (PSpace.chartPoly (1 : Fin 2) (markedPoly ℚ k))
  rw [hcg]
  congr 1
  let f : Γ(Sp ℚ ⨯ PSpace (Fin 2), PSpace.relChart (Sp ℚ) 1) →+* Γ(Sp (Polynomial ℚ), ⊤) :=
    ((ProjectiveLine.ofPoly ℚ 1).appLE (ProjectiveLine.chart (Sp ℚ) 1) ⊤ hle).hom
  have hX1 : f (PSpace.relRatio (Sp ℚ) (1 : Fin 2) (1 : Fin 2)) = 1 := by
    rw [PSpace.relRatio_self, map_one]
  have hX0 : f (PSpace.relRatio (Sp ℚ) (1 : Fin 2) (0 : Fin 2)) = Sp.global Polynomial.X :=
    ProjectiveLine.coord_ofPoly ℚ 1
  change f (PSpace.chartPoly (1 : Fin 2) (markedPoly ℚ k)) = _
  simp only [markedPoly, map_mul, map_prod, map_sub, PSpace.chartPoly_X, hX0, hX1,
    map_natCast, map_one]

/-- On `Sp (Polynomial ℚ)`, if `f = g * h` where `Ideal.span {g}` is maximal, `g ∈ y.asIdeal`, and
`h ∉ y.asIdeal`, then the germ of `f` generates the maximal ideal of the stalk at `y`. -/
private lemma germ_span_eq_maximal_spec (y : Sp (Polynomial ℚ)) {g h : Polynomial ℚ}
    (hg_max : (Ideal.span ({g} : Set (Polynomial ℚ))).IsMaximal)
    (hg_mem : g ∈ y.asIdeal) (hh_notMem : h ∉ y.asIdeal) :
    Ideal.span {(Sp (Polynomial ℚ)).germOs ⊤ y trivial (Sp.global (g * h))} =
      IsLocalRing.maximalIdeal ((Sp (Polynomial ℚ)).Os y) := by
  have hy_eq : y.asIdeal = Ideal.span {g} :=
    (hg_max.eq_of_le y.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem y.asIdeal).mpr hg_mem)).symm
  let φ : Polynomial ℚ →+* (Sp (Polynomial ℚ)).Os y := ((Sp (Polynomial ℚ)).ptOs y).toRingHom
  have hφ : ∀ r : Polynomial ℚ, (Sp (Polynomial ℚ)).germOs ⊤ y trivial (Sp.global r) = φ r :=
    fun r => (Sp.raw_eq_germ r y).symm.trans (Sp.raw_apply r y)
  have hh_unit : IsUnit (φ h) := by
    rw [← Sp.raw_apply h y, Sp.raw_unit_iff]
    exact hh_notMem
  have hspan_gh : Ideal.span {φ (g * h)} = Ideal.span {φ g} := by
    rw [map_mul, Ideal.span_singleton_mul_right_unit hh_unit]
  rw [hφ (g * h), hspan_gh]
  have hmax_map : IsLocalRing.maximalIdeal ((Sp (Polynomial ℚ)).Os y) =
      y.asIdeal.map φ := by
    let := φ.toAlgebra
    have : y.asIdeal.IsPrime := y.isPrime
    have : IsLocalization.AtPrime ((Sp (Polynomial ℚ)).Os y) y.asIdeal := Sp.isLocalization_ptOs y
    exact (IsLocalization.AtPrime.map_eq_maximalIdeal y.asIdeal ((Sp (Polynomial ℚ)).Os y)).symm
  rw [hmax_map, hy_eq, Ideal.map_span, Set.image_singleton]

/-- `markedSection k` cuts out the reduced boundary ideal `boundaryIdeal (markedP1 k)`. -/
theorem cuts_markedP1 (k : ℕ) :
    Cuts (boundaryIdeal (markedP1 k)) (O1_P1 ^ (k + 1)) (markedSection k) := by
  refine cuts_boundary_of_span_eq_maximal (reg_markedSection k) fun x hxu => ?_
  by_cases hx0 : x ∈ ProjectiveLine.chart (Sp ℚ) 0
  · obtain ⟨y, rfl⟩ : x ∈ Set.range (ProjectiveLine.ofPoly ℚ 0) := by
      rwa [ProjectiveLine.range_ofPoly]
    obtain ⟨u, hu⟩ := ofPoly_rawMap_markedSection_zero k y
    have hbi := ConcreteCategory.bijective_of_isIso ((ProjectiveLine.ofPoly ℚ 0).stalkMap y)
    let e : P1Q.Os (ProjectiveLine.ofPoly ℚ 0 y) ≃+* (Sp (Polynomial ℚ)).Os y :=
      RingEquiv.ofBijective ((ProjectiveLine.ofPoly ℚ 0).mapOs y) hbi
    have hnu : ¬ IsUnit (e (markedSection k (ProjectiveLine.ofPoly ℚ 0 y))) := fun h =>
      hxu (by simpa using h.map e.symm.toRingHom)
    change ¬ IsUnit ((ProjectiveLine.ofPoly ℚ 0).rawMap (markedSection k) y) at hnu
    rw [hu, IsUnit.mul_iff] at hnu
    have hnu_prod : ¬ IsUnit ((Sp (Polynomial ℚ)).germOs ⊤ y trivial
        (Sp.global (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ))))) :=
      fun h => hnu ⟨u.isUnit, h⟩
    have hmem_prod : (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ))) ∈ y.asIdeal := by
      by_contra hn
      exact hnu_prod (by rw [← Sp.raw_eq_germ]; exact (Sp.raw_unit_iff y _).mpr hn)
    obtain ⟨j₀, hj₀, hmem_j₀⟩ := (y.isPrime.prod_mem_iff).mp hmem_prod
    let rest : Polynomial ℚ :=
      ∏ j ∈ (Finset.range k).erase j₀, (Polynomial.X - Polynomial.C (j : ℚ))
    have hfac : (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ))) =
        (Polynomial.X - Polynomial.C (j₀ : ℚ)) * rest :=
      (Finset.mul_prod_erase (Finset.range k) _ hj₀).symm
    have hrest_notMem : rest ∉ y.asIdeal := by
      intro hrm
      obtain ⟨j₁, hj₁, hmem_j₁⟩ := (y.isPrime.prod_mem_iff).mp hrm
      have hne : j₁ ≠ j₀ := Finset.ne_of_mem_erase hj₁
      have hsub : Polynomial.C ((j₀ : ℚ) - (j₁ : ℚ)) ∈ y.asIdeal := by
        have eq : Polynomial.C ((j₀ : ℚ) - (j₁ : ℚ)) =
            (Polynomial.X - Polynomial.C (j₁ : ℚ)) - (Polynomial.X - Polynomial.C (j₀ : ℚ)) := by
          rw [map_sub]; ring
        rw [eq]
        exact y.asIdeal.sub_mem hmem_j₁ hmem_j₀
      have hunitC : IsUnit (Polynomial.C ((j₀ : ℚ) - (j₁ : ℚ))) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hne.symm))).map Polynomial.C
      exact y.isPrime.ne_top (y.asIdeal.eq_top_of_isUnit_mem hsub hunitC)
    have hspan_y : Ideal.span {e (markedSection k (ProjectiveLine.ofPoly ℚ 0 y))} =
        IsLocalRing.maximalIdeal ((Sp (Polynomial ℚ)).Os y) := by
      change Ideal.span {(ProjectiveLine.ofPoly ℚ 0).rawMap (markedSection k) y} = _
      rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit, hfac]
      exact germ_span_eq_maximal_spec y (span_X_sub_C_isMaximal (j₀ : ℚ)) hmem_j₀ hrest_notMem
    have hmax_e : (IsLocalRing.maximalIdeal (P1Q.Os (ProjectiveLine.ofPoly ℚ 0 y))).map e.toRingHom =
        IsLocalRing.maximalIdeal ((Sp (Polynomial ℚ)).Os y) :=
      IsLocalRing.map_ringEquiv_maximalIdeal e
    have hspan_map : (Ideal.span {markedSection k (ProjectiveLine.ofPoly ℚ 0 y)}).map e.toRingHom =
        (IsLocalRing.maximalIdeal (P1Q.Os (ProjectiveLine.ofPoly ℚ 0 y))).map e.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton, hmax_e]
      exact hspan_y
    have hback := congrArg (Ideal.map e.symm.toRingHom) hspan_map
    simpa [Ideal.map_map] using hback
  · have hx1 : x ∈ ProjectiveLine.chart (Sp ℚ) 1 := by
      obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart x
      fin_cases i
      · exact (hx0 hi).elim
      · exact hi
    obtain ⟨y, rfl⟩ : x ∈ Set.range (ProjectiveLine.ofPoly ℚ 1) := by
      rwa [ProjectiveLine.range_ofPoly]
    obtain ⟨u, hu⟩ := ofPoly_rawMap_markedSection_one k y
    have hbi := ConcreteCategory.bijective_of_isIso ((ProjectiveLine.ofPoly ℚ 1).stalkMap y)
    let e : P1Q.Os (ProjectiveLine.ofPoly ℚ 1 y) ≃+* (Sp (Polynomial ℚ)).Os y :=
      RingEquiv.ofBijective ((ProjectiveLine.ofPoly ℚ 1).mapOs y) hbi
    have hX_mem : Polynomial.X ∈ y.asIdeal := by
      by_contra hn
      have hpre : y ∈ ProjectiveLine.ofPoly ℚ 1 ⁻¹ᵁ ProjectiveLine.chart (Sp ℚ) 0 := by
        rw [ProjectiveLine.preimage_ofPoly ℚ one_ne_zero,
          (Sp (Polynomial ℚ)).mem_basicOpen (Sp.global Polynomial.X) y
            (show y ∈ (⊤ : (Sp (Polynomial ℚ)).Opens) from trivial)]
        change IsUnit ((Sp (Polynomial ℚ)).germOs ⊤ y trivial (Sp.global Polynomial.X))
        rw [← Sp.raw_eq_germ, Sp.raw_unit_iff]
        exact hn
      exact hx0 hpre
    let rest : Polynomial ℚ :=
      ∏ j ∈ Finset.range k, (1 - Polynomial.C (j : ℚ) * Polynomial.X)
    have hrest_notMem : rest ∉ y.asIdeal := by
      intro hrm
      obtain ⟨j₁, _, hmem_j₁⟩ := (y.isPrime.prod_mem_iff).mp hrm
      have h1 : (1 : Polynomial ℚ) ∈ y.asIdeal := by
        have eq : (1 : Polynomial ℚ) =
            (1 - Polynomial.C (j₁ : ℚ) * Polynomial.X) + Polynomial.C (j₁ : ℚ) * Polynomial.X := by
          ring
        rw [eq]
        exact y.asIdeal.add_mem hmem_j₁ (y.asIdeal.mul_mem_left _ hX_mem)
      exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hX_max : (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))).IsMaximal := by
      simpa using span_X_sub_C_isMaximal 0
    have hspan_y : Ideal.span {e (markedSection k (ProjectiveLine.ofPoly ℚ 1 y))} =
        IsLocalRing.maximalIdeal ((Sp (Polynomial ℚ)).Os y) := by
      change Ideal.span {(ProjectiveLine.ofPoly ℚ 1).rawMap (markedSection k) y} = _
      rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit]
      exact germ_span_eq_maximal_spec y hX_max hX_mem hrest_notMem
    have hmax_e : (IsLocalRing.maximalIdeal (P1Q.Os (ProjectiveLine.ofPoly ℚ 1 y))).map e.toRingHom =
        IsLocalRing.maximalIdeal ((Sp (Polynomial ℚ)).Os y) :=
      IsLocalRing.map_ringEquiv_maximalIdeal e
    have hspan_map : (Ideal.span {markedSection k (ProjectiveLine.ofPoly ℚ 1 y)}).map e.toRingHom =
        (IsLocalRing.maximalIdeal (P1Q.Os (ProjectiveLine.ofPoly ℚ 1 y))).map e.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton, hmax_e]
      exact hspan_y
    have hback := congrArg (Ideal.map e.symm.toRingHom) hspan_map
    simpa [Ideal.map_map] using hback

theorem boundaryLine_markedP1 (k : ℕ) :
    (boundaryLine (markedP1 k)).Isomorphic (O1_P1 ^ (k + 1)) :=
  (cuts_boundary (markedP1_snc k).isCartier).isomorphic (cuts_markedP1 k) (markedP1_snc k).isCartier

theorem logCanonical_P1Q {k : ℕ} (hk : 1 ≤ k) :
    (logCanonical π1 (markedP1 k)).Isomorphic (O1_P1 ^ (k - 1)) := by
  unfold logCanonical
  have h1 : (canonical π1 * boundaryLine (markedP1 k)).Isomorphic
      (O1_P1 ^ (-2 : ℤ) * O1_P1 ^ (k + 1)) :=
    canonical_P1Q.mul (boundaryLine_markedP1 k)
  have hexp : O1_P1 ^ (-2 : ℤ) * O1_P1 ^ (k + 1) = O1_P1 ^ (k - 1) := by
    rw [← zpow_natCast O1_P1 (k + 1), ← zpow_add, ← zpow_natCast O1_P1 (k - 1)]
    congr 1
    omega
  rw [hexp] at h1
  exact h1

/-- The SNC marked boundary divisor `D = p₂⁻¹(markedP1 l) ∪ p₁⁻¹(markedP1 k)` on `ℙ¹_ℚ × ℙ¹_ℚ`. -/
def markedDivisor (k l : ℕ) : Set P1ProdQ :=
  p2 ⁻¹' markedP1 l ∪ p1 ⁻¹' markedP1 k

theorem markedDivisor_snc (k l : ℕ) : SNC π (markedDivisor k l) :=
  ((markedP1_snc l).baseChange (ProjectiveLine.isPullback_map π1)).comp (markedP1_snc k)

theorem markedDivisor_nc (k l : ℕ) : NC π (markedDivisor k l) :=
  (markedDivisor_snc k l).nc

theorem logCanonical_P1ProdQ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (logCanonical π (markedDivisor k l)).Isomorphic
      (p1.lineMap O1_P1 ^ (k - 1) * p2.lineMap O1_P1 ^ (l - 1)) := by
  have hH' : SNC p1 (p2 ⁻¹' markedP1 l) :=
    (markedP1_snc l).baseChange (ProjectiveLine.isPullback_map π1)
  have hcomp := canonicalSpec.logCanonical_comp hH' (markedP1_snc k)
    (projectiveLine_constRdim P1Q) (projectiveLine_constRdim (Sp ℚ))
  have hbc := canonicalSpec.logCanonical_baseChange
    (ProjectiveLine.isPullback_map π1) (markedP1_snc l).nc (projectiveLine_constRdim (Sp ℚ))
  have h2 := hcomp.trans (hbc.mul (.refl _))
  have h3 := h2.trans
    (((logCanonical_P1Q hl).pull p2).mul ((logCanonical_P1Q hk).pull p1))
  rw [map_pow, map_pow, mul_comm] at h3
  exact h3

/-! ### Section 6: Ampleness and bigness of `segreAmple = 𝒪(1, 1)` -/

theorem isAmple_segreAmple : segreAmple.IsAmple := by
  let f : P1ProdQ ⟶ PSpace (Fin 2 × Fin 2) :=
    prod.lift (p1 ≫ prod.snd) prod.snd ≫ PSpace.segre (Fin 2) (Fin 2)
  have hline : (f.lineMap (PSpace.O1 (Fin 2 × Fin 2))).Isomorphic segreAmple := by
    have h1 := (PSpace.lineMap_segre (Fin 2) (Fin 2)).pull (prod.lift (p1 ≫ prod.snd) prod.snd)
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap] at h1
    simpa only [f, segreAmple, O1_P1, p2, map_mul, ← MonoidHom.comp_apply,
      ← Scheme.Hom.comp_lineMap, prod.lift_fst, prod.lift_snd, PSpace.lineMap_relO1,
      Category.assoc, ProjectiveLine.map_snd] using h1
  have haff : IsAffineHom f := by
    let g : P1ProdQ ⟶ Sp ℚ ⨯ (PSpace (Fin 2) ⨯ PSpace (Fin 2)) :=
      prod.lift π (prod.lift (p1 ≫ prod.snd) prod.snd)
    have hg_iso : IsIso g := by
      refine ⟨prod.lift (prod.lift prod.fst (prod.snd ≫ prod.fst)) (prod.snd ≫ prod.snd), ?_, ?_⟩
      · apply prod.hom_ext
        · apply prod.hom_ext <;> simp [g, π, p1, π1, ProjectiveLine.π]
        · simp [g]
      · apply prod.hom_ext
        · simp [g, π, p1, π1, ProjectiveLine.π]
        · apply prod.hom_ext <;> simp [g, p1, ProjectiveLine.π]
    have hfac : f = g ≫ prod.map (𝟙 (Sp ℚ)) (PSpace.segre (Fin 2) (Fin 2)) ≫ prod.snd := by
      simp [f, g]
    have hclosed : IsClosedImmersion (prod.map (𝟙 (Sp ℚ)) (PSpace.segre (Fin 2) (Fin 2))) :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion)
        (IsPullback.of_prod_snd_with_id (PSpace.segre (Fin 2) (Fin 2)) (Sp ℚ)) inferInstance
    have hsnd : IsAffineHom (prod.snd : Sp ℚ ⨯ PSpace (Fin 2 × Fin 2) ⟶ PSpace (Fin 2 × Fin 2)) :=
      MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasBinaryProduct' (Sp ℚ) (PSpace (Fin 2 × Fin 2))) inferInstance
    rw [hfac]
    infer_instance
  exact ((PSpace.isAmple_O1 (Fin 2 × Fin 2)).pull_affine f).of_isomorphic hline

theorem big_segreAmple : Big segreAmple := isAmple_segreAmple.big

/-! ### Section 7: Weil height estimates at `pt1 a` and `ptOfInts a b` -/

lemma projectiveHeight_pt1 (a : ℤ) :
    projectiveHeight (fun i : Fin 2 => (pt1 a).eval (PSpace.relX (Sp ℚ) i)) =
      Real.log (max 1 ‖a‖) := by
  obtain ⟨h0, h1⟩ := eval_relX_mkPt_zero (Sp.pt (RingHom.id ℚ)) (a : ℚ)
  let c : ℚ := (pt1 a).eval (PSpace.relX (Sp ℚ) (0 : Fin 2))
  have hc : c ≠ 0 := h0.ne_zero
  let v : Fin 2 → ℤ := fun i => if i = 0 then 1 else a
  have hvec : (fun i : Fin 2 => (pt1 a).eval (PSpace.relX (Sp ℚ) i)) =
      fun i : Fin 2 => c * (v i : ℚ) := by
    funext i
    fin_cases i
    · simp [c, v]
    · simpa [c, v, pt1] using h1
  rw [hvec, projectiveHeight_mul (Set.finite_range _) hc,
    projectiveHeight_intCast_of_one ℚ (Set.finite_range v) 0 rfl]
  congr 1
  have hbdd : BddAbove (Set.range fun i : Fin 2 => ‖v i‖) := (Set.finite_range _).bddAbove
  refine le_antisymm (ciSup_le fun i => ?_) (max_le ?_ ?_)
  · fin_cases i
    · simp [v]
    · simp [v]
  · simpa [v] using le_ciSup hbdd (0 : Fin 2)
  · simpa [v] using le_ciSup hbdd (1 : Fin 2)

lemma exists_weilHeight_O1 :
    ∃ (h1 : P1Q → ℝ), IsWeil O1_P1 h1 ∧
      ∃ B : ℝ, ∀ a : ℤ, |h1 (pt1 a).support - Real.log (max 1 ‖a‖)| ≤ B := by
  obtain ⟨h1, hh1⟩ := heightSpec.exists_height π1 O1_P1
  obtain ⟨B, hB⟩ := hh1.projective centerSpec π1 (PSpace.generates_relX (Sp ℚ) (Fin 2))
  refine ⟨h1, hh1, B, fun a => ?_⟩
  rw [← projectiveHeight_pt1 a]
  exact hB (pt1 a)

/-! ### Section 8: Explicit proper `ℤ`-model `M` and truncated counting bound -/

/-- The base ring `R₀ = countingBase ∅ ≅ ℤ`. -/
abbrev R0 : Type := countingBase (K := ℚ) ∅

/-- Canonical inclusion `R₀ →+* ℚ`. -/
abbrev ιR0 : R0 →+* ℚ := (countingBase (K := ℚ) ∅).val.toRingHom

/-- The proper model `ℙ¹_{R₀} ×_{R₀} ℙ¹_{R₀}` for `π : ℙ¹_ℚ × ℙ¹_ℚ ⟶ Sp ℚ`. -/
def prodModel : ReductionModel π where
  S := ∅
  Y := ProjectiveLine (ProjectiveLine (Sp R0))
  model := ProjectiveLine.π (ProjectiveLine (Sp R0)) ≫ ProjectiveLine.π (Sp R0)
  proper := inferInstance
  j := ProjectiveLine.map (ProjectiveLine.map (Sp.map ιR0))
  pb := (ProjectiveLine.isPullback_map (ProjectiveLine.map (Sp.map ιR0))).paste_vert
    (ProjectiveLine.isPullback_map (Sp.map ιR0))

private def r0ToFinRing (w : FinPlace ℚ) : R0 →+* finRing w :=
  ιR0.codRestrict (finRing w) fun a => by
    rw [mem_finRing, FinPlace.abv_le_one_iff]
    exact a.property w (Finset.notMem_empty w)

private def modelLift (w : FinPlace ℚ) (a b : ℤ) : prodModel.Y.pt (finRing w) :=
  ProjectiveLine.mkPt 0
    (ProjectiveLine.mkPt 0 (Sp.pt (r0ToFinRing w)) (a : finRing w))
    (b : finRing w)

private lemma modelLift_map (w : FinPlace ℚ) (a b : ℤ) :
    (modelLift w a b).map (finRing w).subtype = prodModel.j.pt (ptOfInts a b) := by
  unfold modelLift prodModel ptOfInts pt1
  simp only [ProjectiveLine.mkPt_map, ProjectiveLine.map_pt_mkPt, map_intCast]
  congr 2
  rw [Sp.pt_map, Sp.map_pt]
  congr 1
  ext r
  simp [r0ToFinRing, Sp.toRingHom_pt]

private lemma contact_implies_dvd_blockProd {k l x y : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (w : FinPlace ℚ)
    (hc : prodModel.contact (markedDivisor k l) (ptOfEnds k l x y) w) :
    w.resPrime.val ∣ blockProd k x * blockProd l y := by
  let X : ℤ := ((x + k - 1 : ℕ) : ℤ)
  let Y : ℤ := ((y + l - 1 : ℕ) : ℤ)
  let P1R0 : Scheme.{0} := ProjectiveLine (Sp R0)
  let q1 : prodModel.Y ⟶ P1R0 := ProjectiveLine.π P1R0
  let q2 : prodModel.Y ⟶ P1R0 := ProjectiveLine.map (ProjectiveLine.π (Sp R0))
  let sY : prodModel.Y.Raw :=
    q1.rawMap (PSpace.poly (markedPoly R0 k)) * q2.rawMap (PSpace.poly (markedPoly R0 l))
  have hsY_reg : (q1.lineMap (PSpace.relO1 (Sp R0) (Fin 2) ^ (k + 1)) *
      q2.lineMap (PSpace.relO1 (Sp R0) (Fin 2) ^ (l + 1))).Reg sY :=
    ((PSpace.reg_poly (markedPoly_isHomogeneous R0 k)).pull q1).mul
      ((PSpace.reg_poly (markedPoly_isHomogeneous R0 l)).pull q2)
  let ZY : Set prodModel.Y := (prodModel.Y.unitOpen sY : Set prodModel.Y)ᶜ
  have hZY_closed : IsClosed ZY := (prodModel.Y.unitOpen sY).isOpen.isClosed_compl
  have hsub_ZY : prodModel.j '' markedDivisor k l ⊆ ZY := by
    rintro _ ⟨z, hz, rfl⟩
    change prodModel.j z ∉ prodModel.Y.unitOpen sY
    rw [hsY_reg.mem_unitOpen, ← prodModel.j.isUnit_rawMap sY z]
    have hraw : prodModel.j.rawMap sY =
        p1.rawMap (markedSection k) * p2.rawMap (markedSection l) := by
      have hcomm1 : prodModel.j ≫ q1 = p1 ≫ ProjectiveLine.map (Sp.map ιR0) :=
        ProjectiveLine.map_π (ProjectiveLine.map (Sp.map ιR0))
      have hcomm2 : prodModel.j ≫ q2 = p2 ≫ ProjectiveLine.map (Sp.map ιR0) := by
        dsimp only [prodModel, q2, p2]
        rw [← ProjectiveLine.map_comp, ← ProjectiveLine.map_comp, ProjectiveLine.map_π]
      have hmap_k : (ProjectiveLine.map (Sp.map ιR0)).rawMap (PSpace.poly (markedPoly R0 k)) =
          markedSection k := by
        rw [markedSection, ← markedPoly_map ιR0 k]
        exact (PSpace.poly_map (markedPoly R0 k) ιR0).symm
      have hmap_l : (ProjectiveLine.map (Sp.map ιR0)).rawMap (PSpace.poly (markedPoly R0 l)) =
          markedSection l := by
        rw [markedSection, ← markedPoly_map ιR0 l]
        exact (PSpace.poly_map (markedPoly R0 l) ιR0).symm
      have h1 : prodModel.j.rawMap (q1.rawMap (PSpace.poly (markedPoly R0 k))) =
          p1.rawMap (markedSection k) := by
        rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, hcomm1, Scheme.Hom.comp_rawMap,
          RingHom.comp_apply, hmap_k]
      have h2 : prodModel.j.rawMap (q2.rawMap (PSpace.poly (markedPoly R0 l))) =
          p2.rawMap (markedSection l) := by
        rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, hcomm2, Scheme.Hom.comp_rawMap,
          RingHom.comp_apply, hmap_l]
      dsimp only [sY]
      rw [map_mul, h1, h2]
    rw [hraw, Pi.mul_apply, IsUnit.mul_iff]
    rintro ⟨hu1, hu2⟩
    rcases hz with hz2 | hz1
    · exact hz2 ((reg_markedSection l).mem_unitOpen.mpr ((p2.isUnit_rawMap _ z).mp hu2))
    · exact hz1 ((reg_markedSection k).mem_unitOpen.mpr ((p1.isUnit_rawMap _ z).mp hu1))
  have hbd_sub : prodModel.boundary (markedDivisor k l) ⊆ ZY :=
    closure_minimal hsub_ZY hZY_closed
  have hw_notMem : w.comap (π.pt (ptOfEnds k l x y)).toRingHom ∉ prodModel.S :=
    Finset.notMem_empty _
  have hy_mem : (modelLift w X Y).support ∈ ZY :=
    hbd_sub ((prodModel.contact_iff (markedDivisor k l) (ptOfEnds k l x y) hw_notMem
      (modelLift w X Y) (modelLift_map w X Y)).mp hc)
  have hnot_unit : ¬ IsUnit ((modelLift w X Y).eval sY) := by
    rw [Scheme.pt.eval_def, isUnit_map_iff, ← hsY_reg.mem_unitOpen]
    exact hy_mem
  have hev1 : (q1.pt (modelLift w X Y)).eval (PSpace.poly (markedPoly R0 k)) =
      ((ProjectiveLine.mkPt 0 (Sp.pt (r0ToFinRing w)) (X : finRing w)).eval
        (PSpace.relX (Sp R0) (0 : Fin 2))) ^ (k + 1) * ((blockProd k x : ℕ) : finRing w) := by
    have hq1 : q1.pt (modelLift w X Y) =
        ProjectiveLine.mkPt 0 (Sp.pt (r0ToFinRing w)) (X : finRing w) :=
      ProjectiveLine.π_pt_mkPt 0 _ _
    rw [hq1, eval_poly_mkPt_zero (markedPoly_isHomogeneous R0 k), eval₂_markedPoly]
    congr 1
    have hcast := congrArg (Int.cast : ℤ → finRing w) (prod_end_sub_eq_blockProd (x := x) hk)
    simpa only [X, Int.cast_prod, Int.cast_sub, Int.cast_natCast] using hcast
  have hev2 : (q2.pt (modelLift w X Y)).eval (PSpace.poly (markedPoly R0 l)) =
      ((ProjectiveLine.mkPt 0 (Sp.pt (r0ToFinRing w)) (Y : finRing w)).eval
        (PSpace.relX (Sp R0) (0 : Fin 2))) ^ (l + 1) * ((blockProd l y : ℕ) : finRing w) := by
    have hq2 : q2.pt (modelLift w X Y) =
        ProjectiveLine.mkPt 0 (Sp.pt (r0ToFinRing w)) (Y : finRing w) := by
      dsimp only [q2, modelLift, prodModel, P1R0]
      rw [ProjectiveLine.map_pt_mkPt, ProjectiveLine.π_pt_mkPt]
    rw [hq2, eval_poly_mkPt_zero (markedPoly_isHomogeneous R0 l), eval₂_markedPoly]
    congr 1
    have hcast := congrArg (Int.cast : ℤ → finRing w) (prod_end_sub_eq_blockProd (x := y) hl)
    simpa only [Y, Int.cast_prod, Int.cast_sub, Int.cast_natCast] using hcast
  have huX : IsUnit (((ProjectiveLine.mkPt 0 (Sp.pt (r0ToFinRing w)) (X : finRing w)).eval
      (PSpace.relX (Sp R0) (0 : Fin 2))) ^ (k + 1)) :=
    (eval_relX_mkPt_zero (Sp.pt (r0ToFinRing w)) (X : finRing w)).1.pow (k + 1)
  have huY : IsUnit (((ProjectiveLine.mkPt 0 (Sp.pt (r0ToFinRing w)) (Y : finRing w)).eval
      (PSpace.relX (Sp R0) (0 : Fin 2))) ^ (l + 1)) :=
    (eval_relX_mkPt_zero (Sp.pt (r0ToFinRing w)) (Y : finRing w)).1.pow (l + 1)
  have hprod_not_unit : ¬ IsUnit (((blockProd k x * blockProd l y : ℕ) : finRing w)) := by
    intro huP
    apply hnot_unit
    dsimp only [sY]
    rw [map_mul, ← Scheme.pt.eval_pt, ← Scheme.pt.eval_pt, hev1, hev2]
    have hrearr :
        ((ProjectiveLine.mkPt 0 (Sp.pt (r0ToFinRing w)) (X : finRing w)).eval
            (PSpace.relX (Sp R0) (0 : Fin 2))) ^ (k + 1) * ((blockProd k x : ℕ) : finRing w) *
          (((ProjectiveLine.mkPt 0 (Sp.pt (r0ToFinRing w)) (Y : finRing w)).eval
            (PSpace.relX (Sp R0) (0 : Fin 2))) ^ (l + 1) * ((blockProd l y : ℕ) : finRing w)) =
        (((ProjectiveLine.mkPt 0 (Sp.pt (r0ToFinRing w)) (X : finRing w)).eval
            (PSpace.relX (Sp R0) (0 : Fin 2))) ^ (k + 1) *
          ((ProjectiveLine.mkPt 0 (Sp.pt (r0ToFinRing w)) (Y : finRing w)).eval
            (PSpace.relX (Sp R0) (0 : Fin 2))) ^ (l + 1)) *
          ((blockProd k x * blockProd l y : ℕ) : finRing w) := by
      push_cast
      ring
    rw [hrearr]
    exact (huX.mul huY).mul huP
  have hlt : w.abv (((blockProd k x * blockProd l y : ℕ) : ℚ)) < 1 := by
    have hv := (val_unit w ((blockProd k x * blockProd l y : ℕ) : finRing w)).not.mp hprod_not_unit
    exact not_le.mp (by simpa using hv)
  have hmem : ((blockProd k x * blockProd l y : ℕ) : 𝓞 ℚ) ∈ w.asIdeal := by
    by_contra hn
    have h1 := (w.abv_eq_one_iff ((blockProd k x * blockProd l y : ℕ) : 𝓞 ℚ)).mpr hn
    exact hlt.ne (by simpa using h1)
  exact (w.natCast_mem (blockProd k x * blockProd l y)).mp hmem

private lemma finPlace_rat_absNorm (w : FinPlace ℚ) :
    Ideal.absNorm w.asIdeal = w.resPrime.val := by
  have hdeg : w.deg = 1 := Place.rat_deg (Place.fin w)
  have hf : w.f = 1 := Nat.eq_one_of_mul_eq_one_left hdeg
  rw [w.absNorm_eq, hf, pow_one]

/-- Truncated counting upper bound on `prodModel` for equal-prime-support pairs `(x, y)`:
`prodModel.count (markedDivisor k l) (ptOfEnds k l x y) ≤ Real.log (rad (blockProd k x))`. -/
theorem count_markedDivisor_le {k l x y : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hpf : (blockProd k x).primeFactors = (blockProd l y).primeFactors) :
    prodModel.count (markedDivisor k l) (ptOfEnds k l x y) ≤
      Real.log (rad (blockProd k x) : ℝ) := by
  unfold ReductionModel.count
  rw [Module.finrank_self, Nat.cast_one, div_one]
  let P : Finset ℕ := (blockProd k x).primeFactors
  have hsupp : Function.support (fun w : FinPlace ℚ =>
      if prodModel.contact (markedDivisor k l) (ptOfEnds k l x y) w then
        Real.log (w.asIdeal.absNorm : ℝ)
      else 0) ⊆
      (fun w : FinPlace ℚ => w.resPrime.val) ⁻¹' (P : Set ℕ) := by
    intro w hw
    have hc : prodModel.contact (markedDivisor k l) (ptOfEnds k l x y) w := by
      by_contra hnc
      exact hw (by simp [hnc])
    have hdvd : w.resPrime.val ∣ blockProd k x * blockProd l y :=
      contact_implies_dvd_blockProd hk hl w hc
    have hp : w.resPrime.val.Prime := w.resPrime.property
    change w.resPrime.val ∈ (blockProd k x).primeFactors
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Nat.mem_primeFactors.mpr ⟨hp, h1, (blockProd_pos k x hx).ne'⟩
    · rw [hpf]
      exact Nat.mem_primeFactors.mpr ⟨hp, h2, (blockProd_pos l y hy).ne'⟩
  have hinj : Function.Injective (fun w : FinPlace ℚ => w.resPrime.val) :=
    Subtype.val_injective.comp FinPlace.rat_resPrime_injective
  have hfin : ((fun w : FinPlace ℚ => w.resPrime.val) ⁻¹' (P : Set ℕ)).Finite :=
    P.finite_toSet.preimage hinj.injOn
  let S_w : Finset (FinPlace ℚ) := hfin.toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := S_w) (fun w hw =>
    (Set.Finite.mem_toFinset hfin).mpr (hsupp hw))]
  calc ∑ w ∈ S_w, (if prodModel.contact (markedDivisor k l) (ptOfEnds k l x y) w then
          Real.log (w.asIdeal.absNorm : ℝ) else 0)
      ≤ ∑ w ∈ S_w, Real.log (w.resPrime.val : ℝ) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [finPlace_rat_absNorm w]
        split_ifs
        · exact le_rfl
        · exact Real.log_nonneg (by exact_mod_cast w.resPrime.property.one_le)
    _ = ∑ p ∈ S_w.image (fun w => (w.resPrime.val : ℕ)), Real.log (p : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    _ ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_
        · intro p hp
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
          exact (Set.Finite.mem_toFinset hfin).mp hw
        · exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = Real.log (∏ p ∈ P, (p : ℝ)) := by
        rw [Real.log_prod fun p hp => by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
    _ = Real.log (rad (blockProd k x) : ℝ) := by
        unfold rad
        rw [Nat.cast_prod]

/-! ### Section 9: Main Truncated Vojta Exceptional-Locus Theorem -/

private lemma blockProd_le_end_pow {k x : ℕ} (hk : 1 ≤ k) :
    blockProd k x ≤ (x + k - 1) ^ k := by
  unfold blockProd
  calc ∏ i ∈ Finset.range k, (x + i)
      ≤ ∏ _i ∈ Finset.range k, (x + k - 1) := by
        refine Finset.prod_le_prod fun i hi => ?_
        rw [Finset.mem_range] at hi
        omega
    _ = (x + k - 1) ^ k := by rw [Finset.prod_const, Finset.card_range]

private lemma rad_le_self {n : ℕ} (hn : 1 ≤ n) : rad n ≤ n := by
  unfold rad
  exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

/-- Main output of `Bridge/SegreVojta.lean`: for `k, l ≥ 2` with `1/k + 1/l < 1` (equivalently
`k + l < k * l`, which holds for all `k ≥ l ≥ 3`), applying `closedPointTruncatedBound` on
`ℙ¹_ℚ × ℙ¹_ℚ` yields a proper Zariski-closed set `Z ⊊ P1ProdQ` containing `markedDivisor k l`
such that only finitely many pairs in `S` land outside `Z`. -/
theorem exists_proper_closed_containing_cofinite
    {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hkl : k + l < k * l)
    (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    ∃ Z : Set P1ProdQ, IsClosed Z ∧ Z ≠ Set.univ ∧ markedDivisor k l ⊆ Z ∧
      { p ∈ S | (ptOfEnds k l p.1 p.2).support ∉ Z }.Finite := by
  obtain ⟨h1, hh1, B1, hB1⟩ := exists_weilHeight_O1
  let hK : P1ProdQ → ℝ := fun z =>
    ((k - 1 : ℕ) : ℝ) * h1 (p1 z) + ((l - 1 : ℕ) : ℝ) * h1 (p2 z)
  let hA : P1ProdQ → ℝ := fun z => h1 (p1 z) + h1 (p2 z)
  have hhK : IsWeil (logCanonical π (markedDivisor k l)) hK := by
    have hbase : IsWeil (p1.lineMap O1_P1 ^ (k - 1) * p2.lineMap O1_P1 ^ (l - 1)) hK :=
      ((hh1.pull p1).pow (k - 1)).mul ((hh1.pull p2).pow (l - 1))
    exact hbase.iso (logCanonical_P1ProdQ (by omega) (by omega)).symm
  have hhA : IsWeil segreAmple hA :=
    (hh1.pull p1).mul (hh1.pull p2)
  let kr : ℝ := (k : ℝ)
  let lr : ℝ := (l : ℝ)
  have hkr_pos : 0 < kr := by positivity
  have hlr_pos : 0 < lr := by positivity
  have hkl_r : kr + lr < kr * lr := by dsimp only [kr, lr]; exact_mod_cast hkl
  let δ : ℝ := 1 - 1 / kr - 1 / lr
  have hδ_pos : 0 < δ := by
    have h1 : δ = (kr * lr - kr - lr) / (kr * lr) := by
      dsimp only [δ]; field_simp; ring
    rw [h1]
    exact div_pos (by linarith) (mul_pos hkr_pos hlr_pos)
  let ε : ℝ := δ / 4
  have hε_pos : 0 < ε := by positivity
  obtain ⟨Z, hZ_closed, hZ_ne, hD_sub, C, hVojta⟩ :=
    closedPointTruncatedBound π (markedDivisor k l) (markedDivisor_nc k l)
      prodModel segreAmple big_segreAmple hK hA hhK hhA 1 le_rfl ε hε_pos
  refine ⟨Z, hZ_closed, hZ_ne, hD_sub, ?_⟩
  let M_real : ℝ := Real.exp ((logDiscr ℚ + C + (kr + lr + 2 * ε) * max B1 0) / (δ / 4))
  obtain ⟨N, hN⟩ := exists_nat_ge M_real
  refine ((Set.finite_Iic N).prod (Set.finite_Iic N)).subset ?_
  rintro ⟨x, y⟩ ⟨hpS, hnotZ⟩
  obtain ⟨hx1, hy1, hpf⟩ := hS (x, y) hpS
  have hX1 : 1 ≤ x + k - 1 := by omega
  have hY1 : 1 ≤ y + l - 1 := by omega
  let Xr : ℝ := ((x + k - 1 : ℕ) : ℝ)
  let Yr : ℝ := ((y + l - 1 : ℕ) : ℝ)
  have hXr_ge1 : 1 ≤ Xr := by dsimp only [Xr]; exact_mod_cast hX1
  have hYr_ge1 : 1 ≤ Yr := by dsimp only [Yr]; exact_mod_cast hY1
  have hlogX_nn : 0 ≤ Real.log Xr := Real.log_nonneg hXr_ge1
  have hlogY_nn : 0 ≤ Real.log Yr := Real.log_nonneg hYr_ge1
  have hB1_nonneg : B1 ≤ max B1 0 := le_max_left B1 0
  have hB1_nn : 0 ≤ max B1 0 := le_max_right B1 0
  have hX_err : |h1 (pt1 ((x + k - 1 : ℕ) : ℤ)).support - Real.log Xr| ≤ max B1 0 := by
    have hnorm : max (1 : ℝ) ‖((x + k - 1 : ℕ) : ℤ)‖ = Xr := by
      rw [Int.norm_eq_abs, Int.cast_natCast, abs_of_nonneg (by positivity)]
      exact max_eq_right hXr_ge1
    rw [← hnorm]
    exact (hB1 ((x + k - 1 : ℕ) : ℤ)).trans hB1_nonneg
  have hY_err : |h1 (pt1 ((y + l - 1 : ℕ) : ℤ)).support - Real.log Yr| ≤ max B1 0 := by
    have hnorm : max (1 : ℝ) ‖((y + l - 1 : ℕ) : ℤ)‖ = Yr := by
      rw [Int.norm_eq_abs, Int.cast_natCast, abs_of_nonneg (by positivity)]
      exact max_eq_right hYr_ge1
    rw [← hnorm]
    exact (hB1 ((y + l - 1 : ℕ) : ℤ)).trans hB1_nonneg
  have hX_lo : Real.log Xr - max B1 0 ≤ h1 (pt1 ((x + k - 1 : ℕ) : ℤ)).support := by
    linarith [(abs_le.mp hX_err).1]
  have hX_hi : h1 (pt1 ((x + k - 1 : ℕ) : ℤ)).support ≤ Real.log Xr + max B1 0 := by
    linarith [(abs_le.mp hX_err).2]
  have hY_lo : Real.log Yr - max B1 0 ≤ h1 (pt1 ((y + l - 1 : ℕ) : ℤ)).support := by
    linarith [(abs_le.mp hY_err).1]
  have hY_hi : h1 (pt1 ((y + l - 1 : ℕ) : ℤ)).support ≤ Real.log Yr + max B1 0 := by
    linarith [(abs_le.mp hY_err).2]
  have hvoj := hVojta (ptOfEnds k l x y) hnotZ (by simp)
  have hp1_supp : p1 (ptOfEnds k l x y).support = (pt1 ((x + k - 1 : ℕ) : ℤ)).support := by
    rw [← Scheme.pt.support_pt, ptOfEnds, p1_pt_ptOfInts]
  have hp2_supp : p2 (ptOfEnds k l x y).support = (pt1 ((y + l - 1 : ℕ) : ℤ)).support := by
    rw [← Scheme.pt.support_pt, ptOfEnds, p2_pt_ptOfInts]
  have hkr_ge2 : (2 : ℝ) ≤ kr := by dsimp only [kr]; exact_mod_cast hk
  have hlr_ge2 : (2 : ℝ) ≤ lr := by dsimp only [lr]; exact_mod_cast hl
  have hK_lo : (kr - 1) * Real.log Xr + (lr - 1) * Real.log Yr - (kr + lr) * max B1 0 ≤
      hK (ptOfEnds k l x y).support := by
    dsimp only [hK]
    rw [hp1_supp, hp2_supp]
    have hk1 : ((k - 1 : ℕ) : ℝ) = kr - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hl1 : ((l - 1 : ℕ) : ℝ) = lr - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
    rw [hk1, hl1]
    have hkr1_nn : 0 ≤ kr - 1 := by linarith only [hkr_ge2]
    have hlr1_nn : 0 ≤ lr - 1 := by linarith only [hlr_ge2]
    have hm1 := mul_le_mul_of_nonneg_left hX_lo hkr1_nn
    have hm2 := mul_le_mul_of_nonneg_left hY_lo hlr1_nn
    linarith only [hm1, hm2, hB1_nn]
  have hA_hi : hA (ptOfEnds k l x y).support ≤ Real.log Xr + Real.log Yr + 2 * max B1 0 := by
    dsimp only [hA]
    rw [hp1_supp, hp2_supp]
    linarith only [hX_hi, hY_hi]
  have hcount : prodModel.count (markedDivisor k l) (ptOfEnds k l x y) ≤
      Real.log (rad (blockProd k x) : ℝ) :=
    count_markedDivisor_le (by omega) (by omega) hx1 hy1 hpf
  have hrad_pos : (0 : ℝ) < (rad (blockProd k x) : ℝ) := by
    unfold rad
    exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hrad_le_X : Real.log (rad (blockProd k x) : ℝ) ≤ kr * Real.log Xr := by
    have h1 : (rad (blockProd k x) : ℝ) ≤ Xr ^ k := by
      have hn : rad (blockProd k x) ≤ (x + k - 1) ^ k :=
        (rad_le_self (blockProd_pos k x hx1)).trans (blockProd_le_end_pow (by omega))
      dsimp only [Xr]
      exact_mod_cast hn
    calc Real.log (rad (blockProd k x) : ℝ)
        ≤ Real.log (Xr ^ k) := Real.log_le_log hrad_pos h1
      _ = kr * Real.log Xr := Real.log_pow Xr k
  have hrad_le_Y : Real.log (rad (blockProd k x) : ℝ) ≤ lr * Real.log Yr := by
    have hrad_eq : rad (blockProd k x) = rad (blockProd l y) := by
      unfold rad; rw [hpf]
    have h1 : (rad (blockProd k x) : ℝ) ≤ Yr ^ l := by
      rw [hrad_eq]
      have hn : rad (blockProd l y) ≤ (y + l - 1) ^ l :=
        (rad_le_self (blockProd_pos l y hy1)).trans (blockProd_le_end_pow (by omega))
      dsimp only [Yr]
      exact_mod_cast hn
    calc Real.log (rad (blockProd k x) : ℝ)
        ≤ Real.log (Yr ^ l) := Real.log_le_log hrad_pos h1
      _ = lr * Real.log Yr := Real.log_pow Yr l
  let w1 : ℝ := 1 - 1 / kr - δ / 2
  let w2 : ℝ := 1 - 1 / lr - δ / 2
  have hw_sum : w1 + w2 = 1 := by
    dsimp only [w1, w2, δ]; ring
  have hw1_nn : 0 ≤ w1 := by
    have h1 : w1 = (1 - 1 / kr + 1 / lr) / 2 := by dsimp only [w1, δ]; ring
    rw [h1]
    have : 1 / kr ≤ 1 := (div_le_one hkr_pos).mpr (by linarith only [hkr_ge2])
    have : 0 < 1 / lr := div_pos one_pos hlr_pos
    linarith
  have hw2_nn : 0 ≤ w2 := by
    have h1 : w2 = (1 - 1 / lr + 1 / kr) / 2 := by dsimp only [w2, δ]; ring
    rw [h1]
    have : 1 / lr ≤ 1 := (div_le_one hlr_pos).mpr (by linarith only [hlr_ge2])
    have : 0 < 1 / kr := div_pos one_pos hkr_pos
    linarith
  have hrad_convex :
      Real.log (rad (blockProd k x) : ℝ) ≤
        (kr - 1 - kr * δ / 2) * Real.log Xr + (lr - 1 - lr * δ / 2) * Real.log Yr := by
    have h1 : w1 * kr = kr - 1 - kr * δ / 2 := by
      dsimp only [w1]; field_simp
    have h2 : w2 * lr = lr - 1 - lr * δ / 2 := by
      dsimp only [w2]; field_simp
    calc Real.log (rad (blockProd k x) : ℝ)
        = w1 * Real.log (rad (blockProd k x) : ℝ) + w2 * Real.log (rad (blockProd k x) : ℝ) := by
          rw [← add_mul, hw_sum, one_mul]
      _ ≤ w1 * (kr * Real.log Xr) + w2 * (lr * Real.log Yr) :=
          add_le_add (mul_le_mul_of_nonneg_left hrad_le_X hw1_nn)
            (mul_le_mul_of_nonneg_left hrad_le_Y hw2_nn)
      _ = (w1 * kr) * Real.log Xr + (w2 * lr) * Real.log Yr := by ring
      _ = (kr - 1 - kr * δ / 2) * Real.log Xr + (lr - 1 - lr * δ / 2) * Real.log Yr := by
          rw [h1, h2]
  have hlog_sum :
      (δ / 4) * (Real.log Xr + Real.log Yr) ≤
        logDiscr ℚ + C + (kr + lr + 2 * ε) * max B1 0 := by
    have hstep :
        (kr * δ / 2 - ε) * Real.log Xr + (lr * δ / 2 - ε) * Real.log Yr ≤
          logDiscr ℚ + C + (kr + lr + 2 * ε) * max B1 0 := by
      have hεA : ε * hA (ptOfEnds k l x y).support ≤
          ε * (Real.log Xr + Real.log Yr + 2 * max B1 0) :=
        mul_le_mul_of_nonneg_left hA_hi hε_pos.le
      linarith only [hvoj, hK_lo, hcount, hrad_convex, hεA]
    have hcoef_k : δ / 4 ≤ kr * δ / 2 - ε := by
      have hm : 2 * δ ≤ kr * δ := mul_le_mul_of_nonneg_right hkr_ge2 hδ_pos.le
      dsimp only [ε]; linarith only [hm, hδ_pos]
    have hcoef_l : δ / 4 ≤ lr * δ / 2 - ε := by
      have hm : 2 * δ ≤ lr * δ := mul_le_mul_of_nonneg_right hlr_ge2 hδ_pos.le
      dsimp only [ε]; linarith only [hm, hδ_pos]
    have hlow : (δ / 4) * (Real.log Xr + Real.log Yr) ≤
        (kr * δ / 2 - ε) * Real.log Xr + (lr * δ / 2 - ε) * Real.log Yr := by
      have hm1 := mul_le_mul_of_nonneg_right hcoef_k hlogX_nn
      have hm2 := mul_le_mul_of_nonneg_right hcoef_l hlogY_nn
      linarith only [hm1, hm2]
    exact hlow.trans hstep
  have hδ4_pos : (0 : ℝ) < δ / 4 := by positivity
  have hlogX_le : Real.log Xr ≤ (logDiscr ℚ + C + (kr + lr + 2 * ε) * max B1 0) / (δ / 4) :=
    (le_div_iff₀ hδ4_pos).mpr (by
      have hnn : 0 ≤ (δ / 4) * Real.log Yr := mul_nonneg hδ4_pos.le hlogY_nn
      linarith only [hlog_sum, hnn])
  have hlogY_le : Real.log Yr ≤ (logDiscr ℚ + C + (kr + lr + 2 * ε) * max B1 0) / (δ / 4) :=
    (le_div_iff₀ hδ4_pos).mpr (by
      have hnn : 0 ≤ (δ / 4) * Real.log Xr := mul_nonneg hδ4_pos.le hlogX_nn
      linarith only [hlog_sum, hnn])
  have hXr_le : Xr ≤ (N : ℝ) := by
    calc Xr = Real.exp (Real.log Xr) := (Real.exp_log (by positivity)).symm
      _ ≤ M_real := Real.exp_le_exp.mpr hlogX_le
      _ ≤ (N : ℝ) := hN
  have hYr_le : Yr ≤ (N : ℝ) := by
    calc Yr = Real.exp (Real.log Yr) := (Real.exp_log (by positivity)).symm
      _ ≤ M_real := Real.exp_le_exp.mpr hlogY_le
      _ ≤ (N : ℝ) := hN
  have hX_nat : x + k - 1 ≤ N := by dsimp only [Xr] at hXr_le; exact_mod_cast hXr_le
  have hY_nat : y + l - 1 ≤ N := by dsimp only [Yr] at hYr_le; exact_mod_cast hYr_le
  exact ⟨by change x ≤ N; omega, by change y ≤ N; omega⟩

end Bridge
