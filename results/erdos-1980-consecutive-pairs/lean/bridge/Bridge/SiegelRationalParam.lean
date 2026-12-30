import Bridge.ConstantComponents
import Bridge.SegreVojta
import Erdos931.Arithmetic.RationalParamAlgebra
import OAI.NumberTheory.Vojta.Noetherian
import OAI.NumberTheory.Vojta.Geometry.NoetherianInduction
import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
import OAI.NumberTheory.Vojta.Geometry.LineBundle.BaseChange
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Vojta.Geometry.Numerical.MorseEstimate
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
import OAI.NumberTheory.Vojta.Geometry.Numerical.HyperplaneSections
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Vojta.Unbounded.Four.AlgebraicClosure
import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorTheory
import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Fiber
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Classification
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveGeometry
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.Extension
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Curve Extraction, Siegel's Theorem, Genus-0 Descent, and Proposition 2.1

This module completes the bridge from `Bridge/SegreVojta.lean` and `Bridge/ConstantComponents.lean`
to `Erdos931.ArithmeticReduction` (Proposition 2.1):

1. **Curve extraction**: Decompose the proper exceptional Zariski-closed locus `Z ⊊ ℙ¹_ℚ × ℙ¹_ℚ`
   into finitely many irreducible components; pigeonhole yields an integral curve `C ↪ ℙ¹_ℚ × ℙ¹_ℚ`
   carrying infinitely many points of `S`. `Bridge/ConstantComponents.lean` rules out dimension `0`
   and horizontal/vertical curves, giving `dim C = 1` and `GeometricallyIntegral (C ⟶ Sp ℚ)` via
   `geom_integral_of_dense`.
2. **Smooth projective model**: `exists_resolves_projective` resolves `C` to a smooth projective
   geometrically integral curve `ν : C₀ ⟶ C`, lifting all but finitely many `ℚ`-points of `S`.
3. **Siegel bound `¬ Big (logCanonical c₀ D₀)`**: For the reduced boundary
   `D₀ = P_∞ ∪ (M_x △ M_y) ⊂ C₀`, `countSpec.center` + `IsCenter.map` show that the infinite
   sequence of `ℚ`-points contacts `D₀` at only finitely many places of `ℚ`, giving a uniform bound
   on `M.count D₀`. Combined with `closedPointTruncatedBound` and `heightSpec.northcott`, this
   forces `¬ Big (logCanonical c₀ D₀)`.
4. **Hurwitz + genus zero + `|D_bar| ≤ 2`**: Base-changing to `K = Unbounded.Four.K = qbar`,
   `big_baseChange_iff` and `Numerical.qEff_of_numerical` force `degree (logCanonical π_bar D_bar) ≤ 0`.
   Comparing `canonical π_bar` against `canonical_P1 K` via the Jacobian section and cancelling
   `2 * fdeg x` against `functionFieldTheory.hurwitz` gives `2 * genus - 2 ≤ degree (canonical π_bar)`,
   forcing `genus = 0` and `D_bar.ncard ≤ 2`.
5. **`ℚ`-rational parametrization & `RationalParamData`**: At any `ℚ`-point `P₀ ∈ C₀(ℚ)`,
   `LowGenus.exists_line` over `K` together with `sections_span_flat` on `boundaryLine {P₀}`
   produces a `ℚ`-rational isomorphism `C₀ ≅ ℙ¹_ℚ`, turning `x_f, y_f` into
   `Erdos931.Arithmetic.RationalParamData k l dir S`. Applying `geomConfig_of_rationalParamData`
   discharges `Erdos931.ArithmeticReduction`.
-/

noncomputable section

namespace Bridge

open CategoryTheory Limits AlgebraicGeometry NumberField Filter Topology TopologicalSpace
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith hiding Place
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Unbounded.Four
open Erdos931 Erdos931.Arithmetic
open scoped Classical IntermediateField

/-! ### Section 1: Lifting field points into closed subschemes and curve extraction -/

/-- Any field-valued point `p : X.pt F` whose support lies in the range of a closed immersion
`i : Y ⟶ X` lifts uniquely to a point of `Y`. -/
lemma exists_lift_pt_of_mem_range {F : Type} [Field F] {X Y : Scheme.{0}}
    (i : Y ⟶ X) [IsClosedImmersion i] (p : X.pt F) (hp : p.support ∈ Set.range i) :
    ∃ q : Y.pt F, i.pt q = p := by
  rw [← Scheme.IdealSheafData.eval_ker_eq_bot_iff]
  have hne : i.ker.eval p ≠ ⊤ := by
    rw [Scheme.IdealSheafData.eval_ne_top_iff]
    change p.support ∈ (i.ker.support : Set X)
    rw [Scheme.Hom.support_ker]
    exact subset_closure hp
  exact (Ideal.eq_bot_or_top (i.ker.eval p)).resolve_right hne

private lemma ptOfEnds_injective {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    Function.Injective (fun p : ℕ × ℕ => (ptOfEnds k l p.1 p.2).support) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hp1 : (pt1 ((x₁ + k - 1 : ℕ) : ℤ)).support = (pt1 ((x₂ + k - 1 : ℕ) : ℤ)).support := by
    have := congrArg p1 h
    simpa only [← Scheme.pt.support_pt, ptOfEnds, p1_pt_ptOfInts] using this
  have hp2 : (pt1 ((y₁ + l - 1 : ℕ) : ℤ)).support = (pt1 ((y₂ + l - 1 : ℕ) : ℤ)).support := by
    have := congrArg p2 h
    simpa only [← Scheme.pt.support_pt, ptOfEnds, p2_pt_ptOfInts] using this
  have hpt1_inj : ∀ a b : ℤ, (pt1 a).support = (pt1 b).support → a = b := by
    intro a b hab
    have hrat : ∀ z : ℤ, π1.pt (pt1 z) = Sp.pt (RingHom.id ℚ) := fun z =>
      ProjectiveLine.π_pt_mkPt 0 (Sp.pt (RingHom.id ℚ)) (z : ℚ)
    have hpt := Scheme.pt.rational_ext π1 (hrat a) (hrat b) hab
    have hq : (a : ℚ) = (b : ℚ) := (ProjectiveLine.mkPt_inj 0 _ _ _ _).mp hpt |>.2
    exact_mod_cast hq
  have hx := hpt1_inj _ _ hp1
  have hy := hpt1_inj _ _ hp2
  have hx' : x₁ + k - 1 = x₂ + k - 1 := by exact_mod_cast hx
  have hy' : y₁ + l - 1 = y₂ + l - 1 := by exact_mod_cast hy
  exact Prod.ext (by omega) (by omega)

/-- Pigeonhole on a Noetherian topological space: if an infinite subset `T` of a closed set `Z` is
given, some irreducible closed subset `Z₀ ⊆ Z` contains infinitely many elements of `T`. -/
private lemma exists_irred_closed_infinite {α : Type*} [TopologicalSpace α] [NoetherianSpace α]
    {Z T : Set α} (hZ : IsClosed Z) (hTZ : T ⊆ Z) (hT : T.Infinite) :
    ∃ Z₀ : Set α, IsClosed Z₀ ∧ IsIrreducible Z₀ ∧ Z₀ ⊆ Z ∧ (T ∩ Z₀).Infinite := by
  obtain ⟨s, hs_fin, hs_closed, hs_irred, hZ_eq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have hcov : T ⊆ ⋃ Z₀ ∈ s, T ∩ Z₀ := by
    intro x hx
    have hxZ : x ∈ ⋃₀ s := hZ_eq ▸ hTZ hx
    obtain ⟨Z₀, hZ₀s, hxZ₀⟩ := Set.mem_sUnion.mp hxZ
    exact Set.mem_biUnion hZ₀s ⟨hx, hxZ₀⟩
  by_contra hnone
  push Not at hnone
  have hfin : (⋃ Z₀ ∈ s, T ∩ Z₀).Finite :=
    hs_fin.biUnion fun Z₀ hZ₀s =>
      hnone Z₀ (hs_closed Z₀ hZ₀s) (hs_irred Z₀ hZ₀s) (hZ_eq ▸ Set.subset_sUnion_of_mem hZ₀s)
  exact hT (hfin.subset hcov)

/-- `P1ProdQ` has topological Krull dimension `2`. -/
lemma dim_P1ProdQ : topologicalKrullDim P1ProdQ = 2 := by
  have hpure : Numerical.Pure π 2 := by
    intro x
    unfold π
    rw [p1.rdim_comp π1 x, projectiveLine_rdim P1Q x, projectiveLine_rdim (Sp ℚ) (p1 x)]
  simpa using hpure.dim

/-- An integral scheme with infinitely many points has topological Krull dimension at least `1`. -/
private lemma one_le_dim_of_infinite {Y : Scheme.{0}} [IsIntegral Y]
    (hinf : (Set.univ : Set Y).Infinite) :
    1 ≤ topologicalKrullDim Y := by
  by_contra hlt1
  let topY : IrreducibleCloseds Y :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Y, isClosed_univ⟩
  have hnot : ∀ Z : IrreducibleCloseds Y, Z = topY := by
    intro Z
    by_contra hne
    have hlt : Z < topY := lt_of_le_of_ne (Set.subset_univ _) hne
    let p : LTSeries (IrreducibleCloseds Y) :=
      ⟨1, ![Z, topY], fun i => by fin_cases i; exact hlt⟩
    have hle : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Y :=
      le_iSup (fun q : LTSeries (IrreducibleCloseds Y) => (q.length : WithBot ℕ∞)) p
    exact hlt1 hle
  have hsub : Subsingleton Y := by
    refine ⟨fun a b => ?_⟩
    have ha : IsGenericPoint a (Set.univ : Set Y) :=
      congrArg IrreducibleCloseds.carrier
        (hnot ⟨closure {a}, isIrreducible_singleton.closure, isClosed_closure⟩)
    have hb : IsGenericPoint b (Set.univ : Set Y) :=
      congrArg IrreducibleCloseds.carrier
        (hnot ⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩)
    exact ha.eq hb
  exact hinf (Set.toFinite _)

/-- A proper irreducible closed subscheme of a 2-dimensional integral Noetherian scheme that
contains infinitely many points has topological Krull dimension `1`. -/
private lemma dim_one_of_proper_closed_infinite {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [NoetherianSpace X] (hXdim : topologicalKrullDim X = 2)
    (i : Y ⟶ X) [IsClosedImmersion i] (hne : Set.range i ≠ Set.univ)
    (hinf : (Set.univ : Set Y).Infinite) :
    topologicalKrullDim Y = 1 := by
  have hdim_le : topologicalKrullDim Y ≤ 1 := by
    let topX : IrreducibleCloseds X :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
    let f : IrreducibleCloseds Y → IrreducibleCloseds X := fun Z =>
      ⟨i '' Z.carrier, Z.isIrreducible'.image i i.continuous.continuousOn,
        i.isClosedEmbedding.isClosedMap _ Z.isClosed'⟩
    have hf_strict : StrictMono f := by
      intro Z₁ Z₂ hlt
      refine lt_of_le_of_ne (Set.image_mono hlt.le) fun heq => hlt.ne ?_
      exact IrreducibleCloseds.ext (i.isClosedEmbedding.injective.image_injective
        (congrArg IrreducibleCloseds.carrier heq))
    have hf_lt_top : ∀ Z : IrreducibleCloseds Y, f Z < topX := by
      intro Z
      refine lt_of_le_of_ne (Set.subset_univ _) fun heq => hne ?_
      have hcov : (Set.univ : Set X) ⊆ Set.range i := by
        have h1 : i '' Z.carrier = Set.univ := congrArg IrreducibleCloseds.carrier heq
        exact h1 ▸ Set.image_subset_range i Z.carrier
      exact Set.eq_univ_of_subset hcov rfl
    refine iSup_le fun p => ?_
    let q : LTSeries (IrreducibleCloseds X) :=
      (p.map f hf_strict).snoc topX (by simpa using hf_lt_top p.last)
    have hq_le : (q.length : WithBot ℕ∞) ≤ topologicalKrullDim X :=
      le_iSup (fun r : LTSeries (IrreducibleCloseds X) => (r.length : WithBot ℕ∞)) q
    rw [hXdim] at hq_le
    have hq_len : q.length = p.length + 1 := by simp [q]
    rw [hq_len] at hq_le
    have hp_le : p.length ≤ 1 := by
      have h2 : ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) := hq_le
      have h2' : p.length + 1 ≤ 2 := by exact_mod_cast h2
      omega
    exact_mod_cast hp_le
  exact le_antisymm hdim_le (one_le_dim_of_infinite hinf)

/-- Step 1 & 2 packaged: from an infinite equal-support set `S` (`k, l ≥ 2`, `k + l < k * l`),
extract a smooth projective geometrically integral curve `C₀ / ℚ` equipped with a birational
morphism `ν : C₀ ⟶ C ↪ P1ProdQ`, nonconstant projections `x_f, y_f : C₀ ⟶ P1Q`, and an infinite
subset `S₃ ⊆ S` whose points lift to `C₀(ℚ)`. -/
structure ExtractedCurve (k l : ℕ) (S : Set (ℕ × ℕ)) where
  hk_pos : 1 ≤ k
  hl_pos : 1 ≤ l
  C : Scheme.{0}
  C_int : IsIntegral C
  C_dim : topologicalKrullDim C = 1
  ιC : C ⟶ P1ProdQ
  ιC_closed : IsClosedImmersion ιC
  C₀ : Scheme.{0}
  C₀_int : IsIntegral C₀
  ν : C₀ ⟶ C
  ν_birat : Birat ν
  c₀ : C₀ ⟶ Sp ℚ
  c₀_eq : ν ≫ ιC ≫ π = c₀
  c₀_proj : IsProjective c₀
  c₀_geom : GeometricallyIntegral c₀
  c₀_smooth : SmoothOfRelativeDimension 1 c₀
  S₃ : Set (ℕ × ℕ)
  hS₃_sub : S₃ ⊆ S
  hS₃_inf : S₃.Infinite
  lift : ∀ p ∈ S₃, C₀.pt ℚ
  lift_spec : ∀ (p : ℕ × ℕ) (hp : p ∈ S₃),
    (ν ≫ ιC).pt (lift p hp) = ptOfEnds k l p.1 p.2

attribute [instance] ExtractedCurve.C_int ExtractedCurve.ιC_closed ExtractedCurve.C₀_int
  ExtractedCurve.c₀_proj ExtractedCurve.c₀_geom ExtractedCurve.c₀_smooth

instance ExtractedCurve.isDominant_ν {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S) :
    IsDominant E.ν := E.ν_birat.isDominant

namespace ExtractedCurve

def x_f {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S) : E.C₀ ⟶ P1Q :=
  E.ν ≫ E.ιC ≫ p1

def y_f {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S) : E.C₀ ⟶ P1Q :=
  E.ν ≫ E.ιC ≫ p2

lemma x_f_π1 {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S) :
    E.x_f ≫ π1 = E.c₀ := by
  unfold x_f
  rw [Category.assoc, Category.assoc]
  exact E.c₀_eq

lemma y_f_π1 {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S) :
    E.y_f ≫ π1 = E.c₀ := by
  unfold y_f
  have h2 : p2 ≫ π1 = π := ProjectiveLine.map_π π1
  rw [Category.assoc, Category.assoc, h2]
  exact E.c₀_eq

lemma lift_c₀ {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S)
    (p : ℕ × ℕ) (hp : p ∈ E.S₃) :
    E.c₀.pt (E.lift p hp) = Sp.pt (RingHom.id ℚ) := by
  rw [← E.c₀_eq, ← Category.assoc, Scheme.pt.pt_comp, E.lift_spec p hp]
  exact π_pt_ptOfInts _ _

lemma lift_x_f {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S)
    (p : ℕ × ℕ) (hp : p ∈ E.S₃) :
    E.x_f.pt (E.lift p hp) = pt1 ((p.1 + k - 1 : ℕ) : ℤ) := by
  unfold x_f
  rw [← Category.assoc, Scheme.pt.pt_comp, E.lift_spec p hp]
  exact p1_pt_ptOfInts _ _

lemma lift_y_f {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S)
    (p : ℕ × ℕ) (hp : p ∈ E.S₃) :
    E.y_f.pt (E.lift p hp) = pt1 ((p.2 + l - 1 : ℕ) : ℤ) := by
  unfold y_f
  rw [← Category.assoc, Scheme.pt.pt_comp, E.lift_spec p hp]
  exact p2_pt_ptOfInts _ _

lemma lift_mono {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S)
    (p : ℕ × ℕ) (hp : p ∈ E.S₃) :
    Mono (E.lift p hp).hom := by
  have hfac : (E.lift p hp).hom ≫ E.c₀ = 𝟙 (Sp ℚ) := by
    have h := congrArg Scheme.pt.hom (E.lift_c₀ p hp)
    simpa only [Scheme.pt.hom_pt, Sp.hom_pt, Sp.map_id] using h
  have : IsSplitMono (E.lift p hp).hom := ⟨⟨⟨E.c₀, hfac⟩⟩⟩
  infer_instance

lemma lift_support_inj {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S)
    {p q : ℕ × ℕ} (hp : p ∈ E.S₃) (hq : q ∈ E.S₃)
    (h : (E.lift p hp).support = (E.lift q hq).support) : p = q := by
  apply ptOfEnds_injective E.hk_pos E.hl_pos
  dsimp only
  rw [← E.lift_spec p hp, ← E.lift_spec q hq, Scheme.pt.support_pt, Scheme.pt.support_pt, h]

lemma x_f_nonconst {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S)
    (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    ∃ a b : E.C₀, E.x_f a ≠ E.x_f b := by
  obtain ⟨p₁, hp₁⟩ := E.hS₃_inf.nonempty
  have hfin : { p ∈ E.S₃ | p.1 ≤ p₁.1 }.Finite :=
    finite_fst_le_of_equalSupport hl E.S₃ (fun p hp => hS p (E.hS₃_sub hp)) p₁.1
  obtain ⟨p₂, hp₂, hgt⟩ := (E.hS₃_inf.sdiff hfin).nonempty
  have hne_fst : p₁.1 ≠ p₂.1 := by
    intro heq
    exact hgt ⟨hp₂, heq.symm.le⟩
  refine ⟨(E.lift p₁ hp₁).support, (E.lift p₂ hp₂).support, ?_⟩
  intro heq
  rw [← Scheme.pt.support_pt, ← Scheme.pt.support_pt, E.lift_x_f p₁ hp₁, E.lift_x_f p₂ hp₂] at heq
  have hrat : ∀ z : ℤ, π1.pt (pt1 z) = Sp.pt (RingHom.id ℚ) := fun z =>
    ProjectiveLine.π_pt_mkPt 0 (Sp.pt (RingHom.id ℚ)) (z : ℚ)
  have hpt := Scheme.pt.rational_ext π1 (hrat _) (hrat _) heq
  have hq : (((p₁.1 + k - 1 : ℕ) : ℤ) : ℚ) = (((p₂.1 + k - 1 : ℕ) : ℤ) : ℚ) :=
    (ProjectiveLine.mkPt_inj 0 _ _ _ _).mp hpt |>.2
  have hn : p₁.1 + k - 1 = p₂.1 + k - 1 := by exact_mod_cast hq
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    have h1 := (hS p₁ (E.hS₃_sub hp₁)).1
    have h2 := (hS p₂ (E.hS₃_sub hp₂)).1
    omega
  exact hne_fst (by omega)

lemma y_f_nonconst {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S)
    (hk : 2 ≤ k)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    ∃ a b : E.C₀, E.y_f a ≠ E.y_f b := by
  obtain ⟨p₁, hp₁⟩ := E.hS₃_inf.nonempty
  have hfin : { p ∈ E.S₃ | p.2 ≤ p₁.2 }.Finite :=
    finite_snd_le_of_equalSupport hk E.S₃ (fun p hp => hS p (E.hS₃_sub hp)) p₁.2
  obtain ⟨p₂, hp₂, hgt⟩ := (E.hS₃_inf.sdiff hfin).nonempty
  have hne_snd : p₁.2 ≠ p₂.2 := by
    intro heq
    exact hgt ⟨hp₂, heq.symm.le⟩
  refine ⟨(E.lift p₁ hp₁).support, (E.lift p₂ hp₂).support, ?_⟩
  intro heq
  rw [← Scheme.pt.support_pt, ← Scheme.pt.support_pt, E.lift_y_f p₁ hp₁, E.lift_y_f p₂ hp₂] at heq
  have hrat : ∀ z : ℤ, π1.pt (pt1 z) = Sp.pt (RingHom.id ℚ) := fun z =>
    ProjectiveLine.π_pt_mkPt 0 (Sp.pt (RingHom.id ℚ)) (z : ℚ)
  have hpt := Scheme.pt.rational_ext π1 (hrat _) (hrat _) heq
  have hq : (((p₁.2 + l - 1 : ℕ) : ℤ) : ℚ) = (((p₂.2 + l - 1 : ℕ) : ℤ) : ℚ) :=
    (ProjectiveLine.mkPt_inj 0 _ _ _ _).mp hpt |>.2
  have hn : p₁.2 + l - 1 = p₂.2 + l - 1 := by exact_mod_cast hq
  have hl1 : 1 ≤ l := by
    by_contra hl0
    have : l = 0 := by omega
    subst this
    have h1 := (hS p₁ (E.hS₃_sub hp₁)).2.1
    have h2 := (hS p₂ (E.hS₃_sub hp₂)).2.1
    omega
  exact hne_snd (by omega)

end ExtractedCurve

/-- Extract a smooth projective geometrically integral curve `ExtractedCurve k l S` from any
infinite equal-prime-support set `S` (`k, l ≥ 2`, `k + l < k * l`). -/
theorem extract_curve {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hkl : k + l < k * l)
    (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors)
    (hinf : S.Infinite) :
    Nonempty (ExtractedCurve k l S) := by
  have : AlgebraicGeometry.IsNoetherian P1ProdQ := isNoetherian_of_finiteType π
  obtain ⟨Z, hZ_closed, hZ_ne, _, hS_out_fin⟩ :=
    exists_proper_closed_containing_cofinite hk hl hkl S hS
  let S₁ : Set (ℕ × ℕ) := { p ∈ S | (ptOfEnds k l p.1 p.2).support ∈ Z }
  have hS₁_inf : S₁.Infinite := by
    have hdiff : S \ { p ∈ S | (ptOfEnds k l p.1 p.2).support ∉ Z } ⊆ S₁ := by
      rintro p ⟨hpS, hnot⟩
      refine ⟨hpS, ?_⟩
      by_contra hnZ
      exact hnot ⟨hpS, hnZ⟩
    exact (hinf.sdiff hS_out_fin).mono hdiff
  let T : Set P1ProdQ := (fun p : ℕ × ℕ => (ptOfEnds k l p.1 p.2).support) '' S₁
  have hT_sub : T ⊆ Z := by
    rintro _ ⟨p, ⟨_, hpZ⟩, rfl⟩; exact hpZ
  have hT_inf : T.Infinite := hS₁_inf.image (ptOfEnds_injective (by omega) (by omega)).injOn
  obtain ⟨Z₀, hZ₀_closed, hZ₀_irred, hZ₀_sub, hTZ₀_inf⟩ :=
    exists_irred_closed_infinite hZ_closed hT_sub hT_inf
  obtain ⟨C, ιC, hC_int, hιC_closed, hιC_range⟩ := exists_closed_subvar hZ₀_closed hZ₀_irred
  have : IsIntegral C := hC_int
  have : IsClosedImmersion ιC := hιC_closed
  let c : C ⟶ Sp ℚ := ιC ≫ π
  have : IsProjective π := IsProjective.comp p1 π1
  have : IsProjective c := IsProjective.comp_isClosedImmersion ιC π
  let S₂ : Set (ℕ × ℕ) := { p ∈ S₁ | (ptOfEnds k l p.1 p.2).support ∈ Z₀ }
  have hS₂_inf : S₂.Infinite := by
    intro hfin
    refine hTZ₀_inf ((hfin.image (fun p : ℕ × ℕ => (ptOfEnds k l p.1 p.2).support)).subset ?_)
    rintro _ ⟨⟨p, hp₁, rfl⟩, hpZ₀⟩
    exact ⟨p, ⟨hp₁, hpZ₀⟩, rfl⟩
  have hliftC : ∀ p ∈ S₂, ∃ q : C.pt ℚ, ιC.pt q = ptOfEnds k l p.1 p.2 := by
    intro p hp
    exact exists_lift_pt_of_mem_range ιC (ptOfEnds k l p.1 p.2) (hιC_range.symm ▸ hp.2)
  choose qC hqC using hliftC
  have hC_inf : (Set.univ : Set C).Infinite := by
    have hinj : Set.InjOn (fun p : S₂ => (qC p.1 p.2).support) Set.univ := by
      intro p _ q _ h
      dsimp only at h
      apply Subtype.ext
      apply ptOfEnds_injective (by omega : 1 ≤ k) (by omega : 1 ≤ l)
      dsimp only
      rw [← hqC p.1 p.2, ← hqC q.1 q.2, Scheme.pt.support_pt, Scheme.pt.support_pt, h]
    have : Infinite S₂ := hS₂_inf.to_subtype
    exact (Set.infinite_univ.image hinj).mono (Set.subset_univ _)
  have hZ₀_ne : Set.range ιC ≠ Set.univ := by
    intro h
    exact hZ_ne (Set.eq_univ_of_subset (hιC_range ▸ hZ₀_sub) h)
  have hC_dim : topologicalKrullDim C = 1 :=
    dim_one_of_proper_closed_infinite dim_P1ProdQ ιC hZ₀_ne hC_inf
  have : AlgebraicGeometry.IsNoetherian C := isNoetherian_of_finiteType c
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace c
  have hdense_C : Dense {z : C | ∃ x : Sp ℚ ⟶ C, x ≫ c = 𝟙 _ ∧ z ∈ Set.range x} := by
    by_contra hnd
    have hcl_ne : closure {z : C | ∃ x : Sp ℚ ⟶ C, x ≫ c = 𝟙 _ ∧ z ∈ Set.range x} ≠ Set.univ :=
      fun h => hnd (dense_iff_closure_eq.mpr h)
    have hfin := (OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve
      hC_dim isClosed_closure hcl_ne).1
    have hpts_sub : Set.range (fun p : S₂ => (qC p.1 p.2).support) ⊆
        closure {z : C | ∃ x : Sp ℚ ⟶ C, x ≫ c = 𝟙 _ ∧ z ∈ Set.range x} := by
      rintro _ ⟨p, rfl⟩
      apply subset_closure
      refine ⟨(qC p.1 p.2).hom, ?_, ⟨IsLocalRing.closedPoint ℚ, rfl⟩⟩
      have hpt_eq : c.pt (qC p.1 p.2) = Sp.pt (RingHom.id ℚ) := by
        unfold c
        rw [Scheme.pt.pt_comp, hqC p.1 p.2]
        exact π_pt_ptOfInts _ _
      have hfac := congrArg Scheme.pt.hom hpt_eq
      simpa only [Scheme.pt.hom_pt, Sp.hom_pt, Sp.map_id] using hfac
    have hinj : Function.Injective (fun p : S₂ => (qC p.1 p.2).support) := by
      intro p q h
      dsimp only at h
      apply Subtype.ext
      apply ptOfEnds_injective (by omega : 1 ≤ k) (by omega : 1 ≤ l)
      dsimp only
      rw [← hqC p.1 p.2, ← hqC q.1 q.2, Scheme.pt.support_pt, Scheme.pt.support_pt, h]
    have : Infinite S₂ := hS₂_inf.to_subtype
    exact (Set.infinite_range_of_injective hinj) (hfin.subset hpts_sub)
  have : GeometricallyIntegral c := geom_integral_of_dense c hdense_C
  obtain ⟨C₀, ν, hres, hiso⟩ := exists_resolves_projective c isClosed_empty Set.empty_ne_univ
  have : IsIntegral C₀ := hres.integral
  have : IsProjective (ν ≫ c) := hres.projective
  have : IsProper (ν ≫ c) := IsProjective.isProper (ν ≫ c)
  have : Smooth (ν ≫ c) := hres.snc.smooth
  have : IsDominant ν := hres.birat.isDominant
  have hC₀_rdim : ∀ x : C₀, (ν ≫ c).rdim x = 1 := by
    obtain ⟨U, iU, hiU_open, hiU_dom, hiUν_open, hiUν_dom⟩ := hres.birat
    have : IsOpenImmersion iU := hiU_open
    have : IsDominant iU := hiU_dom
    have : IsOpenImmersion (iU ≫ ν) := hiUν_open
    have : IsDominant (iU ≫ ν) := hiUν_dom
    have : Nonempty U := iU.denseRange.nonempty
    have : IsIntegral U := isIntegral_of_isOpenImmersion iU
    have hsm_gen : c.SmoothAt (genericPoint C) := by
      have hd := c.dense_smoothLocus_of_perfectField
      have hmem : genericPoint C ∈ c.smoothLocus :=
        (genericPoint_specializes _).mem_open c.smoothLocus.isOpen hd.nonempty.some_mem
      exact ⟨c.fpAt (genericPoint C), Scheme.Hom.mem_smoothLocus.mp hmem⟩
    have hgen_eq : (iU ≫ ν) (genericPoint U) = genericPoint C := (iU ≫ ν).genericPoint_map
    have h1 : (ν ≫ c).rdim (iU (genericPoint U)) = c.rdim ((iU ≫ ν) (genericPoint U)) := by
      have ha := (iU.smoothAt (genericPoint U)).rdim_comp ((ν ≫ c).smoothAt _)
      have hb := ((iU ≫ ν).smoothAt (genericPoint U)).rdim_comp (hgen_eq.symm ▸ hsm_gen)
      rw [Category.assoc] at hb
      rw [iU.rdim_of_etale] at ha
      rw [(iU ≫ ν).rdim_of_etale] at hb
      omega
    have hc_rdim : c.rdim (genericPoint C) = 1 := by
      obtain ⟨W, hW_mem, hW_sm⟩ := hsm_gen.nhds
      have : Nonempty W := ⟨⟨genericPoint C, hW_mem⟩⟩
      have : IsIntegral W := isIntegral_of_isOpenImmersion W.ι
      have hW_dim : topologicalKrullDim W = 1 := by
        refine le_antisymm (hC_dim ▸ W.ι.isOpenEmbedding.topologicalKrullDim_le) ?_
        have hW_compl_ne : (W : Set C)ᶜ ≠ Set.univ := fun he =>
          he.ge (Set.mem_univ (genericPoint C)) hW_mem
        have hW_fin := (OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve
          hC_dim W.isOpen.isClosed_compl hW_compl_ne).1
        have hW_inf_set : (W : Set C).Infinite := by
          simpa using hC_inf.sdiff hW_fin
        have hW_inf : (Set.univ : Set W).Infinite := fun hfin =>
          hW_inf_set (by
            rw [← Subtype.range_coe (s := (W : Set C)), ← Set.image_univ]
            exact hfin.image Subtype.val)
        exact one_le_dim_of_infinite hW_inf
      let gW : (W : Scheme) := ⟨genericPoint C, hW_mem⟩
      have hW_pure : Numerical.Pure (W.ι ≫ c) ((W.ι ≫ c).rdim gW) :=
        fun w => (W.ι ≫ c).isLocallyConstant_rdim.apply_eq_of_preconnectedSpace w _
      have hdim_eq := hW_pure.dim
      rw [hW_dim] at hdim_eq
      have hr : (W.ι ≫ c).rdim gW = 1 :=
        Nat.cast_injective (WithBot.coe_injective hdim_eq.symm)
      rw [← hr, (W.ι.smoothAt gW).rdim_comp hsm_gen, W.ι.rdim_of_etale, zero_add]
      rfl
    intro x
    rw [(ν ≫ c).isLocallyConstant_rdim.apply_eq_of_preconnectedSpace x (iU (genericPoint U)),
      h1, hgen_eq, hc_rdim]
  have hC₀_dim : topologicalKrullDim C₀ = 1 := by
    simpa using (show Numerical.Pure (ν ≫ c) 1 from hC₀_rdim).dim
  have hSm_iso : c.smoothLocus ≤ isoLocus ν := by
    have : c.smoothLocus ⊓ ⟨(∅ : Set C)ᶜ, isClosed_empty.isOpen_compl⟩ = c.smoothLocus := by
      ext x; simp
    rw [this] at hiso
    exact isIso_restrict_iff.mp hiso
  have hsm_compl_fin : (c.smoothLocus : Set C)ᶜ.Finite := by
    have hne : (c.smoothLocus : Set C)ᶜ ≠ Set.univ := fun he => by
      obtain ⟨x, hx⟩ := c.dense_smoothLocus_of_perfectField.nonempty
      exact he.ge (Set.mem_univ x) hx
    exact (OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve
      hC_dim c.smoothLocus.isOpen.isClosed_compl hne).1
  have hbad_fin : { p ∈ S₂ | ∃ hp : p ∈ S₂, (qC p hp).support ∉ c.smoothLocus }.Finite := by
    have hsub : { p : S₂ | (qC p.1 p.2).support ∉ c.smoothLocus }.Finite := by
      refine hsm_compl_fin.preimage ?_
      intro p _ q _ h
      dsimp only at h
      apply Subtype.ext
      apply ptOfEnds_injective (by omega : 1 ≤ k) (by omega : 1 ≤ l)
      dsimp only
      rw [← hqC p.1 p.2, ← hqC q.1 q.2, Scheme.pt.support_pt, Scheme.pt.support_pt, h]
    refine (hsub.image Subtype.val).subset ?_
    rintro p ⟨hp, _, hns⟩
    exact ⟨⟨p, hp⟩, hns, rfl⟩
  let S₃ : Set (ℕ × ℕ) := { p ∈ S₂ | ∀ hp : p ∈ S₂, (qC p hp).support ∈ c.smoothLocus }
  have hS₃_inf : S₃.Infinite := by
    refine (hS₂_inf.sdiff hbad_fin).mono ?_
    rintro p ⟨hp, hnb⟩
    refine ⟨hp, fun hp' => ?_⟩
    by_contra hns
    exact hnb ⟨hp, hp', hns⟩
  have hlift_nu : ∀ (p : ℕ × ℕ) (hp : p ∈ S₃), ∃ q : C₀.pt ℚ, ν.pt q = qC p hp.1 := by
    intro p hp
    have hrange : Set.range (qC p hp.1).hom ⊆ isoLocus ν := by
      rintro _ ⟨z, rfl⟩
      have hz : z = IsLocalRing.closedPoint ℚ := Subsingleton.elim _ _
      rw [hz]
      exact hSm_iso (hp.2 hp.1)
    obtain ⟨i, hi, _⟩ := existsUnique_lift_of_range_subset_isoLocus (qC p hp.1).hom hrange
    exact ⟨⟨i⟩, Scheme.pt.ext hi⟩
  choose lift hlift_nu using hlift_nu
  have hlift : ∀ (p : ℕ × ℕ) (hp : p ∈ S₃), (ν ≫ ιC).pt (lift p hp) = ptOfEnds k l p.1 p.2 := by
    intro p hp
    rw [Scheme.pt.pt_comp, hlift_nu p hp, hqC p hp.1]
  have : GeometricallyIntegral (ν ≫ c) := by
    have : AlgebraicGeometry.IsNoetherian C₀ := isNoetherian_of_finiteType (ν ≫ c)
    have : JacobsonSpace C₀ := LocallyOfFiniteType.jacobsonSpace (ν ≫ c)
    refine geom_integral_of_dense (ν ≫ c) ?_
    by_contra hnd
    have hcl_ne : closure {z : C₀ | ∃ x : Sp ℚ ⟶ C₀, x ≫ (ν ≫ c) = 𝟙 _ ∧ z ∈ Set.range x} ≠
        Set.univ := fun h => hnd (dense_iff_closure_eq.mpr h)
    have hfin := (OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve
      hC₀_dim isClosed_closure hcl_ne).1
    have hpts_sub : Set.range (fun p : S₃ => (lift p.1 p.2).support) ⊆
        closure {z : C₀ | ∃ x : Sp ℚ ⟶ C₀, x ≫ (ν ≫ c) = 𝟙 _ ∧ z ∈ Set.range x} := by
      rintro _ ⟨p, rfl⟩
      apply subset_closure
      refine ⟨(lift p.1 p.2).hom, ?_, ⟨IsLocalRing.closedPoint ℚ, rfl⟩⟩
      have hpt_eq : (ν ≫ c).pt (lift p.1 p.2) = Sp.pt (RingHom.id ℚ) := by
        rw [Scheme.pt.pt_comp, hlift_nu p.1 p.2]
        unfold c
        rw [Scheme.pt.pt_comp, hqC p.1 p.2.1]
        exact π_pt_ptOfInts _ _
      have hfac := congrArg Scheme.pt.hom hpt_eq
      simpa only [Scheme.pt.hom_pt, Sp.hom_pt, Sp.map_id] using hfac
    have hinj : Function.Injective (fun p : S₃ => (lift p.1 p.2).support) := by
      intro p q h
      dsimp only at h
      apply Subtype.ext
      apply ptOfEnds_injective (by omega : 1 ≤ k) (by omega : 1 ≤ l)
      dsimp only
      rw [← hlift p.1 p.2, ← hlift q.1 q.2, Scheme.pt.support_pt, Scheme.pt.support_pt, h]
    have : Infinite S₃ := hS₃_inf.to_subtype
    exact (Set.infinite_range_of_injective hinj) (hfin.subset hpts_sub)
  have hSm_dim1 : SmoothOfRelativeDimension 1 (ν ≫ c) :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, hC₀_rdim⟩
  exact ⟨{
    hk_pos := by omega
    hl_pos := by omega
    C := C
    C_int := hC_int
    C_dim := hC_dim
    ιC := ιC
    ιC_closed := hιC_closed
    C₀ := C₀
    C₀_int := hres.integral
    ν := ν
    ν_birat := hres.birat
    c₀ := ν ≫ c
    c₀_eq := (Category.assoc ν ιC π).symm
    c₀_proj := hres.projective
    c₀_geom := inferInstance
    c₀_smooth := hSm_dim1
    S₃ := S₃
    hS₃_sub := fun p hp => hp.1.1.1
    hS₃_inf := hS₃_inf
    lift := lift
    lift_spec := hlift
  }⟩

/-! ### Section 2: Boundary divisor `D₀` on `C₀` and Siegel bound `¬ Big (logCanonical c₀ D₀)` -/

/-- The point at infinity `{∞} ⊂ ℙ¹_ℚ`. -/
def inftyP1 : Set P1Q := Set.range (ProjectiveLine.infty (Sp ℚ))

/-- The finite marked points `{0, 1, …, k - 1} ⊂ ℙ¹_ℚ`. -/
def finiteMarkedP1 (k : ℕ) : Set P1Q := markedP1 k \ inftyP1

lemma inftyP1_isClosed : IsClosed inftyP1 :=
  (ProjectiveLine.infty (Sp ℚ)).isClosedEmbedding.isClosed_range

lemma inftyP1_eq_compl_chart0 : inftyP1 = (ProjectiveLine.chart (Sp ℚ) 0 : Set P1Q)ᶜ :=
  ProjectiveLine.range_infty (Sp ℚ)

lemma inftyP1_sub_markedP1 (k : ℕ) : inftyP1 ⊆ markedP1 k := by
  intro x hx
  rw [inftyP1_eq_compl_chart0] at hx
  change x ∉ P1Q.unitOpen (markedSection k)
  rw [(reg_markedSection k).mem_unitOpen]
  intro hu
  have hx1 : x ∈ ProjectiveLine.chart (Sp ℚ) 1 := by
    obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart x
    fin_cases i
    · exact (hx hi).elim
    · exact hi
  have hpoly := PSpace.poly_eq (1 : Fin 2) (markedPoly_isHomogeneous ℚ k) x hx1
  have h0_not_unit : ¬ IsUnit (PSpace.relX (Sp ℚ) (0 : Fin 2) x) :=
    mt (PSpace.isUnit_relX (Sp ℚ) 0 x).mp hx
  have hfac : markedSection k x = PSpace.relX (Sp ℚ) (0 : Fin 2) x *
      PSpace.poly (∏ j ∈ Finset.range k,
        (MvPolynomial.X 1 - MvPolynomial.C (j : ℚ) * MvPolynomial.X 0)) x := by
    change PSpace.poly (markedPoly ℚ k) x = _
    unfold markedPoly
    rw [map_mul, PSpace.poly_X]
    rfl
  rw [hfac, IsUnit.mul_iff] at hu
  exact h0_not_unit hu.1

lemma finiteMarkedP1_isClosed (k : ℕ) : IsClosed (finiteMarkedP1 k) := by
  have : AlgebraicGeometry.IsNoetherian P1Q := isNoetherian_of_finiteType π1
  have : JacobsonSpace P1Q := LocallyOfFiniteType.jacobsonSpace π1
  have hfin := Lang.curve_finite π1 (markedP1_isClosed k) (markedP1_ne_univ k)
  have hsub_fin : (finiteMarkedP1 k).Finite := hfin.1.subset Set.sdiff_subset
  have hsub_cl : finiteMarkedP1 k ⊆ closedPoints P1Q := Set.sdiff_subset.trans hfin.2
  rw [← Set.biUnion_of_singleton (finiteMarkedP1 k)]
  exact hsub_fin.isClosed_biUnion fun x hx => hsub_cl hx

/-- The reduced boundary divisor `D₀ = P_∞ ∪ (M_x △ M_y) ⊂ C₀` attached to `E : ExtractedCurve k l S`. -/
def curveBoundary {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S) : Set E.C₀ :=
  (E.x_f ⁻¹' inftyP1 ∪ E.y_f ⁻¹' inftyP1) ∪
    ((E.x_f ⁻¹' finiteMarkedP1 k \ E.y_f ⁻¹' finiteMarkedP1 l) ∪
     (E.y_f ⁻¹' finiteMarkedP1 l \ E.x_f ⁻¹' finiteMarkedP1 k))

lemma curveBoundary_isClosed {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S)
    (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    IsClosed (curveBoundary E) := by
  have : IsProper E.c₀ := IsProjective.isProper E.c₀
  have : AlgebraicGeometry.IsNoetherian E.C₀ := isNoetherian_of_finiteType E.c₀
  have : JacobsonSpace E.C₀ := LocallyOfFiniteType.jacobsonSpace E.c₀
  have hfin_x : IsClosed (E.x_f ⁻¹' markedP1 k) ∧ E.x_f ⁻¹' markedP1 k ≠ Set.univ := by
    refine ⟨(markedP1_isClosed k).preimage E.x_f.continuous, fun heq => ?_⟩
    obtain ⟨p, hp⟩ := (E.hS₃_inf.sdiff (finite_fst_le_of_equalSupport hl E.S₃
      (fun q hq => hS q (E.hS₃_sub hq)) k)).nonempty
    have hx_gt : k < p.1 := by
      by_contra hle; exact hp.2 ⟨hp.1, not_lt.mp hle⟩
    have hnot := pt1_notMem_markedP1 (k := k) (a := ((p.1 + k - 1 : ℕ) : ℤ)) (by omega)
    rw [← E.lift_x_f p hp.1, Scheme.pt.support_pt] at hnot
    exact hnot (heq.ge (Set.mem_univ (E.lift p hp.1).support))
  have hfin_y : IsClosed (E.y_f ⁻¹' markedP1 l) ∧ E.y_f ⁻¹' markedP1 l ≠ Set.univ := by
    refine ⟨(markedP1_isClosed l).preimage E.y_f.continuous, fun heq => ?_⟩
    obtain ⟨p, hp⟩ := (E.hS₃_inf.sdiff (finite_snd_le_of_equalSupport hk E.S₃
      (fun q hq => hS q (E.hS₃_sub hq)) l)).nonempty
    have hy_gt : l < p.2 := by
      by_contra hle; exact hp.2 ⟨hp.1, not_lt.mp hle⟩
    have hnot := pt1_notMem_markedP1 (k := l) (a := ((p.2 + l - 1 : ℕ) : ℤ)) (by omega)
    rw [← E.lift_y_f p hp.1, Scheme.pt.support_pt] at hnot
    exact hnot (heq.ge (Set.mem_univ (E.lift p hp.1).support))
  have hU_closed : IsClosed (E.x_f ⁻¹' markedP1 k ∪ E.y_f ⁻¹' markedP1 l) :=
    hfin_x.1.union hfin_y.1
  have hU_ne : E.x_f ⁻¹' markedP1 k ∪ E.y_f ⁻¹' markedP1 l ≠ Set.univ := by
    intro heq
    have hsub := Lang.curve_finite E.c₀ hfin_x.1 hfin_x.2 |>.1.union
      (Lang.curve_finite E.c₀ hfin_y.1 hfin_y.2).1
    have hinfC : (Set.univ : Set E.C₀).Infinite := by
      have : Infinite E.S₃ := E.hS₃_inf.to_subtype
      have hinj : Function.Injective (fun p : E.S₃ => (E.lift p.1 p.2).support) :=
        fun p q h => Subtype.ext (E.lift_support_inj p.2 q.2 h)
      exact (Set.infinite_range_of_injective hinj).mono (Set.subset_univ _)
    exact hinfC (heq ▸ hsub)
  have hU_fin := Lang.curve_finite E.c₀ hU_closed hU_ne
  have hsub : curveBoundary E ⊆ E.x_f ⁻¹' markedP1 k ∪ E.y_f ⁻¹' markedP1 l := by
    rintro z ((hz | hz) | (⟨hz, _⟩ | ⟨hz, _⟩))
    · exact Or.inl (inftyP1_sub_markedP1 k hz)
    · exact Or.inr (inftyP1_sub_markedP1 l hz)
    · exact Or.inl hz.1
    · exact Or.inr hz.1
  have hD_fin : (curveBoundary E).Finite := hU_fin.1.subset hsub
  have hD_cl : curveBoundary E ⊆ closedPoints E.C₀ := hsub.trans hU_fin.2
  rw [← Set.biUnion_of_singleton (curveBoundary E)]
  exact hD_fin.isClosed_biUnion fun z hz => hD_cl hz

lemma curveBoundary_ne_univ {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S)
    (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    curveBoundary E ≠ Set.univ := by
  intro heq
  obtain ⟨p, hp⟩ := (E.hS₃_inf.sdiff ((finite_fst_le_of_equalSupport hl E.S₃
    (fun q hq => hS q (E.hS₃_sub hq)) k).union (finite_snd_le_of_equalSupport hk E.S₃
    (fun q hq => hS q (E.hS₃_sub hq)) l))).nonempty
  have hx_gt : k < p.1 := by
    by_contra hle; exact hp.2 (Or.inl ⟨hp.1, not_lt.mp hle⟩)
  have hy_gt : l < p.2 := by
    by_contra hle; exact hp.2 (Or.inr ⟨hp.1, not_lt.mp hle⟩)
  have hnx := pt1_notMem_markedP1 (k := k) (a := ((p.1 + k - 1 : ℕ) : ℤ)) (by omega)
  have hny := pt1_notMem_markedP1 (k := l) (a := ((p.2 + l - 1 : ℕ) : ℤ)) (by omega)
  rw [← E.lift_x_f p hp.1, Scheme.pt.support_pt] at hnx
  rw [← E.lift_y_f p hp.1, Scheme.pt.support_pt] at hny
  have hmem := heq.ge (Set.mem_univ (E.lift p hp.1).support)
  rcases hmem with (h1 | h2) | (⟨h1, _⟩ | ⟨h2, _⟩)
  · exact hnx (inftyP1_sub_markedP1 k h1)
  · exact hny (inftyP1_sub_markedP1 l h2)
  · exact hnx h1.1
  · exact hny h2.1

/-- Explicit proper `R₀`-model `ℙ¹_{R₀}` for `π1 : P1Q ⟶ Sp ℚ`. -/
def modelP1 : ReductionModel π1 where
  S := ∅
  Y := ProjectiveLine (Sp R0)
  model := ProjectiveLine.π (Sp R0)
  proper := inferInstance
  j := ProjectiveLine.map (Sp.map ιR0)
  pb := ProjectiveLine.isPullback_map (Sp.map ιR0)

private def r0ToFinRing' (w : FinPlace ℚ) : R0 →+* finRing w :=
  ιR0.codRestrict (finRing w) fun a => by
    rw [mem_finRing, FinPlace.abv_le_one_iff]
    exact a.property w (Finset.notMem_empty w)

private def modelLift1 (w : FinPlace ℚ) (a : ℤ) : modelP1.Y.pt (finRing w) :=
  ProjectiveLine.mkPt 0 (Sp.pt (r0ToFinRing' w)) (a : finRing w)

private lemma modelLift1_map (w : FinPlace ℚ) (a : ℤ) :
    (modelLift1 w a).map (finRing w).subtype = modelP1.j.pt (pt1 a) := by
  unfold modelLift1 modelP1 pt1
  simp only [ProjectiveLine.mkPt_map, ProjectiveLine.map_pt_mkPt, map_intCast]
  congr 1
  rw [Sp.pt_map, Sp.map_pt]
  congr 1
  ext r; simp [r0ToFinRing', Sp.toRingHom_pt]

/-- An integral point `pt1 a` (`a ∈ ℤ`) never contacts `{∞}` on `modelP1` at any finite place. -/
private lemma not_contact_inftyP1 (a : ℤ) (w : FinPlace ℚ) :
    ¬ modelP1.contact inftyP1 (pt1 a) w := by
  intro hc
  have hw : w.comap (π1.pt (pt1 a)).toRingHom ∉ modelP1.S := Finset.notMem_empty _
  have hmem := (modelP1.contact_iff inftyP1 (pt1 a) hw (modelLift1 w a) (modelLift1_map w a)).mp hc
  let U0 : modelP1.Y.Opens := ProjectiveLine.chart (Sp R0) 0
  have hsub : modelP1.j '' inftyP1 ⊆ (U0 : Set modelP1.Y)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h0
    rw [inftyP1_eq_compl_chart0] at hx
    have : x ∈ (ProjectiveLine.map (Sp.map ιR0)) ⁻¹ᵁ ProjectiveLine.chart (Sp R0) 0 := h0
    rw [ProjectiveLine.map_preimage_chart] at this
    exact hx this
  have hcl : modelP1.boundary inftyP1 ⊆ (U0 : Set modelP1.Y)ᶜ :=
    closure_minimal hsub U0.isOpen.isClosed_compl
  exact hcl hmem (ProjectiveLine.support_mkPt 0 _ _)

/-- Exact characterization of contact of `pt1 ((x + k - 1 : ℕ) : ℤ)` with `markedP1 k` on `modelP1`:
it holds if and only if `w.resPrime.val ∣ blockProd k x`. -/
private lemma contact_markedP1_iff {k x : ℕ} (hk : 1 ≤ k) (w : FinPlace ℚ) :
    modelP1.contact (markedP1 k) (pt1 ((x + k - 1 : ℕ) : ℤ)) w ↔
      w.resPrime.val ∣ blockProd k x := by
  let X : ℤ := ((x + k - 1 : ℕ) : ℤ)
  have hw : w.comap (π1.pt (pt1 X)).toRingHom ∉ modelP1.S := Finset.notMem_empty _
  rw [modelP1.contact_iff (markedP1 k) (pt1 X) hw (modelLift1 w X) (modelLift1_map w X)]
  constructor
  · intro hmem
    let sY : (ProjectiveLine (Sp R0)).Raw := PSpace.poly (markedPoly R0 k)
    have hsY_reg : (PSpace.relO1 (Sp R0) (Fin 2) ^ (k + 1)).Reg sY :=
      PSpace.reg_poly (markedPoly_isHomogeneous R0 k)
    let ZY : Set modelP1.Y := ((ProjectiveLine (Sp R0)).unitOpen sY : Set (ProjectiveLine (Sp R0)))ᶜ
    have hsub : modelP1.j '' markedP1 k ⊆ ZY := by
      rintro _ ⟨z, hz, rfl⟩ hu
      have hraw : modelP1.j.rawMap sY = markedSection k := by
        rw [markedSection, ← markedPoly_map ιR0 k]
        exact (PSpace.poly_map (markedPoly R0 k) ιR0).symm
      have hu' : IsUnit (markedSection k z) := by
        rw [← hraw]
        exact (modelP1.j.isUnit_rawMap sY z).mpr (hsY_reg.mem_unitOpen.mp hu)
      exact hz ((reg_markedSection k).mem_unitOpen.mpr hu')
    let pLift : (ProjectiveLine (Sp R0)).pt (finRing w) :=
      ProjectiveLine.mkPt 0 (Sp.pt (r0ToFinRing' w)) (X : finRing w)
    have hy : pLift.support ∈ ZY :=
      closure_minimal hsub ((ProjectiveLine (Sp R0)).unitOpen sY).isOpen.isClosed_compl hmem
    have hnu : ¬ IsUnit (pLift.eval sY) := by
      rw [Scheme.pt.eval_def, isUnit_map_iff]
      exact fun hu => hy (hsY_reg.mem_unitOpen.mpr hu)
    have hev : pLift.eval sY =
        (pLift.eval (PSpace.relX (Sp R0) (0 : Fin 2))) ^ (k + 1) *
          ((blockProd k x : ℕ) : finRing w) := by
      dsimp only [pLift, sY]
      rw [eval_poly_mkPt_zero (markedPoly_isHomogeneous R0 k), eval₂_markedPoly]
      congr 1
      have hcast := congrArg (Int.cast : ℤ → finRing w) (prod_end_sub_eq_blockProd (x := x) hk)
      simpa only [X, Int.cast_prod, Int.cast_sub, Int.cast_natCast] using hcast
    rw [hev, IsUnit.mul_iff] at hnu
    have hnu_b : ¬ IsUnit ((blockProd k x : ℕ) : finRing w) := fun hb =>
      hnu ⟨(eval_relX_mkPt_zero (Sp.pt (r0ToFinRing' w)) (X : finRing w)).1.pow (k + 1), hb⟩
    have hlt : w.abv ((blockProd k x : ℕ) : ℚ) < 1 :=
      not_le.mp (by simpa using (val_unit w ((blockProd k x : ℕ) : finRing w)).not.mp hnu_b)
    have hmemI : ((blockProd k x : ℕ) : 𝓞 ℚ) ∈ w.asIdeal := by
      by_contra hn
      exact hlt.ne (by simpa using (w.abv_eq_one_iff ((blockProd k x : ℕ) : 𝓞 ℚ)).mpr hn)
    exact (w.natCast_mem (blockProd k x)).mp hmemI
  · intro hdvd
    have hp : w.resPrime.val.Prime := w.resPrime.property
    unfold blockProd at hdvd
    obtain ⟨i, hi, hidvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
    rw [Finset.mem_range] at hi
    let j : ℕ := k - 1 - i
    have hj_lt : j < k := by omega
    have hXj_dvd : (w.resPrime.val : ℤ) ∣ X - (j : ℤ) := by
      have heq : X - (j : ℤ) = ((x + i : ℕ) : ℤ) := by dsimp only [X, j]; omega
      rw [heq]
      exact_mod_cast hidvd
    -- The `ℚ`-point `pt1 j` lies in `markedP1 k`, and `modelLift1 w X` and `modelLift1 w j` have
    -- the same closed-point support in `modelP1.Y` because `X ≡ j (mod w)`.
    have hj_mem : (pt1 (j : ℤ)).support ∈ markedP1 k := by
      change (pt1 (j : ℤ)).support ∉ P1Q.unitOpen (markedSection k)
      rw [(reg_markedSection k).mem_unitOpen, ← isUnit_map_iff (pt1 (j : ℤ)).evalOs,
        ← Scheme.pt.eval_def, pt1, markedSection,
        eval_poly_mkPt_zero (markedPoly_isHomogeneous ℚ k), eval₂_markedPoly]
      have hzero : (∏ m ∈ Finset.range k, (((j : ℤ) : ℚ) - (m : ℚ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hj_lt) (by simp)
      rw [hzero, mul_zero]
      exact not_isUnit_zero
    have hsupp_eq : (modelLift1 w X).support = (modelLift1 w (j : ℤ)).support := by
      -- Both points lie in the affine chart `ofPoly R0 0`, and map the closed point of
      -- `Sp (finRing w)` to the same prime ideal of `R0[T]` because `X - j ∈ maximalIdeal (finRing w)`.
      let κ := IsLocalRing.ResidueField (finRing w)
      let res : finRing w →+* κ := IsLocalRing.residue (finRing w)
      have hres_eq : res (X : finRing w) = res ((j : ℤ) : finRing w) := by
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
        have hlt : w.abv (((X - (j : ℤ)) : ℤ) : ℚ) < 1 := by
          have hmemI : (((X - (j : ℤ) : ℤ) : 𝓞 ℚ)) ∈ w.asIdeal :=
            (w.intCast_mem (X - (j : ℤ))).mpr hXj_dvd
          by_contra hge
          have hge' : 1 ≤ w.abv ((((X - (j : ℤ) : ℤ) : 𝓞 ℚ)) : ℚ) := by
            simpa using not_lt.mp hge
          have h1 := (w.abv_eq_one_iff (((X - (j : ℤ) : ℤ) : 𝓞 ℚ))).mp
            (le_antisymm (w.abv_le_one (((X - (j : ℤ) : ℤ) : 𝓞 ℚ))) hge')
          exact h1 hmemI
        exact (val_unit w ((X - (j : ℤ)) : finRing w)).not.mpr (not_le.mpr (by simpa using hlt))
      have hmap_eq : (modelLift1 w X).map res = (modelLift1 w (j : ℤ)).map res := by
        dsimp only [modelLift1, modelP1]
        simp only [ProjectiveLine.mkPt_map, hres_eq]
      have h1 := Scheme.pt.support_map (modelLift1 w X) res
      have h2 := Scheme.pt.support_map (modelLift1 w (j : ℤ)) res
      rw [← h1, hmap_eq, h2]
    rw [hsupp_eq]
    have hspec : (modelP1.j.pt (pt1 (j : ℤ))).support ⤳ (modelLift1 w (j : ℤ)).support := by
      rw [← modelLift1_map w (j : ℤ)]
      exact (modelLift1 w (j : ℤ)).specializes_support_map (finRing w).subtype
    exact hspec.mem_closed isClosed_closure
      (subset_closure ⟨(pt1 (j : ℤ)).support, hj_mem, rfl⟩)

/-- Using `countSpec.center` and `IsCenter.map`, only finitely many finite places of `ℚ` ever
witness contact of the lifted sequence `E.lift p` with `curveBoundary E`. -/
theorem finite_contact_curveBoundary {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S)
    (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors)
    (M : ReductionModel E.c₀) :
    { w : FinPlace ℚ | ∃ (p : ℕ × ℕ) (hp : p ∈ E.S₃),
        M.contact (curveBoundary E) (E.lift p hp) w }.Finite := by
  by_contra hinf_w
  let W := { w : FinPlace ℚ | ∃ (p : ℕ × ℕ) (hp : p ∈ E.S₃),
    M.contact (curveBoundary E) (E.lift p hp) w }
  have hW_inf : W.Infinite := hinf_w
  have : Infinite W := hW_inf.to_subtype
  choose pW hpW hconW using fun w : W => w.property
  let u : Ultrafilter W := Ultrafilter.of (Filter.cofinite : Filter W)
  have hu_le : (u : Filter W) ≤ Filter.cofinite := Ultrafilter.of_le _
  have hbase_cof : Tendsto (fun w : W => (Arith.Place.fin w.1).base) u Filter.cofinite := by
    have hinj : Function.Injective (fun w : W => (Arith.Place.fin w.1).base) := fun a b h => by
      apply Subtype.ext
      apply FinPlace.rat_resPrime_injective
      exact Option.some.inj h
    exact hinj.tendsto_cofinite.mono_left hu_le
  have : IsProper E.c₀ := IsProjective.isProper E.c₀
  obtain ⟨c, hc⟩ := heightSpec.exists_center E.c₀ u
    (fun w : W => E.lift (pW w) (hpW w)) (fun w : W => Arith.Place.fin w.1)
  have hD_closed : IsClosed (curveBoundary E) := curveBoundary_isClosed E hk hl hS
  have hc_ev := countSpec.center M hD_closed hc hbase_cof
  have hc_mem : c ∈ curveBoundary E := by
    obtain ⟨w, hw⟩ := hc_ev.exists
    exact (hw w.1 rfl).mp (hconW w)
  have hcx := hc.map E.x_f
  have hcy := hc.map E.y_f
  have hx_pt : (fun w : W => E.x_f.pt (E.lift (pW w) (hpW w))) =
      fun w : W => pt1 (((pW w).1 + k - 1 : ℕ) : ℤ) :=
    funext fun w => E.lift_x_f (pW w) (hpW w)
  have hy_pt : (fun w : W => E.y_f.pt (E.lift (pW w) (hpW w))) =
      fun w : W => pt1 (((pW w).2 + l - 1 : ℕ) : ℤ) :=
    funext fun w => E.lift_y_f (pW w) (hpW w)
  rw [hx_pt] at hcx
  rw [hy_pt] at hcy
  have hx_not_inf : E.x_f c ∉ inftyP1 := by
    intro hinf_c
    have hev := countSpec.center modelP1 inftyP1_isClosed hcx hbase_cof
    obtain ⟨w, hw⟩ := hev.exists
    exact not_contact_inftyP1 _ w.1 ((hw w.1 rfl).mpr hinf_c)
  have hy_not_inf : E.y_f c ∉ inftyP1 := by
    intro hinf_c
    have hev := countSpec.center modelP1 inftyP1_isClosed hcy hbase_cof
    obtain ⟨w, hw⟩ := hev.exists
    exact not_contact_inftyP1 _ w.1 ((hw w.1 rfl).mpr hinf_c)
  rcases hc_mem with (h1 | h2) | (⟨hxM, hyNM⟩ | ⟨hyM, hxNM⟩)
  · exact hx_not_inf h1
  · exact hy_not_inf h2
  · have hev_x := countSpec.center modelP1 (markedP1_isClosed k) hcx hbase_cof
    have hev_y := countSpec.center modelP1 (markedP1_isClosed l) hcy hbase_cof
    obtain ⟨w, hwx, hwy⟩ := (hev_x.and hev_y).exists
    have hcon_x := (hwx w.1 rfl).mpr hxM.1
    have hdvd_x : w.1.resPrime.val ∣ blockProd k (pW w).1 :=
      (contact_markedP1_iff (by omega) w.1).mp hcon_x
    obtain ⟨hx1, hy1, hpf⟩ := hS (pW w) (E.hS₃_sub (hpW w))
    have hmem_p : w.1.resPrime.val ∈ (blockProd l (pW w).2).primeFactors := by
      rw [← hpf]
      exact Nat.mem_primeFactors.mpr ⟨w.1.resPrime.property, hdvd_x, (blockProd_pos k _ hx1).ne'⟩
    have hdvd_y : w.1.resPrime.val ∣ blockProd l (pW w).2 :=
      Nat.dvd_of_mem_primeFactors hmem_p
    have hcon_y := (contact_markedP1_iff (by omega) w.1).mpr hdvd_y
    have hy_mark : E.y_f c ∈ markedP1 l := (hwy w.1 rfl).mp hcon_y
    exact hyNM ⟨hy_mark, hy_not_inf⟩
  · have hev_x := countSpec.center modelP1 (markedP1_isClosed k) hcx hbase_cof
    have hev_y := countSpec.center modelP1 (markedP1_isClosed l) hcy hbase_cof
    obtain ⟨w, hwx, hwy⟩ := (hev_x.and hev_y).exists
    have hcon_y := (hwy w.1 rfl).mpr hyM.1
    have hdvd_y : w.1.resPrime.val ∣ blockProd l (pW w).2 :=
      (contact_markedP1_iff (by omega) w.1).mp hcon_y
    obtain ⟨hx1, hy1, hpf⟩ := hS (pW w) (E.hS₃_sub (hpW w))
    have hmem_p : w.1.resPrime.val ∈ (blockProd k (pW w).1).primeFactors := by
      rw [hpf]
      exact Nat.mem_primeFactors.mpr ⟨w.1.resPrime.property, hdvd_y, (blockProd_pos l _ hy1).ne'⟩
    have hdvd_x : w.1.resPrime.val ∣ blockProd k (pW w).1 :=
      Nat.dvd_of_mem_primeFactors hmem_p
    have hcon_x := (contact_markedP1_iff (by omega) w.1).mpr hdvd_x
    have hx_mark : E.x_f c ∈ markedP1 k := (hwx w.1 rfl).mp hcon_x
    exact hxNM ⟨hx_mark, hx_not_inf⟩

/-- Siegel's theorem on `(C₀, D₀)` via `closedPointTruncatedBound` + `heightSpec.northcott`:
the log-canonical bundle `logCanonical E.c₀ (curveBoundary E)` CANNOT be big. -/
theorem not_big_logCanonical {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S)
    (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    ¬ Big (logCanonical E.c₀ (curveBoundary E)) := by
  intro hbig
  have : IsProper E.c₀ := IsProjective.isProper E.c₀
  have : Smooth E.c₀ := SmoothOfRelativeDimension.smooth 1 E.c₀
  have : CompactSpace E.C₀ := QuasiCompact.compactSpace_of_compactSpace E.c₀
  have : QuasiSeparatedSpace E.C₀ := quasiSeparatedSpace_of_quasiSeparated E.c₀
  have hD_closed : IsClosed (curveBoundary E) := curveBoundary_isClosed E hk hl hS
  have hD_ne : curveBoundary E ≠ Set.univ := curveBoundary_ne_univ E hk hl hS
  have hD_nc : NC E.c₀ (curveBoundary E) := (Lang.curve_snc E.c₀ hD_closed hD_ne).nc
  obtain ⟨A, hA_ample⟩ := IsProjective.exists_isAmple E.c₀
  obtain ⟨m, hm_pos, s_eff, hs_eff, x_eff, hx_eff⟩ := hbig.exists_eff_div A
  obtain ⟨hK, hhK⟩ := heightSpec.exists_height E.c₀ (logCanonical E.c₀ (curveBoundary E))
  obtain ⟨hA, hhA⟩ := heightSpec.exists_height E.c₀ A
  obtain ⟨C_eff, hC_eff⟩ := heightSpec.lower E.c₀ ((hhK.pow m).div hhA) hs_eff
  obtain ⟨M⟩ := countSpec.exists_model E.c₀
  have hW_fin := finite_contact_curveBoundary E hk hl hS M
  let C_cnt : ℝ := (∑ w ∈ hW_fin.toFinset, |Real.log (w.asIdeal.absNorm : ℝ)|) /
    Module.finrank ℚ ℚ
  have hcnt_bd : ∀ (p : ℕ × ℕ) (hp : p ∈ E.S₃),
      M.count (curveBoundary E) (E.lift p hp) ≤ C_cnt := by
    intro p hp
    unfold ReductionModel.count
    rw [finsum_eq_sum_of_support_subset _ (s := hW_fin.toFinset)]
    · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => ?_) (by positivity)
      split_ifs
      · exact le_abs_self _
      · exact abs_nonneg _
    · intro w hw
      refine hW_fin.mem_toFinset.mpr ⟨p, hp, ?_⟩
      by_contra hnc
      exact hw (by simp [hnc])
  let ε : ℝ := (2 * (m : ℝ))⁻¹
  have hε_pos : 0 < ε := by positivity
  obtain ⟨Z_ex, hZ_closed, hZ_ne, _, C_v, hVojta⟩ :=
    closedPointTruncatedBound E.c₀ (curveBoundary E) hD_nc M A hA_ample.big
      hK hA hhK hhA 1 le_rfl ε hε_pos
  have : AlgebraicGeometry.IsNoetherian E.C₀ := isNoetherian_of_finiteType E.c₀
  have : JacobsonSpace E.C₀ := LocallyOfFiniteType.jacobsonSpace E.c₀
  have hZ_fin : Z_ex.Finite := (Lang.curve_finite E.c₀ hZ_closed hZ_ne).1
  have hZeff_closed : IsClosed ((E.C₀.unitOpen s_eff : Set E.C₀)ᶜ) :=
    (E.C₀.unitOpen s_eff).isOpen.isClosed_compl
  have hZeff_ne : (E.C₀.unitOpen s_eff : Set E.C₀)ᶜ ≠ Set.univ := fun he =>
    he.ge (Set.mem_univ x_eff) (hs_eff.mem_unitOpen.mpr hx_eff)
  have hZeff_fin : (E.C₀.unitOpen s_eff : Set E.C₀)ᶜ.Finite :=
    (Lang.curve_finite E.c₀ hZeff_closed hZeff_ne).1
  let B_h : ℝ := 2 * (m : ℝ) * (logDiscr ℚ + C_cnt + C_v) - 2 * C_eff
  have hNorth := heightSpec.northcott (F := ℚ) E.c₀ hhA hA_ample B_h
  have hbad_fin : { p : E.S₃ | (E.lift p.1 p.2).support ∈ Z_ex ∪ (E.C₀.unitOpen s_eff : Set E.C₀)ᶜ }.Finite := by
    refine (hZ_fin.union hZeff_fin).preimage ?_
    intro p _ q _ h
    exact Subtype.ext (E.lift_support_inj p.2 q.2 h)
  have hgood_fin : { p : E.S₃ | (E.lift p.1 p.2).support ∉ Z_ex ∪ (E.C₀.unitOpen s_eff : Set E.C₀)ᶜ }.Finite := by
    have hsub : (fun p : E.S₃ => E.lift p.1 p.2) ''
        { p : E.S₃ | (E.lift p.1 p.2).support ∉ Z_ex ∪ (E.C₀.unitOpen s_eff : Set E.C₀)ᶜ } ⊆
        { x : E.C₀.pt ℚ | hA x.support ≤ B_h } := by
      rintro _ ⟨p, hp, rfl⟩
      have hnotZ : (E.lift p.1 p.2).support ∉ Z_ex := fun h => hp (Or.inl h)
      have hunit : IsUnit (s_eff (E.lift p.1 p.2).support) :=
        hs_eff.mem_unitOpen.mp (by by_contra hn; exact hp (Or.inr hn))
      have : Mono (E.lift p.1 p.2).hom := E.lift_mono p.1 p.2
      have hv := hVojta (E.lift p.1 p.2) hnotZ (by simp)
      have heff := hC_eff (E.lift p.1 p.2) hunit
      have hcnt := hcnt_bd p.1 p.2
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hm_mul : (m : ℝ) * hK (E.lift p.1 p.2).support ≤
          (m : ℝ) * (logDiscr ℚ + C_cnt + ε * hA (E.lift p.1 p.2).support + C_v) :=
        mul_le_mul_of_nonneg_left (by linarith) hm_pos_r.le
      have hmε : (m : ℝ) * ε = 1 / 2 := by
        dsimp only [ε]; field_simp
      change hA (E.lift p.1 p.2).support ≤ B_h
      dsimp only [B_h]
      have hstep : (m : ℝ) * hK (E.lift p.1 p.2).support ≤
          (m : ℝ) * (logDiscr ℚ + C_cnt + C_v) + (1 / 2) * hA (E.lift p.1 p.2).support := by
        calc (m : ℝ) * hK (E.lift p.1 p.2).support
            ≤ (m : ℝ) * (logDiscr ℚ + C_cnt + ε * hA (E.lift p.1 p.2).support + C_v) := hm_mul
          _ = (m : ℝ) * (logDiscr ℚ + C_cnt + C_v) +
                ((m : ℝ) * ε) * hA (E.lift p.1 p.2).support := by ring
          _ = (m : ℝ) * (logDiscr ℚ + C_cnt + C_v) +
                (1 / 2) * hA (E.lift p.1 p.2).support := by rw [hmε]
      linarith only [hstep, heff]
    have hinj : Function.Injective (fun p : E.S₃ => E.lift p.1 p.2) := fun p q h =>
      Subtype.ext (E.lift_support_inj p.2 q.2 (congrArg Scheme.pt.support h))
    exact (hNorth.subset hsub).of_finite_image hinj.injOn
  have : Infinite E.S₃ := E.hS₃_inf.to_subtype
  have huniv : (Set.univ : Set E.S₃).Finite :=
    (hbad_fin.union hgood_fin).subset fun p _ => by
      by_cases h : (E.lift p.1 p.2).support ∈ Z_ex ∪ (E.C₀.unitOpen s_eff : Set E.C₀)ᶜ
      · exact Or.inl h
      · exact Or.inr h
  exact Set.infinite_univ huniv

/-! ### Section 3: Base change to `K = qbar`, degree bound, and `Place ≃ closedPoints` -/

/-- `K = OAI.NumberTheory.Vojta.Unbounded.Four.K` (`= qbar`). -/
abbrev Kbar : Type := OAI.NumberTheory.Vojta.Unbounded.Four.K

/-- Base change of a `ℚ`-scheme `X` along `ℚ → Kbar`. -/
abbrev bcK {X : Scheme.{0}} (πX : X ⟶ Sp ℚ) : Scheme.{0} :=
  pullback πX (Sp.map (algebraMap ℚ Kbar))

abbrev bcKProj {X : Scheme.{0}} (πX : X ⟶ Sp ℚ) : bcK πX ⟶ X :=
  pullback.fst _ _

abbrev bcKπ {X : Scheme.{0}} (πX : X ⟶ Sp ℚ) : bcK πX ⟶ Sp Kbar :=
  pullback.snd _ _

/-- On an integral smooth projective curve over an algebraically closed field, any line bundle of
strictly positive degree is big. -/
lemma big_of_degree_pos {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    [IsIntegral X] (πX : X ⟶ Sp k) [IsProjective πX] [SmoothOfRelativeDimension 1 πX]
    {L : X.Line} (hdeg : 0 < Numerical.degree L) :
    Big L := by
  have : Smooth πX := SmoothOfRelativeDimension.smooth 1 πX
  have : IsProper πX := IsProjective.isProper πX
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace πX
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated πX
  have hdim : topologicalKrullDim X = 1 := by
    obtain ⟨_, hr⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
      (inferInstance : SmoothOfRelativeDimension 1 πX)
    simpa using (show Numerical.Pure πX 1 from hr).dim
  obtain ⟨A, hA_va⟩ := IsProjective.exists_isVeryAmple πX
  have hdA : 0 < Numerical.degree A := Numerical.degree_pos πX hdim hA_va
  -- Every test curve `t : Test X` on the integral 1-dimensional curve `X` is an isomorphism.
  have htest_iso : ∀ t : Numerical.Test X, IsIso t.i := by
    intro t
    have := t.integral
    have := t.closed
    have hrange : Set.range t.i = Set.univ := by
      by_contra hne
      have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType πX
      have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace πX
      have hfin := (Lang.curve_finite πX t.i.isClosedEmbedding.isClosed_range hne).1
      have : Finite (Set.range t.i) := hfin.to_subtype
      have : Finite t.C := Finite.of_injective (Set.rangeFactorization t.i)
        (fun a b h => t.i.isClosedEmbedding.injective (congrArg Subtype.val h))
      have h0 : topologicalKrullDim t.C ≤ 0 := by
        have : JacobsonSpace t.C := LocallyOfFiniteType.jacobsonSpace (t.i ≫ πX)
        have : DiscreteTopology t.C :=
          JacobsonSpace.discreteTopology (Set.toFinite _)
        exact topologicalKrullDim_zero_of_discreteTopology t.C
      rw [t.dim] at h0
      exact not_le_of_gt (by decide : (0 : WithBot ℕ∞) < 1) h0
    have : IsDominant t.i := ⟨by rw [DenseRange, hrange]; exact dense_univ⟩
    have hdom : IsSchemeTheoreticallyDominant t.i :=
      IsSchemeTheoreticallyDominant.of_isDominant t.i
    exact IsSchemeTheoreticallyDominant.isIso t.i
  have hnum_eq : ∀ M N : X.Line,
      Numerical.degree M = Numerical.degree N → numClass M = numClass N := by
    intro M N hMN
    refine Subtype.ext (funext fun t => ?_)
    have := t.integral
    have := t.closed
    have : IsIso t.i := htest_iso t
    change (Numerical.degree (t.i.lineMap M) : ℝ) = (Numerical.degree (t.i.lineMap N) : ℝ)
    have hpull_deg : ∀ P : X.Line, Numerical.degree (t.i.lineMap P) = Numerical.degree P := by
      intro P
      have hvan_iso : ∀ (s : X.Raw) (y : t.C),
          Numerical.vanishing (t.i.rawMap s) y = Numerical.vanishing s (t.i y) := by
        intro s y
        unfold Numerical.vanishing
        rw [Module.length_quotient, Module.length_quotient]
        have hbij : Function.Bijective (t.i.mapOs y) :=
          ConcreteCategory.bijective_of_isIso (t.i.stalkMap y)
        let e : X.Os (t.i y) ≃+* t.C.Os y := RingEquiv.ofBijective (t.i.mapOs y) hbij
        let isoI : Ideal (X.Os (t.i y)) ≃o Ideal (t.C.Os y) :=
          { toFun := Ideal.map e.toRingHom
            invFun := Ideal.map e.symm.toRingHom
            left_inv := fun I => by rw [Ideal.map_map]; simp [Ideal.map_id]
            right_inv := fun J => by rw [Ideal.map_map]; simp [Ideal.map_id]
            map_rel_iff' := fun {I₁ I₂} =>
              ⟨fun h => by
                have h' := Ideal.map_mono (f := e.symm.toRingHom) h
                simpa [Ideal.map_map] using h', Ideal.map_mono⟩ }
        have hJ : Ideal.span {t.i.rawMap s y} = isoI (Ideal.span {s (t.i y)}) := by
          simp [isoI, Ideal.map_span, e, t.i.rawMap_apply]
        rw [hJ]
        apply le_antisymm
        · rw [Order.coheight_le_iff]
          intro p hp
          have hp' : Ideal.span {s (t.i y)} ≤ (p.map isoI.symm isoI.symm.strictMono).head := by
            simpa using isoI.symm.monotone hp
          simpa using Order.length_le_coheight hp'
        · rw [Order.coheight_le_iff]
          intro p hp
          have hp' : isoI (Ideal.span {s (t.i y)}) ≤ (p.map isoI isoI.strictMono).head := by
            simpa using isoI.monotone hp
          simpa using Order.length_le_coheight hp'
      have hzeros_iso : ∀ s : X.Raw, Numerical.zeros (t.i.rawMap s) = Numerical.zeros s := by
        intro s
        unfold Numerical.zeros
        have hbij : Function.Bijective t.i :=
          (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso t.i))).bijective
        let eY : t.C ≃ X := Equiv.ofBijective t.i hbij
        calc ∑ᶠ y : t.C, (Numerical.vanishing (t.i.rawMap s) y).toNat
            = ∑ᶠ y : t.C, (Numerical.vanishing s (eY y)).toNat :=
              finsum_congr fun y => congrArg ENat.toNat (hvan_iso s y)
          _ = ∑ᶠ x : X, (Numerical.vanishing s x).toNat :=
              finsum_comp_equiv (f := fun x => (Numerical.vanishing s x).toNat) eY
      obtain ⟨B, s₁, s₂, h1, h1', h2, h2', hdegP⟩ := Numerical.degree_spec πX P
      have hne_pull : ∀ (s : X.Raw), (∀ x, s x ≠ 0) → ∀ y, t.i.rawMap s y ≠ 0 := by
        intro s hs y hy
        have hbij : Function.Bijective (t.i.mapOs y) :=
          ConcreteCategory.bijective_of_isIso (t.i.stalkMap y)
        exact hs (t.i y) (hbij.1 (by simpa only [t.i.rawMap_apply, map_zero] using hy))
      have h_iso_deg : Numerical.IsDegree (t.i.lineMap P) (Numerical.degree P) := by
        refine ⟨t.i.lineMap B, t.i.rawMap s₁, t.i.rawMap s₂, ?_, hne_pull s₁ h1',
          h2.pull t.i, hne_pull s₂ h2', ?_⟩
        · rw [← map_mul]; exact h1.pull t.i
        · rw [hzeros_iso s₁, hzeros_iso s₂]; exact hdegP
      exact (Numerical.isDegree_iff (t.i ≫ πX) t.dim).mp h_iso_deg
    rw [hpull_deg M, hpull_deg N, hMN]
  let dA : ℕ := (Numerical.degree A).toNat
  let dL : ℕ := (Numerical.degree L).toNat
  have hdA_pos : 0 < dA := by omega
  have hdL_pos : 0 < dL := by omega
  have hdeg_eq : Numerical.degree (L ^ (2 * dA) / A ^ dL) = Numerical.degree (A ^ dL) := by
    have hmul_pow : ∀ (P : X.Line) (n : ℕ), Numerical.degree (P ^ n) = (n : ℤ) * Numerical.degree P := by
      intro P n
      induction n with
      | zero =>
        have h1 := Numerical.degree_mul πX hdim 1 P
        rw [one_mul] at h1
        rw [pow_zero, Nat.cast_zero, zero_mul]; omega
      | succ n ih =>
        rw [pow_succ, Numerical.degree_mul πX hdim, ih, Nat.cast_succ, add_mul, one_mul]
    have hdiv : Numerical.degree (L ^ (2 * dA) / A ^ dL) + Numerical.degree (A ^ dL) =
        Numerical.degree (L ^ (2 * dA)) := by
      rw [← Numerical.degree_mul πX hdim, div_mul_cancel]
    rw [hmul_pow L (2 * dA)] at hdiv
    rw [hmul_pow A dL] at hdiv ⊢
    have h1 : (dA : ℤ) = Numerical.degree A := Int.toNat_of_nonneg hdA.le
    have h2 : (dL : ℤ) = Numerical.degree L := Int.toNat_of_nonneg hdeg.le
    rw [Nat.cast_mul, Nat.cast_ofNat, h1, h2] at hdiv
    rw [h2]
    linarith
  have hqeff : QEff (L ^ (2 * dA) / A ^ dL) :=
    Numerical.qEff_of_numerical (hA_va.pow hdL_pos) _ (hnum_eq _ _ hdeg_eq)
  have hbig_AdL : Big (A ^ dL) := (hA_va.pow hdL_pos).isAmple.big
  have hbig_pow : Big (L ^ (2 * dA)) := by
    have := hbig_AdL.mul_qEff hqeff
    rwa [mul_div_cancel] at this
  exact hbig_pow.of_pow (by omega)

/-- The projective line over `Kbar = qbar`. -/
abbrev P1K : Scheme.{0} := ProjectiveLine (Sp Kbar)

/-- Structural projection `ℙ¹_{Kbar} ⟶ Sp Kbar`. -/
abbrev π1K : P1K ⟶ Sp Kbar := ProjectiveLine.π (Sp Kbar)

/-- Relative `𝒪(1)` on `ℙ¹_{Kbar}`. -/
abbrev O1_P1K : P1K.Line := PSpace.relO1 (Sp Kbar) (Fin 2)

/-- Base-change morphism `ℙ¹_{Kbar} ⟶ ℙ¹_ℚ`. -/
abbrev p1KToQ : P1K ⟶ P1Q := ProjectiveLine.map (Sp.map (algebraMap ℚ Kbar))

/-- Point of `ℙ¹_{Kbar}` indexed by `Option Kbar` (`none = ∞`, `some c = [1 : c]`). -/
def ptP1K : Option Kbar → P1K.pt Kbar
  | none => ProjectiveLine.mkPt 1 (Sp.pt (RingHom.id Kbar)) 0
  | some c => ProjectiveLine.mkPt 0 (Sp.pt (RingHom.id Kbar)) c

lemma ptP1K_support_inj : Function.Injective (fun a : Option Kbar => (ptP1K a).support) := by
  have hrat : ∀ a : Option Kbar, π1K.pt (ptP1K a) = Sp.pt (RingHom.id Kbar) := fun a => by
    cases a <;> exact ProjectiveLine.π_pt_mkPt _ _ _
  intro a b h
  have hpt := Scheme.pt.rational_ext π1K (hrat a) (hrat b) h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some c =>
      have h0 := (ProjectiveLine.mkPt_eq_iff (one_ne_zero : (1 : Fin 2) ≠ 0) _ _ _ _).mp hpt
      simp at h0
  | some a =>
    cases b with
    | none =>
      have h0 := (ProjectiveLine.mkPt_eq_iff (zero_ne_one : (0 : Fin 2) ≠ 1) _ _ _ _).mp hpt
      simp at h0
    | some c =>
      exact congrArg some ((ProjectiveLine.mkPt_inj 0 _ _ _ _).mp hpt).2

lemma ptP1K_none_support : (ptP1K none).support ∈ (ProjectiveLine.chart (Sp Kbar) 0 : Set P1K)ᶜ := by
  intro h0
  have := (ProjectiveLine.support_mkPt_iff (one_ne_zero : (1 : Fin 2) ≠ 0)
    (Sp.pt (RingHom.id Kbar)) (0 : Kbar)).mp h0
  exact not_isUnit_zero this

lemma ptP1K_some_support (c : Kbar) :
    (ptP1K (some c)).support ∈ ProjectiveLine.chart (Sp Kbar) 0 :=
  ProjectiveLine.support_mkPt 0 (Sp.pt (RingHom.id Kbar)) c

lemma ptP1K_support_isClosed (a : Option Kbar) : IsClosed ({(ptP1K a).support} : Set P1K) := by
  have hcomp : (ptP1K a).hom ≫ π1K = 𝟙 (Sp Kbar) := by
    have h : π1K.pt (ptP1K a) = Sp.pt (RingHom.id Kbar) := by
      cases a with
      | none => exact ProjectiveLine.π_pt_mkPt 1 _ _
      | some c => exact ProjectiveLine.π_pt_mkPt 0 _ _
    simpa only [Scheme.pt.hom_pt, Sp.hom_pt, Sp.map_id] using congrArg Scheme.pt.hom h
  have : IsProper ((ptP1K a).hom ≫ π1K) := by rw [hcomp]; infer_instance
  have : IsProper (ptP1K a).hom := IsProper.of_comp (ptP1K a).hom π1K
  have hcl : IsClosed (Set.range (ptP1K a).hom) := by
    rw [← Set.image_univ]; exact (ptP1K a).hom.isClosedMap _ isClosed_univ
  have heq : Set.range (ptP1K a).hom = {(ptP1K a).support} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      have hz : z = IsLocalRing.closedPoint Kbar := Subsingleton.elim _ _
      rw [hz]; rfl
    · rintro rfl
      exact ⟨IsLocalRing.closedPoint Kbar, rfl⟩
  rwa [heq] at hcl

section BcK

variable {k l : ℕ} {S : Set (ℕ × ℕ)} (E : ExtractedCurve k l S)

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

lemma isPullback_bcK :
    IsPullback (bcKProj E.c₀) (bcKπ E.c₀) E.c₀ (Sp.map (algebraMap ℚ Kbar)) :=
  IsPullback.of_hasPullback E.c₀ (Sp.map (algebraMap ℚ Kbar))

instance isIntegral_bcK : IsIntegral (bcK E.c₀) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (isPullback_bcK E)

instance isProjective_bcK : IsProjective (bcKπ E.c₀) :=
  MorphismProperty.of_isPullback (isPullback_bcK E) inferInstance

instance smoothOfRelativeDimension_bcK : SmoothOfRelativeDimension 1 (bcKπ E.c₀) :=
  MorphismProperty.of_isPullback (isPullback_bcK E) inferInstance

instance isDominant_bcKProj : IsDominant (bcKProj E.c₀) := by
  have : Surjective (bcKProj E.c₀) :=
    MorphismProperty.of_isPullback (isPullback_bcK E).flip inferInstance
  exact ⟨(bcKProj E.c₀).surjective.denseRange⟩

lemma dim_bcK : topologicalKrullDim (bcK E.c₀) = 1 := by
  obtain ⟨_, hr⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp (smoothOfRelativeDimension_bcK E)
  simpa using (show Numerical.Pure (bcKπ E.c₀) 1 from hr).dim

/-- Base change of `E.x_f : E.C₀ ⟶ P1Q` to `Kbar`. -/
def xK : bcK E.c₀ ⟶ P1K :=
  prod.lift (bcKπ E.c₀) (bcKProj E.c₀ ≫ E.x_f ≫ prod.snd)

/-- Base change of `E.y_f : E.C₀ ⟶ P1Q` to `Kbar`. -/
def yK : bcK E.c₀ ⟶ P1K :=
  prod.lift (bcKπ E.c₀) (bcKProj E.c₀ ≫ E.y_f ≫ prod.snd)

@[reassoc (attr := simp)] lemma xK_π1K : xK E ≫ π1K = bcKπ E.c₀ :=
  prod.lift_fst _ _

@[reassoc (attr := simp)] lemma yK_π1K : yK E ≫ π1K = bcKπ E.c₀ :=
  prod.lift_fst _ _

@[reassoc (attr := simp)] lemma xK_snd : xK E ≫ prod.snd = bcKProj E.c₀ ≫ E.x_f ≫ prod.snd :=
  prod.lift_snd _ _

@[reassoc (attr := simp)] lemma yK_snd : yK E ≫ prod.snd = bcKProj E.c₀ ≫ E.y_f ≫ prod.snd :=
  prod.lift_snd _ _

@[reassoc] lemma xK_p1KToQ : xK E ≫ p1KToQ = bcKProj E.c₀ ≫ E.x_f := by
  apply ProjectiveLine.hom_ext
  · rw [Category.assoc, ProjectiveLine.map_π, xK_π1K_assoc, Category.assoc, E.x_f_π1]
    exact (isPullback_bcK E).w.symm
  · rw [Category.assoc, ProjectiveLine.map_snd, xK_snd, Category.assoc]

@[reassoc] lemma yK_p1KToQ : yK E ≫ p1KToQ = bcKProj E.c₀ ≫ E.y_f := by
  apply ProjectiveLine.hom_ext
  · rw [Category.assoc, ProjectiveLine.map_π, yK_π1K_assoc, Category.assoc, E.y_f_π1]
    exact (isPullback_bcK E).w.symm
  · rw [Category.assoc, ProjectiveLine.map_snd, yK_snd, Category.assoc]

/-- The rational function `x = X₁/X₀ ∈ E.C₀.Fn` over `ℚ`. -/
def xFnQ : E.C₀.Fn :=
  E.C₀.atGen (E.x_f.rawMap (PSpace.relX (Sp ℚ) 1)) /
  E.C₀.atGen (E.x_f.rawMap (PSpace.relX (Sp ℚ) 0))

/-- The rational function `y = Y₁/Y₀ ∈ E.C₀.Fn` over `ℚ`. -/
def yFnQ : E.C₀.Fn :=
  E.C₀.atGen (E.y_f.rawMap (PSpace.relX (Sp ℚ) 1)) /
  E.C₀.atGen (E.y_f.rawMap (PSpace.relX (Sp ℚ) 0))

/-- The rational function `x ∈ (bcK E.c₀).Fn` over `Kbar`. -/
def xFnK : (bcK E.c₀).Fn :=
  (bcKProj E.c₀).mapFn (xFnQ E)

/-- The rational function `y ∈ (bcK E.c₀).Fn` over `Kbar`. -/
def yFnK : (bcK E.c₀).Fn :=
  (bcKProj E.c₀).mapFn (yFnQ E)

lemma xK_rawMap_relX (i : Fin 2) :
    (xK E).rawMap (PSpace.relX (Sp Kbar) i) =
      (bcKProj E.c₀).rawMap (E.x_f.rawMap (PSpace.relX (Sp ℚ) i)) := by
  unfold PSpace.relX
  rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, xK_snd,
    Scheme.Hom.comp_rawMap, Scheme.Hom.comp_rawMap, RingHom.comp_apply, RingHom.comp_apply]

lemma yK_rawMap_relX (i : Fin 2) :
    (yK E).rawMap (PSpace.relX (Sp Kbar) i) =
      (bcKProj E.c₀).rawMap (E.y_f.rawMap (PSpace.relX (Sp ℚ) i)) := by
  unfold PSpace.relX
  rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, yK_snd,
    Scheme.Hom.comp_rawMap, Scheme.Hom.comp_rawMap, RingHom.comp_apply, RingHom.comp_apply]

lemma xFnK_eq_div :
    xFnK E =
      (bcK E.c₀).atGen ((xK E).rawMap (PSpace.relX (Sp Kbar) 1)) /
      (bcK E.c₀).atGen ((xK E).rawMap (PSpace.relX (Sp Kbar) 0)) := by
  unfold xFnK xFnQ
  rw [map_div₀, ← (bcKProj E.c₀).atGen_rawMap, ← (bcKProj E.c₀).atGen_rawMap,
    xK_rawMap_relX, xK_rawMap_relX]

lemma yFnK_eq_div :
    yFnK E =
      (bcK E.c₀).atGen ((yK E).rawMap (PSpace.relX (Sp Kbar) 1)) /
      (bcK E.c₀).atGen ((yK E).rawMap (PSpace.relX (Sp Kbar) 0)) := by
  unfold yFnK yFnQ
  rw [map_div₀, ← (bcKProj E.c₀).atGen_rawMap, ← (bcKProj E.c₀).atGen_rawMap,
    yK_rawMap_relX, yK_rawMap_relX]

lemma degree_logCanonical_bcK_le_zero (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    Numerical.degree (logCanonical (bcKπ E.c₀) (bcKProj E.c₀ ⁻¹' curveBoundary E)) ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hbigK : Big (logCanonical (bcKπ E.c₀) (bcKProj E.c₀ ⁻¹' curveBoundary E)) :=
    big_of_degree_pos (bcKπ E.c₀) hlt
  have : Smooth E.c₀ := SmoothOfRelativeDimension.smooth 1 E.c₀
  have hD_nc : NC E.c₀ (curveBoundary E) :=
    (Lang.curve_snc E.c₀ (curveBoundary_isClosed E hk hl hS)
      (curveBoundary_ne_univ E hk hl hS)).nc
  have hiso := canonicalSpec.logCanonical_baseChange (isPullback_bcK E) hD_nc (constRdim E.c₀)
  have hbig_pull : Big ((bcKProj E.c₀).lineMap (logCanonical E.c₀ (curveBoundary E))) :=
    hbigK.of_isomorphic hiso
  have hbigQ : Big (logCanonical E.c₀ (curveBoundary E)) :=
    (big_baseChange_iff (logCanonical E.c₀ (curveBoundary E)) (isPullback_bcK E)).mp hbig_pull
  exact not_big_logCanonical E hk hl hS hbigQ

/-! ### Section 4: `IsCurve`, `Place ≃ closedPoints`, Hurwitz, genus zero, and `|D_bar| ≤ 2` -/

/-- The affine chart `Spec ℚ[X][Y] ↪ ℙ¹_ℚ × ℙ¹_ℚ` covering `chart 0 × chart 0`. -/
def chart00 : Sp (Polynomial (Polynomial ℚ)) ⟶ P1ProdQ :=
  ProjectiveLine.ofPoly (Polynomial ℚ) 0 ≫ ProjectiveLine.map (ProjectiveLine.ofPoly ℚ 0)

instance : IsOpenImmersion chart00 := by
  unfold chart00
  have : IsOpenImmersion (ProjectiveLine.map (ProjectiveLine.ofPoly ℚ 0)) :=
    MorphismProperty.of_isPullback (ProjectiveLine.isPullback_map (ProjectiveLine.ofPoly ℚ 0)).flip
      inferInstance
  infer_instance

lemma isAffineOpen_chart00 : IsAffineOpen chart00.opensRange :=
  isAffineOpen_opensRange chart00

lemma chart00_p1 :
    chart00 ≫ p1 = Sp.map Polynomial.C ≫ ProjectiveLine.ofPoly ℚ 0 := by
  unfold chart00 p1
  rw [Category.assoc, ProjectiveLine.map_π, ProjectiveLine.ofPoly_π_assoc]

lemma chart00_p2 :
    chart00 ≫ p2 = Sp.map (Polynomial.mapRingHom Polynomial.C) ≫ ProjectiveLine.ofPoly ℚ 0 := by
  unfold chart00 p2
  rw [Category.assoc, ← ProjectiveLine.map_comp, ProjectiveLine.ofPoly_π,
    ProjectiveLine.ofPoly_map]

lemma ptOfInts_mem_chart00 (a b : ℤ) :
    (ptOfInts a b).support ∈ chart00.opensRange := by
  let evA : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom (a : ℚ)
  let evAB : Polynomial (Polynomial ℚ) →+* ℚ := Polynomial.eval₂RingHom evA (b : ℚ)
  have hpt : chart00.pt (Sp.pt evAB) = ptOfInts a b := by
    apply Scheme.pt.ext
    change Sp.map evAB ≫ chart00 = (ptOfInts a b).hom
    unfold chart00 ptOfInts pt1
    rw [← Category.assoc, ProjectiveLine.map_comp_ofPoly, ProjectiveLine.mk_map,
      ProjectiveLine.map_comp_ofPoly]
    have hc1 : evAB.comp Polynomial.C = evA := by
      refine Polynomial.ringHom_ext (fun q => ?_) ?_ <;> simp [evAB, evA]
    have hc2 : evA.comp Polynomial.C = RingHom.id ℚ := by
      ext q; exact Polynomial.eval_C
    have hx1 : evA Polynomial.X = (a : ℚ) := Polynomial.eval_X
    have hx2 : evAB Polynomial.X = (b : ℚ) := Polynomial.eval₂_X evA (b : ℚ)
    simp only [hc1, hc2, hx1, hx2, ProjectiveLine.hom_mkPt, Sp.hom_pt]
  rw [← hpt, Scheme.pt.support_pt]
  exact Set.mem_range_self _

/-- Birationality of `ν : C₀ ⟶ C`: `ν.mapFn` is a ring isomorphism `E.C.Fn ≃+* E.C₀.Fn`. -/
lemma bijective_ν_mapFn : Function.Bijective E.ν.mapFn := by
  refine ⟨E.ν.mapFn.injective, ?_⟩
  obtain ⟨U, iU, hiU_open, hiU_dom, hiUν_open, hiUν_dom⟩ := E.ν_birat
  have : IsOpenImmersion iU := hiU_open
  have : IsDominant iU := hiU_dom
  have : IsOpenImmersion (iU ≫ E.ν) := hiUν_open
  have : IsDominant (iU ≫ E.ν) := hiUν_dom
  have : Nonempty U := iU.denseRange.nonempty
  have : IsIntegral U := isIntegral_of_isOpenImmersion iU
  have hbij_open : ∀ {Y Z : Scheme.{0}} [IsIntegral Y] [IsIntegral Z]
      (j : Y ⟶ Z) [IsOpenImmersion j] [IsDominant j], Function.Bijective j.mapFn := by
    intro Y Z _ _ j _ _
    have hgen : j (genericPoint Y) = genericPoint Z := j.genericPoint_map
    have hst : Function.Bijective (j.mapOs (genericPoint Y)) :=
      ConcreteCategory.bijective_of_isIso (j.stalkMap (genericPoint Y))
    refine ⟨j.mapFn.injective, fun b => ?_⟩
    obtain ⟨c, hc⟩ := hst.2 b
    refine ⟨Z.toFn (j (genericPoint Y)) c, ?_⟩
    rw [j.mapFn_toFn (genericPoint Y) c, Y.toFn_genericPoint, hc]
  have h1 : Function.Bijective iU.mapFn := hbij_open iU
  have h2 : Function.Bijective (iU ≫ E.ν).mapFn := hbij_open (iU ≫ E.ν)
  intro z
  obtain ⟨u, hu⟩ := h2.2 (iU.mapFn z)
  rw [Scheme.Hom.mapFn_comp] at hu
  exact ⟨u, h1.1 hu⟩

/-- Coordinate evaluation: `xFnQ E` and `yFnQ E` are the images of `C X` and `X` from `ℚ[X][Y]`
and generate `E.C₀.Fn` over `ℚ`, while satisfying a nonzero polynomial relation over `ℚ`. -/
lemma fnQ_generated_and_rel (_hk : 2 ≤ k) (_hl : 2 ≤ l)
    (_hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    letI : Algebra ℚ E.C₀.Fn := E.c₀.spFn.toAlgebra
    IntermediateField.adjoin ℚ ({xFnQ E, yFnQ E} : Set E.C₀.Fn) = ⊤ ∧
    ∃ P : Polynomial (Polynomial ℚ), P ≠ 0 ∧
      Polynomial.aeval (yFnQ E) (P.map (Polynomial.aeval (xFnQ E)).toRingHom) = 0 := by
  let : Algebra ℚ E.C₀.Fn := E.c₀.spFn.toAlgebra
  have : IsDominant E.ν := E.ν_birat.isDominant
  let U : P1ProdQ.Opens := chart00.opensRange
  have hU_aff : IsAffineOpen U := isAffineOpen_chart00
  let V : E.C.Opens := E.ιC ⁻¹ᵁ U
  have hV_aff : IsAffineOpen V := hU_aff.preimage E.ιC
  have hV_ne : (V : Set E.C).Nonempty := by
    obtain ⟨p, hp⟩ := E.hS₃_inf.nonempty
    refine ⟨E.ν (E.lift p hp).support, ?_⟩
    change (E.ν ≫ E.ιC) (E.lift p hp).support ∈ U
    rw [← Scheme.pt.support_pt, E.lift_spec p hp]
    exact ptOfInts_mem_chart00 _ _
  have : Nonempty V := hV_ne.to_subtype
  let : Algebra Γ(E.C, V) E.C.Fn := (algebraMap Γ(E.C, V) E.C.functionField).toAlgebra
  have : IsFractionRing Γ(E.C, V) E.C.Fn :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen E.C V hV_aff
  have hsurj : Function.Surjective (E.ιC.app U).hom := E.ιC.app_surjective U hU_aff
  -- Ring isomorphism `ℚ[X][Y] ≃+* Γ(P1ProdQ, U)` via `chart00`.
  let eU : Polynomial (Polynomial ℚ) ≃+* Γ(P1ProdQ, U) :=
    (Sp.global.trans (Scheme.Γ.mapIso chart00.isoOpensRange.symm.op).commRingCatIsoToRingEquiv).trans
      U.topIso.commRingCatIsoToRingEquiv
  let φ : Polynomial (Polynomial ℚ) →+* Γ(E.C, V) := (E.ιC.app U).hom.comp eU.toRingHom
  have hφ_surj : Function.Surjective φ := hsurj.comp eU.surjective
  let ψ : Γ(E.C, V) →+* E.C₀.Fn :=
    E.ν.mapFn.comp (algebraMap Γ(E.C, V) E.C.Fn)
  have hψ_inj : Function.Injective ψ :=
    E.ν.mapFn.injective.comp (IsFractionRing.injective Γ(E.C, V) E.C.Fn)
  have hgenV : genericPoint E.C ∈ V :=
    ((genericPoint_spec E.C).specializes (y := hV_ne.some) trivial).mem_open V.isOpen hV_ne.some_mem
  -- Characterize `eU` via `chart00.appLE U ⊤`:
  have h_leU : (⊤ : (Sp (Polynomial (Polynomial ℚ))).Opens) ≤ chart00 ⁻¹ᵁ U :=
    fun x _ => Set.mem_range_self x
  have heU_iff : ∀ (p : Polynomial (Polynomial ℚ)) (s : Γ(P1ProdQ, U)),
      eU p = s ↔ (chart00.appLE U ⊤ h_leU).hom s = Sp.global p := by
    intro p s
    have hinv : eU.symm s = Sp.global.symm ((chart00.appLE U ⊤ h_leU).hom s) := by
      have hfac : chart00.isoOpensRange.hom ≫ U.ι = chart00 :=
        Scheme.Hom.isoOpensRange_hom_ι chart00
      have happ : (chart00.appLE U ⊤ h_leU).hom s =
          (chart00.isoOpensRange.hom.appTop).hom (U.topIso.inv.hom s) := by
        have hcomp : U.topIso.inv ≫ chart00.isoOpensRange.hom.appTop =
            chart00.appLE U ⊤ h_leU := by
          have h1 := Scheme.Hom.appLE_comp_appLE chart00.isoOpensRange.hom U.ι U ⊤ ⊤
            (by simp) (by simp)
          have hU_inv : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
            simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
            exact congrArg _ (Subsingleton.elim _ _)
          have htop : chart00.isoOpensRange.hom.appLE ⊤ ⊤ (by simp) =
              chart00.isoOpensRange.hom.appTop :=
            Scheme.Hom.appLE_eq_app chart00.isoOpensRange.hom
          rw [← hU_inv, ← htop, h1]
          have hcongr : ∀ {f g : Sp (Polynomial (Polynomial ℚ)) ⟶ P1ProdQ} (h : f = g) hf hg,
              f.appLE U ⊤ hf = g.appLE U ⊤ hg := by rintro f _ rfl _ _; rfl
          exact hcongr hfac _ _
        exact (ConcreteCategory.congr_hom hcomp s).symm
      rw [happ]
      rfl
    constructor
    · intro h
      have h' := congrArg eU.symm h
      rw [eU.symm_apply_apply, hinv] at h'
      exact Sp.global.symm_apply_eq.mp h'.symm
    · intro h
      apply eU.symm.injective
      rw [eU.symm_apply_apply, hinv, h, Sp.global.symm_apply_apply]
  -- Compute `ψ (φ (C (C q))) = E.c₀.spFn q`, `ψ (φ (C X)) = xFnQ E`, `ψ (φ X) = yFnQ E`.
  have hgenU : E.ιC (genericPoint E.C) ∈ U := hgenV
  obtain ⟨z0, hz0⟩ : ∃ z0 : Sp (Polynomial (Polynomial ℚ)), chart00 z0 = E.ιC (genericPoint E.C) := hgenU
  have hφ_C : ∀ q : ℚ, ψ (φ (Polynomial.C (Polynomial.C q))) = E.c₀.spFn q := by
    intro q
    have hcomp : chart00 ≫ π = Sp.map (Polynomial.C.comp Polynomial.C) := by
      unfold π
      rw [← Category.assoc, chart00_p1, Category.assoc, ProjectiveLine.ofPoly_π, ← Sp.map_comp]
    have hle_π : U ≤ π ⁻¹ᵁ ⊤ := fun _ _ => trivial
    have h1 : eU (Polynomial.C (Polynomial.C q)) = (π.appLE ⊤ U hle_π).hom (Sp.global q) := by
      rw [heU_iff]
      have hc : (π.appLE ⊤ U hle_π ≫ chart00.appLE U ⊤ h_leU) =
          (chart00 ≫ π).appLE ⊤ ⊤ (fun _ _ => trivial) :=
        Scheme.Hom.appLE_comp_appLE chart00 π ⊤ U ⊤ hle_π h_leU
      change (π.appLE ⊤ U hle_π ≫ chart00.appLE U ⊤ h_leU).hom (Sp.global q) = _
      rw [hc, hcomp]
      exact Sp.appTop_map_global (Polynomial.C.comp Polynomial.C) q
    change E.ν.mapFn (E.C.germOs V (genericPoint E.C) hgenV
      ((E.ιC.app U).hom (eU (Polynomial.C (Polynomial.C q))))) = _
    rw [h1, ← E.c₀_eq, Scheme.Hom.spFn_comp]
    congr 1
    have hcg := RingHom.congr_fun
      (Scheme.Hom.comp_germOs_appLE (E.ιC ≫ π) (by intro _ _; trivial : V ≤ (E.ιC ≫ π) ⁻¹ᵁ ⊤)
        (x := genericPoint E.C) hgenV) (Sp.global q)
    have happ_eq : ((E.ιC ≫ π).appLE ⊤ V (by intro _ _; trivial)).hom (Sp.global q) =
        (E.ιC.app U).hom ((π.appLE ⊤ U hle_π).hom (Sp.global q)) := by
      have hc := Scheme.Hom.appLE_comp_appLE E.ιC π ⊤ U V hle_π (le_refl V)
      have hι : E.ιC.appLE U V (le_refl V) = E.ιC.app U :=
        Scheme.Hom.appLE_eq_app E.ιC
      rw [hι] at hc
      exact (ConcreteCategory.congr_hom hc (Sp.global q)).symm
    rw [← happ_eq]
    have hcg' : E.C.germOs V (genericPoint E.C) hgenV
        (((E.ιC ≫ π).appLE ⊤ V (by intro _ _; trivial)).hom (Sp.global q)) =
        (E.ιC ≫ π).mapOs (genericPoint E.C) ((Sp ℚ).germOs ⊤ ((E.ιC ≫ π) (genericPoint E.C)) trivial (Sp.global q)) :=
      hcg.symm
    rw [hcg', ← Sp.raw_eq_germ, ← Scheme.Hom.rawMap_apply, ← Scheme.Hom.spCoord_def]
    rfl
  -- Helper: evaluate `ratio 0` on `P1Q` as `relX 1 / relX 0` at generic point
  have hrelX0_ne_x : E.C₀.atGen (E.x_f.rawMap (PSpace.relX (Sp ℚ) 0)) ≠ 0 := by
    have hmem0 : E.x_f (genericPoint E.C₀) ∈ ProjectiveLine.chart (Sp ℚ) 0 := by
      have : E.x_f (genericPoint E.C₀) = p1 (E.ιC (genericPoint E.C)) := by
        unfold ExtractedCurve.x_f
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, E.ν.genericPoint_map]
      rw [this, ← hz0, ← Scheme.Hom.comp_apply, chart00_p1, Scheme.Hom.comp_apply]
      exact (ProjectiveLine.lands_ofPoly ℚ 0).mem _
    exact (PSpace.isUnit_relX (Sp ℚ) 0 (E.x_f (genericPoint E.C₀)) |>.mpr hmem0).map
      (E.x_f.mapOs (genericPoint E.C₀)) |>.ne_zero
  have hrelX0_ne_y : E.C₀.atGen (E.y_f.rawMap (PSpace.relX (Sp ℚ) 0)) ≠ 0 := by
    have hmem0 : E.y_f (genericPoint E.C₀) ∈ ProjectiveLine.chart (Sp ℚ) 0 := by
      have : E.y_f (genericPoint E.C₀) = p2 (E.ιC (genericPoint E.C)) := by
        unfold ExtractedCurve.y_f
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, E.ν.genericPoint_map]
      rw [this, ← hz0, ← Scheme.Hom.comp_apply, chart00_p2, Scheme.Hom.comp_apply]
      exact (ProjectiveLine.lands_ofPoly ℚ 0).mem _
    exact (PSpace.isUnit_relX (Sp ℚ) 0 (E.y_f (genericPoint E.C₀)) |>.mpr hmem0).map
      (E.y_f.mapOs (genericPoint E.C₀)) |>.ne_zero
  have hφ_X : ψ (φ (Polynomial.C Polynomial.X)) = xFnQ E := by
    have hlands : ProjectiveLine.Lands (chart00 ≫ p1) 0 := by
      rw [chart00_p1]; exact (ProjectiveLine.lands_ofPoly ℚ 0).comp _
    have hU_p1 : U ≤ p1 ⁻¹ᵁ ProjectiveLine.chart (Sp ℚ) 0 := by
      rintro _ ⟨w, rfl⟩
      exact hlands.mem w
    have heU_X : eU (Polynomial.C Polynomial.X) =
        (p1.appLE (ProjectiveLine.chart (Sp ℚ) 0) U hU_p1).hom (ProjectiveLine.ratio (Sp ℚ) 0) := by
      rw [heU_iff]
      have hc : (p1.appLE (ProjectiveLine.chart (Sp ℚ) 0) U hU_p1 ≫ chart00.appLE U ⊤ h_leU) =
          (chart00 ≫ p1).appLE (ProjectiveLine.chart (Sp ℚ) 0) ⊤ hlands :=
        Scheme.Hom.appLE_comp_appLE chart00 p1 _ U ⊤ hU_p1 h_leU
      change (p1.appLE (ProjectiveLine.chart (Sp ℚ) 0) U hU_p1 ≫ chart00.appLE U ⊤ h_leU).hom _ = _
      rw [hc]
      change hlands.coord = _
      have h1 := ProjectiveLine.coord_congr chart00_p1 hlands
        ((ProjectiveLine.lands_ofPoly ℚ 0).comp (Sp.map Polynomial.C))
      rw [h1, ProjectiveLine.coord_comp (h := ProjectiveLine.lands_ofPoly ℚ 0),
        ProjectiveLine.coord_ofPoly, Sp.appTop_map_global]
    have h1 : (E.C₀.atGen (E.x_f.rawMap (PSpace.relX (Sp ℚ) 0))) *
        ψ (φ (Polynomial.C Polynomial.X)) =
        E.C₀.atGen (E.x_f.rawMap (PSpace.relX (Sp ℚ) 1)) := by
      have hgen_x : E.x_f (genericPoint E.C₀) ∈ ProjectiveLine.chart (Sp ℚ) 0 := by
        have : E.x_f (genericPoint E.C₀) = p1 (E.ιC (genericPoint E.C)) := by
          unfold ExtractedCurve.x_f
          rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, E.ν.genericPoint_map]
        rw [this, ← hz0, ← Scheme.Hom.comp_apply, chart00_p1, Scheme.Hom.comp_apply]
        exact (ProjectiveLine.lands_ofPoly ℚ 0).mem _
      have hrat : PSpace.relX (Sp ℚ) (0 : Fin 2) (E.x_f (genericPoint E.C₀)) *
          P1Q.germOs (ProjectiveLine.chart (Sp ℚ) 0) (E.x_f (genericPoint E.C₀)) hgen_x
            (ProjectiveLine.ratio (Sp ℚ) 0) =
          PSpace.relX (Sp ℚ) (1 : Fin 2) (E.x_f (genericPoint E.C₀)) :=
        PSpace.relX_mul_relRatio (Sp ℚ) (0 : Fin 2) (1 : Fin 2)
          (E.x_f (genericPoint E.C₀)) hgen_x
      have hmap := congrArg (E.x_f.mapOs (genericPoint E.C₀)) hrat
      rw [map_mul] at hmap
      refine (congrArg _ ?_).trans hmap
      have hV_p1 : V ≤ (E.ιC ≫ p1) ⁻¹ᵁ ProjectiveLine.chart (Sp ℚ) 0 := by
        intro w hw; exact hU_p1 hw
      have hgenV_ν : E.ν (genericPoint E.C₀) ∈ V := by
        rw [E.ν.genericPoint_map]; exact hgenV
      have hcg := RingHom.congr_fun
        (Scheme.Hom.comp_germOs_appLE (E.ιC ≫ p1) hV_p1 (x := E.ν (genericPoint E.C₀)) hgenV_ν)
        (ProjectiveLine.ratio (Sp ℚ) 0)
      have happ_eq : ((E.ιC ≫ p1).appLE (ProjectiveLine.chart (Sp ℚ) 0) V hV_p1).hom
          (ProjectiveLine.ratio (Sp ℚ) 0) =
          (E.ιC.app U).hom ((p1.appLE (ProjectiveLine.chart (Sp ℚ) 0) U hU_p1).hom
            (ProjectiveLine.ratio (Sp ℚ) 0)) := by
        have hc := Scheme.Hom.appLE_comp_appLE E.ιC p1 _ U V hU_p1 (le_refl V)
        have hι : E.ιC.appLE U V (le_refl V) = E.ιC.app U :=
          Scheme.Hom.appLE_eq_app E.ιC
        rw [hι] at hc
        exact (ConcreteCategory.congr_hom hc _).symm
      have hC_eq : E.C.germOs V (E.ν (genericPoint E.C₀)) hgenV_ν
          ((E.ιC.app U).hom (eU (Polynomial.C Polynomial.X))) =
          (E.ιC ≫ p1).mapOs (E.ν (genericPoint E.C₀))
            (P1Q.germOs (ProjectiveLine.chart (Sp ℚ) 0) (E.x_f (genericPoint E.C₀))
              hgen_x (ProjectiveLine.ratio (Sp ℚ) 0)) := by
        rw [heU_X, ← happ_eq]
        exact hcg.symm
      have htoFn_germ : E.C.toFn (E.ν (genericPoint E.C₀))
          (E.C.germOs V (E.ν (genericPoint E.C₀)) hgenV_ν ((E.ιC.app U).hom (eU (Polynomial.C Polynomial.X)))) =
          (E.C.germToFunctionField V).hom ((E.ιC.app U).hom (eU (Polynomial.C Polynomial.X))) :=
        E.C.algebraMap_germ_eq_germToFunctionField hgenV_ν _
      change E.ν.mapFn ((E.C.germToFunctionField V).hom
        ((E.ιC.app U).hom (eU (Polynomial.C Polynomial.X)))) = _
      rw [← htoFn_germ, hC_eq, E.ν.mapFn_toFn (genericPoint E.C₀), E.C₀.toFn_genericPoint]
      have hcomp_os : E.x_f.mapOs (genericPoint E.C₀) =
          (E.ν.mapOs (genericPoint E.C₀)).comp ((E.ιC ≫ p1).mapOs (E.ν (genericPoint E.C₀))) :=
        Scheme.Hom.comp_mapOs E.ν (E.ιC ≫ p1) (genericPoint E.C₀)
      rw [hcomp_os]; rfl
    exact eq_div_of_mul_eq hrelX0_ne_x (by rw [mul_comm]; exact h1)
  have hφ_Y : ψ (φ Polynomial.X) = yFnQ E := by
    have hlands : ProjectiveLine.Lands (chart00 ≫ p2) 0 := by
      rw [chart00_p2]; exact (ProjectiveLine.lands_ofPoly ℚ 0).comp _
    have hU_p2 : U ≤ p2 ⁻¹ᵁ ProjectiveLine.chart (Sp ℚ) 0 := by
      rintro _ ⟨w, rfl⟩
      exact hlands.mem w
    have heU_Y : eU Polynomial.X =
        (p2.appLE (ProjectiveLine.chart (Sp ℚ) 0) U hU_p2).hom (ProjectiveLine.ratio (Sp ℚ) 0) := by
      rw [heU_iff]
      have hc : (p2.appLE (ProjectiveLine.chart (Sp ℚ) 0) U hU_p2 ≫ chart00.appLE U ⊤ h_leU) =
          (chart00 ≫ p2).appLE (ProjectiveLine.chart (Sp ℚ) 0) ⊤ hlands :=
        Scheme.Hom.appLE_comp_appLE chart00 p2 _ U ⊤ hU_p2 h_leU
      change (p2.appLE (ProjectiveLine.chart (Sp ℚ) 0) U hU_p2 ≫ chart00.appLE U ⊤ h_leU).hom _ = _
      rw [hc]
      change hlands.coord = _
      have h1 := ProjectiveLine.coord_congr chart00_p2 hlands
        ((ProjectiveLine.lands_ofPoly ℚ 0).comp (Sp.map (Polynomial.mapRingHom Polynomial.C)))
      rw [h1, ProjectiveLine.coord_comp (h := ProjectiveLine.lands_ofPoly ℚ 0),
        ProjectiveLine.coord_ofPoly, Sp.appTop_map_global,
        Polynomial.coe_mapRingHom, Polynomial.map_X]
    have h1 : (E.C₀.atGen (E.y_f.rawMap (PSpace.relX (Sp ℚ) 0))) *
        ψ (φ Polynomial.X) =
        E.C₀.atGen (E.y_f.rawMap (PSpace.relX (Sp ℚ) 1)) := by
      have hgen_y : E.y_f (genericPoint E.C₀) ∈ ProjectiveLine.chart (Sp ℚ) 0 := by
        have : E.y_f (genericPoint E.C₀) = p2 (E.ιC (genericPoint E.C)) := by
          unfold ExtractedCurve.y_f
          rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, E.ν.genericPoint_map]
        rw [this, ← hz0, ← Scheme.Hom.comp_apply, chart00_p2, Scheme.Hom.comp_apply]
        exact (ProjectiveLine.lands_ofPoly ℚ 0).mem _
      have hrat : PSpace.relX (Sp ℚ) (0 : Fin 2) (E.y_f (genericPoint E.C₀)) *
          P1Q.germOs (ProjectiveLine.chart (Sp ℚ) 0) (E.y_f (genericPoint E.C₀)) hgen_y
            (ProjectiveLine.ratio (Sp ℚ) 0) =
          PSpace.relX (Sp ℚ) (1 : Fin 2) (E.y_f (genericPoint E.C₀)) :=
        PSpace.relX_mul_relRatio (Sp ℚ) (0 : Fin 2) (1 : Fin 2)
          (E.y_f (genericPoint E.C₀)) hgen_y
      have hmap := congrArg (E.y_f.mapOs (genericPoint E.C₀)) hrat
      rw [map_mul] at hmap
      refine (congrArg _ ?_).trans hmap
      have hV_p2 : V ≤ (E.ιC ≫ p2) ⁻¹ᵁ ProjectiveLine.chart (Sp ℚ) 0 := by
        intro w hw; exact hU_p2 hw
      have hgenV_ν : E.ν (genericPoint E.C₀) ∈ V := by
        rw [E.ν.genericPoint_map]; exact hgenV
      have hcg := RingHom.congr_fun
        (Scheme.Hom.comp_germOs_appLE (E.ιC ≫ p2) hV_p2 (x := E.ν (genericPoint E.C₀)) hgenV_ν)
        (ProjectiveLine.ratio (Sp ℚ) 0)
      have happ_eq : ((E.ιC ≫ p2).appLE (ProjectiveLine.chart (Sp ℚ) 0) V hV_p2).hom
          (ProjectiveLine.ratio (Sp ℚ) 0) =
          (E.ιC.app U).hom ((p2.appLE (ProjectiveLine.chart (Sp ℚ) 0) U hU_p2).hom
            (ProjectiveLine.ratio (Sp ℚ) 0)) := by
        have hc := Scheme.Hom.appLE_comp_appLE E.ιC p2 _ U V hU_p2 (le_refl V)
        have hι : E.ιC.appLE U V (le_refl V) = E.ιC.app U :=
          Scheme.Hom.appLE_eq_app E.ιC
        rw [hι] at hc
        exact (ConcreteCategory.congr_hom hc _).symm
      have hC_eq : E.C.germOs V (E.ν (genericPoint E.C₀)) hgenV_ν
          ((E.ιC.app U).hom (eU Polynomial.X)) =
          (E.ιC ≫ p2).mapOs (E.ν (genericPoint E.C₀))
            (P1Q.germOs (ProjectiveLine.chart (Sp ℚ) 0) (E.y_f (genericPoint E.C₀))
              hgen_y (ProjectiveLine.ratio (Sp ℚ) 0)) := by
        rw [heU_Y, ← happ_eq]
        exact hcg.symm
      have htoFn_germ : E.C.toFn (E.ν (genericPoint E.C₀))
          (E.C.germOs V (E.ν (genericPoint E.C₀)) hgenV_ν ((E.ιC.app U).hom (eU Polynomial.X))) =
          (E.C.germToFunctionField V).hom ((E.ιC.app U).hom (eU Polynomial.X)) :=
        E.C.algebraMap_germ_eq_germToFunctionField hgenV_ν _
      change E.ν.mapFn ((E.C.germToFunctionField V).hom
        ((E.ιC.app U).hom (eU Polynomial.X))) = _
      rw [← htoFn_germ, hC_eq, E.ν.mapFn_toFn (genericPoint E.C₀), E.C₀.toFn_genericPoint]
      have hcomp_os : E.y_f.mapOs (genericPoint E.C₀) =
          (E.ν.mapOs (genericPoint E.C₀)).comp ((E.ιC ≫ p2).mapOs (E.ν (genericPoint E.C₀))) :=
        Scheme.Hom.comp_mapOs E.ν (E.ιC ≫ p2) (genericPoint E.C₀)
      rw [hcomp_os]; rfl
    exact eq_div_of_mul_eq hrelX0_ne_y (by rw [mul_comm]; exact h1)
  have hψφ_eval : ∀ P : Polynomial (Polynomial ℚ),
      ψ (φ P) = Polynomial.aeval (yFnQ E) (P.map (Polynomial.aeval (xFnQ E)).toRingHom) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, Polynomial.map_add, hp, hq]
    | monomial n p =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, hφ_Y]
      congr 1
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, ha, hb]
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
          map_mul, map_mul, map_pow, map_pow, hφ_C, hφ_X]
        simp
  constructor
  · rw [eq_top_iff]
    intro z _
    obtain ⟨w, rfl⟩ := (bijective_ν_mapFn E).2 z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(E.C, V)) w
    obtain ⟨pa, rfl⟩ := hφ_surj a
    obtain ⟨pb, rfl⟩ := hφ_surj b
    have hmem_poly : ∀ P : Polynomial (Polynomial ℚ),
        ψ (φ P) ∈ IntermediateField.adjoin ℚ ({xFnQ E, yFnQ E} : Set E.C₀.Fn) := by
      intro P
      rw [hψφ_eval P]
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        simpa only [Polynomial.map_add, map_add] using add_mem hp hq
      | monomial n p =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X]
        refine mul_mem ?_ (pow_mem (IntermediateField.subset_adjoin _ _ (by simp)) n)
        induction p using Polynomial.induction_on' with
        | add a b ha hb => simpa only [map_add] using add_mem ha hb
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
          exact mul_mem (IntermediateField.algebraMap_mem _ c)
            (pow_mem (IntermediateField.subset_adjoin _ _ (by simp)) m)
    change E.ν.mapFn (algebraMap Γ(E.C, V) E.C.Fn (φ pa) / algebraMap Γ(E.C, V) E.C.Fn (φ pb)) ∈ _
    rw [map_div₀]
    exact div_mem (hmem_poly pa) (hmem_poly pb)
  · -- `φ` cannot be injective because `dim E.C = 1 < 2 = dim P1ProdQ`.
    by_contra hnone
    push Not at hnone
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro P hP
      by_contra hne
      have h0 : ψ (φ P) = 0 := by rw [hP, map_zero]
      rw [hψφ_eval P] at h0
      exact hnone P hne h0
    -- If `φ` were bijective, `Γ(E.C, V) ≃+* ℚ[X][Y]` gives a chain of 3 prime ideals,
    -- contradicting `E.C_dim : topologicalKrullDim E.C = 1`.
    let eV : Polynomial (Polynomial ℚ) ≃+* Γ(E.C, V) :=
      RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    let ev0 : Polynomial (Polynomial ℚ) →+* Polynomial ℚ := Polynomial.evalRingHom 0
    let ev00 : Polynomial (Polynomial ℚ) →+* ℚ := (Polynomial.evalRingHom (0 : ℚ)).comp ev0
    have hp0 : (⊥ : Ideal (Polynomial (Polynomial ℚ))).IsPrime := Ideal.isPrime_bot
    have hp1 : (RingHom.ker ev0).IsPrime := RingHom.ker_isPrime ev0
    have hp2 : (RingHom.ker ev00).IsPrime := RingHom.ker_isPrime ev00
    have h01 : (⊥ : Ideal (Polynomial (Polynomial ℚ))) < RingHom.ker ev0 := by
      refine lt_of_le_of_ne bot_le fun h => ?_
      have hX : (Polynomial.X : Polynomial (Polynomial ℚ)) ∈ RingHom.ker ev0 := by
        simp [ev0]
      rw [← h, Ideal.mem_bot] at hX
      exact Polynomial.X_ne_zero hX
    have h12 : RingHom.ker ev0 < RingHom.ker ev00 := by
      refine lt_of_le_of_ne (fun x hx => by
        change Polynomial.eval 0 (ev0 x) = 0
        rw [show ev0 x = 0 from hx, Polynomial.eval_zero]) fun h => ?_
      have hCX : (Polynomial.C Polynomial.X : Polynomial (Polynomial ℚ)) ∈ RingHom.ker ev00 := by
        simp [ev00, ev0]
      rw [← h] at hCX
      change Polynomial.eval 0 (Polynomial.C Polynomial.X) = 0 at hCX
      rw [Polynomial.eval_C] at hCX
      exact Polynomial.X_ne_zero hCX
    let q0 : PrimeSpectrum (Polynomial (Polynomial ℚ)) := ⟨⊥, hp0⟩
    let q1 : PrimeSpectrum (Polynomial (Polynomial ℚ)) := ⟨RingHom.ker ev0, hp1⟩
    let q2 : PrimeSpectrum (Polynomial (Polynomial ℚ)) := ⟨RingHom.ker ev00, hp2⟩
    let hhomeo : (V : Scheme) ≃ₜ PrimeSpectrum (Polynomial (Polynomial ℚ)) :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso hV_aff.isoSpec)).trans
        (PrimeSpectrum.homeomorphOfRingEquiv eV.symm)
    let mkIC : PrimeSpectrum (Polynomial (Polynomial ℚ)) → IrreducibleCloseds V := fun p =>
      ⟨closure {hhomeo.symm p}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hmk_lt : ∀ p q : PrimeSpectrum (Polynomial (Polynomial ℚ)),
        p.asIdeal < q.asIdeal → mkIC q < mkIC p := by
      intro p q hlt
      have hsp : p ⤳ q := (PrimeSpectrum.le_iff_specializes p q).mp hlt.le
      have hspV : hhomeo.symm p ⤳ hhomeo.symm q := hsp.map hhomeo.symm.continuous
      refine lt_of_le_of_ne (closure_minimal (Set.singleton_subset_iff.mpr (hspV.mem_closed isClosed_closure (subset_closure rfl))) isClosed_closure) fun heq => hlt.ne ?_
      have hmem : hhomeo.symm p ∈ closure {hhomeo.symm q} := by
        change hhomeo.symm p ∈ (mkIC q).carrier
        rw [congrArg IrreducibleCloseds.carrier heq]
        exact subset_closure rfl
      have hsp' : hhomeo.symm q ⤳ hhomeo.symm p := specializes_iff_mem_closure.mpr hmem
      have hsp_rev : q ⤳ p := by
        simpa using hsp'.map hhomeo.continuous
      exact le_antisymm hlt.le ((PrimeSpectrum.le_iff_specializes q p).mpr hsp_rev)
    let s : LTSeries (IrreducibleCloseds V) :=
      ⟨2, ![mkIC q2, mkIC q1, mkIC q0], fun i => by
        fin_cases i
        · exact hmk_lt q1 q2 h12
        · exact hmk_lt q0 q1 h01⟩
    have hdim_V : (2 : WithBot ℕ∞) ≤ topologicalKrullDim V :=
      le_iSup (fun r : LTSeries (IrreducibleCloseds V) => (r.length : WithBot ℕ∞)) s
    have hle_C : topologicalKrullDim V ≤ topologicalKrullDim E.C :=
      V.ι.isOpenEmbedding.topologicalKrullDim_le
    rw [E.C_dim] at hle_C
    exact not_le_of_gt (by decide : (1 : WithBot ℕ∞) < 2) (hdim_V.trans hle_C)

open scoped TensorProduct in
/-- Base change on an affine open `W ⊆ E.C₀` identifies `Γ(bcK E.c₀, W_K)` with
`Kbar ⊗[ℚ] Γ(E.C₀, W)`, yielding both generation of `F` over `Kbar` by `E.C₀.Fn` and preservation
of `ℚ`-linear independence under `(bcKProj E.c₀).mapFn`. -/
lemma bcK_fn_baseChange_props :
    letI : Algebra ℚ E.C₀.Fn := E.c₀.spFn.toAlgebra
    letI : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
    (∀ z : (bcK E.c₀).Fn,
      z ∈ IntermediateField.adjoin Kbar (Set.range (bcKProj E.c₀).mapFn)) ∧
    (∀ (ι : Type) [Fintype ι] (v : ι → E.C₀.Fn),
      LinearIndependent ℚ v → LinearIndependent Kbar (fun i => (bcKProj E.c₀).mapFn (v i))) := by
  let : Algebra ℚ E.C₀.Fn := E.c₀.spFn.toAlgebra
  let : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
  have : IsAffineHom (bcKProj E.c₀) :=
    MorphismProperty.of_isPullback (isPullback_bcK E).flip inferInstance
  -- Pick a nonempty affine open `W ⊆ E.C₀` containing `genericPoint E.C₀`.
  obtain ⟨_, ⟨W', hW_aff', rfl⟩, hW_mem, -⟩ :=
    E.C₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint E.C₀)) isOpen_univ
  let W : E.C₀.Opens := W'
  have hW_aff : IsAffineOpen W := hW_aff'
  have : IsAffine (W : Scheme) := hW_aff
  have : Nonempty W := ⟨⟨genericPoint E.C₀, hW_mem⟩⟩
  let WK : (bcK E.c₀).Opens := bcKProj E.c₀ ⁻¹ᵁ W
  have hWK_aff : IsAffineOpen WK := hW_aff.preimage (bcKProj E.c₀)
  have : IsAffine (WK : Scheme) := hWK_aff
  have hWK_gen : genericPoint (bcK E.c₀) ∈ WK := by
    change bcKProj E.c₀ (genericPoint (bcK E.c₀)) ∈ W
    rw [(bcKProj E.c₀).genericPoint_map]
    exact hW_mem
  have : Nonempty WK := ⟨⟨genericPoint (bcK E.c₀), hWK_gen⟩⟩
  let : Algebra Γ(E.C₀, W) E.C₀.Fn := (algebraMap Γ(E.C₀, W) E.C₀.functionField).toAlgebra
  have : IsFractionRing Γ(E.C₀, W) E.C₀.Fn :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen E.C₀ W hW_aff
  let : Algebra Γ(bcK E.c₀, WK) (bcK E.c₀).Fn :=
    (algebraMap Γ(bcK E.c₀, WK) (bcK E.c₀).functionField).toAlgebra
  have : IsFractionRing Γ(bcK E.c₀, WK) (bcK E.c₀).Fn :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen (bcK E.c₀) WK hWK_aff
  -- `W_K` is the pullback of `W ⟶ Sp ℚ` along `Sp Kbar ⟶ Sp ℚ`.
  let bW : (WK : Scheme) ⟶ (W : Scheme) :=
    (bcKProj E.c₀) ∣_ W
  have hpb_W : IsPullback bW (WK.ι ≫ bcKπ E.c₀) (W.ι ≫ E.c₀) (Sp.map (algebraMap ℚ Kbar)) :=
    (isPullback_morphismRestrict (bcKProj E.c₀) W).paste_vert (isPullback_bcK E)
  -- Identify `W ≅ Sp Γ(W, ⊤)` and `W_K ≅ Sp Γ(WK, ⊤)`.
  let A : Type := Γ((W : Scheme), ⊤)
  let B : Type := Γ((WK : Scheme), ⊤)
  let eWA : A ≃+* Γ(E.C₀, W) := W.topIso.commRingCatIsoToRingEquiv
  let eWB : B ≃+* Γ(bcK E.c₀, WK) := WK.topIso.commRingCatIsoToRingEquiv
  let : Algebra A E.C₀.Fn := ((algebraMap Γ(E.C₀, W) E.C₀.Fn).comp eWA.toRingHom).toAlgebra
  have : IsFractionRing A E.C₀.Fn := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, ha⟩
      change IsUnit (algebraMap Γ(E.C₀, W) E.C₀.Fn (eWA a))
      have ha' : eWA a ∈ nonZeroDivisors Γ(E.C₀, W) :=
        mem_nonZeroDivisors_iff_ne_zero.mpr (by
          intro h0; exact nonZeroDivisors.ne_zero ha (eWA.injective (h0.trans (map_zero eWA).symm)))
      exact IsLocalization.map_units E.C₀.Fn ⟨eWA a, ha'⟩
    · intro z
      obtain ⟨⟨r, ⟨s, hs⟩⟩, h⟩ := IsLocalization.surj (nonZeroDivisors Γ(E.C₀, W)) z
      have hs' : eWA.symm s ∈ nonZeroDivisors A :=
        mem_nonZeroDivisors_iff_ne_zero.mpr (by
          intro h0; exact nonZeroDivisors.ne_zero hs (eWA.symm.injective (h0.trans (map_zero eWA.symm).symm)))
      refine ⟨⟨eWA.symm r, ⟨eWA.symm s, hs'⟩⟩, ?_⟩
      change z * algebraMap Γ(E.C₀, W) E.C₀.Fn (eWA (eWA.symm s)) =
        algebraMap Γ(E.C₀, W) E.C₀.Fn (eWA (eWA.symm r))
      simpa [RingEquiv.apply_symm_apply] using h
    · intro a b h
      have h' : eWA a = eWA b := IsFractionRing.injective Γ(E.C₀, W) E.C₀.Fn h
      exact ⟨1, by simp [eWA.injective h']⟩
  let : Algebra B (bcK E.c₀).Fn := ((algebraMap Γ(bcK E.c₀, WK) (bcK E.c₀).Fn).comp eWB.toRingHom).toAlgebra
  have : IsFractionRing B (bcK E.c₀).Fn := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, ha⟩
      change IsUnit (algebraMap Γ(bcK E.c₀, WK) (bcK E.c₀).Fn (eWB a))
      have ha' : eWB a ∈ nonZeroDivisors Γ(bcK E.c₀, WK) :=
        mem_nonZeroDivisors_iff_ne_zero.mpr (by
          intro h0; exact nonZeroDivisors.ne_zero ha (eWB.injective (h0.trans (map_zero eWB).symm)))
      exact IsLocalization.map_units (bcK E.c₀).Fn ⟨eWB a, ha'⟩
    · intro z
      obtain ⟨⟨r, ⟨s, hs⟩⟩, h⟩ := IsLocalization.surj (nonZeroDivisors Γ(bcK E.c₀, WK)) z
      have hs' : eWB.symm s ∈ nonZeroDivisors B :=
        mem_nonZeroDivisors_iff_ne_zero.mpr (by
          intro h0; exact nonZeroDivisors.ne_zero hs (eWB.symm.injective (h0.trans (map_zero eWB.symm).symm)))
      refine ⟨⟨eWB.symm r, ⟨eWB.symm s, hs'⟩⟩, ?_⟩
      change z * algebraMap Γ(bcK E.c₀, WK) (bcK E.c₀).Fn (eWB (eWB.symm s)) =
        algebraMap Γ(bcK E.c₀, WK) (bcK E.c₀).Fn (eWB (eWB.symm r))
      simpa [RingEquiv.apply_symm_apply] using h
    · intro a b h
      have h' : eWB a = eWB b := IsFractionRing.injective Γ(bcK E.c₀, WK) (bcK E.c₀).Fn h
      exact ⟨1, by simp [eWB.injective h']⟩
  let fA : ℚ →+* A := Sp.adj (W.ι ≫ E.c₀)
  let : Algebra ℚ A := fA.toAlgebra
  let iK : Kbar →+* B := Sp.adj (WK.ι ≫ bcKπ E.c₀)
  let iA : A →+* B := bW.appTop.hom
  have hW_sp : (W : Scheme).isoSpec.inv ≫ W.ι ≫ E.c₀ = Sp.map fA := by
    have h1 := (Sp.adj.symm_apply_apply (W.ι ≫ E.c₀)).symm
    rw [Sp.adj_symm_eq] at h1
    change (W : Scheme).isoSpec.inv ≫ (W.ι ≫ E.c₀) = _
    rw [h1]
    exact (W : Scheme).isoSpec.inv_hom_id_assoc _
  have hinv_eq : (WK : Scheme).isoSpec.inv ≫ bW ≫ (W : Scheme).isoSpec.hom = Sp.map iA := by
    rw [← Scheme.isoSpec_hom_naturality bW]
    exact (WK : Scheme).isoSpec.inv_hom_id_assoc _
  have hinv_eq2 : (WK : Scheme).isoSpec.inv ≫ WK.ι ≫ bcKπ E.c₀ = Sp.map iK := by
    have h1 := (Sp.adj.symm_apply_apply (WK.ι ≫ bcKπ E.c₀)).symm
    rw [Sp.adj_symm_eq] at h1
    change (WK : Scheme).isoSpec.inv ≫ (WK.ι ≫ bcKπ E.c₀) = _
    rw [h1]
    exact (WK : Scheme).isoSpec.inv_hom_id_assoc _
  have hpb_sp : IsPullback (Sp.map iA) (Sp.map iK) (Sp.map fA) (Sp.map (algebraMap ℚ Kbar)) := by
    refine IsPullback.of_iso hpb_W (WK : Scheme).isoSpec (W : Scheme).isoSpec
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Scheme.isoSpec_hom_naturality bW).symm
    · simpa using (Iso.inv_comp_eq (WK : Scheme).isoSpec).mp hinv_eq2
    · simpa using (Iso.inv_comp_eq (W : Scheme).isoSpec).mp hW_sp
    · simp
  have hpb_tens : IsPullback (Sp.map Algebra.TensorProduct.includeRight.toRingHom)
      (Sp.map (algebraMap Kbar (Kbar ⊗[ℚ] A)))
      (Sp.map fA) (Sp.map (algebraMap ℚ Kbar)) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct ℚ Kbar A)).flip
  let isoSp : Sp B ≅ Sp (Kbar ⊗[ℚ] A) :=
    hpb_sp.isoIsPullback _ _ hpb_tens
  have hi_comm : ∀ q : ℚ, iA (fA q) = iK (algebraMap ℚ Kbar q) := by
    intro q
    have hw : Sp.map (iA.comp fA) = Sp.map (iK.comp (algebraMap ℚ Kbar)) := by
      rw [Sp.map_comp, Sp.map_comp]
      exact hpb_sp.w
    apply Sp.global.injective
    have h1 := Sp.appTop_map_global (iA.comp fA) q
    have h2 := Sp.appTop_map_global (iK.comp (algebraMap ℚ Kbar)) q
    change Sp.global ((iA.comp fA) q) = Sp.global ((iK.comp (algebraMap ℚ Kbar)) q)
    rw [← h1, ← h2, hw]
  let : Algebra ℚ B := (iK.comp (algebraMap ℚ Kbar)).toAlgebra
  let : Algebra Kbar B := iK.toAlgebra
  let iA_alg : A →ₐ[ℚ] B :=
    { toRingHom := iA
      commutes' := fun q => hi_comm q }
  let iK_alg : Kbar →ₐ[ℚ] B :=
    { toRingHom := iK
      commutes' := fun _ => rfl }
  let liftT : Kbar ⊗[ℚ] A →ₐ[ℚ] B := Algebra.TensorProduct.lift iK_alg iA_alg (fun _ _ => Commute.all _ _)
  have hlift_bij : Function.Bijective liftT := by
    have hmap : Sp.map liftT.toRingHom ≫ Sp.map (algebraMap Kbar (Kbar ⊗[ℚ] A)) =
        Sp.map iK ∧
        Sp.map liftT.toRingHom ≫ Sp.map Algebra.TensorProduct.includeRight.toRingHom =
        Sp.map iA := by
      constructor <;> rw [← Sp.map_comp] <;> congr 1 <;> ext x
      · change liftT (x ⊗ₜ[ℚ] 1) = iK x
        dsimp only [liftT]
        rw [Algebra.TensorProduct.lift_tmul]
        simp [iK_alg, iA_alg]
      · change liftT (1 ⊗ₜ[ℚ] x) = iA x
        dsimp only [liftT]
        rw [Algebra.TensorProduct.lift_tmul]
        simp [iK_alg, iA_alg]
    have hSp_eq : Sp.map liftT.toRingHom = isoSp.hom := by
      apply hpb_tens.hom_ext
      · rw [hmap.2]
        exact (hpb_sp.isoIsPullback_hom_fst _ _ hpb_tens).symm
      · rw [hmap.1]
        exact (hpb_sp.isoIsPullback_hom_snd _ _ hpb_tens).symm
    have : IsIso (Sp.map liftT.toRingHom) := hSp_eq ▸ inferInstance
    have : IsIso (Sp.map liftT.toRingHom).appTop :=
      (Scheme.Γ.mapIso (asIso (Sp.map liftT.toRingHom)).op).isIso_hom
    have hbij_app := ConcreteCategory.bijective_of_isIso (Sp.map liftT.toRingHom).appTop
    have hcomm : ∀ x, Sp.global (liftT x) = (Sp.map liftT.toRingHom).appTop (Sp.global x) := fun x =>
      (Sp.appTop_map_global liftT.toRingHom x).symm
    refine ⟨fun x y hxy => Sp.global.injective (hbij_app.1 (by rw [← hcomm, ← hcomm, hxy])), fun b => ?_⟩
    obtain ⟨g, hg⟩ := hbij_app.2 (Sp.global b)
    exact ⟨Sp.global.symm g, Sp.global.injective (by rw [hcomm, RingEquiv.apply_symm_apply, hg])⟩
  have hcomp_iA : ∀ a : A,
      algebraMap B (bcK E.c₀).Fn (iA a) = (bcKProj E.c₀).mapFn (algebraMap A E.C₀.Fn a) := by
    intro a
    have hcomm_top : eWB (iA a) = ((bcKProj E.c₀).app W).hom (eWA a) := by
      have hι : bW ≫ W.ι = WK.ι ≫ bcKProj E.c₀ := morphismRestrict_ι (bcKProj E.c₀) W
      have happ : W.topIso.inv ≫ bW.appTop = (bcKProj E.c₀).app W ≫ WK.topIso.inv := by
        have h1 := Scheme.Hom.appLE_comp_appLE bW W.ι W ⊤ ⊤ (by simp) (by simp)
        have h2 := Scheme.Hom.appLE_comp_appLE WK.ι (bcKProj E.c₀) W WK ⊤ (le_refl WK) (by simp)
        have hW : W.ι.appLE W ⊤ (by simp) = W.topIso.inv := by
          simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
          exact congrArg _ (Subsingleton.elim _ _)
        have hWK : WK.ι.appLE WK ⊤ (by simp) = WK.topIso.inv := by
          simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
          exact congrArg _ (Subsingleton.elim _ _)
        have hbW : bW.appLE ⊤ ⊤ (by simp) = bW.appTop :=
          Scheme.Hom.appLE_eq_app bW
        have hproj : (bcKProj E.c₀).appLE W WK (le_refl WK) = (bcKProj E.c₀).app W :=
          Scheme.Hom.appLE_eq_app (bcKProj E.c₀)
        rw [← hW, ← hbW, h1, ← hWK, ← hproj, h2]
        have hcongr : ∀ {f g : (WK : Scheme) ⟶ E.C₀} (h : f = g) hf hg,
            f.appLE W ⊤ hf = g.appLE W ⊤ hg := by rintro f _ rfl _ _; rfl
        exact hcongr hι _ _
      have hcomm : bW.appTop ≫ WK.topIso.hom = W.topIso.hom ≫ (bcKProj E.c₀).app W := by
        rw [← Iso.inv_comp_eq, ← Category.assoc, happ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact ConcreteCategory.congr_hom hcomm a
    change ((bcK E.c₀).germToFunctionField WK).hom (eWB (iA a)) =
      (bcKProj E.c₀).mapFn ((E.C₀.germToFunctionField W).hom (eWA a))
    rw [hcomm_top]
    have hW_gen' : bcKProj E.c₀ (genericPoint (bcK E.c₀)) ∈ W := hWK_gen
    have htoFn_WK : (bcK E.c₀).toFn (genericPoint (bcK E.c₀))
        ((bcK E.c₀).germOs WK (genericPoint (bcK E.c₀)) hWK_gen (((bcKProj E.c₀).app W).hom (eWA a))) =
        ((bcK E.c₀).germToFunctionField WK).hom (((bcKProj E.c₀).app W).hom (eWA a)) :=
      (bcK E.c₀).algebraMap_germ_eq_germToFunctionField hWK_gen _
    have htoFn_W : E.C₀.toFn (bcKProj E.c₀ (genericPoint (bcK E.c₀)))
        (E.C₀.germOs W (bcKProj E.c₀ (genericPoint (bcK E.c₀))) hW_gen' (eWA a)) =
        (E.C₀.germToFunctionField W).hom (eWA a) :=
      E.C₀.algebraMap_germ_eq_germToFunctionField hW_gen' _
    rw [← htoFn_WK, ← htoFn_W]
    have hcg := RingHom.congr_fun
      (Scheme.Hom.comp_germOs_appLE (bcKProj E.c₀) (le_refl WK)
        (x := genericPoint (bcK E.c₀)) hWK_gen) (eWA a)
    simp only [RingHom.comp_apply] at hcg
    have hproj : (bcKProj E.c₀).appLE W WK (le_refl WK) = (bcKProj E.c₀).app W :=
      Scheme.Hom.appLE_eq_app (bcKProj E.c₀)
    rw [← hproj, ← hcg, ← (bcKProj E.c₀).mapFn_toFn (genericPoint (bcK E.c₀))]
  have hcomp_iK : ∀ c : Kbar,
      algebraMap B (bcK E.c₀).Fn (iK c) = algebraMap Kbar (bcK E.c₀).Fn c := by
    intro c
    have hle : WK ≤ (bcKπ E.c₀) ⁻¹ᵁ ⊤ := fun _ _ => trivial
    have heq : eWB (iK c) = ((bcKπ E.c₀).appLE ⊤ WK hle).hom (Sp.global c) := by
      have hcomp : (WK.ι ≫ bcKπ E.c₀).appTop ≫ WK.topIso.hom = (bcKπ E.c₀).appLE ⊤ WK hle := by
        have h1 := Scheme.Hom.appLE_comp_appLE WK.ι (bcKπ E.c₀) ⊤ WK ⊤ hle (by simp)
        have hWK : WK.ι.appLE WK ⊤ (by simp) = WK.topIso.inv := by
          simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
          exact congrArg _ (Subsingleton.elim _ _)
        have htop : (WK.ι ≫ bcKπ E.c₀).appLE ⊤ ⊤ (by simp) = (WK.ι ≫ bcKπ E.c₀).appTop :=
          Scheme.Hom.appLE_eq_app (WK.ι ≫ bcKπ E.c₀)
        rw [hWK, htop] at h1
        rw [← h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact ConcreteCategory.congr_hom hcomp (Sp.global c)
    change (bcK E.c₀).germOs WK (genericPoint (bcK E.c₀)) hWK_gen (eWB (iK c)) = (bcKπ E.c₀).spFn c
    rw [heq]
    have hcg := RingHom.congr_fun
      (Scheme.Hom.comp_germOs_appLE (bcKπ E.c₀) hle (x := genericPoint (bcK E.c₀)) hWK_gen)
      (Sp.global c)
    rw [show (bcK E.c₀).germOs WK (genericPoint (bcK E.c₀)) hWK_gen
        (((bcKπ E.c₀).appLE ⊤ WK hle).hom (Sp.global c)) =
        (bcKπ E.c₀).mapOs (genericPoint (bcK E.c₀))
          ((Sp Kbar).germOs ⊤ ((bcKπ E.c₀) (genericPoint (bcK E.c₀))) trivial (Sp.global c))
      from hcg.symm, ← Sp.raw_eq_germ, ← Scheme.Hom.rawMap_apply, ← Scheme.Hom.spCoord_def]
    rfl
  constructor
  · intro z
    obtain ⟨b₁, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    have hmem_B : ∀ b : B,
        algebraMap B (bcK E.c₀).Fn b ∈
          IntermediateField.adjoin Kbar (Set.range (bcKProj E.c₀).mapFn) := by
      intro b
      obtain ⟨t, rfl⟩ := hlift_bij.2 b
      induction t using TensorProduct.inductionOn with
      | tmul c a =>
        have hlt : liftT (c ⊗ₜ[ℚ] a) = iK c * iA a := by
          dsimp only [liftT]
          rw [Algebra.TensorProduct.lift_tmul]
          rfl
        rw [hlt, map_mul, hcomp_iK, hcomp_iA]
        exact mul_mem (IntermediateField.algebraMap_mem _ c)
          (IntermediateField.subset_adjoin Kbar (Set.range (bcKProj E.c₀).mapFn)
            ⟨algebraMap A E.C₀.Fn a, rfl⟩)
      | add x y hx hy => simpa only [map_add] using add_mem hx hy
    exact div_mem (hmem_B b₁) (hmem_B b₂)
  · intro ι _ v hv
    -- Clear a common nonzero denominator `d ∈ A` for the finite family `v : ι → E.C₀.Fn`.
    choose a b hb hab using fun i : ι => IsFractionRing.div_surjective (A := A) (v i)
    let d : A := ∏ i : ι, b i
    have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (hb i)
    have hd_fn : algebraMap A E.C₀.Fn d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A E.C₀.Fn)).mpr hd
    let w : ι → A := fun i => a i * ∏ j ∈ Finset.univ.erase i, b j
    have hw_eq : ∀ i : ι, algebraMap A E.C₀.Fn (w i) = algebraMap A E.C₀.Fn d * v i := by
      intro i
      rw [← hab i]
      have hbi : algebraMap A E.C₀.Fn (b i) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective A E.C₀.Fn)).mpr (nonZeroDivisors.ne_zero (hb i))
      have hd_fac : d = b i * ∏ j ∈ Finset.univ.erase i, b j :=
        (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)).symm
      simp only [w, hd_fac, map_mul]
      field_simp [hbi]
    have hw_li : LinearIndependent ℚ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hfn : ∑ i : ι, c i • v i = 0 := by
        apply mul_left_cancel₀ hd_fn
        rw [mul_zero, Finset.mul_sum]
        have : ∑ i : ι, algebraMap A E.C₀.Fn d * (c i • v i) =
            algebraMap A E.C₀.Fn (∑ i : ι, c i • w i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, hw_eq i]
          have hq : algebraMap A E.C₀.Fn (algebraMap ℚ A (c i)) = algebraMap ℚ E.C₀.Fn (c i) := by
            have hle : W ≤ E.c₀ ⁻¹ᵁ ⊤ := fun _ _ => trivial
            have heq : eWA (fA (c i)) = (E.c₀.appLE ⊤ W hle).hom (Sp.global (c i)) := by
              have hcomp : (W.ι ≫ E.c₀).appTop ≫ W.topIso.hom = E.c₀.appLE ⊤ W hle := by
                have h1 := Scheme.Hom.appLE_comp_appLE W.ι E.c₀ ⊤ W ⊤ hle (by simp)
                have hW : W.ι.appLE W ⊤ (by simp) = W.topIso.inv := by
                  simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
                  exact congrArg _ (Subsingleton.elim _ _)
                have htop : (W.ι ≫ E.c₀).appLE ⊤ ⊤ (by simp) = (W.ι ≫ E.c₀).appTop :=
                  Scheme.Hom.appLE_eq_app (W.ι ≫ E.c₀)
                rw [hW, htop] at h1
                rw [← h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
              exact ConcreteCategory.congr_hom hcomp (Sp.global (c i))
            change E.C₀.germOs W (genericPoint E.C₀) hW_mem (eWA (fA (c i))) = E.c₀.spFn (c i)
            rw [heq]
            have hcg := RingHom.congr_fun
              (Scheme.Hom.comp_germOs_appLE E.c₀ hle (x := genericPoint E.C₀) hW_mem)
              (Sp.global (c i))
            rw [show E.C₀.germOs W (genericPoint E.C₀) hW_mem
                ((E.c₀.appLE ⊤ W hle).hom (Sp.global (c i))) =
                E.c₀.mapOs (genericPoint E.C₀)
                  ((Sp ℚ).germOs ⊤ (E.c₀ (genericPoint E.C₀)) trivial (Sp.global (c i)))
              from hcg.symm, ← Sp.raw_eq_germ, ← Scheme.Hom.rawMap_apply, ← Scheme.Hom.spCoord_def]
            rfl
          rw [hq]; ring
        rw [this, hc, map_zero]
      exact (Fintype.linearIndependent_iff.mp hv) c hfn
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero_B : ∑ i : ι, c i • liftT (1 ⊗ₜ[ℚ] w i) = 0 := by
      apply IsFractionRing.injective B (bcK E.c₀).Fn
      rw [map_zero, map_sum]
      have hscale : ∑ i : ι, algebraMap B (bcK E.c₀).Fn (c i • liftT (1 ⊗ₜ[ℚ] w i)) =
          (bcKProj E.c₀).mapFn (algebraMap A E.C₀.Fn d) *
            ∑ i : ι, c i • (bcKProj E.c₀).mapFn (v i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : liftT (1 ⊗ₜ[ℚ] w i) = iA (w i) := by
          dsimp only [liftT]
          rw [Algebra.TensorProduct.lift_tmul]
          simp [iK_alg, iA_alg]
        rw [h1, Algebra.smul_def (R := Kbar) (A := B), map_mul, hcomp_iA, hw_eq i, map_mul]
        -- `c i • x` on `B` via `iK`:
        have hci : algebraMap B (bcK E.c₀).Fn (iK (c i)) = algebraMap Kbar (bcK E.c₀).Fn (c i) :=
          hcomp_iK (c i)
        change algebraMap B (bcK E.c₀).Fn (iK (c i)) * _ = _
        rw [hci, Algebra.smul_def]; ring
      rw [hscale, hc, mul_zero]
    have hzero_T : ∑ i : ι, (c i) ⊗ₜ[ℚ] (w i) = (0 : Kbar ⊗[ℚ] A) := by
      apply hlift_bij.1
      rw [map_zero, map_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hzero_B
      dsimp only [liftT]
      rw [Algebra.TensorProduct.lift_tmul, Algebra.smul_def, Algebra.TensorProduct.lift_tmul]
      simp [iK_alg, iA_alg]
      left; rfl
    -- Use `LinearIndependent.tmul` via a `ℚ`-basis or `Module.Basis` of `span ℚ (range w)`
    have hli_T : LinearIndependent Kbar (fun i : ι => (1 : Kbar) ⊗ₜ[ℚ] (w i)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      -- Evaluate any `ℚ`-linear functional `φ : A →ₗ[ℚ] ℚ` via `TensorProduct.lid`
      have hvan : ∀ φ : A →ₗ[ℚ] ℚ, ∑ i : ι, g i * algebraMap ℚ Kbar (φ (w i)) = 0 := by
        intro φ
        have hmap := congrArg ((TensorProduct.rid ℚ Kbar).toLinearMap ∘ₗ LinearMap.lTensor Kbar φ) hg
        simp only [map_sum, map_zero, LinearMap.comp_apply] at hmap
        have hterm_eq : ∀ i : ι,
            (TensorProduct.rid ℚ Kbar).toLinearMap
              ((LinearMap.lTensor Kbar φ) (g i • ((1 : Kbar) ⊗ₜ[ℚ] w i))) =
              g i * algebraMap ℚ Kbar (φ (w i)) := fun i => by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearMap.lTensor_tmul,
            LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
        simpa only [hterm_eq] using hmap
      intro i
      -- Since `w` is `ℚ`-linearly independent, there exists `φ : A →ₗ[ℚ] ℚ` with `φ (w j) = δ_{ij}`.
      let bW := Module.Basis.span hw_li
      let proj_i : Submodule.span ℚ (Set.range w) →ₗ[ℚ] ℚ := bW.coord i
      obtain ⟨φ, hφ⟩ := proj_i.exists_extend
      have h0 := hvan φ
      have hterm : ∀ j : ι, φ (w j) = if j = i then 1 else 0 := by
        intro j
        have hmem : w j ∈ Submodule.span ℚ (Set.range w) := Submodule.subset_span ⟨j, rfl⟩
        have h1 : φ (w j) = proj_i ⟨w j, hmem⟩ := by
          have := LinearMap.congr_fun hφ ⟨w j, hmem⟩
          exact this
        rw [h1]
        have hbw : (⟨w j, hmem⟩ : Submodule.span ℚ (Set.range w)) = bW j := by
          simp [bW, Module.Basis.span_apply]
        rw [hbw]
        dsimp only [proj_i]
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [hterm, apply_ite (algebraMap ℚ Kbar), map_one, map_zero, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      exact h0
    have hzero_T' : ∑ i : ι, c i • ((1 : Kbar) ⊗ₜ[ℚ] (w i)) = 0 := by
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hzero_T
    exact (Fintype.linearIndependent_iff.mp hli_T) c hzero_T'

/-- Lift a `ℚ`-rational point `q : E.C₀.pt ℚ` to a `Kbar`-rational point of `bcK E.c₀`. -/
def liftPtToK (q : E.C₀.pt ℚ) (hq : E.c₀.pt q = Sp.pt (RingHom.id ℚ)) :
    (bcK E.c₀).pt Kbar :=
  ⟨pullback.lift (Sp.map (algebraMap ℚ Kbar) ≫ q.hom) (𝟙 (Sp Kbar)) (by
    rw [Category.assoc, Category.id_comp]
    have hfac : q.hom ≫ E.c₀ = 𝟙 (Sp ℚ) := by
      have := congrArg Scheme.pt.hom hq
      simpa only [Scheme.pt.hom_pt, Sp.hom_pt, Sp.map_id] using this
    rw [hfac, Category.comp_id])⟩

lemma bcKProj_liftPtToK (q : E.C₀.pt ℚ) (hq : E.c₀.pt q = Sp.pt (RingHom.id ℚ)) :
    (bcKProj E.c₀).pt (liftPtToK E q hq) = q.map (algebraMap ℚ Kbar) := by
  apply Scheme.pt.ext
  exact pullback.lift_fst _ _ _

lemma bcKπ_liftPtToK (q : E.C₀.pt ℚ) (hq : E.c₀.pt q = Sp.pt (RingHom.id ℚ)) :
    (bcKπ E.c₀).pt (liftPtToK E q hq) = Sp.pt (RingHom.id Kbar) := by
  apply Scheme.pt.ext
  change pullback.lift _ _ _ ≫ pullback.snd E.c₀ (Sp.map (algebraMap ℚ Kbar)) = _
  simpa only [Sp.hom_pt, Sp.map_id] using pullback.lift_snd _ _ _

lemma xFnK_nonconstant (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    letI : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
    Nonconstant (xFnK E) := by
  let : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
  rintro ⟨c, hc⟩
  obtain ⟨p₁, hp₁⟩ := E.hS₃_inf.nonempty
  have hfin : { p ∈ E.S₃ | p.1 ≤ p₁.1 }.Finite :=
    finite_fst_le_of_equalSupport hl E.S₃ (fun p hp => hS p (E.hS₃_sub hp)) p₁.1
  obtain ⟨p₂, hp₂, hgt⟩ := (E.hS₃_inf.sdiff hfin).nonempty
  have hne : p₁.1 ≠ p₂.1 := fun he => hgt ⟨hp₂, he.symm.le⟩
  have heval : ∀ (p : ℕ × ℕ) (hp : p ∈ E.S₃),
      (((p.1 + k - 1 : ℕ) : ℤ) : Kbar) = c := by
    intro p hp
    let qK := liftPtToK E (E.lift p hp) (E.lift_c₀ p hp)
    let s0 := (xK E).rawMap (PSpace.relX (Sp Kbar) 0)
    let s1 := (xK E).rawMap (PSpace.relX (Sp Kbar) 1)
    let L := (xK E).lineMap O1_P1K
    have hs0 : L.Reg s0 := (PSpace.reg_relX (Sp Kbar) 0).pull (xK E)
    have hs1 : L.Reg s1 := (PSpace.reg_relX (Sp Kbar) 1).pull (xK E)
    have hxqK : (xK E).pt qK = ptP1K (some (((p.1 + k - 1 : ℕ) : ℤ) : Kbar)) := by
      have h1 : p1KToQ.pt ((xK E).pt qK) =
          p1KToQ.pt (ptP1K (some (((p.1 + k - 1 : ℕ) : ℤ) : Kbar))) := by
        rw [← Scheme.pt.pt_comp, xK_p1KToQ, Scheme.pt.pt_comp, bcKProj_liftPtToK,
          Scheme.pt.pt_map, E.lift_x_f p hp]
        unfold p1KToQ ptP1K pt1
        simp only [ProjectiveLine.mkPt_map, ProjectiveLine.map_pt_mkPt, Sp.pt_map, Sp.map_pt,
          Sp.toRingHom_pt, RingHom.comp_id, RingHom.id_comp]
        congr 1
      have h2 : π1K.pt ((xK E).pt qK) = π1K.pt (ptP1K (some (((p.1 + k - 1 : ℕ) : ℤ) : Kbar))) := by
        rw [← Scheme.pt.pt_comp, xK_π1K, bcKπ_liftPtToK]
        exact (ProjectiveLine.π_pt_mkPt 0 _ _).symm
      apply Scheme.pt.ext
      apply ProjectiveLine.hom_ext
      · simpa only [Scheme.pt.hom_pt] using congrArg Scheme.pt.hom h2
      · have hsnd : p1KToQ ≫ prod.snd = prod.snd := ProjectiveLine.map_snd _
        have := congrArg (fun pt : P1Q.pt Kbar => pt.hom ≫ prod.snd) h1
        simpa only [Scheme.pt.hom_pt, Category.assoc, hsnd] using this
    have hu0 : IsUnit (qK.eval s0) := by
      rw [show qK.eval s0 = ((xK E).pt qK).eval (PSpace.relX (Sp Kbar) 0) from
        (Scheme.pt.eval_pt (xK E) qK _).symm, hxqK]
      exact (eval_relX_mkPt_zero (Sp.pt (RingHom.id Kbar)) _).1
    have hr : qK.eval s1 = (((p.1 + k - 1 : ℕ) : ℤ) : Kbar) * qK.eval s0 := by
      rw [show qK.eval s1 = ((xK E).pt qK).eval (PSpace.relX (Sp Kbar) 1) from
        (Scheme.pt.eval_pt (xK E) qK _).symm,
        show qK.eval s0 = ((xK E).pt qK).eval (PSpace.relX (Sp Kbar) 0) from
        (Scheme.pt.eval_pt (xK E) qK _).symm, hxqK]
      exact (eval_relX_mkPt_zero (Sp.pt (RingHom.id Kbar)) _).2.trans (mul_comm _ _)
    have hstk : s1 qK.support = (bcKπ E.c₀).spOs qK.support c * s0 qK.support := by
      apply (bcK E.c₀).toFn_injective qK.support
      rw [map_mul, (bcKπ E.c₀).toFn_spOs, (hs1 qK.support).toFn, (hs0 qK.support).toFn]
      have hx0 : (bcK E.c₀).atGen s0 ≠ 0 :=
        (hs0 qK.support).atGen_ne_zero ((isUnit_map_iff qK.evalOs _).mp hu0)
      have hdiv : (bcK E.c₀).atGen s1 = (bcKπ E.c₀).spFn c * (bcK E.c₀).atGen s0 := by
        have hx := xFnK_eq_div E
        rw [← hc] at hx
        exact ((eq_div_iff hx0).mp hx).symm
      rw [hdiv]; ring
    have hev_eq := congrArg qK.evalOs hstk
    rw [map_mul, ← Scheme.pt.eval_def, ← Scheme.pt.eval_def, hr] at hev_eq
    have hsp_eval : qK.evalOs ((bcKπ E.c₀).spOs qK.support c) = c := by
      have h1 := (bcKπ E.c₀).eval_spCoord c qK
      rw [bcKπ_liftPtToK] at h1
      simpa only [Scheme.pt.eval_def, Scheme.Hom.spOs_apply, Sp.toRingHom_pt,
        RingHom.id_apply] using h1
    rw [hsp_eval] at hev_eq
    exact hu0.mul_right_cancel hev_eq
  have h1 := heval p₁ hp₁
  have h2 := heval p₂ hp₂
  have heq_int : ((p₁.1 + k - 1 : ℕ) : ℤ) = ((p₂.1 + k - 1 : ℕ) : ℤ) := by
    exact_mod_cast (h1.trans h2.symm)
  have heq_nat : p₁.1 + k - 1 = p₂.1 + k - 1 := by exact_mod_cast heq_int
  have hk1 : 1 ≤ k := E.hk_pos
  exact hne (by omega)

lemma yFnK_nonconstant (hk : 2 ≤ k)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    letI : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
    Nonconstant (yFnK E) := by
  let : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
  rintro ⟨c, hc⟩
  obtain ⟨p₁, hp₁⟩ := E.hS₃_inf.nonempty
  have hfin : { p ∈ E.S₃ | p.2 ≤ p₁.2 }.Finite :=
    finite_snd_le_of_equalSupport hk E.S₃ (fun p hp => hS p (E.hS₃_sub hp)) p₁.2
  obtain ⟨p₂, hp₂, hgt⟩ := (E.hS₃_inf.sdiff hfin).nonempty
  have hne : p₁.2 ≠ p₂.2 := fun he => hgt ⟨hp₂, he.symm.le⟩
  have heval : ∀ (p : ℕ × ℕ) (hp : p ∈ E.S₃),
      (((p.2 + l - 1 : ℕ) : ℤ) : Kbar) = c := by
    intro p hp
    let qK := liftPtToK E (E.lift p hp) (E.lift_c₀ p hp)
    let s0 := (yK E).rawMap (PSpace.relX (Sp Kbar) 0)
    let s1 := (yK E).rawMap (PSpace.relX (Sp Kbar) 1)
    let L := (yK E).lineMap O1_P1K
    have hs0 : L.Reg s0 := (PSpace.reg_relX (Sp Kbar) 0).pull (yK E)
    have hs1 : L.Reg s1 := (PSpace.reg_relX (Sp Kbar) 1).pull (yK E)
    have hyqK : (yK E).pt qK = ptP1K (some (((p.2 + l - 1 : ℕ) : ℤ) : Kbar)) := by
      have h1 : p1KToQ.pt ((yK E).pt qK) =
          p1KToQ.pt (ptP1K (some (((p.2 + l - 1 : ℕ) : ℤ) : Kbar))) := by
        rw [← Scheme.pt.pt_comp, yK_p1KToQ, Scheme.pt.pt_comp, bcKProj_liftPtToK,
          Scheme.pt.pt_map, E.lift_y_f p hp]
        unfold p1KToQ ptP1K pt1
        simp only [ProjectiveLine.mkPt_map, ProjectiveLine.map_pt_mkPt, Sp.pt_map, Sp.map_pt,
          Sp.toRingHom_pt, RingHom.comp_id, RingHom.id_comp]
        congr 1
      have h2 : π1K.pt ((yK E).pt qK) = π1K.pt (ptP1K (some (((p.2 + l - 1 : ℕ) : ℤ) : Kbar))) := by
        rw [← Scheme.pt.pt_comp, yK_π1K, bcKπ_liftPtToK]
        exact (ProjectiveLine.π_pt_mkPt 0 _ _).symm
      apply Scheme.pt.ext
      apply ProjectiveLine.hom_ext
      · simpa only [Scheme.pt.hom_pt] using congrArg Scheme.pt.hom h2
      · have hsnd : p1KToQ ≫ prod.snd = prod.snd := ProjectiveLine.map_snd _
        have := congrArg (fun pt : P1Q.pt Kbar => pt.hom ≫ prod.snd) h1
        simpa only [Scheme.pt.hom_pt, Category.assoc, hsnd] using this
    have hu0 : IsUnit (qK.eval s0) := by
      rw [show qK.eval s0 = ((yK E).pt qK).eval (PSpace.relX (Sp Kbar) 0) from
        (Scheme.pt.eval_pt (yK E) qK _).symm, hyqK]
      exact (eval_relX_mkPt_zero (Sp.pt (RingHom.id Kbar)) _).1
    have hr : qK.eval s1 = (((p.2 + l - 1 : ℕ) : ℤ) : Kbar) * qK.eval s0 := by
      rw [show qK.eval s1 = ((yK E).pt qK).eval (PSpace.relX (Sp Kbar) 1) from
        (Scheme.pt.eval_pt (yK E) qK _).symm,
        show qK.eval s0 = ((yK E).pt qK).eval (PSpace.relX (Sp Kbar) 0) from
        (Scheme.pt.eval_pt (yK E) qK _).symm, hyqK]
      exact (eval_relX_mkPt_zero (Sp.pt (RingHom.id Kbar)) _).2.trans (mul_comm _ _)
    have hstk : s1 qK.support = (bcKπ E.c₀).spOs qK.support c * s0 qK.support := by
      apply (bcK E.c₀).toFn_injective qK.support
      rw [map_mul, (bcKπ E.c₀).toFn_spOs, (hs1 qK.support).toFn, (hs0 qK.support).toFn]
      have hy0 : (bcK E.c₀).atGen s0 ≠ 0 :=
        (hs0 qK.support).atGen_ne_zero ((isUnit_map_iff qK.evalOs _).mp hu0)
      have hdiv : (bcK E.c₀).atGen s1 = (bcKπ E.c₀).spFn c * (bcK E.c₀).atGen s0 := by
        have hy := yFnK_eq_div E
        rw [← hc] at hy
        exact ((eq_div_iff hy0).mp hy).symm
      rw [hdiv]; ring
    have hev_eq := congrArg qK.evalOs hstk
    rw [map_mul, ← Scheme.pt.eval_def, ← Scheme.pt.eval_def, hr] at hev_eq
    have hsp_eval : qK.evalOs ((bcKπ E.c₀).spOs qK.support c) = c := by
      have h1 := (bcKπ E.c₀).eval_spCoord c qK
      rw [bcKπ_liftPtToK] at h1
      simpa only [Scheme.pt.eval_def, Scheme.Hom.spOs_apply, Sp.toRingHom_pt,
        RingHom.id_apply] using h1
    rw [hsp_eval] at hev_eq
    exact hu0.mul_right_cancel hev_eq
  have h1 := heval p₁ hp₁
  have h2 := heval p₂ hp₂
  have heq_int : ((p₁.2 + l - 1 : ℕ) : ℤ) = ((p₂.2 + l - 1 : ℕ) : ℤ) := by
    exact_mod_cast (h1.trans h2.symm)
  have heq_nat : p₁.2 + l - 1 = p₂.2 + l - 1 := by exact_mod_cast heq_int
  have hl1 : 1 ≤ l := E.hl_pos
  exact hne (by omega)

/-- `(bcK E.c₀).Fn` is a curve function field (`Unbounded.Four.IsCurve`) over `Kbar`. -/
lemma isCurve_bcK (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    letI : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
    IsCurve (bcK E.c₀).Fn := by
  let : Algebra ℚ E.C₀.Fn := E.c₀.spFn.toAlgebra
  let : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
  have hx_nc : Nonconstant (xFnK E) := xFnK_nonconstant E hl hS
  have hx_tr : Transcendental Kbar (xFnK E) := hx_nc.transcendental
  obtain ⟨hgenQ, P, hP_ne, hP_zero⟩ := fnQ_generated_and_rel E hk hl hS
  have hgenK : IntermediateField.adjoin Kbar ({xFnK E, yFnK E} : Set (bcK E.c₀).Fn) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz := (bcK_fn_baseChange_props E).1 z
    refine IntermediateField.adjoin_le_iff.mpr ?_ hz
    rintro _ ⟨w, rfl⟩
    have hw : w ∈ IntermediateField.adjoin ℚ ({xFnQ E, yFnQ E} : Set E.C₀.Fn) := by
      rw [hgenQ]; trivial
    let φ : E.C₀.Fn →+* (bcK E.c₀).Fn := (bcKProj E.c₀).mapFn
    have hcomm : ∀ q : ℚ, φ (E.c₀.spFn q) = (bcKπ E.c₀).spFn (algebraMap ℚ Kbar q) := by
      intro q
      rw [← Scheme.Hom.spFn_comp, (isPullback_bcK E).w, Scheme.Hom.spFn_comp_map]
    let L : IntermediateField ℚ E.C₀.Fn :=
      { (IntermediateField.adjoin Kbar ({xFnK E, yFnK E} : Set (bcK E.c₀).Fn)).toSubfield.comap φ with
        algebraMap_mem' := fun q => by
          change φ (E.c₀.spFn q) ∈ IntermediateField.adjoin Kbar ({xFnK E, yFnK E} : Set (bcK E.c₀).Fn)
          rw [hcomm q]
          exact IntermediateField.algebraMap_mem _ (algebraMap ℚ Kbar q) }
    have hle : IntermediateField.adjoin ℚ ({xFnQ E, yFnQ E} : Set E.C₀.Fn) ≤ L := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      intro u hu
      rcases hu with rfl | rfl
      · exact IntermediateField.subset_adjoin _ _ (by simp [φ, xFnK])
      · exact IntermediateField.subset_adjoin _ _ (by simp [φ, yFnK])
    exact hle hw
  -- `yFnK E` is algebraic over `Kbar⟮xFnK E⟯` via `P`.
  let g_eval : Polynomial ℚ →+* Kbar⟮xFnK E⟯ :=
    Polynomial.eval₂RingHom ((algebraMap Kbar Kbar⟮xFnK E⟯).comp (algebraMap ℚ Kbar))
      ⟨xFnK E, IntermediateField.mem_adjoin_simple_self Kbar (xFnK E)⟩
  have hg_inj : Function.Injective g_eval := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hval : Polynomial.aeval (xFnK E) (p.map (algebraMap ℚ Kbar)) = 0 := by
      have h1 := congrArg (algebraMap Kbar⟮xFnK E⟯ (bcK E.c₀).Fn) hp
      rw [map_zero] at h1
      change (algebraMap Kbar⟮xFnK E⟯ (bcK E.c₀).Fn)
        (Polynomial.eval₂ ((algebraMap Kbar Kbar⟮xFnK E⟯).comp (algebraMap ℚ Kbar))
          ⟨xFnK E, _⟩ p) = 0 at h1
      rw [Polynomial.hom_eval₂] at h1
      have hcomp_alg : (algebraMap Kbar⟮xFnK E⟯ (bcK E.c₀).Fn).comp
          ((algebraMap Kbar Kbar⟮xFnK E⟯).comp (algebraMap ℚ Kbar)) =
          (algebraMap Kbar (bcK E.c₀).Fn).comp (algebraMap ℚ Kbar) := rfl
      rw [hcomp_alg] at h1
      simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using h1
    have hpK : p.map (algebraMap ℚ Kbar) = 0 :=
      (transcendental_iff_injective.mp hx_tr) (by simpa using hval)
    exact Polynomial.map_injective (algebraMap ℚ Kbar) (algebraMap ℚ Kbar).injective
      (by simpa using hpK)
  let Q : Polynomial Kbar⟮xFnK E⟯ := P.map g_eval
  have hQ_ne : Q ≠ 0 := by
    intro h0
    exact hP_ne (Polynomial.map_injective g_eval hg_inj (by simpa [Q] using h0))
  have hQ_zero : Polynomial.aeval (yFnK E) Q = 0 := by
    have hmap := congrArg (bcKProj E.c₀).mapFn hP_zero
    rw [map_zero] at hmap
    have hcomm : ∀ q : ℚ, (bcKProj E.c₀).mapFn (E.c₀.spFn q) =
        (bcKπ E.c₀).spFn (algebraMap ℚ Kbar q) := by
      intro q
      rw [← Scheme.Hom.spFn_comp, (isPullback_bcK E).w, Scheme.Hom.spFn_comp_map]
    -- Compare the two polynomial evaluations by induction on `P'`.
    have heq_all : ∀ P' : Polynomial (Polynomial ℚ),
        (bcKProj E.c₀).mapFn
          (Polynomial.aeval (yFnQ E) (P'.map (Polynomial.aeval (xFnQ E)).toRingHom)) =
        Polynomial.aeval (yFnK E) (P'.map g_eval) := by
      intro P'
      induction P' using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
      | monomial n p =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, map_mul, map_pow, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X]
        congr 1
        · induction p using Polynomial.induction_on' with
          | add a b ha hb => simp only [map_add, ha, hb]
          | monomial m c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul, map_pow,
              map_mul, map_pow]
            dsimp only [g_eval]
            rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
              Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_pow]
            change (bcKProj E.c₀).mapFn (E.c₀.spFn c) * (xFnK E) ^ m =
              (bcKπ E.c₀).spFn (algebraMap ℚ Kbar c) * (xFnK E) ^ m
            rw [hcomm c]
    exact (heq_all P).symm.trans hmap
  have hy_alg : IsAlgebraic Kbar⟮xFnK E⟯ (yFnK E) := ⟨Q, hQ_ne, hQ_zero⟩
  have htop : (Kbar⟮xFnK E⟯)⟮yFnK E⟯ = (⊤ : IntermediateField Kbar⟮xFnK E⟯ (bcK E.c₀).Fn) := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin Kbar ({xFnK E, yFnK E} : Set (bcK E.c₀).Fn) := by
      rw [hgenK]; trivial
    have hle : IntermediateField.adjoin Kbar ({xFnK E, yFnK E} : Set (bcK E.c₀).Fn) ≤
        ((Kbar⟮xFnK E⟯)⟮yFnK E⟯).restrictScalars Kbar := by
      rw [IntermediateField.adjoin_le_iff]
      intro u hu
      rcases hu with rfl | rfl
      · exact IntermediateField.algebraMap_mem ((Kbar⟮xFnK E⟯)⟮yFnK E⟯)
          ⟨xFnK E, IntermediateField.mem_adjoin_simple_self Kbar (xFnK E)⟩
      · exact IntermediateField.mem_adjoin_simple_self Kbar⟮xFnK E⟯ (yFnK E)
    exact hle hz
  have hfin_adjoin : Module.Finite Kbar⟮xFnK E⟯ ((Kbar⟮xFnK E⟯)⟮yFnK E⟯) :=
    IntermediateField.adjoin.finiteDimensional hy_alg.isIntegral
  have hfin : Module.Finite Kbar⟮xFnK E⟯ (bcK E.c₀).Fn := by
    let e := IntermediateField.topEquiv (F := Kbar⟮xFnK E⟯) (E := (bcK E.c₀).Fn)
    rw [← htop] at e
    exact Module.Finite.equiv e.toLinearEquiv
  exact ⟨⟨xFnK E, hx_nc, hfin⟩⟩

/-! #### Closed points of a smooth projective curve over `Kbar` ↔ places of its function field -/

section SmoothCurvePlaces

variable {X : Scheme.{0}} [IsIntegral X] (πX : X ⟶ Sp Kbar)
  [IsProjective πX] [SmoothOfRelativeDimension 1 πX]

omit [IsProjective πX] in
include πX in
private lemma dim_smoothCurve : topologicalKrullDim X = 1 := by
  obtain ⟨_, hr⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
    (inferInstance : SmoothOfRelativeDimension 1 πX)
  simpa using (show Numerical.Pure πX 1 from hr).dim

omit [IsProjective πX] in
include πX in
private lemma genericPoint_not_closed : ¬ IsClosed ({genericPoint X} : Set X) := by
  intro hcl
  have hsub : Subsingleton X := by
    refine ⟨fun a b => ?_⟩
    have ha : a = genericPoint X :=
      Set.mem_singleton_iff.mp ((genericPoint_specializes a).mem_closed hcl rfl)
    have hb : b = genericPoint X :=
      Set.mem_singleton_iff.mp ((genericPoint_specializes b).mem_closed hcl rfl)
    exact ha.trans hb.symm
  have h0 : topologicalKrullDim X ≤ 0 := topologicalKrullDim_zero_of_discreteTopology X
  rw [dim_smoothCurve πX] at h0
  exact not_le_of_gt (by decide : (0 : WithBot ℕ∞) < 1) h0

omit [IsProjective πX] in
private lemma closedPoint_valSub_ne_top (p : closedPoints X) :
    letI : IsDomain (X.Os p.1) := inferInstanceAs (IsDomain (X.presheaf.stalk p.1))
    letI : ValuationRing (X.Os p.1) :=
      OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.valuation_stalk πX p.1
    ({ toSubring := X.fnLocal p.1
       mem_or_inv_mem' := fun z => ValuationRing.isInteger_or_isInteger (X.Os p.1) z } :
      ValuationSubring X.Fn) ≠ ⊤ := by
  intro htop
  -- If `X.fnLocal p.1 = ⊤`, then `X.Os p.1 ≃+* X.Fn` is a field, so `p.1 = genericPoint X`,
  -- contradicting `p.2 : IsClosed {p.1}`.
  have : IsDomain (X.Os p.1) := inferInstanceAs (IsDomain (X.presheaf.stalk p.1))
  have hunit_all : ∀ a : X.Os p.1, a ≠ 0 → IsUnit a := by
    intro a ha
    have hinv_mem : (X.toFn p.1 a)⁻¹ ∈ X.fnLocal p.1 := by
      have : (X.toFn p.1 a)⁻¹ ∈ (⊤ : ValuationSubring X.Fn) := trivial
      rwa [← htop] at this
    obtain ⟨b, hb⟩ := hinv_mem
    have hmul : a * b = 1 := X.toFn_injective p.1 (by
      rw [map_mul, map_one, hb, mul_inv_cancel₀ ((map_ne_zero_iff _ (X.toFn_injective p.1)).mpr ha)])
    exact ⟨⟨a, b, hmul, mul_comm a b ▸ hmul⟩, rfl⟩
  -- A stalk that is a field implies `X.Os p.1` has no nonzero non-units, hence `p.1 = genericPoint X`.
  have hgen_eq : p.1 = genericPoint X := by
    obtain ⟨_, ⟨U', hU_aff', rfl⟩, hpU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p.1) isOpen_univ
    let U : X.Opens := U'
    have hU_aff : IsAffineOpen U := hU_aff'
    have hgenU : genericPoint X ∈ U :=
      ((genericPoint_spec X).specializes (y := p.1) trivial).mem_open U.isOpen hpU
    let q : PrimeSpectrum Γ(X, U) := hU_aff.primeIdealOf ⟨p.1, hpU⟩
    let q0 : PrimeSpectrum Γ(X, U) := hU_aff.primeIdealOf ⟨genericPoint X, hgenU⟩
    have hle : q0.asIdeal ≤ q.asIdeal := by
      have hsp : (⟨genericPoint X, hgenU⟩ : (U : Scheme)) ⤳ ⟨p.1, hpU⟩ :=
        U.ι.isOpenEmbedding.specializes_iff.mp (genericPoint_specializes p.1)
      exact (PrimeSpectrum.le_iff_specializes q0 q).mpr (hsp.map hU_aff.isoSpec.hom.continuous)
    have hq_bot : q.asIdeal = ⊥ := by
      rw [eq_bot_iff]
      intro r hr
      have hgerm_nu : ¬ IsUnit (X.germOs U p.1 hpU r) := by
        have hq_eq : q = Spec.map (X.presheaf.germ U p.1 hpU) (IsLocalRing.closedPoint (X.Os p.1)) :=
          hU_aff.primeIdealOf_eq_map_closedPoint ⟨p.1, hpU⟩
        rw [hq_eq] at hr
        exact hr
      have hgerm0 : X.germOs U p.1 hpU r = 0 := by
        by_contra hne
        exact hgerm_nu (hunit_all _ hne)
      have : Nonempty U := ⟨⟨p.1, hpU⟩⟩
      let : Algebra Γ(X, U) X.Fn := (algebraMap Γ(X, U) X.functionField).toAlgebra
      have : IsFractionRing Γ(X, U) X.Fn :=
        AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X U hU_aff
      have hfn0 : algebraMap Γ(X, U) X.Fn r = 0 := by
        change (X.germToFunctionField U).hom r = 0
        have htoFn_g : X.toFn p.1 (X.germOs U p.1 hpU r) = (X.germToFunctionField U).hom r :=
          X.algebraMap_germ_eq_germToFunctionField hpU r
        rw [← htoFn_g, hgerm0, map_zero]
        rfl
      exact (IsFractionRing.injective Γ(X, U) X.Fn) (by simpa using hfn0)
    have hq0_eq : q0 = q := PrimeSpectrum.ext (le_antisymm hle (hq_bot ▸ bot_le))
    have hU_eq : (⟨genericPoint X, hgenU⟩ : U) = ⟨p.1, hpU⟩ :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso hU_aff.isoSpec)).injective hq0_eq
    exact (congrArg Subtype.val hU_eq).symm
  exact genericPoint_not_closed πX (hgen_eq ▸ p.2)

/-- Bijection between closed points of a smooth projective integral curve `X / Kbar` and
places of its function field `X.Fn`, identifying `X.fnLocal p` with `P.O`. -/
lemma exists_closedPoints_equiv_place
    (hcurve : letI : Algebra Kbar X.Fn := πX.spFn.toAlgebra; IsCurve X.Fn) :
    letI : Algebra Kbar X.Fn := πX.spFn.toAlgebra
    ∃ e : closedPoints X ≃ Place X.Fn,
      ∀ (p : closedPoints X) (z : X.Fn), (e p).Reg z ↔ z ∈ X.fnLocal p.1 := by
  let : Algebra Kbar X.Fn := πX.spFn.toAlgebra
  have : IsCurve X.Fn := hcurve
  have : FunctionFieldTheory := functionFieldTheory
  have : IsProper πX := IsProjective.isProper πX
  have : Smooth πX := SmoothOfRelativeDimension.smooth 1 πX
  have : IsSeparated πX := inferInstance
  -- Forward map: each closed point `p` has DVR `X.fnLocal p`, giving a place via `place_of_not_top`.
  have hfwd : ∀ p : closedPoints X, ∃ P : Place X.Fn, ∀ z : X.Fn, P.Reg z ↔ z ∈ X.fnLocal p.1 := by
    intro p
    have : IsDomain (X.Os p.1) := inferInstanceAs (IsDomain (X.presheaf.stalk p.1))
    have : ValuationRing (X.Os p.1) :=
      OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.valuation_stalk πX p.1
    let V : ValuationSubring X.Fn :=
      { toSubring := X.fnLocal p.1
        mem_or_inv_mem' := fun z => ValuationRing.isInteger_or_isInteger (X.Os p.1) z }
    exact place_of_not_top V (closedPoint_valSub_ne_top πX p) (fun a => πX.spFn_mem p.1 a)
  choose toPlace htoPlace using hfwd
  have hbij : Function.Bijective toPlace := by
    constructor
    · -- Injectivity via valuative criterion of separatedness `πX.existsUnique_val`.
      intro p q hpq
      have hloc_eq : X.fnLocal p.1 = X.fnLocal q.1 := by
        ext z
        rw [← htoPlace p z, hpq, htoPlace q z]
      have : IsDomain (X.Os p.1) := inferInstanceAs (IsDomain (X.presheaf.stalk p.1))
      have : ValuationRing (X.Os p.1) :=
        OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.valuation_stalk πX p.1
      let V : ValuationSubring X.Fn :=
        { toSubring := X.fnLocal p.1
          mem_or_inv_mem' := fun z => ValuationRing.isInteger_or_isInteger (X.Os p.1) z }
      let ep : X.Os p.1 ≃+* V :=
        RingEquiv.ofBijective ((X.toFn p.1).codRestrict V.toSubring fun a => X.toFn_mem p.1 a)
          ⟨fun a b h => X.toFn_injective p.1 (congrArg Subtype.val h),
            fun ⟨z, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
      let eq_q : X.Os q.1 ≃+* V :=
        RingEquiv.ofBijective ((X.toFn q.1).codRestrict V.toSubring fun a => by
          change X.toFn q.1 a ∈ X.fnLocal p.1
          rw [hloc_eq]
          exact X.toFn_mem q.1 a)
          ⟨fun a b h => X.toFn_injective q.1 (congrArg Subtype.val h),
            fun ⟨z, hz⟩ => by
              have hz' : z ∈ X.fnLocal q.1 := by rw [← hloc_eq]; exact hz
              obtain ⟨a, ha⟩ := hz'
              exact ⟨a, Subtype.ext ha⟩⟩
      let xp : X.pt V := (X.ptOs p.1).map ep.toRingHom
      let xq : X.pt V := (X.ptOs q.1).map eq_q.toRingHom
      have hxp_gen : xp.map (algebraMap V X.Fn) = X.ptFn := by
        rw [Scheme.pt.map_map]
        have hcomp : (algebraMap V X.Fn).comp ep.toRingHom = X.toFn p.1 := by
          ext a; rfl
        rw [hcomp, X.map_toFn p.1]
      have hxq_gen : xq.map (algebraMap V X.Fn) = X.ptFn := by
        rw [Scheme.pt.map_map]
        have hcomp : (algebraMap V X.Fn).comp eq_q.toRingHom = X.toFn q.1 := by
          ext a; rfl
        rw [hcomp, X.map_toFn q.1]
      have hu := πX.existsUnique_val (Sp.pt (πX.spFn.codRestrict V (fun a => πX.spFn_mem p.1 a)))
        X.ptFn (by rw [πX.pt_ptFn_sp, Sp.pt_map]; rfl)
      have hxp_sp : πX.pt xp = Sp.pt (πX.spFn.codRestrict V (fun a => πX.spFn_mem p.1 a)) := by
        rw [Scheme.pt.pt_map, πX.pt_ptOs_sp, Sp.pt_map]
        congr 1; ext a; exact πX.toFn_spOs p.1 a
      have hxq_sp : πX.pt xq = Sp.pt (πX.spFn.codRestrict V (fun a => πX.spFn_mem p.1 a)) := by
        rw [Scheme.pt.pt_map, πX.pt_ptOs_sp, Sp.pt_map]
        congr 1; ext a; exact πX.toFn_spOs q.1 a
      have hx_eq : xp = xq :=
        (hu.unique ⟨hxp_sp, hxp_gen⟩ ⟨hxq_sp, hxq_gen⟩)
      have hsupp : p.1 = q.1 := by
        have : IsLocalHom ep.toRingHom := ⟨fun a ha => by simpa using ha.map ep.symm.toRingHom⟩
        have : IsLocalHom eq_q.toRingHom := ⟨fun a ha => by simpa using ha.map eq_q.symm.toRingHom⟩
        have h1 : xp.support = p.1 := by
          rw [Scheme.pt.support_map, Scheme.pt.support_ptOs]
        have h2 : xq.support = q.1 := by
          rw [Scheme.pt.support_map, Scheme.pt.support_ptOs]
        rw [← h1, hx_eq, h2]
      exact Subtype.ext hsupp
    · -- Surjectivity via valuative criterion of properness `πX.extends_ptFn`.
      intro P
      obtain ⟨z, hz⟩ := πX.extends_ptFn P.valSub (fun a => by
        rw [P.mem_valSub]; exact P.reg_algebraMap a)
      have hloc_le : X.fnLocal z.support ≤ P.valSub.toSubring := by
        have heq : (algebraMap P.valSub X.Fn).comp z.evalOs = X.toFn z.support := by
          apply X.ptOs_map_injective
          rw [← Scheme.pt.map_map, z.ptOs_map_evalOs, hz, X.map_toFn]
        rintro _ ⟨a, rfl⟩
        rw [← heq]
        exact (z.evalOs a).property
      have hz_closed : z.support ∈ closedPoints X := by
        by_contra hnc
        have hne_gen : z.support ≠ genericPoint X := by
          intro hgen
          -- If `z.support = genericPoint X`, then `X.fnLocal (genericPoint X) = ⊤ ≤ P.valSub`.
          apply P.valSub_ne_top
          rw [eq_top_iff]
          intro w _
          have hw : w ∈ X.fnLocal z.support := by
            rw [hgen]; exact ⟨w, X.toFn_genericPoint w⟩
          exact hloc_le hw
        have hcl_ne : closure ({z.support} : Set X) ≠ Set.univ := fun he =>
          hne_gen (IsGenericPoint.eq he (genericPoint_spec X))
        have hcl_pt := (Lang.curve_finite πX isClosed_closure hcl_ne).2 (subset_closure rfl)
        exact hnc hcl_pt
      refine ⟨⟨z.support, hz_closed⟩, ?_⟩
      exact Place.ext_of_reg_imp fun w hw => hloc_le ((htoPlace ⟨z.support, hz_closed⟩ w).mp hw)
  exact ⟨Equiv.ofBijective toPlace hbij, htoPlace⟩

omit [IsProjective πX] [SmoothOfRelativeDimension 1 πX] in
/-- On a smooth projective curve over `Kbar`, the stalk length of `R ⧸ (a)` at a closed point `p`
equals the place order `(e p).ord (X.toFn p a)`. -/
lemma length_quotient_eq_ord
    (_hcurve : letI : Algebra Kbar X.Fn := πX.spFn.toAlgebra; IsCurve X.Fn) :
    letI : Algebra Kbar X.Fn := πX.spFn.toAlgebra
    ∀ (e : closedPoints X ≃ Place X.Fn)
      (_he : ∀ (p : closedPoints X) (z : X.Fn), (e p).Reg z ↔ z ∈ X.fnLocal p.1)
      (p : closedPoints X) {a : X.Os p.1}, a ≠ 0 →
      (Module.length (X.Os p.1) (X.Os p.1 ⧸ Ideal.span {a})).toNat =
        ((e p).ord (X.toFn p.1 a)).toNat := by
  let : Algebra Kbar X.Fn := πX.spFn.toAlgebra
  intro e he p a ha
  let R := X.Os p.1
  let P := e p
  have : IsDomain R := inferInstanceAs (IsDomain (X.presheaf.stalk p.1))
  -- Construct a uniformizer `ϖ : R` with `P.ord (X.toFn p.1 ϖ) = 1`.
  obtain ⟨zϖ, hzϖ_ne, hzϖ_ord⟩ := P.exists_ord_eq 1
  have hzϖ_mem : zϖ ∈ X.fnLocal p.1 := (he p zϖ).mp (by rw [Place.Reg, hzϖ_ord]; omega)
  obtain ⟨ϖ, hϖ⟩ := hzϖ_mem
  have hϖ_ord : P.ord (X.toFn p.1 ϖ) = 1 := hϖ.symm ▸ hzϖ_ord
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by
    rw [h0, map_zero, P.ord_zero] at hϖ_ord; omega
  have hunit_iff : ∀ r : R, IsUnit r ↔ r ≠ 0 ∧ P.ord (X.toFn p.1 r) = 0 := by
    intro r
    constructor
    · intro hu
      have hr0 : r ≠ 0 := hu.ne_zero
      have hge : 0 ≤ P.ord (X.toFn p.1 r) := (he p _).mpr (X.toFn_mem p.1 r)
      have hle : P.ord (X.toFn p.1 r) ≤ 0 := by
        rw [← P.reg_inv_iff]
        exact (he p _).mpr (X.toFn_inv_mem hu)
      exact ⟨hr0, le_antisymm hle hge⟩
    · rintro ⟨hr0, hord0⟩
      have hinv : (X.toFn p.1 r)⁻¹ ∈ X.fnLocal p.1 :=
        (he p _).mp (P.reg_inv_iff.mpr hord0.le)
      obtain ⟨b, hb⟩ := hinv
      have hmul : r * b = 1 := X.toFn_injective p.1 (by
        rw [map_mul, map_one, hb,
          mul_inv_cancel₀ ((map_ne_zero_iff _ (X.toFn_injective p.1)).mpr hr0)])
      exact ⟨⟨r, b, hmul, mul_comm r b ▸ hmul⟩, rfl⟩
  have hspan_max : Ideal.span ({ϖ} : Set R) = IsLocalRing.maximalIdeal R := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal]
      intro hu
      have := (hunit_iff ϖ).mp hu
      omega
    · intro r hr
      by_cases hr0 : r = 0
      · rw [hr0]; exact Ideal.zero_mem _
      have hnu : ¬ IsUnit r := hr
      have hge : 0 ≤ P.ord (X.toFn p.1 r) := (he p _).mpr (X.toFn_mem p.1 r)
      have hpos : 0 < P.ord (X.toFn p.1 r) := by
        rcases hge.eq_or_lt with h0 | hlt
        · exact (hnu ((hunit_iff r).mpr ⟨hr0, h0.symm⟩)).elim
        · exact hlt
      have hdiv_reg : P.Reg (X.toFn p.1 r / X.toFn p.1 ϖ) := by
        rw [P.reg_div_iff ((map_ne_zero_iff _ (X.toFn_injective p.1)).mpr hr0)
          ((map_ne_zero_iff _ (X.toFn_injective p.1)).mpr hϖ_ne), hϖ_ord]
        omega
      obtain ⟨c, hc⟩ := (he p _).mp hdiv_reg
      rw [Ideal.mem_span_singleton]
      refine ⟨c, X.toFn_injective p.1 ?_⟩
      rw [map_mul, hc, mul_div_cancel₀ _ ((map_ne_zero_iff _ (X.toFn_injective p.1)).mpr hϖ_ne)]
  have hlen_pow : ∀ m : ℕ, Module.length R (R ⧸ Ideal.span ({ϖ ^ m} : Set R)) = (m : ℕ∞) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Ideal.span_singleton_one]
      have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
      simp
    | succ m ih =>
      -- Short exact sequence `0 → R ⧸ (ϖ) → R ⧸ (ϖ^(m+1)) → R ⧸ (ϖ^m) → 0`
      let I1 : Ideal R := Ideal.span {ϖ}
      let Im : Ideal R := Ideal.span {ϖ ^ m}
      let Im1 : Ideal R := Ideal.span {ϖ ^ (m + 1)}
      have hle_m : Im1 ≤ Im := Ideal.span_singleton_le_span_singleton.mpr ⟨ϖ, pow_succ ϖ m⟩
      let g : (R ⧸ Im1) →ₗ[R] (R ⧸ Im) := Submodule.factor hle_m
      have hg_surj : Function.Surjective g := Submodule.factor_surjective hle_m
      let mul_m : R →ₗ[R] (R ⧸ Im1) :=
        (Ideal.Quotient.mkₐ R Im1).toLinearMap.comp (LinearMap.mulLeft R (ϖ ^ m))
      have hker_mul : I1 ≤ LinearMap.ker mul_m := by
        rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
        change Ideal.Quotient.mk Im1 (ϖ ^ m * ϖ) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, ← pow_succ]
        exact Ideal.subset_span (Set.mem_singleton _)
      let f : (R ⧸ I1) →ₗ[R] (R ⧸ Im1) := Submodule.liftQ I1 mul_m hker_mul
      have hf_inj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk Im1 (ϖ ^ m * r) = 0 at hq
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
        obtain ⟨c, hc⟩ := hq
        rw [pow_succ, mul_assoc] at hc
        have hr : r = ϖ * c := mul_left_cancel₀ (pow_ne_zero m hϖ_ne) hc
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨c, hr⟩
      have hexact : Function.Exact f g := by
        intro q
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk Im r = 0 ↔ ∃ u, f u = Ideal.Quotient.mk Im1 r
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨c, rfl⟩
          exact ⟨Ideal.Quotient.mk I1 c, rfl⟩
        · rintro ⟨u, hu⟩
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective u
          change Ideal.Quotient.mk Im1 (ϖ ^ m * c) = Ideal.Quotient.mk Im1 r at hu
          rw [Ideal.Quotient.eq] at hu
          obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hu
          refine ⟨c - ϖ * d, ?_⟩
          have : r = ϖ ^ m * c - ϖ ^ (m + 1) * d := by
            linear_combination -hd
          rw [this, pow_succ]; ring
      have hlen_I1 : Module.length R (R ⧸ I1) = 1 := by
        have : I1.IsMaximal := by
          dsimp only [I1]; rw [hspan_max]; exact IsLocalRing.maximalIdeal.isMaximal R
        let : Field (R ⧸ I1) := Ideal.Quotient.field I1
        rw [Module.length_eq_of_surjective (R := R ⧸ I1) Ideal.Quotient.mk_surjective]
        simp
      rw [Module.length_eq_add_of_exact f g hf_inj hg_surj hexact, hlen_I1, ih, Nat.cast_succ,
        add_comm]
  let n : ℕ := (P.ord (X.toFn p.1 a)).toNat
  have ha_ge : 0 ≤ P.ord (X.toFn p.1 a) := (he p _).mpr (X.toFn_mem p.1 a)
  have hn_eq : (n : ℤ) = P.ord (X.toFn p.1 a) := Int.toNat_of_nonneg ha_ge
  have hratio_ord : P.ord (X.toFn p.1 a / X.toFn p.1 (ϖ ^ n)) = 0 := by
    rw [P.ord_div ((map_ne_zero_iff _ (X.toFn_injective p.1)).mpr ha)
      ((map_ne_zero_iff _ (X.toFn_injective p.1)).mpr (pow_ne_zero n hϖ_ne)),
      map_pow, P.ord_pow, hϖ_ord, mul_one, ← hn_eq, sub_self]
  obtain ⟨u, hu⟩ := (he p _).mp (show P.Reg (X.toFn p.1 a / X.toFn p.1 (ϖ ^ n)) by
    rw [Place.Reg, hratio_ord])
  have hu_unit : IsUnit u := (hunit_iff u).mpr ⟨fun h0 => by
    rw [h0, map_zero] at hu
    exact div_ne_zero ((map_ne_zero_iff _ (X.toFn_injective p.1)).mpr ha)
      ((map_ne_zero_iff _ (X.toFn_injective p.1)).mpr (pow_ne_zero n hϖ_ne)) hu.symm,
    by rw [hu, hratio_ord]⟩
  have ha_eq : a = ϖ ^ n * u := X.toFn_injective p.1 (by
    rw [map_mul, hu,
      mul_div_cancel₀ _ ((map_ne_zero_iff _ (X.toFn_injective p.1)).mpr (pow_ne_zero n hϖ_ne))])
  have hspan_eq : Ideal.span ({a} : Set R) = Ideal.span ({ϖ ^ n} : Set R) := by
    rw [ha_eq, Ideal.span_singleton_mul_right_unit hu_unit]
  rw [hspan_eq, hlen_pow n, ENat.toNat_natCast]

include πX in
private lemma stalk_boundaryIdeal_eq_maximalIdeal {D : Set X} (hD_closed : IsClosed D)
    (hD_ne : D ≠ Set.univ) {x : X} (hx : x ∈ D) :
    (boundaryIdeal D).stalk x = IsLocalRing.maximalIdeal (X.Os x) := by
  have : Smooth πX := SmoothOfRelativeDimension.smooth 1 πX
  have hSNC : SNC πX D := Lang.curve_snc πX hD_closed hD_ne
  have hcart : (boundaryIdeal D).IsCartier := hSNC.isCartier
  have hcuts := cuts_boundary hcart
  have : IsDomain (X.Os x) := inferInstanceAs (IsDomain (X.presheaf.stalk x))
  have hval : ValuationRing (X.Os x) :=
    OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.valuation_stalk πX x
  have : LocallyOfFiniteType πX := inferInstance
  have : IsProper πX := IsProjective.isProper πX
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType πX
  have : IsNoetherianRing (X.Os x) :=
    inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))
  set I := (boundaryIdeal D).stalk x
  have hI_ne_top : I ≠ ⊤ :=
    (Scheme.IdealSheafData.mem_support_iff_stalk_ne_top _).mp
      ((mem_support_boundaryIdeal hD_closed).mpr hx)
  have hI_ne_bot : I ≠ ⊥ := by
    change (boundaryIdeal D).stalk x ≠ ⊥
    rw [hcuts.stalk x]
    intro hbot
    exact (nonZeroDivisors.ne_zero (hcuts.regular hcart x)) (Ideal.span_singleton_eq_bot.mp hbot)
  have hI_rad : I.radical = I := by
    obtain ⟨y, rfl⟩ := (boundaryIdeal D).range_subschemeι.ge
      ((mem_support_boundaryIdeal hD_closed).mpr hx)
    have : IsReduced (boundaryIdeal D).subscheme := reduced_boundaryIdeal D
    have : IsReduced ((boundaryIdeal D).subscheme.Os y) :=
      inferInstanceAs (IsReduced ((boundaryIdeal D).subscheme.presheaf.stalk y))
    have hker : RingHom.ker ((boundaryIdeal D).subschemeι.mapOs y) = I :=
      Scheme.IdealSheafData.ker_mapOs_subschemeι (boundaryIdeal D) y
    rw [← hker]
    ext r
    simp only [Ideal.mem_radical_iff, RingHom.mem_ker]
    exact ⟨fun ⟨n, hn⟩ => IsReduced.eq_zero _ ⟨n, by rwa [← map_pow]⟩,
      fun h0 => ⟨1, by simpa using h0⟩⟩
  have hnf : ¬ IsField (X.Os x) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq]
    intro hM
    exact hI_ne_bot (le_bot_iff.mp (hM ▸ IsLocalRing.le_maximalIdeal hI_ne_top))
  have hpow : ∀ (J : Ideal (X.Os x)), J ≠ ⊥ → ∃ n : ℕ, J = IsLocalRing.maximalIdeal (X.Os x) ^ n :=
    ((IsDiscreteValuationRing.TFAE (X.Os x) hnf).out 2 7).mp hval
  obtain ⟨n, hn⟩ := hpow I hI_ne_bot
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, pow_zero, Ideal.one_eq_top] at hn
    exact hI_ne_top hn
  rw [← hI_rad, hn, Ideal.radical_pow _ hn_pos.ne',
    (IsLocalRing.maximalIdeal.isMaximal (X.Os x)).isPrime.radical]

include πX in
/-- On a smooth projective integral curve over `Kbar`, the degree of `boundaryLine D` for any
proper closed set `D ⊊ X` equals `D.ncard`. -/
lemma degree_boundaryLine_eq_ncard {D : Set X} (hD_closed : IsClosed D) (hD_ne : D ≠ Set.univ) :
    Numerical.degree (boundaryLine D) = (D.ncard : ℤ) := by
  have : Smooth πX := SmoothOfRelativeDimension.smooth 1 πX
  have : IsProper πX := IsProjective.isProper πX
  have hSNC : SNC πX D := Lang.curve_snc πX hD_closed hD_ne
  have hcart : (boundaryIdeal D).IsCartier := hSNC.isCartier
  have hcuts := cuts_boundary hcart
  have hD_fin : D.Finite := (Lang.curve_finite πX hD_closed hD_ne).1
  have hD_cl : D ⊆ closedPoints X := (Lang.curve_finite πX hD_closed hD_ne).2
  have hne : boundarySection D ≠ 0 := by
    intro h0
    have hgen_not : genericPoint X ∉ D := fun h => genericPoint_not_closed πX (hD_cl h)
    have hu : IsUnit (boundarySection D (genericPoint X)) :=
      (isUnit_boundarySection hD_closed hcart).mpr hgen_not
    rw [h0] at hu
    exact not_isUnit_zero hu
  rw [Numerical.degree_eq_zeros πX (dim_smoothCurve πX) hcuts.reg hne]
  -- At each `x ∈ D`, `vanishing (boundarySection D) x = 1`; outside `D`, it is `0`.
  have hvan : ∀ x : X, (Numerical.vanishing (boundarySection D) x).toNat =
      if x ∈ D then 1 else 0 := by
    intro x
    by_cases hx : x ∈ D
    · simp only [hx, ↓reduceIte]
      unfold Numerical.vanishing
      rw [← hcuts.stalk x, stalk_boundaryIdeal_eq_maximalIdeal πX hD_closed hD_ne hx]
      have : (IsLocalRing.maximalIdeal (X.Os x)).IsMaximal :=
        IsLocalRing.maximalIdeal.isMaximal (X.Os x)
      let : Field (X.Os x ⧸ IsLocalRing.maximalIdeal (X.Os x)) :=
        Ideal.Quotient.field (IsLocalRing.maximalIdeal (X.Os x))
      rw [Module.length_eq_of_surjective (R := X.Os x ⧸ IsLocalRing.maximalIdeal (X.Os x))
        Ideal.Quotient.mk_surjective]
      simp
    · simp only [hx, ↓reduceIte]
      have hu : IsUnit (boundarySection D x) :=
        (isUnit_boundarySection hD_closed hcart).mpr hx
      rw [(Numerical.vanishing_eq_zero x).mpr hu]
      rfl
  unfold Numerical.zeros
  change ((∑ᶠ x : X, (Numerical.vanishing (boundarySection D) x).toNat : ℕ) : ℤ) = _
  rw [finsum_congr hvan, finsum_eq_sum_of_support_subset _ (s := hD_fin.toFinset)]
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℕ)) fun x hx => by simp [hD_fin.mem_toFinset.mp hx]]
    simp [Set.ncard_eq_toFinset_card D hD_fin]
  · intro x hx
    rw [Finset.mem_coe, hD_fin.mem_toFinset]
    by_contra hnx
    simp [hnx] at hx

end SmoothCurvePlaces

private lemma isUnit_sub_of_isUnit_of_not_isUnit {R : Type*} [CommRing R] [IsLocalRing R]
    {a b : R} (ha : IsUnit a) (hb : ¬ IsUnit b) : IsUnit (a - b) := by
  by_contra h
  have h1 : a - b ∈ IsLocalRing.maximalIdeal R := h
  have h2 : b ∈ IsLocalRing.maximalIdeal R := hb
  have h3 : a ∈ IsLocalRing.maximalIdeal R := by simpa using Ideal.add_mem _ h1 h2
  exact h3 ha

private lemma range_infty_P1K :
    Set.range (ProjectiveLine.infty (Sp Kbar)) = {(ptP1K none).support} := by
  have hpt : (ProjectiveLine.infty (Sp Kbar)).pt (Sp.pt (RingHom.id Kbar)) = ptP1K none :=
    ProjectiveLine.center_pt 1 (Sp.pt (RingHom.id Kbar))
  have hsupp : ProjectiveLine.infty (Sp Kbar) (Sp.pt (RingHom.id Kbar)).support =
      (ptP1K none).support := by
    rw [← Scheme.pt.support_pt, hpt]
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    rw [Subsingleton.elim w (Sp.pt (RingHom.id Kbar)).support, hsupp]; rfl
  · rintro rfl
    exact ⟨(Sp.pt (RingHom.id Kbar)).support, hsupp⟩

/-- Pointwise evaluation of `xK E` matches the place value `(e p).value (xFnK E)`. -/
lemma place_value_xFnK_iff (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    letI : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
    ∀ (e : closedPoints (bcK E.c₀) ≃ Place (bcK E.c₀).Fn),
      (∀ (p : closedPoints (bcK E.c₀)) (z : (bcK E.c₀).Fn),
        (e p).Reg z ↔ z ∈ (bcK E.c₀).fnLocal p.1) →
      ∀ (p : closedPoints (bcK E.c₀)) (a : Option Kbar),
        (e p).value (xFnK E) = a ↔ xK E p.1 = (ptP1K a).support := by
  let : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
  intro e he p a
  have : IsCurve (bcK E.c₀).Fn := isCurve_bcK E hk hl hS
  have : FunctionFieldTheory := functionFieldTheory
  let s0 := (xK E).rawMap (PSpace.relX (Sp Kbar) 0)
  let s1 := (xK E).rawMap (PSpace.relX (Sp Kbar) 1)
  let L := (xK E).lineMap O1_P1K
  have hs0 : L.Reg s0 := (PSpace.reg_relX (Sp Kbar) 0).pull (xK E)
  have hs1 : L.Reg s1 := (PSpace.reg_relX (Sp Kbar) 1).pull (xK E)
  have hgen : IsUnit (s0 p.1) ∨ IsUnit (s1 p.1) := by
    obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart (xK E p.1)
    fin_cases i
    · exact Or.inl (((xK E).isUnit_rawMap _ p.1).mpr ((PSpace.isUnit_relX (Sp Kbar) 0 _).mpr hi))
    · exact Or.inr (((xK E).isUnit_rawMap _ p.1).mpr ((PSpace.isUnit_relX (Sp Kbar) 1 _).mpr hi))
  have hx_ratio : xFnK E =
      (bcK E.c₀).toFn p.1 (s1 p.1) / (bcK E.c₀).toFn p.1 (s0 p.1) := by
    rw [xFnK_eq_div, (hs1 p.1).toFn, (hs0 p.1).toFn,
      mul_div_mul_left _ _ (L.coeff_ne_zero p.1)]
  have hord_unit : ∀ r : (bcK E.c₀).Os p.1,
      IsUnit r → (e p).ord ((bcK E.c₀).toFn p.1 r) = 0 := by
    intro r hu
    exact le_antisymm ((e p).reg_inv_iff.mp ((he p _).mpr ((bcK E.c₀).toFn_inv_mem hu)))
      ((he p _).mpr ((bcK E.c₀).toFn_mem p.1 r))
  have hord_nonunit : ∀ r : (bcK E.c₀).Os p.1, r ≠ 0 →
      ¬ IsUnit r → 0 < (e p).ord ((bcK E.c₀).toFn p.1 r) := by
    intro r hr0 hnu
    have hge : 0 ≤ (e p).ord ((bcK E.c₀).toFn p.1 r) := (he p _).mpr ((bcK E.c₀).toFn_mem p.1 r)
    rcases hge.eq_or_lt with h0 | hlt
    · exfalso
      obtain ⟨b, hb⟩ := (he p _).mp ((e p).reg_inv_iff.mpr h0.symm.le)
      have hmul : r * b = 1 := (bcK E.c₀).toFn_injective p.1 (by
        rw [map_mul, map_one, hb,
          mul_inv_cancel₀ ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hr0)])
      exact hnu ⟨⟨r, b, hmul, mul_comm r b ▸ hmul⟩, rfl⟩
    · exact hlt
  have hs0_ne : s0 p.1 ≠ 0 := by
    intro h0
    have hgen0 : (bcK E.c₀).atGen s0 = 0 := by
      have := (hs0 p.1).toFn
      rw [h0, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (L.coeff_ne_zero p.1)
    have hx0 : xFnK E = 0 := by rw [xFnK_eq_div, hgen0, div_zero]
    exact (xFnK_nonconstant E hl hS).ne_zero hx0
  cases a with
  | none =>
    rw [Place.value_eq_none_iff]
    have hiff_chart : xK E p.1 = (ptP1K none).support ↔
        xK E p.1 ∉ ProjectiveLine.chart (Sp Kbar) 0 := by
      have hrange := ProjectiveLine.range_infty (Sp Kbar)
      rw [range_infty_P1K] at hrange
      exact Set.ext_iff.mp hrange (xK E p.1)
    rw [hiff_chart]
    change (e p).ord (xFnK E) < 0 ↔ xK E p.1 ∉ PSpace.relChart (Sp Kbar) 0
    rw [← PSpace.isUnit_relX (Sp Kbar) 0 (xK E p.1),
      ← (xK E).isUnit_rawMap (PSpace.relX (Sp Kbar) 0) p.1]
    change (e p).ord (xFnK E) < 0 ↔ ¬ IsUnit (s0 p.1)
    constructor
    · intro hlt hu0
      have hreg : (e p).Reg (xFnK E) := by
        rw [hx_ratio, div_eq_mul_inv]
        exact (e p).reg_mul ((he p _).mpr ((bcK E.c₀).toFn_mem p.1 _))
          ((he p _).mpr ((bcK E.c₀).toFn_inv_mem hu0))
      exact hlt.not_ge hreg
    · intro hnu0
      have hu1 : IsUnit (s1 p.1) := hgen.resolve_left hnu0
      rw [hx_ratio, (e p).ord_div ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hu1.ne_zero)
        ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hs0_ne), hord_unit _ hu1]
      have hpos := hord_nonunit _ hs0_ne hnu0
      omega
  | some c =>
    rw [Place.value_eq_iff_van]
    let sc : P1K.Raw := PSpace.poly (MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0)
    have hsc_reg : O1_P1K.Reg sc := by
      simpa only [O1_P1K, pow_one] using PSpace.reg_poly
        ((MvPolynomial.isHomogeneous_X Kbar (1 : Fin 2)).sub (MvPolynomial.isHomogeneous_C_mul_X c (0 : Fin 2)))
    have hsc_raw : (xK E).rawMap sc = s1 - (bcKπ E.c₀).spCoord c * s0 := by
      change (xK E).rawMap (PSpace.poly _) = _
      rw [PSpace.rawMap_poly]
      change (xK E ≫ π1K).polyRaw (fun i => (xK E).rawMap (PSpace.relX (Sp Kbar) i)) _ = _
      rw [xK_π1K]
      simp [Scheme.Hom.polyRaw, s0, s1]
    -- Show `xK E p.1 = (ptP1K (some c)).support ↔ ¬ IsUnit (sc (xK E p.1))`
    have hpt_iff : xK E p.1 = (ptP1K (some c)).support ↔ ¬ IsUnit ((xK E).rawMap sc p.1) := by
      rw [(xK E).isUnit_rawMap sc p.1]
      -- At `y : P1K`: `¬ IsUnit (sc y) ↔ y = (ptP1K (some c)).support`
      constructor
      · intro hx hu
        rw [hx] at hu
        have hev : (ptP1K (some c)).eval sc = 0 := by
          rw [PSpace.eval_poly]
          have hπx : (prod.fst : P1K ⟶ Sp Kbar).pt (ptP1K (some c)) = Sp.pt (RingHom.id Kbar) :=
            ProjectiveLine.π_pt_mkPt 0 _ _
          have h01 := eval_relX_mkPt_zero (Sp.pt (RingHom.id Kbar)) c
          rw [hπx]
          simp [ptP1K, h01.2]
          ring
        have hu' : IsUnit ((ptP1K (some c)).eval sc) :=
          (isUnit_map_iff (ptP1K (some c)).evalOs _).mpr hu
        rw [hev] at hu'
        exact not_isUnit_zero hu'
      · intro hnu
        -- First check `xK E p.1 ∈ chart 0`
        have hmem0 : xK E p.1 ∈ ProjectiveLine.chart (Sp Kbar) 0 := by
          by_contra hnm
          have hu1 : IsUnit (PSpace.relX (Sp Kbar) 1 (xK E p.1)) := by
            obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart (xK E p.1)
            fin_cases i
            · exact (hnm hi).elim
            · exact (PSpace.isUnit_relX (Sp Kbar) 1 _).mpr hi
          have hnu0 : ¬ IsUnit (PSpace.relX (Sp Kbar) 0 (xK E p.1)) :=
            mt (PSpace.isUnit_relX (Sp Kbar) 0 _).mp hnm
          have hsc_val : sc (xK E p.1) =
              PSpace.relX (Sp Kbar) 1 (xK E p.1) -
              π1K.spOs (xK E p.1) c * PSpace.relX (Sp Kbar) 0 (xK E p.1) := by
            change π1K.polyRaw (fun i => PSpace.relX (Sp Kbar) i) _ (xK E p.1) = _
            simp [Scheme.Hom.polyRaw, Scheme.Hom.spOs_apply]
          have hu_sub : IsUnit (sc (xK E p.1)) := by
            rw [hsc_val]
            exact isUnit_sub_of_isUnit_of_not_isUnit hu1
              (fun hu => hnu0 (isUnit_of_mul_isUnit_right hu))
          exact hnu hu_sub
        -- Since `xK E p.1` is a closed point of `P1K` over algebraically closed `Kbar`, its residue
        -- field is `Kbar`, so `xK E p.1 = (ptP1K (some c')).support` for some `c' : Kbar`, and
        -- `sc = 0` forces `c' = c`.
        have hx_cl : IsClosed ({xK E p.1} : Set P1K) := by
          have : IsProper (bcKπ E.c₀) := IsProjective.isProper (bcKπ E.c₀)
          have : IsProper (xK E ≫ π1K) := by rw [xK_π1K]; exact inferInstance
          have : IsProper (xK E) := IsProper.of_comp (xK E) π1K
          simpa only [Set.image_singleton] using (xK E).isClosedMap {p.1} p.2
        let q : P1K.pt Kbar := ⟨pointOfClosedPoint π1K (xK E p.1) hx_cl⟩
        have hq_supp : q.support = xK E p.1 :=
          pointOfClosedPoint_apply π1K (xK E p.1) hx_cl (IsLocalRing.closedPoint Kbar)
        have hq_π : π1K.pt q = Sp.pt (RingHom.id Kbar) :=
          Scheme.pt.ext ((pointOfClosedPoint_comp π1K (xK E p.1) hx_cl).trans Sp.map_id.symm)
        obtain ⟨c', hc'⟩ := (ProjectiveLine.support_mem_chart_iff q 0).mp (hq_supp.symm ▸ hmem0)
        rw [hq_π] at hc'
        have hc'_eq : c' = c := by
          have hnu_q : ¬ IsUnit (q.eval sc) := by
            rw [Scheme.pt.eval_def, isUnit_map_iff, hq_supp]; exact hnu
          have hev_q : q.eval sc = (c' - c) * q.eval (PSpace.relX (Sp Kbar) 0) := by
            rw [hc', PSpace.eval_poly]
            have hπx : (prod.fst : P1K ⟶ Sp Kbar).pt (ProjectiveLine.mkPt 0 (Sp.pt (RingHom.id Kbar)) c') =
                Sp.pt (RingHom.id Kbar) := ProjectiveLine.π_pt_mkPt 0 _ _
            have h01 := eval_relX_mkPt_zero (Sp.pt (RingHom.id Kbar)) c'
            rw [hπx]
            simp [h01.2]; ring
          have hu0_q : IsUnit (q.eval (PSpace.relX (Sp Kbar) 0)) := by
            rw [hc']; exact (eval_relX_mkPt_zero (Sp.pt (RingHom.id Kbar)) c').1
          rw [hev_q, IsUnit.mul_iff] at hnu_q
          have h0 : c' - c = 0 := by
            by_contra hne
            exact hnu_q ⟨isUnit_iff_ne_zero.mpr hne, hu0_q⟩
          exact sub_eq_zero.mp h0
        rw [← hq_supp, hc', hc'_eq]; rfl
    rw [hpt_iff, hsc_raw]
    have hdiff : xFnK E - algebraMap Kbar (bcK E.c₀).Fn c =
        (bcK E.c₀).toFn p.1 ((s1 - (bcKπ E.c₀).spCoord c * s0) p.1) /
        (bcK E.c₀).toFn p.1 (s0 p.1) := by
      rw [hx_ratio, Pi.sub_apply, Pi.mul_apply, map_sub, map_mul,
        show (bcK E.c₀).toFn p.1 ((bcKπ E.c₀).spCoord c p.1) =
          algebraMap Kbar (bcK E.c₀).Fn c from (bcKπ E.c₀).toFn_spOs p.1 c,
        sub_div, mul_div_cancel_right₀ _ ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hs0_ne)]
    have hdiff_ne : xFnK E - algebraMap Kbar (bcK E.c₀).Fn c ≠ 0 :=
      (xFnK_nonconstant E hl hS).sub_algebraMap c |>.ne_zero
    have hnum_ne : (s1 - (bcKπ E.c₀).spCoord c * s0) p.1 ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_div] at hdiff; exact hdiff_ne hdiff
    rw [(e p).van_iff hdiff_ne, hdiff,
      (e p).ord_div ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hnum_ne)
        ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hs0_ne)]
    constructor
    · intro hpos hu
      have h0 : (e p).ord ((bcK E.c₀).toFn p.1 ((s1 - (bcKπ E.c₀).spCoord c * s0) p.1)) = 0 :=
        hord_unit _ hu
      have hge0 : 0 ≤ (e p).ord ((bcK E.c₀).toFn p.1 (s0 p.1)) :=
        (he p _).mpr ((bcK E.c₀).toFn_mem p.1 _)
      omega
    · intro hnu
      have hu0 : IsUnit (s0 p.1) := by
        by_contra hnu0
        have hu1 : IsUnit (s1 p.1) := hgen.resolve_left hnu0
        exact hnu (isUnit_sub_of_isUnit_of_not_isUnit hu1
          (fun hu => hnu0 (isUnit_of_mul_isUnit_right hu)))
      rw [hord_unit _ hu0, sub_zero]
      exact hord_nonunit _ hnum_ne hnu

/-- `Numerical.degree ((xK E).lineMap O1_P1K) = fdeg (xFnK E)`. -/
lemma degree_xK_O1_eq_fdeg (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    letI : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
    Numerical.degree ((xK E).lineMap O1_P1K) = (fdeg (xFnK E) : ℤ) := by
  let : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
  have : IsCurve (bcK E.c₀).Fn := isCurve_bcK E hk hl hS
  have : FunctionFieldTheory := functionFieldTheory
  obtain ⟨e, he⟩ := exists_closedPoints_equiv_place (bcKπ E.c₀) (isCurve_bcK E hk hl hS)
  let s0 := (xK E).rawMap (PSpace.relX (Sp Kbar) 0)
  let s1 := (xK E).rawMap (PSpace.relX (Sp Kbar) 1)
  have hs0 : ((xK E).lineMap O1_P1K).Reg s0 := (PSpace.reg_relX (Sp Kbar) 0).pull (xK E)
  have hs1 : ((xK E).lineMap O1_P1K).Reg s1 := (PSpace.reg_relX (Sp Kbar) 1).pull (xK E)
  have hs0_ne : s0 ≠ 0 := by
    intro h0
    have : xFnK E = 0 := by
      rw [xFnK_eq_div]
      change (bcK E.c₀).atGen s1 / (bcK E.c₀).atGen s0 = 0
      rw [h0]; simp
    exact (xFnK_nonconstant E hl hS).ne_zero this
  rw [Numerical.degree_eq_zeros (bcKπ E.c₀) (dim_bcK E) hs0 hs0_ne]
  have hfdeg : (fdeg (xFnK E) : ℤ) = deg (poles (xFnK E)) := (deg_poles (xFnK E)).symm
  rw [hfdeg, deg_apply]
  -- Match every closed point `p` with `P = e p`: `(vanishing s0 p).toNat = (poles xFnK P).toNat`.
  have hterm : ∀ p : closedPoints (bcK E.c₀),
      ((Numerical.vanishing s0 p.1).toNat : ℤ) = poles (xFnK E) (e p) := by
    intro p
    have hs0_p : s0 p.1 ≠ 0 := by
      intro h0
      have hgen0 : (bcK E.c₀).atGen s0 = 0 := by
        have := (hs0 p.1).toFn
        rw [h0, map_zero] at this
        exact (mul_eq_zero.mp this.symm).resolve_left (((xK E).lineMap O1_P1K).coeff_ne_zero p.1)
      exact (xFnK_nonconstant E hl hS).ne_zero (by rw [xFnK_eq_div, hgen0, div_zero])
    have hlen := length_quotient_eq_ord (bcKπ E.c₀) (isCurve_bcK E hk hl hS) e he p hs0_p
    change ((Module.length _ _).toNat : ℤ) = _
    rw [hlen]
    have hx_ratio : xFnK E =
        (bcK E.c₀).toFn p.1 (s1 p.1) / (bcK E.c₀).toFn p.1 (s0 p.1) := by
      rw [xFnK_eq_div, (hs1 p.1).toFn, (hs0 p.1).toFn,
        mul_div_mul_left _ _ (((xK E).lineMap O1_P1K).coeff_ne_zero p.1)]
    by_cases hu0 : IsUnit (s0 p.1)
    · have h0 : (e p).ord ((bcK E.c₀).toFn p.1 (s0 p.1)) = 0 :=
        le_antisymm ((e p).reg_inv_iff.mp ((he p _).mpr ((bcK E.c₀).toFn_inv_mem hu0)))
          ((he p _).mpr ((bcK E.c₀).toFn_mem p.1 _))
      have hreg : (e p).Reg (xFnK E) := by
        rw [hx_ratio, div_eq_mul_inv]
        exact (e p).reg_mul ((he p _).mpr ((bcK E.c₀).toFn_mem p.1 _))
          ((he p _).mpr ((bcK E.c₀).toFn_inv_mem hu0))
      rw [h0, poles_apply_eq_zero.mpr hreg]; rfl
    · have hu1 : IsUnit (s1 p.1) := by
        obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart (xK E p.1)
        fin_cases i
        · exact (hu0 (((xK E).isUnit_rawMap _ p.1).mpr ((PSpace.isUnit_relX (Sp Kbar) 0 _).mpr hi))).elim
        · exact ((xK E).isUnit_rawMap _ p.1).mpr ((PSpace.isUnit_relX (Sp Kbar) 1 _).mpr hi)
      have h1 : (e p).ord ((bcK E.c₀).toFn p.1 (s1 p.1)) = 0 :=
        le_antisymm ((e p).reg_inv_iff.mp ((he p _).mpr ((bcK E.c₀).toFn_inv_mem hu1)))
          ((he p _).mpr ((bcK E.c₀).toFn_mem p.1 _))
      have hord_x : (e p).ord (xFnK E) = -(e p).ord ((bcK E.c₀).toFn p.1 (s0 p.1)) := by
        rw [hx_ratio, (e p).ord_div ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hu1.ne_zero)
          ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hs0_p), h1, zero_sub]
      have hge0 : 0 ≤ (e p).ord ((bcK E.c₀).toFn p.1 (s0 p.1)) :=
        (he p _).mpr ((bcK E.c₀).toFn_mem p.1 _)
      rw [poles_apply, hord_x, neg_neg, max_eq_left hge0, Int.toNat_of_nonneg hge0]
  have hfz := Numerical.finiteZeros (bcKπ E.c₀) (dim_bcK E).le hs0 hs0_ne
  unfold Numerical.zeros
  rw [finsum_eq_sum_of_support_subset _ (s := hfz.finite.toFinset)]
  swap
  · intro x hx
    exact hfz.finite.mem_toFinset.mpr fun h0 => hx (congrArg ENat.toNat h0)
  rw [Nat.cast_sum]
  -- Compare finite sums via `e`
  have hbij_supp : ∀ x ∈ hfz.finite.toFinset, x ∈ closedPoints (bcK E.c₀) := fun x hx =>
    hfz.closed x (hfz.finite.mem_toFinset.mp hx)
  -- Sum over the union of both finite supports via `closedPoints`
  let S_cl : Finset (closedPoints (bcK E.c₀)) :=
    (hfz.finite.toFinset.attach.image fun x => ⟨x.1, hbij_supp x.1 x.2⟩) ∪
      (poles (xFnK E)).support.image e.symm
  have hLHS : ∑ x ∈ hfz.finite.toFinset, ((Numerical.vanishing s0 x).toNat : ℤ) =
      ∑ p ∈ S_cl, ((Numerical.vanishing s0 p.1).toNat : ℤ) := by
    rw [← Finset.sum_attach hfz.finite.toFinset]
    have hinj : Function.Injective (fun x : {x // x ∈ hfz.finite.toFinset} =>
        (⟨x.1, hbij_supp x.1 x.2⟩ : closedPoints (bcK E.c₀))) := fun a b h =>
      Subtype.ext (by simpa using congrArg Subtype.val h)
    rw [← Finset.sum_image (f := fun p : closedPoints (bcK E.c₀) =>
      ((Numerical.vanishing s0 p.1).toNat : ℤ)) (fun a _ b _ h => hinj h)]
    refine Finset.sum_subset Finset.subset_union_left fun p _ hp_not => ?_
    by_contra hne0
    have hvan_ne : Numerical.vanishing s0 p.1 ≠ 0 := fun h0 => hne0 (by simp [h0])
    have hp_mem : p.1 ∈ hfz.finite.toFinset := hfz.finite.mem_toFinset.mpr hvan_ne
    exact hp_not (Finset.mem_image.mpr ⟨⟨p.1, hp_mem⟩, Finset.mem_attach _ _, rfl⟩)
  have hRHS : ∑ P ∈ (poles (xFnK E)).support, poles (xFnK E) P =
      ∑ p ∈ S_cl, poles (xFnK E) (e p) := by
    have h1 : ∑ P ∈ (poles (xFnK E)).support, poles (xFnK E) P =
        ∑ p ∈ (poles (xFnK E)).support.image e.symm, poles (xFnK E) (e p) := by
      rw [Finset.sum_image (fun _ _ _ _ h => e.symm.injective h)]
      exact Finset.sum_congr rfl fun P _ => by simp
    rw [h1]
    refine Finset.sum_subset Finset.subset_union_right fun p _ hp_not => ?_
    rw [← Finsupp.notMem_support_iff]
    intro hmem
    exact hp_not (Finset.mem_image.mpr ⟨e p, hmem, e.symm_apply_apply p⟩)
  change ∑ x ∈ hfz.finite.toFinset, ((Numerical.vanishing s0 x).toNat : ℤ) = _
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun p _ => hterm p

private lemma isUnit_sp_raw_iff {R : Type} [CommRing R] (r : R) (y : Sp R) :
    IsUnit (Sp.raw r y) ↔ r ∉ y.asIdeal := by
  have h1 : (Sp.ideal (Ideal.span ({r} : Set R))).stalk y = Ideal.span {Sp.raw r y} := by
    rw [Sp.stalk_ideal, Ideal.map_span, Set.image_singleton]; rfl
  rw [← Ideal.span_singleton_eq_top, ← h1, ← not_ne_iff,
    ← Scheme.IdealSheafData.mem_support_iff_stalk_ne_top, Sp.mem_support_ideal,
    Ideal.span_singleton_le_iff_mem]

/-- On `P1K = ℙ¹_{Kbar}`, for any single point `a : Option Kbar`,
`boundaryLine {(ptP1K a).support} ≅ O1_P1K`. -/
lemma boundaryLine_singleton_P1K (a : Option Kbar) :
    (boundaryLine ({(ptP1K a).support} : Set P1K)).Isomorphic O1_P1K := by
  have : IsIntegral P1K := projectiveLine_isIntegral Kbar
  have : SmoothOfRelativeDimension 1 π1K := projectiveLine_smoothOfRelativeDimension (Sp Kbar)
  have : Smooth π1K := SmoothOfRelativeDimension.smooth 1 π1K
  have hcl : IsClosed ({(ptP1K a).support} : Set P1K) := ptP1K_support_isClosed a
  have hne : ({(ptP1K a).support} : Set P1K) ≠ Set.univ := by
    intro hu
    have h1 := hu.ge (Set.mem_univ (genericPoint P1K))
    exact genericPoint_not_closed π1K (Set.mem_singleton_iff.mp h1 ▸ hcl)
  have hcart : (boundaryIdeal ({(ptP1K a).support} : Set P1K)).IsCartier :=
    (Lang.curve_snc π1K hcl hne).isCartier
  -- Choose the degree-1 linear form vanishing simply at `ptP1K a`.
  let s : P1K.Raw := match a with
    | none => PSpace.relX (Sp Kbar) 0
    | some c => PSpace.poly (MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0)
  have hs_reg : O1_P1K.Reg s := by
    cases a with
    | none => exact PSpace.reg_relX (Sp Kbar) 0
    | some c =>
      simpa only [O1_P1K, pow_one] using PSpace.reg_poly
        ((MvPolynomial.isHomogeneous_X Kbar (1 : Fin 2)).sub (MvPolynomial.isHomogeneous_C_mul_X c (0 : Fin 2)))
  have hzero_set : (P1K.unitOpen s : Set P1K)ᶜ = {(ptP1K a).support} := by
    ext x
    change ¬ x ∈ P1K.unitOpen s ↔ x = (ptP1K a).support
    rw [hs_reg.mem_unitOpen]
    cases a with
    | none =>
      rw [PSpace.isUnit_relX (Sp Kbar) 0 x]
      have hrange := ProjectiveLine.range_infty (Sp Kbar)
      rw [range_infty_P1K] at hrange
      exact (Set.ext_iff.mp hrange x).symm
    | some c =>
      constructor
      · intro hnu
        have hmem0 : x ∈ ProjectiveLine.chart (Sp Kbar) 0 := by
          by_contra hnm
          have hu1 : IsUnit (PSpace.relX (Sp Kbar) 1 x) := by
            obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart x
            fin_cases i
            · exact (hnm hi).elim
            · exact (PSpace.isUnit_relX (Sp Kbar) 1 x).mpr hi
          have hnu0 : ¬ IsUnit (PSpace.relX (Sp Kbar) 0 x) :=
            mt (PSpace.isUnit_relX (Sp Kbar) 0 x).mp hnm
          have hval : s x = PSpace.relX (Sp Kbar) 1 x -
              π1K.spOs x c * PSpace.relX (Sp Kbar) 0 x := by
            change π1K.polyRaw (fun i => PSpace.relX (Sp Kbar) i) _ x = _
            simp [Scheme.Hom.polyRaw, Scheme.Hom.spOs_apply]
          exact hnu (by
            rw [hval]
            exact isUnit_sub_of_isUnit_of_not_isUnit hu1
              (fun hu => hnu0 (isUnit_of_mul_isUnit_right hu)))
        -- Transfer to `Spec Kbar[X]` via `ProjectiveLine.ofPoly Kbar 0`
        obtain ⟨y, rfl⟩ := (ProjectiveLine.range_ofPoly Kbar 0).ge hmem0
        have hnu_y : ¬ IsUnit ((ProjectiveLine.ofPoly Kbar 0).rawMap s y) :=
          mt ((ProjectiveLine.ofPoly Kbar 0).isUnit_rawMap s y).mp hnu
        have hpoly : (ProjectiveLine.ofPoly Kbar 0).rawMap s y =
            (ProjectiveLine.ofPoly Kbar 0).rawMap (PSpace.relX (Sp Kbar) 0) y *
              Sp.raw (Polynomial.X - Polynomial.C c) y := by
          have h1 : (ProjectiveLine.ofPoly Kbar 0).rawMap s =
              (ProjectiveLine.ofPoly Kbar 0).rawMap (PSpace.relX (Sp Kbar) 1) -
              ((ProjectiveLine.ofPoly Kbar 0) ≫ π1K).spCoord c *
                (ProjectiveLine.ofPoly Kbar 0).rawMap (PSpace.relX (Sp Kbar) 0) := by
            change (ProjectiveLine.ofPoly Kbar 0).rawMap (PSpace.poly _) = _
            rw [PSpace.rawMap_poly]
            change ((ProjectiveLine.ofPoly Kbar 0) ≫ π1K).polyRaw _ _ = _
            simp [Scheme.Hom.polyRaw]
          rw [h1]
          have hrat := PSpace.relX_mul_relRatio (Sp Kbar) (0 : Fin 2) (1 : Fin 2)
            (ProjectiveLine.ofPoly Kbar 0 y) hmem0
          have hmap := congrArg ((ProjectiveLine.ofPoly Kbar 0).mapOs y) hrat
          rw [map_mul] at hmap
          have hcoord : (ProjectiveLine.ofPoly Kbar 0).mapOs y
              ((Sp Kbar ⨯ PSpace (Fin 2)).germOs (PSpace.relChart (Sp Kbar) 0) _ hmem0
                (PSpace.relRatio (Sp Kbar) 0 1)) =
              Sp.raw Polynomial.X y := by
            have hcg := RingHom.congr_fun
              (Scheme.Hom.comp_germOs_appLE (ProjectiveLine.ofPoly Kbar 0)
                (ProjectiveLine.lands_ofPoly Kbar 0) (x := y) trivial)
              (ProjectiveLine.ratio (Sp Kbar) 0)
            exact hcg.trans ((congrArg ((Sp (Polynomial Kbar)).germOs ⊤ y trivial)
              (ProjectiveLine.coord_ofPoly Kbar 0)).trans (Sp.raw_eq_germ Polynomial.X y).symm)
          have hC : ((ProjectiveLine.ofPoly Kbar 0) ≫ π1K).spCoord c y = Sp.raw (Polynomial.C c) y := by
            rw [ProjectiveLine.ofPoly_π, Scheme.Hom.spCoord_apply, Sp.map_pt, Sp.toRingHom_pt,
              RingHom.comp_apply, ← Sp.raw_apply]
          change (ProjectiveLine.ofPoly Kbar 0).rawMap (PSpace.relX (Sp Kbar) 1) y - _ = _
          rw [Pi.mul_apply, Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply, ← hmap, hcoord, hC,
            map_sub, Pi.sub_apply]; ring
        have hu0 : IsUnit ((ProjectiveLine.ofPoly Kbar 0).rawMap (PSpace.relX (Sp Kbar) 0) y) :=
          ((ProjectiveLine.ofPoly Kbar 0).isUnit_rawMap _ y).mpr
            ((PSpace.isUnit_relX (Sp Kbar) 0 _).mpr hmem0)
        rw [hpoly, IsUnit.mul_iff] at hnu_y
        have hnu_lin : ¬ IsUnit (Sp.raw (Polynomial.X - Polynomial.C c) y) := fun h =>
          hnu_y ⟨hu0, h⟩
        -- In `Spec Kbar[X]`, non-unit `X - C c` means `y.asIdeal = Ideal.span {X - C c}`.
        have hmem_y : Polynomial.X - Polynomial.C c ∈ y.asIdeal := by
          rw [Sp.raw_unit_iff] at hnu_lin
          exact not_not.mp hnu_lin
        have hmax : (Ideal.span ({Polynomial.X - Polynomial.C c} : Set (Polynomial Kbar))).IsMaximal :=
          PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C c)
        have hy_eq : y.asIdeal = Ideal.span {Polynomial.X - Polynomial.C c} :=
          (hmax.eq_of_le y.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hmem_y)).symm
        have hpt_y : (ProjectiveLine.ofPoly Kbar 0).pt (Sp.pt (Polynomial.evalRingHom c)) =
            ptP1K (some c) := by
          rw [ProjectiveLine.ofPoly_pt]
          simp [ptP1K, Sp.map_pt]
          congr 1; ext a; simp
        have hsupp_ev : (Sp.pt (Polynomial.evalRingHom c)).support = y := by
          apply PrimeSpectrum.ext
          rw [Sp.support_asIdeal_field, Sp.toRingHom_pt, hy_eq]
          ext p
          simp only [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
            Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        rw [← hsupp_ev, ← Scheme.pt.support_pt, hpt_y]
      · rintro rfl hu
        have hev : (ptP1K (some c)).eval s = 0 := by
          rw [PSpace.eval_poly]
          have hπx : (prod.fst : P1K ⟶ Sp Kbar).pt (ptP1K (some c)) = Sp.pt (RingHom.id Kbar) :=
            ProjectiveLine.π_pt_mkPt 0 _ _
          have h01 := eval_relX_mkPt_zero (Sp.pt (RingHom.id Kbar)) c
          rw [hπx]
          simp [ptP1K, h01.2]
          ring
        have hu' : IsUnit ((ptP1K (some c)).eval s) :=
          (isUnit_map_iff (ptP1K (some c)).evalOs _).mpr hu
        rw [hev] at hu'
        exact not_isUnit_zero hu'
  -- Show `Ideal.span {s x} = maximalIdeal (P1K.Os x)` at the unique zero `x = (ptP1K a).support`.
  have hmax_s : ∀ x : P1K, ¬ IsUnit (s x) → Ideal.span {s x} = IsLocalRing.maximalIdeal (P1K.Os x) := by
    intro x hnu
    have hx_eq : x = (ptP1K a).support := by
      have : x ∈ (P1K.unitOpen s : Set P1K)ᶜ := fun h => hnu (hs_reg.mem_unitOpen.mp h)
      rwa [hzero_set, Set.mem_singleton_iff] at this
    subst hx_eq
    cases a with
    | none =>
      -- At `∞`, work in chart 1 (`ofPoly Kbar 1`): `s = relX 0 = relX 1 * (X₀/X₁) = unit * X`.
      let y0 : Sp (Polynomial Kbar) := (Sp.pt (Polynomial.evalRingHom (0 : Kbar))).support
      have hy0_map : ProjectiveLine.ofPoly Kbar 1 y0 = (ptP1K none).support := by
        have hpt : (ProjectiveLine.ofPoly Kbar 1).pt (Sp.pt (Polynomial.evalRingHom (0 : Kbar))) =
            ptP1K none := by
          rw [ProjectiveLine.ofPoly_pt]
          simp [ptP1K, Sp.map_pt]
          congr 1; ext q; simp
        rw [← hpt, Scheme.pt.support_pt]
      have hbij : Function.Bijective ((ProjectiveLine.ofPoly Kbar 1).mapOs y0) :=
        ConcreteCategory.bijective_of_isIso ((ProjectiveLine.ofPoly Kbar 1).stalkMap y0)
      let eOs : P1K.Os (ProjectiveLine.ofPoly Kbar 1 y0) ≃+* (Sp (Polynomial Kbar)).Os y0 :=
        RingEquiv.ofBijective _ hbij
      rw [← hy0_map]
      suffices hmap_eq : (Ideal.span {s (ProjectiveLine.ofPoly Kbar 1 y0)}).map eOs.toRingHom =
          (IsLocalRing.maximalIdeal (P1K.Os (ProjectiveLine.ofPoly Kbar 1 y0))).map eOs.toRingHom by
        ext r
        have hmem := SetLike.ext_iff.mp hmap_eq (eOs r)
        rw [Ideal.mem_map_iff_of_surjective eOs.toRingHom eOs.surjective,
          Ideal.mem_map_iff_of_surjective eOs.toRingHom eOs.surjective] at hmem
        constructor
        · intro hr
          obtain ⟨x, hx, hxr⟩ := hmem.mp ⟨r, hr, rfl⟩
          rwa [eOs.injective hxr] at hx
        · intro hr
          obtain ⟨x, hx, hxr⟩ := hmem.mpr ⟨r, hr, rfl⟩
          rwa [eOs.injective hxr] at hx
      rw [Ideal.map_span, Set.image_singleton]
      have hmap_max : (IsLocalRing.maximalIdeal (P1K.Os (ProjectiveLine.ofPoly Kbar 1 y0))).map
          eOs.toRingHom = IsLocalRing.maximalIdeal ((Sp (Polynomial Kbar)).Os y0) := by
        ext r
        constructor
        · intro hr
          have hnu_r : ¬ IsUnit r := by
            intro hu
            have : (1 : _) ∈ (IsLocalRing.maximalIdeal _).map eOs.toRingHom :=
              Ideal.eq_top_of_isUnit_mem _ hr hu ▸ trivial
            have h1 := Ideal.mem_map_iff_of_surjective eOs.toRingHom eOs.surjective |>.mp this
            obtain ⟨u, huM, hu1⟩ := h1
            have : u = 1 := eOs.injective (hu1.trans (map_one eOs).symm)
            exact (this ▸ huM) isUnit_one
          exact hnu_r
        · intro hr
          rw [← eOs.apply_symm_apply r]
          refine Ideal.mem_map_of_mem eOs.toRingHom ?_
          change ¬ IsUnit (eOs.symm r)
          intro hu
          exact hr (by simpa using hu.map eOs.toRingHom)
      rw [hmap_max]
      -- In `Spec Kbar[X]` at `y0 = (X)`, `eOs (s _) = unit * Sp.raw X y0`, whose span is maximal.
      have hmem1_y0 : ProjectiveLine.ofPoly Kbar 1 y0 ∈ ProjectiveLine.chart (Sp Kbar) 1 :=
        (ProjectiveLine.lands_ofPoly Kbar 1).mem y0
      have hrat := PSpace.relX_mul_relRatio (Sp Kbar) (1 : Fin 2) (0 : Fin 2)
        (ProjectiveLine.ofPoly Kbar 1 y0) hmem1_y0
      have hmap := congrArg ((ProjectiveLine.ofPoly Kbar 1).mapOs y0) hrat
      rw [map_mul] at hmap
      have hcoord : (ProjectiveLine.ofPoly Kbar 1).mapOs y0
          ((Sp Kbar ⨯ PSpace (Fin 2)).germOs (PSpace.relChart (Sp Kbar) 1) _ hmem1_y0
            (PSpace.relRatio (Sp Kbar) 1 0)) =
          Sp.raw Polynomial.X y0 := by
        have hcg := RingHom.congr_fun
          (Scheme.Hom.comp_germOs_appLE (ProjectiveLine.ofPoly Kbar 1)
            (ProjectiveLine.lands_ofPoly Kbar 1) (x := y0) trivial)
          (ProjectiveLine.ratio (Sp Kbar) 1)
        exact hcg.trans ((congrArg ((Sp (Polynomial Kbar)).germOs ⊤ y0 trivial)
          (ProjectiveLine.coord_ofPoly Kbar 1)).trans (Sp.raw_eq_germ Polynomial.X y0).symm)
      have hu1 : IsUnit ((ProjectiveLine.ofPoly Kbar 1).mapOs y0
          (PSpace.relX (Sp Kbar) 1 (ProjectiveLine.ofPoly Kbar 1 y0))) :=
        ((PSpace.isUnit_relX (Sp Kbar) 1 _).mpr hmem1_y0).map _
      change Ideal.span {(ProjectiveLine.ofPoly Kbar 1).mapOs y0 (PSpace.relX (Sp Kbar) 0 _)} = _
      rw [← hmap, hcoord, mul_comm, Ideal.span_singleton_mul_right_unit hu1]
      have hy0_id : y0.asIdeal = Ideal.span {Polynomial.X} := by
        rw [Sp.support_asIdeal_field, Sp.toRingHom_pt]
        ext p
        simp only [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
          Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      have hstalk := Sp.stalk_ideal y0.asIdeal y0
      rw [hy0_id, Ideal.map_span, Set.image_singleton] at hstalk
      -- `Sp.stalk_ideal y0.asIdeal y0 = maximalIdeal ((Sp (Polynomial Kbar)).Os y0)`
      have hmax_stalk : (Sp.ideal y0.asIdeal).stalk y0 = IsLocalRing.maximalIdeal ((Sp (Polynomial Kbar)).Os y0) := by
        have : y0.asIdeal.IsPrime := y0.isPrime
        let : Algebra (Polynomial Kbar) ((Sp (Polynomial Kbar)).Os y0) :=
          ((Sp (Polynomial Kbar)).ptOs y0).toRingHom.toAlgebra
        have : IsLocalization.AtPrime ((Sp (Polynomial Kbar)).Os y0) y0.asIdeal :=
          Sp.isLocalization_ptOs y0
        rw [Sp.stalk_ideal]
        ext r
        obtain ⟨p, ⟨q, hq⟩, rfl⟩ := IsLocalization.exists_mk'_eq y0.asIdeal.primeCompl r
        have hq_unit : IsUnit (((Sp (Polynomial Kbar)).ptOs y0).toRingHom q) := by
          rw [← Sp.raw_apply]; exact (isUnit_sp_raw_iff q y0).mpr hq
        simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        -- `r = p/q` is non-unit iff `p ∈ y0.asIdeal` iff `p/q ∈ y0.asIdeal.map _`
        constructor
        · intro hr hu
          have h1 : (1 : _) ∈ y0.asIdeal.map ((Sp (Polynomial Kbar)).ptOs y0).toRingHom :=
            Ideal.eq_top_of_isUnit_mem _ hr hu ▸ trivial
          have hne : (Sp.ideal y0.asIdeal).stalk y0 ≠ ⊤ :=
            (Scheme.IdealSheafData.mem_support_iff_stalk_ne_top _).mp
              (by rw [Sp.mem_support_ideal])
          rw [Sp.stalk_ideal] at hne
          exact hne (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        · intro hnu_r
          have heq_r : IsLocalization.mk' ((Sp (Polynomial Kbar)).Os y0) p ⟨q, hq⟩ =
              ((Sp (Polynomial Kbar)).ptOs y0).toRingHom p * (hq_unit.unit⁻¹ : _) := by
            apply hq_unit.unit.isUnit.mul_right_cancel
            rw [mul_assoc, Units.inv_mul, mul_one]
            exact IsLocalization.mk'_spec ((Sp (Polynomial Kbar)).Os y0) p ⟨q, hq⟩
          have hp_mem : p ∈ y0.asIdeal := by
            by_contra hp
            rw [heq_r] at hnu_r
            have hp_u : IsUnit (((Sp (Polynomial Kbar)).ptOs y0).toRingHom p) := by
              rw [← Sp.raw_apply]; exact (isUnit_sp_raw_iff p y0).mpr hp
            exact hnu_r (hp_u.mul hq_unit.unit⁻¹.isUnit)
          rw [heq_r]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hp_mem)
      rw [hy0_id] at hmax_stalk
      simpa [Sp.raw_apply] using hstalk.symm.trans hmax_stalk
    | some c =>
      let yc : Sp (Polynomial Kbar) := (Sp.pt (Polynomial.evalRingHom c)).support
      have hyc_map : ProjectiveLine.ofPoly Kbar 0 yc = (ptP1K (some c)).support := by
        have hpt : (ProjectiveLine.ofPoly Kbar 0).pt (Sp.pt (Polynomial.evalRingHom c)) =
            ptP1K (some c) := by
          rw [ProjectiveLine.ofPoly_pt]
          simp [ptP1K, Sp.map_pt]
          congr 1; ext q; simp
        rw [← hpt, Scheme.pt.support_pt]
      have hbij : Function.Bijective ((ProjectiveLine.ofPoly Kbar 0).mapOs yc) :=
        ConcreteCategory.bijective_of_isIso ((ProjectiveLine.ofPoly Kbar 0).stalkMap yc)
      let eOs : P1K.Os (ProjectiveLine.ofPoly Kbar 0 yc) ≃+* (Sp (Polynomial Kbar)).Os yc :=
        RingEquiv.ofBijective _ hbij
      rw [← hyc_map]
      suffices hmap_eq : (Ideal.span {s (ProjectiveLine.ofPoly Kbar 0 yc)}).map eOs.toRingHom =
          (IsLocalRing.maximalIdeal (P1K.Os (ProjectiveLine.ofPoly Kbar 0 yc))).map eOs.toRingHom by
        ext r
        have hmem := SetLike.ext_iff.mp hmap_eq (eOs r)
        rw [Ideal.mem_map_iff_of_surjective eOs.toRingHom eOs.surjective,
          Ideal.mem_map_iff_of_surjective eOs.toRingHom eOs.surjective] at hmem
        constructor
        · intro hr
          obtain ⟨x, hx, hxr⟩ := hmem.mp ⟨r, hr, rfl⟩
          rwa [eOs.injective hxr] at hx
        · intro hr
          obtain ⟨x, hx, hxr⟩ := hmem.mpr ⟨r, hr, rfl⟩
          rwa [eOs.injective hxr] at hx
      rw [Ideal.map_span, Set.image_singleton]
      have hmap_max : (IsLocalRing.maximalIdeal (P1K.Os (ProjectiveLine.ofPoly Kbar 0 yc))).map
          eOs.toRingHom = IsLocalRing.maximalIdeal ((Sp (Polynomial Kbar)).Os yc) := by
        ext r
        constructor
        · intro hr hu
          have h1 : (1 : _) ∈ (IsLocalRing.maximalIdeal _).map eOs.toRingHom :=
            Ideal.eq_top_of_isUnit_mem _ hr hu ▸ trivial
          obtain ⟨u, huM, hu1⟩ :=
            (Ideal.mem_map_iff_of_surjective eOs.toRingHom eOs.surjective).mp h1
          have : u = 1 := eOs.injective (hu1.trans (map_one eOs).symm)
          exact (this ▸ huM) isUnit_one
        · intro hr
          rw [← eOs.apply_symm_apply r]
          refine Ideal.mem_map_of_mem eOs.toRingHom ?_
          change ¬ IsUnit (eOs.symm r)
          intro hu
          exact hr (by simpa using hu.map eOs.toRingHom)
      rw [hmap_max]
      have hmem0_yc : ProjectiveLine.ofPoly Kbar 0 yc ∈ ProjectiveLine.chart (Sp Kbar) 0 :=
        (ProjectiveLine.lands_ofPoly Kbar 0).mem yc
      have hpoly : (ProjectiveLine.ofPoly Kbar 0).rawMap s yc =
          (ProjectiveLine.ofPoly Kbar 0).rawMap (PSpace.relX (Sp Kbar) 0) yc *
            Sp.raw (Polynomial.X - Polynomial.C c) yc := by
        have h1 : (ProjectiveLine.ofPoly Kbar 0).rawMap s =
            (ProjectiveLine.ofPoly Kbar 0).rawMap (PSpace.relX (Sp Kbar) 1) -
            ((ProjectiveLine.ofPoly Kbar 0) ≫ π1K).spCoord c *
              (ProjectiveLine.ofPoly Kbar 0).rawMap (PSpace.relX (Sp Kbar) 0) := by
          change (ProjectiveLine.ofPoly Kbar 0).rawMap (PSpace.poly _) = _
          rw [PSpace.rawMap_poly]
          change ((ProjectiveLine.ofPoly Kbar 0) ≫ π1K).polyRaw _ _ = _
          simp [Scheme.Hom.polyRaw]
        rw [h1]
        have hrat := PSpace.relX_mul_relRatio (Sp Kbar) (0 : Fin 2) (1 : Fin 2)
          (ProjectiveLine.ofPoly Kbar 0 yc) hmem0_yc
        have hmap := congrArg ((ProjectiveLine.ofPoly Kbar 0).mapOs yc) hrat
        rw [map_mul] at hmap
        have hcoord : (ProjectiveLine.ofPoly Kbar 0).mapOs yc
            ((Sp Kbar ⨯ PSpace (Fin 2)).germOs (PSpace.relChart (Sp Kbar) 0) _ hmem0_yc
              (PSpace.relRatio (Sp Kbar) 0 1)) =
            Sp.raw Polynomial.X yc := by
          have hcg := RingHom.congr_fun
            (Scheme.Hom.comp_germOs_appLE (ProjectiveLine.ofPoly Kbar 0)
              (ProjectiveLine.lands_ofPoly Kbar 0) (x := yc) trivial)
            (ProjectiveLine.ratio (Sp Kbar) 0)
          exact hcg.trans ((congrArg ((Sp (Polynomial Kbar)).germOs ⊤ yc trivial)
            (ProjectiveLine.coord_ofPoly Kbar 0)).trans (Sp.raw_eq_germ Polynomial.X yc).symm)
        have hC : ((ProjectiveLine.ofPoly Kbar 0) ≫ π1K).spCoord c yc = Sp.raw (Polynomial.C c) yc := by
          rw [ProjectiveLine.ofPoly_π, Scheme.Hom.spCoord_apply, Sp.map_pt, Sp.toRingHom_pt,
            RingHom.comp_apply, ← Sp.raw_apply]
        change (ProjectiveLine.ofPoly Kbar 0).rawMap (PSpace.relX (Sp Kbar) 1) yc - _ = _
        rw [Pi.mul_apply, Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply, ← hmap, hcoord, hC,
          map_sub, Pi.sub_apply]; ring
      have hu0 : IsUnit ((ProjectiveLine.ofPoly Kbar 0).rawMap (PSpace.relX (Sp Kbar) 0) yc) :=
        ((ProjectiveLine.ofPoly Kbar 0).isUnit_rawMap _ yc).mpr
          ((PSpace.isUnit_relX (Sp Kbar) 0 _).mpr hmem0_yc)
      change Ideal.span {(ProjectiveLine.ofPoly Kbar 0).rawMap s yc} = _
      rw [hpoly, mul_comm, Ideal.span_singleton_mul_right_unit hu0]
      have hyc_id : yc.asIdeal = Ideal.span {Polynomial.X - Polynomial.C c} := by
        rw [Sp.support_asIdeal_field, Sp.toRingHom_pt]
        ext p
        simp only [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
          Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      have hstalk := Sp.stalk_ideal yc.asIdeal yc
      rw [hyc_id, Ideal.map_span, Set.image_singleton] at hstalk
      have hmax_stalk : (Sp.ideal yc.asIdeal).stalk yc = IsLocalRing.maximalIdeal ((Sp (Polynomial Kbar)).Os yc) := by
        have : yc.asIdeal.IsPrime := yc.isPrime
        let : Algebra (Polynomial Kbar) ((Sp (Polynomial Kbar)).Os yc) :=
          ((Sp (Polynomial Kbar)).ptOs yc).toRingHom.toAlgebra
        have : IsLocalization.AtPrime ((Sp (Polynomial Kbar)).Os yc) yc.asIdeal :=
          Sp.isLocalization_ptOs yc
        rw [Sp.stalk_ideal]
        ext r
        obtain ⟨p, ⟨q, hq⟩, rfl⟩ := IsLocalization.exists_mk'_eq yc.asIdeal.primeCompl r
        have hq_unit : IsUnit (((Sp (Polynomial Kbar)).ptOs yc).toRingHom q) := by
          rw [← Sp.raw_apply]; exact (isUnit_sp_raw_iff q yc).mpr hq
        simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        constructor
        · intro hr hu
          have h1 : (1 : _) ∈ yc.asIdeal.map ((Sp (Polynomial Kbar)).ptOs yc).toRingHom :=
            Ideal.eq_top_of_isUnit_mem _ hr hu ▸ trivial
          have hne : (Sp.ideal yc.asIdeal).stalk yc ≠ ⊤ :=
            (Scheme.IdealSheafData.mem_support_iff_stalk_ne_top _).mp
              (by rw [Sp.mem_support_ideal])
          rw [Sp.stalk_ideal] at hne
          exact hne (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        · intro hnu_r
          have heq_r : IsLocalization.mk' ((Sp (Polynomial Kbar)).Os yc) p ⟨q, hq⟩ =
              ((Sp (Polynomial Kbar)).ptOs yc).toRingHom p * (hq_unit.unit⁻¹ : _) := by
            apply hq_unit.unit.isUnit.mul_right_cancel
            rw [mul_assoc, Units.inv_mul, mul_one]
            exact IsLocalization.mk'_spec ((Sp (Polynomial Kbar)).Os yc) p ⟨q, hq⟩
          have hp_mem : p ∈ yc.asIdeal := by
            by_contra hp
            rw [heq_r] at hnu_r
            have hp_u : IsUnit (((Sp (Polynomial Kbar)).ptOs yc).toRingHom p) := by
              rw [← Sp.raw_apply]; exact (isUnit_sp_raw_iff p yc).mpr hp
            exact hnu_r (hp_u.mul hq_unit.unit⁻¹.isUnit)
          rw [heq_r]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hp_mem)
      rw [hyc_id] at hmax_stalk
      simpa [Sp.raw_apply] using hstalk.symm.trans hmax_stalk
  have hcuts_s : Cuts (boundaryIdeal ({(ptP1K a).support} : Set P1K)) O1_P1K s := by
    refine ⟨hs_reg, fun x => ?_⟩
    by_cases hu : IsUnit (s x)
    · have hnot : x ∉ ({(ptP1K a).support} : Set P1K) := by
        rw [← hzero_set]; exact not_not.mpr (hs_reg.mem_unitOpen.mpr hu)
      have htop : (boundaryIdeal ({(ptP1K a).support} : Set P1K)).stalk x = ⊤ :=
        not_ne_iff.mp (mt (Scheme.IdealSheafData.mem_support_iff_stalk_ne_top _).mpr
          (by rwa [mem_support_boundaryIdeal hcl]))
      rw [htop, Ideal.span_singleton_eq_top.mpr hu]
    · have hx_mem : x ∈ ({(ptP1K a).support} : Set P1K) := by
        rw [← hzero_set]; exact fun h => hu (hs_reg.mem_unitOpen.mp h)
      rw [stalk_boundaryIdeal_eq_maximalIdeal π1K hcl hne hx_mem, hmax_s x hu]
  exact (cuts_boundary hcart).isomorphic hcuts_s hcart

/-- For any finite set `s : Finset (Option Kbar)`, `boundaryLine (ptP1K '' s) ≅ O1_P1K ^ s.card`. -/
lemma boundaryLine_finset_P1K (s : Finset (Option Kbar)) :
    (boundaryLine ((fun a => (ptP1K a).support) '' (s : Set (Option Kbar)))).Isomorphic
      (O1_P1K ^ s.card) := by
  have : IsIntegral P1K := projectiveLine_isIntegral Kbar
  have : SmoothOfRelativeDimension 1 π1K := projectiveLine_smoothOfRelativeDimension (Sp Kbar)
  have : Smooth π1K := SmoothOfRelativeDimension.smooth 1 π1K
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.coe_empty, Set.image_empty, Finset.card_empty, pow_zero] using
      boundaryLine_empty (X := P1K)
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Finset.card_insert_of_notMem ha, pow_succ',
      ← Set.singleton_union]
    let D₁ : Set P1K := {(ptP1K a).support}
    let D₂ : Set P1K := (fun b => (ptP1K b).support) '' (s : Set (Option Kbar))
    have hD₁_cl : IsClosed D₁ := ptP1K_support_isClosed a
    have hD₂_cl : IsClosed D₂ := by
      have hfin : D₂.Finite := s.finite_toSet.image _
      rw [← Set.biUnion_of_singleton D₂]
      exact hfin.isClosed_biUnion fun x ⟨b, _, hb⟩ => hb ▸ ptP1K_support_isClosed b
    have hdisj : Disjoint D₁ D₂ := by
      rw [Set.disjoint_singleton_left]
      rintro ⟨b, hbs, hab⟩
      exact ha (ptP1K_support_inj hab ▸ hbs)
    have hD₁_ne : D₁ ≠ Set.univ := fun hu => by
      have h1 : genericPoint P1K = (ptP1K a).support :=
        Set.mem_singleton_iff.mp (hu.ge (Set.mem_univ _))
      exact genericPoint_not_closed π1K (h1 ▸ hD₁_cl)
    have hD₂_ne : D₂ ≠ Set.univ := fun hu => by
      have hfin : (Set.univ : Set P1K).Finite := hu ▸ s.finite_toSet.image _
      have hdisc : DiscreteTopology P1K := by
        have : Finite P1K := Set.finite_univ_iff.mp hfin
        have : JacobsonSpace P1K := LocallyOfFiniteType.jacobsonSpace π1K
        exact JacobsonSpace.discreteTopology (Set.toFinite _)
      have h0 : topologicalKrullDim P1K ≤ 0 := topologicalKrullDim_zero_of_discreteTopology P1K
      rw [dim_smoothCurve π1K] at h0
      exact not_le_of_gt (by decide : (0 : WithBot ℕ∞) < 1) h0
    have hD₁_cart : (boundaryIdeal D₁).IsCartier := (Lang.curve_snc π1K hD₁_cl hD₁_ne).isCartier
    have hD₂_cart : (boundaryIdeal D₂).IsCartier := (Lang.curve_snc π1K hD₂_cl hD₂_ne).isCartier
    have hmul : boundaryIdeal (D₁ ∪ D₂) = boundaryIdeal D₁ * boundaryIdeal D₂ := by
      apply Scheme.IdealSheafData.ext_stalk
      intro x
      rw [Scheme.IdealSheafData.stalk_mul]
      have hunion_inf : boundaryIdeal (D₁ ∪ D₂) = boundaryIdeal D₁ ⊓ boundaryIdeal D₂ := by
        rw [boundaryIdeal_of_isClosed (hD₁_cl.union hD₂_cl), boundaryIdeal_of_isClosed hD₁_cl,
          boundaryIdeal_of_isClosed hD₂_cl]
        exact Scheme.IdealSheafData.vanishingIdeal_sup ⟨D₁, hD₁_cl⟩ ⟨D₂, hD₂_cl⟩
      rw [hunion_inf, Scheme.IdealSheafData.stalk_inf]
      by_cases hx1 : x ∈ D₁
      · have hx2 : x ∉ D₂ := Set.disjoint_left.mp hdisj hx1
        have htop2 : (boundaryIdeal D₂).stalk x = ⊤ :=
          not_ne_iff.mp (mt (Scheme.IdealSheafData.mem_support_iff_stalk_ne_top (boundaryIdeal D₂)).mpr
            (by rwa [mem_support_boundaryIdeal hD₂_cl]))
        rw [htop2, inf_top_eq, Ideal.mul_top]
      · have htop1 : (boundaryIdeal D₁).stalk x = ⊤ :=
          not_ne_iff.mp (mt (Scheme.IdealSheafData.mem_support_iff_stalk_ne_top (boundaryIdeal D₁)).mpr
            (by rwa [mem_support_boundaryIdeal hD₁_cl]))
        rw [htop1, top_inf_eq, Ideal.top_mul]
    exact (boundaryLine_union_of_mul hD₁_cart hD₂_cart hmul).trans
      ((boundaryLine_singleton_P1K a).mul ih)

/-- Hurwitz + discrepancy bound on `bcK E.c₀`: `2 * genus - 2 ≤ degree (canonical (bcKπ E.c₀))`. -/
lemma two_mul_genus_sub_two_le_degree_canonical (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    letI : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
    2 * (genus (bcK E.c₀).Fn : ℤ) - 2 ≤ Numerical.degree (canonical (bcKπ E.c₀)) := by
  let : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
  have : IsCurve (bcK E.c₀).Fn := isCurve_bcK E hk hl hS
  have : FunctionFieldTheory := functionFieldTheory
  have : IsIntegral P1K := projectiveLine_isIntegral Kbar
  have : SmoothOfRelativeDimension 1 π1K := projectiveLine_smoothOfRelativeDimension (Sp Kbar)
  have : Smooth π1K := SmoothOfRelativeDimension.smooth 1 π1K
  have : Smooth (bcKπ E.c₀) := SmoothOfRelativeDimension.smooth 1 (bcKπ E.c₀)
  obtain ⟨e, he⟩ := exists_closedPoints_equiv_place (bcKπ E.c₀) (isCurve_bcK E hk hl hS)
  have hx_nc : Nonconstant (xFnK E) := xFnK_nonconstant E hl hS
  obtain ⟨s, hs_hurwitz⟩ := functionFieldTheory.hurwitz hx_nc
  let B : Set P1K := (fun a => (ptP1K a).support) '' (s : Set (Option Kbar))
  let EX : Set (bcK E.c₀) := xK E ⁻¹' B
  have hB_cl : IsClosed B := by
    have hfin : B.Finite := s.finite_toSet.image _
    rw [← Set.biUnion_of_singleton B]
    exact hfin.isClosed_biUnion fun x ⟨a, _, ha⟩ => ha ▸ ptP1K_support_isClosed a
  have hB_ne : B ≠ Set.univ := fun hu => by
    have hfin : (Set.univ : Set P1K).Finite := hu ▸ s.finite_toSet.image _
    have : Finite P1K := Set.finite_univ_iff.mp hfin
    have : JacobsonSpace P1K := LocallyOfFiniteType.jacobsonSpace π1K
    have : DiscreteTopology P1K := JacobsonSpace.discreteTopology (Set.toFinite _)
    have h0 : topologicalKrullDim P1K ≤ 0 := topologicalKrullDim_zero_of_discreteTopology P1K
    rw [dim_smoothCurve π1K] at h0
    exact not_le_of_gt (by decide : (0 : WithBot ℕ∞) < 1) h0
  have hxK_dom : IsDominant (xK E) := by
    -- `xK E` is nonconstant (`xFnK E` is nonconstant) on the integral curve `bcK E.c₀`,
    -- hence its image closure is `P1K`.
    rw [isDominant_iff]
    by_contra hne
    have hcl_ne : closure (Set.range (xK E)) ≠ Set.univ := fun h =>
      hne (dense_iff_closure_eq.mpr h)
    have hfin := (Lang.curve_finite π1K isClosed_closure hcl_ne).1
    -- Contradicts `E.S₃` giving infinitely many distinct images under `xK E`.
    have : Infinite E.S₃ := E.hS₃_inf.to_subtype
    have hvals_fin : (Set.range (fun p : E.S₃ => (pt1 ((p.1.1 + k - 1 : ℕ) : ℤ)).support)).Finite := by
      have hsub : Set.range (fun p : E.S₃ => (pt1 ((p.1.1 + k - 1 : ℕ) : ℤ)).support) ⊆
          p1KToQ '' closure (Set.range (xK E)) := by
        rintro _ ⟨p, rfl⟩
        let qK := liftPtToK E (E.lift p.1 p.2) (E.lift_c₀ p.1 p.2)
        refine ⟨xK E qK.support, subset_closure ⟨qK.support, rfl⟩, ?_⟩
        rw [← Scheme.Hom.comp_apply, xK_p1KToQ, Scheme.Hom.comp_apply,
          ← Scheme.pt.support_pt, bcKProj_liftPtToK, Scheme.pt.support_map,
          ← Scheme.pt.support_pt, E.lift_x_f p.1 p.2]
      exact (hfin.image p1KToQ).subset hsub
    have hfst_inf : (Prod.fst '' E.S₃).Infinite := by
      intro hfin_fst
      obtain ⟨M, hM⟩ := hfin_fst.bddAbove
      have hsub : E.S₃ ⊆ { p ∈ E.S₃ | p.1 ≤ M } := fun p hp => ⟨hp, hM ⟨p, hp, rfl⟩⟩
      exact E.hS₃_inf ((finite_fst_le_of_equalSupport hl E.S₃
        (fun q hq => hS q (E.hS₃_sub hq)) M).subset hsub)
    have hinj_pt1 : Function.Injective (fun x : ℕ => (pt1 ((x + k - 1 : ℕ) : ℤ)).support) := by
      intro x₁ x₂ h
      have hrat : ∀ z : ℤ, π1.pt (pt1 z) = Sp.pt (RingHom.id ℚ) := fun z =>
        ProjectiveLine.π_pt_mkPt 0 (Sp.pt (RingHom.id ℚ)) (z : ℚ)
      have hpt := Scheme.pt.rational_ext π1 (hrat _) (hrat _) h
      have hq : (((x₁ + k - 1 : ℕ) : ℤ) : ℚ) = (((x₂ + k - 1 : ℕ) : ℤ) : ℚ) :=
        ((ProjectiveLine.mkPt_inj 0 _ _ _ _).mp hpt).2
      have hn : x₁ + k - 1 = x₂ + k - 1 := by exact_mod_cast hq
      omega
    have hinf2 := (hfst_inf.image hinj_pt1.injOn)
    have hsub2 : (fun x : ℕ => (pt1 ((x + k - 1 : ℕ) : ℤ)).support) '' (Prod.fst '' E.S₃) ⊆
        Set.range (fun p : E.S₃ => (pt1 ((p.1.1 + k - 1 : ℕ) : ℤ)).support) := by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
    exact hinf2 (hvals_fin.subset hsub2)
  have : IsDominant (xK E) := hxK_dom
  have hEX_cl : IsClosed EX := hB_cl.preimage (xK E).continuous
  have hEX_ne : EX ≠ Set.univ := by
    intro hu
    have hgen : xK E (genericPoint (bcK E.c₀)) ∈ B := hu.ge (Set.mem_univ _)
    rw [(xK E).genericPoint_map] at hgen
    have hB_clpts := (Lang.curve_finite π1K hB_cl hB_ne).2
    exact genericPoint_not_closed π1K (hB_clpts hgen)
  -- `xK E` is étale at `genericPoint (bcK E.c₀)` because `CharZero Kbar` gives separability.
  have het_gen : (xK E).EtaleAt (genericPoint (bcK E.c₀)) := by
    have : LocallyOfFinitePresentation (xK E) := by
      have : IsProper (bcKπ E.c₀) := IsProjective.isProper (bcKπ E.c₀)
      have : IsProper (xK E ≫ π1K) := by rw [xK_π1K]; exact inferInstance
      have : IsProper (xK E) := IsProper.of_comp (xK E) π1K
      have : AlgebraicGeometry.IsNoetherian (bcK E.c₀) := isNoetherian_of_finiteType (bcKπ E.c₀)
      have : AlgebraicGeometry.IsNoetherian P1K := isNoetherian_of_finiteType π1K
      infer_instance
    refine ⟨⟨⊤, trivial, inferInstance⟩, ?_⟩
    -- `(xK E).mapOs (genericPoint (bcK E.c₀))` is a field extension of `CharZero` fields, hence
    -- algebraic & separable & formally étale!
    let : Algebra P1K.Fn (bcK E.c₀).Fn := (xK E).mapFn.toAlgebra
    have : CharZero P1K.Fn := charZero_of_injective_ringHom π1K.spFn.injective
    have : Algebra.IsAlgebraic P1K.Fn (bcK E.c₀).Fn := by
      have hfin_x : Module.Finite Kbar⟮xFnK E⟯ (bcK E.c₀).Fn := hx_nc.finite
      have hx_in : xFnK E ∈ Set.range (xK E).mapFn := by
        refine ⟨P1K.atGen (PSpace.relX (Sp Kbar) 1) / P1K.atGen (PSpace.relX (Sp Kbar) 0), ?_⟩
        rw [map_div₀, ← (xK E).atGen_rawMap, ← (xK E).atGen_rawMap, xFnK_eq_div]
      obtain ⟨tP, htP⟩ := hx_in
      let R_x : IntermediateField Kbar (bcK E.c₀).Fn :=
        { (xK E).mapFn.fieldRange with
          algebraMap_mem' := fun c => ⟨π1K.spFn c, by
            rw [← Scheme.Hom.spFn_comp, xK_π1K]; rfl⟩ }
      have hK_le : Kbar⟮xFnK E⟯ ≤ R_x :=
        IntermediateField.adjoin_simple_le_iff.mpr ⟨tP, htP⟩
      have hsub_fin : Module.Finite P1K.Fn (bcK E.c₀).Fn := by
        let eP : P1K.Fn ≃+* (xK E).mapFn.range :=
          RingEquiv.ofBijective (xK E).mapFn.rangeRestrict
            ⟨fun a b h => (xK E).mapFn.injective (congrArg Subtype.val h),
              (xK E).mapFn.rangeRestrict_surjective⟩
        let f_sub : Kbar⟮xFnK E⟯ →+* P1K.Fn :=
          eP.symm.toRingHom.comp (Subring.inclusion fun u hu => hK_le hu)
        let : Algebra Kbar⟮xFnK E⟯ P1K.Fn := f_sub.toAlgebra
        have : IsScalarTower Kbar⟮xFnK E⟯ P1K.Fn (bcK E.c₀).Fn :=
          IsScalarTower.of_algebraMap_eq fun u => by
            change u.1 = (xK E).mapFn (f_sub u)
            exact (congrArg Subtype.val (eP.apply_symm_apply ⟨u.1, hK_le u.2⟩)).symm
        exact Module.Finite.of_restrictScalars_finite Kbar⟮xFnK E⟯ P1K.Fn (bcK E.c₀).Fn
      exact Algebra.IsAlgebraic.of_finite P1K.Fn (bcK E.c₀).Fn
    have : Algebra.IsSeparable P1K.Fn (bcK E.c₀).Fn := inferInstance
    have hfe_map : Algebra.FormallyEtale P1K.Fn (bcK E.c₀).Fn :=
      Algebra.FormallyEtale.of_isSeparable P1K.Fn (bcK E.c₀).Fn
    change ((xK E).mapOs (genericPoint (bcK E.c₀))).FormallyEtale
    have hfe : ∀ (y : P1K) (_hy : y = genericPoint P1K) (f : P1K.Os y →+* (bcK E.c₀).Fn),
        (∀ a, f a = (xK E).mapFn (P1K.toFn y a)) → f.FormallyEtale := by
      rintro _ rfl f hf
      have hf_eq : f = (xK E).mapFn := by ext a; rw [hf, P1K.toFn_genericPoint]; rfl
      rw [hf_eq]
      exact hfe_map
    exact hfe _ (xK E).genericPoint_map _ fun a => by
      have h1 := (xK E).mapFn_toFn (genericPoint (bcK E.c₀)) a
      rw [(bcK E.c₀).toFn_genericPoint] at h1
      exact h1.symm
  -- Apply `canonicalSpec.discrepancy` to `xK E : bcK E.c₀ ⟶ P1K`!
  obtain ⟨t_disc, ht_reg, ht_unit⟩ :=
    canonicalSpec.discrepancy (xK E) (f := π1K) (D := B)
      (Lang.curve_snc π1K hB_cl hB_ne).nc
      (by rw [xK_π1K]; exact Lang.curve_snc (bcKπ E.c₀) hEX_cl hEX_ne)
      (constRdim π1K) (by rw [xK_π1K]; exact constRdim (bcKπ E.c₀))
  have ht_ne : t_disc ≠ 0 := fun h0 =>
    (ht_unit (genericPoint (bcK E.c₀)) het_gen).ne_zero (congrFun h0 _)
  rw [xK_π1K] at ht_reg
  have hdisc_nn : 0 ≤ Numerical.degree
      (logCanonical (bcKπ E.c₀) EX / (xK E).lineMap (logCanonical π1K B)) := by
    rw [Numerical.degree_eq_zeros (bcKπ E.c₀) (dim_bcK E) ht_reg ht_ne]
    exact Int.natCast_nonneg _
  have hdeg_le : Numerical.degree ((xK E).lineMap (logCanonical π1K B)) ≤
      Numerical.degree (logCanonical (bcKπ E.c₀) EX) := by
    have hadd := Numerical.degree_mul (bcKπ E.c₀) (dim_bcK E)
      (logCanonical (bcKπ E.c₀) EX / (xK E).lineMap (logCanonical π1K B))
      ((xK E).lineMap (logCanonical π1K B))
    rw [div_mul_cancel] at hadd
    linarith
  -- Compute RHS: `degree (logCanonical (bcKπ E.c₀) EX) = degree (canonical) + EX.ncard`
  have hRHS_eq : Numerical.degree (logCanonical (bcKπ E.c₀) EX) =
      Numerical.degree (canonical (bcKπ E.c₀)) + (EX.ncard : ℤ) := by
    unfold logCanonical
    rw [Numerical.degree_mul (bcKπ E.c₀) (dim_bcK E),
      degree_boundaryLine_eq_ncard (bcKπ E.c₀) hEX_cl hEX_ne]
  -- Identify `EX.ncard = ∑ a ∈ s, (fiber (xFnK E) a).ncard`
  have hEX_card : (EX.ncard : ℤ) = ∑ a ∈ s, ((fiber (xFnK E) a).ncard : ℤ) := by
    have hEX_fin : EX.Finite := (Lang.curve_finite (bcKπ E.c₀) hEX_cl hEX_ne).1
    have hEX_clpts : EX ⊆ closedPoints (bcK E.c₀) := (Lang.curve_finite (bcKπ E.c₀) hEX_cl hEX_ne).2
    have hdisj_fib : (s : Set (Option Kbar)).PairwiseDisjoint (fun a => fiber (xFnK E) a) := by
      intro a _ b _ hab
      exact Set.disjoint_left.mpr fun P hPa hPb => hab (hPa.symm.trans hPb)
    have himg : (⋃ a ∈ s, fiber (xFnK E) a) =
        e '' { p : closedPoints (bcK E.c₀) | p.1 ∈ EX } := by
      ext P
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, has, hPa⟩
        refine ⟨e.symm P, ?_, e.apply_symm_apply P⟩
        change xK E (e.symm P).1 ∈ B
        have hval : (e (e.symm P)).value (xFnK E) = a := by
          rw [e.apply_symm_apply]; exact hPa
        rw [place_value_xFnK_iff E hk hl hS e he (e.symm P) a] at hval
        exact ⟨a, has, hval.symm⟩
      · rintro ⟨p, hpEX, rfl⟩
        obtain ⟨a, has, ha⟩ := hpEX
        exact ⟨a, has, (place_value_xFnK_iff E hk hl hS e he p a).mpr ha.symm⟩
    have hncard_eq : EX.ncard = (⋃ a ∈ s, fiber (xFnK E) a).ncard := by
      have hset : Subtype.val '' { p : closedPoints (bcK E.c₀) | p.1 ∈ EX } = EX := by
        ext x; constructor
        · rintro ⟨p, hp, rfl⟩; exact hp
        · intro hx; exact ⟨⟨x, hEX_clpts hx⟩, hx, rfl⟩
      calc EX.ncard = (Subtype.val '' { p : closedPoints (bcK E.c₀) | p.1 ∈ EX }).ncard := by
            rw [hset]
        _ = { p : closedPoints (bcK E.c₀) | p.1 ∈ EX }.ncard :=
            Set.ncard_image_of_injective _ Subtype.val_injective
        _ = (e '' { p : closedPoints (bcK E.c₀) | p.1 ∈ EX }).ncard :=
            (Set.ncard_image_of_injective _ e.injective).symm
        _ = (⋃ a ∈ s, fiber (xFnK E) a).ncard := by rw [himg]
    have hbiUnion_card : (⋃ a ∈ (s : Set (Option Kbar)), fiber (xFnK E) a).ncard =
        ∑ a ∈ s, (fiber (xFnK E) a).ncard := by
      clear hdisj_fib himg hncard_eq hEX_fin hEX_clpts hdeg_le hRHS_eq hs_hurwitz
        hB_cl hB_ne hEX_cl hEX_ne het_gen ht_reg ht_unit ht_ne hdisc_nn
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
        have hdisj_at : Disjoint (fiber (xFnK E) a) (⋃ b ∈ (t : Set (Option Kbar)), fiber (xFnK E) b) := by
          rw [Set.disjoint_left]
          intro P hPa hPt
          simp only [Set.mem_iUnion] at hPt
          obtain ⟨b, hbt, hPb⟩ := hPt
          exact ha (hPa.symm.trans hPb ▸ hbt)
        have hfin_t : (⋃ b ∈ (t : Set (Option Kbar)), fiber (xFnK E) b).Finite :=
          t.finite_toSet.biUnion fun b _ => hx_nc.finite_fiber b
        rw [Set.ncard_union_eq hdisj_at (hx_nc.finite_fiber a) hfin_t, ih]
    rw [hncard_eq, show (⋃ a ∈ s, fiber (xFnK E) a) = ⋃ a ∈ (s : Set (Option Kbar)), fiber (xFnK E) a
      from rfl, hbiUnion_card, Nat.cast_sum]
  -- Compute LHS: `degree ((xK E).lineMap (logCanonical π1K B)) = (s.card - 2) * fdeg (xFnK E)`
  have hLHS_eq : Numerical.degree ((xK E).lineMap (logCanonical π1K B)) =
      (∑ a ∈ s, (fdeg (xFnK E) : ℤ)) - 2 * (fdeg (xFnK E) : ℤ) := by
    have hiso_log : (logCanonical π1K B).Isomorphic (O1_P1K ^ (-2 : ℤ) * O1_P1K ^ s.card) :=
      (canonical_P1 Kbar).mul (boundaryLine_finset_P1K s)
    have hiso_pull : ((xK E).lineMap (logCanonical π1K B)).Isomorphic
        (((xK E).lineMap O1_P1K) ^ (-2 : ℤ) * ((xK E).lineMap O1_P1K) ^ s.card) := by
      simpa only [map_mul, map_zpow, map_pow] using hiso_log.pull (xK E)
    rw [Numerical.degree_congr (bcKπ E.c₀) (dim_bcK E) hiso_pull,
      Numerical.degree_mul (bcKπ E.c₀) (dim_bcK E)]
    have hdeg_pow : ∀ (L : (bcK E.c₀).Line) (n : ℕ),
        Numerical.degree (L ^ n) = (n : ℤ) * Numerical.degree L := by
      intro L n
      induction n with
      | zero =>
        have h1 := Numerical.degree_mul (bcKπ E.c₀) (dim_bcK E) 1 L
        rw [one_mul] at h1
        rw [pow_zero, Nat.cast_zero, zero_mul]; omega
      | succ n ih =>
        rw [pow_succ, Numerical.degree_mul (bcKπ E.c₀) (dim_bcK E), ih, Nat.cast_succ, add_mul,
          one_mul]
    have hdeg_inv : ∀ L : (bcK E.c₀).Line, Numerical.degree L⁻¹ = -Numerical.degree L := by
      intro L
      have h1 := Numerical.degree_mul (bcKπ E.c₀) (dim_bcK E) L L⁻¹
      have h0 : Numerical.degree (1 : (bcK E.c₀).Line) = 0 := by
        simpa using hdeg_pow (1 : (bcK E.c₀).Line) 0
      rw [mul_inv_cancel, h0] at h1; omega
    have hdeg_neg2 : Numerical.degree (((xK E).lineMap O1_P1K) ^ (-2 : ℤ)) =
        -2 * Numerical.degree ((xK E).lineMap O1_P1K) := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, hdeg_inv, hdeg_pow]
      ring
    rw [hdeg_neg2, hdeg_pow, degree_xK_O1_eq_fdeg E hk hl hS, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hLHS_eq, hRHS_eq, hEX_card] at hdeg_le
  have hsum_sub : (∑ a ∈ s, ((fdeg (xFnK E) : ℤ) - ((fiber (xFnK E) a).ncard : ℤ))) =
      (∑ a ∈ s, (fdeg (xFnK E) : ℤ)) - ∑ a ∈ s, ((fiber (xFnK E) a).ncard : ℤ) :=
    Finset.sum_sub_distrib _ _
  linarith

/-- Main geometric consequence of Siegel + Hurwitz on `bcK E.c₀`:
the smooth curve `bcK E.c₀` has **genus 0** and its boundary divisor `D_bar` has **at most 2 points**. -/
theorem genus_zero_and_boundary_le_two (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    letI : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
    genus (bcK E.c₀).Fn = 0 ∧
      (bcKProj E.c₀ ⁻¹' curveBoundary E).ncard ≤ 2 := by
  let : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
  have : IsCurve (bcK E.c₀).Fn := isCurve_bcK E hk hl hS
  have : FunctionFieldTheory := functionFieldTheory
  let D_bar : Set (bcK E.c₀) := bcKProj E.c₀ ⁻¹' curveBoundary E
  have hD_cl : IsClosed D_bar :=
    (curveBoundary_isClosed E hk hl hS).preimage (bcKProj E.c₀).continuous
  have hD_ne : D_bar ≠ Set.univ := by
    intro hu
    have : Surjective (bcKProj E.c₀) :=
      MorphismProperty.of_isPullback (isPullback_bcK E).flip inferInstance
    apply curveBoundary_ne_univ E hk hl hS
    ext z
    simp only [Set.mem_univ, iff_true]
    obtain ⟨w, rfl⟩ := (bcKProj E.c₀).surjective z
    exact hu.ge (Set.mem_univ w)
  have hlog_le := degree_logCanonical_bcK_le_zero E hk hl hS
  have hlog_split : Numerical.degree (logCanonical (bcKπ E.c₀) D_bar) =
      Numerical.degree (canonical (bcKπ E.c₀)) + (D_bar.ncard : ℤ) := by
    unfold logCanonical
    rw [Numerical.degree_mul (bcKπ E.c₀) (dim_bcK E),
      degree_boundaryLine_eq_ncard (bcKπ E.c₀) hD_cl hD_ne]
  have hhur := two_mul_genus_sub_two_le_degree_canonical E hk hl hS
  -- `D_bar` is nonempty because `xFnK E` has at least one pole!
  have hD_nonempty : D_bar.Nonempty := by
    obtain ⟨e, he⟩ := exists_closedPoints_equiv_place (bcKπ E.c₀) (isCurve_bcK E hk hl hS)
    obtain ⟨P, hP_pole⟩ := (xFnK_nonconstant E hl hS).exists_pole
    let p := e.symm P
    refine ⟨p.1, ?_⟩
    have hval : (e p).value (xFnK E) = none := by
      rw [e.apply_symm_apply, Place.value_eq_none_iff]; exact hP_pole
    have hpt : xK E p.1 = (ptP1K none).support :=
      (place_value_xFnK_iff E hk hl hS e he p none).mp hval
    have hnot0 : E.x_f (bcKProj E.c₀ p.1) ∉ ProjectiveLine.chart (Sp ℚ) 0 := by
      intro h0
      have h1 : xK E p.1 ∈ p1KToQ ⁻¹ᵁ ProjectiveLine.chart (Sp ℚ) 0 := by
        change (xK E ≫ p1KToQ) p.1 ∈ ProjectiveLine.chart (Sp ℚ) 0
        rw [xK_p1KToQ]; exact h0
      rw [ProjectiveLine.map_preimage_chart, hpt] at h1
      exact ptP1K_none_support h1
    exact Or.inl (Or.inl (by rwa [inftyP1_eq_compl_chart0]))
  have hD_fin : D_bar.Finite := (Lang.curve_finite (bcKπ E.c₀) hD_cl hD_ne).1
  have hD_pos : 1 ≤ D_bar.ncard := (Set.ncard_pos hD_fin).mpr hD_nonempty
  have hineq : 2 * (genus (bcK E.c₀).Fn : ℤ) - 2 + (D_bar.ncard : ℤ) ≤ 0 := by linarith
  dsimp only [D_bar] at hD_pos hineq
  exact ⟨by omega, by omega⟩

/-! ### Section 5: `ℚ`-rational descent, `RationalParamData`, and `Bridge.arithmeticReduction` -/

/-- Symmetric value characterization for `yK E` and `yFnK E`. -/
lemma place_value_yFnK_iff (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    letI : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
    ∀ (e : closedPoints (bcK E.c₀) ≃ Place (bcK E.c₀).Fn),
      (∀ (p : closedPoints (bcK E.c₀)) (z : (bcK E.c₀).Fn),
        (e p).Reg z ↔ z ∈ (bcK E.c₀).fnLocal p.1) →
      ∀ (p : closedPoints (bcK E.c₀)) (a : Option Kbar),
        (e p).value (yFnK E) = a ↔ yK E p.1 = (ptP1K a).support := by
  let : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
  intro e he p a
  have : IsCurve (bcK E.c₀).Fn := isCurve_bcK E hk hl hS
  have : FunctionFieldTheory := functionFieldTheory
  let s0 := (yK E).rawMap (PSpace.relX (Sp Kbar) 0)
  let s1 := (yK E).rawMap (PSpace.relX (Sp Kbar) 1)
  let L := (yK E).lineMap O1_P1K
  have hs0 : L.Reg s0 := (PSpace.reg_relX (Sp Kbar) 0).pull (yK E)
  have hs1 : L.Reg s1 := (PSpace.reg_relX (Sp Kbar) 1).pull (yK E)
  have hgen : IsUnit (s0 p.1) ∨ IsUnit (s1 p.1) := by
    obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart (yK E p.1)
    fin_cases i
    · exact Or.inl (((yK E).isUnit_rawMap _ p.1).mpr ((PSpace.isUnit_relX (Sp Kbar) 0 _).mpr hi))
    · exact Or.inr (((yK E).isUnit_rawMap _ p.1).mpr ((PSpace.isUnit_relX (Sp Kbar) 1 _).mpr hi))
  have hy_ratio : yFnK E =
      (bcK E.c₀).toFn p.1 (s1 p.1) / (bcK E.c₀).toFn p.1 (s0 p.1) := by
    rw [yFnK_eq_div, (hs1 p.1).toFn, (hs0 p.1).toFn,
      mul_div_mul_left _ _ (L.coeff_ne_zero p.1)]
  have hord_unit : ∀ r : (bcK E.c₀).Os p.1,
      IsUnit r → (e p).ord ((bcK E.c₀).toFn p.1 r) = 0 := by
    intro r hu
    exact le_antisymm ((e p).reg_inv_iff.mp ((he p _).mpr ((bcK E.c₀).toFn_inv_mem hu)))
      ((he p _).mpr ((bcK E.c₀).toFn_mem p.1 r))
  have hord_nonunit : ∀ r : (bcK E.c₀).Os p.1, r ≠ 0 →
      ¬ IsUnit r → 0 < (e p).ord ((bcK E.c₀).toFn p.1 r) := by
    intro r hr0 hnu
    have hge : 0 ≤ (e p).ord ((bcK E.c₀).toFn p.1 r) := (he p _).mpr ((bcK E.c₀).toFn_mem p.1 r)
    rcases hge.eq_or_lt with h0 | hlt
    · exfalso
      obtain ⟨b, hb⟩ := (he p _).mp ((e p).reg_inv_iff.mpr h0.symm.le)
      have hmul : r * b = 1 := (bcK E.c₀).toFn_injective p.1 (by
        rw [map_mul, map_one, hb,
          mul_inv_cancel₀ ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hr0)])
      exact hnu ⟨⟨r, b, hmul, mul_comm r b ▸ hmul⟩, rfl⟩
    · exact hlt
  have hs0_ne : s0 p.1 ≠ 0 := by
    intro h0
    have hgen0 : (bcK E.c₀).atGen s0 = 0 := by
      have := (hs0 p.1).toFn
      rw [h0, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (L.coeff_ne_zero p.1)
    exact (yFnK_nonconstant E hk hS).ne_zero (by rw [yFnK_eq_div, hgen0, div_zero])
  cases a with
  | none =>
    rw [Place.value_eq_none_iff]
    have hiff_chart : yK E p.1 = (ptP1K none).support ↔
        yK E p.1 ∉ ProjectiveLine.chart (Sp Kbar) 0 := by
      have hrange := ProjectiveLine.range_infty (Sp Kbar)
      rw [range_infty_P1K] at hrange
      exact Set.ext_iff.mp hrange (yK E p.1)
    rw [hiff_chart]
    change (e p).ord (yFnK E) < 0 ↔ yK E p.1 ∉ PSpace.relChart (Sp Kbar) 0
    rw [← PSpace.isUnit_relX (Sp Kbar) 0 (yK E p.1),
      ← (yK E).isUnit_rawMap (PSpace.relX (Sp Kbar) 0) p.1]
    change (e p).ord (yFnK E) < 0 ↔ ¬ IsUnit (s0 p.1)
    constructor
    · intro hlt hu0
      have hreg : (e p).Reg (yFnK E) := by
        rw [hy_ratio, div_eq_mul_inv]
        exact (e p).reg_mul ((he p _).mpr ((bcK E.c₀).toFn_mem p.1 _))
          ((he p _).mpr ((bcK E.c₀).toFn_inv_mem hu0))
      exact hlt.not_ge hreg
    · intro hnu0
      have hu1 : IsUnit (s1 p.1) := hgen.resolve_left hnu0
      rw [hy_ratio, (e p).ord_div ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hu1.ne_zero)
        ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hs0_ne), hord_unit _ hu1]
      have hpos := hord_nonunit _ hs0_ne hnu0
      omega
  | some c =>
    rw [Place.value_eq_iff_van]
    let sc : P1K.Raw := PSpace.poly (MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0)
    have hsc_raw : (yK E).rawMap sc = s1 - (bcKπ E.c₀).spCoord c * s0 := by
      change (yK E).rawMap (PSpace.poly _) = _
      rw [PSpace.rawMap_poly]
      change (yK E ≫ π1K).polyRaw (fun i => (yK E).rawMap (PSpace.relX (Sp Kbar) i)) _ = _
      rw [yK_π1K]
      simp [Scheme.Hom.polyRaw, s0, s1]
    have hpt_iff : yK E p.1 = (ptP1K (some c)).support ↔ ¬ IsUnit ((yK E).rawMap sc p.1) := by
      rw [(yK E).isUnit_rawMap sc p.1]
      constructor
      · intro hy hu
        rw [hy] at hu
        have hev : (ptP1K (some c)).eval sc = 0 := by
          rw [PSpace.eval_poly]
          have hπx : (prod.fst : P1K ⟶ Sp Kbar).pt (ptP1K (some c)) = Sp.pt (RingHom.id Kbar) :=
            ProjectiveLine.π_pt_mkPt 0 _ _
          have h01 := eval_relX_mkPt_zero (Sp.pt (RingHom.id Kbar)) c
          rw [hπx]
          simp [ptP1K, h01.2]
          ring
        have hu' : IsUnit ((ptP1K (some c)).eval sc) :=
          (isUnit_map_iff (ptP1K (some c)).evalOs _).mpr hu
        rw [hev] at hu'
        exact not_isUnit_zero hu'
      · intro hnu
        have hmem0 : yK E p.1 ∈ ProjectiveLine.chart (Sp Kbar) 0 := by
          by_contra hnm
          have hu1 : IsUnit (PSpace.relX (Sp Kbar) 1 (yK E p.1)) := by
            obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart (yK E p.1)
            fin_cases i
            · exact (hnm hi).elim
            · exact (PSpace.isUnit_relX (Sp Kbar) 1 _).mpr hi
          have hnu0 : ¬ IsUnit (PSpace.relX (Sp Kbar) 0 (yK E p.1)) :=
            mt (PSpace.isUnit_relX (Sp Kbar) 0 _).mp hnm
          have hsc_val : sc (yK E p.1) =
              PSpace.relX (Sp Kbar) 1 (yK E p.1) -
              π1K.spOs (yK E p.1) c * PSpace.relX (Sp Kbar) 0 (yK E p.1) := by
            change π1K.polyRaw (fun i => PSpace.relX (Sp Kbar) i) _ (yK E p.1) = _
            simp [Scheme.Hom.polyRaw, Scheme.Hom.spOs_apply]
          exact hnu (by
            rw [hsc_val]
            exact isUnit_sub_of_isUnit_of_not_isUnit hu1
              (fun hu => hnu0 (isUnit_of_mul_isUnit_right hu)))
        have hy_cl : IsClosed ({yK E p.1} : Set P1K) := by
          have : IsProper (bcKπ E.c₀) := IsProjective.isProper (bcKπ E.c₀)
          have : IsProper (yK E ≫ π1K) := by rw [yK_π1K]; exact inferInstance
          have : IsProper (yK E) := IsProper.of_comp (yK E) π1K
          simpa only [Set.image_singleton] using (yK E).isClosedMap {p.1} p.2
        let q : P1K.pt Kbar := ⟨pointOfClosedPoint π1K (yK E p.1) hy_cl⟩
        have hq_supp : q.support = yK E p.1 :=
          pointOfClosedPoint_apply π1K (yK E p.1) hy_cl (IsLocalRing.closedPoint Kbar)
        have hq_π : π1K.pt q = Sp.pt (RingHom.id Kbar) :=
          Scheme.pt.ext ((pointOfClosedPoint_comp π1K (yK E p.1) hy_cl).trans Sp.map_id.symm)
        obtain ⟨c', hc'⟩ := (ProjectiveLine.support_mem_chart_iff q 0).mp (hq_supp.symm ▸ hmem0)
        rw [hq_π] at hc'
        have hc'_eq : c' = c := by
          have hnu_q : ¬ IsUnit (q.eval sc) := by
            rw [Scheme.pt.eval_def, isUnit_map_iff, hq_supp]; exact hnu
          have hev_q : q.eval sc = (c' - c) * q.eval (PSpace.relX (Sp Kbar) 0) := by
            rw [hc', PSpace.eval_poly]
            have hπx : (prod.fst : P1K ⟶ Sp Kbar).pt (ProjectiveLine.mkPt 0 (Sp.pt (RingHom.id Kbar)) c') =
                Sp.pt (RingHom.id Kbar) := ProjectiveLine.π_pt_mkPt 0 _ _
            have h01 := eval_relX_mkPt_zero (Sp.pt (RingHom.id Kbar)) c'
            rw [hπx]
            simp [h01.2]; ring
          have hu0_q : IsUnit (q.eval (PSpace.relX (Sp Kbar) 0)) := by
            rw [hc']; exact (eval_relX_mkPt_zero (Sp.pt (RingHom.id Kbar)) c').1
          rw [hev_q, IsUnit.mul_iff] at hnu_q
          have h0 : c' - c = 0 := by
            by_contra hne
            exact hnu_q ⟨isUnit_iff_ne_zero.mpr hne, hu0_q⟩
          exact sub_eq_zero.mp h0
        rw [← hq_supp, hc', hc'_eq]; rfl
    rw [hpt_iff, hsc_raw]
    have hdiff : yFnK E - algebraMap Kbar (bcK E.c₀).Fn c =
        (bcK E.c₀).toFn p.1 ((s1 - (bcKπ E.c₀).spCoord c * s0) p.1) /
        (bcK E.c₀).toFn p.1 (s0 p.1) := by
      rw [hy_ratio, Pi.sub_apply, Pi.mul_apply, map_sub, map_mul,
        show (bcK E.c₀).toFn p.1 ((bcKπ E.c₀).spCoord c p.1) =
          algebraMap Kbar (bcK E.c₀).Fn c from (bcKπ E.c₀).toFn_spOs p.1 c,
        sub_div, mul_div_cancel_right₀ _ ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hs0_ne)]
    have hdiff_ne : yFnK E - algebraMap Kbar (bcK E.c₀).Fn c ≠ 0 :=
      (yFnK_nonconstant E hk hS).sub_algebraMap c |>.ne_zero
    have hnum_ne : (s1 - (bcKπ E.c₀).spCoord c * s0) p.1 ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_div] at hdiff; exact hdiff_ne hdiff
    rw [(e p).van_iff hdiff_ne, hdiff,
      (e p).ord_div ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hnum_ne)
        ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective p.1)).mpr hs0_ne)]
    constructor
    · intro hpos hu
      have h0 : (e p).ord ((bcK E.c₀).toFn p.1 ((s1 - (bcKπ E.c₀).spCoord c * s0) p.1)) = 0 :=
        hord_unit _ hu
      have hge0 : 0 ≤ (e p).ord ((bcK E.c₀).toFn p.1 (s0 p.1)) :=
        (he p _).mpr ((bcK E.c₀).toFn_mem p.1 _)
      omega
    · intro hnu
      have hu0 : IsUnit (s0 p.1) := by
        by_contra hnu0
        have hu1 : IsUnit (s1 p.1) := hgen.resolve_left hnu0
        exact hnu (isUnit_sub_of_isUnit_of_not_isUnit hu1
          (fun hu => hnu0 (isUnit_of_mul_isUnit_right hu)))
      rw [hord_unit _ hu0, sub_zero]
      exact hord_nonunit _ hnum_ne hnu

private lemma flat_field_hom {k₁ k₂ : Type} [Field k₁] [Field k₂] (σ : k₁ →+* k₂) : σ.Flat := by
  let := σ.toAlgebra
  exact inferInstanceAs (Module.Flat k₁ k₂)

private noncomputable def ratFuncRingEquiv {K F : Type*} [Field K] [Field F] [Algebra K F]
    (t : F) (ht : Transcendental K t) (htop : K⟮t⟯ = ⊤) : RatFunc K ≃+* F :=
  let e := RatFunc.algEquivOfTranscendental t ht
  { toFun := fun r => (e r).1
    invFun := fun z => e.symm ⟨z, by rw [htop]; trivial⟩
    left_inv := fun r => e.symm_apply_apply r
    right_inv := fun z => congrArg Subtype.val (e.apply_symm_apply ⟨z, by rw [htop]; trivial⟩)
    map_mul' := fun a b => by rw [map_mul]; rfl
    map_add' := fun a b => by rw [map_add]; rfl }

private lemma ratFuncRingEquiv_apply {K F : Type*} [Field K] [Field F] [Algebra K F]
    (t : F) (ht : Transcendental K t) (htop : K⟮t⟯ = ⊤) (r : RatFunc K) :
    ratFuncRingEquiv t ht htop r = Polynomial.aeval t r.num / Polynomial.aeval t r.denom :=
  RatFunc.algEquivOfTranscendental_apply t ht r

private lemma ratFuncRingEquiv_X {K F : Type*} [Field K] [Field F] [Algebra K F]
    (t : F) (ht : Transcendental K t) (htop : K⟮t⟯ = ⊤) :
    ratFuncRingEquiv t ht htop RatFunc.X = t :=
  RatFunc.algEquivOfTranscendental_X t ht

/-- Genus-0 descent via `LowGenus.exists_line` and `exists_unit_flat`: produces a `ℚ`-rational
coordinate `t ∈ E.C₀.Fn` whose base change `t_K` has `fdeg t_K = 1` (single simple pole at the
lift of a `ℚ`-point `q₀ ∈ E.C₀(ℚ)`), together with a regular section presentation `t = t_raw / σ₀`. -/
lemma exists_rat_param_fn (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    letI : Algebra ℚ E.C₀.Fn := E.c₀.spFn.toAlgebra
    letI : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
    ∃ (q₀ : E.C₀) (t_raw : E.C₀.Raw) (t : E.C₀.Fn),
      IsClosed ({q₀} : Set E.C₀) ∧
      ({q₀} : Set E.C₀) ≠ Set.univ ∧
      (boundaryLine ({q₀} : Set E.C₀)).Reg t_raw ∧
      IsUnit (t_raw q₀) ∧
      t = E.C₀.atGen t_raw / E.C₀.atGen (boundarySection ({q₀} : Set E.C₀)) ∧
      Nonconstant ((bcKProj E.c₀).mapFn t) ∧
      fdeg ((bcKProj E.c₀).mapFn t) = 1 := by
  let : Algebra ℚ E.C₀.Fn := E.c₀.spFn.toAlgebra
  let : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
  have : IsCurve (bcK E.c₀).Fn := isCurve_bcK E hk hl hS
  have : FunctionFieldTheory := functionFieldTheory
  have : Smooth E.c₀ := SmoothOfRelativeDimension.smooth 1 E.c₀
  have : IsProper E.c₀ := IsProjective.isProper E.c₀
  have : CompactSpace E.C₀ := QuasiCompact.compactSpace_of_compactSpace E.c₀
  have : QuasiSeparatedSpace E.C₀ := quasiSeparatedSpace_of_quasiSeparated E.c₀
  have : Smooth (bcKπ E.c₀) := SmoothOfRelativeDimension.smooth 1 (bcKπ E.c₀)
  obtain ⟨hg0, _⟩ := genus_zero_and_boundary_le_two E hk hl hS
  obtain ⟨e, he⟩ := exists_closedPoints_equiv_place (bcKπ E.c₀) (isCurve_bcK E hk hl hS)
  -- Pick a `ℚ`-point `P₀ = E.lift p₀ hp₀` of `E.C₀` and its unique lift `P₀K` to `bcK E.c₀`.
  obtain ⟨p₀, hp₀⟩ := E.hS₃_inf.nonempty
  let P₀ : E.C₀.pt ℚ := E.lift p₀ hp₀
  let q₀ : E.C₀ := P₀.support
  let P₀K : (bcK E.c₀).pt Kbar := liftPtToK E P₀ (E.lift_c₀ p₀ hp₀)
  let q₀K : bcK E.c₀ := P₀K.support
  have hq₀_cl : IsClosed ({q₀} : Set E.C₀) := by
    have : IsClosedImmersion P₀.hom := by
      have hfac : P₀.hom ≫ E.c₀ = 𝟙 (Sp ℚ) := by
        have := congrArg Scheme.pt.hom (E.lift_c₀ p₀ hp₀)
        simpa only [Scheme.pt.hom_pt, Sp.hom_pt, Sp.map_id] using this
      have : IsClosedImmersion (P₀.hom ≫ E.c₀) := by rw [hfac]; infer_instance
      exact IsClosedImmersion.of_comp P₀.hom E.c₀
    have heq : Set.range P₀.hom = {q₀} := by
      ext x; constructor
      · rintro ⟨z, rfl⟩; rw [Subsingleton.elim z (IsLocalRing.closedPoint ℚ)]; rfl
      · rintro rfl; exact ⟨IsLocalRing.closedPoint ℚ, rfl⟩
    rw [← heq]
    exact P₀.hom.isClosedEmbedding.isClosed_range
  have hq₀_ne : ({q₀} : Set E.C₀) ≠ Set.univ := by
    intro hu
    obtain ⟨p₁, hp₁⟩ := (E.hS₃_inf.sdiff (Set.finite_singleton p₀)).nonempty
    have h1 : (E.lift p₁ hp₁.1).support = q₀ := Set.mem_singleton_iff.mp (hu.ge (Set.mem_univ _))
    exact hp₁.2 (E.lift_support_inj hp₁.1 hp₀ h1)
  have hq₀K_cl : IsClosed ({q₀K} : Set (bcK E.c₀)) := by
    have : IsClosedImmersion P₀K.hom := by
      have hfac : P₀K.hom ≫ bcKπ E.c₀ = 𝟙 (Sp Kbar) := by
        have := congrArg Scheme.pt.hom (bcKπ_liftPtToK E P₀ (E.lift_c₀ p₀ hp₀))
        simpa only [Scheme.pt.hom_pt, Sp.hom_pt, Sp.map_id] using this
      have : IsClosedImmersion (P₀K.hom ≫ bcKπ E.c₀) := by rw [hfac]; infer_instance
      exact IsClosedImmersion.of_comp P₀K.hom (bcKπ E.c₀)
    have heq : Set.range P₀K.hom = {q₀K} := by
      ext x; constructor
      · rintro ⟨z, rfl⟩; rw [Subsingleton.elim z (IsLocalRing.closedPoint Kbar)]; rfl
      · rintro rfl; exact ⟨IsLocalRing.closedPoint Kbar, rfl⟩
    rw [← heq]
    exact P₀K.hom.isClosedEmbedding.isClosed_range
  have hbc_q₀K : bcKProj E.c₀ q₀K = q₀ := by
    rw [← Scheme.pt.support_pt, bcKProj_liftPtToK, Scheme.pt.support_map]
  -- Preimage `bcKProj E.c₀ ⁻¹' {q₀}` equals `{q₀K}` (since `q₀` is a `ℚ`-rational point!).
  have hpre_q₀ : bcKProj E.c₀ ⁻¹' ({q₀} : Set E.C₀) = {q₀K} := by
    ext x
    constructor
    · intro hx
      have hcl_x : IsClosed ({x} : Set (bcK E.c₀)) := by
        have hpre_ne : bcKProj E.c₀ ⁻¹' ({q₀} : Set E.C₀) ≠ Set.univ := by
          intro hu
          have : Surjective (bcKProj E.c₀) :=
            MorphismProperty.of_isPullback (isPullback_bcK E).flip inferInstance
          apply hq₀_ne
          ext z; simp only [Set.mem_univ, iff_true]
          obtain ⟨w, rfl⟩ := (bcKProj E.c₀).surjective z
          exact hu.ge (Set.mem_univ w)
        exact (Lang.curve_finite (bcKπ E.c₀) (hq₀_cl.preimage (bcKProj E.c₀).continuous) hpre_ne).2 hx
      -- Construct `Kbar`-point `qx` with support `x` via `pointOfClosedPoint`.
      let qx : (bcK E.c₀).pt Kbar := ⟨pointOfClosedPoint (bcKπ E.c₀) x hcl_x⟩
      have hqx_supp : qx.support = x :=
        pointOfClosedPoint_apply (bcKπ E.c₀) x hcl_x (IsLocalRing.closedPoint Kbar)
      have hqx_π : (bcKπ E.c₀).pt qx = Sp.pt (RingHom.id Kbar) :=
        Scheme.pt.ext ((pointOfClosedPoint_comp (bcKπ E.c₀) x hcl_x).trans Sp.map_id.symm)
      -- Pushforward `(bcKProj E.c₀).pt qx : E.C₀.pt Kbar` has support `q₀ = P₀.support`, hence
      -- equals `P₀.map (algebraMap ℚ Kbar)` because `P₀` is a `ℚ`-rational closed immersion!
      have hqx_proj : (bcKProj E.c₀).pt qx = P₀.map (algebraMap ℚ Kbar) := by
        have hsupp_eq : ((bcKProj E.c₀).pt qx).support = q₀ := by
          rw [Scheme.pt.support_pt, hqx_supp]; exact hx
        have : IsClosedImmersion P₀.hom := by
          have hfac : P₀.hom ≫ E.c₀ = 𝟙 (Sp ℚ) := by
            have := congrArg Scheme.pt.hom (E.lift_c₀ p₀ hp₀)
            simpa only [Scheme.pt.hom_pt, Sp.hom_pt, Sp.map_id] using this
          have : IsClosedImmersion (P₀.hom ≫ E.c₀) := by rw [hfac]; infer_instance
          exact IsClosedImmersion.of_comp P₀.hom E.c₀
        have hmem_range : ((bcKProj E.c₀).pt qx).support ∈ Set.range P₀.hom := by
          rw [hsupp_eq]; exact ⟨IsLocalRing.closedPoint ℚ, rfl⟩
        obtain ⟨r, hr⟩ := exists_lift_pt_of_mem_range P₀.hom ((bcKProj E.c₀).pt qx) hmem_range
        have hr_eq : r = Sp.pt (algebraMap ℚ Kbar) := by
          have h1 : E.c₀.pt ((bcKProj E.c₀).pt qx) = Sp.pt (algebraMap ℚ Kbar) := by
            rw [← Scheme.pt.pt_comp, (isPullback_bcK E).w, Scheme.pt.pt_comp, hqx_π, Sp.map_pt]
            simp only [Sp.toRingHom_pt, RingHom.id_comp]
          rw [← hr, ← Scheme.pt.pt_comp] at h1
          have hfac : P₀.hom ≫ E.c₀ = 𝟙 (Sp ℚ) := by
            have := congrArg Scheme.pt.hom (E.lift_c₀ p₀ hp₀)
            simpa only [Scheme.pt.hom_pt, Sp.hom_pt, Sp.map_id] using this
          rwa [hfac, Scheme.pt.pt_id] at h1
        rw [← hr, hr_eq]
        apply Scheme.pt.ext
        rfl
      have hqx_eq : qx = P₀K := by
        apply Scheme.pt.ext
        apply (isPullback_bcK E).hom_ext
        · rw [← Scheme.pt.hom_pt, hqx_proj, ← bcKProj_liftPtToK E P₀ (E.lift_c₀ p₀ hp₀),
            Scheme.pt.hom_pt]
        · rw [← Scheme.pt.hom_pt, hqx_π, ← bcKπ_liftPtToK E P₀ (E.lift_c₀ p₀ hp₀),
            Scheme.pt.hom_pt]
      rw [← hqx_supp, hqx_eq]
      rfl
    · rintro rfl
      exact hbc_q₀K
  -- On `bcK E.c₀`, apply `LowGenus.exists_line hg0 (e ⟨q₀K, hq₀K_cl⟩)` to get `uK` with simple pole at `q₀K`.
  let O : Place (bcK E.c₀).Fn := e ⟨q₀K, hq₀K_cl⟩
  obtain ⟨uK, huK⟩ := LowGenus.exists_line hg0 O
  have huK_poles : poles uK = Finsupp.single O 1 := huK.poles_eq
  -- Form the line bundle `M := boundaryLine {q₀}` on `E.C₀` and pull it back to `bcK E.c₀`.
  let M : E.C₀.Line := boundaryLine ({q₀} : Set E.C₀)
  have hSNC_q₀ : SNC E.c₀ ({q₀} : Set E.C₀) := Lang.curve_snc E.c₀ hq₀_cl hq₀_ne
  have hcart_q₀ : (boundaryIdeal ({q₀} : Set E.C₀)).IsCartier := hSNC_q₀.isCartier
  have hSNC_q₀K : SNC (bcKπ E.c₀) ({q₀K} : Set (bcK E.c₀)) := by
    rw [← hpre_q₀]
    exact hSNC_q₀.baseChange (isPullback_bcK E)
  have hcart_q₀K : (boundaryIdeal ({q₀K} : Set (bcK E.c₀))).IsCartier := hSNC_q₀K.isCartier
  let σ₀ : E.C₀.Raw := boundarySection ({q₀} : Set E.C₀)
  let σ₀K : (bcK E.c₀).Raw := (bcKProj E.c₀).rawMap σ₀
  have hcuts_σ₀K : Cuts (boundaryIdeal ({q₀K} : Set (bcK E.c₀))) ((bcKProj E.c₀).lineMap M) σ₀K := by
    have hc := (cuts_boundary hcart_q₀).comap (bcKProj E.c₀)
    have hbc_id := hSNC_q₀.boundaryIdeal_baseChange (isPullback_bcK E)
    rw [hpre_q₀] at hbc_id
    rwa [← hbc_id] at hc
  -- `σ₀K q₀K` is a uniformizer of `(bcK E.c₀).Os q₀K` (`O.ord (toFn q₀K (σ₀K q₀K)) = 1`)!
  have hσ₀K_ne : σ₀K q₀K ≠ 0 := nonZeroDivisors.ne_zero (hcuts_σ₀K.regular hcart_q₀K q₀K)
  have hσ₀K_ord : O.ord ((bcK E.c₀).toFn q₀K (σ₀K q₀K)) = 1 := by
    have hlen := length_quotient_eq_ord (bcKπ E.c₀) (isCurve_bcK E hk hl hS) e he ⟨q₀K, hq₀K_cl⟩ hσ₀K_ne
    have hvan1 : (Module.length ((bcK E.c₀).Os q₀K)
        ((bcK E.c₀).Os q₀K ⧸ Ideal.span {σ₀K q₀K})).toNat = 1 := by
      have hdeg1 := degree_boundaryLine_eq_ncard (bcKπ E.c₀) hq₀K_cl
        (by rw [← hpre_q₀]; intro hu; exact hq₀_ne (by
          have : Surjective (bcKProj E.c₀) :=
            MorphismProperty.of_isPullback (isPullback_bcK E).flip inferInstance
          ext z; simp only [Set.mem_univ, iff_true]
          obtain ⟨w, rfl⟩ := (bcKProj E.c₀).surjective z; exact hu.ge (Set.mem_univ w)))
      have hne_sec : σ₀K ≠ 0 := fun h0 => hσ₀K_ne (congrFun h0 q₀K)
      have hiso_M : ((bcKProj E.c₀).lineMap M).Isomorphic (boundaryLine ({q₀K} : Set (bcK E.c₀))) :=
        ((cuts_boundary hcart_q₀K).isomorphic hcuts_σ₀K hcart_q₀K).symm
      have hdeg_s : Numerical.degree ((bcKProj E.c₀).lineMap M) = 1 := by
        rw [Numerical.degree_congr (bcKπ E.c₀) (dim_bcK E) hiso_M, hdeg1, Set.ncard_singleton]; rfl
      rw [Numerical.degree_eq_zeros (bcKπ E.c₀) (dim_bcK E) hcuts_σ₀K.reg hne_sec] at hdeg_s
      have hzeros1 : Numerical.zeros σ₀K = 1 := Int.ofNat_inj.mp hdeg_s
      have hvan_eq : Numerical.zeros σ₀K = (Numerical.vanishing σ₀K q₀K).toNat := by
        unfold Numerical.zeros
        exact finsum_eq_single (fun y => (Numerical.vanishing σ₀K y).toNat) q₀K fun y hy => by
          have hu_y : IsUnit (σ₀K y) :=
            hcuts_σ₀K.isUnit_iff.mpr (by rw [mem_support_boundaryIdeal hq₀K_cl]; exact hy)
          change (Numerical.vanishing σ₀K y).toNat = 0
          rw [(Numerical.vanishing_eq_zero y).mpr hu_y]; rfl
      exact hvan_eq.symm.trans hzeros1
    have hge0 : 0 ≤ O.ord ((bcK E.c₀).toFn q₀K (σ₀K q₀K)) :=
      (he ⟨q₀K, hq₀K_cl⟩ _).mpr ((bcK E.c₀).toFn_mem q₀K _)
    have htoNat : (O.ord ((bcK E.c₀).toFn q₀K (σ₀K q₀K))).toNat = 1 := hlen.symm.trans hvan1
    omega
  -- Rational section `f := uK * atGen σ₀K` is regular everywhere for `b.lineMap M` and unit at `q₀K`!
  let f : (bcK E.c₀).Fn := uK * (bcK E.c₀).atGen σ₀K
  have hf_reg : ∀ x : bcK E.c₀, ((bcKProj E.c₀).lineMap M).Regular x f := by
    intro x
    by_cases hgen : x = genericPoint (bcK E.c₀)
    · rw [hgen]; exact LineBundle.regular_genericPoint _ _
    have hx_cl : x ∈ closedPoints (bcK E.c₀) := by
      have hcl_ne : closure ({x} : Set (bcK E.c₀)) ≠ Set.univ := fun h =>
        hgen (IsGenericPoint.eq h (genericPoint_spec (bcK E.c₀)))
      exact (Lang.curve_finite (bcKπ E.c₀) isClosed_closure hcl_ne).2 (subset_closure rfl)
    change ((bcKProj E.c₀).lineMap M).coeff x * (uK * (bcK E.c₀).atGen σ₀K) ∈ (bcK E.c₀).fnLocal x
    have heq_f : ((bcKProj E.c₀).lineMap M).coeff x * (uK * (bcK E.c₀).atGen σ₀K) =
        uK * (bcK E.c₀).toFn x (σ₀K x) := by
      rw [(hcuts_σ₀K.reg x).toFn]; ring
    rw [heq_f, ← he ⟨x, hx_cl⟩]
    by_cases hxq : x = q₀K
    · subst hxq
      have huK_ord : O.ord uK = -1 := huK.ord
      have huK_ne : uK ≠ 0 := huK.ne
      rw [Place.Reg, O.ord_mul huK_ne ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective q₀K)).mpr hσ₀K_ne),
        huK_ord, hσ₀K_ord]
      omega
    · have hP_ne : e ⟨x, hx_cl⟩ ≠ O := fun h => hxq (congrArg Subtype.val (e.injective h))
      have huK_reg : (e ⟨x, hx_cl⟩).Reg uK := by
        rw [← poles_apply_eq_zero, huK_poles, Finsupp.single_eq_of_ne hP_ne]
      exact (e ⟨x, hx_cl⟩).reg_mul huK_reg ((he ⟨x, hx_cl⟩ _).mpr ((bcK E.c₀).toFn_mem x _))
  let sK : (bcK E.c₀).Raw := ((bcKProj E.c₀).lineMap M).extendFn f
  have hsK_reg : ((bcKProj E.c₀).lineMap M).Reg sK := fun x => (hf_reg x).regAt_extendFn
  have hsK_unit : IsUnit (sK q₀K) := by
    have htoFn : (bcK E.c₀).toFn q₀K (sK q₀K) = uK * (bcK E.c₀).toFn q₀K (σ₀K q₀K) := by
      rw [(hf_reg q₀K).toFn_extendFn, (hcuts_σ₀K.reg q₀K).toFn]; ring
    have hord0 : O.ord ((bcK E.c₀).toFn q₀K (sK q₀K)) = 0 := by
      rw [htoFn, O.ord_mul huK.ne ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective q₀K)).mpr hσ₀K_ne),
        huK.ord, hσ₀K_ord]; omega
    have hsK_ne : sK q₀K ≠ 0 := fun h0 => by
      rw [h0, map_zero] at htoFn
      exact mul_ne_zero huK.ne ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective q₀K)).mpr hσ₀K_ne) htoFn.symm
    obtain ⟨b, hb⟩ := (he ⟨q₀K, hq₀K_cl⟩ _).mp (O.reg_inv_iff.mpr hord0.le)
    have hmul : sK q₀K * b = 1 := (bcK E.c₀).toFn_injective q₀K (by
      rw [map_mul, map_one, hb,
        mul_inv_cancel₀ ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective q₀K)).mpr hsK_ne)])
    exact ⟨⟨sK q₀K, b, hmul, mul_comm (sK q₀K) b ▸ hmul⟩, rfl⟩
  -- Descend from `bcK E.c₀` to `E.C₀` via `exists_unit_flat`!
  have hflat : (algebraMap ℚ Kbar).Flat := flat_field_hom (algebraMap ℚ Kbar)
  obtain ⟨t_raw, ht_reg, ht_unit_bc⟩ :=
    exists_unit_flat (isPullback_bcK E) hflat M hsK_reg q₀K hsK_unit
  rw [hbc_q₀K] at ht_unit_bc
  let t : E.C₀.Fn := E.C₀.atGen t_raw / E.C₀.atGen σ₀
  let tK : (bcK E.c₀).Fn := (bcKProj E.c₀).mapFn t
  have htK_eq : tK = (bcK E.c₀).atGen ((bcKProj E.c₀).rawMap t_raw) / (bcK E.c₀).atGen σ₀K := by
    change (bcKProj E.c₀).mapFn (E.C₀.atGen t_raw / E.C₀.atGen σ₀) = _
    rw [map_div₀, ← (bcKProj E.c₀).atGen_rawMap, ← (bcKProj E.c₀).atGen_rawMap]
  -- Check `poles tK = Finsupp.single O 1`!
  have htK_poles : poles tK = Finsupp.single O 1 := by
    have htraw_reg : ((bcKProj E.c₀).lineMap M).Reg ((bcKProj E.c₀).rawMap t_raw) :=
      ht_reg.pull (bcKProj E.c₀)
    have htraw_unit_q₀K : IsUnit ((bcKProj E.c₀).rawMap t_raw q₀K) :=
      ((bcKProj E.c₀).isUnit_rawMap t_raw q₀K).mpr (by rwa [hbc_q₀K])
    ext P
    let p := e.symm P
    have hp_eq : e p = P := e.apply_symm_apply P
    have htK_ratio : tK =
        (bcK E.c₀).toFn p.1 ((bcKProj E.c₀).rawMap t_raw p.1) /
        (bcK E.c₀).toFn p.1 (σ₀K p.1) := by
      rw [htK_eq, (htraw_reg p.1).toFn, (hcuts_σ₀K.reg p.1).toFn,
        mul_div_mul_left _ _ (((bcKProj E.c₀).lineMap M).coeff_ne_zero p.1)]
    by_cases hPO : P = O
    · subst hPO
      rw [Finsupp.single_eq_same]
      have htK_ratio' : tK =
          (bcK E.c₀).toFn q₀K ((bcKProj E.c₀).rawMap t_raw q₀K) /
          (bcK E.c₀).toFn q₀K (σ₀K q₀K) := by
        rw [htK_eq, (htraw_reg q₀K).toFn, (hcuts_σ₀K.reg q₀K).toFn,
          mul_div_mul_left _ _ (((bcKProj E.c₀).lineMap M).coeff_ne_zero q₀K)]
      have hu_ord : O.ord ((bcK E.c₀).toFn q₀K ((bcKProj E.c₀).rawMap t_raw q₀K)) = 0 :=
        le_antisymm (O.reg_inv_iff.mp ((he ⟨q₀K, hq₀K_cl⟩ _).mpr ((bcK E.c₀).toFn_inv_mem htraw_unit_q₀K)))
          ((he ⟨q₀K, hq₀K_cl⟩ _).mpr ((bcK E.c₀).toFn_mem q₀K _))
      have htK_ord : O.ord tK = -1 := by
        rw [htK_ratio', O.ord_div ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective q₀K)).mpr htraw_unit_q₀K.ne_zero)
          ((map_ne_zero_iff _ ((bcK E.c₀).toFn_injective q₀K)).mpr hσ₀K_ne), hu_ord, hσ₀K_ord]; omega
      rw [poles_apply, htK_ord]; rfl
    · rw [Finsupp.single_eq_of_ne hPO]
      have hp_ne : p.1 ≠ q₀K := fun h => hPO (hp_eq.symm.trans (congrArg e (Subtype.ext h)))
      have hu_σ : IsUnit (σ₀K p.1) :=
        hcuts_σ₀K.isUnit_iff.mpr (by rw [mem_support_boundaryIdeal hq₀K_cl]; exact hp_ne)
      have hreg_tK : P.Reg tK := by
        rw [← hp_eq, htK_ratio, div_eq_mul_inv]
        exact (e p).reg_mul ((he p _).mpr ((bcK E.c₀).toFn_mem p.1 _))
          ((he p _).mpr ((bcK E.c₀).toFn_inv_mem hu_σ))
      exact poles_apply_eq_zero.mpr hreg_tK
  have htK_fdeg : fdeg tK = 1 := by
    unfold fdeg
    rw [htK_poles, deg_single]
    rfl
  have htK_nc : Nonconstant tK := fdeg_pos_iff.mp (by omega)
  exact ⟨q₀, t_raw, t, hq₀_cl, hq₀_ne, ht_reg, ht_unit_bc, rfl, htK_nc, htK_fdeg⟩

/-- Descent of field generation: if `fdeg ((bcKProj E.c₀).mapFn t) = 1`, then `ℚ⟮t⟯ = ⊤` in
`E.C₀.Fn`, giving a `ℚ`-algebra isomorphism `RatFunc ℚ ≃ₐ[ℚ] E.C₀.Fn` sending `RatFunc.X ↦ t`. -/
lemma fnQ_eq_adjoin_t (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors)
    (t : E.C₀.Fn)
    (ht_nc : letI : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
      Nonconstant ((bcKProj E.c₀).mapFn t))
    (ht_fdeg : letI : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
      fdeg ((bcKProj E.c₀).mapFn t) = 1) :
    letI : Algebra ℚ E.C₀.Fn := E.c₀.spFn.toAlgebra
    Transcendental ℚ t ∧ ℚ⟮t⟯ = (⊤ : IntermediateField ℚ E.C₀.Fn) := by
  let : Algebra ℚ E.C₀.Fn := E.c₀.spFn.toAlgebra
  let : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
  have : IsCurve (bcK E.c₀).Fn := isCurve_bcK E hk hl hS
  have : FunctionFieldTheory := functionFieldTheory
  let tK : (bcK E.c₀).Fn := (bcKProj E.c₀).mapFn t
  have htK_tr : Transcendental Kbar tK := ht_nc.transcendental
  have ht_tr : Transcendental ℚ t := by
    rw [transcendental_iff_injective, injective_iff_map_eq_zero]
    intro p hp
    have hmap : Polynomial.aeval tK (p.map (algebraMap ℚ Kbar)) = 0 := by
      have h1 := congrArg (bcKProj E.c₀).mapFn hp
      rw [map_zero] at h1
      have hcomm : ∀ q : ℚ, (bcKProj E.c₀).mapFn (E.c₀.spFn q) =
          (bcKπ E.c₀).spFn (algebraMap ℚ Kbar q) := fun q => by
        rw [← Scheme.Hom.spFn_comp, (isPullback_bcK E).w, Scheme.Hom.spFn_comp_map]
      have heq : ∀ p' : Polynomial ℚ, (bcKProj E.c₀).mapFn (Polynomial.aeval t p') =
          Polynomial.aeval tK (p'.map (algebraMap ℚ Kbar)) := by
        intro p'
        induction p' using Polynomial.induction_on' with
        | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X, map_mul, Polynomial.aeval_C, map_pow,
            Polynomial.aeval_X, map_mul, map_pow, map_mul, Polynomial.aeval_C, map_pow,
            Polynomial.aeval_X]
          exact congrArg (· * tK ^ n) (hcomm c)
      exact (heq p).symm.trans h1
    have hpK : p.map (algebraMap ℚ Kbar) = 0 :=
      (transcendental_iff_injective.mp htK_tr) (by simpa using hmap)
    exact Polynomial.map_injective (algebraMap ℚ Kbar) (algebraMap ℚ Kbar).injective
      (by simpa using hpK)
  refine ⟨ht_tr, ?_⟩
  have htopK : Kbar⟮tK⟯ = ⊤ := (fdeg_eq_one_iff ht_nc).mp ht_fdeg
  rw [eq_top_iff]
  intro z _
  -- Since `(bcKProj E.c₀).mapFn z ∈ Kbar⟮tK⟯`, write it as `P(tK) / Q(tK)` over `Kbar`.
  let eK : RatFunc Kbar ≃ₐ[Kbar] Kbar⟮tK⟯ := RatFunc.algEquivOfTranscendental tK htK_tr
  let rK : RatFunc Kbar := eK.symm ⟨(bcKProj E.c₀).mapFn z, by rw [htopK]; trivial⟩
  have hrK_eq : (bcKProj E.c₀).mapFn z =
      Polynomial.aeval tK rK.num / Polynomial.aeval tK rK.denom := by
    have h1 := congrArg Subtype.val (eK.apply_symm_apply ⟨(bcKProj E.c₀).mapFn z, by rw [htopK]; trivial⟩)
    rw [RatFunc.algEquivOfTranscendental_apply] at h1
    exact h1.symm
  have hden_ne : Polynomial.aeval tK rK.denom ≠ 0 := by
    intro h0
    exact rK.denom_ne_zero ((transcendental_iff_injective.mp htK_tr) (by simpa using h0))
  have hrelK : Polynomial.aeval tK rK.denom * (bcKProj E.c₀).mapFn z -
      Polynomial.aeval tK rK.num = 0 := by
    rw [hrK_eq, mul_div_cancel₀ _ hden_ne, sub_self]
  let d : ℕ := max rK.num.natDegree rK.denom.natDegree
  -- The family `v : Fin (d + 1) ⊕ Fin (d + 1) → E.C₀.Fn` (`inl i ↦ t^i`, `inr i ↦ t^i * z`)
  -- is `Kbar`-linearly dependent in `(bcK E.c₀).Fn`, hence `ℚ`-linearly dependent in `E.C₀.Fn`!
  let v : Fin (d + 1) ⊕ Fin (d + 1) → E.C₀.Fn :=
    Sum.elim (fun i => t ^ (i : ℕ)) (fun i => t ^ (i : ℕ) * z)
  have hdepK : ¬ LinearIndependent Kbar (fun j => (bcKProj E.c₀).mapFn (v j)) := by
    intro hli
    let c : Fin (d + 1) ⊕ Fin (d + 1) → Kbar :=
      Sum.elim (fun i => -rK.num.coeff i) (fun i => rK.denom.coeff i)
    have hsum0 : ∑ j, c j • (bcKProj E.c₀).mapFn (v j) = 0 := by
      rw [Fintype.sum_sum_type]
      have h1 : ∑ i : Fin (d + 1), (-rK.num.coeff i) • (bcKProj E.c₀).mapFn (t ^ (i : ℕ)) =
          -Polynomial.aeval tK rK.num := by
        rw [Polynomial.aeval_eq_sum_range' (n := d + 1) (by omega), Finset.sum_range, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_pow, Algebra.smul_def, map_neg, neg_mul]; rfl
      have h2 : ∑ i : Fin (d + 1), (rK.denom.coeff i) • (bcKProj E.c₀).mapFn (t ^ (i : ℕ) * z) =
          Polynomial.aeval tK rK.denom * (bcKProj E.c₀).mapFn z := by
        rw [Polynomial.aeval_eq_sum_range' (n := d + 1) (by omega), Finset.sum_range, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_mul, map_pow, Algebra.smul_def]; ring
      change (∑ i : Fin (d + 1), (-rK.num.coeff i) • (bcKProj E.c₀).mapFn (t ^ (i : ℕ))) +
        (∑ i : Fin (d + 1), (rK.denom.coeff i) • (bcKProj E.c₀).mapFn (t ^ (i : ℕ) * z)) = 0
      rw [h1, h2, add_comm, ← sub_eq_add_neg]
      exact hrelK
    have hc0 := (Fintype.linearIndependent_iff.mp hli) c hsum0
    have hden0 : rK.denom = 0 := by
      ext n
      by_cases hn : n < d + 1
      · exact hc0 (Sum.inr ⟨n, hn⟩)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact rK.denom_ne_zero hden0
  have hdepQ : ¬ LinearIndependent ℚ v := fun hli =>
    hdepK ((bcK_fn_baseChange_props E).2 _ v hli)
  rw [Fintype.linearIndependent_iff] at hdepQ
  push Not at hdepQ
  obtain ⟨c, hc_sum, j₀, hj₀⟩ := hdepQ
  let P_Q : Polynomial ℚ := ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (-c (Sum.inl i))
  let Q_Q : Polynomial ℚ := ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (c (Sum.inr i))
  have hrelQ : Polynomial.aeval t Q_Q * z = Polynomial.aeval t P_Q := by
    rw [Fintype.sum_sum_type] at hc_sum
    have hP : Polynomial.aeval t P_Q = -(∑ i : Fin (d + 1), c (Sum.inl i) • (t ^ (i : ℕ))) := by
      simp only [P_Q, map_sum, Polynomial.aeval_monomial, Algebra.smul_def, map_neg,
        Finset.sum_neg_distrib]
    have hQ : Polynomial.aeval t Q_Q * z = ∑ i : Fin (d + 1), c (Sum.inr i) • (t ^ (i : ℕ) * z) := by
      simp only [Q_Q, map_sum, Polynomial.aeval_monomial, Finset.sum_mul, Algebra.smul_def]
      refine Finset.sum_congr rfl fun i _ => by ring
    change (∑ i : Fin (d + 1), c (Sum.inl i) • (t ^ (i : ℕ))) +
      (∑ i : Fin (d + 1), c (Sum.inr i) • (t ^ (i : ℕ) * z)) = 0 at hc_sum
    rw [hP, hQ]
    exact eq_neg_of_add_eq_zero_right hc_sum
  have hQ_ne : Q_Q ≠ 0 := by
    intro hQ0
    have hP0 : P_Q = 0 := by
      rw [hQ0, map_zero, zero_mul] at hrelQ
      exact (transcendental_iff_injective.mp ht_tr) (by simpa using hrelQ.symm)
    cases j₀ with
    | inl i =>
      have hci : P_Q.coeff (i : ℕ) = -c (Sum.inl i) := by
        simp [P_Q, Polynomial.coeff_monomial, Fin.val_inj]
      rw [hP0, Polynomial.coeff_zero] at hci
      exact hj₀ (neg_eq_zero.mp hci.symm)
    | inr i =>
      have hci : Q_Q.coeff (i : ℕ) = c (Sum.inr i) := by
        simp [Q_Q, Polynomial.coeff_monomial, Fin.val_inj]
      rw [hQ0, Polynomial.coeff_zero] at hci
      exact hj₀ hci.symm
  have hQt_ne : Polynomial.aeval t Q_Q ≠ 0 := fun h0 =>
    hQ_ne ((transcendental_iff_injective.mp ht_tr) (by simpa using h0))
  have hz_eq : z = Polynomial.aeval t P_Q / Polynomial.aeval t Q_Q :=
    eq_div_of_mul_eq hQt_ne (by rw [mul_comm]; exact hrelQ)
  rw [hz_eq]
  have haeval_mem : ∀ p : Polynomial ℚ, Polynomial.aeval t p ∈ ℚ⟮t⟯ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simpa only [map_add] using add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X]
      exact mul_mem (IntermediateField.algebraMap_mem _ a)
        (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ t) n)
  exact div_mem (haeval_mem P_Q) (haeval_mem Q_Q)

set_option maxHeartbeats 800000 in
omit E in
/-- Assemble `Erdos931.Arithmetic.RationalParamData k l dir S` from `ExtractedCurve k l S`. -/
theorem rationalParamData_of_extractedCurve (E : ExtractedCurve k l S)
    {dir : OrderDir} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hS : ∀ p ∈ S, OrderedStarts k l dir p.1 p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors) :
    Nonempty (RationalParamData k l dir S) := by
  have hS_pos : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors := fun p hp =>
    let ⟨ho, hpf⟩ := hS p hp
    ⟨ho.1, ho.2.1, hpf⟩
  let : Algebra ℚ E.C₀.Fn := E.c₀.spFn.toAlgebra
  let : Algebra Kbar (bcK E.c₀).Fn := (bcKπ E.c₀).spFn.toAlgebra
  have : IsCurve (bcK E.c₀).Fn := isCurve_bcK E hk hl hS_pos
  have : FunctionFieldTheory := functionFieldTheory
  obtain ⟨hg0, hD_bar_le⟩ := genus_zero_and_boundary_le_two E hk hl hS_pos
  obtain ⟨e, he⟩ := exists_closedPoints_equiv_place (bcKπ E.c₀) (isCurve_bcK E hk hl hS_pos)
  obtain ⟨q₀, t_raw, t, hq₀_cl, hq₀_ne, ht_reg, ht_unit, ht_eq, htK_nc, htK_fdeg⟩ :=
    exists_rat_param_fn E hk hl hS_pos
  obtain ⟨ht_tr, htopQ⟩ := fnQ_eq_adjoin_t E hk hl hS_pos t htK_nc htK_fdeg
  -- `ℚ`-algebra isomorphism `eQ : RatFunc ℚ ≃+* E.C₀.Fn` sending `RatFunc.X ↦ t`.
  let eQ : RatFunc ℚ ≃+* E.C₀.Fn := ratFuncRingEquiv t ht_tr htopQ
  let x_u : RatFunc ℚ := eQ.symm (xFnQ E)
  let y_u : RatFunc ℚ := eQ.symm (yFnQ E)
  have hx_u_apply : Polynomial.aeval t x_u.num / Polynomial.aeval t x_u.denom = xFnQ E := by
    have h1 := eQ.apply_symm_apply (xFnQ E)
    have h2 : eQ x_u = Polynomial.aeval t x_u.num / Polynomial.aeval t x_u.denom :=
      ratFuncRingEquiv_apply t ht_tr htopQ x_u
    exact h2.symm.trans h1
  have hy_u_apply : Polynomial.aeval t y_u.num / Polynomial.aeval t y_u.denom = yFnQ E := by
    have h1 := eQ.apply_symm_apply (yFnQ E)
    have h2 : eQ y_u = Polynomial.aeval t y_u.num / Polynomial.aeval t y_u.denom :=
      ratFuncRingEquiv_apply t ht_tr htopQ y_u
    exact h2.symm.trans h1
  -- Compatible base-changed formulas over `Kbar`:
  let tK : (bcK E.c₀).Fn := (bcKProj E.c₀).mapFn t
  have hcomm_bc : ∀ q : ℚ, (bcKProj E.c₀).mapFn (E.c₀.spFn q) =
      (bcKπ E.c₀).spFn (algebraMap ℚ Kbar q) := fun q => by
    rw [← Scheme.Hom.spFn_comp, (isPullback_bcK E).w, Scheme.Hom.spFn_comp_map]
  have hmap_aeval : ∀ p : Polynomial ℚ,
      (bcKProj E.c₀).mapFn (Polynomial.aeval t p) =
        Polynomial.aeval tK (p.map (algebraMap ℚ Kbar)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, map_mul, map_pow, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X]
      exact congrArg (· * tK ^ n) (hcomm_bc c)
  have hxK_formula : xFnK E =
      Polynomial.aeval tK (x_u.num.map (algebraMap ℚ Kbar)) /
      Polynomial.aeval tK (x_u.denom.map (algebraMap ℚ Kbar)) := by
    unfold xFnK
    rw [← hx_u_apply, map_div₀, hmap_aeval, hmap_aeval]
  have hyK_formula : yFnK E =
      Polynomial.aeval tK (y_u.num.map (algebraMap ℚ Kbar)) /
      Polynomial.aeval tK (y_u.denom.map (algebraMap ℚ Kbar)) := by
    unfold yFnK
    rw [← hy_u_apply, map_div₀, hmap_aeval, hmap_aeval]
  -- 1. Nonconstancy of `x_u` and `y_u`.
  have hnonconst_of_K : ∀ (r : RatFunc ℚ) (fnK : (bcK E.c₀).Fn),
      fnK = Polynomial.aeval tK (r.num.map (algebraMap ℚ Kbar)) /
        Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar)) →
      Nonconstant fnK → IsNonconst r := by
    intro r fnK hform hnc
    by_contra hc
    unfold IsNonconst at hc
    push Not at hc
    have hnum0 : r.num.natDegree = 0 := by omega
    have hden0 : r.denom.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hnum0, Polynomial.eq_C_of_natDegree_eq_zero hden0,
      Polynomial.map_C, Polynomial.map_C, Polynomial.aeval_C, Polynomial.aeval_C,
      ← map_div₀] at hform
    exact hnc ⟨_, hform.symm⟩
  have hx_nc : IsNonconst x_u := hnonconst_of_K x_u (xFnK E) hxK_formula (xFnK_nonconstant E hl hS_pos)
  have hy_nc : IsNonconst y_u := hnonconst_of_K y_u (yFnK E) hyK_formula (yFnK_nonconstant E hk hS_pos)
  -- 2. Birationality over `ℂ`: `ℚ⟮xFnQ, yFnQ⟯ = ⊤` → `ℚ⟮x_u, y_u⟯ = ⊤` → `ℂ⟮ratFuncToC x_u, ratFuncToC y_u⟯ = ⊤`.
  have hbirat : IntermediateField.adjoin ℂ ({ratFuncToC x_u, ratFuncToC y_u} : Set (RatFunc ℂ)) = ⊤ := by
    have hgenQ := (fnQ_generated_and_rel E hk hl hS_pos).1
    have hX_memQ : (RatFunc.X : RatFunc ℚ) ∈ IntermediateField.adjoin ℚ ({x_u, y_u} : Set (RatFunc ℚ)) := by
      have ht_mem : t ∈ IntermediateField.adjoin ℚ ({xFnQ E, yFnQ E} : Set E.C₀.Fn) := by
        rw [hgenQ]; trivial
      let L_u : IntermediateField ℚ E.C₀.Fn :=
        { (IntermediateField.adjoin ℚ ({x_u, y_u} : Set (RatFunc ℚ))).toSubfield.comap eQ.symm.toRingHom with
          algebraMap_mem' := fun q => by
            change eQ.symm (E.c₀.spFn q) ∈ IntermediateField.adjoin ℚ ({x_u, y_u} : Set (RatFunc ℚ))
            have hq : eQ.symm (E.c₀.spFn q) = algebraMap ℚ (RatFunc ℚ) q := by
              rw [← Rat.cast_id q, map_ratCast E.c₀.spFn, map_ratCast eQ.symm,
                Rat.cast_id, eq_ratCast]
            rw [hq]
            exact IntermediateField.algebraMap_mem _ q }
      have hle : IntermediateField.adjoin ℚ ({xFnQ E, yFnQ E} : Set E.C₀.Fn) ≤ L_u := by
        rw [IntermediateField.adjoin_le_iff]
        intro u hu
        rcases hu with rfl | rfl
        · exact IntermediateField.subset_adjoin _ _ (by simp [x_u])
        · exact IntermediateField.subset_adjoin _ _ (by simp [y_u])
      have h1 : eQ.symm t ∈ IntermediateField.adjoin ℚ ({x_u, y_u} : Set (RatFunc ℚ)) := hle ht_mem
      have hsym : eQ.symm t = RatFunc.X := eQ.injective (by
        rw [eQ.apply_symm_apply]
        exact (ratFuncRingEquiv_X t ht_tr htopQ).symm)
      rwa [hsym] at h1
    have hX_memC : (RatFunc.X : RatFunc ℂ) ∈
        IntermediateField.adjoin ℂ ({ratFuncToC x_u, ratFuncToC y_u} : Set (RatFunc ℂ)) := by
      let L_C : IntermediateField ℚ (RatFunc ℚ) :=
        { (IntermediateField.adjoin ℂ ({ratFuncToC x_u, ratFuncToC y_u} : Set (RatFunc ℂ))).toSubfield.comap
            ratFuncToC with
          algebraMap_mem' := fun q => by
            change ratFuncToC (algebraMap ℚ (RatFunc ℚ) q) ∈
              IntermediateField.adjoin ℂ ({ratFuncToC x_u, ratFuncToC y_u} : Set (RatFunc ℂ))
            have hq : ratFuncToC (algebraMap ℚ (RatFunc ℚ) q) = algebraMap ℂ (RatFunc ℂ) (q : ℂ) := by
              rw [← Rat.cast_id q, map_ratCast (algebraMap ℚ (RatFunc ℚ)), map_ratCast ratFuncToC,
                Rat.cast_id, map_ratCast (algebraMap ℂ (RatFunc ℂ))]
            rw [hq]
            exact IntermediateField.algebraMap_mem _ (q : ℂ) }
      have hle : IntermediateField.adjoin ℚ ({x_u, y_u} : Set (RatFunc ℚ)) ≤ L_C := by
        rw [IntermediateField.adjoin_le_iff]
        intro u hu
        rcases hu with rfl | rfl
        · exact IntermediateField.subset_adjoin _ _ (by simp)
        · exact IntermediateField.subset_adjoin _ _ (by simp)
      have h1 : ratFuncToC (RatFunc.X : RatFunc ℚ) ∈
          IntermediateField.adjoin ℂ ({ratFuncToC x_u, ratFuncToC y_u} : Set (RatFunc ℂ)) :=
        hle hX_memQ
      have hratX : ratFuncToC (RatFunc.X : RatFunc ℚ) = (RatFunc.X : RatFunc ℂ) := by
        rw [ratFuncToC_eq_num_div_denom, RatFunc.num_X, RatFunc.denom_X,
          Polynomial.map_X, Polynomial.map_one, map_one, div_one]
        rfl
      rwa [hratX] at h1
    rw [eq_top_iff]
    intro z _
    rw [← RatFunc.num_div_denom z]
    have hpoly : ∀ p : Polynomial ℂ,
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p ∈
          IntermediateField.adjoin ℂ ({ratFuncToC x_u, ratFuncToC y_u} : Set (RatFunc ℂ)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simpa only [map_add] using add_mem ha hb
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        exact mul_mem (IntermediateField.algebraMap_mem _ c) (pow_mem hX_memC n)
    exact div_mem (hpoly z.num) (hpoly z.denom)
  -- 3. Boundary cardinality bound `(boundaryP1 x_u y_u k l).card ≤ D_bar.ncard ≤ 2`.
  have hD0_card : (boundaryP1 x_u y_u k l).card ≤ 2 := by
    let ιC : Kbar →+* ℂ := (qbar.val.comp toQbar.toAlgHom).toRingHom
    have hιC_inj : Function.Injective ιC := Subtype.val_injective
    have hιC_comp : ιC.comp (algebraMap ℚ Kbar) = algebraMap ℚ ℂ := by
      ext q; rfl
    -- Bijection `valT : Place F → Option Kbar := fun P => P.value tK` since `fdeg tK = 1`.
    have hvalT_surj : Function.Surjective (fun P : Place (bcK E.c₀).Fn => P.value tK) :=
      htK_nc.value_surjective
    have hvalT_inj : Function.Injective (fun P : Place (bcK E.c₀).Fn => P.value tK) := by
      intro P Q hPQ
      have hcard : (fiber tK (P.value tK)).ncard ≤ 1 := by
        rw [← htK_fdeg]; exact htK_nc.ncard_fiber_le _
      have hP : P ∈ fiber tK (P.value tK) := rfl
      have hQ : Q ∈ fiber tK (P.value tK) := hPQ.symm
      have hsub : ({P, Q} : Set (Place (bcK E.c₀).Fn)) ⊆ fiber tK (P.value tK) := by
        rintro R (rfl | rfl) <;> assumption
      have h2 := (Set.ncard_le_ncard hsub (htK_nc.finite_fiber _)).trans hcard
      by_contra hne
      rw [Set.ncard_pair hne] at h2; omega
    let eT : Place (bcK E.c₀).Fn ≃ Option Kbar := Equiv.ofBijective _ ⟨hvalT_inj, hvalT_surj⟩
    -- Key equivalences between `polesP1` / `marksP1` (in `Option ℂ`) and place values at `eT.symm a`.
    have hnum_sub_ne : ∀ (r : RatFunc ℚ) (_hr : IsNonconst r) (c : ℚ),
        r.num - Polynomial.C c * r.denom ≠ 0 := by
      intro r hr c h0
      have heq : r.num = Polynomial.C c * r.denom := sub_eq_zero.mp h0
      have hdvd : r.denom ∣ 1 := by
        obtain ⟨a, b, hab⟩ := r.isCoprime_num_denom
        refine ⟨a * Polynomial.C c + b, ?_⟩
        rw [heq] at hab; linear_combination -hab
      have hdeg0 : r.denom.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd)
      have hdenom1 : r.denom = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero r.monic_denom hdeg0
      have hnumdeg : r.num.natDegree = 0 := by
        rw [heq, hdenom1, mul_one, Polynomial.natDegree_C]
      rcases hr with h1 | h2 <;> omega
    have hmem_ite : ∀ (p : Prop) [Decidable p],
        ((none : Option ℂ) ∈ if p then ({none} : Finset (Option ℂ)) else ∅) ↔ p := by
      intro p _
      split_ifs with hp <;> simp [hp]
    have hnotmem_ite : ∀ (p : Prop) [Decidable p] (z : ℂ),
        (some z : Option ℂ) ∉ (if p then ({none} : Finset (Option ℂ)) else ∅) := by
      intro p _ z
      split_ifs <;> simp
    have hpoles_iff : ∀ (r : RatFunc ℚ) (hr : IsNonconst r) (fnK : (bcK E.c₀).Fn)
        (hform : fnK = Polynomial.aeval tK (r.num.map (algebraMap ℚ Kbar)) /
          Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar)))
        (a : Option Kbar),
        Option.map ιC a ∈ polesP1 r ↔ (eT.symm a).value fnK = none := by
      intro r hr fnK hform a
      let P := eT.symm a
      have hPa : P.value tK = a := eT.apply_symm_apply a
      have hnum_neQ : r.num ≠ 0 := by simpa using hnum_sub_ne r hr 0
      have hnum_neK : r.num.map (algebraMap ℚ Kbar) ≠ 0 := fun h =>
        hnum_neQ (Polynomial.map_injective _ (algebraMap ℚ Kbar).injective (by simpa using h))
      have hden_neK : r.denom.map (algebraMap ℚ Kbar) ≠ 0 := fun h =>
        r.denom_ne_zero (Polynomial.map_injective _ (algebraMap ℚ Kbar).injective (by simpa using h))
      have hnum_ev_ne : Polynomial.aeval tK (r.num.map (algebraMap ℚ Kbar)) ≠ 0 := fun h =>
        hnum_neK ((transcendental_iff_injective.mp htK_nc.transcendental) (by simpa using h))
      have hden_ev_ne : Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar)) ≠ 0 := fun h =>
        hden_neK ((transcendental_iff_injective.mp htK_nc.transcendental) (by simpa using h))
      cases a with
      | none =>
        simp only [Option.map_none, polesP1, Finset.mem_union, Finset.mem_image,
          reduceCtorEq, and_false, exists_false, false_or, hmem_ite]
        rw [Place.value_eq_none_iff, hform, P.ord_div hnum_ev_ne hden_ev_ne]
        have hlt_t : P.ord tK < 0 := P.value_eq_none_iff.mp hPa
        rw [P.ord_aeval_of_neg hlt_t, P.ord_aeval_of_neg hlt_t,
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Kbar).injective,
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Kbar).injective]
        unfold hasInfPole
        have hlt_neg : 0 < -P.ord tK := by omega
        constructor
        · intro hdeg
          have : ((r.denom.natDegree : ℤ) < (r.num.natDegree : ℤ)) := by exact_mod_cast hdeg
          nlinarith
        · intro hord
          have : ((r.denom.natDegree : ℤ) < (r.num.natDegree : ℤ)) := by nlinarith
          exact_mod_cast this
      | some c =>
        simp only [Option.map_some, polesP1, Finset.mem_union, Finset.mem_image, Option.some.injEq,
          hnotmem_ite, or_false, exists_eq_right, finitePoles, Multiset.mem_toFinset]
        have hden_neC : r.denom.map (algebraMap ℚ ℂ) ≠ 0 := fun h =>
          r.denom_ne_zero (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective (by simpa using h))
        rw [Polynomial.mem_roots hden_neC, Polynomial.IsRoot]
        have hev_C : (r.denom.map (algebraMap ℚ ℂ)).eval (ιC c) =
            ιC ((r.denom.map (algebraMap ℚ Kbar)).eval c) := by
          rw [← hιC_comp, ← Polynomial.map_map, Polynomial.eval_map, ← Polynomial.eval₂_id,
            Polynomial.hom_eval₂]; rfl
        rw [hev_C, show ιC _ = 0 ↔ (r.denom.map (algebraMap ℚ Kbar)).eval c = 0 from
          map_eq_zero_iff ιC hιC_inj]
        obtain ⟨hreg_t, hres_t⟩ := P.value_eq_some_iff.mp hPa
        have hreg_num : P.Reg (Polynomial.aeval tK (r.num.map (algebraMap ℚ Kbar))) :=
          P.reg_aeval hreg_t _
        have hreg_den : P.Reg (Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar))) :=
          P.reg_aeval hreg_t _
        have hres_num : P.res (Polynomial.aeval tK (r.num.map (algebraMap ℚ Kbar))) =
            (r.num.map (algebraMap ℚ Kbar)).eval c := by
          rw [P.res_aeval hreg_t, hres_t]
        have hres_den : P.res (Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar))) =
            (r.denom.map (algebraMap ℚ Kbar)).eval c := by
          rw [P.res_aeval hreg_t, hres_t]
        rw [Place.value_eq_none_iff, hform, P.ord_div hnum_ev_ne hden_ev_ne]
        constructor
        · intro hden0
          have hnum_ne0 : (r.num.map (algebraMap ℚ Kbar)).eval c ≠ 0 := by
            intro hnum0
            obtain ⟨u, v, huv⟩ := r.isCoprime_num_denom
            have huvK := congrArg (fun p => (p.map (algebraMap ℚ Kbar)).eval c) huv
            simp [hnum0, hden0] at huvK
          have hord_num0 : P.ord (Polynomial.aeval tK (r.num.map (algebraMap ℚ Kbar))) = 0 :=
            (P.res_ne_zero_iff.mp (hres_num.symm ▸ hnum_ne0)).2
          have hord_den_pos : 0 < P.ord (Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar))) :=
            (P.van_iff hden_ev_ne).mp ((P.res_eq_zero_iff hreg_den).mp (hres_den.trans hden0))
          omega
        · intro hlt
          by_contra hden_ne0
          have hord_den0 : P.ord (Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar))) = 0 :=
            (P.res_ne_zero_iff.mp (hres_den.symm ▸ hden_ne0)).2
          have : 0 ≤ P.ord (Polynomial.aeval tK (r.num.map (algebraMap ℚ Kbar))) := hreg_num
          omega
    have hmarks_iff : ∀ (r : RatFunc ℚ) (hr : IsNonconst r) (m : ℕ) (fnK : (bcK E.c₀).Fn)
        (hform : fnK = Polynomial.aeval tK (r.num.map (algebraMap ℚ Kbar)) /
          Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar)))
        (a : Option Kbar),
        Option.map ιC a ∈ marksP1 r m ↔
          ∃ i ∈ Finset.range m, (eT.symm a).value fnK = some (i : Kbar) := by
      intro r hr m fnK hform a
      let P := eT.symm a
      have hPa : P.value tK = a := eT.apply_symm_apply a
      have hden_neK : r.denom.map (algebraMap ℚ Kbar) ≠ 0 := fun h =>
        r.denom_ne_zero (Polynomial.map_injective _ (algebraMap ℚ Kbar).injective (by simpa using h))
      have hden_ev_ne : Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar)) ≠ 0 := fun h =>
        hden_neK ((transcendental_iff_injective.mp htK_nc.transcendental) (by simpa using h))
      cases a with
      | none =>
        simp only [Option.map_none, marksP1, Finset.mem_union, Finset.mem_image,
          reduceCtorEq, and_false, exists_false, false_or, hmem_ite]
        have hlt_t : P.ord tK < 0 := P.value_eq_none_iff.mp hPa
        have hlt_neg : 0 < -P.ord tK := by omega
        unfold hasInfMark
        constructor
        · rintro ⟨hdeg_le, i, hi, hcoeff⟩
          refine ⟨i, hi, ?_⟩
          rw [Place.value_eq_iff_van]
          let q := r.num - Polynomial.C (i : ℚ) * r.denom
          have hq_neQ : q ≠ 0 := hnum_sub_ne r hr (i : ℚ)
          have hq_neK : q.map (algebraMap ℚ Kbar) ≠ 0 := fun h =>
            hq_neQ (Polynomial.map_injective _ (algebraMap ℚ Kbar).injective (by simpa using h))
          have hq_ev_ne : Polynomial.aeval tK (q.map (algebraMap ℚ Kbar)) ≠ 0 := fun h =>
            hq_neK ((transcendental_iff_injective.mp htK_nc.transcendental) (by simpa using h))
          have hdiff : fnK - algebraMap Kbar (bcK E.c₀).Fn (i : Kbar) =
              Polynomial.aeval tK (q.map (algebraMap ℚ Kbar)) /
              Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar)) := by
            rw [hform, div_sub' hden_ev_ne]
            congr 1
            simp only [q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast,
              map_sub, map_mul, map_natCast]
            ring
          rw [hdiff, P.van_iff (div_ne_zero hq_ev_ne hden_ev_ne),
            P.ord_div hq_ev_ne hden_ev_ne, P.ord_aeval_of_neg hlt_t, P.ord_aeval_of_neg hlt_t,
            Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Kbar).injective,
            Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Kbar).injective]
          -- Show `q.natDegree < r.denom.natDegree` since `r.denom` is monic and `r.num.coeff d = i`!
          have hq_deg_lt : q.natDegree < r.denom.natDegree := by
            have hd_pos : 0 < r.denom.natDegree := by
              rcases hr with h1 | h2 <;> omega
            refine Polynomial.natDegree_lt_iff_degree_lt (by exact hq_neQ) |>.mpr ?_
            rw [Polynomial.degree_lt_iff_coeff_zero]
            intro n hn
            have hn_ge : r.denom.natDegree ≤ n := hn
            rcases hn_ge.eq_or_lt with rfl | hgt
            · simp [q, hcoeff, r.monic_denom.coeff_natDegree]
            · simp [q, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le hgt),
                Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          have : (q.natDegree : ℤ) < (r.denom.natDegree : ℤ) := by exact_mod_cast hq_deg_lt
          nlinarith
        · rintro ⟨i, hi, hval⟩
          rw [Place.value_eq_iff_van] at hval
          let q := r.num - Polynomial.C (i : ℚ) * r.denom
          have hq_neQ : q ≠ 0 := hnum_sub_ne r hr (i : ℚ)
          have hq_neK : q.map (algebraMap ℚ Kbar) ≠ 0 := fun h =>
            hq_neQ (Polynomial.map_injective _ (algebraMap ℚ Kbar).injective (by simpa using h))
          have hq_ev_ne : Polynomial.aeval tK (q.map (algebraMap ℚ Kbar)) ≠ 0 := fun h =>
            hq_neK ((transcendental_iff_injective.mp htK_nc.transcendental) (by simpa using h))
          have hdiff : fnK - algebraMap Kbar (bcK E.c₀).Fn (i : Kbar) =
              Polynomial.aeval tK (q.map (algebraMap ℚ Kbar)) /
              Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar)) := by
            rw [hform, div_sub' hden_ev_ne]
            congr 1
            simp only [q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast,
              map_sub, map_mul, map_natCast]
            ring
          rw [hdiff, P.van_iff (div_ne_zero hq_ev_ne hden_ev_ne),
            P.ord_div hq_ev_ne hden_ev_ne, P.ord_aeval_of_neg hlt_t, P.ord_aeval_of_neg hlt_t,
            Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Kbar).injective,
            Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Kbar).injective] at hval
          have hq_lt : q.natDegree < r.denom.natDegree := by
            have : (q.natDegree : ℤ) < (r.denom.natDegree : ℤ) := by nlinarith
            exact_mod_cast this
          have hdeg_le : r.num.natDegree ≤ r.denom.natDegree := by
            by_contra hgt
            push Not at hgt
            have hq_coeff : q.coeff r.num.natDegree = r.num.leadingCoeff := by
              simp [q, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
            have hq_coeff0 : q.coeff r.num.natDegree = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_trans hq_lt hgt)
            exact (Polynomial.leadingCoeff_ne_zero.mpr (by simpa using hnum_sub_ne r hr 0))
              (hq_coeff.symm.trans hq_coeff0)
          have hcoeff : r.num.coeff r.denom.natDegree = (i : ℚ) := by
            have h0 : q.coeff r.denom.natDegree = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt hq_lt
            simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
              r.monic_denom.coeff_natDegree, mul_one, sub_eq_zero] at h0
            exact h0
          exact ⟨hdeg_le, i, hi, hcoeff⟩
      | some c =>
        simp only [Option.map_some, marksP1, Finset.mem_union, Finset.mem_image, Option.some.injEq,
          hnotmem_ite, or_false, exists_eq_right, finiteMarks, Finset.mem_biUnion, Multiset.mem_toFinset]
        obtain ⟨hreg_t, hres_t⟩ := P.value_eq_some_iff.mp hPa
        have hreg_num : P.Reg (Polynomial.aeval tK (r.num.map (algebraMap ℚ Kbar))) :=
          P.reg_aeval hreg_t _
        have hreg_den : P.Reg (Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar))) :=
          P.reg_aeval hreg_t _
        have hres_num : P.res (Polynomial.aeval tK (r.num.map (algebraMap ℚ Kbar))) =
            (r.num.map (algebraMap ℚ Kbar)).eval c := by
          rw [P.res_aeval hreg_t, hres_t]
        have hres_den : P.res (Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar))) =
            (r.denom.map (algebraMap ℚ Kbar)).eval c := by
          rw [P.res_aeval hreg_t, hres_t]
        refine exists_congr fun i => and_congr_right fun hi => ?_
        let q := r.num - Polynomial.C (i : ℚ) * r.denom
        have hq_neQ : q ≠ 0 := hnum_sub_ne r hr (i : ℚ)
        have hq_neC : r.num.map (algebraMap ℚ ℂ) - Polynomial.C (i : ℂ) * r.denom.map (algebraMap ℚ ℂ) ≠ 0 := by
          have : r.num.map (algebraMap ℚ ℂ) - Polynomial.C (i : ℂ) * r.denom.map (algebraMap ℚ ℂ) =
              q.map (algebraMap ℚ ℂ) := by
            simp [q, Polynomial.map_sub, Polynomial.map_mul]
          rw [this]
          intro h0
          exact hq_neQ (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective (by simpa using h0))
        rw [Polynomial.mem_roots hq_neC, Polynomial.IsRoot]
        have hev_q : (r.num.map (algebraMap ℚ ℂ) -
            Polynomial.C (i : ℂ) * r.denom.map (algebraMap ℚ ℂ)).eval (ιC c) =
            ιC ((r.num.map (algebraMap ℚ Kbar)).eval c -
              (i : Kbar) * (r.denom.map (algebraMap ℚ Kbar)).eval c) := by
          have h1 : ∀ p : Polynomial ℚ, (p.map (algebraMap ℚ ℂ)).eval (ιC c) =
              ιC ((p.map (algebraMap ℚ Kbar)).eval c) := fun p => by
            rw [← hιC_comp, ← Polynomial.map_map, Polynomial.eval_map, ← Polynomial.eval₂_id,
              Polynomial.hom_eval₂]; rfl
          simp [Polynomial.eval_sub, Polynomial.eval_mul, h1, map_sub,
            map_mul, map_natCast]
        rw [hev_q, show ιC _ = 0 ↔ (r.num.map (algebraMap ℚ Kbar)).eval c -
            (i : Kbar) * (r.denom.map (algebraMap ℚ Kbar)).eval c = 0 from
          map_eq_zero_iff ιC hιC_inj, sub_eq_zero]
        rw [Place.value_eq_some_iff]
        constructor
        · intro hev_eq
          have hden_ne0 : (r.denom.map (algebraMap ℚ Kbar)).eval c ≠ 0 := by
            intro hden0
            have hnum0 : (r.num.map (algebraMap ℚ Kbar)).eval c = 0 := by
              rw [hev_eq, hden0, mul_zero]
            obtain ⟨u, v, huv⟩ := r.isCoprime_num_denom
            have huvK := congrArg (fun p => (p.map (algebraMap ℚ Kbar)).eval c) huv
            simp [hnum0, hden0] at huvK
          have hord_den0 : P.ord (Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar))) = 0 :=
            (P.res_ne_zero_iff.mp (hres_den.symm ▸ hden_ne0)).2
          have hreg_fn : P.Reg fnK := by
            rw [hform, div_eq_mul_inv]
            exact P.reg_mul hreg_num (P.reg_inv_iff.mpr hord_den0.le)
          refine ⟨hreg_fn, ?_⟩
          rw [hform, P.res_div hreg_num hord_den0.le, hres_num, hres_den, hev_eq,
            mul_div_cancel_right₀ _ hden_ne0]
        · rintro ⟨hreg_fn, hres_fn⟩
          have hden_ne0 : (r.denom.map (algebraMap ℚ Kbar)).eval c ≠ 0 := by
            intro hden0
            have hpole : Option.map ιC (some c) ∈ polesP1 r := by
              simp only [Option.map_some, polesP1, Finset.mem_union, Finset.mem_image,
                Option.some.injEq, exists_eq_right, finitePoles, Multiset.mem_toFinset]
              left
              have hden_neC : r.denom.map (algebraMap ℚ ℂ) ≠ 0 := fun h =>
                r.denom_ne_zero (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective (by simpa using h))
              rw [Polynomial.mem_roots hden_neC, Polynomial.IsRoot]
              have hev_C : (r.denom.map (algebraMap ℚ ℂ)).eval (ιC c) =
                  ιC ((r.denom.map (algebraMap ℚ Kbar)).eval c) := by
                rw [← hιC_comp, ← Polynomial.map_map, Polynomial.eval_map, ← Polynomial.eval₂_id,
                  Polynomial.hom_eval₂]; rfl
              rw [hev_C, hden0, map_zero]
            have hnone := (hpoles_iff r hr fnK hform (some c)).mp hpole
            exact (P.value_eq_none_iff.mp hnone).not_ge hreg_fn
          have hord_den0 : P.ord (Polynomial.aeval tK (r.denom.map (algebraMap ℚ Kbar))) = 0 :=
            (P.res_ne_zero_iff.mp (hres_den.symm ▸ hden_ne0)).2
          rw [hform, P.res_div hreg_num hord_den0.le, hres_num, hres_den] at hres_fn
          exact (div_eq_iff hden_ne0).mp hres_fn
    -- Every element of `boundaryP1 x_u y_u k l` is algebraic over `ℚ`, hence in `range (Option.map ιC)`.
    have hmem_alg : ∀ z ∈ boundaryP1 x_u y_u k l, ∃ a : Option Kbar, Option.map ιC a = z := by
      intro z hz
      cases z with
      | none => exact ⟨none, rfl⟩
      | some α =>
        have halg : IsAlgebraic ℚ α := by
          have hroot_alg : ∀ p : Polynomial ℚ, p ≠ 0 →
              (p.map (algebraMap ℚ ℂ)).eval α = 0 → IsAlgebraic ℚ α := fun p hp hev =>
            ⟨p, hp, by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hev⟩
          simp only [boundaryP1, Finset.mem_union, Finset.mem_symmDiff] at hz
          rcases hz with (hx | hy) | (⟨hx, _⟩ | ⟨hy, _⟩)
          · simp only [polesP1, Finset.mem_union, Finset.mem_image, Option.some.injEq,
              hnotmem_ite, or_false, exists_eq_right, finitePoles, Multiset.mem_toFinset] at hx
            exact hroot_alg x_u.denom x_u.denom_ne_zero (Polynomial.isRoot_of_mem_roots hx)
          · simp only [polesP1, Finset.mem_union, Finset.mem_image, Option.some.injEq,
              hnotmem_ite, or_false, exists_eq_right, finitePoles, Multiset.mem_toFinset] at hy
            exact hroot_alg y_u.denom y_u.denom_ne_zero (Polynomial.isRoot_of_mem_roots hy)
          · simp only [marksP1, Finset.mem_union, Finset.mem_image, Option.some.injEq,
              hnotmem_ite, or_false, exists_eq_right, finiteMarks, Finset.mem_biUnion,
              Multiset.mem_toFinset] at hx
            obtain ⟨i, _, hi⟩ := hx
            refine hroot_alg (x_u.num - Polynomial.C (i : ℚ) * x_u.denom)
              (hnum_sub_ne x_u hx_nc (i : ℚ)) ?_
            have := Polynomial.isRoot_of_mem_roots hi
            simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C] using this
          · simp only [marksP1, Finset.mem_union, Finset.mem_image, Option.some.injEq,
              hnotmem_ite, or_false, exists_eq_right, finiteMarks, Finset.mem_biUnion,
              Multiset.mem_toFinset] at hy
            obtain ⟨i, _, hi⟩ := hy
            refine hroot_alg (y_u.num - Polynomial.C (i : ℚ) * y_u.denom)
              (hnum_sub_ne y_u hy_nc (i : ℚ)) ?_
            have := Polynomial.isRoot_of_mem_roots hi
            simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C] using this
        have hmem_qbar : α ∈ qbar := (mem_algebraicClosure_iff (F := ℚ) (E := ℂ)).mpr halg
        exact ⟨some (toQbar.symm ⟨α, hmem_qbar⟩), by simp [ιC]⟩
    -- Match `bcKProj E.c₀ (e.symm (eT.symm a)).1 ∈ curveBoundary E` for every `Option.map ιC a ∈ boundaryP1`!
    have hmem_D_bar : ∀ a : Option Kbar, Option.map ιC a ∈ boundaryP1 x_u y_u k l →
        (e.symm (eT.symm a)).1 ∈ bcKProj E.c₀ ⁻¹' curveBoundary E := by
      intro a ha
      let p : closedPoints (bcK E.c₀) := e.symm (eT.symm a)
      have hep : e p = eT.symm a := e.apply_symm_apply _
      have hx_inf : Option.map ιC a ∈ polesP1 x_u ↔ E.x_f (bcKProj E.c₀ p.1) ∈ inftyP1 := by
        rw [hpoles_iff x_u hx_nc (xFnK E) hxK_formula a, ← hep,
          place_value_xFnK_iff E hk hl hS_pos e he p none, inftyP1_eq_compl_chart0]
        have hiff : xK E p.1 = (ptP1K none).support ↔ xK E p.1 ∉ ProjectiveLine.chart (Sp Kbar) 0 := by
          have hrange := ProjectiveLine.range_infty (Sp Kbar)
          rw [range_infty_P1K] at hrange; exact Set.ext_iff.mp hrange (xK E p.1)
        rw [hiff]
        have hpre : xK E p.1 ∈ ProjectiveLine.chart (Sp Kbar) 0 ↔
            E.x_f (bcKProj E.c₀ p.1) ∈ ProjectiveLine.chart (Sp ℚ) 0 := by
          rw [← ProjectiveLine.map_preimage_chart (Sp.map (algebraMap ℚ Kbar)) 0]
          change p1KToQ (xK E p.1) ∈ ProjectiveLine.chart (Sp ℚ) 0 ↔ _
          rw [← Scheme.Hom.comp_apply, xK_p1KToQ]; rfl
        exact not_congr hpre
      have hy_inf : Option.map ιC a ∈ polesP1 y_u ↔ E.y_f (bcKProj E.c₀ p.1) ∈ inftyP1 := by
        rw [hpoles_iff y_u hy_nc (yFnK E) hyK_formula a, ← hep,
          place_value_yFnK_iff E hk hl hS_pos e he p none, inftyP1_eq_compl_chart0]
        have hiff : yK E p.1 = (ptP1K none).support ↔ yK E p.1 ∉ ProjectiveLine.chart (Sp Kbar) 0 := by
          have hrange := ProjectiveLine.range_infty (Sp Kbar)
          rw [range_infty_P1K] at hrange; exact Set.ext_iff.mp hrange (yK E p.1)
        rw [hiff]
        have hpre : yK E p.1 ∈ ProjectiveLine.chart (Sp Kbar) 0 ↔
            E.y_f (bcKProj E.c₀ p.1) ∈ ProjectiveLine.chart (Sp ℚ) 0 := by
          rw [← ProjectiveLine.map_preimage_chart (Sp.map (algebraMap ℚ Kbar)) 0]
          change p1KToQ (yK E p.1) ∈ ProjectiveLine.chart (Sp ℚ) 0 ↔ _
          rw [← Scheme.Hom.comp_apply, yK_p1KToQ]; rfl
        exact not_congr hpre
      have hfin_mark_iff : ∀ (m : ℕ) (fQ : E.C₀ ⟶ P1Q) (fK : bcK E.c₀ ⟶ P1K)
          (hcomm : fK ≫ p1KToQ = bcKProj E.c₀ ≫ fQ)
          (hpi : fK ≫ π1K = bcKπ E.c₀)
          (fnK : (bcK E.c₀).Fn)
          (hval_iff : ∀ c : Option Kbar, (e p).value fnK = c ↔ fK p.1 = (ptP1K c).support),
          (∃ i ∈ Finset.range m, (e p).value fnK = some (i : Kbar)) ↔
            fQ (bcKProj E.c₀ p.1) ∈ finiteMarkedP1 m := by
        intro m fQ fK hcomm hpi fnK hval_iff
        simp_rw [hval_iff]
        unfold finiteMarkedP1 markedP1
        rw [Set.mem_sdiff, inftyP1_eq_compl_chart0, Set.notMem_compl_iff]
        change (∃ i ∈ Finset.range m, fK p.1 = (ptP1K (some (i : Kbar))).support) ↔
          (fQ (bcKProj E.c₀ p.1) ∉ P1Q.unitOpen (markedSection m)) ∧
          fQ (bcKProj E.c₀ p.1) ∈ ProjectiveLine.chart (Sp ℚ) 0
        rw [(reg_markedSection m).mem_unitOpen]
        have hpull_sec : p1KToQ.rawMap (markedSection m) = PSpace.poly (markedPoly Kbar m) := by
          rw [markedSection, ← markedPoly_map (algebraMap ℚ Kbar) m]
          exact (PSpace.poly_map (markedPoly ℚ m) (algebraMap ℚ Kbar)).symm
        have hunit_eq : IsUnit (markedSection m (fQ (bcKProj E.c₀ p.1))) ↔
            IsUnit (PSpace.poly (markedPoly Kbar m) (fK p.1)) := by
          have : fQ (bcKProj E.c₀ p.1) = p1KToQ (fK p.1) := by
            change (bcKProj E.c₀ ≫ fQ) p.1 = (fK ≫ p1KToQ) p.1; rw [hcomm]
          rw [this, ← p1KToQ.isUnit_rawMap (markedSection m) (fK p.1), hpull_sec]
        have hchart_eq : fQ (bcKProj E.c₀ p.1) ∈ ProjectiveLine.chart (Sp ℚ) 0 ↔
            fK p.1 ∈ ProjectiveLine.chart (Sp Kbar) 0 := by
          rw [← ProjectiveLine.map_preimage_chart (Sp.map (algebraMap ℚ Kbar)) 0]
          change fQ (bcKProj E.c₀ p.1) ∈ ProjectiveLine.chart (Sp ℚ) 0 ↔
            p1KToQ (fK p.1) ∈ ProjectiveLine.chart (Sp ℚ) 0
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hcomm]
        rw [hunit_eq, hchart_eq]
        -- On `chart 0`, `poly (markedPoly Kbar m) = relX 0 * ∏_{j < m} (relX 1 - j * relX 0)`.
        constructor
        · rintro ⟨i, hi, hpt⟩
          rw [hpt]
          refine ⟨fun hu => ?_, ptP1K_some_support (i : Kbar)⟩
          have hev : (ptP1K (some (i : Kbar))).eval (PSpace.poly (markedPoly Kbar m)) = 0 := by
            unfold ptP1K
            rw [eval_poly_mkPt_zero (markedPoly_isHomogeneous Kbar m), eval₂_markedPoly]
            have h0 : (∏ j ∈ Finset.range m, ((i : Kbar) - (j : Kbar))) = 0 :=
              Finset.prod_eq_zero hi (by simp)
            simp [h0]
          have hu' : IsUnit ((ptP1K (some (i : Kbar))).eval (PSpace.poly (markedPoly Kbar m))) :=
            (isUnit_map_iff (ptP1K (some (i : Kbar))).evalOs _).mpr hu
          rw [hev] at hu'
          exact not_isUnit_zero hu'
        · rintro ⟨hnu, hmem0⟩
          have hcl_y : IsClosed ({fK p.1} : Set P1K) := by
            have : IsProper (bcKπ E.c₀) := IsProjective.isProper (bcKπ E.c₀)
            have : IsProper (fK ≫ π1K) := by rw [hpi]; exact inferInstance
            have : IsProper fK := IsProper.of_comp fK π1K
            simpa only [Set.image_singleton] using fK.isClosedMap {p.1} p.2
          let q : P1K.pt Kbar := ⟨pointOfClosedPoint π1K (fK p.1) hcl_y⟩
          have hq_supp : q.support = fK p.1 :=
            pointOfClosedPoint_apply π1K (fK p.1) hcl_y (IsLocalRing.closedPoint Kbar)
          have hq_π : π1K.pt q = Sp.pt (RingHom.id Kbar) :=
            Scheme.pt.ext ((pointOfClosedPoint_comp π1K (fK p.1) hcl_y).trans Sp.map_id.symm)
          obtain ⟨c', hc'⟩ := (ProjectiveLine.support_mem_chart_iff q 0).mp (hq_supp.symm ▸ hmem0)
          rw [hq_π] at hc'
          have hnu_q : ¬ IsUnit (q.eval (PSpace.poly (markedPoly Kbar m))) := by
            rw [Scheme.pt.eval_def, isUnit_map_iff, hq_supp]; exact hnu
          rw [hc', eval_poly_mkPt_zero (markedPoly_isHomogeneous Kbar m), eval₂_markedPoly,
            IsUnit.mul_iff] at hnu_q
          have hu0_q : IsUnit ((ProjectiveLine.mkPt 0 (Sp.pt (RingHom.id Kbar)) c').eval
              (PSpace.relX (Sp Kbar) 0) ^ (m + 1)) :=
            (eval_relX_mkPt_zero (Sp.pt (RingHom.id Kbar)) c').1.pow (m + 1)
          have hprod0 : (∏ j ∈ Finset.range m, (c' - (j : Kbar))) = 0 := by
            by_contra hne
            exact hnu_q ⟨hu0_q, isUnit_iff_ne_zero.mpr (by simpa using hne)⟩
          obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
          have hc'_eq : c' = (j : Kbar) := sub_eq_zero.mp hj0
          exact ⟨j, hj, by rw [← hq_supp, hc', hc'_eq]; rfl⟩
      have hx_mark : Option.map ιC a ∈ marksP1 x_u k ↔ E.x_f (bcKProj E.c₀ p.1) ∈ finiteMarkedP1 k := by
        rw [hmarks_iff x_u hx_nc k (xFnK E) hxK_formula a, ← hep]
        exact hfin_mark_iff k E.x_f (xK E) (xK_p1KToQ E) (xK_π1K E) (xFnK E)
          (place_value_xFnK_iff E hk hl hS_pos e he p)
      have hy_mark : Option.map ιC a ∈ marksP1 y_u l ↔ E.y_f (bcKProj E.c₀ p.1) ∈ finiteMarkedP1 l := by
        rw [hmarks_iff y_u hy_nc l (yFnK E) hyK_formula a, ← hep]
        exact hfin_mark_iff l E.y_f (yK E) (yK_p1KToQ E) (yK_π1K E) (yFnK E)
          (place_value_yFnK_iff E hk hl hS_pos e he p)
      simp only [Set.mem_preimage, curveBoundary, Set.mem_union, Set.mem_sdiff]
      change (E.x_f (bcKProj E.c₀ p.1) ∈ inftyP1 ∨ E.y_f (bcKProj E.c₀ p.1) ∈ inftyP1) ∨
        (E.x_f (bcKProj E.c₀ p.1) ∈ finiteMarkedP1 k ∧ E.y_f (bcKProj E.c₀ p.1) ∉ finiteMarkedP1 l) ∨
        (E.y_f (bcKProj E.c₀ p.1) ∈ finiteMarkedP1 l ∧ E.x_f (bcKProj E.c₀ p.1) ∉ finiteMarkedP1 k)
      rw [← hx_inf, ← hy_inf, ← hx_mark, ← hy_mark]
      simp only [boundaryP1, Finset.mem_union, Finset.mem_symmDiff] at ha
      tauto
    -- Inject `boundaryP1 x_u y_u k l` into `D_bar`!
    let D_bar : Set (bcK E.c₀) := bcKProj E.c₀ ⁻¹' curveBoundary E
    have hD_bar_cl : IsClosed D_bar :=
      (curveBoundary_isClosed E hk hl hS_pos).preimage (bcKProj E.c₀).continuous
    have hD_bar_ne : D_bar ≠ Set.univ := by
      intro hu
      have : Surjective (bcKProj E.c₀) :=
        MorphismProperty.of_isPullback (isPullback_bcK E).flip inferInstance
      apply curveBoundary_ne_univ E hk hl hS_pos
      ext z; simp only [Set.mem_univ, iff_true]
      obtain ⟨w, rfl⟩ := (bcKProj E.c₀).surjective z
      exact hu.ge (Set.mem_univ w)
    have hD_bar_fin : D_bar.Finite := (Lang.curve_finite (bcKπ E.c₀) hD_bar_cl hD_bar_ne).1
    choose preA hpreA using hmem_alg
    let emb : { z // z ∈ boundaryP1 x_u y_u k l } → bcK E.c₀ :=
      fun z => (e.symm (eT.symm (preA z.1 z.2))).1
    have hemb_inj : Function.Injective emb := by
      intro z₁ z₂ h
      have h1 : e.symm (eT.symm (preA z₁.1 z₁.2)) = e.symm (eT.symm (preA z₂.1 z₂.2)) :=
        Subtype.ext h
      have h2 : preA z₁.1 z₁.2 = preA z₂.1 z₂.2 := eT.symm.injective (e.symm.injective h1)
      apply Subtype.ext
      rw [← hpreA z₁.1 z₁.2, ← hpreA z₂.1 z₂.2, h2]
    have hemb_mem : Set.range emb ⊆ D_bar := by
      rintro _ ⟨z, rfl⟩
      exact hmem_D_bar (preA z.1 z.2) (by rw [hpreA z.1 z.2]; exact z.2)
    have hcard_le : (boundaryP1 x_u y_u k l).card ≤ D_bar.ncard := by
      have h1 : (boundaryP1 x_u y_u k l).card = (Set.range emb).ncard := by
        rw [Set.ncard_range_of_injective hemb_inj, Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [h1]
      exact Set.ncard_le_ncard hemb_mem hD_bar_fin
    exact hcard_le.trans hD_bar_le
  -- 4. Construct the infinite sequence `u : ℕ → ℚ` from `E.S₃` avoiding finitely many bad points!
  let σ₀ : E.C₀.Raw := boundarySection ({q₀} : Set E.C₀)
  have hSNC_q₀ : SNC E.c₀ ({q₀} : Set E.C₀) := Lang.curve_snc E.c₀ hq₀_cl hq₀_ne
  have hcart_q₀ : (boundaryIdeal ({q₀} : Set E.C₀)).IsCartier := hSNC_q₀.isCartier
  -- For any `p ∈ E.S₃` with `(E.lift p hp).support ≠ q₀`, evaluate `t = t_raw / σ₀` at `E.lift p hp` in `ℚ`.
  let uOfPt : ∀ (p : ℕ × ℕ) (hp : p ∈ E.S₃), ℚ := fun p hp =>
    (E.lift p hp).eval t_raw / (E.lift p hp).eval σ₀
  -- Helper: at any `p ∈ E.S₃` with `q.support ≠ q₀`, `t ∈ E.C₀.fnLocal q.support` and `evalOs t = uOfPt p hp`.
  have ht_eval_pt : ∀ (p : ℕ × ℕ) (hp : p ∈ E.S₃),
      (E.lift p hp).support ≠ q₀ →
      ∃ t_loc : E.C₀.Os (E.lift p hp).support,
        E.C₀.toFn (E.lift p hp).support t_loc = t ∧
        (E.lift p hp).evalOs t_loc = uOfPt p hp := by
    intro p hp hne
    let q := E.lift p hp
    have hu_σ : IsUnit (σ₀ q.support) :=
      (isUnit_boundarySection hq₀_cl hcart_q₀).mpr hne
    let t_loc : E.C₀.Os q.support := t_raw q.support * (hu_σ.unit⁻¹ : _)
    refine ⟨t_loc, ?_, ?_⟩
    · have h1 := (ht_reg q.support).toFn
      have h2 := ((cuts_boundary hcart_q₀).reg q.support).toFn
      have hσ_ne : E.C₀.toFn q.support (σ₀ q.support) ≠ 0 :=
        (map_ne_zero_iff _ (E.C₀.toFn_injective q.support)).mpr hu_σ.ne_zero
      have hinv : E.C₀.toFn q.support (hu_σ.unit⁻¹ : _) = (E.C₀.toFn q.support (σ₀ q.support))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul]; simp
      rw [map_mul, hinv, ← div_eq_mul_inv, h1, h2,
        mul_div_mul_left _ _ ((boundaryLine ({q₀} : Set E.C₀)).coeff_ne_zero q.support), ht_eq]
    · rw [map_mul, ← Scheme.pt.eval_def]
      have hu_ev : IsUnit (q.eval σ₀) := (isUnit_map_iff q.evalOs _).mpr hu_σ
      have hinv_ev : q.evalOs (hu_σ.unit⁻¹ : _) = (q.eval σ₀)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [Scheme.pt.eval_def, ← map_mul]; simp
      rw [hinv_ev, ← div_eq_mul_inv]
  -- Similarly, at EVERY `p ∈ E.S₃`, `xFnQ E` and `yFnQ E` are regular at `E.lift p hp` and
  -- evaluate to `(p.1 + k - 1 : ℚ)` and `(p.2 + l - 1 : ℚ)`.
  have hx_eval_pt : ∀ (p : ℕ × ℕ) (hp : p ∈ E.S₃),
      ∃ x_loc : E.C₀.Os (E.lift p hp).support,
        E.C₀.toFn (E.lift p hp).support x_loc = xFnQ E ∧
        (E.lift p hp).evalOs x_loc = ((p.1 + k - 1 : ℕ) : ℚ) := by
    intro p hp
    let q := E.lift p hp
    let s0 := E.x_f.rawMap (PSpace.relX (Sp ℚ) 0)
    let s1 := E.x_f.rawMap (PSpace.relX (Sp ℚ) 1)
    have hs0 : (E.x_f.lineMap O1_P1).Reg s0 := (PSpace.reg_relX (Sp ℚ) 0).pull E.x_f
    have hs1 : (E.x_f.lineMap O1_P1).Reg s1 := (PSpace.reg_relX (Sp ℚ) 1).pull E.x_f
    have hev01 := eval_relX_mkPt_zero (Sp.pt (RingHom.id ℚ)) (((p.1 + k - 1 : ℕ) : ℤ) : ℚ)
    have hq_ev0 : q.eval s0 = (pt1 ((p.1 + k - 1 : ℕ) : ℤ)).eval (PSpace.relX (Sp ℚ) 0) := by
      rw [← E.lift_x_f p hp, Scheme.pt.eval_pt]
    have hq_ev1 : q.eval s1 = (pt1 ((p.1 + k - 1 : ℕ) : ℤ)).eval (PSpace.relX (Sp ℚ) 1) := by
      rw [← E.lift_x_f p hp, Scheme.pt.eval_pt]
    have hu_ev0 : IsUnit (q.eval s0) := hq_ev0 ▸ hev01.1
    have hu_s0 : IsUnit (s0 q.support) := (isUnit_map_iff q.evalOs _).mp hu_ev0
    let x_loc : E.C₀.Os q.support := s1 q.support * (hu_s0.unit⁻¹ : _)
    refine ⟨x_loc, ?_, ?_⟩
    · have hinv : E.C₀.toFn q.support (hu_s0.unit⁻¹ : _) = (E.C₀.toFn q.support (s0 q.support))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left; rw [← map_mul]; simp
      rw [map_mul, hinv, ← div_eq_mul_inv, (hs1 q.support).toFn, (hs0 q.support).toFn,
        mul_div_mul_left _ _ ((E.x_f.lineMap O1_P1).coeff_ne_zero q.support)]; rfl
    · have hinv_ev : q.evalOs (hu_s0.unit⁻¹ : _) = (q.eval s0)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left; rw [Scheme.pt.eval_def, ← map_mul]; simp
      rw [map_mul, ← Scheme.pt.eval_def, hinv_ev, ← div_eq_mul_inv, hq_ev1, hq_ev0]
      unfold pt1
      rw [hev01.2, mul_div_cancel_left₀ _ hev01.1.ne_zero]
      simp
  have hy_eval_pt : ∀ (p : ℕ × ℕ) (hp : p ∈ E.S₃),
      ∃ y_loc : E.C₀.Os (E.lift p hp).support,
        E.C₀.toFn (E.lift p hp).support y_loc = yFnQ E ∧
        (E.lift p hp).evalOs y_loc = ((p.2 + l - 1 : ℕ) : ℚ) := by
    intro p hp
    let q := E.lift p hp
    let s0 := E.y_f.rawMap (PSpace.relX (Sp ℚ) 0)
    let s1 := E.y_f.rawMap (PSpace.relX (Sp ℚ) 1)
    have hs0 : (E.y_f.lineMap O1_P1).Reg s0 := (PSpace.reg_relX (Sp ℚ) 0).pull E.y_f
    have hs1 : (E.y_f.lineMap O1_P1).Reg s1 := (PSpace.reg_relX (Sp ℚ) 1).pull E.y_f
    have hev01 := eval_relX_mkPt_zero (Sp.pt (RingHom.id ℚ)) (((p.2 + l - 1 : ℕ) : ℤ) : ℚ)
    have hq_ev0 : q.eval s0 = (pt1 ((p.2 + l - 1 : ℕ) : ℤ)).eval (PSpace.relX (Sp ℚ) 0) := by
      rw [← E.lift_y_f p hp, Scheme.pt.eval_pt]
    have hq_ev1 : q.eval s1 = (pt1 ((p.2 + l - 1 : ℕ) : ℤ)).eval (PSpace.relX (Sp ℚ) 1) := by
      rw [← E.lift_y_f p hp, Scheme.pt.eval_pt]
    have hu_ev0 : IsUnit (q.eval s0) := hq_ev0 ▸ hev01.1
    have hu_s0 : IsUnit (s0 q.support) := (isUnit_map_iff q.evalOs _).mp hu_ev0
    let y_loc : E.C₀.Os q.support := s1 q.support * (hu_s0.unit⁻¹ : _)
    refine ⟨y_loc, ?_, ?_⟩
    · have hinv : E.C₀.toFn q.support (hu_s0.unit⁻¹ : _) = (E.C₀.toFn q.support (s0 q.support))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left; rw [← map_mul]; simp
      rw [map_mul, hinv, ← div_eq_mul_inv, (hs1 q.support).toFn, (hs0 q.support).toFn,
        mul_div_mul_left _ _ ((E.y_f.lineMap O1_P1).coeff_ne_zero q.support)]; rfl
    · have hinv_ev : q.evalOs (hu_s0.unit⁻¹ : _) = (q.eval s0)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left; rw [Scheme.pt.eval_def, ← map_mul]; simp
      rw [map_mul, ← Scheme.pt.eval_def, hinv_ev, ← div_eq_mul_inv, hq_ev1, hq_ev0]
      unfold pt1
      rw [hev01.2, mul_div_cancel_left₀ _ hev01.1.ne_zero]
      simp
  -- For any fixed `r₀ : ℚ`, only finitely many `p ∈ E.S₃` satisfy `uOfPt p hp = r₀`!
  have hfiber_u_fin : ∀ r₀ : ℚ,
      { p : ℕ × ℕ | ∃ hp : p ∈ E.S₃, (E.lift p hp).support ≠ q₀ ∧ uOfPt p hp = r₀ }.Finite := by
    intro r₀
    let sec : E.C₀.Raw := t_raw - E.c₀.spCoord r₀ * σ₀
    have hsec_reg : (boundaryLine ({q₀} : Set E.C₀)).Reg sec := by
      intro z
      exact (ht_reg z).sub (((cuts_boundary hcart_q₀).reg z).left_mul' (E.c₀.regAt_spCoord r₀ z))
    have hsec_ne : sec ≠ 0 := by
      intro h0
      have hgen := congrArg E.C₀.atGen h0
      simp only [sec, map_sub, map_mul, map_zero] at hgen
      have hσ_ne : E.C₀.atGen σ₀ ≠ 0 := by
        have hu : IsUnit (σ₀ (genericPoint E.C₀)) :=
          (isUnit_boundarySection hq₀_cl hcart_q₀).mpr fun h => by
            have : Smooth E.c₀ := SmoothOfRelativeDimension.smooth 1 E.c₀
            have hgen_cl : IsClosed ({genericPoint E.C₀} : Set E.C₀) :=
              Set.mem_singleton_iff.mp h ▸ hq₀_cl
            have hdim1 : topologicalKrullDim E.C₀ = 1 := by
              obtain ⟨_, hr⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp E.c₀_smooth
              simpa using (show Numerical.Pure E.c₀ 1 from hr).dim
            have hsub : Subsingleton E.C₀ := ⟨fun a b => by
              have ha := Set.mem_singleton_iff.mp ((genericPoint_specializes a).mem_closed hgen_cl rfl)
              have hb := Set.mem_singleton_iff.mp ((genericPoint_specializes b).mem_closed hgen_cl rfl)
              exact ha.trans hb.symm⟩
            have h0' := topologicalKrullDim_zero_of_discreteTopology E.C₀
            rw [hdim1] at h0'
            exact not_le_of_gt (by decide : (0 : WithBot ℕ∞) < 1) h0'
        exact hu.ne_zero
      have ht_const : t = E.c₀.spFn r₀ := by
        rw [ht_eq, div_eq_iff hσ_ne]
        exact sub_eq_zero.mp hgen
      have htK_const : tK = algebraMap Kbar (bcK E.c₀).Fn (algebraMap ℚ Kbar r₀) := by
        change (bcKProj E.c₀).mapFn t = _
        rw [ht_const, hcomm_bc r₀]; rfl
      exact htK_nc ⟨algebraMap ℚ Kbar r₀, htK_const.symm⟩
    have hZ_cl : IsClosed ((E.C₀.unitOpen sec : Set E.C₀)ᶜ) :=
      (E.C₀.unitOpen sec).isOpen.isClosed_compl
    have hZ_ne : (E.C₀.unitOpen sec : Set E.C₀)ᶜ ≠ Set.univ := by
      intro hu
      -- `sec` is nonzero, hence a unit at `genericPoint E.C₀`!
      have hgen_unit : IsUnit (sec (genericPoint E.C₀)) := by
        change IsUnit (E.C₀.atGen sec)
        exact isUnit_iff_ne_zero.mpr fun h0 => hsec_ne (hsec_reg.eq_of_atGen_eq (LineBundle.reg_zero _) h0)
      exact hu.ge (Set.mem_univ (genericPoint E.C₀)) (hsec_reg.mem_unitOpen.mpr hgen_unit)
    have hZ_fin : ((E.C₀.unitOpen sec : Set E.C₀)ᶜ).Finite :=
      (Lang.curve_finite E.c₀ hZ_cl hZ_ne).1
    have hsub : { p : E.S₃ | (E.lift p.1 p.2).support ≠ q₀ ∧ uOfPt p.1 p.2 = r₀ }.Finite := by
      refine (hZ_fin.preimage (f := fun p : E.S₃ => (E.lift p.1 p.2).support) ?_).subset ?_
      · intro p _ q _ h; exact Subtype.ext (E.lift_support_inj p.2 q.2 h)
      · rintro ⟨p, hp⟩ ⟨hne, hu_eq⟩
        change (E.lift p hp).support ∉ E.C₀.unitOpen sec
        rw [hsec_reg.mem_unitOpen]
        intro hu
        have hev_unit : IsUnit ((E.lift p hp).eval sec) :=
          (isUnit_map_iff (E.lift p hp).evalOs _).mpr hu
        have hev_zero : (E.lift p hp).eval sec = 0 := by
          have hsp : (E.lift p hp).eval (E.c₀.spCoord r₀) = r₀ := by
            have := E.c₀.eval_spCoord r₀ (E.lift p hp)
            rw [E.lift_c₀ p hp] at this
            simpa only [Sp.toRingHom_pt, RingHom.id_apply] using this
          have hu_σ : IsUnit ((E.lift p hp).eval σ₀) :=
            (isUnit_map_iff (E.lift p hp).evalOs _).mpr ((isUnit_boundarySection hq₀_cl hcart_q₀).mpr hne)
          have h1 : (E.lift p hp).eval t_raw = r₀ * (E.lift p hp).eval σ₀ := by
            have := (div_eq_iff hu_σ.ne_zero).mp hu_eq
            exact this
          change (E.lift p hp).eval (t_raw - E.c₀.spCoord r₀ * σ₀) = 0
          rw [map_sub, map_mul, hsp, h1, sub_self]
        rw [hev_zero] at hev_unit
        exact not_isUnit_zero hev_unit
    refine (hsub.image Subtype.val).subset ?_
    rintro p ⟨hp, hne, hu_eq⟩
    exact ⟨⟨p, hp⟩, ⟨hne, hu_eq⟩, rfl⟩
  -- Exclude the finite set of points in `E.S₃` where `q.support = q₀` or `x_u.denom(u) = 0` or `y_u.denom(u) = 0`.
  let badQ₀ : Set (ℕ × ℕ) := { p | ∃ hp : p ∈ E.S₃, (E.lift p hp).support = q₀ }
  have hbadQ₀_fin : badQ₀.Finite := by
    have h1 : { p : E.S₃ | (E.lift p.1 p.2).support = q₀ }.Finite :=
      (Set.finite_singleton q₀).preimage fun p _ q _ h => Subtype.ext (E.lift_support_inj p.2 q.2 h)
    refine (h1.image Subtype.val).subset ?_
    rintro p ⟨hp, hq⟩; exact ⟨⟨p, hp⟩, hq, rfl⟩
  let badRoots : Finset ℚ := x_u.denom.roots.toFinset ∪ y_u.denom.roots.toFinset
  let badPoles : Set (ℕ × ℕ) :=
    ⋃ r₀ ∈ (badRoots : Set ℚ),
      { p : ℕ × ℕ | ∃ hp : p ∈ E.S₃, (E.lift p hp).support ≠ q₀ ∧ uOfPt p hp = r₀ }
  have hbadPoles_fin : badPoles.Finite :=
    badRoots.finite_toSet.biUnion fun r₀ _ => hfiber_u_fin r₀
  let S₄ : Set (ℕ × ℕ) := E.S₃ \ (badQ₀ ∪ badPoles)
  have hS₄_inf : S₄.Infinite := E.hS₃_inf.sdiff (hbadQ₀_fin.union hbadPoles_fin)
  have hS₄_sub : S₄ ⊆ E.S₃ := Set.sdiff_subset
  obtain ⟨seq, hseq_mem, hseq_gt⟩ :=
    exists_tendsto_seq_of_infinite hk hl S₄ (fun p hp => hS_pos p (E.hS₃_sub (hS₄_sub hp))) hS₄_inf
  have hseq_S₃ : ∀ r : ℕ, seq r ∈ E.S₃ := fun r => hS₄_sub (hseq_mem r)
  have hseq_neq0 : ∀ r : ℕ, (E.lift (seq r) (hseq_S₃ r)).support ≠ q₀ := fun r h =>
    (hseq_mem r).2 (Or.inl ⟨hseq_S₃ r, h⟩)
  let u : ℕ → ℚ := fun r => uOfPt (seq r) (hseq_S₃ r)
  have hu_nonpole_x : ∀ r : ℕ, x_u.denom.eval (u r) ≠ 0 := by
    intro r h0
    have hmem_r : u r ∈ badRoots := Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots x_u.denom_ne_zero).mpr h0))
    exact (hseq_mem r).2 (Or.inr (Set.mem_biUnion hmem_r ⟨hseq_S₃ r, hseq_neq0 r, rfl⟩))
  have hu_nonpole_y : ∀ r : ℕ, y_u.denom.eval (u r) ≠ 0 := by
    intro r h0
    have hmem_r : u r ∈ badRoots := Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots y_u.denom_ne_zero).mpr h0))
    exact (hseq_mem r).2 (Or.inr (Set.mem_biUnion hmem_r ⟨hseq_S₃ r, hseq_neq0 r, rfl⟩))
  have hu_eval_rat : ∀ (r_fn : RatFunc ℚ) (fnQ : E.C₀.Fn)
      (hform : Polynomial.aeval t r_fn.num / Polynomial.aeval t r_fn.denom = fnQ)
      (n : ℕ) (valQ : ℚ)
      (hloc : ∃ z_loc : E.C₀.Os (E.lift (seq n) (hseq_S₃ n)).support,
        E.C₀.toFn (E.lift (seq n) (hseq_S₃ n)).support z_loc = fnQ ∧
        (E.lift (seq n) (hseq_S₃ n)).evalOs z_loc = valQ)
      (hden_ne : r_fn.denom.eval (u n) ≠ 0),
      ratFuncEvalQ r_fn (u n) = valQ := by
    intro r_fn fnQ hform n valQ hloc hden_ne
    obtain ⟨t_loc, ht_loc_fn, ht_loc_ev⟩ := ht_eval_pt (seq n) (hseq_S₃ n) (hseq_neq0 n)
    obtain ⟨z_loc, hz_loc_fn, hz_loc_ev⟩ := hloc
    let q := E.lift (seq n) (hseq_S₃ n)
    have hden_t_ne : Polynomial.aeval t r_fn.denom ≠ 0 := fun h0 =>
      r_fn.denom_ne_zero ((transcendental_iff_injective.mp ht_tr) (by simpa using h0))
    have hrel_fn : Polynomial.aeval t r_fn.num = fnQ * Polynomial.aeval t r_fn.denom := by
      rw [← hform, div_mul_cancel₀ _ hden_t_ne]
    -- Lift the polynomial identity from `E.C₀.Fn` to the stalk `E.C₀.Os q.support`!
    let : Algebra ℚ (E.C₀.Os q.support) := (E.c₀.spOs q.support).toAlgebra
    have htoFn_aeval : ∀ p : Polynomial ℚ,
        E.C₀.toFn q.support (Polynomial.aeval t_loc p) = Polynomial.aeval t p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, ha, hb]
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, map_mul, map_pow, ht_loc_fn, map_mul, Polynomial.aeval_C,
          map_pow, Polynomial.aeval_X]
        exact congrArg (· * t ^ m) (E.c₀.toFn_spOs q.support c)
    have hrel_stalk : Polynomial.aeval t_loc r_fn.num =
        z_loc * Polynomial.aeval t_loc r_fn.denom := by
      apply E.C₀.toFn_injective q.support
      rw [map_mul, htoFn_aeval, htoFn_aeval, hz_loc_fn, hrel_fn]
    have hev_aeval : ∀ p : Polynomial ℚ,
        q.evalOs (Polynomial.aeval t_loc p) = p.eval (u n) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, map_mul, map_pow, ht_loc_ev, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hsp : q.evalOs (E.c₀.spOs q.support c) = c := by
          have := E.c₀.eval_spCoord c q
          rw [E.lift_c₀ (seq n) (hseq_S₃ n)] at this
          simpa only [Scheme.pt.eval_def, Scheme.Hom.spOs_apply, Sp.toRingHom_pt,
            RingHom.id_apply] using this
        exact congrArg (· * (u n) ^ m) hsp
    have hev_eq := congrArg q.evalOs hrel_stalk
    rw [map_mul, hev_aeval, hev_aeval, hz_loc_ev] at hev_eq
    unfold ratFuncEvalQ
    exact (div_eq_iff hden_ne).mpr hev_eq
  have hu_vals : ∀ r : ℕ, ∃ x y : ℕ,
      OrderedStarts k l dir x y ∧
      (x, y) ∈ S ∧
      ratFuncEvalQ x_u (u r) = ((x + k - 1 : ℕ) : ℚ) ∧
      ratFuncEvalQ y_u (u r) = ((y + l - 1 : ℕ) : ℚ) := by
    intro r
    refine ⟨(seq r).1, (seq r).2, (hS (seq r) (E.hS₃_sub (hseq_S₃ r))).1,
      E.hS₃_sub (hseq_S₃ r), ?_, ?_⟩
    · exact hu_eval_rat x_u (xFnQ E) hx_u_apply r _ (hx_eval_pt (seq r) (hseq_S₃ r)) (hu_nonpole_x r)
    · exact hu_eval_rat y_u (yFnQ E) hy_u_apply r _ (hy_eval_pt (seq r) (hseq_S₃ r)) (hu_nonpole_y r)
  have hu_x_tendsto : ∀ M : ℚ, ∃ N : ℕ, ∀ r ≥ N, M < ratFuncEvalQ x_u (u r) := by
    intro M
    obtain ⟨N, hN⟩ := exists_nat_ge M
    refine ⟨N, fun r hr => ?_⟩
    have hval := hu_eval_rat x_u (xFnQ E) hx_u_apply r _ (hx_eval_pt (seq r) (hseq_S₃ r))
      (hu_nonpole_x r)
    rw [hval]
    have hgt : r < (seq r).1 := (hseq_gt r).1
    have hlt_nat : N < (seq r).1 + k - 1 := by omega
    have hlt_q : (N : ℚ) < ((seq r).1 + k - 1 : ℕ) := by exact_mod_cast hlt_nat
    exact lt_of_le_of_lt hN hlt_q
  exact ⟨{
    x_u := x_u
    y_u := y_u
    hx_nc := hx_nc
    hy_nc := hy_nc
    birat := hbirat
    hD0 := hD0_card
    u := u
    u_nonpole_x := hu_nonpole_x
    u_nonpole_y := hu_nonpole_y
    u_vals := hu_vals
    u_x_tendsto := hu_x_tendsto
  }⟩

end BcK

/-- Unconditional discharge of `Erdos931.ArithmeticReduction` (Proposition 2.1):
every infinite set `S` of ordered equal-prime-support block pairs (`3 ≤ l ≤ k`) yields a
normalized `GeomConfig k l dir S`. -/
theorem arithmeticReduction : Erdos931.ArithmeticReduction := by
  intro k l dir S hl hlk hS hinf
  have hk : 2 ≤ k := by omega
  have hl2 : 2 ≤ l := by omega
  have hkl : k + l < k * l := by nlinarith
  have hS_pos : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (blockProd k p.1).primeFactors = (blockProd l p.2).primeFactors := fun p hp =>
    let ⟨ho, hpf⟩ := hS p hp
    ⟨ho.1, ho.2.1, hpf⟩
  obtain ⟨E⟩ := extract_curve hk hl2 hkl S hS_pos hinf
  obtain ⟨d⟩ := rationalParamData_of_extractedCurve E (dir := dir) hk hl2 hS
  exact geomConfig_of_rationalParamData d

end Bridge
