import Bridge.SiegelRationalParam

/-!
A version of the curve extraction argument from
Bridge/SiegelRationalParam.lean in which a proper closed subset is
supplied directly. This is the portion of the argument valid even at
equal lengths two. The local dimension and lifting arguments below
adapt its first section. The global boundary and genus results are
imported from the original proof.
-/
noncomputable section
namespace Bridge.Pairs
open CategoryTheory Limits AlgebraicGeometry NumberField Filter Topology TopologicalSpace
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith hiding Place
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Unbounded.Four
open Erdos931 Erdos931.Arithmetic
open scoped Classical IntermediateField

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


theorem extract_on_closed {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (S : Set (ℕ × ℕ)) (hinf : S.Infinite)
    (Z : Set P1ProdQ) (hZ_closed : IsClosed Z) (hZ_ne : Z ≠ Set.univ)
    (hs : ∀ p ∈ S, (ptOfEnds k l p.1 p.2).support ∈ Z) :
    Nonempty (ExtractedCurve k l S) := by
  have : AlgebraicGeometry.IsNoetherian P1ProdQ := isNoetherian_of_finiteType π
  let S₁ : Set (ℕ × ℕ) := { p ∈ S | (ptOfEnds k l p.1 p.2).support ∈ Z }
  have hS₁_inf : S₁.Infinite := hinf.mono (fun p hp => ⟨hp,hs p hp⟩)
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

theorem parametrization {S : Set (ℕ × ℕ)} (hinf : S.Infinite)
    (Z : Set P1ProdQ) (hz : IsClosed Z) (hne : Z ≠ Set.univ)
    (hs : ∀ p ∈ S, (ptOfEnds 2 2 p.1 p.2).support ∈ Z)
    (ho : ∀ p ∈ S, OrderedStarts 2 2 .forward p.1 p.2 ∧
       (blockProd 2 p.1).primeFactors = (blockProd 2 p.2).primeFactors) :
    Nonempty (RationalParamData 2 2 .forward S) := by
  obtain ⟨E⟩ := extract_on_closed (k:=2) (l:=2) (by decide) (by decide) S hinf Z hz hne hs
  exact rationalParamData_of_extractedCurve E (by decide) (by decide) ho

end Bridge.Pairs
#print axioms Bridge.Pairs.parametrization
