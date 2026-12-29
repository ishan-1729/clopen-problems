import Scale
namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    {S A : Finset V} {a : V} {w : V → ℝ}
set_option linter.unusedSectionVars false

theorem pdon_nn (h : PDOn M S) (x : V → ℝ) (hx : ∀ i, i ∉ S → x i = 0) :
    0 ≤ dotProduct x (M.mulVec x) := by
  by_cases e : x = 0
  · simp [e]
  exact (h x hx e).le

theorem sym_dot (hs : sign M) (x y : V → ℝ) :
    dotProduct x (M.mulVec y) = dotProduct y (M.mulVec x) := by
  simp only [mulVec,dotProduct,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs.1.apply i j]
  ring

structure Potential (M : Matrix V V ℝ) (S : Finset V) (a : V) (w : V → ℝ) : Prop where
  mem : a ∈ S
  supp : ∀ i, i ∉ S → w i = 0
  anchor : w a = 1
  zero : ∀ i ∈ S, i ≠ a → M.mulVec w i = 0

theorem Potential.exists (hp : PDOn M S) (ha : a ∈ S) : ∃ w, Potential M S a w := by
  let F : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun x i => if i ∈ S ∧ i ≠ a then M.mulVec x i else x i
      map_add' := by
        intro x y
        ext i
        simp only [mulVec_add,Pi.add_apply]
        split <;> rfl
      map_smul' := by
        intro c x
        ext i
        simp only [mulVec_smul,Pi.smul_apply,RingHom.id_apply]
        split <;> rfl }
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have h (i : V) : (if i ∈ S ∧ i ≠ a then M.mulVec x i else x i) = 0 := congrFun hx i
    by_contra hne
    have he := hp x (by intro i hi; simpa [hi] using h i) hne
    apply he.ne'
    refine sum_eq_zero (fun i _ => ?_)
    by_cases hi : i ∈ S ∧ i ≠ a
    · exact mul_eq_zero_of_right _ (by simpa [hi] using h i)
    · exact mul_eq_zero_of_left (by simpa [hi] using h i) _
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hinj (fun i => if i = a then 1 else 0)
  have h (i : V) : (if i ∈ S ∧ i ≠ a then M.mulVec w i else w i) =
      if i = a then 1 else 0 := congrFun hw i
  refine ⟨w,ha,?_,by simpa using h a,?_⟩
  · intro i hi
    have hn : i ≠ a := by rintro rfl; contradiction
    simpa [hi,hn] using h i
  · intro i hi hn
    simpa [hi,hn] using h i

theorem Potential.value (hw : Potential M S a w) (y : V → ℝ)
    (hy : ∀ i, i ∉ S → y i = 0) :
    dotProduct y (M.mulVec w) = y a * M.mulVec w a := by
  apply sum_eq_single_of_mem a (mem_univ _)
  intro i _ hi
  by_cases h : i ∈ S
  · rw [hw.zero _ h hi,mul_zero]
  rw [hy _ h,zero_mul]

theorem Potential.pos (hw : Potential M S a w) (hp : PDOn M S) :
    0 < M.mulVec w a := by
  have h := hp w hw.supp (by intro e; have := hw.anchor; simp [e] at this)
  rwa [hw.value w hw.supp,hw.anchor,one_mul] at h

theorem Potential.minimum (hw : Potential M S a w) (hp : PDOn M S) (hs : sign M)
    (y : V → ℝ) (hy : ∀ i, i ∉ S → y i = 0) (hya : y a = 1) :
    M.mulVec w a ≤ dotProduct y (M.mulVec y) := by
  have h := pdon_nn hp (y-w) (by intro i hi; simp [hy i hi,hw.supp i hi])
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,sym_dot hs w y,
    hw.value y hy,hw.value w hw.supp,hya,hw.anchor] at h
  linarith

theorem Potential.nonneg (hw : Potential M S a w) (hp : PDOn M S) (i : V)
    (hi : i ∈ S) : 0 ≤ M.mulVec w i := by
  by_cases e : i = a
  · exact e.symm ▸ (hw.pos hp).le
  exact (hw.zero i hi e).ge

theorem minimum_principle (hs : sign M) (hp : PDOn M S) (z : V → ℝ)
    (hz : ∀ i ∈ S, z i < 0 → 0 ≤ ∑ j ∈ S, M i j * z j) :
    ∀ i ∈ S, 0 ≤ z i := by
  let x (i : V) := if i ∈ S then min (z i) 0 else 0
  have hx : ∀ i, i ∉ S → x i = 0 := by intro i hi; simp [x,hi]
  have hq : dotProduct x (M.mulVec x) ≤ 0 := by
    refine sum_nonpos fun i _ => ?_
    by_cases hi : i ∈ S
    · by_cases hneg : z i < 0
      · have he : x i = z i := by simp [x,hi,hneg.le]
        rw [he]
        apply mul_nonpos_of_nonpos_of_nonneg hneg.le
        refine (hz i hi hneg).trans ?_
        change _ ≤ ∑ j, M i j * x j
        rw [←sum_subset (subset_univ S) (f := fun j => M i j * x j)
          (by intro j _ hj; rw [hx j hj,mul_zero])]
        refine sum_le_sum fun j hj => ?_
        by_cases e : i = j
        · subst j; rw [he]
        exact mul_le_mul_of_nonpos_left (by simp [x,hj]) (hs.2 _ _ e)
      · simp [x,hi,le_of_not_gt hneg]
    · rw [hx _ hi,zero_mul]
  have he : x = 0 := by by_contra hne; exact (hp x hx hne).not_ge hq
  intro i hi
  have hu : min (z i) 0 = 0 := by simpa [x,hi] using congrFun he i
  exact min_eq_right_iff.mp hu

theorem inside_ge (hs : sign M) (hw : Potential M S a w) (hp : PDOn M S)
    (ha : A ⊆ S) (i : V) (hi : i ∈ A) (hpos : ∀ j, j ∉ A → 0 ≤ w j) :
    0 ≤ ∑ j ∈ A, M i j * w j := by
  refine (hw.nonneg hp i (ha hi)).trans ?_
  exact sum_le_sum_of_subset_of_nonpos (subset_univ A)
    (fun j _ hj => mul_nonpos_of_nonpos_of_nonneg
      (hs.2 i j (by rintro rfl; contradiction)) (hpos j hj))

theorem Potential.nn (hw : Potential M S a w) (hp : PDOn M S) (hs : sign M) (i : V) :
    0 ≤ w i := by
  by_cases hi : i ∈ S
  · exact minimum_principle hs hp w (fun j hj _ =>
      inside_ge hs hw hp (Subset.refl S) j hj (fun k hk => (hw.supp k hk).ge)) _ hi
  exact (hw.supp i hi).ge

end CDV
