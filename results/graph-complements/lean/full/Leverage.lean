import Basic

namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

private theorem ortho_rows {n : ℕ} (U : Submodule ℝ (V → ℝ))
    (w : Fin n → V → ℝ) (hw : ∀ i, w i ∈ U)
    (ho : ∀ i k, (∑ j, w i j * w k j) = if i = k then 1 else 0)
    (δ : ℝ) (hd : 0 < δ) (hn : δ * Fintype.card V < n) :
    ∃ x ∈ U, ∃ i : V, δ * (∑ j, x j ^ 2) < x i ^ 2 := by
  have hs : ∑ j, ∑ i, w i j ^ 2 = (n : ℝ) := by
    rw [sum_comm]
    simp only [sq, ho, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  obtain ⟨j,hj⟩ : ∃ j, δ < ∑ i, w i j ^ 2 := by
    by_contra! h
    have hh := sum_le_sum (s := univ) (fun j _ ↦ h j)
    rw [hs,sum_const,card_univ,nsmul_eq_mul,mul_comm] at hh
    exact hn.not_ge hh
  let x := ∑ i, w i j • w i
  have hxe (k : V) : x k = ∑ i, w i j * w i k := by
    simp [x, Finset.sum_apply]
  have hxj : x j = ∑ i, w i j ^ 2 := by simp [hxe,sq]
  have hxw (i : Fin n) : ∑ k, w i k * x k = w i j := by
    simp_rw [hxe,mul_sum]
    rw [sum_comm]
    simp_rw [show ∀ k l, w i k * (w l j * w l k) = w l j * (w i k * w l k) from
      fun k l ↦ mul_left_comm _ _ _, ←mul_sum, ho]
    simp
  have hxx : ∑ k, x k ^ 2 = x j := by
    calc
      _ = ∑ k, ∑ i, w i j * (w i k * x k) := by
        refine sum_congr rfl (fun k _ ↦ ?_)
        simp_rw [←mul_assoc, ←sum_mul, ←hxe, sq]
      _ = x j := by
        rw [sum_comm]
        simp_rw [←mul_sum, hxw]
        exact (hxe j).symm
  refine ⟨x,U.sum_mem (fun i _ ↦ U.smul_mem _ (hw i)),j,?_⟩
  rw [hxx,hxj,sq]
  exact mul_lt_mul_of_pos_right hj (hd.trans hj)

theorem leverage (U : Submodule ℝ (V → ℝ)) (δ : ℝ) (hd : 0 < δ)
    (hdim : δ * Fintype.card V < Module.finrank ℝ U) :
    ∃ x ∈ U, ∃ i : V, δ * (∑ j, x j ^ 2) < x i ^ 2 := by
  let e : (V → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ V := (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm
  let W := U.map e.toLinearMap
  let b := stdOrthonormalBasis ℝ W
  let w (i : Fin (Module.finrank ℝ W)) := e.symm (b i).val
  refine ortho_rows U w ?_ ?_ δ hd ?_
  · intro i
    obtain ⟨x,hx,he⟩ := (b i).property
    unfold w
    change e x = _ at he
    rwa [←he,e.symm_apply_apply]
  · intro i k
    have h := orthonormal_iff_ite.mp b.orthonormal k i
    change inner ℝ (b k).val (b i).val = _ at h
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,eq_comm (a := k)] at h
    exact h
  · simpa only [W, LinearEquiv.finrank_map_eq] using hdim

theorem kernel_vec (U : Submodule ℝ (V → ℝ)) (δ : ℝ) (hd : 0 < δ)
    (T : Finset V) (h : δ * Fintype.card V + T.card < Module.finrank ℝ U) :
    ∃ x ∈ U, (∀ i ∈ T, x i = 0) ∧ (∑ j, x j ^ 2) = 1 ∧ ∃ i, δ < x i ^ 2 := by
  let f : U →ₗ[ℝ] (T → ℝ) := {
    toFun := fun x i ↦ x.val i
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let W := f.ker.map U.subtype
  have hr : Module.finrank ℝ f.range ≤ T.card := by
    simpa using f.range.finrank_le
  have hk : Module.finrank ℝ W = Module.finrank ℝ f.ker :=
    (Submodule.equivMapOfInjective U.subtype U.subtype_injective f.ker).finrank_eq.symm
  have hd' : δ * Fintype.card V < Module.finrank ℝ W := by
    rw [hk]
    have hr' : (Module.finrank ℝ f.range : ℝ) ≤ T.card := by exact_mod_cast hr
    rw [← f.finrank_range_add_finrank_ker, Nat.cast_add] at h
    linarith
  obtain ⟨x,⟨y,hy,hxy⟩,i,hi⟩ := leverage W δ hd hd'
  change y.val = x at hxy
  subst x
  have hpos : 0 < ∑ j, y.val j ^ 2 := by
    have hle := single_le_sum (s:=univ) (fun j _ ↦ sq_nonneg (y.val j)) (mem_univ i)
    exact lt_of_lt_of_le (lt_of_le_of_lt (by positivity) hi) hle
  let c := (Real.sqrt (∑ j, y.val j ^ 2))⁻¹
  have hc : c^2 = (∑ j, y.val j ^ 2)⁻¹ := by unfold c; rw [inv_pow, Real.sq_sqrt hpos.le]
  refine ⟨c • y.val,U.smul_mem _ y.property,?_,?_,i,?_⟩
  · intro k hk
    have hz : y.val k = 0 := congrFun (LinearMap.mem_ker.mp hy) ⟨k,hk⟩
    simp [hz]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ←mul_sum, hc, inv_mul_cancel₀ hpos.ne']
  · rw [Pi.smul_apply,smul_eq_mul,mul_pow,hc,inv_mul_eq_div]
    exact (lt_div_iff₀ hpos).mpr hi

end CDV
