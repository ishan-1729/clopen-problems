import Scale

namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
  {m h b : ℕ} {p : V → Fin m} {r : V → V} {ε η : ℝ}
set_option linter.unusedSectionVars false

theorem localPD.weaken (hp : localPD M p h) {k : ℕ} (hk : k ≤ h) : localPD M p k :=
  fun S hS => hp S (hS.trans hk)

theorem Normal.weaken (hn : Normal M r b ε) (he : 0 < ε) (hle : ε ≤ η) :
    Normal M r b η := by
  refine ⟨hn.idemp,hn.cap,hn.rows,?_⟩
  intro x i
  have hx := hn.osc x i
  have hnon := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hx)
    (show 0 < ε^2 by positivity)
  exact hx.trans (mul_le_mul_of_nonneg_right (by gcongr) hnon)

private theorem scaled_form (s x : V → ℝ) :
    dotProduct x ((scaled M s).mulVec x) =
      dotProduct (fun i => s i * x i) (M.mulVec fun i => s i * x i) := by
  simp only [dotProduct,mulVec,mul_sum,scaled_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem scaled_ker (s : V → ℝ) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker (scaled M s).mulVecLin) := by
  have he : scaled M s = diagonal s * M * diagonal s := by
    ext i j
    rw [scaled_apply,mul_diagonal,diagonal_mul]
  have hle : (scaled M s).rank ≤ M.rank := by
    rw [he]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  unfold Matrix.rank at hle
  have h1 := M.mulVecLin.finrank_range_add_finrank_ker
  have h2 := (scaled M s).mulVecLin.finrank_range_add_finrank_ker
  omega

theorem scaled_keep (hs : sign M) (hi : index M) (hp : localPD M p h)
    {s : V → ℝ} (hpos : ∀ i, 0 < s i) :
    sign (scaled M s) ∧ index (scaled M s) ∧ localPD (scaled M s) p h := by
  refine ⟨⟨IsSymm.ext ?_,?_⟩,?_,?_⟩
  · intro i j
    simp only [scaled_apply]
    rw [hs.1.apply i j]; ring
  · intro i j hij
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hpos i).le (hs.2 i j hij)) (hpos j).le
  · obtain ⟨c,hc⟩ := hi
    refine ⟨fun i => c i * s i,fun x hx => ?_⟩
    rw [scaled_form]
    exact hc _ (by simpa only [dotProduct,mul_assoc] using hx)
  · intro S hS x hx hne
    rw [scaled_form]
    refine hp S hS _ (fun i h => by simp [hx i h]) ?_
    intro he
    apply hne
    funext i
    exact (mul_eq_zero.mp (show s i * x i = 0 from congrFun he i)).resolve_left (hpos i).ne'

theorem scaled_start (hp : localPD M p h) (hh : 1 ≤ h) (η : ℝ) :
    ∃ s : V → ℝ, (∀ i, 0 < s i) ∧ Normal (scaled M s) id 1 η := by
  have hdiag (i : V) : 0 < M i i := by
    have hs : PDOn M {i} := pdon_small hp (by simpa using hh)
    have h := hs (fun j => if i = j then 1 else 0)
      (fun j hj => by simp [Ne.symm (show j ≠ i by simpa using hj)])
      (fun he => by simpa using congrFun he i)
    simpa [dotProduct,mulVec,ite_mul,mul_ite] using h
  let s (i : V) := (Real.sqrt (M i i))⁻¹
  have hi (i : V) : 0 < s i := inv_pos.mpr (Real.sqrt_pos.2 (hdiag i))
  have hf (i : V) : fiber (id : V → V) i = {i} := by ext j; simp
  refine ⟨s,hi,fun _ => rfl,fun i => by simp [hf],?_,?_⟩
  · intro i
    simp only [id_eq,hf,sum_singleton,scaled_apply,ite_true,s]
    have hr := Real.sqrt_pos.2 (hdiag i)
    field_simp
    nlinarith [Real.sq_sqrt (hdiag i).le]
  · intro x i
    simp [hf,lap]

end CDV
