import Basic
namespace CDV
open Finset Matrix Module
variable {V : Type} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

noncomputable def null (M : Matrix V V ℝ) := finrank ℝ (LinearMap.ker M.mulVecLin)

lemma rank_null (M : Matrix V V ℝ) : M.rank + null M = Fintype.card V := by
  simpa [null,Matrix.rank] using M.mulVecLin.finrank_range_add_finrank_ker

def lift0 (U : Finset V) (x : U → ℝ) (i : V) : ℝ :=
  if hi : i ∈ U then x ⟨i,hi⟩ else 0

lemma lift_dot (U : Finset V) (x : U → ℝ) (y : V → ℝ) :
    y ⬝ᵥ lift0 U x = (fun i : U => y i) ⬝ᵥ x := by
  unfold dotProduct
  rw [← sum_subset (subset_univ U) (f := fun i => y i * lift0 U x i)
    (fun i _ hi => by simp [lift0,hi]),sum_subtype U (p:=fun i => i ∈ U) (fun _ => Iff.rfl)]
  exact sum_congr rfl (fun i _ => by simp [lift0])

lemma lift_form (M : Matrix V V ℝ) (U : Finset V) (x : U → ℝ) :
    lift0 U x ⬝ᵥ (M *ᵥ lift0 U x) = x ⬝ᵥ (M.submatrix (↑) (↑) *ᵥ x) := by
  rw [dotProduct_comm,lift_dot,dotProduct_comm]
  congr 1
  ext i
  exact lift_dot U x (M i)

lemma lifted_index {M : Matrix V V ℝ} (hi : index M) (U : Finset V) :
    index (M.submatrix (fun i : U => i.val) (fun i : U => i.val)) := by
  obtain ⟨c,hc⟩ := hi
  exact ⟨fun i => c i,fun x hx => by rw [←lift_form]; exact hc _ ((lift_dot _ _ _).trans hx)⟩

lemma lifted_sign {M : Matrix V V ℝ} (hs : sign M) (U : Finset V) :
    sign (M.submatrix (fun i : U => i.val) (fun i : U => i.val)) :=
  ⟨hs.1.submatrix _,fun _ _ hij => hs.2 _ _ (fun he => hij (Subtype.ext he))⟩

lemma null_le_cut (M : Matrix V V ℝ) (U : Finset V) :
    null M ≤ null (M.submatrix (fun i : U => i.val) (fun i : U => i.val)) + Uᶜ.card := by
  let e := fun i : U => i.val
  have h := M.rank_submatrix_le e e
  have h' := rank_null (M.submatrix e e)
  rw [Fintype.card_coe] at h'
  have h0 := rank_null M
  change null M ≤ null (M.submatrix e e) + Uᶜ.card
  rw [card_compl]
  omega
end CDV
