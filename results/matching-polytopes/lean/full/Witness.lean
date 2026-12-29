import BPoly
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

namespace LS
open Finset
open scoped Pointwise
noncomputable section

abbrev Cell := Fin 104
abbrev Edge := Cell × Fin 5
abbrev Side := Cell × Bool

/- The disjoint sides are indexed by (i,false),(i,true), for (aᵢ,dᵢ)
on the left, (bᵢ,cᵢ) on the right. The fifth edge enters aᵢ from bᵢ₋₁. -/
def left (e : Edge) : Side := (e.1, ![false,false,true,true,false] e.2)
def right (e : Edge) : Side :=
  ![(e.1,false),(e.1,true),(e.1,false),(e.1,true),((finRotate _).symm e.1,false)] e.2

private lemma no_fixed (i : Cell) : (finRotate _).symm i ≠ i := by
  rw [Ne, Equiv.symm_apply_eq,finRotate_apply]
  exact fun h => (show (0 : Cell) ≠ 1 by decide)
    (add_left_cancel (show i + 0 = i + 1 by rwa [add_zero]))

/-- Distinct edges have distinct left-right endpoint pairs. -/
theorem simple : Function.Injective (fun e => (left e,right e)) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have he : i = j := congrArg (fun p : Side × Side => p.1.1) h
  subst j
  have hne := no_fixed i
  fin_cases k <;> fin_cases l <;>
    simp [left,right, -finRotate_apply, -finRotate_symm_apply,hne, Ne.symm hne] at h ⊢

def polytope := matchPoly left right
def Ehrhart (t : ℕ) : ℕ :=
  Nat.card {x : Edge → ℤ // (fun e => (x e : ℝ)) ∈ (t : ℝ) • polytope}

private lemma left_load (f : Edge → ℝ) (i : Cell) :
    load left f (i,false) = f (i,0)+f (i,1)+f (i,4) ∧
    load left f (i,true) = f (i,2)+f (i,3) := by
  simp [load,Fintype.sum_prod_type,Fin.sum_univ_five,left,sum_add_distrib]

private lemma right_load (f : Edge → ℝ) (i : Cell) :
    load right f (i,false) = f (i,0)+f (i,2)+f (finRotate _ i,4) ∧
    load right f (i,true) = f (i,1)+f (i,3) := by
  simp [load,Fintype.sum_prod_type,Fin.sum_univ_five,right,sum_add_distrib,
    Equiv.symm_apply_eq,-finRotate_apply, -finRotate_symm_apply]

def Feasible (t : ℕ) (f : Edge → ℤ) : Prop :=
  ∀ i : Cell, 0 ≤ f (i,0) ∧ 0 ≤ f (i,1) ∧ 0 ≤ f (i,2) ∧ 0 ≤ f (i,3) ∧
    0 ≤ f (i,4) ∧ f (i,4) ≤ ↑t ∧
    f (i,0) + f (i,1) + f (i,4) ≤ ↑t ∧
    f (i,0) + f (i,2) + f (finRotate _ i,4) ≤ ↑t ∧
    f (i,1) + f (i,3) ≤ ↑t ∧ f (i,2) + f (i,3) ≤ ↑t

theorem mem_iff (t : ℕ) (f : Edge → ℤ) :
    (fun e => (f e : ℝ)) ∈ (t : ℝ) • polytope ↔ Feasible t f := by
  unfold polytope
  rw [dilate_eq left right simple _ (Nat.cast_nonneg _)]
  let g (e : Edge) := (f e : ℝ)
  constructor
  · intro hf i
    have nn (e : Edge) : 0 ≤ f e := by exact_mod_cast (show (0 : ℝ) ≤ (f e : ℝ) from hf.1 e)
    have a := hf.2.1 (i,false)
    have d := hf.2.1 (i,true)
    have b := hf.2.2 (i,false)
    have c := hf.2.2 (i,true)
    rw [(left_load g i).1] at a
    rw [(left_load g i).2] at d
    rw [(right_load g i).1] at b
    rw [(right_load g i).2] at c
    unfold g at a b c d
    have a' : f (i,0) + f (i,1) + f (i,4) ≤ (t : ℤ) := by exact_mod_cast a
    exact ⟨nn _,nn _, nn _,nn _,nn _, by linarith [nn (i,0),nn (i,1)], a',
      by exact_mod_cast b, by exact_mod_cast c, by exact_mod_cast d⟩
  · intro h
    refine ⟨?_,?_,?_⟩
    · rintro ⟨i,k⟩
      obtain ⟨a,b,c,d,e,_⟩ := h i
      fin_cases k <;> simp <;> assumption
    · rintro ⟨i,_|_⟩
      · rw [(left_load g i).1]
        unfold g
        exact_mod_cast (h i).2.2.2.2.2.2.1
      · rw [(left_load g i).2]
        unfold g
        exact_mod_cast (h i).2.2.2.2.2.2.2.2.2
    · rintro ⟨i,_|_⟩
      · rw [(right_load g i).1]
        unfold g
        exact_mod_cast (h i).2.2.2.2.2.2.2.1
      · rw [(right_load g i).2]
        unfold g
        exact_mod_cast (h i).2.2.2.2.2.2.2.2.1

end
end LS
