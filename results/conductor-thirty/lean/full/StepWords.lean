import Move30
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Relations on steps and ordered words. -/
namespace C30.Root
noncomputable section
open Finset

def weight {n : ℕ} (g : Fin n → Move) : Eight :=
  fun k => ∑ a, digit (code (g a)).val k

theorem weight_zero {n : ℕ} (g : Fin n → Move) :
    (∑ a, step (g a)) = 0 ↔ ∀ k, weight g k = 0 := by
  constructor
  · intro hz i
    have he (j : Fin 8) : (∑ a, entry (step (g a)) j) = 0 := by
      have h := congrArg (fun x => entry x j) hz
      simpa only [entry,Finset.sum_apply,Pi.zero_apply] using h
    have hc : 15 * weight g i = 0 := by
      unfold weight
      simp only [mul_sum, ← back_basis]
      rw [sum_comm]
      simp only [← mul_sum, he, mul_zero, sum_const_zero]
    exact (mul_eq_zero.mp hc).resolve_left (by decide)
  · intro hw
    funext i j
    simp only [Finset.sum_apply, Pi.zero_apply, fun a => step_basis (g a) i j]
    rw [sum_comm]
    exact sum_eq_zero fun k _ => by rw [← sum_mul]; exact mul_eq_zero_of_left (hw k) _

theorem walk_words (n : ℕ) (u : UExp) :
    walk n u = ∑ g : Fin n → Move, if u + (∑ i, step (g i)) = 0 then 1 else 0 := by
  induction n generalizing u with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk]
    simp only [ih]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (n := n) (fun _ => Move)) _ _ ?_
    rintro ⟨a,g⟩
    simp [Fin.consEquiv, Fin.sum_univ_succ, add_assoc]

end
end C30.Root
