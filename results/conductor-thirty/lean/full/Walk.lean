import Core30
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace C30
noncomputable section
open Finset PowerSeries

abbrev UExp := Fin 3 → Fin 5 → ℤ
abbrev Move := Bool × Fin 3 × Fin 5
abbrev PS := PowerSeries ℚ

def signed (b : Bool) : ℤ := if b then -1 else 1

/-- The centered tensor coordinates of the thirty allowed steps. -/
def step (m : Move) : UExp := fun i j ↦
  signed m.1 * (if i = m.2.1 then 2 else -1) * (if j = m.2.2 then 4 else -1)

/-- Number of walks of length n from u to zero. -/
def walk : ℕ → UExp → ℕ
  | 0, u => if u = 0 then 1 else 0
  | n+1, u => ∑ m : Move, walk n (u + step m)

def period : PS := PowerSeries.mk fun n ↦ (walk n 0 : ℚ)
def expWalk (u : UExp) : PS := PowerSeries.mk fun n ↦ (walk n u : ℚ) / n.factorial

theorem expWalk_deriv (u : UExp) :
    derivative (expWalk u) = ∑ m : Move, expWalk (u + step m) := by
  ext n
  rw [coeff_derivative, map_sum]
  simp only [expWalk, coeff_mk, walk, Nat.cast_sum, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, div_eq_mul_inv, ← sum_mul]
  have hn : (n : ℚ)+1 ≠ 0 := by positivity
  field_simp

def act (r : Equiv.Perm (Fin 3)) (c : Equiv.Perm (Fin 5)) (b : Bool) (u : UExp) :
    UExp := fun i j ↦ signed b * u (r i) (c j)

private def mv (r : Equiv.Perm (Fin 3)) (c : Equiv.Perm (Fin 5)) (b : Bool) :
    Equiv.Perm Move where
  toFun m := (xor b m.1, r.symm m.2.1, c.symm m.2.2)
  invFun m := (xor b m.1, r m.2.1, c m.2.2)
  left_inv := by rintro ⟨s,i,j⟩; cases s <;> cases b <;> simp
  right_inv := by rintro ⟨s,i,j⟩; cases s <;> cases b <;> simp

private theorem act_step (r : Equiv.Perm (Fin 3)) (c : Equiv.Perm (Fin 5)) (b : Bool)
    (u : UExp) (m : Move) :
    act r c b (u + step m) = act r c b u + step (mv r c b m) := by
  funext i j
  simp only [act,step,mv,Equiv.coe_fn_mk,Pi.add_apply,mul_add,
    Equiv.eq_symm_apply,show ∀ a d, signed (xor a d) = signed a * signed d
      from fun a d ↦ by cases a <;> cases d <;> decide]
  ring

theorem expWalk_act (r : Equiv.Perm (Fin 3)) (c : Equiv.Perm (Fin 5))
    (b : Bool) (u : UExp) : expWalk u = expWalk (act r c b u) := by
  have hall (n : ℕ) (v : UExp) : walk n v = walk n (act r c b v) := by
    induction n generalizing v with
    | zero =>
      have hv : act r c b v = 0 ↔ v = 0 := by
        refine ⟨fun h ↦ ?_,fun h ↦ by simp [h,act,funext_iff]⟩
        funext i j
        have hh := congrFun (congrFun h (r.symm i)) (c.symm j)
        cases b <;> simpa [act,signed] using hh
      simp only [walk,hv]
    | succ n ih =>
      rw [walk,walk]
      refine Fintype.sum_equiv (mv r c b) _ _ fun m ↦ ?_
      rw [←act_step,ih]
  ext n
  simp only [expWalk,coeff_mk,hall n u]

def residue (h : UExp →+ ℤ) (u : UExp) : PS :=
  C (h u : ℚ) * expWalk u + X * ∑ m : Move, C (h (step m) : ℚ) * expWalk (u + step m)

private theorem residue_deriv (h : UExp →+ ℤ) (u : UExp) :
    derivative (residue h u) = ∑ m : Move, residue h (u + step m) := by
  simp only [residue,map_add,Derivation.leibniz,smul_eq_mul,derivative_C,derivative_X,
    expWalk_deriv,mul_zero,mul_one,add_zero,map_sum,Int.cast_add,
    map_add,add_mul,sum_add_distrib,←mul_sum]
  have hh : (∑ x : Move, C (h (step x) : ℚ) * ∑ y : Move, expWalk (u+step x+step y)) =
      ∑ x : Move, ∑ y : Move, C (h (step y) : ℚ) * expWalk (u+step x+step y) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [add_right_comm u]
  rw [hh]
  ring

theorem residue_zero (h : UExp →+ ℤ) (u : UExp) : residue h u = 0 := by
  have hall (n : ℕ) (v : UExp) : coeff n (residue h v) = 0 := by
    induction n generalizing v with
    | zero =>
      by_cases hv : v = 0 <;> simp [residue,expWalk,walk,hv]
    | succ n ih =>
      have he := congrArg (coeff n) (residue_deriv h v)
      rw [coeff_derivative,map_sum,sum_eq_zero (fun m _ ↦ ih _)] at he
      exact (mul_eq_zero.mp he).resolve_right (by positivity)
  exact PowerSeries.ext fun n ↦ by rw [hall,map_zero]

end
end C30
