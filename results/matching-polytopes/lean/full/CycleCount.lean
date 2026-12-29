import Kernel
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin

namespace LS
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

private def weight (M : Matrix V V ℕ) (a b : V) {n : ℕ} (f : Fin n → V) :=
  ∏ i : Fin (n+1), M (@Fin.cons n (fun _ => V) a f i) (@Fin.snoc n (fun _ => V) f b i)

private theorem path_sum (M : Matrix V V ℕ) (a b : V) (n : ℕ) :
    (∑ f : Fin n → V, weight M a b f) = (M ^ (n+1)) a b := by
  induction n generalizing a with
  | zero => simp [weight, Fin.snoc]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => V)),
      Fintype.sum_prod_type, pow_succ', Matrix.mul_apply]
    refine sum_congr rfl fun u _ => ?_
    rw [← ih, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    change weight M a b (@Fin.cons n (fun _ => V) u f) = _
    unfold weight
    rw [Fin.prod_univ_succ,←Fin.cons_snoc_eq_snoc_cons]
    simp

theorem cycle_sum (M : Matrix V V ℕ) (n : ℕ) :
    (∑ f : Fin (n+1) → V, ∏ i, M (f i) (f (finRotate _ i))) = (M ^ (n+1)).trace := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => V)),
    Fintype.sum_prod_type,Matrix.trace]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply,←path_sum]
  refine sum_congr rfl fun f _ => ?_
  unfold weight
  rw [Fin.snoc_eq_cons_rotate]
  rfl

abbrev Block (t u v : ℕ) :=
  Σ p : Fin (min u v + 1), Σ x : Fin (u-p.val+1), Σ z : Fin (v-p.val+1),
    Fin (t+1-max x.val z.val)

theorem block_card (t u v : ℕ) : Nat.card (Block t u v) = kernel t u v := by
  simp [Block, kernel, Nat.card_eq_fintype_card,Fintype.card_sigma,←Fin.sum_univ_eq_sum_range]

abbrev Chains (t : ℕ) :=
  Σ f : Fin 104 → Fin (t+1), ∀ i : Fin 104, Block t (f i) (f (finRotate _ i))

theorem chains_card (t : ℕ) : Nat.card (Chains t) = (K t ^ 104).trace := by
  unfold Chains
  rw [Nat.card_sigma,←cycle_sum (K t) 103]
  refine sum_congr rfl fun f _ => ?_
  rw [Nat.card_pi]
  exact prod_congr rfl fun i _ => block_card _ _ _

end LS
