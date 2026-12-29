import Kernel
import Core
import Mathlib.Tactic.GCongr

namespace LS
open Finset

private theorem sum_le {n b c : ℕ} {f : ℕ → ℕ} (hb : n ≤ b) (h : ∀ i, f i ≤ c) :
    ∑ i ∈ range n, f i ≤ b * c :=
  calc
    _ ≤ ∑ _i ∈ range n, c := Finset.sum_le_sum (fun i _ => h i)
    _ ≤ _ := by simp; exact Nat.mul_le_mul_right c hb

theorem kernel_le (t : ℕ) (i j : Fin (t+1)) : K t i j ≤ (t+1)^4 := by
  change kernel t i.val j.val ≤ _
  have he : (t+1)^4 = (t+1)*((t+1)*((t+1)*(t+1))) := by
    simp only [pow_succ',pow_zero,mul_one]
  rw [he]
  unfold kernel
  refine sum_le (by omega) (fun p => sum_le (by omega) (fun x => sum_le (by omega) ?_))
  exact fun z => Nat.sub_le _ _

private theorem entry_pow (t n : ℕ) (i j : Fin (t+1)) :
    (K t ^ (n+1)) i j ≤ (t+1)^(5*n+4) := by
  induction n generalizing j with
  | zero => simpa using kernel_le t i j
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc
      _ ≤ ∑ _k : Fin (t+1), (t+1)^(5*n+4)*(t+1)^4 :=
        Finset.sum_le_sum (fun k _ => Nat.mul_le_mul (ih k) (kernel_le _ _ _))
      _ = _ := by
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,←pow_add,←pow_succ']
        congr 1

theorem trace_growth (t n : ℕ) :
    (K t ^ (n+1)).trace ≤ (t+1)^(5*(n+1)) := by
  calc
    _ ≤ ∑ _i : Fin (t+1), (t+1)^(5*n+4) := Finset.sum_le_sum (fun i _ => entry_pow t n i i)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,←pow_succ']
      congr 1

set_option exponentiation.threshold 530 in
theorem trace_bound (t j : ℕ) (ht : t ≤ 520) (hj : j ≤ 104) :
    (K t ^ j).trace < base := by
  change _ < 1 <<< 5000
  have hl : 521^520 < (1:ℕ) <<< 5000 := by decide +kernel
  apply lt_of_le_of_lt _ hl
  cases j with
  | zero =>
    simp only [pow_zero, Matrix.trace_one, Fintype.card_fin,Nat.cast_id]
    exact le_trans (show t+1 ≤ 521 by omega) (by decide +kernel)
  | succ n =>
    refine (trace_growth t n).trans ?_
    exact (Nat.pow_le_pow_left (by omega : t+1 ≤ 521) _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 521) (by omega))
end LS
