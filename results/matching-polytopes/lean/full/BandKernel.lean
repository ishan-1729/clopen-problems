import Pencil
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

namespace LS
open Finset Matrix

namespace Band

abbrev Grid := ℕ → ℕ → ℤ

/-- One simultaneous backward row and column difference, with zero padding. -/
def diff (g : Grid) : Grid
  | 0, 0 => g 0 0
  | i+1, 0 => g (i+1) 0 - g i 0
  | 0, j+1 => g 0 (j+1) - g 0 j
  | i+1, j+1 => g (i+1) (j+1) - g i (j+1) - g (i+1) j + g i j

def down (g : Grid) : Grid
  | i+1, j+1 => g i j
  | _, _ => 0

theorem diff_rec {f g : Grid} (h : ∀ i j, f i j = down f i j + g i j) (i j : ℕ) :
    diff f i j = down (diff f) i j + diff g i j := by
  rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
    simp only [diff, h] <;> simp only [down,diff] <;> ring

def weight (t i j : ℕ) : ℤ := t + 1 - (max i j : ℕ)
def rectangle (t i j : ℕ) : ℤ :=
  ∑ x ∈ range (i+1), ∑ z ∈ range (j+1), weight t x z
def ints (t i j : ℕ) : ℤ :=
  ∑ p ∈ range (min i j + 1), rectangle t (i-p) (j-p)

theorem cast_kernel {t i j : ℕ} (hi : i ≤ t) (hj : j ≤ t) :
    (kernel t i j : ℤ) = ints t i j := by
  unfold kernel ints rectangle
  simp only [Nat.cast_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun x hx => sum_congr rfl fun z hz => ?_
  simp only [mem_range] at hx hz
  have h : max x z ≤ t+1 := by omega
  rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
  rfl

theorem ints_rec (t i j : ℕ) : ints t i j = down (ints t) i j + rectangle t i j := by
  cases i <;> cases j <;> simp [down, ints, Nat.succ_min_succ, sum_range_succ']

theorem rectangle_diff (t : ℕ) : diff (rectangle t) = weight t := by
  funext i j
  cases i <;> cases j <;> simp [diff, rectangle, sum_range_succ, sum_add_distrib]; ring

theorem weight_diff (t : ℕ) (i j : ℕ) :
    diff (weight t) (i+1) (j+1) = if i = j then 1 else 0 := by
  simp only [diff,weight]
  split <;> omega

theorem second (t i j : ℕ) :
    diff (diff (ints t)) i j = (if i = j then (t:ℤ) + i + 2 else 0) - 1 := by
  have h := diff_rec (diff_rec (ints_rec t))
  rw [rectangle_diff] at h
  induction i generalizing j with
  | zero =>
    cases j <;> rw [h] <;> simp [down,diff,weight]; ring
  | succ i ih =>
    cases j with
    | zero => rw [h]; simp [down,diff,weight]
    | succ j =>
      rw [h,down,ih,weight_diff]
      simp only [Nat.succ.injEq, Nat.cast_add, Nat.cast_one]
      split <;> ring


theorem third (t i j : ℕ) :
    diff (diff (diff (ints t))) i j = rval t i j := by
  cases i <;> cases j <;>
    rw [diff] <;> simp only [second, rval, rm] <;> split_ifs <;> first | contradiction | omega

def kronecker (i j : ℕ) : ℤ := if i = j then 1 else 0
set_option maxHeartbeats 1200000 in
theorem third_one (i j : ℕ) :
    diff (diff (diff kronecker)) i j = bval i j := by
  rcases i with _|(_|(_|i)) <;> rcases j with _|(_|(_|j)) <;>
    simp [diff,kronecker,bval,mid,nxt,outer] <;> split_ifs <;> omega

end Band
end LS
