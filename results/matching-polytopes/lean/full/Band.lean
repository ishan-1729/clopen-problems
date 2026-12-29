import BandKernel

namespace LS
open Finset Matrix

namespace Band
abbrev Mat (t : ℕ) := Matrix (Fin (t+1)) (Fin (t+1)) ℤ

def stepMat (t : ℕ) : Mat t :=
  1 - Matrix.of fun i j => if i.val = j.val + 1 then (1:ℤ) else 0

def cut (t : ℕ) (g : Grid) : Mat t := Matrix.of fun i j => g i.val j.val

def rowD (g : Grid) : Grid
  | 0, j => g 0 j
  | i+1, j => g (i+1) j - g i j

theorem step_mul (t : ℕ) (g : Grid) : stepMat t * cut t g = cut t (rowD g) := by
  rw [stepMat,sub_mul,one_mul]
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply]
  cases i using Fin.cases with
  | zero => simp [cut,rowD]
  | succ i =>
    rw [sum_eq_single i.castSucc]
    · simp [cut,rowD]
    · intro k _ hk
      have h : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [h]
    · simp

theorem diff_mul (t : ℕ) (g : Grid) : stepMat t * cut t g * (stepMat t)ᵀ =
    cut t (diff g) := by
  rw [step_mul, ←transpose_transpose (cut t (rowD g)), ←transpose_mul]
  change (stepMat t * cut t (fun i j => rowD g j i))ᵀ = _
  rw [step_mul]
  ext i j
  simp only [cut,transpose_apply,of_apply]
  cases i.val <;> cases j.val <;> simp only [rowD,diff]; ring

theorem step_det (t : ℕ) : (stepMat t).det = 1 := by
  have hl : (stepMat t).IsLowerTriangular := by
    intro i j h
    change i < j at h
    have hn : i.val ≠ j.val + 1 := by omega
    simp [stepMat, one_apply, hn, ne_of_lt h]
  rw [det_of_isLowerTriangular _ hl]
  simp [stepMat,one_apply]

end Band
open Band

def Delta (t : ℕ) : Mat t := stepMat t ^ 3

theorem delta_det (t : ℕ) : (Delta t).det = (1:ℤ) := by
  rw [Delta,det_pow,step_det,one_pow]

private theorem triple_diff (t : ℕ) (g : Grid) :
    Delta t * cut t g * (Delta t)ᵀ = cut t (diff (diff (diff g))) := by
  rw [Delta,pow_succ',pow_two,transpose_mul,transpose_mul]
  repeat rw [← diff_mul]
  simp only [Matrix.mul_assoc]

theorem B_eq (t : ℕ) : Delta t * (Delta t)ᵀ = B t := by
  have hk : cut t Band.kronecker = 1 := by
    ext i j
    simp [cut,Band.kronecker,one_apply,Fin.val_inj]
  have hh := triple_diff t Band.kronecker
  rw [hk,Matrix.mul_one] at hh
  rw [hh]
  ext i j
  exact third_one i.val j.val

theorem R_eq (t : ℕ) : Delta t * (K t).map (Nat.cast : ℕ → ℤ) * (Delta t)ᵀ = R t := by
  have hk : (K t).map (Nat.cast : ℕ → ℤ) = cut t (ints t) := by
    ext i j
    exact cast_kernel (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  rw [hk,triple_diff]
  ext i j
  exact third t i.val j.val

end LS
