import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

namespace LS
open Matrix Equiv
namespace Transfer

variable {n : ℕ} {S : Type*} [CommRing S]

def first (n : ℕ) (i : Fin 3) : Fin (n+3) := ⟨i.val, by omega⟩
def tail (i : Fin n) : Fin (n+3) := ⟨i.val+3, by omega⟩

private def ρ (n : ℕ) : Perm (Fin (n+3)) := finRotate (n+3) ^ 3
private def shift (n : ℕ) : Fin n ⊕ Fin 3 ≃ Fin (n+3) :=
  finSumFinEquiv.trans (ρ n)

private theorem rot (i : Fin (n+3)) :
    (ρ n i).val = if i.val < n then i.val+3 else i.val-n := by
  have h (j : Fin (n+3)) :
      (finRotate (n+3) j).val = if j.val = n+2 then 0 else j.val+1 := by
    simp only [coe_finRotate, Fin.ext_iff, Fin.val_last]
  change (finRotate (n+3) (finRotate (n+3) (finRotate (n+3) i))).val = _
  simp only [h]
  split_ifs <;> try omega
  all_goals contradiction

private theorem sl (i : Fin n) : shift n (.inl i) = tail i := by
  apply Fin.ext
  change (ρ n (Fin.castAdd 3 i)).val = _
  rw [rot]
  exact ite_eq_left i.isLt

private theorem sr (i : Fin 3) : shift n (.inr i) = first n i := by
  apply Fin.ext
  change (ρ n (Fin.natAdd n i)).val = _
  rw [rot]
  simp [first]

private theorem sign_rot (n : ℕ) : ((Perm.sign (ρ n) : ℤ) : S) = (-1)^n := by
  rw [ρ, map_pow, sign_finRotate, show n+3-1=n+2 by omega]
  simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,Int.cast_pow,
    Int.cast_neg,Int.cast_one,pow_add,neg_one_sq,mul_one]
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private theorem det_shift (U : Matrix (Fin n ⊕ Fin 3) (Fin (n+3)) S) :
    (U.submatrix id (shift n)).det =
      (-1)^n * (U.submatrix id finSumFinEquiv).det := by
  let e : Fin n ⊕ Fin 3 ≃ Fin (n+3) := finSumFinEquiv
  let M := U.submatrix e.symm id
  have h1 : (M.submatrix id (ρ n)).submatrix e e = U.submatrix id (shift n) := by
    ext i j
    simp only [M,submatrix_apply,id_eq,e,Equiv.symm_apply_apply]
    rfl
  have h2 : M.submatrix e e = U.submatrix id finSumFinEquiv := by
    ext i j
    simp only [M,submatrix_apply,id_eq,e,Equiv.symm_apply_apply]
  rw [←h1,←h2,det_submatrix_equiv_self,det_submatrix_equiv_self,det_permute',sign_rot]

/-- A band with constant outer diagonal −1 admits a three-column determinant
recursion. Append three boundary rows. A cyclic column shift puts the outer
diagonal on the main diagonal. Its sign cancels the rotation sign exactly. -/
theorem det_transfer (P : Matrix (Fin n) (Fin (n+3)) S)
    (hp : ∀ i, P i (tail i) = -1)
    (hz : ∀ i j : Fin n, i < j → P i (tail j) = 0)
    (Y : Matrix (Fin (n+3)) (Fin 3) S)
    (hi : ∀ i j, Y (first n i) j = if i = j then 1 else 0)
    (hy : P * Y = 0) :
    (P.submatrix id (Fin.castAdd 3)).det = (Y.submatrix (Fin.natAdd n) id).det := by
  let Q : Matrix (Fin 3) (Fin (n+3)) S := (1 : Matrix (Fin (n+3)) (Fin (n+3)) S).submatrix (Fin.natAdd n) id
  let U : Matrix (Fin n ⊕ Fin 3) (Fin (n+3)) S := Matrix.of (Sum.elim P Q)
  have hU : U.submatrix id finSumFinEquiv = fromBlocks (P.submatrix id (Fin.castAdd 3))
      (P.submatrix id (Fin.natAdd n)) 0 1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · rfl
    · change (1 : Matrix (Fin (n+3)) (Fin (n+3)) S) (Fin.natAdd n i) (Fin.castAdd 3 j) = 0
      rw [one_apply, ite_eq_right]
      simp [Fin.ext_iff]; omega
    · change (1 : Matrix (Fin (n+3)) (Fin (n+3)) S) (Fin.natAdd n i) (Fin.natAdd n j) =
        (1 : Matrix (Fin 3) (Fin 3) S) i j
      simp [one_apply,Fin.ext_iff]
  let L := P.submatrix id tail
  let Z := Y.submatrix (Fin.natAdd n) id
  let W : Matrix (Fin n ⊕ Fin 3) (Fin n ⊕ Fin 3) S :=
    fromBlocks 1 (Y.submatrix tail id) 0 1
  have hW (j : Fin n ⊕ Fin 3) (k : Fin 3) : W j (.inr k) = Y (shift n j) k := by
    rcases j with j|j
    · rw [sl]; rfl
    · rw [sr,hi]
      exact one_apply
  have hmul : U.submatrix id (shift n) * W = fromBlocks L 0 (Q.submatrix id tail) Z := by
    ext i j
    rcases j with j|j
    · rw [Matrix.mul_apply,Fintype.sum_sum_type]
      simp [W,sl,one_apply]
      rcases i with i|i <;> rfl
    · rw [Matrix.mul_apply]
      simp only [hW,submatrix_apply,id_eq]
      rw [Equiv.sum_comp (shift n) (fun k => U i k * Y k j)]
      rcases i with i|i
      · exact congrArg (fun M => M i j) hy
      · change ∑ k, (1 : Matrix (Fin (n+3)) (Fin (n+3)) S) (Fin.natAdd n i) k * Y k j = Y (Fin.natAdd n i) j
        simp [one_apply]
  have hL : L.det = (-1)^n := by
    have htri : L.IsLowerTriangular := fun i j hij => hz i j hij
    rw [det_of_isLowerTriangular _ htri]
    simp [L,hp]
  have he := congrArg Matrix.det hmul
  have hw : W.det = 1 := by simp [W,det_fromBlocks_zero₂₁]
  rw [det_mul,hw,mul_one,det_shift,hU,det_fromBlocks_zero₂₁,det_one,mul_one,
    det_fromBlocks_zero₁₂,hL] at he
  exact ((isUnit_neg_one : IsUnit (-1 : S)).pow n).mul_left_cancel he

end Transfer
end LS
