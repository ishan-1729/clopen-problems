import Stream
import Packed
import Transfer
import Convolution

namespace LS
open Matrix
namespace Transfer

def rows (t : ℕ) : Matrix (Fin (t+1)) (Fin (t+1+3)) U :=
  Matrix.of fun i j => band zz t i.val j.val

def solutions (t : ℕ) : Matrix (Fin (t+1+3)) (Fin 3) U :=
  Matrix.of fun i j => decode (vec t j (i.val+3))

private theorem annihilate (t : ℕ) : rows t * solutions t = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine band_dot zz t i (fun l => decode (vec t j l)) (padding t j) ?_
  rw [next]
  exact decode_step t i.val (vec_good t j _) (vec_good t j _) (vec_good t j _)
    (vec_good t j _) (vec_good t j _) (vec_good t j _)

private theorem rows_eq (t : ℕ) :
    (rows t).submatrix id (Fin.castAdd 3) =
      (B t).map (Int.cast : ℤ → U) - zz • (LS.R t).map (Int.cast : ℤ → U) := by
  apply Matrix.ext
  intro i j
  exact band_eq zz t i.val j.val

private theorem determinant (t : ℕ) :
    ((B t).map (Int.cast : ℤ → U) - zz • (LS.R t).map (Int.cast : ℤ → U)).det =
      ((solutions t).submatrix (Fin.natAdd (t+1)) id).det := by
  rw [← rows_eq]
  exact det_transfer (rows t) (fun i => band_last zz t i.val)
    (fun i j h => band_out zz t i.val j.val h) (solutions t)
    (fun i j => initial t j i) (annihilate t)

private def output (t : ℕ) (k : Fin 3) : Triple :=
  (vec t k (t+4), vec t k (t+5), vec t k (t+6))

private theorem good_out (t : ℕ) (k : Fin 3) :
    goodD (output t k).1 ∧ goodD (output t k).2.1 ∧ goodD (output t k).2.2 :=
  ⟨vec_good t k _,vec_good t k _,vec_good t k _⟩

private theorem packed_eq (t : ℕ) :
    packed t = LS.det (output t 0) (output t 1) (output t 2) := by
  have c (k : Fin 3) :
      column t (input k 0) (input k 1) (input k 2) = output t k := column_eq t k
  rw [← c 0,← c 1,← c 2]
  rfl

theorem decoded (t : ℕ) :
    decode (packed t) =
      ((B t).map (Int.cast : ℤ → U) - zz • (LS.R t).map (Int.cast : ℤ → U)).det := by
  rw [packed_eq,decode_det (good_out t 0) (good_out t 1) (good_out t 2),determinant,
    ← Matrix.det_transpose ((solutions t).submatrix (Fin.natAdd (t+1)) id)]
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

end Transfer
end LS
