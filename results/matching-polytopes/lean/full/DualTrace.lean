import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Ring.GeomSum

namespace LS
open Matrix Finset TrivSqZeroExt
open scoped DualNumber
variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]

private theorem perturb {T : Type*} [CommRing T] (f : S →+* T)
    (A G : Matrix ι ι S) (hG : G * (1 - A) = A) (e : T) (he : e^2 = 0) :
    (1 - (1 + e) • f.mapMatrix A).det = (1 + f G.trace * (-e)) * f (1-A).det := by
  have h : 1 - (1 + e) • f.mapMatrix A =
      (1 + (-e) • f.mapMatrix G) * f.mapMatrix (1 - A) := by
    rw [add_mul,one_mul,Matrix.smul_mul,← map_mul,hG,map_sub,map_one]
    simp only [add_smul,one_smul,neg_smul,sub_eq_add_neg,add_assoc,neg_add]
  have ht : (f.mapMatrix G).trace = f G.trace := (AddMonoidHom.map_trace f G).symm
  rw [h,det_mul,← RingHom.map_det,det_one_add_smul,ht,neg_sq,he,mul_zero,add_zero]

/-- Differentiate the determinant in the radial direction by evaluating
at a dual number. No division in the coefficient ring is required. -/
theorem dual_trace (A : Matrix ι ι S) (d : ℕ) (ha : A ^ (d+1) = 0) :
    let f : S →+* DualNumber S := inlHom S S
    let z := (1 + ε : DualNumber S)
    let M := (1 - z • f.mapMatrix A).det
    (-M.snd) = M.fst * ((∑ i ∈ range (d+1), A ^ i) - 1).trace := by
  intro f z M
  let G := (∑ i ∈ range (d+1), A ^ i) - 1
  have hG : G * (1 - A) = A := by
    unfold G; rw [sub_mul, geom_sum_mul_neg, ha, one_mul]
    simp
  have hM : M = (1 + f G.trace * (-ε : DualNumber S)) * f (1-A).det :=
    perturb f A G hG ε DualNumber.eps_pow_two
  rw [hM]
  change -snd ((1 + inl G.trace * (-ε : DualNumber S)) * inl (1 - A).det) =
    fst ((1 + inl G.trace * (-ε : DualNumber S)) * inl (1 - A).det) * G.trace
  simp [mul_comm]

theorem scaled_trace (A : Matrix ι ι ℕ) (d : ℕ) (x : S) (hx : x ^ (d+1) = 0) :
    let y : DualNumber S := ⟨x,x⟩
    let M := (1 - y • A.map (Nat.cast : ℕ → DualNumber S)).det
    (-M.snd) = M.fst * ∑ i ∈ range (d+1), if i = 0 then 0 else x ^ i * ((A ^ i).trace : S) := by
  intro y M
  let N := x • (Nat.castRingHom S).mapMatrix A
  have hn : N ^ (d+1) = 0 := by unfold N; rw [smul_pow,hx,zero_smul]
  have hy : y = (1+ε : DualNumber S) * inl x := by
    apply TrivSqZeroExt.ext <;> simp [y]
  have he : y • A.map (Nat.cast : ℕ → DualNumber S) =
      (1+ε : DualNumber S) • (inlHom S S).mapMatrix N := by
    rw [hy,mul_smul]
    congr 1
    apply Matrix.ext; intro i j
    change inl x * (A i j : DualNumber S) = (inlHom S S) (x * (A i j : S))
    rw [map_mul,map_natCast]
    rfl
  have ht : ((∑ i ∈ range (d+1), N ^ i) - 1).trace =
      ∑ i ∈ range (d+1), if i = 0 then 0 else x ^ i * ((A ^ i).trace : S) := by
    rw [trace_sub,trace_sum,sum_range_succ',sum_range_succ']
    simp only [pow_zero, Nat.succ_ne_zero, ↓reduceIte, add_zero, add_sub_cancel_right]
    apply sum_congr rfl
    intro i _
    unfold N; rw [smul_pow,trace_smul,← map_pow]
    exact congrArg (x ^ (i+1) * ·) (AddMonoidHom.map_trace (Nat.castRingHom S) (A^(i+1))).symm
  unfold M
  rw [he,←ht]
  exact dual_trace N d hn

end LS
