import Band
import DualTrace

namespace LS
open Matrix Finset

theorem pencil_det (t : ℕ) {S : Type*} [CommRing S] (y : S) :
    ((B t).map (Int.cast : ℤ → S) - y • (R t).map (Int.cast : ℤ → S)).det =
      (1 - y • (K t).map (Nat.cast : ℕ → S)).det := by
  let f := Int.castRingHom S
  let D := f.mapMatrix (Delta t)
  have hd : D.det = 1 := by rw [show D = f.mapMatrix (Delta t) from rfl,←f.map_det,delta_det,map_one]
  have hk : f.mapMatrix ((K t).map (Nat.cast : ℕ → ℤ)) = (K t).map (Nat.cast : ℕ → S) := by
    apply Matrix.ext; intro i j
    exact Int.cast_natCast _
  have hc : f.mapMatrix (B t) - y • f.mapMatrix (R t) =
      D * (1 - y • (K t).map (Nat.cast : ℕ → S)) * Dᵀ := by
    rw [←B_eq,←R_eq,map_mul,map_mul,map_mul,hk,mul_sub,Matrix.mul_one,Matrix.mul_smul,sub_mul,
      Matrix.smul_mul]
    rfl
  change (f.mapMatrix (B t) - y • f.mapMatrix (R t)).det = _
  rw [hc,det_mul,det_mul,det_transpose,hd,one_mul,mul_one]

/-- The dual evaluation of the narrow pencil gives the generating polynomial
of traces after multiplication by its constant component. -/
theorem resolvent (t d : ℕ) {S : Type*} [CommRing S] (x : S) (hx : x ^ (d+1) = 0) :
    let y : DualNumber S := ⟨x,x⟩
    let M := ((B t).map (Int.cast : ℤ → DualNumber S) -
      y • (R t).map (Int.cast : ℤ → DualNumber S)).det
    (-M.snd) = M.fst * ∑ i ∈ range (d+1), if i = 0 then 0 else x ^ i * (((K t)^i).trace : S) := by
  intro y M
  unfold M
  rw [pencil_det]
  exact scaled_trace (K t) d x hx

end LS
