import Pencil
import Mathlib.Tactic.Ring

namespace LS
open Matrix Finset
namespace Transfer
variable {S : Type*} [CommRing S]

def band (z : S) (t i j : ℕ) : S :=
  (if i = j+3 then -1 else 0) +
  (if i+1 = j+3 then (outer (i-2) : S) else 0) +
  (if i+2 = j+3 then -(nxt (i-1) : S) + z * (↑(i+t+1 : ℕ) : S) else 0) +
  (if i+3 = j+3 then (mid i : S) - z * (rm t i : S) else 0) +
  (if i+4 = j+3 then -(nxt i : S) + z * (↑(i+t+2 : ℕ) : S) else 0) +
  (if i+5 = j+3 then (outer i : S) else 0) +
  (if i+6 = j+3 then -1 else 0)

theorem band_eq (z : S) (t i j : ℕ) :
    band z t i j = (bval i j : S) - z * (rval t i j : S) := by
  rcases (show i = j+3 ∨ i = j+2 ∨ i = j+1 ∨ i = j ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 ∨
      i > j+3 ∨ j > i+3 by omega) with h|h|h|h|h|h|h|h|h
  all_goals
    simp (disch := omega) only [band,bval,rval,ite_eq_left,ite_eq_right]
  all_goals
    try subst i
    try subst j
    simp <;> ring

theorem band_last (z : S) (t i : ℕ) : band z t i (i+3) = -1 := by
  simp (disch := omega) only [band,ite_eq_right]
  simp

theorem band_out (z : S) (t i j : ℕ) (h : i < j) : band z t i (j+3) = 0 := by
  simp (disch := omega) only [band,ite_eq_right]
  simp

private theorem pick {n l : ℕ} (hl : l < n+3) (c : S) (u : ℕ → S)
    (hu : ∀ i < 3, u i = 0) :
    ∑ j : Fin n, (if l = j.val+3 then c else 0) * u (j.val+3) = c * u l := by
  by_cases h : l < 3
  · rw [hu l h,mul_zero]
    exact Finset.sum_eq_zero (fun j _ => by rw [ite_eq_right (by omega),zero_mul])
  let k : Fin n := ⟨l-3,by omega⟩
  have hk : k.val+3 = l := Nat.sub_add_cancel (by omega)
  rw [Finset.sum_eq_single k]
  · rw [hk,ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right (by omega),zero_mul]
  · simp

theorem band_dot {n : ℕ} (z : S) (t : ℕ) (i : Fin n) (u : ℕ → S)
    (hu : ∀ j < 3, u j = 0)
    (hr : u (i.val+6) =
       -u i.val + (outer (i.val-2) : S) * u (i.val+1) +
        (-(nxt (i.val-1) : S) + z * (↑(i.val+t+1 : ℕ) : S)) * u (i.val+2) +
        ((mid i.val : S) - z * (rm t i.val : S)) * u (i.val+3) +
        (-(nxt i.val : S) + z * (↑(i.val+t+2 : ℕ) : S)) * u (i.val+4) +
        (outer i.val : S) * u (i.val+5)) :
    ∑ j : Fin (n+3), band z t i.val j.val * u (j.val+3) = 0 := by
  simp only [band,add_mul,Finset.sum_add_distrib]
  have h (l : ℕ) (hl : l < (n+3)+3) (c : S) := pick hl c u hu
  rw [h i.val (by omega),h (i.val+1) (by omega),h (i.val+2) (by omega),
    h (i.val+3) (by omega),h (i.val+4) (by omega),h (i.val+5) (by omega),
    h (i.val+6) (by omega),hr]
  ring

end Transfer
end LS
