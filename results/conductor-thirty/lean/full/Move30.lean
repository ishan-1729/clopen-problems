import Walk

/-! Integer coordinates of the thirty moves in the power basis of Φ₃₀. -/
namespace C30
namespace Root
open Finset
abbrev Eight := Fin 8 → ℤ

def code (m : Move) : Fin 30 :=
  ⟨((if m.1 then 15 else 0) + 10*m.2.1.val + 6*m.2.2.val) % 30, Nat.mod_lt _ (by decide)⟩

def move (a : Fin 30) : Move :=
  (decide (a.val % 2 = 1),⟨a.val % 3,Nat.mod_lt _ (by decide)⟩,
     ⟨a.val % 5,Nat.mod_lt _ (by decide)⟩)

def enc : Move ≃ Fin 30 where
  toFun := code
  invFun := move
  left_inv := by
    change ∀ a : Move, move (code a) = a
    decide +kernel
  right_inv := by
    change ∀ a : Fin 30, code (move a) = a
    decide +kernel

def carry (x : Eight) : Eight :=
  ![-x 7, x 0 - x 7, x 1, x 2 + x 7, x 3 + x 7, x 4 + x 7, x 5, x 6 - x 7]

def digit : ℕ → Eight
  | 0 => ![1,0,0,0,0,0,0,0]
  | n+1 => carry (digit n)

/-- Integer matrix recovering fifteen times the power coordinates from
the upper two by four rectangle of centered coordinates. -/
def back : Fin 8 → Eight :=
  ![![3,2,2,3,0,1,1,3], ![0,-1,0,1,0,-2,0,2],
    ![-2,-2,-4,-2,-1,-1,-2,-1], ![-2,-2,-2,-4,-1,-1,-1,-2],
    ![-1,-1,-1,-2,-2,-2,-2,-4], ![1,0,0,-1,2,0,0,-2],
    ![2,4,2,2,1,2,1,1], ![2,2,3,3,1,1,0,3]]

def bs (k : Fin 8) (i : Fin 3) (j : Fin 5) : ℤ :=
  step (move ⟨k.val,by omega⟩) i j

def entry (x : UExp) (k : Fin 8) : ℤ :=
  x ⟨k.val/4,by omega⟩ ⟨k.val%4,by omega⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem step_basis : ∀ (m : Move) (i : Fin 3) (j : Fin 5),
    step m i j = ∑ k, digit (code m).val k * bs k i j := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem back_basis : ∀ (m : Move) (i : Fin 8),
    (∑ k, back i k * entry (step m) k) = 15 * digit (code m).val i := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  decide +kernel

end Root
end C30
