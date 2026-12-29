import CertF
import Mathlib.Logic.Equiv.Fin.Basic

/-! Cauchy data and exact integral relations for the first 50 columns.
Column n has been rescaled by n!, so a shift by d introduces n falling d. -/
noncomputable section
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
namespace C30.Pk

def om (d : ℕ) : ZM 40 40 := Matrix.of fun i j =>
  (if d = 0 ∧ i = j then 640 * (w i : ℤ) else 0) +
  if w j + d ≤ 1 + w i then num (1 + w i - (w j + d)) i j else 0

def shift (i : I) (d : ℕ) (n : Fin 50) : ℤ :=
  if d ≤ n.val then
    (n.val.descFactorial d : ℤ) * F i ⟨n.val - d, lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩
  else 0

def flat : ZM 40 (10 * 40) := Matrix.of fun i p =>
  let q : Fin 10 × I := finProdFinEquiv.symm p
  om q.1.val i q.2

def shifts : ZM (10 * 40) 50 := Matrix.of fun p n =>
  let q : Fin 10 × I := finProdFinEquiv.symm p
  shift q.2 q.1.val n

def slope : ZM 40 50 := Matrix.of fun i n => 640 * n.val * F i n

def slot (i : I) (d : ℕ) : Fin 50 :=
  Fin.ofNat 50 ((if i.val = 0 then 0 else if i.val = 1 then 5 else
    if i.val < 7 then 9 + 3 * (i.val - 2) else
    if i.val < 14 then 24 + 2 * (i.val - 7) else 38 + (i.val - 14)) + d)

def src (r : Fin 50) : I := Fin.ofNat 40 (
  if r.val < 5 then 0 else if r.val < 9 then 1 else
  if r.val < 24 then 2 + (r.val - 9) / 3 else
  if r.val < 38 then 7 + (r.val - 24) / 2 else 14 + (r.val - 38))

def off (r : Fin 50) : ℕ :=
  if r.val < 5 then r.val else if r.val < 9 then r.val - 5 else
  if r.val < 24 then (r.val - 9) % 3 else
  if r.val < 38 then (r.val - 24) % 2 else 0

def basis : ZM 50 50 := Matrix.of fun r n => shift (src r) (off r) n

end C30.Pk
