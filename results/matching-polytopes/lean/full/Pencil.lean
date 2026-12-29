import Kernel
import Core
namespace LS

def bval (i j : ℕ) : ℤ :=
  if i = j then (mid i : ℤ)
  else if i+1 = j then -(nxt i : ℤ)
  else if j+1 = i then -(nxt j : ℤ)
  else if i+2 = j then (outer i : ℤ)
  else if j+2 = i then (outer j : ℤ)
  else if i+3 = j ∨ j+3 = i then -1 else 0

def rval (t i j : ℕ) : ℤ :=
  if i = j then (rm t i : ℤ)
  else if i+1 = j then -((i+t+2 : ℕ) : ℤ)
  else if j+1 = i then -((j+t+2 : ℕ) : ℤ)
  else 0

def B (t : ℕ) : Matrix (Fin (t+1)) (Fin (t+1)) ℤ :=
  Matrix.of fun i j => bval i.val j.val
def R (t : ℕ) : Matrix (Fin (t+1)) (Fin (t+1)) ℤ :=
  Matrix.of fun i j => rval t i.val j.val
end LS
