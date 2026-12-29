import Polynomial30

/-! Integer matrix certificates. The radix vector compresses a matrix row into
one integer. Bounds on the entries of a residual permit exact recovery. -/
noncomputable section
namespace C30.Pk
abbrev ZM (n m : ℕ) := Matrix (Fin n) (Fin m) ℤ
variable {n k m : ℕ}

def fetch {α : Type} (x : Fin n → α) (a : α) (i : ℕ) : α :=
  if h : i < n then x ⟨i,h⟩ else a

def test (x : Fin n → Bool) : ℕ → Bool
  | 0 => true
  | j+1 => test x j && fetch x false j

def every (x : Fin n → Bool) := test x n

def dot (x y : Fin n → ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => dot x y j + fetch x 0 j * fetch y 0 j

def act (X : ZM n m) (v : Fin m → ℤ) (i : Fin n) := dot (X i) v m

def rad (R : ℤ) (i : Fin n) : ℤ := R^i.val

def bounded (X : ZM n m) (a : ℤ) := every fun i => every fun j => decide (|X i j| ≤ a)

def prod (X : ZM n k) (Y : ZM k m) (Z : ZM n m) (a b c : ℤ) : Bool :=
  let R := k*a*b+c+1
  0 ≤ a && 0 ≤ b && 0 ≤ c && bounded X a && bounded Y b && bounded Z c &&
    every (fun i => act X (act Y (rad R)) i == act Z (rad R) i)

def vecpow (X : ZM n n) (R : ℤ) : ℕ → Fin n → ℤ
  | 0 => rad R
  | j+1 => act X (vecpow X R j)

def eval (X : ZM n n) (g : ℕ → ℤ) (R : ℤ) (i : Fin n) : ℕ → ℤ
  | 0 => 0
  | j+1 => eval X g R i j + g j * vecpow X R j i

def decode (d : ℕ → ℕ) (b : ℕ) : ZM n m := Matrix.of fun i j =>
  ((((d i.val >>> (b * j.val)) &&& ((2:ℕ)^b - 1)) : ℕ) : ℤ) - (2:ℤ)^(b-1)

def diag (n : ℕ) (c : ℤ) : ZM n n := Matrix.of fun i j => if i = j then c else 0

def H : ZM 40 40 := Matrix.of (num 0)
def J : ZM 40 40 := Matrix.of fun i j => num 1 i j + (if i = j then 2560 else 0)

def g (k : ℕ) : ℤ := (640:ℤ)^(36-k) * coeffs k
end C30.Pk
