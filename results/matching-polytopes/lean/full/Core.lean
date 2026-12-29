namespace LS

abbrev D := Nat × Nat
abbrev Triple := D × D × D
def k : Nat := 5000
def base : Nat := 1 <<< k
def modulus : Nat := 1 <<< (105*k)

def mid (i : Nat) := if i = 0 then 1 else if i = 1 then 10 else if i = 2 then 19 else 20
def nxt (i : Nat) := if i = 0 then 3 else if i = 1 then 12 else 15
def outer (i : Nat) := if i = 0 then 3 else 6
def rm (t i : Nat) := if i = 0 then t+1 else 2*i+2*t+3

def bpart (i a b c d e f : Nat) : Nat :=
  31*modulus + outer (i-2)*b + mid i*d + outer i*f - a - nxt (i-1)*c - nxt i*e

def rpart (t i c d e : Nat) : Nat :=
  ((i+t+1)*c + (i+t+2)*e + rm t i*(modulus-d)) <<< k

def step (t i : Nat) (a b c d e f : D) : D :=
  let r := rpart t i c.1 d.1 e.1
  ((bpart i a.1 b.1 c.1 d.1 e.1 f.1 + r) % modulus,
   (bpart i a.2 b.2 c.2 d.2 e.2 f.2 + rpart t i c.2 d.2 e.2 + r) % modulus)

def iterate (t : Nat) : Nat → D → D → D → D → D → D → Triple
  | 0, _, _, _, d, e, f => (d,e,f)
  | m+1, a,b,c,d,e,f => iterate t m b c d e f (step t (t-m) a b c d e f)

def column (t x y z : Nat) : Triple :=
  iterate t (t+1) (0,0) (0,0) (0,0) (x,0) (y,0) (z,0)

def dmul (a b : D) : D :=
  ((a.1*b.1)%modulus, (a.1*b.2 + a.2*b.1)%modulus)

def dsub (a b : D) : D :=
  ((a.1+modulus-b.1)%modulus, (a.2+modulus-b.2)%modulus)

def dadd (a b : D) : D :=
  ((a.1+b.1)%modulus, (a.2+b.2)%modulus)

def cross (a b c d : D) := dsub (dmul a b) (dmul c d)

def det (a b c : Triple) : D :=
  dadd (dsub (dmul a.1 (cross b.2.1 c.2.2 b.2.2 c.2.1))
             (dmul a.2.1 (cross b.1 c.2.2 b.2.2 c.1)))
       (dmul a.2.2 (cross b.1 c.2.1 b.2.1 c.1))

def packed (t : Nat) := det (column t 1 0 0) (column t 0 1 0) (column t 0 0 1)

def inv (a : Nat) : Nat → Nat
  | 0 => 1
  | i+1 =>
    let u := inv a i
    (u*(2+modulus-((a*u)%modulus))) % modulus

def valid (t count : Nat) : Bool :=
  let d := packed t
  let u := inv d.1 7
  ((u*d.1)%modulus == 1) &&
    (((u*(modulus-d.2))%modulus) >>> (104*k) == count)
end LS
