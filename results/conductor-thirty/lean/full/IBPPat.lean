import Orbit

/-! Sparse exact integer reduction for logarithmic derivatives.
At the final key comparison we check both indices directly. The trie
index is purely an optimization with no effect on soundness. -/
namespace C30
open PowerSeries Finset

inductive Pat where
| nil
| item (s p : ℕ) (c : ℤ)
| pair (x y : Pat)

namespace Pat

noncomputable def value : Pat → PS
| nil => 0
| item s p c => C (c : ℚ) * (X ^ p * expWalk (state s))
| pair x y => x.value + y.value

def push : ℕ → ℕ → ℕ → ℤ → Pat → Pat
| 0, s,p,c,t => pair (item s p c) t
| _+1, s,p,c,nil => item s p c
| n+1, s,p,c,pair x y =>
  if ((s+3073*p) >>> (17-n)) &&& 1 == 0 then pair (push n s p c x) y else pair x (push n s p c y)
| n+1, s,p,c,item u q d =>
  if s == u && p == q then item s p (c+d)
  else if ((u+3073*q) >>> (17-n)) &&& 1 == 0 then
     if ((s+3073*p) >>> (17-n)) &&& 1 == 0 then pair (push n s p c (item u q d)) nil
     else pair (item u q d) (item s p c)
  else if ((s+3073*p) >>> (17-n)) &&& 1 == 0 then pair (item s p c) (item u q d)
  else pair nil (push n s p c (item u q d))

def join : ℕ → Pat → Pat → Pat
| 0, a,b => pair a b
| _+1, nil,b => b
| _+1, a,nil => a
| n+1, pair x y,pair u v => pair (join n x u) (join n y v)
| n+1, item s p c,t => push (n+1) s p c t
| n+1, t,item s p c => push (n+1) s p c t

theorem value_push (n s p : ℕ) (c : ℤ) (a : Pat) :
    (push n s p c a).value = (item s p c).value + a.value := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    cases a with
    | nil => simp [push,value]
    | pair x y =>
      rw [push]
      split <;> simp only [value,ih] <;> abel
    | item u q d =>
      rw [push]
      split
      · rename_i h
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        simp [value,h.1,h.2,add_mul]
      split <;> split <;> simp only [value,ih] <;> abel

theorem value_join (n : ℕ) (a b : Pat) :
    (join n a b).value = a.value + b.value := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    cases a <;> cases b <;> simp [join,value,value_push,ih] <;> abel

def merge (a b : Pat) := join 18 a b
@[simp] theorem value_merge (a b : Pat) : (merge a b).value = a.value + b.value :=
  value_join _ _ _

def zeroTest : Pat → Bool
| nil => true
| item _ _ c => c == 0
| pair x y => x.zeroTest && y.zeroTest

theorem zeroTest_sound (a : Pat) (h : a.zeroTest = true) : a.value = 0 := by
  induction a with
  | nil => rfl
  | item s p c =>
    have h' : c = 0 := by simpa [zeroTest] using h
    simp [value,h']
  | pair x y hx hy =>
    simp only [zeroTest,Bool.and_eq_true] at h
    simp [value,hx h.1,hy h.2]

def single (s p : ℕ) (c : ℤ) : Pat :=
  if c == 0 then nil else item s p c

@[simp] theorem value_single (s p : ℕ) (c : ℤ) :
    (single s p c).value = C (c : ℚ) * (X^p * expWalk (state s)) := by
  unfold single
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    simp [value,h]
  · rfl

def overFin : (n : ℕ) → (Fin n → Pat) → Pat
| 0, _ => nil
| n+1, g => merge (g 0) (overFin n fun i ↦ g i.succ)

@[simp] theorem value_overFin (n : ℕ) (g : Fin n → Pat) :
    (overFin n g).value = ∑ i, (g i).value := by
  induction n with
  | zero => simp [overFin,value]
  | succ n ih => rw [overFin,value_merge,ih,Fin.sum_univ_succ]

def moves (g : Move → Pat) : Pat :=
  merge (overFin 3 fun i ↦ overFin 5 fun j ↦ g (false,i,j))
    (overFin 3 fun i ↦ overFin 5 fun j ↦ g (true,i,j))

@[simp] theorem value_moves (g : Move → Pat) : (moves g).value = ∑ i, (g i).value := by
  simp [moves,Fintype.sum_prod_type,add_comm]

def forest (n : ℕ) (f : ℕ → Pat) : ℕ → ℕ → Pat
| 0, k => if k < n then f k else nil
| d+1, k => if k < n then merge (forest n f d k) (forest n f d (k+2^d)) else nil

theorem value_forest (n : ℕ) (f : ℕ → Pat) (h : ∀ i < n, (f i).value = 0) (d k : ℕ) :
    (forest n f d k).value = 0 := by
  induction d generalizing k with
  | zero => rw [forest]; split <;> simp [value, *]
  | succ d ih => rw [forest]; split <;> simp [value,ih]

end Pat
end C30
