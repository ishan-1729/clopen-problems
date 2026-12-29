import Encoding
import Mathlib.Tactic.FinCases

namespace LS.Transfer

def input (k i : Fin 3) : ℕ := if i = k then 1 else 0

/-- Three left padding entries, then a basis vector, followed by the recurrence. -/
def vec (t : ℕ) (k : Fin 3) : ℕ → D
  | 0 => (0,0)
  | 1 => (0,0)
  | 2 => (0,0)
  | 3 => (input k 0,0)
  | 4 => (input k 1,0)
  | 5 => (input k 2,0)
  | i+6 => step t i (vec t k i) (vec t k (i+1)) (vec t k (i+2))
      (vec t k (i+3)) (vec t k (i+4)) (vec t k (i+5))

theorem «next» (t : ℕ) (k : Fin 3) (i : ℕ) :
    vec t k (i+6) = step t i (vec t k i) (vec t k (i+1)) (vec t k (i+2))
      (vec t k (i+3)) (vec t k (i+4)) (vec t k (i+5)) := by rw [vec]

theorem padding (t : ℕ) (k : Fin 3) (i : ℕ) (hi : i < 3) :
    decode (vec t k i) = 0 := by
  obtain rfl|rfl|rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals rw [vec]; rfl

theorem initial (t : ℕ) (k i : Fin 3) :
    decode (vec t k (i.val+3)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> simp [input, vec,decode] <;> rfl

theorem vec_good (t : ℕ) (k : Fin 3) (i : ℕ) : goodD (vec t k i) := by
  have h₁ : 1 < modulus := by
    rw [modulus,Nat.shiftLeft_eq,one_mul]
    exact Nat.one_lt_two_pow (by decide)
  have h₀ : goodD (0,0) := ⟨positive_mod,positive_mod⟩
  have hi (j) : goodD (input k j,0) := by
    unfold input
    split
    · exact ⟨h₁,positive_mod⟩
    · exact h₀
  rcases i with _|_|_|_|_|_|i
  · rw [vec]; exact h₀
  · rw [vec]; exact h₀
  · rw [vec]; exact h₀
  · rw [vec]; exact hi _
  · rw [vec]; exact hi _
  · rw [vec]; exact hi _
  · rw [vec]; exact step_good _ _ _ _ _ _ _ _

private theorem shift_column (t : ℕ) (k : Fin 3) (m i : ℕ) (h : i + m = t+1) :
    iterate t m (vec t k i) (vec t k (i+1)) (vec t k (i+2))
      (vec t k (i+3)) (vec t k (i+4)) (vec t k (i+5)) =
      (vec t k (t+4),vec t k (t+5),vec t k (t+6)) := by
  induction m generalizing i with
  | zero =>
    rw [show i = t+1 by omega,iterate]
  | succ m ih =>
    rw [iterate,show t-m=i by omega, ←«next»]
    exact ih (i+1) (by omega)

theorem column_eq (t : ℕ) (k : Fin 3) :
    column t (input k 0) (input k 1) (input k 2) =
      (vec t k (t+4), vec t k (t+5), vec t k (t+6)) := by
  have h := shift_column t k (t+1) 0 (by omega)
  simp only [Nat.zero_add] at h
  rw [vec,vec,vec,vec,vec,vec] at h
  exact h

end LS.Transfer
