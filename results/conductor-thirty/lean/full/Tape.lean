import Orbit

namespace C30
open PowerSeries Finset

inductive Tape where
| leaf (s : ℕ) (c : ℤ)
| plus (a b : Tape)

namespace Tape

noncomputable def value : Tape → PS
| leaf s c => C (c : ℚ) * expWalk (state s)
| plus a b => a.value + b.value

def packed (w : ℕ) : Tape → ℤ
| leaf s c => c * ((1 <<< (w*s) : ℕ) : ℤ)
| plus a b => packed w a + packed w b

def mass : Tape → ℤ
| leaf _ c => |c|
| plus a b => a.mass + b.mass

def size : Tape → ℕ
| leaf s _ => s+1
| plus a b => max a.size b.size

def atSlot (k : ℕ) : Tape → ℤ
| leaf s c => if k=s then c else 0
| plus a b => atSlot k a + atSlot k b

private theorem at_bound (z : Tape) (k : ℕ) : |atSlot k z| ≤ z.mass := by
  induction z with
  | leaf s c => rw [atSlot,mass]; split <;> simp
  | plus a b ha hb => rw [atSlot,mass]; exact (abs_add_le _ _).trans (add_le_add ha hb)

private def fromSlot (B : ℤ) (k : ℕ) : Tape → ℤ
| leaf s c => if k ≤ s then c * B^(s-k) else 0
| plus a b => fromSlot B k a + fromSlot B k b

private theorem packed_eq (z : Tape) (w : ℕ) :
    packed w z = fromSlot ((2:ℤ)^w) 0 z := by
  induction z with
  | leaf s c => simp [packed,fromSlot,Nat.shiftLeft_eq,pow_mul]
  | plus a b ha hb => rw [packed,fromSlot,ha,hb]

private theorem next (z : Tape) (B : ℤ) (k : ℕ) :
    fromSlot B k z = atSlot k z + B * fromSlot B (k+1) z := by
  induction z with
  | leaf s c =>
    rw [fromSlot,atSlot,fromSlot]
    rcases lt_trichotomy s k with h|h|h
    · simp [show ¬ k ≤ s by omega,show k ≠ s by omega,show ¬ k+1 ≤ s by omega]
    · simp [h]
    · rw [ite_eq_left h.le,ite_eq_right h.ne,ite_eq_left (show k+1 ≤ s from h),show s-k = s-(k+1)+1 by omega,pow_succ]
      ring
  | plus a b ha hb => rw [fromSlot,atSlot,fromSlot,ha,hb]; ring

private theorem value_eq (z : Tape) (n : ℕ) (hn : z.size ≤ n) :
    z.value = ∑ k ∈ range n, C ((atSlot k z : ℤ) : ℚ) * expWalk (state k) := by
  induction z with
  | leaf s c =>
    rw [size] at hn
    rw [sum_eq_single s]
    · simp [value,atSlot]
    · exact fun i _ hi ↦ by simp [atSlot,hi]
    · simp [show s < n by omega]
  | plus a b ha hb =>
    simp only [size,max_le_iff] at hn
    simp only [value,ha hn.1,hb hn.2,atSlot,Int.cast_add,map_add,add_mul,sum_add_distrib]

theorem zero (z : Tape) (w : ℕ) (h : packed w z = 0) (hm : z.mass < (2:ℤ)^w) :
    z.value = 0 := by
  let B : ℤ := 2^w
  have hB : 0 < B := by unfold B; positivity
  have go (k : ℕ) (hk : fromSlot B k z = 0) : atSlot k z = 0 ∧ fromSlot B (k+1) z = 0 := by
    rw [next] at hk
    have hd : B ∣ atSlot k z := ⟨-fromSlot B (k+1) z, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hk⟩
    have he : atSlot k z = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
        rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos hB]
        exact lt_of_le_of_lt (at_bound _ _) hm)
    rw [he,zero_add] at hk
    exact ⟨he,(mul_eq_zero.mp hk).resolve_left hB.ne'⟩
  rw [packed_eq] at h
  have hall (k : ℕ) : fromSlot B k z = 0 := by
    induction k with
    | zero => exact h
    | succ k ih => exact (go k ih).2
  rw [value_eq z z.size le_rfl]
  exact sum_eq_zero fun k _ ↦ by simp [(go k (hall k)).1]

end Tape
end C30
