import PktShort

/-! Split the longest residual comparisons into three independent equalities.
Cut locations are merely witnesses. The prefix formula proves that each
contribution is counted exactly once. -/
namespace C30.Packet
open C30 Finset

structure Slices (x : Pkt) where
  first : Pat
  middle : Pat
  last : Pat
  agrees : first.value + middle.value + last.value = x.value

def Slices.merge {x y : Pkt} (a : Slices x) (b : Slices y) : Slices (x.merge y) where
  first := a.first.merge b.first
  middle := a.middle.merge b.middle
  last := a.last.merge b.last
  agrees := by
    rw [Pkt.value_merge,← a.agrees,← b.agrees,Pat.value_merge,Pat.value_merge,Pat.value_merge]
    abel

private theorem prefix_formula (n : ℕ) (f : ℕ → Pat) (d k : ℕ) :
    (Pat.forest n f d k).value =
      (∑ i ∈ range (min n (k+2^d)), (f i).value) -
      (∑ i ∈ range (min n k), (f i).value) := by
  induction d generalizing k with
  | zero =>
    rw [Pat.forest,pow_zero]
    split
    · rename_i h
      rw [min_eq_right (show k+1 ≤ n from h),min_eq_right h.le,sum_range_succ]
      abel
    · rename_i h
      rw [min_eq_left ((le_of_not_gt h).trans (Nat.le_add_right _ _)),min_eq_left (le_of_not_gt h),sub_self,Pat.value]
  | succ d ih =>
    rw [Pat.forest]
    split
    · rw [Pat.value_merge,ih,ih,pow_succ,show k+2^d*2 = k+2^d+2^d by ring]
      abel
    · rename_i h
      rw [min_eq_left ((le_of_not_gt h).trans (Nat.le_add_right _ _)),min_eq_left (le_of_not_gt h),sub_self,Pat.value]

private def atom (w z : ℕ) := Pat.single ((z >>> 4) &&& 8191) (z &&& 15)
  (((z >>> 17 : ℕ) : ℤ) - ((2^(w-1) : ℕ) : ℤ))

private theorem match_forest (w n : ℕ) (g : ℕ → ℕ) (d k : ℕ) :
    (Pat.forest n (fun a ↦ atom w (g a)) d k).value =
    (Pkt.forest n (fun a ↦ packedTerm w (g a)) d k).value := by
  induction d generalizing k with
  | zero =>
    rw [Pat.forest,Pkt.forest]
    split
    · simp only [atom,packedTerm,Pat.value_single,Pkt.value_single]
    · rfl
  | succ d ih =>
    rw [Pat.forest,Pkt.forest]
    split
    · rw [Pat.value_merge,Pkt.value_merge,ih,ih]
    · rfl

def sliceResidual (w n : ℕ) (g : ℕ → ℕ) (j k : ℕ)
    (h : j ≤ k ∧ k ≤ n ∧ n ≤ 16384) : Slices (residual w n g) where
  first := Pat.forest j (fun a ↦ atom w (g a)) 14 0
  middle := Pat.forest k (fun a ↦ atom w (g a)) 14 j
  last := Pat.forest n (fun a ↦ atom w (g a)) 14 k
  agrees := by
    unfold residual
    rw [← match_forest,prefix_formula,prefix_formula,prefix_formula,prefix_formula]
    rw [min_eq_left (show j ≤ 0+2^14 by omega),min_eq_left (show k ≤ j+2^14 by omega),
      min_eq_right h.1,min_eq_left (show n ≤ k+2^14 by omega),min_eq_right h.2.1,
      min_eq_left (show n ≤ 0+2^14 by omega)]
    simp only [Nat.min_zero,range_zero,sum_empty]
    abel

theorem slices_reduce {a b : Pkt} (x : Slices a) (y : Slices b) (ha : Clean a)
    (h₁ : (x.first.merge y.first).zeroTest = true)
    (h₂ : (x.middle.merge y.middle).zeroTest = true)
    (h₃ : (x.last.merge y.last).zeroTest = true) : Clean b := by
  have hh := (x.merge y).agrees
  change (x.first.merge y.first).value + (x.middle.merge y.middle).value +
    (x.last.merge y.last).value = _ at hh
  unfold Clean at *
  rw [Pat.zeroTest_sound _ h₁,Pat.zeroTest_sound _ h₂,Pat.zeroTest_sound _ h₃,
    Pkt.value_merge,ha,zero_add,zero_add,zero_add] at hh
  exact hh.symm

end C30.Packet
