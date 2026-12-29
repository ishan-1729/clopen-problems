import IBPPat

namespace C30
open PowerSeries Finset

noncomputable section

def Y (i : I) : PS := expWalk (state (basisIndex i.val))

theorem basis_open (i : I) : basisIndex i.val < 1131 := by
  have h : ∀ j : I, basisIndex j.val < 1131 := by decide +kernel
  exact h i

/-- The linear combination of eight logarithmic derivatives indexed by h. -/
def lin (h : ℕ → ℤ) : UExp →+ ℤ where
  toFun u := h 0*u 0 0 + h 1*u 1 0 + h 2*u 0 1 + h 3*u 1 1 +
    h 4*u 0 2 + h 5*u 1 2 + h 6*u 0 3 + h 7*u 1 3
  map_zero' := by simp
  map_add' := by intros; simp only [Pi.add_apply]; ring

def certEntry (width word : ℕ) : Pat :=
  let s := (word &&& 2047) % 1131
  let p := (word >>> 11) % 8
  let h := lin (fun i ↦
    (((word >>> (14+width*i)) % 2^width : ℕ) : ℤ) - ((2^(width-1) : ℕ) : ℤ))
  Pat.merge (Pat.single s (8-p) (h (state s)))
    (Pat.moves (fun m ↦ Pat.single (dest s m) (9-p) (h (step m))))

def rowTree (i : I) (d : ℕ) (width n : ℕ) (g : ℕ → ℕ) : Pat :=
  let s := basisIndex i.val
  let lhs := Pat.moves (fun m ↦ Pat.single (dest s m) 9 (640*(d:ℤ)))
  let rhs := Pat.overFin 40 (fun j ↦ Pat.overFin 10 (fun k ↦
    Pat.single (basisIndex j.val) (9-k.val) (-(d:ℤ) * num k.val i j)))
  (lhs.merge rhs).merge (Pat.forest n (fun a ↦ certEntry width (g a)) 12 0)

variable (hed : ∀ s, s < 1131 → ∀ m : Move, expWalk (state s + step m) =
  expWalk (state (dest s m)))

include hed in
theorem residue_tree_zero (s p : ℕ) (hs : s < 1131) (hp : p < 8) (h : UExp →+ ℤ) :
    (Pat.merge (Pat.single s (8-p) (h (state s)))
      (Pat.moves (fun m ↦ Pat.single (dest s m) (9-p) (h (step m))))).value = 0 := by
  simp only [Pat.value_merge, Pat.value_moves, Pat.value_single, ←hed s hs]
  calc
    _ = X^(8-p) * residue h (state s) := by
      unfold residue
      rw [mul_add, ← mul_assoc _ X, ←pow_succ, mul_sum, show 8-p+1 = 9-p by omega]
      congr 1
      · ring
      exact sum_congr rfl fun m _ ↦ by ring
    _ = 0 := by rw [residue_zero,mul_zero]

include hed in
theorem certEntry_zero (width word : ℕ) : (certEntry width word).value = 0 := by
  unfold certEntry
  exact residue_tree_zero hed _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) _

private theorem num_cast (d k : ℕ) (i j : I) :
    (C (((-(d:ℤ) * num k i j : ℤ) : ℚ)) : PS) =
      -(C (640*(d:ℚ)) * C (N k i j)) := by
  rw [←map_mul, ←map_neg]
  apply congrArg C
  simp [N]
  ring

include hed in
theorem row_matches (i : I) (d width n : ℕ) (g : ℕ → ℕ) :
    (rowTree i d width n g).value =
      C (640*(d:ℚ)) * (X^9 * derivative (Y i) -
        ∑ j, ∑ k ∈ range 10, C (N k i j) * X^(9-k) * Y j) := by
  simp only [rowTree, Pat.value_merge, Pat.value_forest n (fun a ↦ certEntry width (g a)) (fun _ _ ↦ certEntry_zero hed _ _),
    add_zero,Pat.value_overFin,Pat.value_moves,Pat.value_single,←hed _ (basis_open i),
    Int.cast_mul, Int.cast_neg, Int.cast_natCast,Int.cast_ofNat]
  rw [mul_sub,sub_eq_add_neg]
  congr 1
  · unfold Y
    rw [expWalk_deriv,mul_sum,mul_sum]
  · simp only [mul_sum,← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [←Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ ↦ ?_
    have he := num_cast d k.val i j
    push_cast at he
    rw [he]
    unfold Y
    ring

include hed in
theorem row_correct (i : I) (d width n : ℕ) (g : ℕ → ℕ) (hd : d ≠ 0)
    (h : (rowTree i d width n g).zeroTest = true) :
    X^9 * derivative (Y i) =
      ∑ j, ∑ k ∈ range 10, C (N k i j) * X^(9-k) * Y j := by
  have he := Pat.zeroTest_sound _ h
  rw [row_matches hed] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by intro hz; have hx := congrArg constantCoeff hz; simp [hd] at hx))

end
end C30
