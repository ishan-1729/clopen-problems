import PktBridge

/-! Block certificates for sparse integration by parts. A block is
represented by its uncombined residual and checked against the sum of
smaller blocks. All arithmetic uses integers. -/
namespace C30.Packet
open C30
open PowerSeries Finset

def packedTerm (width word : ℕ) : Pkt :=
  let s := (word >>> 4) &&& 8191
  let p := word &&& 15
  let c := ((word >>> 17 : ℕ) : ℤ) - ((2^(width-1) : ℕ) : ℤ)
  Pkt.single s p c

def residual (width n : ℕ) (g : ℕ → ℕ) : Pkt :=
  Pkt.forest n (fun a ↦ packedTerm width (g a)) 14 0

abbrev Clean (t : Pkt) : Prop := t.value = 0

theorem clean_merge (a b : Pkt) (ha : Clean a) (hb : Clean b) : Clean (a.merge b) := by
  unfold Clean at *
  simp only [Pkt.value_merge,ha,hb,zero_add]

theorem clean_reduce (e t : Pkt) (he : Clean e) (w : ℕ) (h : (e.merge t).zeroTest w = true) :
    Clean t := by
  have hz := Pkt.zeroTest_sound _ _ h
  unfold Clean at *
  simpa only [Pkt.value_merge,he,zero_add] using hz

theorem cert_clean (hed : ∀ s, s < 1131 → ∀ m : Move,
    expWalk (state s + step m) = expWalk (state (dest s m)))
    (width lo hi : ℕ) (g : ℕ → ℕ) :
    Clean (Pkt.forest hi (fun a ↦ packEntry width (g a)) 12 lo) :=
  Pkt.value_forest _ _ (fun _ _ ↦ packEntry_zero hed _ _) _ _

def axes (i : I) (d : ℕ) : Pkt :=
  let s := basisIndex i.val
  let lhs := Pkt.moves (fun m ↦ Pkt.single (dest s m) 9 (640*(d:ℤ)))
  let rhs := Pkt.overFin 40 (fun j ↦ Pkt.overFin 10 (fun k ↦
    Pkt.single (basisIndex j.val) (9-k.val) (-(d:ℤ) * num k.val i j)))
  lhs.merge rhs

theorem axes_clean (hed : ∀ s, s < 1131 → ∀ m : Move,
    expWalk (state s + step m) = expWalk (state (dest s m)))
    (i : I) (d : ℕ) (hd : d ≠ 0) (t : Pkt) (ht : Clean t) (w : ℕ)
    (h : ((axes i d).merge t).zeroTest w = true) :
    X^9 * derivative (Y i) =
      ∑ j, ∑ k ∈ range 10, C (N k i j) * X^(9-k) * Y j := by
  have he := Pkt.zeroTest_sound _ _ h
  unfold Clean at ht
  rw [Pkt.value_merge,ht,add_zero] at he
  have e := (packTree_match hed i d 0 0 (fun _ ↦ 0)).trans (row_matches hed i d 0 0 (fun _ ↦ 0))
  change ((axes i d).merge (Pkt.forest 0 _ 12 0)).value = _ at e
  rw [Pkt.value_merge,he,Pkt.value_forest _ _ (fun j hj ↦ False.elim (Nat.not_lt_zero j hj)),
    zero_add] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (by intro hz; have hx := congrArg constantCoeff hz; simp [hd] at hx))

end C30.Packet
