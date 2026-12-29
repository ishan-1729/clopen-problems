import IBPFast
import Pkt
namespace C30
open PowerSeries Finset
def packEntry (width word : ℕ) : Pkt :=
  let s := (word &&& 2047) % 1131
  let p := (word >>> 11) % 8
  let g := fun i ↦ ((word >>> (14+width*i)) % 2^width : ℕ)
  let v : ℕ := 2^(width-1)
  let h := lin (fun i ↦ (g i : ℤ) - v)
  Pkt.merge (Pkt.single s (8-p) (h (state s)))
    (Pkt.moves (fun m ↦ Pkt.single (dest s m) (9-p) (onMove g v m)))

def packTree (i : I) (d : ℕ) (width n : ℕ) (g : ℕ → ℕ) : Pkt :=
  let s := basisIndex i.val
  let lhs := Pkt.moves (fun m ↦ Pkt.single (dest s m) 9 (640*(d:ℤ)))
  let rhs := Pkt.overFin 40 (fun j ↦ Pkt.overFin 10 (fun k ↦
    Pkt.single (basisIndex j.val) (9-k.val) (-(d:ℤ) * num k.val i j)))
  (lhs.merge rhs).merge (Pkt.forest n (fun a ↦ packEntry width (g a)) 12 0)


variable (hed : ∀ s, s < 1131 → ∀ m : Move, expWalk (state s + step m) =
  expWalk (state (dest s m)))

include hed in
theorem packEntry_zero (width word : ℕ) : (packEntry width word).value = 0 := by
  have h := certEntry_zero hed width word
  simp only [packEntry,certEntry,onMove_eq,Pkt.value_merge,Pkt.value_single,Pkt.value_moves,
    Pat.value_merge,Pat.value_single,Pat.value_moves] at *
  exact h

include hed in
theorem packTree_match (i : I) (d width n : ℕ) (g : ℕ → ℕ) :
    (packTree i d width n g).value = (rowTree i d width n g).value := by
  simp only [packTree,rowTree,Pat.value_merge,Pkt.value_merge,Pat.value_moves,Pkt.value_moves,
    Pat.value_overFin,Pkt.value_overFin,Pat.value_single,Pkt.value_single,
    Pat.value_forest n (fun a ↦ certEntry width (g a)) (fun _ _ ↦ certEntry_zero hed _ _),
    Pkt.value_forest n (fun a ↦ packEntry width (g a)) (fun _ _ ↦ packEntry_zero hed _ _)]

include hed in
theorem packed_correct (i : I) (d width n : ℕ) (g : ℕ → ℕ) (hd : d ≠ 0)
    (w : ℕ) (h : (packTree i d width n g).zeroTest w = true) :
    X^9 * derivative (Y i) =
      ∑ j, ∑ k ∈ range 10, C (N k i j) * X^(9-k) * Y j := by
  have he := Pkt.zeroTest_sound _ _ h
  rw [packTree_match hed,row_matches hed] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by intro hz; have hx := congrArg constantCoeff hz; simp [hd] at hx))

end C30
