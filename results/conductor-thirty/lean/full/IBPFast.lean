import IBP
namespace C30
open PowerSeries Finset
noncomputable section

/-- Evaluate a logarithmic derivative on the thirty moves using row and
column sums of the coefficient matrix. Adding one common offset to all
fifteen entries does not affect any such pairing. -/
def onMove (h : ℕ → ℕ) (v : ℕ) (m : Move) : ℤ :=
  let a := m.2.1.val
  let b := m.2.2.val
  let r0 := h 0 + h 2 + h 4 + h 6 + v
  let r1 := h 1 + h 3 + h 5 + h 7 + v
  let all := r0 + r1 + 5*v
  let row := if a == 0 then r0 else if a == 1 then r1 else 5*v
  let col := if b == 4 then 3*v else h (2*b) + h (2*b+1) + v
  let u := if a == 2 || b == 4 then v else h (2*b+a)
  let hi := 15*u + all
  let lo := 3*row + 5*col
  if m.1 then (lo : ℤ) - hi else (hi : ℤ) - lo

set_option maxHeartbeats 0 in
theorem onMove_eq (h : ℕ → ℕ) (v : ℕ) (m : Move) :
    onMove h v m = lin (fun i ↦ (h i : ℤ) - v) (step m) := by
  rcases m with ⟨b,i,j⟩
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [onMove,lin,signed,step] <;> ring

def fastEntry (width word : ℕ) : Pat :=
  let s := (word &&& 2047) % 1131
  let p := (word >>> 11) % 8
  let g := fun i ↦ ((word >>> (14+width*i)) % 2^width : ℕ)
  let v : ℕ := 2^(width-1)
  let h := lin (fun i ↦ (g i : ℤ) - v)
  Pat.merge (Pat.single s (8-p) (h (state s)))
    (Pat.moves (fun m ↦ Pat.single (dest s m) (9-p) (onMove g v m)))

def fastTree (i : I) (d : ℕ) (width n : ℕ) (g : ℕ → ℕ) : Pat :=
  let s := basisIndex i.val
  let lhs := Pat.moves (fun m ↦ Pat.single (dest s m) 9 (640*(d:ℤ)))
  let rhs := Pat.overFin 40 (fun j ↦ Pat.overFin 10 (fun k ↦
    Pat.single (basisIndex j.val) (9-k.val) (-(d:ℤ) * num k.val i j)))
  (lhs.merge rhs).merge (Pat.forest n (fun a ↦ fastEntry width (g a)) 12 0)


private theorem fastEntry_eq (width word : ℕ) : fastEntry width word = certEntry width word := by
  simp only [fastEntry,certEntry,onMove_eq]

theorem fastTree_eq (i : I) (d width n : ℕ) (g : ℕ → ℕ) :
    fastTree i d width n g = rowTree i d width n g := by
  simp only [fastTree,rowTree,fastEntry_eq]

end
end C30
