import PktBlocks

/-! A second exact accumulator for high-index blocks. The two representations
evaluate to the same formal power series, independently of the data. -/
namespace C30.Packet
open C30

structure Twin (x : Pkt) where
  copy : Pat
  agrees : copy.value = x.value

def Twin.merge {a b : Pkt} (x : Twin a) (y : Twin b) : Twin (a.merge b) where
  copy := x.copy.merge y.copy
  agrees := by rw [Pat.value_merge,Pkt.value_merge,x.agrees,y.agrees]

private def sparseTerm (width word : ℕ) : Pat :=
  let s := (word >>> 4) &&& 8191
  let p := word &&& 15
  let c := ((word >>> 17 : ℕ) : ℤ) - ((2^(width-1) : ℕ) : ℤ)
  Pat.single s p c

private theorem forest_match (w n : ℕ) (g : ℕ → ℕ) (d k : ℕ) :
    (Pat.forest n (fun a ↦ sparseTerm w (g a)) d k).value =
    (Pkt.forest n (fun a ↦ packedTerm w (g a)) d k).value := by
  induction d generalizing k with
  | zero =>
    rw [Pat.forest,Pkt.forest]
    split
    · simp only [sparseTerm,packedTerm,Pat.value_single,Pkt.value_single]
    · rfl
  | succ d ih =>
    rw [Pat.forest,Pkt.forest]
    split
    · rw [Pat.value_merge,Pkt.value_merge,ih,ih]
    · rfl

def twinResidual (w n : ℕ) (g : ℕ → ℕ) : Twin (residual w n g) where
  copy := Pat.forest n (fun a ↦ sparseTerm w (g a)) 14 0
  agrees := forest_match _ _ _ _ _

theorem twin_reduce {a b : Pkt} (x : Twin a) (y : Twin b) (ha : Clean a)
    (h : (x.copy.merge y.copy).zeroTest = true) : Clean b := by
  have he := Pat.zeroTest_sound _ h
  unfold Clean at *
  rwa [Pat.value_merge,x.agrees,y.agrees,ha,zero_add] at he

theorem sparse_reduce (hed : ∀ s, s < 1131 → ∀ m : Move,
    expWalk (state s + step m) = expWalk (state (dest s m)))
    (width lo hi : ℕ) (g : ℕ → ℕ) {b : Pkt} (y : Twin b)
    (h : ((Pat.forest hi (fun a ↦ fastEntry width (g a)) 12 lo).merge y.copy).zeroTest = true) :
    Clean b := by
  have hv (i : ℕ) : (fastEntry width (g i)).value = 0 := by
    have he : fastEntry width (g i) = certEntry width (g i) := by
      simp only [fastEntry,certEntry,onMove_eq]
    rw [he]
    exact certEntry_zero hed _ _
  have he := Pat.zeroTest_sound _ h
  unfold Clean
  rwa [Pat.value_merge,Pat.value_forest hi _ (fun i _ ↦ hv i),y.agrees,zero_add] at he

end C30.Packet
