import Walk
import Tables30
namespace C30

def every {n : ℕ} (f : Fin n → Bool) : Bool := (List.finRange n).all f

@[simp] theorem every_iff {n : ℕ} {f : Fin n → Bool} :
    every f = true ↔ ∀ i, f i = true := by
  simp [every]

def state (s : ℕ) : UExp := fun i j ↦
  (((rawState s >>> (8*(5*i.val+j.val))) &&& 255 : ℕ) : ℤ) - 64

def mindex (m : Move) : ℕ := (if m.1 then 15 else 0)+5*m.2.1.val+m.2.2.val

def edge (s : ℕ) (m : Move) := rawEdge (30*s + mindex m)
def dest (s : ℕ) (m : Move) := edge s m &&& 8191
def negFlag (v : ℕ) := (v >>> 23) == 1

def rr (p : ℕ) (i : Fin 3) : Fin 3 :=
  ⟨(permData3 (p%6) i.val)%3, Nat.mod_lt _ (by decide)⟩

def cc (p : ℕ) (j : Fin 5) : Fin 5 :=
  ⟨(permData5 (p%120) j.val)%5, Nat.mod_lt _ (by decide)⟩

def rowPerm (v : ℕ) := rr ((v >>> 13) &&& 7)
def colPerm (v : ℕ) := cc ((v >>> 16) &&& 127)

set_option maxHeartbeats 3000000 in
theorem rr_inj (p : ℕ) : Function.Injective (rr p) := by
  have hall : ∀ k : Fin 6, ∀ i j : Fin 3, rr k.val i = rr k.val j → i = j := by decide +kernel
  let k : Fin 6 := ⟨p%6,Nat.mod_lt _ (by decide)⟩
  have he : rr k.val = rr p := by funext i; simp [k,rr]
  rw [←he]
  exact hall k

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4096 in
theorem cc_inj (p : ℕ) : Function.Injective (cc p) := by
  have hall : ∀ k : Fin 120, ∀ i j : Fin 5, cc k.val i = cc k.val j → i = j := by decide +kernel
  let k : Fin 120 := ⟨p%120,Nat.mod_lt _ (by decide)⟩
  have he : cc k.val = cc p := by funext i; simp [k,cc]
  rw [←he]
  exact hall k

def cellCheck (s : ℕ) (m : Move) : Bool :=
  let v := edge s m
  every fun i : Fin 3 ↦ every fun j : Fin 5 ↦
    decide (state s i j + step m i j =
      signed (negFlag v) * state (dest s m) (rowPerm v i) (colPerm v j))

def edgeCheck (s : ℕ) : Bool :=
  every (fun i : Fin 3 ↦ every fun j : Fin 5 ↦
    cellCheck s (false,i,j) && cellCheck s (true,i,j))

theorem edge_sound (s : ℕ) (h : edgeCheck s = true) (m : Move) :
    expWalk (state s + step m) = expWalk (state (dest s m)) := by
  have hcell : cellCheck s m = true := by
    rw [edgeCheck,every_iff] at h
    obtain ⟨b,i,j⟩ := m
    have hh := every_iff.mp (h i) j
    cases b
    · exact (Bool.and_eq_true _ _ |>.mp hh).1
    · exact (Bool.and_eq_true _ _ |>.mp hh).2
  let r := Equiv.ofBijective (rowPerm (edge s m))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨rr_inj _,rfl⟩)
  let c := Equiv.ofBijective (colPerm (edge s m))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨cc_inj _,rfl⟩)
  refine Eq.trans ?_ (expWalk_act r c (negFlag (edge s m)) _).symm
  apply congrArg expWalk
  funext i j
  exact of_decide_eq_true (every_iff.mp (every_iff.mp hcell i) j)

end C30
