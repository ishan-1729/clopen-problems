import Witness
import CycleCount

/-! The transfer identity for all nonnegative dilations of the 104-block graph. -/
namespace LS
open scoped Pointwise
noncomputable section
variable {t : ℕ}

private def values (d : Chains t) (e : Edge) : ℤ :=
  let u := d.1 e.1
  let b := d.2 e.1
  ![(b.1.val : ℤ),(b.2.1.val : ℤ),(b.2.2.1.val : ℤ),(b.2.2.2.val : ℤ), (t : ℤ) - u.val] e.2

private lemma valid_weights (d : Chains t) : Feasible t (values d) := by
  intro i
  have hp := (d.2 i).1.isLt
  have hx := (d.2 i).2.1.isLt
  have hz := (d.2 i).2.2.1.isLt
  have hy := (d.2 i).2.2.2.isLt
  simp [values, -finRotate_apply]
  omega

private lemma block_inj {u v : ℕ} (a b : Block t u v)
    (hp : a.1.val = b.1.val) (hx : a.2.1.val = b.2.1.val)
    (hz : a.2.2.1.val = b.2.2.1.val) (hy : a.2.2.2.val = b.2.2.2.val) : a = b := by
  rcases a with ⟨p,x,z,y⟩
  rcases b with ⟨q,r,s,w⟩
  have h : p = q := Fin.ext hp
  subst q
  have h : x = r := Fin.ext hx
  subst r
  have h : z = s := Fin.ext hz
  subst s
  have h : y = w := Fin.ext hy
  subst w
  rfl

private lemma inj : Function.Injective (values (t:=t)) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ h
  have he : u = v := by
    ext i
    have e := congrFun h (i,4)
    simpa [values] using e
  subst v
  have he : a = b := by
    funext i
    apply block_inj
    · simpa [values] using congrFun h (i,0)
    · simpa [values] using congrFun h (i,1)
    · simpa [values] using congrFun h (i,2)
    · simpa [values] using congrFun h (i,3)
  rw [he]

private lemma surj (f : Edge → ℤ) (h : Feasible t f) : ∃ d : Chains t, values d = f := by
  let u := fun i : Cell => (⟨((t : ℤ) - f (i,4)).toNat, by
    have h' := h i
    omega⟩ : Fin (t+1))
  have hu (i : Cell) : (u i).val = ((t : ℤ) - f (i,4)).toNat := rfl
  have hb (i : Cell) :
      (f (i,0)).toNat < min (u i).val (u (finRotate _ i)).val + 1 := by
    rw [hu, hu]
    have h' := h i
    omega
  have hx (i : Cell) :
      (f (i,1)).toNat < (u i).val - (f (i,0)).toNat + 1 := by
    rw [hu]
    have h' := h i
    omega
  have hz (i : Cell) :
      (f (i,2)).toNat < (u (finRotate _ i)).val - (f (i,0)).toNat + 1 := by
    rw [hu]
    have h' := h i
    omega
  have hy (i : Cell) :
      (f (i,3)).toNat < t + 1 - max (f (i,1)).toNat (f (i,2)).toNat := by
    have h' := h i
    omega
  refine ⟨⟨u,fun i => ⟨⟨_,hb i⟩,⟨_,hx i⟩,⟨_,hz i⟩,⟨_,hy i⟩⟩⟩,?_⟩
  funext e
  rcases e with ⟨i,k⟩
  have h' := h i
  fin_cases k <;> simp [values,hu] <;> omega

theorem count_eq_trace (t : ℕ) : Ehrhart t = (K t ^ 104).trace := by
  let e : Chains t → {x : Edge → ℤ // (fun e => (x e : ℝ)) ∈ (t : ℝ) • polytope} :=
    fun d => ⟨values d,(mem_iff _ _).mpr (valid_weights d)⟩
  have hb : Function.Bijective e := by
    refine ⟨fun a b h => inj (congrArg Subtype.val h),?_⟩
    rintro ⟨f,h⟩
    obtain ⟨d,rfl⟩ := surj f ((mem_iff _ _).mp h)
    exact ⟨d, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective e hb).symm).trans (chains_card t)

#print axioms count_eq_trace
end
end LS
