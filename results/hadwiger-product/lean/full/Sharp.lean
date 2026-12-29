import HBase
import Mathlib.Data.Fintype.Card

open Finset
namespace Hadwiger
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

lemma h_card (G : SimpleGraph V) (S : Finset V) : h G S ≤ S.card := by
  classical
  apply h_le
  intro M hm
  let f (A : M) := (hm.connected _ A.property).nonempty.choose
  have hf (A : M) : f A ∈ A.val := (hm.connected _ A.property).nonempty.choose_spec
  let g (A : M) : S := ⟨f A,hm.contained _ A.property (hf A)⟩
  have hginj : Function.Injective g := by
    intro A B he
    by_contra hn
    have hd := (hm.pairs _ A.property _ B.property (fun e => hn (Subtype.ext e))).1
    have h : f A = f B := congrArg Subtype.val he
    exact disjoint_left.mp hd (hf A) (h.symm ▸ hf B)
  simpa using Fintype.card_le_of_injective g hginj

lemma h_bottom (S : Finset V) : h ⊥ S ≤ 1 := by
  apply h_le
  intro M hm
  apply card_le_one.mpr
  intro A ha B hb
  by_contra hn
  obtain ⟨x,_,y,_,he⟩ := (hm.pairs _ ha _ hb hn).2
  exact he

theorem sharp_upper (S : Finset V) (J : Finset ι) (j : ι) (hj : j ∈ J) :
    let F (i : ι) : SimpleGraph V := if i = j then ⊤ else ⊥
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃! i, i ∈ J ∧ (F i).Adj x y) ∧
      (∏ i ∈ J, h (F i) S) ≤ S.card := by
  intro F
  constructor
  · intro x _ y _ hn
    refine ⟨j,⟨hj,by simp [F, hn]⟩,?_⟩
    rintro i ⟨_,he⟩
    by_contra hi
    simp [F,hi] at he
  · have h' : (∏ i ∈ J.erase j, h (F i) S) ≤ ∏ _i ∈ J.erase j, (1 : ℕ) := by
      apply prod_le_prod
      intro i hi
      have hn := (mem_erase.mp hi).1
      simpa [F,hn] using h_bottom S
    rw [prod_const_one] at h'
    rw [←mul_prod_erase J _ hj]
    simpa using Nat.mul_le_mul (h_card (F j) S) h'

end Hadwiger
