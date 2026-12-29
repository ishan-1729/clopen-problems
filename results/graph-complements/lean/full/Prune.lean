import Thin
import Form

namespace CDV
open Finset Function Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
variable {m h k : ℕ} {c : Paint m} {b : Bool}
set_option linter.unusedSectionVars false

def respects (M : Matrix V V ℝ) (p : V → Fin m) (c : Paint m) (b : Bool) : Prop :=
  ∀ i j, p i ≠ p j → (if c (key (p i) (p j)) = b then M i j < 0 else M i j = 0)

def negSet (M : Matrix V V ℝ) (p : V → Fin m) (S : Finset (Fin m)) : Prop :=
  ∃ x : V → ℝ, (∀ i, p i ∉ S → x i = 0) ∧ x ⬝ᵥ (M *ᵥ x) < 0

lemma negSet_nonempty {p : V → Fin m} (S : Finset (Fin m)) (hb : negSet M p S) :
    S.Nonempty := by
  obtain ⟨x,hx,hn⟩ := hb
  by_contra h
  have : x = 0 := funext (fun i => hx i (fun he => h ⟨_,he⟩))
  simp [this] at hn

lemma negSet_touch {p : V → Fin m} (hr : respects M p c b) (hs : sign M) (hi : index M)
    (S T : Finset (Fin m)) (hS : negSet M p S) (hT : negSet M p T) (hd : Disjoint S T) :
    ∃ x ∈ S, ∃ y ∈ T, c (key x y) = b := by
  obtain ⟨x,hsx,hx⟩ := hS
  obtain ⟨y,hty,hy⟩ := hT
  by_contra! h
  apply face hs.1 hi hx hy
  simp only [mulVec,dotProduct,mul_sum]
  refine sum_eq_zero (fun i _ => sum_eq_zero fun j _ => ?_)
  by_cases hsi : p i ∈ S
  · by_cases htj : p j ∈ T
    · have e := hr i j (fun e => disjoint_left.mp hd hsi (e.symm ▸ htj))
      rw [ite_eq_right (h _ hsi _ htj)] at e
      rw [e,zero_mul,mul_zero]
    · rw [hty _ htj,mul_zero,mul_zero]
  · rw [hsx _ hsi,zero_mul]

lemma prune (p : V → Fin m) (sur : Surjective p) (hr : respects M p c b)
    (hs : sign M) (hi : index M) (hc : Rect c (h+1) k)
    (hm : (3*(h+1)+2)*k ≤ m) :
    ∃ T : Finset (Fin m), T.card ≤ (2*(h+1)+1)*k ∧
      ∀ S : Finset (Fin m), S.card ≤ h → ∀ x : V → ℝ,
        (∀ i, p i ∉ S → x i = 0) → (∀ i, p i ∈ T → x i = 0) →
        x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x) := by
  obtain ⟨D,hD,hgood⟩ := thin hc b (negSet M p) negSet_nonempty (negSet_touch hr hs hi)
  obtain ⟨T,hT,hsub,hpl⟩ := plenty hc (by omega) b D (by nlinarith)
  refine ⟨T,by nlinarith,?_⟩
  intro S hS x hSx hTx hne
  obtain ⟨i,hxi : x i ≠ 0⟩ := Function.ne_iff.mp hne
  obtain ⟨y,hyD,hyS,hedge⟩ := hpl (p i) (fun h => hxi (hTx i h)) S (by omega)
  obtain ⟨j,rfl⟩ := sur y
  have his : p i ∈ S := Classical.byContradiction fun h => hxi (hSx _ h)
  have hji : p j ≠ p i := fun he => hyS (he.symm ▸ his)
  have e := hr i j hji.symm
  rw [ite_eq_left hedge] at e
  refine strong hs hxi (hSx j hyS) (by rw [hs.1.apply]; exact e) ?_
  intro v hv
  by_contra! hn
  let U := insert (p j) (S \ D)
  have hdu : Disjoint U D := disjoint_left.mpr (by
    intro z hz hzD
    rcases mem_insert.mp hz with e'|hz
    · exact hyD (e' ▸ hzD)
    · exact (mem_sdiff.mp hz).2 hzD)
  have hcu : U.card ≤ h+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card sdiff_subset |>.trans hS) 1)
  refine hgood U hcu hdu ⟨v,?_,hn⟩
  intro a ha
  apply hv a
  · by_cases hm : p a ∈ D
    · exact hTx a (hsub hm)
    exact hSx a (fun hsa => ha (mem_insert_of_mem (mem_sdiff.mpr ⟨hsa,hm⟩)))
  · exact fun he => ha (by rw [he]; exact mem_insert_self _ _)

end CDV
