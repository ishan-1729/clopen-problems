import Prune
import Principal

namespace CDV
open Finset Function Matrix
variable {m N h k n : ℕ} {δ : ℝ} {c : Paint m} {b : Bool}

def assign (hm : 0 < m) (i : Fin N) : Fin m := ⟨i.val % m,Nat.mod_lt _ hm⟩

lemma assign_surj (hm : 0 < m) (hs : m ≤ N) : Surjective (assign (N:=N) hm) := by
  intro x
  exact ⟨⟨x.val,x.isLt.trans_le hs⟩,Fin.ext (Nat.mod_eq_of_lt x.isLt)⟩

def retain (N : ℕ) (hm : 0 < m) (T : Finset (Fin m)) : Finset (Fin N) :=
  univ.filter (fun i => assign hm i ∉ T)

lemma cut_cost (hm : 0 < m) (hs : m ≤ N) (T : Finset (Fin m))
    (hd : 0 < δ) (ht : 2*(T.card:ℝ) ≤ δ*m) :
    ((retain N hm T)ᶜ.card : ℝ) ≤ δ*N := by
  let U := retain N hm T
  let f (i : Fin N) := (assign hm i,i.val/m)
  have hle : Uᶜ.card ≤ (T ×ˢ range (N/m+1)).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have hi' : assign hm i ∈ T := by simpa [U,retain] using hi
      exact mem_product.mpr ⟨hi',mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))⟩
    · intro i _ j _ he
      have e₁ : i.val % m = j.val % m := congrArg (fun x => x.1.val) he
      have e₂ : i.val / m = j.val / m := congrArg Prod.snd he
      apply Fin.ext
      calc
        i.val = i.val%m + m*(i.val/m) := (Nat.mod_add_div _ _).symm
        _ = j.val := by rw [e₁,e₂,Nat.mod_add_div]
  rw [card_product,card_range] at hle
  have hs' : (m:ℝ) * ((N/m:ℕ)+1 : ℝ) ≤ 2*N := by
    have ha : m * (N/m+1) ≤ 2*N := by
      rw [mul_add,mul_one]; have := Nat.mul_div_le N m; omega
    exact_mod_cast ha
  refine (Nat.cast_le (α:=ℝ) |>.mpr hle).trans ?_
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hs' hd.le,
    mul_le_mul_of_nonneg_right ht (show 0 ≤ ((N/m:ℕ):ℝ) + 1 by positivity)]

def Estimate (δ : ℝ) (h m n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (p : V → Fin m),
    n ≤ Fintype.card V → sign M → index M → localPD M p h → (null M : ℝ) < δ * Fintype.card V

theorem control (he : Estimate δ h m n) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hm : 0 < m) (hs : m ≤ N) (hn : 2*n ≤ N)
    (hc : Rect c (h+1) k) (hsize : (3*(h+1)+2)*k ≤ m)
    (ht : 2 * (((2*(h+1)+1)*k:ℕ):ℝ) ≤ δ*m)
    (M : Matrix (Fin N) (Fin N) ℝ)
    (hr : respects M (assign hm) c b) (hz : sign M) (hi : index M) :
    (null M : ℝ) < 2*δ*N := by
  obtain ⟨T,hT,hgood⟩ := prune (assign hm) (assign_surj hm hs) hr hz hi hc hsize
  let U := retain N hm T
  let e := fun i : U => i.val
  have hcost : (Uᶜ.card:ℝ) ≤ δ*N :=
    cut_cost hm hs T hd (by exact le_trans (by gcongr) ht)
  have hu : U.card + Uᶜ.card = N := by rw [card_add_card_compl, Fintype.card_fin]
  have hur : (U.card:ℝ) + Uᶜ.card = N := by exact_mod_cast hu
  have hn' : 2*(n:ℝ) ≤ N := by exact_mod_cast hn
  have hnu : n ≤ Fintype.card U := by
    rw [Fintype.card_coe]
    apply (Nat.cast_le (α:=ℝ)).mp
    nlinarith [show (0:ℝ) ≤ N by positivity]
  have pd : localPD (M.submatrix e e) (assign hm ∘ e) h := by
    intro S hS x hsx hnz
    rw [←lift_form]
    apply hgood S hS
    · intro i hsi
      by_cases hui : i ∈ U
      · simpa [lift0,hui] using hsx ⟨i,hui⟩ hsi
      simp [lift0,hui]
    · intro i hti
      have hui : i ∉ U := by simp [U,retain,hti]
      simp [lift0,hui]
    · intro hz'
      apply hnz
      ext i
      simpa [lift0,i.property] using congrFun hz' i.val
  have hb := he U (M.submatrix e e) (assign hm ∘ e) hnu (lifted_sign hz U) (lifted_index hi U) pd
  rw [Fintype.card_coe] at hb
  have hh : (null M:ℝ) ≤ (null (M.submatrix e e):ℝ) + Uᶜ.card := by exact_mod_cast null_le_cut M U
  nlinarith [show (0:ℝ) ≤ Uᶜ.card by positivity]

end CDV
