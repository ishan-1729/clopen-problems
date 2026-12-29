import Numeric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log

namespace Hadwiger

def rest (a b : ℕ) : ℕ := if b < 16 then bound b else a*b

theorem bound_sq (h : ℕ) : bound h ≤ h*h := by
  by_cases hh : h < 50
  · have hc : ∀ j : Fin 50, bound j ≤ j.val*j.val := by decide +kernel
    exact hc ⟨h,hh⟩
  · simp [bound,hh]

private def cut (D : ℕ) := if D = 16 then 31 else D
private def bits (D : ℕ) := (cut D).log2 + 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
private theorem check_small :
    ∀ a b : Fin 16, ∀ H : Fin 51,
      4 ≤ a.val → 4 ≤ b.val → b.val ≤ a.val → a.val+b.val < 20 →
      3*a.val < H.val →
      let q := H.val*a.val*b.val
      let D := bound a + bound b
      let d := cut D
      (H.val < 50 ∧ bound H + D < q) ∨
        (D ≤ 2*d ∧ d < 2^bits D ∧
         2*d*(3*d+(H.val+1)*(bits D+1)) + q*D ≤ q*(2*d)) := by
  decide +kernel

private lemma rescale (D d l H K a b n : ℕ) (hp : 0 < K) (hK : K ≤ H) (hD : D ≤ 2*d)
    (hn : H*a*b ≤ n)
    (h : 2*d*(3*d+(K+1)*(l+1)) + K*a*b*D ≤ K*a*b*(2*d)) :
    2*d*(3*d+(H+1)*(l+1)) + n*D ≤ n*(2*d) := by
  apply Nat.le_of_mul_le_mul_left _ hp
  have h1 := Nat.mul_le_mul_left (2*d*(3*d+l+1)) hK
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hn
  rw [hw]
  have h2 := Nat.mul_le_mul_left (K*w) hD
  nlinarith only [h1,Nat.mul_le_mul_left H h,h2]

private lemma pow_bound (l : ℕ) (hl : 10 ≤ l) :
    (2*l+1)^2 < 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ 2 l]
    nlinarith

private lemma wide (H a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (hH : 3*a < H)
    (hs : 20 ≤ a+b) :
    let D := a*(a+b)
    let l := (a+b)/2
    D < 2^l ∧ 2*(3*D+(H+1)*(l+1)) ≤ H*a*b := by
  intro D l
  have h1 : 2*l ≤ a+b := by unfold l; omega
  have h2 : a+b ≤ 2*l+1 := by unfold l; omega
  have h3 : 4*(a+b) ≤ a*b+16 := by nlinarith
  have h4 : 12 ≤ H := by omega
  refine ⟨?_,?_⟩
  · apply lt_of_le_of_lt _ (pow_bound l (by unfold l; omega))
    rw [pow_two]
    exact Nat.mul_le_mul (by omega : a ≤ 2*l+1) h2
  · unfold D
    have ht : a+b+2+18*H ≤ H*(a+b) := by
      nlinarith [Nat.mul_le_mul (show 12 ≤ H by omega) (show 2 ≤ a+b-18 by omega),
        Nat.mul_le_mul_left H (show 20 ≤ a+b by omega)]
    nlinarith only [ht,Nat.mul_le_mul_left H h3,Nat.mul_le_mul_left (H+1) h1,
      Nat.mul_le_mul_right (a+b) hH.le]

theorem estimates_equal (H a b n : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (hH : a ≤ H)
    (hle : b < 16 → b ≤ a) (hn : H*a*b ≤ n) :
    bound H + (bound a + rest a b) < n ∨ ∃ d l : ℕ, d < 2^l ∧
      2*d*(3*d+(H+1)*(l+1)) + n*(bound a + rest a b) ≤ n*(2*d) := by
  have hr : rest a b ≤ a*b := by
    unfold rest
    split
    · rename_i hb'
      exact (bound_sq b).trans (Nat.mul_le_mul_right b (hle hb'))
    · exact le_rfl
  have hd : bound a + rest a b ≤ a*(a+b) := by nlinarith [bound_sq a]
  by_cases hs : H ≤ 3*a
  · left
    have h4 : 4*a ≤ a*H := by nlinarith
    have ht : a*b + 4*H*a ≤ H*a*b + 4*a := by
      nlinarith [Nat.mul_le_mul_left a (show b+4*H ≤ H*b+4 by nlinarith)]
    nlinarith [bound_sq H]
  by_cases hwide : 20 ≤ a+b
  · right
    obtain ⟨h1,h2⟩ := wide H a b ha hb (by omega) hwide
    refine ⟨a*(a+b),(a+b)/2,h1,?_⟩
    have h3 := Nat.mul_le_mul_left (a*(a+b)) (h2.trans hn)
    nlinarith only [h3,Nat.mul_le_mul_left n hd]
  have ha' : a < 16 := by omega
  have hb' : b < 16 := by omega
  have hcheck := check_small ⟨a,ha'⟩ ⟨b,hb'⟩ ⟨min H 50, by omega⟩ ha hb (hle hb')
    (by dsimp; omega) (by dsimp; omega)
  dsimp only at hcheck
  rw [rest,ite_eq_left hb']
  rcases hcheck with ⟨hlt,he⟩|⟨ht,hcut,hcost⟩
  · left
    rw [show min H 50 = H by omega] at he
    exact he.trans_le hn
  · exact Or.inr ⟨_,_,hcut,rescale _ _ _ _ (min H 50) a b n (by omega) (by omega)
      ht hn hcost⟩

/-- The same estimates for the strict counterexample threshold. -/
theorem estimates (H a b n : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (hH : a ≤ H)
    (hle : b < 16 → b ≤ a) (hn : H*a*b < n) :
    bound H + (bound a + rest a b) < n ∨ ∃ d l : ℕ, d < 2^l ∧
      2*d*(3*d+(H+1)*(l+1)) + n*(bound a + rest a b) ≤ n*(2*d) :=
  estimates_equal H a b n ha hb hH hle hn.le

end Hadwiger
