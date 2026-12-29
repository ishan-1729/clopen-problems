import PackedDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace C30.Pk
open Finset Matrix
variable {n m k : ℕ}

theorem of_every {x : Fin n → Bool} (h : every x = true) (i : Fin n) : x i = true := by
  suffices ∀ d, test x d = true → i.val < d → x i = true from this n h i.isLt
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [test, Bool.and_eq_true]
    rintro ⟨hd,hj⟩ hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hd'|hd'
    · exact ih hd hd'
    · subst d
      simpa [fetch, i.isLt] using hj

theorem of_bounded {X : ZM n m} {a : ℤ} (h : bounded X a = true) (i : Fin n) (j : Fin m) :
    |X i j| ≤ a := of_decide_eq_true (of_every (of_every h i) j)

theorem dot_eq (x y : Fin n → ℤ) : dot x y n = x ⬝ᵥ y := by
  have ds (l : ℕ) : dot x y l = ∑ i ∈ range l, fetch x 0 i * fetch y 0 i := by
    induction l with
    | zero => simp [dot]
    | succ l ih => rw [dot, sum_range_succ, ih]
  rw [ds, ← Fin.sum_univ_eq_sum_range]
  simp [fetch, dotProduct]

theorem act_eq (X : ZM n m) (y : Fin m → ℤ) : act X y = X *ᵥ y :=
  funext fun i => dot_eq (X i) y

theorem vecpow_eq (X : ZM n n) (R : ℤ) (d : ℕ) : vecpow X R d = X^d *ᵥ rad R := by
  induction d with
  | zero => simp [vecpow]
  | succ d ih => rw [vecpow, act_eq, ih, mulVec_mulVec, pow_succ']

theorem radix_zero (R : ℤ) (x : Fin n → ℤ) (hx : ∀ i, |x i| < R)
    (h : x ⬝ᵥ rad R = 0) (i : Fin n) : x i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let y : Fin n → ℤ := fun j => x j.succ
    have he : x 0 + (y ⬝ᵥ rad R) * R = 0 := by
      simpa [dotProduct, Fin.sum_univ_succ, rad, y, pow_succ, sum_mul, mul_assoc] using h
    have hx0 := abs_lt.mp (hx 0)
    have hy : y ⬝ᵥ rad R = 0 := by
      by_contra h'
      rcases lt_or_gt_of_ne h' with hl | hl
      · have hl' : y ⬝ᵥ rad R ≤ -1 := by omega
        nlinarith
      · have hl' : 1 ≤ y ⬝ᵥ rad R := by omega
        nlinarith
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [hy] using he
    · exact ih y (fun t => hx t.succ) hy j

theorem matrix_zero {X : ZM n m} {R : ℤ} (hb : ∀ i j, |X i j| < R)
    (h : X *ᵥ rad R = 0) : X = 0 := by
  ext i j
  exact radix_zero R (X i) (hb i) (congrFun h i) j

theorem abs_mul_bound {X : ZM n k} {Y : ZM k m} {a b : ℤ} (ha : 0 ≤ a)
    (hX : ∀ i j, |X i j| ≤ a) (hY : ∀ i j, |Y i j| ≤ b) (i : Fin n) (j : Fin m) :
    |(X * Y) i j| ≤ k*a*b := by
  rw [mul_apply]
  calc
    _ ≤ ∑ l, |X i l * Y l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin k, a*b := sum_le_sum fun l _ => by
      rw [abs_mul]
      exact mul_le_mul (hX i l) (hY l j) (abs_nonneg _) ha
    _ = _ := by simp [mul_assoc]

theorem of_prod {X : ZM n k} {Y : ZM k m} {Z : ZM n m} {a b c : ℤ}
    (h : prod X Y Z a b c = true) : X*Y = Z := by
  simp only [prod, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha, _hb⟩, _hc⟩, hX⟩, hY⟩, hZ⟩, hh⟩ := h
  apply sub_eq_zero.mp
  apply matrix_zero (R:=k*a*b+c+1)
  · intro i j
    rw [Matrix.sub_apply]
    have h1 := abs_mul_bound ha (of_bounded hX) (of_bounded hY) i j
    have h2 := of_bounded hZ i j
    exact lt_of_le_of_lt (abs_sub _ _) (by omega)
  · rw [sub_mulVec, sub_eq_zero]
    have ht : act X (act Y (rad (k*a*b+c+1))) = act Z (rad (k*a*b+c+1)) :=
      funext fun i => eq_of_beq (of_every hh i)
    simpa only [act_eq, mulVec_mulVec] using ht

def Q (X : ZM n m) : Matrix (Fin n) (Fin m) ℚ := Matrix.of fun i j => (X i j : ℚ)

theorem Q_mul (X : ZM n k) (Y : ZM k m) : Q (X * Y) = Q X * Q Y := by
  ext i j
  simp [Q, mul_apply]

theorem Q_one : Q (1 : ZM n n) = 1 := by
  ext i j
  simp [Q, one_apply, apply_ite]

theorem Q_pow (X : ZM n n) (d : ℕ) : Q (X^d) = Q X ^ d := by
  induction d with
  | zero => simp [Q_one]
  | succ d ih => rw [pow_succ, Q_mul, ih, pow_succ]

theorem Q_zero : Q (0 : ZM n m) = 0 := by ext; simp [Q]

theorem Q_diag (n : ℕ) (c : ℤ) : Q (diag n c) = (c : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  ext i j
  by_cases hij : i = j <;> simp [diag, Q, one_apply, hij]

theorem Q_H : Q H = (640 : ℚ) • A := by
  ext i j
  simp [Q, H, A, N]
  ring

theorem Q_J : Q J = (640 : ℚ) • (B + (4:ℕ) • (1 : Mat)) := by
  ext i j
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply]
  by_cases hij : i = j <;> simp [Q, J, B, N, one_apply, hij] <;> ring

end C30.Pk
