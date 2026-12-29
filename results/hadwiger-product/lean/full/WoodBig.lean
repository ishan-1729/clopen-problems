import WoodLarge
import KtMinor45.Red2Base
import KtMinor45.Core

namespace KtMinor45

private theorem log_upper {x : ℝ} (hx : 0 < x) (hu : x ≤ 61/10) :
    Real.log x ≤ 19/10 := by
  rw [Real.log_le_iff_le_exp hx]
  calc
    x ≤ 61/10 := hu
    _ ≤ ((19/320 : ℝ) + 1)^32 := by norm_num
    _ ≤ (Real.exp (19/320))^32 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
    _ = Real.exp (19/10) := by rw [←Real.exp_nat_mul]; norm_num

/-- A sufficient nonlinear threshold for the second reduction. -/
private theorem quadratic_cond (a : ℕ) (ha : 2500 ≤ a) :
    Cond1 ((a:ℝ)/2) (↑(a/6 : ℕ) + 1/2) := by
  have ha' : (2500:ℝ) ≤ a := by exact_mod_cast ha
  have h₁ : (a:ℝ) ≤ 6 * (↑(a/6 : ℕ) : ℝ) + 5 := by exact_mod_cast (show a ≤ 6 * (a/6) + 5 by omega)
  have h₂ : 6 * (↑(a/6 : ℕ) : ℝ) ≤ a := by exact_mod_cast (show 6 * (a/6) ≤ a by omega)
  let r : ℝ := (↑(a/6 : ℕ) : ℝ) + 1/2
  have hr : 0 < r := by dsimp only [r]; positivity
  refine ⟨hr,by linarith,?_⟩
  have hlog := log_upper (x := (2 * ((a:ℝ)/2) + 1) / r) (by positivity)
    (by rw [div_le_iff₀ hr]; unfold r; linarith)
  have hmul := mul_le_mul_of_nonneg_left hlog hr.le
  unfold f
  unfold r at hmul
  linarith

theorem quadratic_minor {X : Type*} [Fintype X] (G : SimpleGraph X)
    (h : ℕ) (hh : 50 ≤ h) (hd : (↑(h*h : ℕ) : ℝ)/2 ≤ density G) :
    HasKMinor G (h+1) := by
  classical
  have ha : 2500 ≤ h*h := by nlinarith
  let c := (↑(h*h : ℕ) : ℝ)/2
  obtain ⟨W, instW, eqW, G₁, decW, z, -, hv1, hv2, hδ, hK₁⟩ :=
    lemma_red1 G c (by unfold c; positivity) hd
  obtain ⟨Y, instY, eqY, J, decY, u, -, hn, hdeg, hv, hK₂⟩ :=
    lemma_red2_cond1 (h*h/6) (by omega) c (quadratic_cond _ ha)
      (G₁.induce (G₁.neighborSet z)) hv1 hv2 hδ
  obtain ⟨k,L,hkl⟩ := largeAdmissible h hh (↑(h*h : ℕ)) (by omega)
  have hsize : (Fintype.card (J.neighborSet u) : ℤ) ≤ ↑(h*h : ℕ) := by
    have : (Fintype.card (J.neighborSet u) : ℝ) ≤ (↑(h*h : ℕ) : ℝ) := by
      unfold c at hv; linarith
    exact_mod_cast this
  have hsmall := lemma_core (h-1) (by omega) _ _ k L hkl
    (J.induce (J.neighborSet u)) hn hsize hdeg
  have hmid := hK₂ (h-1) (by omega) hsmall
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at hmid
  exact hK₁ h (by omega) hmid

end KtMinor45
