import Bridge.SegreVojta

/-!
The critical two-block surface. In the equal length two case the
inequality k + l < k*l used to prove finiteness in the longer-block
argument is false. Instead we keep the full truncated inequality and
count the remaining norm equations.
-/
noncomputable section
namespace Bridge.Pairs

open CategoryTheory Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open Erdos931
open scoped Classical

private theorem lower_height {h : P1Q → ℝ} {B : ℝ}
    (hb : ∀ a : ℤ, |h (pt1 a).support - Real.log (max 1 ‖a‖)| ≤ B)
    (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - B ≤ h (pt1 ((n+2-1:ℕ):ℤ)).support := by
  have e := (abs_le.mp (hb ((n+2-1:ℕ):ℤ))).1
  have hnorm : (n:ℝ) ≤ max 1 ‖((n+2-1:ℕ):ℤ)‖ := by
    rw [Int.norm_eq_abs, Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact le_max_of_le_right (by exact_mod_cast (show n ≤ n+2-1 by omega))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  linarith [Real.log_le_log hn' hnorm]

/-- The arithmetic inequality on the open surface, with the true exceptional locus. -/
theorem surface_log :
    ∃ (Z : Set P1ProdQ) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ markedDivisor 2 2 ⊆ Z ∧
    ∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
      (blockProd 2 x).primeFactors = (blockProd 2 y).primeFactors →
      (ptOfEnds 2 2 x y).support ∉ Z →
      (999/1000:ℝ)*(Real.log x+Real.log y) ≤
        Real.log (rad (blockProd 2 x):ℝ) + C := by
  obtain ⟨h, hh, B, hb⟩ := exists_weilHeight_O1
  let H : P1ProdQ → ℝ := fun z => h (p1 z) + h (p2 z)
  have hhA : IsWeil segreAmple H := (hh.pull p1).mul (hh.pull p2)
  have hhK : IsWeil (logCanonical π (markedDivisor 2 2)) H := by
    have e := logCanonical_P1ProdQ (k:=2) (l:=2) (by decide) (by decide)
    norm_num at e
    exact hhA.iso e.symm
  obtain ⟨Z, hz, hn, hd, C, hV⟩ :=
    closedPointTruncatedBound π (markedDivisor 2 2) (markedDivisor_nc 2 2)
      prodModel segreAmple big_segreAmple H H hhK hhA 1 le_rfl (1/1000) (by norm_num)
  refine ⟨Z, logDiscr ℚ + C + 999/500*B, hz, hn, hd, ?_⟩
  intro x y hx hy he hZ
  have hvoj := hV (ptOfEnds 2 2 x y) hZ (by simp)
  have hcount := count_markedDivisor_le (k:=2) (l:=2) (by decide) (by decide) hx hy he
  have hlo : Real.log x + Real.log y - 2*B ≤ H (ptOfEnds 2 2 x y).support := by
    unfold H
    rw [← Scheme.pt.support_pt, ← Scheme.pt.support_pt, ptOfEnds, p1_pt_ptOfInts, p2_pt_ptOfInts]
    linarith [lower_height hb x hx, lower_height hb y hy]
  linarith only [hvoj, hcount, hlo]

theorem surface :
    ∃ (Z : Set P1ProdQ) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ 0 < C ∧
    ∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
      (blockProd 2 x).primeFactors = (blockProd 2 y).primeFactors →
      (ptOfEnds 2 2 x y).support ∉ Z →
      ∀ X : ℝ, (x:ℝ) ≤ X → (y:ℝ) ≤ X →
      (x:ℝ)*y ≤ (C*X^((500:ℝ)⁻¹))*(rad (blockProd 2 x):ℝ) := by
  obtain ⟨Z,C,hz,hn,_,h⟩ := surface_log
  refine ⟨Z,Real.exp C,hz,hn, Real.exp_pos _,?_⟩
  intro x y hx hy he ho X hxX hyX
  have px : 0 < (x:ℝ) := by exact_mod_cast hx
  have py : 0 < (y:ℝ) := by exact_mod_cast hy
  have pX := px.trans_le hxX
  have pr : 0 < (rad (blockProd 2 x):ℝ) := by
    unfold rad
    exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul px.ne' py.ne',Real.log_mul (by positivity) pr.ne',
      Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_rpow pX]
  linarith [h x y hx hy he ho, Real.log_le_log px hxX,Real.log_le_log py hyX]

end Bridge.Pairs
#print axioms Bridge.Pairs.surface
