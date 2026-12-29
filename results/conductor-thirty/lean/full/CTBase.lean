import IBP
import CTScale

namespace C30
open PowerSeries

private theorem Y_zero : Y 0 = expWalk 0 := by
  unfold Y
  apply congrArg expWalk
  funext i j
  have h : ∀ i j, state (basisIndex 0) i j = 0 := by decide +kernel
  exact h i j

theorem egf (n : ℕ) : coeff n period = (n.factorial : ℚ) * coeff n (Y 0) := by
  rw [Y_zero]
  simp only [period, expWalk, coeff_mk]
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem initial : Initial (scaled Y) := by
  intro i
  by_cases h : i = 0
  · simp [scaled,h,weight_zero,Y_zero,expWalk,walk]
  simp [scaled,h,coeff_zero_eq_constantCoeff,zero_pow (weight_pos i h).ne']

end C30
