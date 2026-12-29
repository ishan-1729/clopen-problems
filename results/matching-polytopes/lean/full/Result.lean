import Conclusion
import VerifyTable

namespace LS
open Polynomial

/-- The sign for every interpolant of degree at most 520. -/
theorem negative_linear_coefficient (P : ℝ[X]) (hd : P.natDegree ≤ 520)
    (he : ∀ i : ℕ, i ≤ 520 → P.eval (i:ℝ) = (Ehrhart i : ℝ)) :
    -89 < P.coeff 1 ∧ P.coeff 1 < -88 := by
  apply slope_range P hd
  intro i hi
  rw [he i hi,count_eq_trace,exact_count i hi]

/-- A simple bipartite graph, specified by its two endpoint maps, for which
the lattice counts of the full matching polytope have no polynomial with
nonnegative coefficients. No degree or interpolation hypothesis is needed. -/
theorem li_shao :
    Function.Injective (fun e => (left e,right e)) ∧
    ¬ ∃ P : ℝ[X], (∀ i, 0 ≤ P.coeff i) ∧
      ∀ t : ℕ, P.eval (t:ℝ) = (Ehrhart t : ℝ) :=
  ⟨simple,contradiction_of_table exact_count⟩

end LS
