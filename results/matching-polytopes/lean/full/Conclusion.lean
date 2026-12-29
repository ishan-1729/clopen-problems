import Graph
import Degree
import Interpolation

namespace LS
open Polynomial

theorem coefficient (h : ∀ t : ℕ, t ≤ 520 → (K t ^ 104).trace = counts[t]!)
    (P : ℝ[X]) (hd : P.natDegree ≤ 520)
    (he : ∀ t : ℕ, P.eval (t:ℝ) = (Ehrhart t : ℝ)) :
    -89 < P.coeff 1 ∧ P.coeff 1 < -88 := by
  apply slope_range P hd
  intro i hi
  rw [he,count_eq_trace,h i hi]

theorem contradiction_of_table (h : ∀ t : ℕ, t ≤ 520 → (K t ^ 104).trace = counts[t]!) :
    ¬ ∃ P : ℝ[X], (∀ i, 0 ≤ P.coeff i) ∧ ∀ t : ℕ, P.eval (t:ℝ) = (Ehrhart t : ℝ) := by
  rintro ⟨P,hn,he⟩
  have hd := growth_degree P hn (fun i => by rw [he,count_eq_trace])
  exact (not_lt_of_ge (hn 1)) ((coefficient h P hd he).2.trans (by norm_num))

#print axioms LS.coefficient
#print axioms LS.contradiction_of_table
end LS
