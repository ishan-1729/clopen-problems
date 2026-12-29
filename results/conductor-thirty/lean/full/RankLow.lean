import Core30
import Mathlib.Tactic.Ring

/-! Apply exact dual vectors on the first fifty coefficients to isolate
each coefficient of a putative relation of weighted degree at most four. -/
namespace C30
noncomputable section
open Finset
open scoped Polynomial

private theorem supported {p : ℚ[X]} {i : I}
    (h : p ≠ 0 → p.natDegree + w i ≤ 4) (e : ℕ) (he : ¬ e + w i ≤ 4) :
    p.coeff e = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  have := h hp
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem split_poly {p : ℚ[X]} {i : I}
    (h : p ≠ 0 → p.natDegree + w i ≤ 4) (y : PowerSeries ℚ) :
    (p : PowerSeries ℚ) * y =
      ∑ e ∈ range 5, PowerSeries.C (p.coeff e) * (PowerSeries.X^e * y) := by
  have hb : p.natDegree < 5 := by
    by_cases hp : p = 0
    · simp [hp]
    have := h hp
    omega
  have he := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
    (p.as_sum_range_C_mul_X_pow' hb)
  change (p : PowerSeries ℚ) =
      Polynomial.coeToPowerSeries.ringHom (∑ e ∈ range 5,
        Polynomial.C (p.coeff e) * Polynomial.X^e) at he
  rw [map_sum] at he
  rw [he, Finset.sum_mul]
  refine sum_congr rfl ?_
  intro e _
  change (((Polynomial.C (p.coeff e) * Polynomial.X^e : ℚ[X]) : PowerSeries ℚ) * y) = _
  rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C, mul_assoc]

theorem low_of_dual (U : I → PowerSeries ℚ)
    (h : ∀ i : I, ∀ d : ℕ, d + w i ≤ 4 → ∃ v : Fin 50 → ℚ,
      ∀ j : I, ∀ e : ℕ, e + w j ≤ 4 →
        (∑ n : Fin 50, (n.val.factorial : ℚ) *
          PowerSeries.coeff n.val (PowerSeries.X ^ e * U j) * v n) =
            if j = i ∧ e = d then 1 else 0) : Low U := by
  intro p hp hrel
  funext i
  ext d
  rw [Pi.zero_apply,Polynomial.coeff_zero]
  by_cases hd : d + w i ≤ 4
  · obtain ⟨v,hv⟩ := h i d hd
    let W (j : I) (e : ℕ) (n : Fin 50) :=
      (n.val.factorial : ℚ) * PowerSeries.coeff n.val (PowerSeries.X ^ e * U j) * v n
    have he (j : I) (e : ℕ) :
        (∑ n, (p j).coeff e * W j e n) =
          if j = i ∧ e = d then (p j).coeff e else 0 := by
      by_cases ht : e + w j ≤ 4
      · unfold W
        rw [← mul_sum,hv j e ht]
        split <;> simp
      · simp [supported (hp j) e ht]
    have hz (n : Fin 50) :
        (∑ j, ∑ e ∈ range 5, (p j).coeff e * W j e n) = 0 := by
      have hs : (∑ j, ∑ e ∈ range 5,
          (p j).coeff e * PowerSeries.coeff n.val (PowerSeries.X^e * U j)) = 0 := by
        have ht := congrArg (PowerSeries.coeff n.val) hrel
        simp only [map_sum,map_zero,fun j => split_poly (hp j) (U j),
          PowerSeries.coeff_C_mul] at ht
        exact ht
      have hzero := congrArg (fun z : ℚ => (n.val.factorial : ℚ) * z * v n) hs
      simp only [Finset.mul_sum,Finset.sum_mul,mul_zero,zero_mul] at hzero
      rw [← hzero]
      refine sum_congr rfl fun j _ => sum_congr rfl fun e _ => ?_
      unfold W
      ring
    have hall := Finset.sum_eq_zero (s := univ) (fun n _ => hz n)
    rw [Finset.sum_comm] at hall
    have swap (j : I) : (∑ n, ∑ e ∈ range 5, (p j).coeff e * W j e n) =
        ∑ e ∈ range 5, if j = i ∧ e = d then (p j).coeff e else 0 := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun e _ => he j e
    have hd' : d < 5 := by omega
    simp only [swap] at hall
    rw [Finset.sum_eq_single i] at hall
    · simpa [hd'] using hall
    · intro j _ hj
      simp [hj]
    · simp
  · exact supported (hp i) d hd

end
end C30
