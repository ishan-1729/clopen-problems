import Reduced30
import Mathlib.Tactic.Ring

/-! Stability of polynomial relations under the Euler connection and
the two highest weighted coefficients of the resulting row. -/
namespace C30
noncomputable section
open Finset Polynomial Matrix
attribute [local irreducible] M N w

def delta (q : Row) : Row := fun j => X * derivative (q j) + ∑ i, q i * M i j

theorem delta_rel {U : I → PowerSeries ℚ} {q : Row} (hs : Scaled U) (hr : rel U q) :
    rel U (delta q) := by
  have hc (p : Row) : ((∑ i, p i : ℚ[X]) : PowerSeries ℚ) =
      ∑ i, (p i : PowerSeries ℚ) := map_sum Polynomial.coeToPowerSeries.ringHom p univ
  have ht : (∑ j, ∑ i, (q i : PowerSeries ℚ) * (M i j : PowerSeries ℚ) * U j) =
      ∑ i, PowerSeries.X * ((q i : PowerSeries ℚ) * PowerSeries.derivative (U i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,hs i,mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc ..
  unfold rel at hr ⊢
  calc
    _ = PowerSeries.X * PowerSeries.derivative (∑ i, (q i : PowerSeries ℚ) * U i) := by
      rw [map_sum]
      simp only [delta,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_X,hc,
        Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_coe,mul_add,add_mul,
        sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
      rw [add_comm]
      refine congrArg₂ (· + ·) ht ?_
      exact sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hr,map_zero,mul_zero]

theorem delta_zero (q : Row) : val0 (delta q) = val0 q ᵥ* Mcoef 0 := by
  funext j
  simp only [val0,delta,coeff_add,coeff_X_mul_zero,zero_add,finsetSum_coeff]
  change _ = ∑ i, (q i).coeff 0 * (M i j).coeff 0
  simp only [coeff_zero_eq_eval_zero,eval_mul]

private theorem euler_weight (p : ℚ[X]) (m : ℕ) :
    (X * derivative p + p * C (m : ℚ)) * X^m = X * derivative (p * X^m) := by
  rw [derivative_mul,derivative_X_pow]
  cases m with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one,pow_succ]; ring

/-- The diagonal weight cancels the derivative of the weight factor. -/
private theorem delta_lift (q : Row) (j : I) :
    delta q j * X^w j = X * derivative (q j * X^w j) +
      ∑ i, ∑ k ∈ range 10,
        q i * (C (N k i j) * X^(1+w i-(w j+k))) * X^w j := by
  unfold delta M
  simp only [mul_add,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,
    sum_add_distrib,Finset.mul_sum]
  rw [← add_assoc,add_mul,euler_weight]
  simp only [sum_mul]

private theorem delta_coeff
    (hw : ∀ (i j : I) (k : ℕ), 1+w i < w j+k → N k i j=0)
    (q : Row) (s : ℕ) (j : I) :
    term (delta q) (s+1) j =
      ((s+1 : ℕ) : ℚ) * term q (s+1) j +
        ∑ i, ∑ k ∈ range 10, term q (s+k) i * N k i j := by
  unfold term
  rw [delta_lift,coeff_add,coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm,finsetSum_coeff]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  rw [finsetSum_coeff]
  refine sum_congr rfl ?_
  intro k _
  by_cases h : 1+w i < w j+k
  · simp [hw i j k h]
  have he : q i * (C (N k i j) * X^(1+w i-(w j+k))) * X^w j =
      q i * X^(1+w i-k) * C (N k i j) := by
    rw [show 1+w i-k = (1+w i-(w j+k))+w j by omega,pow_add]
    ring
  simp only [he,coeff_mul_C,coeff_mul_X_pow',
    show 1+w i-k ≤ s+1 ↔ w i ≤ s+k by omega,
    show s+1-(1+w i-k) = s+k-w i by omega]

theorem delta_bd {q : Row} {n : ℕ}
    (hw : ∀ (i j : I) (k : ℕ), 1+w i < w j+k → N k i j=0)
    (hb : bound q n) (hn : 4 < n) :
    bound (delta q) (n+1) ∧
      term (delta q) (n+1) = term q n ᵥ* A ∧
      term (delta q) n = (n:ℚ) • term q n + term q n ᵥ* B + term q (n-1) ᵥ* A := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|s) h
    · omega
    funext j
    rw [delta_coeff hw,hb _ (by omega),Pi.zero_apply,mul_zero,zero_add]
    refine sum_eq_zero ?_
    intro i _
    refine sum_eq_zero ?_
    intro k _
    rw [hb _ (by omega),Pi.zero_apply,zero_mul]
  · funext j
    rw [delta_coeff hw,hb _ (by omega),Pi.zero_apply,mul_zero,zero_add]
    change _ = ∑ i, term q n i * A i j
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single 0]
    · rfl
    · intro k _ hk
      rw [hb _ (by omega),Pi.zero_apply,zero_mul]
    · simp
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    funext j
    rw [delta_coeff hw,Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_assoc]
    congr 1
    change _ = (∑ i, term q (s+1) i * N 1 i j) + ∑ i, term q s i * N 0 i j
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range_succ',sum_range_succ']
    have hz : ∑ k ∈ range 8, term q (s+(k+1+1)) i * N (k+1+1) i j = 0 := by
      refine sum_eq_zero ?_
      intro k _
      rw [hb _ (by omega),Pi.zero_apply,zero_mul]
    rw [hz,zero_add]
    rfl

end
end C30
