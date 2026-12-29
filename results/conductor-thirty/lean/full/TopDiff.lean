import TopRow
namespace C30
noncomputable section
open Finset Polynomial
open scoped Polynomial

def rightA (a : I → ℚ) (j : I) : ℚ := ∑ i, A i j * a i
private def nxt (l : ℕ) (p : I → ℚ[X]) (j : I) : ℚ[X] :=
  X^8 * (X * derivative (p j) - C (l:ℚ) * p j) +
    ∑ i, ∑ k ∈ range 10, X^(9-k) * (C (N k i j) * p i)

private theorem nxt_top {n : ℕ} {a : I → ℚ} {p : I → ℚ[X]}
    (hp : ∀ i, AtTopDeg n (p i) (a i)) (l : ℕ) (j : I) :
    AtTopDeg (n+9) (nxt l p j) (rightA a j) := by
  have hl := ((((hp j).euler).sub ((hp j).scale l)).shift 8).weaken
    (show n+8 < n+9 by omega)
  have term (i : I) (k : ℕ) (_ : k ∈ range 10) :
      AtTopDeg (n+9) (X^(9-k) * (C (N k i j) * p i))
        (if k = 0 then A i j * a i else 0) := by
    have he := ((hp i).scale (N k i j)).shift (9-k)
    split
    · rename_i h; subst k; exact he
    · exact he.weaken (by omega)
  have hr (i : I) : AtTopDeg (n+9) (∑ k ∈ range 10, X^(9-k) * (C (N k i j) * p i))
      (A i j * a i) := by
    simpa only [sum_ite_eq',mem_range,show 0 < 10 by decide,ite_true] using
      AtTopDeg.sum (range 10) (term i)
  simpa only [nxt,rightA,zero_add] using hl.add (AtTopDeg.sum univ (fun i _ => hr i))

private theorem clear_diff (l : ℕ) (G : ScalarSeries) :
    PowerSeries.X^(l+9) * PowerSeries.derivative G =
      PowerSeries.X^9 * PowerSeries.derivative (PowerSeries.X^l * G) -
      PowerSeries.X^8 * (PowerSeries.C (l:ℚ) * (PowerSeries.X^l * G)) := by
  rw [Derivation.leibniz,PowerSeries.derivative_pow,PowerSeries.derivative_X,map_natCast]
  simp only [smul_eq_mul]
  cases l with
  | zero => simp
  | succ l =>
    rw [Nat.succ_sub_one,pow_add,pow_succ]
    ring

private theorem nxt_rule {Y : I → ScalarSeries} (hr : Raw Y) (l : ℕ) (p : I → ℚ[X]) :
    PowerSeries.X^9 * PowerSeries.derivative (contract Y p) -
      PowerSeries.X^8 * (PowerSeries.C (l:ℚ) * contract Y p) = contract Y (nxt l p) := by
  unfold Raw at hr
  have h : (∑ j, (p j : ScalarSeries) * (PowerSeries.X^9 * PowerSeries.derivative (Y j))) =
      ∑ j, ∑ i, ∑ k ∈ range 10, PowerSeries.X^(9-k) *
        (PowerSeries.C (N k i j) * (p i : ScalarSeries)) * Y j := by
    simp_rw [hr,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  unfold contract
  rw [map_sum]
  simp only [nxt,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_pow,
    Polynomial.coe_X,Polynomial.coe_C,cast_poly_sum,Derivation.leibniz,smul_eq_mul,
    PowerSeries.derivative_coe,mul_add,add_mul,sum_add_distrib,mul_sum,sum_mul]
  rw [show (∑ i, PowerSeries.X^9 * ((p i : ScalarSeries) * PowerSeries.derivative (Y i))) =
      ∑ j, ∑ i, ∑ k ∈ range 10, PowerSeries.X^(9-k) *
        (PowerSeries.C (N k i j) * (p i : ScalarSeries)) * Y j from
        (sum_congr rfl fun _ _ => mul_left_comm ..).trans h]
  rw [add_sub_assoc,add_comm]
  refine congrArg (· + _) ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem RowRep.diff {Y : I → ScalarSeries} {d : ℕ} {G : ScalarSeries} {a : I → ℚ} (hr : Raw Y)
    (h : RowRep Y G d a) : RowRep Y (PowerSeries.derivative G) d (rightA a) := by
  obtain ⟨l,p,hp,hp'⟩ := h
  refine ⟨l+9,nxt l p,?_,?_⟩
  · rw [clear_diff,hp,nxt_rule hr]
  · rw [← add_assoc]
    exact nxt_top hp' l

end
end C30
