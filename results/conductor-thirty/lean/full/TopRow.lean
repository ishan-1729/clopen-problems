import Core30
import Mathlib.Tactic.Ring

namespace C30
noncomputable section
open Finset Polynomial
open scoped Polynomial

/-- The coefficient at an upper bound on degree, allowed to vanish. -/
structure AtTopDeg (n : ℕ) (p : ℚ[X]) (a : ℚ) : Prop where
  bd : p.natDegree ≤ n
  val : p.coeff n = a

namespace AtTopDeg
variable {n m : ℕ} {p q : ℚ[X]} {a b : ℚ}

theorem add (h : AtTopDeg n p a) (k : AtTopDeg n q b) :
    AtTopDeg n (p+q) (a+b) :=
  ⟨natDegree_add_le_of_degree_le h.bd k.bd,by rw [coeff_add,h.val,k.val]⟩

theorem sub (h : AtTopDeg n p a) (k : AtTopDeg n q b) :
    AtTopDeg n (p-q) (a-b) :=
  ⟨(natDegree_sub_le ..).trans (max_le h.bd k.bd),by rw [coeff_sub,h.val,k.val]⟩

theorem scale (h : AtTopDeg n p a) (c : ℚ) : AtTopDeg n (C c * p) (c*a) :=
  ⟨(natDegree_C_mul_le _ _).trans h.bd,by rw [coeff_C_mul,h.val]⟩

theorem shift (h : AtTopDeg n p a) (m : ℕ) : AtTopDeg (n+m) (X^m*p) a := by
  refine ⟨natDegree_mul_le.trans ?_,by rw [coeff_X_pow_mul,h.val]⟩
  rw [natDegree_X_pow,add_comm]
  exact Nat.add_le_add_right h.bd _

theorem euler (h : AtTopDeg n p a) : AtTopDeg n (X * derivative p) (n*a) := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    rintro (_|j) hj
    · omega
    rw [coeff_X_mul,coeff_derivative,coeff_eq_zero_of_natDegree_lt (h.bd.trans_lt hj),zero_mul]
  · cases n with
    | zero => simp
    | succ k => rw [coeff_X_mul,coeff_derivative,h.val,Nat.cast_succ,mul_comm]

theorem weaken (h : AtTopDeg n p a) (hm : n < m) : AtTopDeg m p 0 :=
  ⟨h.bd.trans hm.le,coeff_eq_zero_of_natDegree_lt (h.bd.trans_lt hm)⟩

theorem sum {α : Type*} (s : Finset α) {p : α → ℚ[X]} {a : α → ℚ}
    (h : ∀ i ∈ s, AtTopDeg n (p i) (a i)) :
    AtTopDeg n (∑ i ∈ s, p i) (∑ i ∈ s, a i) :=
  ⟨natDegree_sum_le_of_forall_le _ _ (fun i hi => (h i hi).bd),
    by rw [finsetSum_coeff]; exact sum_congr rfl fun i hi => (h i hi).val⟩

end AtTopDeg

abbrev ScalarSeries := PowerSeries ℚ
def contract (Y : I → ScalarSeries) (p : I → ℚ[X]) : ScalarSeries := ∑ i, (p i : ScalarSeries) * Y i

/-- Clear a power of the variable in the Laurent row representing the series. -/
def RowRep (Y : I → ScalarSeries) (G : ScalarSeries) (d : ℕ) (a : I → ℚ) : Prop :=
  ∃ (l : ℕ) (p : I → ℚ[X]), PowerSeries.X^l * G = contract Y p ∧
    ∀ i, AtTopDeg (d+l) (p i) (a i)

theorem cast_poly_sum {α : Type*} (s : Finset α) (p : α → ℚ[X]) :
    ((∑ i ∈ s, p i : ℚ[X]) : ScalarSeries) = ∑ i ∈ s, (p i : ScalarSeries) := by
  exact map_sum Polynomial.coeToPowerSeries.ringHom _ _

theorem contract_shift (Y : I → ScalarSeries) (p : I → ℚ[X]) (m : ℕ) :
    contract Y (fun i => X^m*p i) = PowerSeries.X^m * contract Y p := by
  simp only [contract,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,mul_sum,mul_assoc]

namespace RowRep
variable {Y : I → ScalarSeries} {G H : ScalarSeries} {d m : ℕ} {a b : I → ℚ}

theorem zero : RowRep Y 0 d (fun _ => 0) := by
  refine ⟨0,fun _ => 0,by simp [contract],fun _ => ⟨by simp,by simp⟩⟩

theorem add (h : RowRep Y G d a) (k : RowRep Y H d b) :
    RowRep Y (G+H) d (fun i => a i + b i) := by
  obtain ⟨l,p,hp,hp'⟩ := h
  obtain ⟨u,q,hq,hq'⟩ := k
  refine ⟨l+u,fun i => X^u*p i + X^l*q i,?_,?_⟩
  · have he : contract Y (fun i => X^u*p i + X^l*q i) =
        contract Y (fun i => X^u*p i) + contract Y (fun i => X^l*q i) := by
      simp only [contract,Polynomial.coe_add,add_mul,sum_add_distrib]
    rw [he,contract_shift,contract_shift,← hp,← hq,pow_add]; ring
  · intro i
    apply AtTopDeg.add
    · rw [← add_assoc]; exact (hp' i).shift u
    · rw [Nat.add_comm l u,← add_assoc]; exact (hq' i).shift l

theorem scale (h : RowRep Y G d a) (c : ℚ) :
    RowRep Y (PowerSeries.C c * G) d (fun i => c*a i) := by
  obtain ⟨l,p,hp,hp'⟩ := h
  refine ⟨l,fun i => C c * p i,?_,fun i => (hp' i).scale c⟩
  rw [mul_left_comm,hp]
  simp only [contract,Polynomial.coe_mul,Polynomial.coe_C,mul_sum,mul_assoc]

theorem xmul (h : RowRep Y G d a) : RowRep Y (PowerSeries.X * G) (d+1) a := by
  obtain ⟨l,p,hp,hp'⟩ := h
  refine ⟨l,fun i => X^1 * p i,?_,?_⟩
  · rw [contract_shift,mul_left_comm,hp,pow_one]
  · intro i
    rw [show d+1+l = d+l+1 by omega]
    exact (hp' i).shift 1

theorem weaken (h : RowRep Y G d a) (hm : d < m) : RowRep Y G m (fun _ => 0) := by
  obtain ⟨l,p,hp,hp'⟩ := h
  exact ⟨l,p,hp,fun i => (hp' i).weaken (by omega)⟩

theorem sum {α : Type*} (s : Finset α) {G : α → ScalarSeries} {a : α → I → ℚ}
    (h : ∀ i ∈ s, RowRep Y (G i) d (a i)) :
    RowRep Y (∑ i ∈ s, G i) d (fun j => ∑ i ∈ s, a i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun k hk => h k (mem_insert_of_mem hk)))

end RowRep
end
end C30
