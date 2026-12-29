import Shift30

/-! Leading row of a polynomial differential operator after Borel transformation. -/
noncomputable section
namespace C30
open Finset Polynomial

/-- A common power of the variable clears all the weights. -/
theorem independent_of_scaled {Y : I → ScalarSeries} (hind : Independent (scaled Y)) :
    Independent Y := by
  intro p hp
  let b := ∑ i, w i
  let q : I → ℚ[X] := fun i => X^(b-w i) * p i
  have hq : q = 0 := by
    apply hind
    rw [← mul_zero (PowerSeries.X^b : ScalarSeries), ← hp, Finset.mul_sum]
    refine sum_congr rfl ?_
    intro i _
    have h : w i ≤ b := single_le_sum (f := w) (fun i _ => Nat.zero_le _) (mem_univ i)
    simp only [q,scaled,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
    calc
      _ = (PowerSeries.X ^ (b-w i) * PowerSeries.X ^ w i) * ((p i : ScalarSeries) * Y i) := by ring
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel h]
  funext i
  have h : X^(b-w i) * p i = 0 := congrFun hq i
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ X_ne_zero)

theorem RowRep.eq_zero {Y : I → ScalarSeries} {d : ℕ} {a : I → ℚ}
    (hind : Independent Y) (hr : RowRep Y 0 d a) : a = 0 := by
  obtain ⟨l,p,hp,ha⟩ := hr
  rw [mul_zero] at hp
  have h := hind p hp.symm
  funext i
  rw [← (ha i).val,h,Pi.zero_apply,coeff_zero,Pi.zero_apply]

/-- Clear the shift by b before taking the leading row. -/
def symbolRow (p : ℚ[X]) (b r : ℕ) (j : I) : ℚ :=
  ∑ k ∈ range (b+1), p.coeff k * rowPow (b-k+2*r) j

theorem poly_row {Y : I → ScalarSeries} {F : ScalarSeries} (hr : Raw Y)
    (he : ∀ n : ℕ, PowerSeries.coeff n F = (n.factorial : ℚ) * PowerSeries.coeff n (Y 0))
    (p : ℚ[X]) (b r : ℕ) (hb : p.natDegree ≤ b) :
    RowRep Y (liftE b ((p : ScalarSeries) * PowerSeries.derivative^[r] F)) r (symbolRow p b r) := by
  rw [liftE_poly _ p b hb]
  exact RowRep.sum (range (b+1)) (G := fun k =>
    PowerSeries.C (p.coeff k) * liftE (b-k) (PowerSeries.derivative^[r] F))
    (a := fun k j => p.coeff k * rowPow (b-k+2*r) j)
    fun k _ => (shifted_row hr he r (b-k)).scale (p.coeff k)

theorem symbolRow_zero {Y : I → ScalarSeries} {F : ScalarSeries} (hr : Raw Y)
    (hind : Independent (scaled Y))
    (he : ∀ n : ℕ, PowerSeries.coeff n F = (n.factorial : ℚ) * PowerSeries.coeff n (Y 0))
    (r : ℕ) (p : Fin (r+1) → ℚ[X]) (hp : (∑ i, (p i : ScalarSeries) * PowerSeries.derivative^[i.val] F) = 0) :
    ∃ b : ℕ, (p (Fin.last r)).natDegree ≤ b ∧ symbolRow (p (Fin.last r)) b r = 0 := by
  let b := ∑ i, (p i).natDegree
  have hb (i : Fin (r+1)) : (p i).natDegree ≤ b :=
    single_le_sum (f := fun i => (p i).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ i)
  let g (i : Fin (r+1)) := (p i : ScalarSeries) * PowerSeries.derivative^[i.val] F
  let a (i : Fin (r+1)) (j : I) := if i = Fin.last r then symbolRow (p i) b r j else 0
  have each (i : Fin (r+1)) (_ : i ∈ univ) : RowRep Y (liftE b (g i)) r (a i) := by
    by_cases h : i = Fin.last r
    · subst i
      simp only [a,ite_true]
      exact poly_row hr he (p (Fin.last r)) b r (hb _)
    · have hi : i.val < r := by
        have hn : i.val ≠ r := fun heq => h (Fin.ext heq)
        omega
      simp only [a,ite_eq_right h]
      exact (poly_row hr he (p i) b i.val (hb _)).weaken hi
  have h := RowRep.sum univ each
  change ∑ i, g i = 0 at hp
  have hz : liftE b 0 = 0 := by ext n; simp [liftE_coeff]
  rw [← liftE_sum, hp, hz] at h
  refine ⟨b,hb _,?_⟩
  simpa [a] using h.eq_zero (independent_of_scaled hind)

end C30
