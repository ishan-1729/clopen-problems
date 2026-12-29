import Core30
import Mathlib.Tactic.Ring

/-! Extracting the scaled recurrence. Nilpotence at zero gives uniqueness
for every positive index, without an inverse-matrix computation. -/
namespace C30
noncomputable section
open Finset Matrix
open scoped Polynomial

private theorem m_degree (hw : ∀ i, w i ≤ 8) (i j : I) :
    (M i j).natDegree < 10 := by
  apply Nat.lt_succ_of_le
  unfold M
  apply Polynomial.natDegree_add_le_of_degree_le
  · split <;> simp
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  have := hw i
  omega

private theorem m_expand (hw : ∀ i, w i ≤ 8) (i j : I) (G : PowerSeries ℚ) :
    (M i j : PowerSeries ℚ) * G =
      ∑ d : Fin 10, PowerSeries.C (Mcoef d.val i j) * (PowerSeries.X^d.val * G) := by
  have he := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
    ((M i j).as_sum_range_C_mul_X_pow' (m_degree hw i j))
  change (M i j : PowerSeries ℚ) =
      Polynomial.coeToPowerSeries.ringHom (∑ d ∈ range 10,
        Polynomial.C ((M i j).coeff d) * Polynomial.X^d) at he
  rw [map_sum,← Fin.sum_univ_eq_sum_range] at he
  rw [he, Finset.sum_mul]
  refine sum_congr rfl ?_
  intro d _
  change (((Polynomial.C ((M i j).coeff d.val) * Polynomial.X^d.val : ℚ[X]) :
    PowerSeries ℚ) * G) = _
  rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C, mul_assoc]
  rfl

private theorem euler_at (G : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative G) =
      n * PowerSeries.coeff n G := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← pow_one PowerSeries.X,PowerSeries.coeff_X_pow_mul,PowerSeries.coeff_derivative,
      Nat.cast_succ,mul_comm]

private def scaledC (U : I → PowerSeries ℚ) (i : I) (n : Fin 50) : ℚ :=
  (n.val.factorial : ℚ) * PowerSeries.coeff n.val (U i)

private def Step (Y : I → Fin 50 → ℚ) (n : Fin 50) (d : Fin 10) (j : I) : ℚ :=
  if d.val ≤ n.val then (n.val.descFactorial d.val : ℚ) *
    Y j ⟨n.val-d.val,lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ else 0

private theorem scaled_recurrence (U : I → PowerSeries ℚ) (hs : Scaled U)
    (hw : ∀ i, w i ≤ 8) (i : I) (n : Fin 50) :
    (n.val : ℚ) * scaledC U i n =
      ∑ d : Fin 10, ∑ j : I, Mcoef d.val i j * Step (scaledC U) n d j := by
  have he := congrArg (PowerSeries.coeff n.val) (hs i)
  simp only [euler_at,map_sum,fun j => m_expand hw i j (U j),
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul'] at he
  rw [Finset.sum_comm] at he
  rw [scaledC,mul_left_comm,he,mul_sum]
  refine sum_congr rfl ?_
  intro d _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro j _
  unfold Step
  by_cases h : d.val ≤ n.val
  · have ht : (n.val.factorial : ℚ) =
        ((n.val-d.val).factorial : ℚ) * (n.val.descFactorial d.val : ℚ) :=
      by exact_mod_cast (Nat.factorial_mul_descFactorial h).symm
    simp only [ite_eq_left h,scaledC,ht]
    ring
  · simp [h]

private theorem no_eigen (hn : Mcoef 0 ^ 9 = 0) (n : ℕ) (hne : n ≠ 0)
    (x : I → ℚ) (he : ∀ i, (n : ℚ) * x i = ∑ j, Mcoef 0 i j * x j) :
    x = 0 := by
  have hv : Mcoef 0 *ᵥ x = (n : ℚ) • x := funext fun i => (he i).symm
  have hp (d : ℕ) : Mcoef 0 ^ d *ᵥ x = (n : ℚ)^d • x := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ,← mulVec_mulVec,hv,mulVec_smul,ih,smul_smul,pow_succ']
  have hz := hp 9
  rw [hn,zero_mulVec] at hz
  exact (smul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hne))

private theorem step_zero (Y : I → Fin 50 → ℚ) (n : Fin 50) (j : I) :
    Step Y n 0 j = Y j n := by simp [Step]

theorem unique_coeff (U : I → PowerSeries ℚ) (hs : Scaled U) (hi : Initial U)
    (hn : Mcoef 0 ^9 = 0) (hw : ∀ i, w i ≤ 8) (Y : I → Fin 50 → ℚ)
    (h0 : ∀ i, Y i 0 = if i=0 then 1 else 0)
    (hr : ∀ i (n : Fin 50), (n.val:ℚ) * Y i n =
      ∑ d : Fin 10, ∑ j : I, Mcoef d.val i j * (if d.val ≤ n.val then
        (n.val.descFactorial d.val:ℚ) * Y j ⟨n.val-d.val,
          lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ else 0))
    (i : I) (n : Fin 50) :
    Y i n = (n.val.factorial:ℚ) * PowerSeries.coeff n.val (U i) := by
  change Y i n = scaledC U i n
  change ∀ i (n : Fin 50), (n.val : ℚ) * Y i n =
    ∑ d : Fin 10, ∑ j : I, Mcoef d.val i j * Step Y n d j at hr
  induction n using WellFoundedLT.induction generalizing i with
  | ind n ih =>
    by_cases hne : n = 0
    · subst n
      simp [scaledC,hi i,h0]
    have hlt : n.val ≠ 0 := fun h => hne (Fin.ext h)
    let x : I → ℚ := fun j => Y j n - scaledC U j n
    have hstep (d : Fin 10) (hd : d ≠ 0) (j : I) :
        Step Y n d j = Step (scaledC U) n d j := by
      have hp : d.val ≠ 0 := fun h => hd (Fin.ext h)
      unfold Step
      split
      · congr 1
        apply ih
        change n.val - d.val < n.val
        omega
      · rfl
    have he (i : I) : (n.val : ℚ) * x i = ∑ j, Mcoef 0 i j * x j := by
      unfold x
      rw [mul_sub,hr,scaled_recurrence U hs hw,← sum_sub_distrib]
      rw [sum_eq_single (0 : Fin 10)]
      · rw [← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by rw [step_zero,step_zero,mul_sub]; rfl
      · intro d _ hd
        simp only [hstep d hd,sub_self]
      · simp
    have hz := no_eigen hn n.val hlt x he
    exact sub_eq_zero.mp (congrFun hz i)

end
end C30
