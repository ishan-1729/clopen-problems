import Consecutive

namespace ConsecutiveProducts
open Polynomial

namespace Case23
set_option maxHeartbeats 1200000

theorem constant (P Q : Polynomial ℚ) (hd : P.natDegree = 2) (he : Q.natDegree = 3)
    (hdiv : Q^2 - 1 ∣ (P^2 - 1)*derivative Q) :
    ∃ c : ℚ, (P^2 - 1)*derivative Q = (Q^2 - 1)*C c := by
  have eq : (Q^2 - 1).natDegree = 6 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one,natDegree_pow,he]; decide),
      natDegree_pow,he]
  have hp : (P^2 - 1).natDegree ≤ 4 := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_pow,hd,natDegree_one]; decide
  have lb := (natDegree_mul_le (p:=P^2-1) (q:=derivative Q)).trans
    (Nat.add_le_add hp (natDegree_derivative_le Q))
  obtain ⟨T,hT⟩ := hdiv
  have ht : T.natDegree = 0 := by
    by_cases hz : T = 0
    · simp [hz]
    rw [hT,natDegree_mul (ne_zero_of_natDegree_gt (show 0 < (Q^2-1).natDegree by omega)) hz] at lb
    omega
  exact ⟨T.coeff 0,hT.trans (congrArg _ (eq_C_of_natDegree_eq_zero ht))⟩

theorem quad (P : Polynomial ℚ) (h : P.natDegree = 2) (x : ℚ) :
    P.eval x = P.coeff 2*x^2 + P.coeff 1*x + P.coeff 0 := by
  have e := P.as_sum_range_C_mul_X_pow
  rw [h] at e
  conv_lhs => rw [e]
  simp [Finset.sum_range_succ]
  ring

theorem cube (Q : Polynomial ℚ) (h : Q.natDegree = 3) (x : ℚ) :
    Q.eval x = Q.coeff 3*x^3 + Q.coeff 2*x^2 + Q.coeff 1*x + Q.coeff 0 ∧
    (derivative Q).eval x = 3*Q.coeff 3*x^2 + 2*Q.coeff 2*x + Q.coeff 1 := by
  have e := Q.as_sum_range_C_mul_X_pow
  rw [h] at e
  have q := congrArg (eval x) e
  have d := congrArg (fun f => (derivative f).eval x) e
  simp [Finset.sum_range_succ] at q d
  constructor <;> linarith

/-- Seven scalar evaluations suffice to compare all coefficients. -/
theorem compare (A B C D E F G : ℚ)
    (h : ∀ x : ℚ, A*x^6 + B*x^5 + C*x^4 + D*x^3 + E*x^2 + F*x + G = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ G = 0 := by
  have a := h 0
  have b := h 1
  have c := h (-1)
  have d := h 2
  have e := h (-2)
  have f := h 3
  have g := h (-3)
  norm_num at a b c d e f g
  refine ⟨?_,?_,?_,?_,?_,a⟩ <;> linarith only [a,b,c,d,e,f,g]

theorem solve (a b u v c L : ℚ) (hL : L ≠ 0)
    (h : ∀ x : ℚ, ((x^2 + a*x + b)^2-L)*(3*x^2+u) =
      ((x^3 + u*x + v)^2-L)*c) :
    a = 0 ∧ b = -45/32 ∧ u = -27/16 ∧ v = 0 ∧ L = 729/1024 := by
  obtain ⟨hc,ha,hb,hv,hz,hf⟩ := compare (3-c) (6*a) (3*a^2+6*b+u-2*c*u)
    (6*a*b+2*a*u-2*c*v) (a^2*u+3*b^2+2*b*u-3*L-c*u^2)
    (2*a*b*u-2*c*u*v) (b^2*u-L*u-c*v^2+c*L) (by
      intro x
      linear_combination h x)
  have ec : c = 3 := by linarith
  have ea : a = 0 := by linarith
  subst c a
  have ev : v = 0 := by linarith
  have eu : u = 6*b/5 := by linarith
  subst v u
  have el : L = 9*b^2/25 := by linarith
  subst L
  have nb : b ≠ 0 := by intro e; simp [e] at hL
  have e : b^2*(32*b + 45) = 0 := by linarith
  have eb : b = -45/32 := by
    have := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ nb)
    linarith
  subst b
  norm_num

theorem normalized {p q w d k c L : ℚ} (hk : k ≠ 0)
    (eq : ((k*p)^2-1)*d = ((k*q)^2-1)*c) (ed : L*d = k*w) :
    (p^2-1/k^2)*w = (q^2-1/k^2)*(c*L/k) := by
  field_simp
  linear_combination L*eq - ((k*p)^2-1)*ed

end Case23

set_option maxHeartbeats 1400000 in
/-- For degrees two and three, the first divisibility alone forces the
first parametric family.  Translate to a depressed cubic, then scale the
variable so that both leading coefficients agree. -/
theorem classify23 (P Q : Polynomial ℚ) (hd : P.natDegree = 2) (he : Q.natDegree = 3)
    (hdiv : Q^2 - 1 ∣ (P^2 - 1)*derivative Q) (_hswap : P^2 - 1 ∣ (Q^2 - 1)*derivative P)
    (z : ℤ × ℤ) (hz : 1 < z.1 ∧ z.1 < z.2) (t : ℚ)
    (hp : P.eval t = 2*(z.1:ℚ)+1) (hq : Q.eval t = 2*(z.2:ℚ)+1) : rationalCurves z := by
  obtain ⟨c,eq⟩ := Case23.constant P Q hd he hdiv
  have np : P.coeff 2 ≠ 0 := by
    rw [← hd,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  have nq : Q.coeff 3 ≠ 0 := by
    rw [← he,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < Q.natDegree by omega)
  let L := P.coeff 2/Q.coeff 3
  let r := -Q.coeff 2/(3*Q.coeff 3)
  let k := P.coeff 2*L^2
  have hl : L ≠ 0 := div_ne_zero np nq
  have hk : k ≠ 0 := mul_ne_zero np (pow_ne_zero _ hl)
  have eqr : Q.coeff 2 + 3*Q.coeff 3*r = 0 := by unfold r; field_simp; ring
  have ep : P.coeff 2*L^2 = k := rfl
  have ez : Q.coeff 3*L^3 = k := by unfold k L; field_simp
  let a := (2*P.coeff 2*r+P.coeff 1)*L/k
  let b := (P.coeff 2*r^2 + P.coeff 1*r + P.coeff 0)/k
  let u := (3*Q.coeff 3*r^2 + 2*Q.coeff 2*r + Q.coeff 1)*L/k
  let v := (Q.coeff 3*r^3 + Q.coeff 2*r^2 + Q.coeff 1*r + Q.coeff 0)/k
  have ea : k*a = (2*P.coeff 2*r+P.coeff 1)*L := mul_div_cancel₀ _ hk
  have eb : k*b = P.coeff 2*r^2 + P.coeff 1*r + P.coeff 0 := mul_div_cancel₀ _ hk
  have eu : k*u = (3*Q.coeff 3*r^2 + 2*Q.coeff 2*r + Q.coeff 1)*L := mul_div_cancel₀ _ hk
  have ev : k*v = Q.coeff 3*r^3 + Q.coeff 2*r^2 + Q.coeff 1*r + Q.coeff 0 := mul_div_cancel₀ _ hk
  have pe (x : ℚ) : P.eval (L*x+r) = k*(x^2+a*x+b) := by
    rw [Case23.quad P hd]
    linear_combination x^2*ep - x*ea - eb
  have qe (x : ℚ) : Q.eval (L*x+r) = k*(x^3+u*x+v) := by
    rw [(Case23.cube Q he _).1]
    linear_combination x^3*ez + (L*x)^2*eqr - x*eu - ev
  have de (x : ℚ) : L*(derivative Q).eval (L*x+r) = k*(3*x^2+u) := by
    rw [(Case23.cube Q he _).2]
    linear_combination 3*x^2*ez + 2*L^2*x*eqr - eu
  have identity (x : ℚ) :
      ((x^2+a*x+b)^2-1/k^2)*(3*x^2+u) = ((x^3+u*x+v)^2-1/k^2)*(c*L/k) := by
    have e := congrArg (eval (L*x+r)) eq
    simp only [eval_mul,eval_sub,eval_pow,eval_one,eval_C,pe,qe] at e
    exact Case23.normalized hk e (de x)
  obtain ⟨ha,hb,hu,hv,hLam⟩ := Case23.solve _ _ _ _ _ _ (by positivity) identity
  let x := (t-r)/L
  have xt : L*x+r=t := by rw [show L*x=t-r from mul_div_cancel₀ _ hl]; ring
  have px := pe x
  have qx := qe x
  rw [xt,hp,ha,hb] at px
  rw [xt,hq,hu,hv] at qx
  have k2 := (div_eq_iff (pow_ne_zero 2 hk)).mp hLam
  have roots : (k - 32/27)*(k + 32/27) = 0 := by linarith only [k2]
  have kp : k = 32/27 := by
    rcases mul_eq_zero.mp roots with h|h
    · exact sub_eq_zero.mp h
    have mn : (1:ℚ) < z.1 := by exact_mod_cast hz.1
    rw [show k = -32/27 by linarith only [h]] at px
    linarith only [mn,px,sq_nonneg x]
  rw [kp] at px qx
  exact ⟨4*x/3,Or.inl ⟨by linarith only [px],by linarith only [qx]⟩⟩

end ConsecutiveProducts
#print axioms ConsecutiveProducts.classify23
