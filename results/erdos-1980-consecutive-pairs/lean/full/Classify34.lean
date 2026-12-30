import Consecutive

/-! Classification of the matched cubic and quartic fibres by a linear
logarithmic derivative quotient and a rational change of parameter. -/

namespace ConsecutiveProducts.Case34
open Polynomial
set_option maxHeartbeats 1600000

lemma values (a b c u v w z : ℚ) (hz : z ≠ 0)
    (e7 : 4*a^2 + 8*b - 6*u = 0)
    (e6 : 8*a*b - 12*a*u + 8*c - 7*v = 0)
    (e5 : 2*a^2*u + 8*a*c - 14*a*v + 4*b^2 + 4*b*u - 4*u^2 - 8*w = 0)
    (e4 : a^2*v + 4*a*b*u - 8*a*u^2 - 16*a*w + 8*b*c + 2*b*v + 4*c*u - 8*u*v = 0)
    (e3 : 2*a*b*v + 4*a*c*u - 16*a*u*v + 2*b^2*u + 4*c^2 + 2*c*v - 8*u*w - 4*v^2 - 4*z = 0)
    (e2 : 2*a*c*v - 16*a*u*w - 8*a*v^2 + b^2*v + 4*b*c*u - 8*v*w = 0)
    (e1 : -16*a*v*w + 2*b*c*v + 2*c^2*u - 2*u*z - 4*w^2 + 4*z = 0)
    (root : (8*a^2+b)*(-32*a^3-4*a*u+v) = 0) :
    a=0 ∧ b= -8/3 ∧ c=0 ∧ u= -32/9 ∧ v=0 ∧ w=160/81 ∧ z=1024/729 := by
  have eu : u = 2*(a^2+2*b)/3 := by linarith only [e7]
  subst u
  have ev : v = -8*(a^3+a*b-c)/7 := by linarith only [e6]
  subst v
  have ew : w = (35*a^4+32*a^2*b-18*a*c+5*b^2)/18 := by linarith only [e5]
  subst w
  have eq : -32*a^3-4*a*(2*(a^2+2*b)/3)+(-8*(a^3+a*b-c)/7) = 0 := by
    rcases mul_eq_zero.mp root with h|h
    · have eb : b = -8*a^2 := by linarith
      subst b
      have cl : a^2*(7*a^3+2*c) = 0 := by linarith only [e4]
      have az : a=0 := by
        by_contra ha
        have cc := (mul_eq_zero.mp cl).resolve_left (pow_ne_zero 2 ha)
        have ec : c= -7*a^3/2 := by linarith
        subst c
        exact (pow_ne_zero 7 ha) (by linarith only [e2])
      subst a
      norm_num at e1
      exact False.elim (hz (by linarith only [e1]))
    exact h
  have ec : c= (94*a^3+17*a*b)/3 := by linarith only [eq]
  subst c
  have ez : z=2*(5*a^2+b)^2*(157*a^2-b)/27 := by linarith only [e3]
  have nz : 5*a^2+b ≠ 0 := by intro h; rw [h] at ez; simp at ez; exact hz ez
  have az : a=0 := (mul_eq_zero.mp
    (show a*(5*a^2+b)^2=0 by linarith only [e4])).resolve_right (pow_ne_zero _ nz)
  subst a
  have bn : b ≠ 0 := by simpa using nz
  subst z
  have be : 3*b+8=0 := (mul_eq_zero.mp
    (show b^3*(3*b+8)=0 by linarith only [e1])).resolve_left (pow_ne_zero _ bn)
  have h : b= -8/3 := by linarith
  subst b
  norm_num
end ConsecutiveProducts.Case34

namespace ConsecutiveProducts.Case34
open Polynomial
set_option maxHeartbeats 2300000

private lemma recover (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℚ)
    (h : ∀ x : ℚ, a₀ + a₁*x + a₂*x^2 + a₃*x^3 + a₄*x^4 + a₅*x^5 + a₆*x^6 +
      a₇*x^7 + a₈*x^8 + a₉*x^9 = 0) :
    a₉=0 ∧ a₈=0 ∧ a₇=0 ∧ a₆=0 ∧ a₅=0 ∧ a₄=0 ∧ a₃=0 ∧ a₂=0 ∧ a₁=0 := by
  have eq : C a₀ + C a₁*X^1 + C a₂*X^2 + C a₃*X^3 + C a₄*X^4 + C a₅*X^5 +
      C a₆*X^6 + C a₇*X^7 + C a₈*X^8 + C a₉*X^9 = 0 := by
    apply eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono fun x _ => ?_
    simpa only [Set.mem_ofPred_eq,eval_zero,eval_add,eval_mul,eval_pow,eval_C,eval_X,pow_one] using h x
  have f := Polynomial.ext_iff.mp eq
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at f
  exact ⟨by simpa using f 9,by simpa using f 8,by simpa using f 7,by simpa using f 6,
    by simpa using f 5,by simpa using f 4,by simpa using f 3,by simpa using f 2,by simpa using f 1⟩

/-- Compare degree nine down through degree one. The common factor of
the two derivatives gives the last constraint at the zero of the quotient. -/
theorem compare_coefficients (a b c u v w z m n : ℚ) (hz : z ≠ 0)
    (h : ∀ x : ℚ, ((x^3+a*x^2+b*x+c)^2-z)*(4*x^3+2*u*x+v) =
      ((x^4+u*x^2+v*x+w)^2-z)*(m*x+n))
    (shared : ∀ x : ℚ, m*x+n=0 → (3*x^2+2*a*x+b)*(4*x^3+2*u*x+v)=0) :
    a=0 ∧ b= -8/3 ∧ c=0 ∧ u= -32/9 ∧ v=0 ∧ w=160/81 ∧ z=1024/729 := by
  have hh := recover
    (c^2*v - n*w^2 + n*z - v*z)
    (2*b*c*v + 2*c^2*u - m*w^2 + m*z - 2*n*v*w - 2*u*z)
    (2*a*c*v + b^2*v + 4*b*c*u - 2*m*v*w - 2*n*u*w - n*v^2)
    (2*a*b*v + 4*a*c*u + 2*b^2*u + 4*c^2 + 2*c*v - 2*m*u*w - m*v^2 - 2*n*u*v - 4*z)
    (a^2*v + 4*a*b*u + 8*b*c + 2*b*v + 4*c*u - 2*m*u*v - n*u^2 - 2*n*w)
    (2*a^2*u + 8*a*c + 2*a*v + 4*b^2 + 4*b*u - m*u^2 - 2*m*w - 2*n*v)
    (8*a*b + 4*a*u + 8*c - 2*m*v - 2*n*u + v)
    (4*a^2 + 8*b - 2*m*u + 2*u)
    (8*a - n)
    (4 - m)
    (by intro x; linear_combination h x)
  obtain ⟨h9,h8,h7,h6,h5,h4,h3,h2,h1⟩ := hh
  have em : m=4 := by linarith only [h9]
  subst m
  have en : n=8*a := by linarith only [h8]
  subst n
  apply values a b c u v w z hz
  · linarith only [h7]
  · linarith only [h6]
  · linarith only [h5]
  · linarith only [h4]
  · linarith only [h3]
  · linarith only [h2]
  · linarith only [h1]
  · linarith only [shared (-2*a) (by ring)]
end ConsecutiveProducts.Case34

noncomputable section
namespace ConsecutiveProducts.Case34
open Polynomial
set_option maxHeartbeats 1400000

lemma aux_degrees {P Q H : ℚ[X]} (hd : P.natDegree = 3) (he : Q.natDegree = 4)
    (h : (P^2-1)*derivative Q = (Q^2-1)*H) : H.natDegree ≤ 1 := by
  have e : (Q^2-1).natDegree = 8 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_pow,he]
    · rw [natDegree_pow,natDegree_one,he]; norm_num
  have hn : Q^2-1 ≠ 0 := by intro hz; simp [hz] at e
  by_cases hz : H = 0
  · simp [hz]
  have h₁ := natDegree_mul_le (p:=P^2-1) (q:=derivative Q)
  rw [h, natDegree_mul hn hz,e] at h₁
  have h₂ := natDegree_sub_le (P^2) 1
  rw [natDegree_pow,natDegree_one,hd] at h₂
  have h₃ := natDegree_derivative_le Q
  omega

lemma cancel {P Q H J : ℚ[X]} (hd : P.natDegree = 3) (he : Q.natDegree = 4)
    (h : (P^2-1)*derivative Q = (Q^2-1)*H)
    (g : (Q^2-1)*derivative P = (P^2-1)*J) : derivative P*derivative Q = H*J := by
  have np : P^2-1 ≠ 0 := sub_ne_zero.mpr fun eq => by
    have := congrArg natDegree eq
    rw [natDegree_pow,hd,natDegree_one] at this; contradiction
  have nq : Q^2-1 ≠ 0 := sub_ne_zero.mpr fun eq => by
    have := congrArg natDegree eq
    rw [natDegree_pow,he,natDegree_one] at this; contradiction
  apply mul_left_cancel₀ (mul_ne_zero np nq)
  linear_combination ((Q^2-1)*derivative P)*h + ((Q^2-1)*H)*g

lemma affine {H : ℚ[X]} (hh : H.natDegree ≤ 1) (x : ℚ) :
    H.eval x = H.coeff 0 + H.coeff 1*x := by
  have hp := H.as_sum_range_C_mul_X_pow
  rcases eq_or_lt_of_le hh with h|h
  · rw [h] at hp
    conv_lhs => rw [hp]
    norm_num [Finset.sum_range_succ]
  · have eq : H.natDegree = 0 := by omega
    rw [eq] at hp
    conv_lhs => rw [hp]
    simp [coeff_eq_zero_of_natDegree_lt h]

lemma expand3 (P : ℚ[X]) (h : P.natDegree = 3) (t : ℚ) :
    P.eval t = P.coeff 0 + P.coeff 1*t + P.coeff 2*t^2 + P.leadingCoeff*t^3 ∧
    (derivative P).eval t = P.coeff 1 + 2*P.coeff 2*t + 3*P.leadingCoeff*t^2 := by
  have e := P.as_sum_range_C_mul_X_pow
  rw [h] at e
  unfold leadingCoeff
  rw [h]
  constructor
  · conv_lhs => rw [e]
    norm_num [Finset.sum_range_succ]
  · conv_lhs => rw [e]
    norm_num [Finset.sum_range_succ,derivative_C_mul,derivative_X_pow]
    ring

lemma expand4 (Q : ℚ[X]) (h : Q.natDegree = 4) (t : ℚ) :
    Q.eval t = Q.coeff 0 + Q.coeff 1*t + Q.coeff 2*t^2 + Q.coeff 3*t^3 + Q.leadingCoeff*t^4 ∧
    (derivative Q).eval t = Q.coeff 1 + 2*Q.coeff 2*t + 3*Q.coeff 3*t^2 + 4*Q.leadingCoeff*t^3 := by
  have e := Q.as_sum_range_C_mul_X_pow
  rw [h] at e
  unfold leadingCoeff
  rw [h]
  constructor
  · conv_lhs => rw [e]
    norm_num [Finset.sum_range_succ]
  · conv_lhs => rw [e]
    norm_num [Finset.sum_range_succ,derivative_C_mul,derivative_X_pow]
    ring

lemma center (P Q : ℚ[X]) (hd : P.natDegree = 3) (he : Q.natDegree = 4) :
    ∃ L r k a b c u v w : ℚ, L ≠ 0 ∧ k ≠ 0 ∧ ∀ x : ℚ,
      P.eval (L*x+r) = k*(x^3+a*x^2+b*x+c) ∧
      Q.eval (L*x+r) = k*(x^4+u*x^2+v*x+w) ∧
      (derivative P).eval (L*x+r)*L = k*(3*x^2+2*a*x+b) ∧
      (derivative Q).eval (L*x+r)*L = k*(4*x^3+2*u*x+v) := by
  have hp : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hd)
  have hq : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by intro h; simp [h] at he)
  let L := P.leadingCoeff/Q.leadingCoeff
  let r := -Q.coeff 3/(4*Q.leadingCoeff)
  let k := P.leadingCoeff*L^3
  have hL : L ≠ 0 := div_ne_zero hp hq
  have hk : k ≠ 0 := mul_ne_zero hp (pow_ne_zero _ hL)
  have kq : Q.leadingCoeff*L^4 = k := by unfold k L; field_simp
  have eq : Q.coeff 3 = -4*Q.leadingCoeff*r := by unfold r; field_simp
  refine ⟨L,r,k,
    ((P.coeff 2 + 3*P.leadingCoeff*r)*L^2)/k,
    ((P.coeff 1 + 2*P.coeff 2*r + 3*P.leadingCoeff*r^2)*L)/k,
    P.eval r/k,
    ((Q.coeff 2-6*Q.leadingCoeff*r^2)*L^2)/k,
    ((Q.coeff 1+2*Q.coeff 2*r-8*Q.leadingCoeff*r^3)*L)/k,
    Q.eval r/k,hL,hk,fun x => ?_⟩
  rw [(expand3 P hd _).1,(expand3 P hd r).1,(expand4 Q he _).1,(expand4 Q he r).1,
    (expand3 P hd _).2,(expand4 Q he _).2,eq]
  refine ⟨?_,?_,?_,?_⟩
  · field_simp; unfold k; ring
  · field_simp; rw [← kq]; ring
  · field_simp; unfold k; ring
  · field_simp; rw [← kq]; ring
end ConsecutiveProducts.Case34

namespace ConsecutiveProducts
open Polynomial Case34
set_option maxHeartbeats 1100000

/-- A cubic and a quartic with the same two marked fibres.
The linear quotient has its only zero at a critical point of one of
the two polynomials. Comparing coefficients forces the displayed family. -/
theorem classify34 (P Q : Polynomial ℚ) (hd : P.natDegree = 3) (he : Q.natDegree = 4)
    (hdiv : Q^2-1 ∣ (P^2-1)*derivative Q) (hswap : P^2-1 ∣ (Q^2-1)*derivative P)
    (z : ℤ × ℤ) (hz : 1 < z.1 ∧ z.1 < z.2) (t : ℚ)
    (hp : P.eval t = 2*(z.1:ℚ)+1) (hq : Q.eval t = 2*(z.2:ℚ)+1) :
    rationalCurves z := by
  obtain ⟨L,r,k,a,b,c,u,v,w,hL,hk,atx⟩ := center P Q hd he
  obtain ⟨H,h⟩ := hdiv
  obtain ⟨J,g⟩ := hswap
  have hdH := aux_degrees hd he h
  let m := (L/k)*H.coeff 1*L
  let n := (L/k)*(H.coeff 0+H.coeff 1*r)
  have evH (x : ℚ) : m*x+n = L/k*H.eval (L*x+r) := by
    rw [affine hdH]; unfold m n; ring
  have norm (x : ℚ) :
      ((x^3+a*x^2+b*x+c)^2-1/k^2)*(4*x^3+2*u*x+v) =
        ((x^4+u*x^2+v*x+w)^2-1/k^2)*(m*x+n) := by
    obtain ⟨p,q,_,dq⟩ := atx x
    have ex := congrArg (fun R : ℚ[X] => R.eval (L*x+r)) h
    simp only [eval_mul,eval_sub,eval_pow,eval_one,p,q] at ex
    have hy : ((k*(x^3+a*x^2+b*x+c))^2-1)*(k*(4*x^3+2*u*x+v)) =
        ((k*(x^4+u*x^2+v*x+w))^2-1)*H.eval (L*x+r)*L := by
      rw [← dq,← mul_assoc,ex]
    rw [evH]
    generalize H.eval (L*x+r) = hv at hy ⊢
    field_simp
    linear_combination hy
  have share (x : ℚ) (hr : m*x+n=0) :
      (3*x^2+2*a*x+b)*(4*x^3+2*u*x+v)=0 := by
    obtain ⟨_,_,dp,dq⟩ := atx x
    have ex := congrArg (fun R : ℚ[X] => R.eval (L*x+r)) (Case34.cancel hd he h g)
    rw [evH] at hr
    have zero := (mul_eq_zero.mp hr).resolve_left (div_ne_zero hL hk)
    simp only [eval_mul,zero,zero_mul] at ex
    rcases mul_eq_zero.mp ex with fp|fq
    · rw [fp,zero_mul] at dp
      exact mul_eq_zero_of_left ((mul_eq_zero.mp dp.symm).resolve_left hk) _
    rw [fq,zero_mul] at dq
    exact mul_eq_zero_of_right _ ((mul_eq_zero.mp dq.symm).resolve_left hk)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,ek⟩ :=
    compare_coefficients a b c u v w (1/k^2) m n (by positivity) norm share
  let x := (t-r)/L
  have tt : L*x+r = t := by unfold x; field_simp; ring
  obtain ⟨ep,eq,_,_⟩ := atx x
  rw [tt,hp] at ep
  rw [tt,hq] at eq
  field_simp at ek
  have sign : (k-27/32)*(k+27/32)=0 := by linarith only [ek]
  have pos : k=27/32 := by
    rcases mul_eq_zero.mp sign with heq|heq
    · exact sub_eq_zero.mp heq
    have neg : k= -27/32 := by linarith
    rw [neg] at eq
    have large : (1:ℚ)<z.2 := by exact_mod_cast hz.1.trans hz.2
    exfalso
    linarith only [eq,large,sq_nonneg (x^2-16/9)]
  rw [pos] at ep eq
  exact ⟨3*x/4,Or.inr ⟨by linarith only [ep],by linarith only [eq]⟩⟩
end ConsecutiveProducts
#print axioms ConsecutiveProducts.classify34
