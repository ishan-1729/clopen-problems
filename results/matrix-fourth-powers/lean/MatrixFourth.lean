import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Group

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Instances.Matrix

/-!
# The fourth-power Waring number in size two over the integers

The integral theorem identifies the minimum by quantifying over all target
matrices and all possible numbers of summands. The proof includes the
obstruction, the integral identities and the exceptional trace class.
-/
namespace MatrixFourth

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-! ## The obstruction at the prime two

Keep the trace modulo eight and three entries modulo four. The 34
possible stamps fit in a list. The mask is a separating set for the
two pairs of summands. Both inclusions are checked in the kernel. -/

namespace Obstruction
private abbrev Stamp := ZMod 8 × ZMod 4 × ZMod 4 × ZMod 4

private def stamp (A : Matrix (Fin 2) (Fin 2) ℤ) : Stamp :=
  (↑(A 0 0 + A 1 1), ↑(A 0 0), ↑(A 0 1), ↑(A 1 0))

private theorem stamp_add (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    stamp (A + B) = stamp A + stamp B := by
  ext <;> simp [stamp, add_add_add_comm]

private def calcStamp (a b c d : ZMod 8) : Stamp :=
  let x := a*a+b*c
  let y := a*b+b*d
  let z := c*a+d*c
  let w := c*b+d*d
  let r := ZMod.castHom (show 4 ∣ 8 by decide) (ZMod 4)
  (x*x+y*z+(z*y+w*w),r (x*x+y*z),r (x*y+y*w),r (z*x+w*z))

private theorem calc_eq (A : Matrix (Fin 2) (Fin 2) ℤ) :
    stamp (A^4) = calcStamp (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by
  rw [show 4 = 2 + 2 from rfl, pow_add, sq]
  simp [stamp, calcStamp, Matrix.mul_apply, Fin.sum_univ_two]

private def residues : List Stamp :=
  [(0, 0, 0, 0),
   (1, 0, 0, 0),
   (1, 0, 0, 1),
   (1, 0, 0, 2),
   (1, 0, 0, 3),
   (1, 0, 1, 0),
   (1, 0, 2, 0),
   (1, 0, 2, 2),
   (1, 0, 3, 0),
   (1, 1, 0, 0),
   (1, 1, 0, 1),
   (1, 1, 0, 2),
   (1, 1, 0, 3),
   (1, 1, 1, 0),
   (1, 1, 2, 0),
   (1, 1, 2, 2),
   (1, 1, 3, 0),
   (1, 2, 1, 2),
   (1, 2, 2, 1),
   (1, 2, 2, 3),
   (1, 2, 3, 2),
   (1, 3, 1, 2),
   (1, 3, 2, 1),
   (1, 3, 2, 3),
   (1, 3, 3, 2),
   (2, 1, 0, 0),
   (7, 0, 1, 3),
   (7, 0, 3, 1),
   (7, 1, 1, 1),
   (7, 1, 3, 3),
   (7, 2, 1, 1),
   (7, 2, 3, 3),
   (7, 3, 1, 3),
   (7, 3, 3, 1)]

private def pairMask : ℕ :=
  1702265511020848750703932357668884325564838311495989503308252281852272898026991979061705822675888716160921640091973074093607687826540559483896111264627451

private def inMask (s : Stamp) : Bool :=
  pairMask.testBit (s.1.val * 64 + s.2.1.val * 16 + s.2.2.1.val * 4 + s.2.2.2.val)

private def goalStamp : Stamp := (6,1,0,0)

private theorem exhaustive :
    (List.range 8).all (fun a => (List.range 8).all (fun b =>
    (List.range 8).all (fun c => (List.range 8).all (fun d =>
    residues.contains (calcStamp a b c d))))) = true := by
  decide +kernel

private theorem separate : residues.all (fun s => residues.all (fun t =>
    inMask (s+t) && !(inMask (goalStamp-(s+t))))) = true := by
  decide +kernel

private theorem valid (A : Matrix (Fin 2) (Fin 2) ℤ) : stamp (A^4) ∈ residues := by
  rw [calc_eq]
  have h := exhaustive
  simp only [List.all_eq_true, List.mem_range, List.contains_iff_mem] at h
  generalize (↑(A 0 0) : ZMod 8) = a
  generalize (↑(A 0 1) : ZMod 8) = b
  generalize (↑(A 1 0) : ZMod 8) = c
  generalize (↑(A 1 1) : ZMod 8) = d
  simpa only [ZMod.natCast_zmod_val] using
    h _ a.val_lt _ b.val_lt _ c.val_lt _ d.val_lt

private theorem impossible_stamp (A B C D : Matrix (Fin 2) (Fin 2) ℤ)
    (eq : stamp (A^4 + B^4 + C^4 + D^4) = goalStamp) : False := by
  have h := separate
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  have h₁ := (h _ (valid A) _ (valid B)).1
  have h₂ := (h _ (valid C) _ (valid D)).2
  rw [add_assoc,stamp_add,stamp_add,stamp_add] at eq
  rw [← eq,add_sub_cancel_right, h₁] at h₂
  exact Bool.noConfusion h₂

theorem impossible (A B C D : Matrix (Fin 2) (Fin 2) ℤ)
    (e : A^4 + B^4 + C^4 + D^4 = !![1, 0; 0, 5]) : False := by
  apply impossible_stamp A B C D
  rw [e]
  decide +kernel
end Obstruction

theorem diag_not_four : ¬ ∃ A B C D : Matrix (Fin 2) (Fin 2) ℤ,
    A ^ 4 + B ^ 4 + C ^ 4 + D ^ 4 = !![1, 0; 0, 5] := by
  rintro ⟨A,B,C,D,h⟩
  exact Obstruction.impossible A B C D h

end MatrixFourth

namespace MatrixFourth

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace Regular
private abbrev M := Matrix (Fin 2) (Fin 2) ℤ

def Five (T : M) : Prop :=
  ∃ A B C D E : M, A^4 + B^4 + C^4 + D^4 + E^4 = T

private def L (t u y : ℤ) : M := !![y, 1; y*(t-y) - (t^2-u), t-y]
private def P (t u : ℤ) := t*(2*u-t^2)
private def Q (t u : ℤ) := (u-t^2)*u
private def T (t u : ℤ) := 2*u^2 - t^4

private theorem first (t u y : ℤ) : (L t u y ^ 4) 0 0 = P t u * y + Q t u := by
  rw [show 4 = 2 + 2 from rfl, pow_add, sq]
  simp [L, P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem traceL (t u y : ℤ) : (L t u y ^ 4) 0 0 + (L t u y ^ 4) 1 1 = T t u := by
  rw [show 4 = 2 + 2 from rfl, pow_add, sq]
  simp [L, T, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem complete (a b c d j : ℤ) (A B C : M) (hj : 0 ≤ j ∧ j ≤ 2)
    (h₁ : (A^4+B^4+C^4) 0 0 + j = a)
    (h₂ : (A^4+B^4+C^4) 0 0 + (A^4+B^4+C^4) 1 1 = a+d-2) :
    Five !![a,b;c,d] := by
  let R := A^4+B^4+C^4
  let x := b - R 0 1
  let y := c - R 1 0
  have aux (u v : ℤ) (hu : u=0 ∨ u=1) (hv : v=0 ∨ v=1) (h : u + v = j) :
      Five !![a,b;c,d] := by
    let D : M := !![u, x; 0, 1-u]
    let E : M := !![v, 0; y, 1-v]
    have hd : D^4 = D := by
      rcases hu with rfl|rfl <;> ext i k <;> fin_cases i <;> fin_cases k <;>
        norm_num [D, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    have he : E^4 = E := by
      rcases hv with rfl|rfl <;> ext i k <;> fin_cases i <;> fin_cases k <;>
        norm_num [E, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨A,B,C,D,E,?_⟩
    rw [hd, he]
    change R + D + E = _
    change R 0 0 + j = a at h₁
    change R 0 0 + R 1 1 = a+d-2 at h₂
    ext i k
    fin_cases i <;> fin_cases k <;> simp [D,E,x,y] <;> omega
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
  · exact aux 0 0 (by decide) (by decide) rfl
  · exact aux 1 0 (by decide) (by decide) rfl
  · exact aux 1 1 (by decide) (by decide) rfl

private theorem build (a b c d j g t u r v s w i k l : ℤ)
    (hj : 0 ≤ j ∧ j ≤ 2)
    (ht : T t u + T r v + T s w = a + d - 2)
    (hbez : P t u*i + P r v*k + P s w*l = g)
    (ha : g ∣ a-j-(Q t u+Q r v+Q s w)) :
    Five !![a,b;c,d] := by
  obtain ⟨m,hm⟩ := ha
  apply complete a b c d j (L t u (i*m)) (L r v (k*m)) (L s w (l*m)) hj
  · simp only [Matrix.add_apply, first]
    linear_combination m * hbez - hm
  · simp only [Matrix.add_apply]
    rw [← ht, ← traceL t u (i*m), ← traceL r v (k*m), ← traceL s w (l*m)]
    ring

/-- Integral polynomial Bézout certificates for the first six trace families. -/
private theorem basic (a b c d : ℤ) (h : (a+d)%16 ≠ 14) :
    Five !![a,b;c,d] := by
  let H := a+d-2
  rcases show H%8 = 0 ∨ H%16 = 4 ∨ H%8 = 1 ∨ H%8 = 5 ∨ H%4 = 2 ∨ H%4 = 3 by
    unfold H; omega with h|h|h|h|h|h
  · let y := (H+8)/8
    let x := 2*y+1
    have r : 4*x-12 = a+d-2 := by unfold x y H; omega
    apply build a b c d 1 1 x (x^2-1) x (-x-1) 2 x
      (4*y^4+8*y^3+4*y^2-2*y-1) 0 (-4*y^6-16*y^5-25*y^4-18*y^3-5*y^2)
    · decide
    · rw [← r]; unfold T; ring
    · unfold P x; ring
    · exact one_dvd _
  · let y := H/16
    let x := 2*y+1
    have r : 8*x-4 = a+d-2 := by unfold x y H; omega
    apply build a b c d 1 1 x (x^2-2) x (-2*x-1) 2 1 (2*y+1) 0
      (4*y^4+8*y^3+2*y^2-2*y-1)
    · decide
    · rw [← r]; unfold T; ring
    · unfold P x; ring
    · exact one_dvd _
  · let x := (1-H)/8
    have r : 1-8*x = a+d-2 := by unfold x H; omega
    apply build a b c d 1 1 x (x^2+2*x+3) (x+2) (-x) 1 x
      176 40 (-68*x^2-226*x-321)
    · decide
    · rw [← r]; unfold T; ring
    · unfold P; ring
    · exact one_dvd _
  · let x := H/8
    have r : 8*x+5 = a+d-2 := by unfold x H; omega
    apply build a b c d 1 1 x (x^2-1) x (-x-1) 1 (x+1)
      (-16) 24 (20*x^2+14*x+1)
    · decide
    · rw [← r]; unfold T; ring
    · unfold P; ring
    · exact one_dvd _
  · let x := (-H-2)/4
    have r : -4*x-2 = a+d-2 := by unfold x H; omega
    apply build a b c d 1 1 x (x^2+x) (x+1) (-x) 1 x
      64 8 (-28*x^2-58*x-9)
    · decide
    · rw [← r]; unfold T; ring
    · unfold P; ring
    · exact one_dvd _
  · let x := H/4
    have r : 4*x+3 = a+d-2 := by unfold x H; omega
    apply build a b c d 1 1 x (x^2-1) x (-x-1) 1 x
      (-16) 8 (12*x^2+14*x-1)
    · decide
    · rw [← r]; unfold T; ring
    · unfold P; ring
    · exact one_dvd _

private theorem lastRow (a b c d : ℤ) (ht : (a+d)%16 = 14) (ha : a%4 ≠ 1) :
    Five !![a,b;c,d] := by
  let x := (-a-d-2)/16
  have r : -16*x-4 = a+d-2 := by unfold x; omega
  obtain ⟨j,hj,haj⟩ : ∃ j : ℤ, (0 ≤ j ∧ j ≤ 2) ∧ 4 ∣ a-j-2 :=
    ⟨(a-2)%4,by omega, by omega⟩
  apply build a b c d j 4 (2*x) (-1) (2*x) (2-4*x^2) 2 (1-4*x)
    96 64 (-144*x^2+36*x-1) hj
  · rw [← r]; unfold T; ring
  · unfold P; ring
  · obtain ⟨m,hm⟩ := haj
    exact ⟨m - (8*x^4-x^2+2*x), by unfold Q; linear_combination hm⟩

private theorem back (a b c d : ℤ) (U V R : M) (h : V*U = 1)
    (hR : U*R*V = !![a,b;c,d]) (hf : Five R) : Five !![a,b;c,d] := by
  have p (A : M) : (U*A*V)^4 = U*(A^4)*V := by
    have aux (B C : M) : (U*B*V)*(U*C*V) = U*(B*C)*V := by
      rw [← mul_assoc, ← mul_assoc, mul_assoc (U*B) V U, h, mul_one, mul_assoc U B C]
    rw [show 4 = 2 + 2 from rfl, pow_add, pow_add, sq, sq, aux, aux]
  obtain ⟨A,B,C,D,E,rfl⟩ := hf
  refine ⟨U*A*V,U*B*V,U*C*V,U*D*V,U*E*V,?_⟩
  rw [← hR]
  simp only [p, mul_add, add_mul]

theorem regular (a b c d : ℤ) (h : ¬(a%4=1 ∧ b%4=0 ∧ c%4=0 ∧ d%4=1 ∧ (a+d)%16=14)) :
    Five !![a,b;c,d] := by
  by_cases ht : (a+d)%16=14
  · by_cases ha : a%4=1
    · by_cases hd : d%4=1
      · by_cases hb : b%4=0
        · apply back a b c d !![1,-1;0,1] !![1,1;0,1] !![a+c,b+d-a-c;c,d-c]
          · decide +kernel
          · ext i j
            fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
            ring
          · apply lastRow <;> omega
        · apply back a b c d !![1,0;-1,1] !![1,0;1,1] !![a-b,b;c+a-b-d,d+b]
          · decide +kernel
          · ext i j
            fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
            ring
          · apply lastRow <;> omega
      · apply back a b c d !![0,1;1,0] !![0,1;1,0] !![d,c;b,a]
        · decide +kernel
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        · exact lastRow d c b a (by omega) hd
    · exact lastRow a b c d ht ha
  · exact basic a b c d ht
end Regular
end MatrixFourth

/-!
The exceptional class for fourth powers of 2-by-2 integer matrices.

Two equal characteristic polynomials remove one off-diagonal entry, and the
difference of the two parameters controls the other. To solve the resulting
divisibility condition, we lift the norm equation by a nilpotent rescaling,
choose three elementary shears locally, and combine the shear parameters by
CRT. This realizes the desired conjugate over the integers without any
primitive-column lifting hypothesis.
-/

namespace MatrixFourth

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-! Local norm equation. The integrality condition in the exceptional trace
class is first solved over every relevant residue field. -/
variable {R : Type} [CommRing R]

def N (x : R) := x ^ 2 - x + 1
def F (t r s : R) := r ^ 2 + r*s + t^2*s^2
def H (t : R) := 1 - 2*t^2
def P (t : R) := -t*(t^2 - 2*t - 2)

open Polynomial FiniteField in
theorem norm_field (p : ℕ) [hp : Fact p.Prime] (ho : p ≠ 2) (t z : ZMod p)
    (hd : 4*t^2 - 1 ≠ 0) : ∃ r s, F t r s = z := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ¬p ∣ 2 := fun hp2 => ho ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).mp hp2)
    simpa using (show (↑(2:ℕ) : ZMod p) ≠ 0 by rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]; exact h)
  let f : (ZMod p)[X] := X^2 - C (4*z)
  let g : (ZMod p)[X] := C (4*t^2 - 1)*X^2
  obtain ⟨a,b,hab⟩ : ∃ a b, f.eval a + g.eval b = 0 :=
    exists_root_sum_quadratic (degree_X_pow_sub_C (by decide) _) (degree_C_mul_X_pow 2 hd)
      (by rw [ZMod.card, hp.1.eq_two_or_odd.resolve_left ho])
  simp only [f,g,eval_C,eval_X,eval_pow,eval_mul,eval_sub] at hab
  refine ⟨(a-b)/2,b,?_⟩
  unfold F
  field_simp
  linear_combination hab

theorem degenerate_three :
    ∀ c : ZMod 3, c ≠ 1 → ∃ x r : ZMod 3, r ≠ 0 ∧ r^2 = 2*(c-N x) := by
  decide

theorem degenerate_eleven :
    ∀ c : ZMod 11, ∃ x r : ZMod 11, r ≠ 0 ∧ r^2 = 2*(c-N x) := by
  decide

theorem solve_field (p : ℕ) [hp : Fact p.Prime] (ho : p ≠ 2) (t c : ZMod p)
    (hp0 : P t = 0) (hc : p = 3 → c ≠ 1) :
    ∃ r s x, H t * F t r s = c - N x ∧ H t * F t r s ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ¬p ∣ 2 := fun hp2 => ho ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).mp hp2)
    simpa using (show (↑(2:ℕ) : ZMod p) ≠ 0 by rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]; exact h)
  unfold P at hp0
  have hh : H t ≠ 0 := by
    unfold H
    intro he
    rcases mul_eq_zero.mp hp0 with h|h
    · rw [neg_eq_zero.mp h] at he
      simp at he
    · apply one_ne_zero (α := ZMod p)
      linear_combination (4*t - 11)*he + (16+2*(4*t-11))*h
  by_cases hd : 4*t^2 - 1 = 0
  · have h33 : (33 : ZMod p) = 0 := by
      rcases mul_eq_zero.mp hp0 with h|h
      · rw [neg_eq_zero.mp h] at hd
        simp at hd
      · linear_combination (23-8*t)*hd + (64+4*(8*t-23))*h
    have hdiv := (CharP.cast_eq_zero_iff (ZMod p) p 33).1 (by simpa using h33)
    have hp' : p = 3 ∨ p = 11 := by
      rcases hp.1.dvd_mul.mp (show p ∣ 3*11 from hdiv) with h|h
      · left; exact (Nat.prime_dvd_prime_iff_eq hp.1 (by decide)).mp h
      · right; exact (Nat.prime_dvd_prime_iff_eq hp.1 (by decide)).mp h
    obtain ⟨x,r,hr,hxr⟩ : ∃ x r : ZMod p, r ≠ 0 ∧ r^2 = 2*(c-N x) := by
      rcases hp' with rfl|rfl
      · exact degenerate_three c (hc rfl)
      · exact degenerate_eleven c
    refine ⟨r,0,x,?_,?_⟩
    · apply mul_left_cancel₀ h2
      unfold H F
      linear_combination -r^2*hd + hxr
    · simpa [F] using mul_ne_zero hh (pow_ne_zero 2 hr)
  · obtain ⟨x,hx⟩ : ∃ x, c - N x ≠ 0 := by
      by_cases h : c - N 0 = 0
      · refine ⟨2,fun he => h2 ?_⟩
        unfold N at h he
        linear_combination h - he
      · exact ⟨0,h⟩
    obtain ⟨r,s,hrs⟩ := norm_field p ho t ((c - N x)/H t) hd
    have hh' : H t * F t r s = c - N x := by rw [hrs]; field_simp
    exact ⟨r,s,x,hh',hh'.symm ▸ hx⟩

/-! ### Lifting and parametrization by shears -/

/-- Multiply both coordinates of a quadratic form by a common factor.
One step squares the error ideal, so nilpotence suffices. -/
theorem lift_scale (z w : R) (hw : 2*z*w = 1) (e : ℕ) (y : R)
    (hy : (z-y)^e = 0) : ∃ l : R, y*l^2 = z := by
  induction e generalizing y with
  | zero =>
    rw [pow_zero] at hy
    exact ⟨0, by rw [zero_pow (by decide : 2 ≠ 0),mul_zero]; calc 0 = z*1 := by rw [hy,mul_zero]
                                                               _ = z := mul_one z⟩
  | succ e ih =>
    by_cases he : e = 0
    · subst e; rw [pow_one,sub_eq_zero] at hy
      exact ⟨1,by rw [hy, one_pow,mul_one]⟩
    let l := 1+w*(z-y)
    have hE : z-y*l^2 = (z-y)^2*(2*w-y*w^2) := by
      unfold l
      linear_combination -(z-y)*hw
    obtain ⟨m,hm⟩ := ih (y*l^2) (by
      rw [hE,mul_pow,←pow_mul,pow_eq_zero_of_le (by omega : e+1 ≤ 2*e) hy,zero_mul])
    exact ⟨l*m, by rw [mul_pow, ← mul_assoc,hm]⟩

/-- A product of three elementary shears. -/
def rowR (v w : R) := 1+v*w
def rowS (u v w : R) := w+u*rowR v w

theorem shear_column (r s : R) (hu : IsUnit r ∨ IsUnit s) :
    ∃ u v w, rowR v w = r ∧ rowS u v w = s := by
  rcases hu with h|h
  · obtain ⟨i,hi⟩ := h.exists_right_inv
    refine ⟨(s-1)*i,r-1,1,by simp [rowR],?_⟩
    simp only [rowS,rowR,mul_one,add_sub_cancel]
    linear_combination (s-1)*hi
  · obtain ⟨i,hi⟩ := h.exists_right_inv
    refine ⟨0,(r-1)*i,s,?_,by simp [rowS]⟩
    unfold rowR
    linear_combination (r-1)*hi

/-- First entry after conjugation, before applying a final shear. -/
def AA (t r s v d : R) := -d*t^2*s-v*(r+s)

/-- The lower off-diagonal obstruction after all four shears. -/
def remPoly (t c K u v w k : R) : R :=
  let r := rowR v w
  let s := rowS u v w
  c - H t * F t r s - N (K + H t*(AA t r s v (1+u*v) - k*F t r s))

theorem shear_solution (t c K r s x : R)
    (hu : IsUnit r ∨ IsUnit s) (hz : H t * F t r s = c - N x)
    (hz' : IsUnit (c - N x)) : ∃ u v w k, remPoly t c K u v w k = 0 := by
  obtain ⟨u,v,w,hr,hs⟩ := shear_column r s hu
  obtain ⟨i,hi⟩ := hz'.exists_right_inv
  rw [← hz] at hi
  let A := AA t r s v (1+u*v)
  let k := (K+H t*A-x)*i
  have he : K + H t*(A - k*F t r s) = x := by
    unfold k
    linear_combination -(K+H t*A-x)*hi
  refine ⟨u,v,w,k,?_⟩
  unfold A at he
  simp only [remPoly,hr,hs,he,hz]
  ring

theorem shear_prime_power (p e : ℕ) [hp : Fact p.Prime]
    (he : 0 < e) (ho : p ≠ 2) (t c K : ℤ) (ht : p ∣ (P t).natAbs)
    (hc : (c : ZMod 3) ≠ 1) :
    ∃ u v w k : ZMod (p^e), remPoly ↑t ↑c ↑K u v w k = 0 := by
  let π := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have hs : Function.Surjective π := by
    rintro a
    exact ⟨a.val,by simp⟩
  have unit_lift : ∀ a : ZMod (p^e), π a ≠ 0 → IsUnit a := by
    intro a ha
    rw [← ZMod.natCast_zmod_val a] at *
    rw [map_natCast] at ha
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp.1 he).2
      (fun h => ha ((CharP.cast_eq_zero_iff _ p _).2 h))
  have nil_lift : ∀ a : ZMod (p^e), π a = 0 → a^e = 0 := by
    intro a ha
    rw [← ZMod.natCast_zmod_val a] at *
    rw [map_natCast] at ha
    rw [← Nat.cast_pow, CharP.cast_eq_zero_iff _ (p^e)]
    exact pow_dvd_pow_of_dvd ((CharP.cast_eq_zero_iff _ p _).1 ha) e
  have ht' : P (t : ZMod p) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (P t) p).2 (Int.natCast_dvd.mpr ht)
    simpa [P] using this
  obtain ⟨r₀,s₀,x₀,h₀,hne⟩ := solve_field p ho t c ht' (by rintro rfl; exact hc)
  obtain ⟨r,hr⟩ := hs r₀
  obtain ⟨s,hs'⟩ := hs s₀
  obtain ⟨x,hx⟩ := hs x₀
  let z : ZMod (p^e) := c - N x
  have hz : π z = H (t : ZMod p) * F (t : ZMod p) r₀ s₀ := by rw [h₀]; simp [z,N,hx]
  have hu : IsUnit z := unit_lift z (hz.symm ▸ hne)
  have h2 : IsUnit (2 : ZMod (p^e)) := by
    have h : ¬p ∣ 2 := fun hp2 => ho ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).mp hp2)
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp.1 he).mpr h
  obtain ⟨i,hi⟩ := (h2.mul hu).exists_right_inv
  obtain ⟨l,hl⟩ := lift_scale z i hi e (H (t : ZMod (p^e)) * F (t : ZMod (p^e)) r s)
    (nil_lift _ (by rw [map_sub,hz]; simp [H,F,hr,hs',map_ofNat]))
  have heq : H (t : ZMod (p^e)) * F (t : ZMod (p^e)) (l*r) (l*s) = z := by rw [←hl]; unfold F; ring
  refine shear_solution (t : ZMod (p^e)) ↑c ↑K (l*r) (l*s) x ?_ heq hu
  by_cases hr' : π (l*r) = 0
  · right
    apply unit_lift
    intro h
    apply hne
    rw [← hz, ← heq]
    unfold F
    rw [map_mul,map_add,map_add,map_pow,hr',map_mul,hr',map_mul,map_mul,map_pow _ (l*s),h]
    simp
  · exact Or.inl (unit_lift _ hr')

/-! ### Combining the local choices -/

theorem map_rem {R S : Type} [CommRing R] [CommRing S]
    (π : R →+* S) (t c K u v w k : R) :
    π (remPoly t c K u v w k) =
      remPoly (π t) (π c) (π K) (π u) (π v) (π w) (π k) := by
  simp [remPoly,H,F,AA,rowR,rowS,N,map_ofNat]

theorem solve_mod (t c K : ℤ) (ht : ¬ 2 ∣ (P t).natAbs)
    (hc : (c : ZMod 3) ≠ 1) (m : ℕ) (hm : m ∣ (P t).natAbs) :
    ∃ u v w k : ZMod m, remPoly ↑t ↑c ↑K u v w k = 0 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    let := Fact.mk hp
    have h := dvd_trans (dvd_pow_self _ he.ne') hm
    exact shear_prime_power p e he (by rintro rfl; exact ht h) t c K h hc
  | zero => exact (ht (dvd_trans (dvd_zero _) hm)).elim
  | one => exact ⟨0,0,0,0,Subsingleton.elim _ _⟩
  | coprime a b _ _ hab iha ihb =>
    obtain ⟨u,v,w,k,h⟩ := iha (dvd_trans (dvd_mul_right _ _) hm)
    obtain ⟨u',v',w',k',h'⟩ := ihb (dvd_trans (dvd_mul_left _ _) hm)
    let e := ZMod.chineseRemainder hab
    refine ⟨e.symm (u,u'),e.symm (v,v'),e.symm (w,w'),e.symm (k,k'),?_⟩
    apply e.injective
    apply Prod.ext
    · let π := (RingHom.fst _ _).comp e.toRingHom
      change π _ = π (0:ZMod (a*b))
      rw [map_rem,map_zero,map_intCast,map_intCast,map_intCast]
      simpa only [π,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom,e.apply_symm_apply] using! h
    · let π := (RingHom.snd _ _).comp e.toRingHom
      change π _ = π (0:ZMod (a*b))
      rw [map_rem,map_zero,map_intCast,map_intCast,map_intCast]
      simpa only [π,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom,e.apply_symm_apply] using! h'

theorem lift_multiple_four {m : ℕ} (ht : ¬2 ∣ m) (z : ZMod m) :
    ∃ n : ℤ, (n : ZMod m) = z ∧ (n : ZMod 4) = 0 := by
  have hu : IsUnit (4 : ZMod m) := by
    have := (ZMod.isUnit_prime_of_not_dvd Nat.prime_two ht).pow 2
    norm_num at this
    exact this
  obtain ⟨i,hi⟩ := hu.exists_right_inv
  obtain ⟨v,hv⟩ := ZMod.intCast_surjective (i*z)
  refine ⟨4*v,?_,?_⟩
  · push_cast; rw [hv, ← mul_assoc, hi,one_mul]
  · push_cast; rw [show (4:ZMod 4) = 0 by decide,zero_mul]

theorem integral_shears (t c K : ℤ) (ht : ¬ 2 ∣ (P t).natAbs)
    (hc : (c : ZMod 3) ≠ 1) :
    ∃ r s v d : ℤ, r*d-v*s = 1 ∧
      (r : ZMod 4) = 1 ∧ (s : ZMod 4) = 0 ∧ (v : ZMod 4) = 0 ∧ (d : ZMod 4) = 1 ∧
      P t ∣ c - H t * F t r s - N (K+H t*AA t r s v d) := by
  obtain ⟨u₀,v₀,w₀,k₀,h₀⟩ := solve_mod t c K ht hc _ (dvd_refl _)
  obtain ⟨u,hu,hu'⟩ := lift_multiple_four ht u₀
  obtain ⟨v,hv,hv'⟩ := lift_multiple_four ht v₀
  obtain ⟨w,hw,hw'⟩ := lift_multiple_four ht w₀
  obtain ⟨k,hk,hk'⟩ := lift_multiple_four ht k₀
  let r := rowR v w
  let s := rowS u v w
  let d := 1+u*v
  refine ⟨r,s,v+k*r,d+k*s,?_,?_,?_,?_,?_,?_⟩
  · unfold s d r rowS rowR; ring
  · simp [r,rowR,hv',hw']
  · simp [s,rowS,hu',hw']
  · simp [hv',hk']
  · simp [d,hu',hk']
  · have hA : AA t r s (v+k*r) (d+k*s) = AA t r s v d - k*F t r s := by
      unfold AA F
      ring
    rw [hA]
    change P t ∣ remPoly t c K u v w k
    rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod (P t).natAbs)) _ = 0
    rw [map_rem]
    simpa only [Int.coe_castRingHom,hu,hv,hw,hk] using h₀

/-! ### The fourth-power identities -/

open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℤ

theorem eq2 {X Y : M} (h00 : X 0 0 = Y 0 0) (h01 : X 0 1 = Y 0 1)
    (h10 : X 1 0 = Y 1 0) (h11 : X 1 1 = Y 1 1) : X = Y := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

def B1 (t _r _s v d : ℤ) := -t^2*d^2 - v*(v+d)

theorem Ydet (t r s v d : ℤ) (h : r*d-v*s = 1) :
    AA t r s v d * (1-AA t r s v d) - B1 t r s v d * F t r s = t^2 := by
  unfold AA B1 F
  linear_combination (t^2*(r*d-v*s+1) - (-d*t^2*s-v*(r+s)))*h

theorem y_four (t a b c : ℤ) (he : a*(1-a)-b*c = t^2) :
    (!![a,b;c,1-a] : M)^4 =
      !![H t*a+t^2*(t^2-1),H t*b;H t*c,H t*(1-a)+t^2*(t^2-1)] := by
  have hs : (!![a,b;c,1-a] : M)^2 = !![a-t^2,b;c,1-a-t^2] := by
    rw [sq,mul_fin_two]
    apply eq2 <;> simp only [of_apply,cons_val_zero,cons_val_one]
    · linear_combination -he
    · ring
    · ring
    · linear_combination -he
  rw [show (4:ℕ)=2+2 by rfl,pow_add,hs,mul_fin_two]
  apply eq2 <;> simp only [of_apply,cons_val_zero,cons_val_one,H]
  · linear_combination -he
  · ring
  · ring
  · linear_combination -he

def D0 (t : ℤ) := t^2-t-1
def Q0 (t : ℤ) := D0 t * (D0 t - t^2)
def X1 (t y : ℤ) : M := !![y,1;y*(t-y)-D0 t,t-y]
def X2 (t y : ℤ) : M := !![y,-1;-(y*(t-y)-D0 t),t-y]

theorem x_four (t y : ℤ) :
    (X1 t y)^4 + (X2 t (t-1-y))^4 =
      !![P t*(t-1)+2*Q0 t,0;P t*(2*y-t+1),P t*(t+1)+2*Q0 t] := by
  unfold X1 X2
  simp only [show (4:ℕ)=2+2 by rfl,pow_add,sq,mul_fin_two]
  apply eq2 <;>
    simp only [Matrix.add_apply,of_apply,cons_val_zero,cons_val_one,Q0,D0,P] <;> ring

theorem s_four (x : ℤ) : (!![x,1;-N x,1-x] : M)^4 = !![-x,-1;N x,x-1] := by
  rw [show (4:ℕ)=2+2 by rfl,pow_add,sq,mul_fin_two,mul_fin_two]
  apply eq2 <;>
    simp only [of_apply,cons_val_zero,cons_val_one,N] <;> ring

theorem u_four (v : ℤ) : (!![1,v;0,1] : M)^4 = !![1,4*v;0,1] := by
  rw [show (4:ℕ)=2+2 by rfl,pow_add,sq,mul_fin_two,mul_fin_two]
  apply eq2 <;>
    simp only [of_apply,cons_val_zero,cons_val_one] <;> ring

/-! ### Assembly of the five summands -/
open Matrix

def K0 (t a : ℤ) := P t*(t-1)+2*Q0 t+t^2*(t^2-1)+1-a

theorem assemble (a b c d t A B C x y v : ℤ)
    (hT : a+d = 8*t+6) (hdet : A*(1-A)-B*C = t^2)
    (hx : x = K0 t a + H t*A) (hv : b-H t*B+1 = 4*v)
    (hy : c-H t*C-N x = P t*(2*y-t+1)) :
    ∃ U V W R S : M, U^4 + V^4 + W^4 + R^4 + S^4 = !![a,b;c,d] := by
  refine ⟨X1 t y,X2 t (t-1-y),!![A,B;C,1-A],!![x,1;-N x,1-x],!![1,v;0,1],?_⟩
  rw [x_four,y_four t A B C hdet,s_four,u_four]
  apply eq2 <;>
    simp only [Matrix.add_apply,of_apply,cons_val_zero,cons_val_one]
  · unfold K0 at hx
    linear_combination -hx
  · linear_combination -hv
  · linear_combination -hy
  · unfold K0 P Q0 D0 H at hx
    unfold P Q0 D0 H
    linear_combination hx - hT

theorem canonical (a b c d : ℤ)
    (hb : b % 4 = 0) (hc : c % 4 = 0) (hc' : (c : ZMod 3) ≠ 1)
    (ht : (a+d) % 16 = 14) :
    ∃ A B C D E : M, A ^ 4 + B ^ 4 + C ^ 4 + D ^ 4 + E ^ 4 = !![a,b;c,d] := by
  let t := (a+d-6)/8
  have ht0 : a+d = 8*t+6 := by unfold t; omega
  have ht1 : t%2 = 1 := by unfold t; omega
  have ht2 : (t : ZMod 2) = 1 := by
    rw [← Int.cast_one (R := ZMod 2),ZMod.intCast_eq_intCast_iff]
    exact ht1
  have ht4 : (t : ZMod 4)^2 = 1 := by
    obtain ⟨k,hk⟩ : ∃ k : ℤ, t=2*k+1 := ⟨t/2,by omega⟩
    rw [hk]; push_cast
    exact (show ∀ k : ZMod 4, (2*k+1)^2=1 by decide) k
  have hp2 : ((P t : ℤ) : ZMod 2) = 1 := by
    unfold P; push_cast; rw [ht2]; decide
  have ho : ¬ 2 ∣ (P t).natAbs := by
    intro h
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (P t) 2).2 (Int.natCast_dvd.mpr h)
    exact one_ne_zero (hp2.symm.trans h')
  obtain ⟨r,s,u,q,hdet,hr,hs,hu,hq,hdiv⟩ := integral_shears t c (K0 t a) ho hc'
  have hv : (4:ℤ) ∣ b - H t * B1 t r s u q + 1 := by
    have hb4 : (b : ZMod 4) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1
    unfold H B1; push_cast
    rw [hb4,ht4,hu,hq]
    decide
  obtain ⟨v,hv⟩ := hv
  let x := K0 t a + H t*AA t r s u q
  obtain ⟨m,hm⟩ := hdiv
  change c - H t * F t r s - N x = P t*m at hm
  have hm2 : (m : ZMod 2) = 0 := by
    let π := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    have hr2 : (r : ZMod 2) = 1 := by simpa using congrArg π hr
    have hs2 : (s : ZMod 2) = 0 := by simpa using congrArg π hs
    have hx2 : ((N x : ℤ) : ZMod 2) = 1 := by
      unfold N; push_cast
      exact (show ∀ z : ZMod 2, z^2-z+1 = 1 by decide) x
    have hc2 : (c : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by omega)
    have he := congrArg (Int.cast : ℤ → ZMod 2) hm
    rw [Int.cast_mul (P t),hp2,one_mul] at he
    rw [← he,Int.cast_sub,hx2]
    unfold H F; push_cast; rw [hc2,ht2,hr2,hs2]
    decide
  have hm2' := (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).1 hm2
  let y := (m+t-1)/2
  have hy : m = 2*y-t+1 := by unfold y; omega
  rw [hy] at hm
  exact assemble a b c d t (AA t r s u q) (B1 t r s u q) (F t r s) x y v
    ht0 (Ydet _ _ _ _ _ hdet) rfl hv hm

def J : M := !![1,0;0,-1]

theorem Jsq : J * J = 1 := by
  unfold J
  rw [mul_fin_two,one_fin_two]
  norm_num

theorem Jpow (A : M) : (J*A*J)^4 = J*A^4*J := by
  have h : ∀ n : ℕ, (J*A*J)^n = J*A^n*J := by
    intro n
    induction n with
    | zero => simp [Jsq]
    | succ n ih =>
      rw [pow_succ,ih,pow_succ]
      have cancel (B : M) : J*(J*B) = B := by rw [←mul_assoc,Jsq,one_mul]
      simp only [mul_assoc,cancel]
  exact h 4

theorem exceptional (a b c d : ℤ) (_ha : a % 4 = 1) (hb : b % 4 = 0)
    (hc : c % 4 = 0) (_hd : d % 4 = 1) (ht : (a+d) % 16 = 14) :
    ∃ A B C D E : Matrix (Fin 2) (Fin 2) ℤ,
      A ^ 4 + B ^ 4 + C ^ 4 + D ^ 4 + E ^ 4 = !![a,b;c,d] := by
  by_cases hc' : (c : ZMod 3) = 1
  · obtain ⟨A,B,C,D,E,h⟩ := canonical a (-b) (-c) d (by omega) (by omega)
      (by rw [Int.cast_neg,hc']; decide) ht
    refine ⟨J*A*J,J*B*J,J*C*J,J*D*J,J*E*J,?_⟩
    simp only [Jpow,← add_mul,← mul_add]
    rw [h]
    unfold J
    rw [mul_fin_two,mul_fin_two]
    simp
  · exact canonical a b c d hb hc hc' ht

end MatrixFourth

namespace MatrixFourth

theorem five_suffice (X : Matrix (Fin 2) (Fin 2) ℤ) :
    ∃ A B C D E : Matrix (Fin 2) (Fin 2) ℤ, A^4 + B^4 + C^4 + D^4 + E^4 = X := by
  have eq : X = !![X 0 0,X 0 1;X 1 0,X 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [eq]
  by_cases h : X 0 0%4=1 ∧ X 0 1%4=0 ∧ X 1 0%4=0 ∧ X 1 1%4=1 ∧ (X 0 0+X 1 1)%16=14
  · obtain ⟨ha,hb,hc,hd,ht⟩ := h
    exact exceptional _ _ _ _ ha hb hc hd ht
  · exact Regular.regular _ _ _ _ h

/-- The uniform additive Waring property with exactly n terms. -/
def Covers (n : ℕ) : Prop :=
  ∀ X : Matrix (Fin 2) (Fin 2) ℤ, ∃ f : Fin n → Matrix (Fin 2) (Fin 2) ℤ,
    ∑ i, (f i)^4 = X

private theorem pad {n m : ℕ} (hn : Covers n) (hm : n ≤ m) : Covers m := by
  induction m, hm using Nat.le_induction with
  | base => exact hn
  | succ m _ ih =>
    intro X
    obtain ⟨f,h⟩ := ih X
    refine ⟨Fin.cons 0 f,?_⟩
    rw [Fin.sum_univ_succ]
    simp [h]

/-- The optimal number, with both quantifiers over integral matrices. -/
theorem waring_number : IsLeast {n : ℕ | Covers n} 5 := by
  constructor
  · intro X
    obtain ⟨A,B,C,D,E,h⟩ := five_suffice X
    refine ⟨![A,B,C,D,E],?_⟩
    simp [Fin.sum_univ_succ, ← add_assoc, h]
  · intro n hn
    by_contra! h
    obtain ⟨f,hf⟩ := pad (n:=n) hn (m:=4) (by omega) !![1,0;0,5]
    apply diag_not_four
    refine ⟨f 0,f 1,f 2,f 3,?_⟩
    simpa [Fin.sum_univ_succ, ← add_assoc] using hf


/-! ## Reduction modulo eight and the two corollaries -/

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

/-- Coverage by exactly n fourth powers over a coefficient ring R. -/
def CoversOver (R : Type) [CommRing R] (n : ℕ) : Prop :=
  ∀ X : Mat R, ∃ f : Fin n → Mat R, ∑ i, (f i)^4 = X

private theorem lift_matrix {m : ℕ} (X : Mat (ZMod m)) :
    ∃ Y : Mat ℤ, (Int.castRingHom (ZMod m)).mapMatrix Y = X := by
  refine ⟨X.map (fun x => (x.cast : ℤ)), ?_⟩
  ext i j
  exact ZMod.intCast_zmod_cast (X i j)

private theorem five_image {R : Type} [CommRing R] (Y : Mat ℤ) :
    ∃ f : Fin 5 → Mat R, ∑ i, (f i)^4 = (Int.castRingHom R).mapMatrix Y := by
  obtain ⟨f, hf⟩ := waring_number.1 Y
  refine ⟨fun i => (Int.castRingHom R).mapMatrix (f i), ?_⟩
  rw [← hf, map_sum]
  simp only [map_pow]

namespace Obstruction

private theorem mod_eight (A B C D : Mat (ZMod 8))
    (e : A^4 + B^4 + C^4 + D^4 = !![1, 0; 0, 5]) : False := by
  obtain ⟨a, rfl⟩ := lift_matrix A
  obtain ⟨b, rfl⟩ := lift_matrix B
  obtain ⟨c, rfl⟩ := lift_matrix C
  obtain ⟨d, rfl⟩ := lift_matrix D
  simp only [← map_pow, ← map_add] at e
  let reduce := ZMod.castHom (show 4 ∣ 8 by decide) (ZMod 4)
  let record := fun X : Mat (ZMod 8) =>
    (X 0 0 + X 1 1, reduce (X 0 0), reduce (X 0 1), reduce (X 1 0))
  have compat (Y : Mat ℤ) : record ((Int.castRingHom (ZMod 8)).mapMatrix Y) = stamp Y := by
    simp [record, stamp, RingHom.mapMatrix_apply]
  exact impossible_stamp a b c d ((compat _).symm.trans
    ((congrArg record e).trans (by decide +kernel)))

end Obstruction

private theorem optimal {R : Type} [CommRing R] (π : R →+* ZMod 8)
    (h : CoversOver R 5) : IsLeast {n : ℕ | CoversOver R n} 5 := by
  refine ⟨h, ?_⟩
  intro n hn
  by_contra! small
  have extend {k : ℕ} (hk : n ≤ k) : CoversOver R k := by
    induction k, hk using Nat.le_induction with
    | base => exact hn
    | succ k _ ih =>
      intro X
      obtain ⟨f,hf⟩ := ih X
      refine ⟨Fin.cons 0 f, ?_⟩
      rw [Fin.sum_univ_succ]
      simp [hf]
  obtain ⟨f,hf⟩ := extend (show n ≤ 4 by omega) !![1,0;0,5]
  have hd : π.mapMatrix !![1,0;0,5] = (!![1,0;0,5] : Mat (ZMod 8)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    simpa only [Nat.cast_ofNat] using map_natCast π 5
  have eq := (congrArg (π.mapMatrix (m := Fin 2)) hf).trans hd
  simp only [map_sum, map_pow] at eq
  apply Obstruction.mod_eight (π.mapMatrix (f 0)) (π.mapMatrix (f 1))
    (π.mapMatrix (f 2)) (π.mapMatrix (f 3))
  simpa [Fin.sum_univ_succ, ← add_assoc] using eq

/-- The same minimum over every positive modulus divisible by eight. -/
theorem waring_number_zmod (m : ℕ) [NeZero m] (hm : 8 ∣ m) :
    IsLeast {n : ℕ | CoversOver (ZMod m) n} 5 := by
  apply optimal (ZMod.castHom hm (ZMod 8))
  intro X
  obtain ⟨Y, rfl⟩ := lift_matrix X
  exact five_image Y

/-- The image of the five-term sum is compact and contains all integral matrices. -/
theorem waring_number_padic :
    IsLeast {n : ℕ | CoversOver ℤ_[2] n} 5 := by
  apply optimal (PadicInt.toZModPow (p := 2) 3)
  let S := fun f : Fin 5 → Mat ℤ_[2] => ∑ i, (f i)^4
  let _ : CompactSpace (Mat ℤ_[2]) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[2]))
  have hc : Continuous S := continuous_finsetSum _ fun i _ => (continuous_apply i).pow 4
  have hd : DenseRange ((Int.castRingHom ℤ_[2]).mapMatrix (m := Fin 2)) :=
    DenseRange.piMap (fun _ : Fin 2 =>
      DenseRange.piMap (fun _ : Fin 2 => PadicInt.denseRange_intCast (p := 2)))
  intro X
  exact hd.induction_on (p := fun Y => Y ∈ Set.range S) X
    (isCompact_range hc).isClosed (fun Y => five_image Y)

#print axioms diag_not_four
#print axioms five_suffice
#print axioms waring_number
#print axioms waring_number_zmod
#print axioms waring_number_padic
end MatrixFourth
