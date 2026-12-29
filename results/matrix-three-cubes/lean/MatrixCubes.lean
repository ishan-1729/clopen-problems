import Mathlib

/-!
# Three cubes over orders

We use a finite free integral domain over the integers as our model of an order.
The discriminant is computed in the given integral basis.
-/
open Matrix Ideal Module
namespace OrderCubes

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [IsDomain R] [CharZero R] in
private theorem nilTrace (B : Basis ι ℤ R) {x : R} (h : 3 ∣ x ^ 3) :
    (Algebra.trace ℤ R x : ZMod 3) = 0 := by
  classical
  let f := Int.castRingHom (ZMod 3)
  let g := f.mapMatrix (m := ι)
  have hn : IsNilpotent (g (Algebra.leftMulMatrix B x)) := by
    refine ⟨3, ?_⟩
    obtain ⟨y, hy⟩ := h
    rw [← map_pow, ← map_pow, hy, map_mul, map_mul]
    rw [map_ofNat, map_ofNat]
    have h3 : (3 : Matrix ι ι (ZMod 3)) = 0 := by
      ext i j; simp [Matrix.ofNat_apply]; intro; decide
    rw [h3, zero_mul]
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [Algebra.trace_eq_matrix_trace B]
  simpa [g, f, Matrix.trace, Matrix.diag_apply] using ht

omit [IsDomain R] [CharZero R] in
private theorem noNil (B : Basis ι ℤ R) (hd : ¬3 ∣ Algebra.discr ℤ B)
    {x : R} (hx : 3 ∣ x ^ 3) : 3 ∣ x := by
  classical
  let f := Int.castRingHom (ZMod 3)
  let A := f.mapMatrix (Algebra.traceMatrix ℤ B)
  have hd' : A.det ≠ 0 := by
    unfold A
    rw [← RingHom.map_det]
    change (Algebra.discr ℤ B : ZMod 3) ≠ 0
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hd
  let v : ι → ZMod 3 := fun i => f (B.repr x i)
  have hv : A *ᵥ v = 0 := by
    funext i
    have ht := nilTrace B (x := B i * x) (by rw [mul_pow]; exact dvd_mul_of_dvd_right hx _)
    have he : B i * x = ∑ j, (B.repr x j) • (B i * B j) := by
      conv => lhs; rhs; rw [← B.sum_repr x]
      rw [Finset.mul_sum]
      simp_rw [mul_smul_comm]
    rw [he, map_sum, Int.cast_sum] at ht
    simp only [map_smul] at ht
    simp only [zsmul_eq_mul, Int.cast_mul] at ht
    simpa [A, v, f, Matrix.mulVec, dotProduct, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, mul_comm] using ht
  have hz := Matrix.mulVec_injective_of_det_ne_zero hd' (hv.trans (Matrix.mulVec_zero A).symm)
  have hdv (i : ι) : 3 ∣ B.repr x i := by
    have hi : (B.repr x i : ZMod 3) = 0 := congrFun hz i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
  choose z hz' using hdv
  refine ⟨∑ i, z i • B i, ?_⟩
  conv => lhs; rw [← B.sum_repr x]
  simp only [hz', mul_smul, zsmul_eq_mul, Int.cast_ofNat, Finset.mul_sum]

abbrev modThree (R : Type*) [CommRing R] := Ideal.span ({3} : Set R)

theorem frobenius (B : Basis ι ℤ R) (hd : ¬3 ∣ Algebra.discr ℤ B) :
    Function.Bijective (fun x : R ⧸ modThree R => x ^ 3) := by
  have : Module.Finite ℤ R := Module.Finite.of_basis B
  have : Ring.HasFiniteQuotients R := Ring.HasFiniteQuotients.of_module_finite ℤ _
  have : NeZero (modThree R) := ⟨by simp [modThree]⟩
  let f := Ideal.Quotient.mk (modThree R)
  have he (x : R) : f x = 0 ↔ 3 ∣ x := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have h3 : (3 : R ⧸ modThree R) = 0 := by rw [← map_ofNat f, he]
  suffices Function.Injective (fun x : R ⧸ modThree R => x ^ 3) from
    ⟨this, Finite.surjective_of_injective this⟩
  intro a b hab
  change a ^ 3 = b ^ 3 at hab
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (a - b)
  change f x = a - b at hx
  apply sub_eq_zero.mp
  rw [← hx, he]
  apply noNil B hd
  rw [← he, map_pow, hx]
  linear_combination hab + (a * b ^ 2 - a ^ 2 * b) * h3

omit [DecidableEq ι] in
theorem noThreeUnit (B : Basis ι ℤ R) : ¬ (3 : R) ∣ 1 := by
  classical
  have : Module.Free ℤ R := Module.Free.of_basis B
  have : Module.Finite ℤ R := Module.Finite.of_basis B
  intro h
  have hu := (isUnit_iff_dvd_one.mpr h).map (Algebra.norm ℤ (S := R))
  change IsUnit (Algebra.norm ℤ (↑(3 : ℕ) : R)) at hu
  rw [Algebra.norm_natCast, isUnit_pow_iff (Module.finrank_pos (R := ℤ) (M := R)).ne'] at hu
  norm_num [Int.isUnit_iff] at hu

end OrderCubes

/-! ## The two-cube obstruction -/

open Matrix Module Ideal
namespace OrderCubes

abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable {R : Type*} [CommRing R]

theorem trCube (A : M R) : (A ^ 3).trace = A.trace ^ 3 - 3 * A.trace * A.det := by
  simp [trace_fin_two, det_fin_two, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem traceNine (t d v w : R) :
    (t+3*v)^3 - 3*(t+3*v)*(d+3*w) - (t^3-3*t*d) =
    9*(t^2*v + 3*t*v^2 + 3*v^3 - t*w - v*d - 3*v*w) := by ring

variable [IsDomain R] [CharZero R] {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem noDiff (B : Basis ι ℤ R) (hd : ¬3 ∣ Algebra.discr ℤ B)
    (X Y : M R) (h : X ^ 3 - Y ^ 3 = !![3, 0; 0, 0]) : False := by
  let f := Ideal.Quotient.mk (modThree R)
  have he (x y : R) : f x = f y ↔ 3 ∣ x - y :=
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  have h3 : f 3 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr dvd_rfl)
  have hm : f.mapMatrix (X^3) = f.mapMatrix (Y^3) := by
    rw [← sub_eq_zero, ← map_sub, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [RingHom.mapMatrix_apply,Matrix.map_apply]
      <;> simp [h3]
  have hdet : f X.det = f Y.det := by
    apply (frobenius B hd).1
    change f X.det ^ 3 = f Y.det ^ 3
    rw [← map_pow, ← map_pow, ← det_pow, ← det_pow, RingHom.map_det, RingHom.map_det, hm]
  have ht : (X ^ 3).trace - (Y ^ 3).trace = 3 := by
    rw [← Matrix.trace_sub, h]; simp [Matrix.trace_fin_two]
  rw [trCube,trCube] at ht
  have htt : f X.trace = f Y.trace := by
    apply (frobenius B hd).1
    apply_fun f at ht
    simp only [map_sub,map_pow,map_mul,h3,zero_mul,sub_zero,sub_eq_zero] at ht
    exact ht
  obtain ⟨v,hv⟩ := (he _ _).mp htt
  obtain ⟨w,hw⟩ := (he _ _).mp hdet
  rw [sub_eq_iff_eq_add.mp hv, sub_eq_iff_eq_add.mp hw, add_comm (3*v), add_comm (3*w),
    traceNine] at ht
  exact noThreeUnit B (by
    refine ⟨Y.trace^2*v + 3*Y.trace*v^2 + 3*v^3 - Y.trace*w - v*Y.det - 3*v*w, ?_⟩
    apply mul_left_cancel₀ (by norm_num : (3 : R) ≠ 0)
    linear_combination -ht)

theorem notTwo (B : Basis ι ℤ R) (hd : ¬3 ∣ Algebra.discr ℤ B) :
    ¬ ∃ X Y : M R, X ^ 3 + Y ^ 3 = !![3, 0; 0, 0] := by
  rintro ⟨X,Y,h⟩
  apply noDiff B hd X (-Y)
  rw [show (-Y)^3 = -(Y^3) by simp [pow_succ], sub_neg_eq_add, h]

end OrderCubes

/-! ## Chinese remaindering and avoidance -/

open Ideal Polynomial
namespace OrderCubes
variable {R : Type*} [CommRing R]

abbrev red (p : Ideal R) := Ideal.Quotient.mk p

theorem powerMem {m x : R} [Ring.HasFiniteQuotients R] (hm : m ≠ 0)
    (h : ∀ (p : Ideal R) [p.IsMaximal], red p m = 0 → red p x = 0) :
    ∃ n : ℕ, m ∣ x^n := by
  have hx : x ∈ (Ideal.span {m}).radical := by
    rw [radical_eq_sInf, mem_sInf]
    intro p hp
    obtain ⟨hl, hpr⟩ := hp
    have hpm := (span_singleton_le_iff_mem p).mp hl
    have : p.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime (P := p) (by
      rintro rfl; exact hm hpm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h p (Ideal.Quotient.eq_zero_iff_mem.mpr hpm))
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, mem_span_singleton.mp hn⟩

theorem coprimeOf {m x : R}
    (h : ∀ (p : Ideal R) [p.IsMaximal], red p m = 0 → red p x ≠ 0) : IsCoprime m x := by
  change ∃ a b, a * m + b * x = 1
  rw [← mem_span_pair]
  by_contra hn
  obtain ⟨p, hp, hl⟩ := exists_le_maximal (Ideal.span {m,x}) (by
    intro htop; apply hn; rw [htop]; exact Submodule.mem_top)
  apply h p
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hl (subset_span (by simp)))
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hl (subset_span (by simp)))

variable [Ring.HasFiniteQuotients R]

theorem patch {m : R} (hm : m ≠ 0) (P : ∀ p : Ideal R, (R ⧸ p) → Prop)
    (he : ∀ (p : Ideal R) [p.IsMaximal], red p m = 0 → ∃ x, P p x) :
    ∃ t : R, ∀ (p : Ideal R) [p.IsMaximal], red p m = 0 → P p (red p t) := by
  let S : Set (Ideal R) := {p | p.IsMaximal ∧ m ∈ p}
  have hS : S.Finite := (Ring.HasFiniteQuotients.finite_setOfPred_mem m hm).subset (fun _ h => h.2)
  have := hS.to_subtype
  have hc : Pairwise (Function.onFun IsCoprime (fun i : S => i.val)) := by
    intro i j hij
    have : i.val.IsMaximal := i.property.1
    have : j.val.IsMaximal := j.property.1
    exact isCoprime_of_isMaximal (fun e => hij (Subtype.ext e))
  have hh (i : S) : ∃ x, P i.val x := by
    have : i.val.IsMaximal := i.property.1
    exact he _ (Ideal.Quotient.eq_zero_iff_mem.mpr i.property.2)
  choose z hz using hh
  obtain ⟨t, ht⟩ := Ideal.pi_quotient_surjective hc z
  refine ⟨t, ?_⟩
  intro p hp hpm
  let i : S := ⟨p, hp, Ideal.Quotient.eq_zero_iff_mem.mp hpm⟩
  change P i.val (Ideal.Quotient.mk i.val t)
  rw [ht i]
  exact hz i

variable [IsDomain R] [CharZero R]

omit [Ring.HasFiniteQuotients R] in
theorem escape {m : R} (hm : m ≠ 0) (a : R) {F : R[X]} (hn : F ≠ 0) :
    ∃ t : R, F.eval (a + m*t) ≠ 0 := by
  let f : R → R := fun t => a + m*t
  have hi : Function.Injective f := by
    intro x y he
    exact mul_left_cancel₀ hm (add_left_cancel he)
  by_contra! h
  exact Set.infinite_range_of_injective hi ((Polynomial.finite_setOfPred_isRoot hn).subset (by
    rintro _ ⟨x,rfl⟩; exact h x))

end OrderCubes

/-! ## Congruences at the primes above three -/

open Ideal
namespace OrderCubes

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Ring.HasFiniteQuotients R]

abbrev PerfectThree (R : Type*) [CommRing R] :=
  Function.Bijective (fun x : R ⧸ modThree R => x ^ 3)

omit [IsDomain R] [CharZero R] [Ring.HasFiniteQuotients R] in
theorem rootThree (hf : PerfectThree R) (x : R) : ∃ t : R, 3 ∣ x - t^3 := by
  obtain ⟨u, hu⟩ := hf.2 (red (modThree R) x)
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨t,mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  rw [map_pow]; exact hu.symm

omit [IsDomain R] in
/-- Every quotient of the order in characteristic three is reduced. -/
theorem reduceThree (hf : PerfectThree R) {J : Ideal R} (h3 : (3 : R) ∈ J)
    {x : R} (h : ∀ (p : Ideal R) [p.IsMaximal], J ≤ p → red p x = 0) : x ∈ J := by
  have hn : J ≠ ⊥ := by
    rintro rfl
    have : (3 : R) = 0 := h3
    exact (by norm_num : (3 : R) ≠ 0) this
  have : Finite (R ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hn
  have hsur : Function.Surjective (fun z : R ⧸ J => z ^ 3) := by
    intro y
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨t,ht⟩ := rootThree hf v
    refine ⟨red J t, ?_⟩
    change red J t ^ 3 = red J v
    rw [← map_pow, eq_comm, Ideal.Quotient.eq]
    exact (span_singleton_le_iff_mem J).mpr h3 (mem_span_singleton.mpr ht)
  have hi := Finite.injective_iff_surjective.mpr hsur
  have hx : x ∈ J.radical := by
    rw [radical_eq_sInf, mem_sInf]
    intro p hp
    obtain ⟨hl, hpr⟩ := hp
    have : p.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime (P := p)
      (fun h0 => hn (bot_unique (h0 ▸ hl)))
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h p hl)
  obtain ⟨n, hn'⟩ := hx
  have hk (k : ℕ) (he : red J x ^ (3 ^ k) = 0) : red J x = 0 := by
    induction k with
    | zero => simpa using he
    | succ k ih =>
      apply ih
      apply hi
      rw [pow_succ, pow_mul] at he
      simpa using he
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hk n
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.mem_of_dvd _ (pow_dvd_pow x (le_of_lt (Nat.lt_pow_self (by decide : 1 < 3)))) hn'

omit [IsDomain R] in
theorem regularThree (hf : PerfectThree R) (x : R) : ∃ l : R, 3 ∣ x - x^3*l := by
  obtain ⟨l,hl⟩ := patch (by norm_num : (3 : R) ≠ 0)
      (fun p l => red p x - red p x ^ 3 * l = 0) (by
    intro p hp _
    let := Ideal.Quotient.field p
    by_cases hx : red p x = 0
    · exact ⟨0, by simp [hx]⟩
    exact ⟨red p x / red p x ^ 3, by rw [mul_div_cancel₀ _ (pow_ne_zero _ hx), sub_self]⟩)
  refine ⟨l,mem_span_singleton.mp (reduceThree hf
    (show (3 : R) ∈ modThree R from mem_span_singleton.mpr dvd_rfl) ?_)⟩
  intro p hp hs
  rw [map_sub, map_mul, map_pow]
  exact hl p (Ideal.Quotient.eq_zero_iff_mem.mpr ((span_singleton_le_iff_mem p).mp hs))

omit [IsDomain R] in
theorem diagMem (hf : PerfectThree R) {b α x : R} (ha : ∃ w : R, 9 ∣ α*w - 3)
    (h : ∀ (p : Ideal R) [p.IsMaximal], red p b = 0 → red p α = 0 →
      red p 3 = 0 ∧ red p x = 0) : x ∈ Ideal.span {b, α} := by
  let J := Ideal.span ({b, α} : Set R)
  have hb : b ∈ J := subset_span (by simp)
  have hα : α ∈ J := subset_span (by simp)
  obtain ⟨w,t,ht⟩ := ha
  have h3 : (3 : R) ∈ J := by
    let K := J ⊔ Ideal.span {1+3*t}
    have hK : K = ⊤ := by
      by_contra hne
      obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal K hne
      obtain ⟨hj,hu⟩ := sup_le_iff.mp hle
      have h0 := (h p (Ideal.Quotient.eq_zero_iff_mem.mpr (hj hb))
        (Ideal.Quotient.eq_zero_iff_mem.mpr (hj hα))).1
      have hh := Ideal.Quotient.eq_zero_iff_mem.mpr ((span_singleton_le_iff_mem p).mp hu)
      change red p _ = 0 at hh
      rw [map_add, map_mul, map_one, h0, zero_mul, add_zero] at hh
      exact one_ne_zero hh
    obtain ⟨v,hv,y,hy,he⟩ := Submodule.mem_sup.mp
      (show (1 : R) ∈ K by rw [hK]; exact Submodule.mem_top)
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy
    have hα' : 3 * (1+3*t) = α*w := by linear_combination -ht
    rw [← mul_one (3 : R), ← he, mul_add, ← mul_assoc, hα']
    exact J.add_mem (J.mul_mem_left _ hv) (J.mul_mem_right _ (J.mul_mem_right _ hα))
  apply reduceThree hf h3
  intro p hp hl
  exact (h p (Ideal.Quotient.eq_zero_iff_mem.mpr (hl hb))
    (Ideal.Quotient.eq_zero_iff_mem.mpr (hl hα))).2

end OrderCubes

/-! ## Choosing two lifts modulo nine -/

open Ideal
namespace OrderCubes

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Ring.HasFiniteQuotients R]

omit [IsDomain R] [CharZero R] [Ring.HasFiniteQuotients R] in
private theorem change3 {x y : R} (h : 3 ∣ x - y) : 9 ∣ x^3 - y^3 := by
  obtain ⟨z,hz⟩ := h
  refine ⟨y^2*z + 3*y*z^2 + 3*z^3,?_⟩
  rw [sub_eq_iff_eq_add.mp hz]; ring

omit [IsDomain R] [CharZero R] [Ring.HasFiniteQuotients R] in
private theorem shift (x y k : R) {a b : R} (h : 3 ∣ x^2*a + y^2*b - k)
    (d : R) {l : R} (hl : d - d^3*l = 3*(k+1)) :
    ∃ α : R, 3*α = 3*d + x^3 + y^3 - (x+3*a)^3 - (y+3*b)^3 ∧
      ∃ w : R, 9 ∣ α*w - 3 := by
  obtain ⟨q,hq⟩ := h
  let t := q + (x*a^2+a^3) + (y*b^2+b^3)
  let α := d - 3*k - 9*t
  refine ⟨α,?_,1-α^2*l,?_⟩
  · unfold α t
    linear_combination 9 * hq
  · obtain ⟨c,hc⟩ := change3 (show 3 ∣ α - d from ⟨-k-3*t,by unfold α;ring⟩)
    refine ⟨-t-c*l,?_⟩
    have he : α = d - 3*k - 9*t := rfl
    linear_combination he + hl - l * hc

omit [IsDomain R] in
/-- Choose the two classes modulo nine to bound the contribution from primes
above three to the diagonal modulus. -/
theorem adjust (hf : PerfectThree R) (T : R) :
    ∃ a b : R, ∀ x y : R, 9 ∣ x-a → 9 ∣ y-b →
      3 ∣ x^3 + T ∧ 3 ∣ y-x-1 ∧
      ∃ α : R, 3*α = T+1-x^3-y^3 ∧ ∃ w : R, 9 ∣ α*w - 3 := by
  obtain ⟨r,k,hk⟩ := rootThree hf (-T)
  let d := -k-r^3-r^2-r
  have hd : 3*d + r^3 + (r+1)^3 = T+1 := by unfold d;linear_combination hk
  obtain ⟨l,z,hz⟩ := regularThree hf d
  let c := z - 1
  let m := (2*r+3)*c
  let n := (1-2*r)*c
  have hmn : r^2*m + (r+1)^2*n = c := by unfold m n; ring
  refine ⟨r+3*m,r+1+3*n,?_⟩
  rintro x y ⟨u,hu⟩ ⟨v,hv⟩
  let a := m+3*u
  let b := n+3*v
  have hax : x = r+3*a := by unfold a;linear_combination hu
  have hby : y = r+1+3*b := by unfold b;linear_combination hv
  rw [hax,hby]
  refine ⟨⟨-k+3*r^2*a+9*r*a^2+9*a^3,?_⟩,⟨b-a,by ring⟩,?_⟩
  · linear_combination -hk
  · rw [← hd]
    apply shift r (r+1) c _ d (l := l)
    · unfold c;simpa using hz
    · exact ⟨r^2*u+(r+1)^2*v,by unfold a b;linear_combination hmn⟩

end OrderCubes

/-! ## Avoiding the remaining exceptional primes -/

open Ideal Polynomial
namespace OrderCubes

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Ring.HasFiniteQuotients R]

/-- Simultaneous congruences modulo nine and at residue fields away from three,
avoiding the zero set of a nonzero polynomial. -/
private theorem pick {m : R} (hm : m ≠ 0) (a : R) {F : R[X]} (hn : F ≠ 0)
    (P : ∀ p : Ideal R, (R ⧸ p) → Prop)
    (he : ∀ (p : Ideal R) [p.IsMaximal], red p m = 0 → (3 : R ⧸ p) ≠ 0 → ∃ x, P p x) :
    ∃ x : R, 9 ∣ x-a ∧ F.eval x ≠ 0 ∧
      ∀ (p : Ideal R) [p.IsMaximal], red p m = 0 → (3 : R ⧸ p) ≠ 0 → P p (red p x) := by
  obtain ⟨b,hb⟩ := patch hm (fun p y =>
      (3 : R ⧸ p) ≠ 0 → P p (red p a + 9 * y)) (by
    intro p hp hp0
    let := Ideal.Quotient.field p
    by_cases h3 : (3 : R ⧸ p) = 0
    · exact ⟨0,fun h => False.elim (h h3)⟩
    obtain ⟨x,hx⟩ := he p hp0 h3
    have h9 : (9 : R ⧸ p) ≠ 0 := by rw [show (9 : R ⧸ p) = 3^2 by ring]; exact pow_ne_zero _ h3
    exact ⟨(x-red p a)/9,fun _ => by rw [mul_div_cancel₀ _ h9,add_sub_cancel]; exact hx⟩)
  obtain ⟨t,ht⟩ := escape (mul_ne_zero (by norm_num : (9 : R) ≠ 0) hm) (a + 9*b) hn
  refine ⟨_,⟨b+m*t,by ring⟩,ht,?_⟩
  intro p hp hpm h3
  rw [map_add,map_add,map_mul,map_mul,map_mul,map_ofNat,hpm,mul_zero,zero_mul,add_zero]
  exact hb p hpm h3

omit [IsDomain R] [CharZero R] [Ring.HasFiniteQuotients R] in
private theorem cubicNe {w : R} (hw : w ≠ 0) (d : R) : C d - C w * X ^ 3 ≠ 0 := by
  intro he
  have h0 := congrArg (Polynomial.eval 0) he
  have h1 := congrArg (Polynomial.eval 1) he
  simp at h0 h1
  exact hw (by linear_combination h0 - h1)

theorem chooseX {b : R} (hb : b ≠ 0) (T x₀ : R) :
    ∃ x : R, 9 ∣ x - x₀ ∧ (T+1-2*x^3) * (4*(T+1-2*x^3)-9) ≠ 0 ∧
      ∀ (p : Ideal R) [p.IsMaximal], red p (2*b) = 0 → (3 : R ⧸ p) ≠ 0 → red p x = 1 := by
  have hn := mul_ne_zero (cubicNe (by norm_num : (2 : R) ≠ 0) (T+1))
    (cubicNe (by norm_num : (8 : R) ≠ 0) (4*(T+1)-9))
  obtain ⟨x,hx,hnx,hxp⟩ := pick (mul_ne_zero (by norm_num : (2 : R) ≠ 0) hb)
    x₀ hn (fun _ x => x = 1) (fun _ _ _ _ => ⟨1,rfl⟩)
  refine ⟨x,hx,?_,hxp⟩
  simp only [eval_mul,eval_sub,eval_C,eval_pow,eval_X] at hnx
  rw [show 4*(T+1-2*x^3)-9 = 4*(T+1)-9-8*x^3 by ring]
  exact hnx

theorem chooseY {b T x : R} (hb : b ≠ 0) (y₀ : R)
    (hne : (T+1-2*x^3)*(4*(T+1-2*x^3)-9) ≠ 0)
    (hx : ∀ (p : Ideal R) [p.IsMaximal], red p (2*b) = 0 → (3 : R ⧸ p) ≠ 0 → red p x = 1) :
    ∃ y : R, 9 ∣ y - y₀ ∧ T+1-x^3-y^3 ≠ 0 ∧
      ∀ (p : Ideal R) [p.IsMaximal], (3 : R ⧸ p) ≠ 0 →
        (red p (2*b) = 0 → red p (T+1-x^3-y^3) ≠ 0) ∧
        (red p (2*b*((T+1-2*x^3)*(4*(T+1-2*x^3)-9))) = 0 →
          red p (x^2+x*y+y^2) ≠ 0) := by
  let m := 2*b*((T+1-2*x^3)*(4*(T+1-2*x^3)-9))
  have hm : m ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hb) hne
  obtain ⟨y,hy,hn,hp⟩ := pick hm y₀ (cubicNe one_ne_zero (T+1-x^3))
      (fun p y => (red p (2*b) = 0 → red p T + 1 - red p x ^ 3 - y^3 ≠ 0) ∧
        red p x ^ 2 + red p x * y + y^2 ≠ 0) (by
    intro p hp _ h3
    by_cases h2 : red p (2*b) = 0
    · rw [hx p h2 h3]
      by_cases hT : red p T = 0
      · refine ⟨1,fun _ => ?_,?_⟩
        · simp [hT]
        · convert h3 using 1; ring
      exact ⟨0,fun _ => by simp [hT], by simp⟩
    by_cases hx0 : red p x = 0
    · exact ⟨1,fun h => False.elim (h2 h),by simp [hx0]⟩
    exact ⟨0,fun h => False.elim (h2 h),by simp [hx0]⟩)
  refine ⟨y,hy,by simpa using hn,?_⟩
  intro p hmax h3
  constructor
  · intro h
    have hpm : red p m = 0 := by unfold m; rw [map_mul,h,zero_mul]
    simp only [map_sub,map_add,map_one,map_pow]
    exact (hp p hpm h3).1 h
  · intro h
    simp only [map_add,map_pow,map_mul]
    exact (hp p h h3).2

end OrderCubes

/-! ## A quadratic congruence and its lift -/

open Ideal Polynomial
namespace OrderCubes

/-- Solving a binary quadratic over the residue field. A second intersection
with a line through a point at s = 0 gives a solution off that axis. -/
private theorem binary {K : Type*} [Field K] [Finite K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {q D : K} (hq : q ≠ 0) (hd : D ≠ 0) :
    ∃ t s : K, s ≠ 0 ∧ t ^ 2 + q*s^2 = D := by
  let := Fintype.ofFinite K
  have hchar : ringChar K ≠ 2 := by
    intro he
    have hv := (ringChar.spec K 2).mpr (by rw [he])
    exact h2 (by simpa using hv)
  obtain ⟨t,s,h⟩ := FiniteField.exists_root_sum_quadratic
    (degree_X_pow_sub_C (n := 2) (by decide) D)
    (degree_C_mul_X_pow 2 hq) (FiniteField.odd_card_of_char_ne_two hchar)
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul] at h
  by_cases hs : s = 0
  · subst s
    have ht : t ^ 2 = D := by linear_combination h
    have ht0 : t ≠ 0 := fun h0 => hd (by rw [← ht, h0]; ring)
    obtain ⟨k,hk,hkq⟩ : ∃ k : K, k ≠ 0 ∧ k ^ 2 + q ≠ 0 := by
      by_cases he : (1 : K)^2 + q = 0
      · exact ⟨2, h2, fun ht' => h3 (by linear_combination ht' - he)⟩
      exact ⟨1, one_ne_zero, he⟩
    let a := -2*t*k / (k^2 + q)
    have ha : a ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) ht0) hk) hkq
    have hev : a * (k^2 + q) = -2*t*k := div_mul_cancel₀ _ hkq
    exact ⟨t+k*a, a, ha, by linear_combination ht + a * hev⟩
  · exact ⟨t,s,hs,by linear_combination h⟩

private theorem point {K : Type*} [Field K] [Finite K] {b α : K}
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hb : b ≠ 0) (ha : α ≠ 0) (hd : 4 * α - 3 ≠ 0) :
    ∃ z s : K, s ≠ 0 ∧ b * s ^ 2 = α * (z * (1-z) - (1-α)) := by
  obtain ⟨t,s,hs,he⟩ := binary h2 h3 (div_ne_zero hb ha) hd
  refine ⟨(1-t)/2,s/2,div_ne_zero hs h2,?_⟩
  field_simp at he ⊢
  linear_combination he

variable {R : Type*} [CommRing R]

private theorem lift {u b c : R} (hb : IsCoprime u (2*b)) (s : R)
    (hs : IsCoprime u s) (n : ℕ) (hn : u ∣ (b*s^2 - c)^n) :
    ∃ t : R, IsCoprime u t ∧ u ∣ b*t^2 - c := by
  induction n generalizing s with
  | zero =>
    exact ⟨s, hs, dvd_trans (by simpa using hn : u ∣ 1) (one_dvd _)⟩
  | succ n ih =>
    by_cases hz : n = 0
    · exact ⟨s, hs, by simpa [hz] using hn⟩
    let E := b*s^2 - c
    obtain ⟨v,w,hw⟩ := hb.mul_right hs
    let t := s - w*E
    have he : b*t^2-c = E^2*(b*w^2) + u*v*E := by
      unfold t
      have hE : b*s^2 - c = E := rfl
      linear_combination -E * hw + hE
    have ht : IsCoprime u t := by
      apply coprimeOf
      intro p hp hu
      have hE : red p E = 0 := by
        apply eq_zero_of_pow_eq_zero (n := n+1)
        rw [← map_pow]
        obtain ⟨k,hk⟩ := hn
        unfold E
        rw [hk, map_mul, hu, zero_mul]
      unfold t
      rw [map_sub, map_mul, hE, mul_zero, sub_zero]
      intro hzero
      obtain ⟨i,j,he'⟩ := hs
      apply_fun red p at he'
      rw [map_add,map_mul,map_mul,hzero,hu,map_one] at he'
      simp at he'
    apply ih t ht
    let f := red (Ideal.span {u})
    have hf (x : R) : f x = 0 ↔ u ∣ x := Ideal.Quotient.eq_zero_iff_mem.trans mem_span_singleton
    have hev : u ∣ E^(2*n) := dvd_trans hn (pow_dvd_pow E (by omega : n+1 ≤ 2*n))
    rw [← hf, he, map_pow, map_add, map_mul f (u*v), map_mul f u, (hf u).mpr dvd_rfl,
      zero_mul, zero_mul, add_zero, ← map_pow, mul_pow, ← pow_mul, map_mul,
      (hf _).mpr hev, zero_mul]

variable [Ring.HasFiniteQuotients R]

theorem conic {u b α : R} (hu : u ≠ 0) (h :
    ∀ (p : Ideal R) [p.IsMaximal], red p u = 0 →
      (2 : R ⧸ p) ≠ 0 ∧ (3 : R ⧸ p) ≠ 0 ∧ red p b ≠ 0 ∧
      red p α ≠ 0 ∧ 4 * red p α - 3 ≠ 0) :
    ∃ z s : R, IsCoprime u s ∧ u ∣ b*s^2 - α*(z*(1-z)-(1-α)) := by
  obtain ⟨z,hz⟩ := patch hu (fun p z => ∃ s : R ⧸ p, s ≠ 0 ∧
      red p b * s^2 = red p α * (z*(1-z)-(1-red p α))) (by
    intro p hp hpu
    let := Ideal.Quotient.field p
    have : Finite (R ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient (by
      rintro rfl; exact hu (Ideal.Quotient.eq_zero_iff_mem.mp hpu))
    obtain ⟨h2,h3,hb,ha,hd⟩ := h p hpu
    exact point h2 h3 hb ha hd)
  obtain ⟨s,hs⟩ := patch hu (fun p s => s ≠ 0 ∧
      red p b * s^2 = red p α * (red p z*(1-red p z)-(1-red p α))) hz
  obtain ⟨n,hn⟩ := powerMem (x := b*s^2 - α*(z*(1-z)-(1-α))) hu (by
    intro p hp hpu
    simp only [map_sub,map_mul,map_one,map_pow,(hs p hpu).2, sub_self])
  refine ⟨z,lift ?_ s (coprimeOf (fun p _ hpu => (hs p hpu).1)) n hn⟩
  apply coprimeOf
  intro p hp hpu
  obtain ⟨h2,_,hb,_⟩ := h p hpu
  rw [map_mul,map_ofNat]
  exact mul_ne_zero h2 hb

end OrderCubes

/-! ## The two moduli -/

open Ideal
namespace OrderCubes

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Ring.HasFiniteQuotients R]

/-- All congruences needed for the two distinct entries. -/
theorem parameters (hf : PerfectThree R) (h3 : ¬ (3 : R) ∣ 1)
    {a b d : R} (hb : b ≠ 0)
    (hp : ∀ (p : Ideal R) [p.IsMaximal], red p 3 = 0 → red p b = 0 → red p (a-d) = 0) :
    ∃ x y α z s : R,
      3*α = a+d+1-x^3-y^3 ∧
      (a-x^3 ∈ Ideal.span {b,α}) ∧
      IsCoprime (x^2+x*y+y^2) b ∧ IsCoprime (x^2+x*y+y^2) α ∧
      IsCoprime (x^2+x*y+y^2) s ∧
      x^2+x*y+y^2 ∣ b*s^2 - α*(z*(1-z)-(1-α)) := by
  let T := a+d
  obtain ⟨x₀,y₀,h₀⟩ := adjust hf T
  obtain ⟨x,hx,hnx,hxp⟩ := chooseX hb T x₀
  obtain ⟨y,hy,_,hyp⟩ := chooseY hb y₀ hnx hxp
  obtain ⟨hxt,hyx,α,hα,h9⟩ := h₀ x y hx hy
  let u := x^2+x*y+y^2
  have hunit (p : Ideal R) [p.IsMaximal] (h : red p 3 = 0) : red p u = 1 := by
    obtain ⟨k,hk⟩ := hyx
    apply_fun red p at hk
    rw [map_sub,map_sub,map_one,map_mul,h,zero_mul] at hk
    rw [map_ofNat] at h
    unfold u
    rw [map_add,map_add,map_mul,map_pow,map_pow,
      show red p y = red p x+1 by linear_combination hk]
    linear_combination ((red p x)^2 + red p x)*h
  have hu : u ≠ 0 := by
    obtain ⟨p,hpm,hp3⟩ := Ideal.exists_le_maximal (modThree R) (by
      intro htop
      exact h3 (mem_span_singleton.mp (show (1 : R) ∈ modThree R by rw [htop]; exact Submodule.mem_top)))
    intro hz
    have he := hunit p (Ideal.Quotient.eq_zero_iff_mem.mpr ((span_singleton_le_iff_mem p).mp hp3))
    rw [hz,map_zero] at he
    exact zero_ne_one he
  have hc : ∀ (p : Ideal R) [p.IsMaximal], red p u = 0 →
      (2 : R ⧸ p) ≠ 0 ∧ (3 : R ⧸ p) ≠ 0 ∧ red p b ≠ 0 ∧
      red p α ≠ 0 ∧ 4 * red p α - 3 ≠ 0 := by
    intro p hp' hpu
    have hp3 : (3 : R ⧸ p) ≠ 0 := by
      intro hz
      exact zero_ne_one (hpu.symm.trans (hunit p (by rw [map_ofNat,hz])))
    let F := T+1-2*x^3
    have hprod : red p (2*b*(F*(4*F-9))) ≠ 0 := fun h => (hyp p hp3).2 h hpu
    have hF : F = 3*α+(y-x)*u := by unfold F u;linear_combination -hα
    rw [hF] at hprod
    simp only [map_mul,map_ofNat,map_add,map_sub,hpu,mul_zero,add_zero] at hprod
    refine ⟨?_,hp3,?_,?_,?_⟩
    · intro h; exact hprod (by rw [h];ring)
    · intro h; exact hprod (by rw [h];ring)
    · intro h; exact hprod (by rw [h];ring)
    · intro h
      apply hprod
      rw [show 4*(3*red p α)-9 = 3*(4*red p α-3) by ring,h];ring
  obtain ⟨z,s,hs,he⟩ := conic hu hc
  refine ⟨x,y,α,z,s,hα,diagMem hf h9 ?_,coprimeOf (fun p _ h => (hc p h).2.2.1),
    coprimeOf (fun p _ h => (hc p h).2.2.2.1),hs,he⟩
  intro p hpm hpb hpa
  have hp3 : red p 3 = 0 := by
    by_contra h
    rw [map_ofNat] at h
    apply (hyp p h).1 (by rw [map_mul,hpb,mul_zero])
    rw [← hα,map_mul,hpa,mul_zero]
  refine ⟨hp3,?_⟩
  have had := hp p hp3 hpb
  obtain ⟨i,hi⟩ := hxt
  apply_fun red p at hi
  unfold T at hi
  rw [map_add,map_add,map_mul,hp3,zero_mul] at hi
  rw [map_sub] at had ⊢
  rw [map_ofNat] at hp3
  linear_combination -had - hi + red p a * hp3

end OrderCubes

/-! ## Preparing the upper right entry -/

open Ideal Polynomial
namespace OrderCubes
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Ring.HasFiniteQuotients R]

private theorem pickResidue {K : Type*} [Field K] (h : (3 : K) = 0) (b f d : K) :
    ∃ t : K, b+d*t-f*t^2 = 0 → d-2*f*t = 0 := by
  by_cases hb : b = 0
  · subst b
    by_cases he : d-f = 0
    · by_cases he' : -d-f = 0
      · exact ⟨0,fun _ => by linear_combination -he + he' + d*h⟩
      exact ⟨-1,fun h0 => False.elim (he' (by linear_combination h0))⟩
    exact ⟨1,fun h0 => False.elim (he (by linear_combination h0))⟩
  exact ⟨0,fun h0 => False.elim (hb (by simpa using h0))⟩

theorem prepare (a b f d : R) (hn : ¬(b = 0 ∧ f = 0 ∧ a = d)) :
    ∃ t : R, b+(a-d)*t-f*t^2 ≠ 0 ∧ ∀ (p : Ideal R) [p.IsMaximal], red p 3 = 0 →
      red p (b+(a-d)*t-f*t^2) = 0 → red p ((a-f*t)-(d+f*t)) = 0 := by
  let F : R[X] := C b + C (a-d)*X - C f*X^2
  have hF : F ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    have h1 := congrArg (Polynomial.eval 1) h
    have h2 := congrArg (Polynomial.eval (-1)) h
    simp [F] at h0 h1 h2
    apply hn
    refine ⟨h0,?_,?_⟩
    · apply mul_left_cancel₀ (by norm_num : (2 : R) ≠ 0)
      linear_combination 2*h0 - h1 - h2
    · apply mul_left_cancel₀ (by norm_num : (2 : R) ≠ 0)
      linear_combination h1 - h2
  obtain ⟨r,hr⟩ := patch (by norm_num : (3 : R) ≠ 0)
    (fun p t => red p b + red p (a-d)*t-red p f*t^2 = 0 →
      red p (a-d) - 2*red p f*t = 0) (by
      intro p hp h3
      let := Ideal.Quotient.field p
      rw [map_ofNat] at h3
      exact pickResidue h3 _ _ _)
  obtain ⟨z,hz⟩ := escape (by norm_num : (3 : R) ≠ 0) r hF
  refine ⟨r+3*z, by simpa [F] using hz, ?_⟩
  intro p hp h3 h0
  have ht : red p (r+3*z) = red p r := by rw [map_add,map_mul,h3,zero_mul,add_zero]
  rw [map_sub,map_add,map_mul,map_mul,map_pow,ht] at h0
  have h' := hr p h3 h0
  rw [map_sub] at h'
  simp only [map_sub,map_add,map_mul,ht]
  linear_combination h'

end OrderCubes

/-! ## Lifting a diagonal scaling -/

open Matrix
namespace OrderCubes

variable {R : Type*} [CommRing R]

def Three (A : M R) : Prop := ∃ X Y Z : M R, X^3 + Y^3 + Z^3 = A

theorem conj (A P Q : M R) (hPQ : P*Q=1) (hQP : Q*P=1)
    (h : Three (P*A*Q)) : Three A := by
  obtain ⟨X,Y,Z,h⟩ := h
  have cube (B : M R) : (Q*B*P)^3 = Q*B^3*P := by
    have cancel (C : M R) : P*(Q*C) = C := by rw [← mul_assoc,hPQ,one_mul]
    simp only [pow_succ,pow_zero,one_mul,mul_assoc,cancel]
  refine ⟨Q*X*P,Q*Y*P,Q*Z*P,?_⟩
  simp only [cube,← add_mul,← mul_add]
  rw [h]
  have cancel (B : M R) : Q*(P*B) = B := by rw [← mul_assoc,hQP,one_mul]
  simp only [mul_assoc,cancel,hQP,mul_one]

/-- A diagonal scaling modulo m realized by an exact determinant-one matrix. -/
theorem scale (A : M R) {m s : R} (h : IsCoprime m s) :
    ∃ A' : M R, A'.trace = A.trace ∧ m ∣ A' 0 0 - A 0 0 ∧
      m ∣ A' 0 1 - s^2 * A 0 1 ∧ (Three A' → Three A) := by
  obtain ⟨u,t,hu⟩ := h
  have hd : m ∣ s*t-1 := ⟨-u,by linear_combination hu⟩
  let k := s*t-1
  let l := 2*t-s*t^2
  let P : M R := !![s,k;-k,l]
  let Q : M R := !![l,-k;k,s]
  have hPQ : P*Q=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P,Q,k,l,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have hQP : Q*P=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P,Q,k,l,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  refine ⟨P*A*Q,?_,?_,?_,conj A P Q hPQ hQP⟩
  · rw [Matrix.trace_mul_comm, ← mul_assoc, hQP,one_mul]
  · apply dvd_trans hd
    refine ⟨-k*A 0 0+l*A 1 0+s*A 0 1+k*A 1 1,?_⟩
    simp only [P,Q,k,l,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  · apply dvd_trans hd
    refine ⟨-s*A 0 0-k*A 1 0+s*A 1 1,?_⟩
    simp only [P,Q,k,l,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring

end OrderCubes

/-! ## Constructing the three roots -/

open Matrix Ideal
namespace OrderCubes

variable {R : Type*} [CommRing R]

private theorem align {a b x α u : R} (h : a-x^3 ∈ Ideal.span {b,α})
    (hb : IsCoprime u b) (z : R) :
    ∃ r v : R, a+r*b = x^3+α*(v+1) ∧ u ∣ v-z := by
  obtain ⟨k,l,he⟩ := mem_span_pair.mp h
  obtain ⟨w,t,ht⟩ := hb
  let δ := (z+1-l)*t
  refine ⟨-k + α*δ,l-1+b*δ,?_,⟨-(z+1-l)*w,?_⟩⟩
  · linear_combination -he
  · unfold δ
    linear_combination (z+1-l)*ht

private theorem amend {u α s : R} (ha : IsCoprime u α) (hs : IsCoprime u s) :
    ∃ t : R, IsCoprime (u*α) t ∧ u ∣ t-s := by
  obtain ⟨w,k,hk⟩ := ha
  let v := w*(1-s)
  let t := s+u*v
  have hu : IsCoprime u t := by
    obtain ⟨a,b,h⟩ := hs
    exact ⟨a-b*v,b,by unfold t; linear_combination h⟩
  have hα : IsCoprime α t := by
    exact ⟨k*(1-s),1,by unfold t v; linear_combination (1-s)*hk⟩
  exact ⟨t,hu.mul_left hα,⟨v,by unfold t;ring⟩⟩

private theorem roots {A : M R} {x y α z : R}
    (htr : 3*α = A.trace+1-x^3-y^3)
    (h00 : A 0 0 = x^3+α*(z+1))
    (h01 : x^2+x*y+y^2 ∣ A 0 1 - α*(z*(1-z)-(1-α))) :
    Three A := by
  obtain ⟨t,ht⟩ := h01
  rw [trace_fin_two] at htr
  refine ⟨!![x,t;0,y], !![1,0;A 1 0 - α,0], !![z,z*(1-z)-(1-α);1,1-z],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ]
  · linear_combination -h00
  · linear_combination -ht
  · ring
  · linear_combination htr + h00

private theorem lower (A : M R) (r : R) :
    ∃ B : M R, B.trace = A.trace ∧ B 0 0 = A 0 0 + r*A 0 1 ∧
      B 0 1 = A 0 1 ∧ (Three B → Three A) := by
  let P : M R := !![1,0;-r,1]
  let Q : M R := !![1,0;r,1]
  have hpq : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P,Q,Matrix.mul_apply,Fin.sum_univ_two]
  have hqp : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P,Q,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨P*A*Q,?_,?_,?_,conj A P Q hpq hqp⟩
  · rw [Matrix.trace_mul_comm,← mul_assoc,hqp,one_mul]
  · simp [P,Q,vecMul,dotProduct,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
  · simp [P,Q,vecMul,dotProduct,Matrix.mul_apply,Fin.sum_univ_two]

theorem combine (A : M R) {x y α z s : R}
    (htr : 3*α = A.trace+1-x^3-y^3)
    (h : A 0 0-x^3 ∈ Ideal.span {A 0 1,α})
    (hb : IsCoprime (x^2+x*y+y^2) (A 0 1))
    (ha : IsCoprime (x^2+x*y+y^2) α)
    (hs : IsCoprime (x^2+x*y+y^2) s)
    (hc : x^2+x*y+y^2 ∣ A 0 1*s^2 - α*(z*(1-z)-(1-α))) :
    Three A := by
  let u := x^2+x*y+y^2
  obtain ⟨r,v,hv,huv⟩ := align h hb z
  obtain ⟨t,ht,hut⟩ := amend ha hs
  obtain ⟨B,hB,hB0,hB1,hBA⟩ := lower A r
  obtain ⟨D,hD,⟨k,hk⟩,hD1,hDB⟩ := scale B ht
  apply hBA
  apply hDB
  apply roots (x := x) (y := y) (α := α) (z := v+u*k)
  · rw [hD, hB, htr]
  · rw [hB0, hv] at hk
    unfold u
    linear_combination hk
  · let f := Ideal.Quotient.mk (Ideal.span {u})
    have he (i j : R) : f i = f j ↔ u ∣ i-j := Ideal.Quotient.eq.trans mem_span_singleton
    have h0 : f u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr dvd_rfl)
    have h1 := (he _ _).mpr (dvd_trans (dvd_mul_right u α) hD1)
    rw [hB1] at h1
    apply (he _ _).mp
    rw [h1,map_mul,map_pow,(he _ _).mpr hut, mul_comm]
    have h2 := (he _ _).mpr hc
    rw [map_mul,map_pow] at h2
    rw [h2]
    simp only [map_mul,map_sub,map_one,map_add,h0,zero_mul,add_zero,(he _ _).mpr huv]

end OrderCubes

/-! ## The sharp bound -/

open Matrix Ideal Module
namespace OrderCubes

variable {R : Type*} [CommRing R]

private theorem scalarCase (hf : PerfectThree R) (a : R) :
    Three (!![a,0;0,a] : M R) := by
  obtain ⟨c,k,hk⟩ := rootThree hf (a-1)
  refine ⟨!![1,k;1,0],!![0,-k;-1,1],!![c,0;0,c],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ]
    <;> first | ring1 | linear_combination -hk

private theorem upper (a b f d t : R)
    (h : Three (!![a-f*t,b+(a-d)*t-f*t^2; f,d+f*t] : M R)) :
    Three (!![a,b;f,d] : M R) := by
  let P : M R := !![1,-t;0,1]
  let Q : M R := !![1,t;0,1]
  have hpq : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P,Q,Matrix.mul_apply,Fin.sum_univ_two]
  have hqp : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P,Q,Matrix.mul_apply,Fin.sum_univ_two]
  apply conj _ P Q hpq hqp
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P,Q, Matrix.mul_apply,Fin.sum_univ_two] <;> ring

variable [IsDomain R] [CharZero R]

private theorem prepared [Ring.HasFiniteQuotients R] (hf : PerfectThree R)
    (h3 : ¬(3 : R) ∣ 1) (A : M R) (hb : A 0 1 ≠ 0)
    (hp : ∀ (p : Ideal R) [p.IsMaximal], red p 3 = 0 → red p (A 0 1) = 0 →
      red p (A 0 0 - A 1 1) = 0) : Three A := by
  obtain ⟨x,y,α,z,s,htr,h,hb',ha,hs',hc⟩ :=
    parameters (a := A 0 0) (d := A 1 1) hf h3 hb hp
  exact combine A (x := x) (y := y) (α := α) (z := z) (s := s)
    (by rw [trace_fin_two]; exact htr) h hb' ha hs' hc

private theorem finish [Ring.HasFiniteQuotients R] (hf : PerfectThree R)
    (h3 : ¬(3 : R) ∣ 1) (a b f d : R) : Three (!![a,b;f,d] : M R) := by
  by_cases hs : b = 0 ∧ f = 0 ∧ a = d
  · obtain ⟨rfl,rfl,rfl⟩ := hs
    exact scalarCase hf _
  obtain ⟨t,hb,hp⟩ := prepare a b f d hs
  apply upper a b f d t
  apply prepared hf h3
  · exact hb
  · exact hp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every two-by-two matrix over an order of discriminant prime to three
is the sum of three cubes. No maximality of the order is assumed. -/
theorem threeCubes (B : Basis ι ℤ R) (hd : ¬3 ∣ Algebra.discr ℤ B)
    (A : M R) : ∃ X Y Z : M R, X^3 + Y^3 + Z^3 = A := by
  have : Module.Finite ℤ R := Module.Finite.of_basis B
  have : Ring.HasFiniteQuotients R := Ring.HasFiniteQuotients.of_module_finite ℤ _
  have he : A = !![A 0 0,A 0 1;A 1 0,A 1 1] := by
    ext i j;fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  exact finish (frobenius B hd) (noThreeUnit B) _ _ _ _

/-- Sharp answer to Gadre–Katre, Remark 5.6. The obstruction for two
summands is the same matrix over every order in the theorem. -/
theorem gadreKatre (B : Basis ι ℤ R) (hd : ¬3 ∣ Algebra.discr ℤ B) :
    (∀ A : Matrix (Fin 2) (Fin 2) R,
      ∃ X Y Z : Matrix (Fin 2) (Fin 2) R, X^3 + Y^3 + Z^3 = A) ∧
    ¬ (∃ X Y : Matrix (Fin 2) (Fin 2) R, X^3 + Y^3 = !![3,0;0,0]) :=
  ⟨threeCubes B hd,notTwo B hd⟩

def Covers (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  ∀ A : M R, ∃ f : Fin n → M R, ∑ i, (f i)^3 = A

omit [IsDomain R] [CharZero R] in
private theorem pad {n m : ℕ} (hn : Covers R n) (hm : n ≤ m) : Covers R m := by
  induction m, hm using Nat.le_induction with
  | base => exact hn
  | succ m _ ih =>
    intro A
    obtain ⟨f,h⟩ := ih A
    refine ⟨Fin.cons 0 f,?_⟩
    rw [Fin.sum_univ_succ]
    simp [h]

/-- The least uniform number of summands in the Waring problem for cubes. -/
theorem waring_number (B : Basis ι ℤ R) (hd : ¬3 ∣ Algebra.discr ℤ B) :
    IsLeast {n : ℕ | Covers R n} 3 := by
  constructor
  · intro A
    obtain ⟨X,Y,Z,h⟩ := threeCubes B hd A
    refine ⟨![X,Y,Z],?_⟩
    simp [Fin.sum_univ_succ, ← add_assoc, h]
  · intro n hn
    by_contra! h
    obtain ⟨f,hf⟩ := pad (R := R) (n := n) hn (m := 2) (by omega) !![3,0;0,0]
    apply notTwo B hd
    refine ⟨f 0,f 1,?_⟩
    simpa [Fin.sum_univ_succ] using hf

end OrderCubes

#print axioms OrderCubes.notTwo
#print axioms OrderCubes.threeCubes
#print axioms OrderCubes.gadreKatre
#print axioms OrderCubes.waring_number
