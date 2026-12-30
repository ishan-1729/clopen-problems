import NormalForms

noncomputable section

/-!
An unmatched algebraic root supplies a nonconstant factor with prime
support confined to a finite set. Extracting tenth powers from its
integral values leaves O(X^(1/5)) possibilities. Each fibre has bounded
size, including when the unmatched root is irrational.
-/
namespace ConsecutiveProducts
open Polynomial Erdos931 Erdos931.Arithmetic Finset Filter Asymptotics
open scoped Classical

private theorem tenth_nat {m K : ℕ} (hm : m ≠ 0) (hK : K ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ K) :
    ∃ d n : ℕ, d ≤ K^9 ∧ m = d*n^10 := by
  let d := ∏ p ∈ m.primeFactors, p^(m.factorization p % 10)
  let n := ∏ p ∈ m.primeFactors, p^(m.factorization p / 10)
  refine ⟨d,n,?_,?_⟩
  · have hs : m.primeFactors ⊆ K.primeFactors := by
      intro p hp
      obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hp',h p hp' hd,hK⟩
    have hd : (∏ p ∈ m.primeFactors,p) ∣ K :=
      (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd K)
    apply le_trans _ (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hK) hd) 9)
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod (fun p hp => Nat.pow_le_pow_right
      (Nat.prime_of_mem_primeFactors hp).pos (by omega))
  rw [Nat.prod_primeFactors_pow_factorization hm]
  unfold d n
  rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [← pow_mul,← pow_add]
  congr 1
  omega

private theorem tenth_signed {m K : ℤ} (hm : m ≠ 0) (hK : K ≠ 0)
    (h : ∀ p : ℤ, Prime p → p ∣ m → p ∣ K) :
    ∃ d n : ℤ, |d| ≤ |K|^9 ∧ d ≠ 0 ∧ m = d*n^10 := by
  have hnat (p : ℕ) (hp : p.Prime) (hd : p ∣ m.natAbs) : p ∣ K.natAbs := by
    have hv : (p:ℤ) ∣ m := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
    have ht := h p (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)) hv
    simpa using Int.natAbs_dvd_natAbs.mpr ht
  obtain ⟨d,n,hd,he⟩ := tenth_nat (Int.natAbs_ne_zero.mpr hm) (Int.natAbs_ne_zero.mpr hK) hnat
  have hg : |m| = (d:ℤ)*(n:ℤ)^10 := by
    simpa using congrArg (Nat.cast : ℕ → ℤ) he
  have hu : (d:ℤ) ≤ |K|^9 := by
    simpa using (show (d:ℤ) ≤ (K.natAbs:ℤ)^9 by exact_mod_cast hd)
  have hdn : (d:ℤ) ≠ 0 := by
    intro h0
    rw [h0,zero_mul] at hg
    exact hm (abs_eq_zero.mp hg)
  rcases lt_or_gt_of_ne hm with hn|hp
  · rw [abs_of_neg hn] at hg
    exact ⟨-d,n,by simpa using hu,neg_ne_zero.mpr hdn,by linarith⟩
  rw [abs_of_pos hp] at hg
  exact ⟨d,n,by simpa using hu,hdn,hg⟩

def samePrimes (x y : ℤ) : Prop := ∀ p : ℤ, Prime p → (p ∣ x ↔ p ∣ y)

private theorem factor_support (P Q R : Polynomial ℚ)
    (hr : R ∣ P) (hcop : IsCoprime R Q) (B : ℕ) (hB : 0 < B) :
    ∃ D A K : ℤ, 0 < D ∧ 0 < A ∧ K ≠ 0 ∧
      ∀ (t : ℚ) (x y : ℤ), t.den ∣ B → P.eval t = x → Q.eval t = y →
      samePrimes x y → x ≠ 0 →
      ∃ k : ℤ, k ≠ 0 ∧ (k:ℚ) = D*R.eval t ∧ k ∣ A*x ∧
        ∀ p : ℤ, Prime p → p ∣ k → p ∣ K := by
  obtain ⟨F,hF⟩ := hr
  obtain ⟨U,V,hUV⟩ := hcop
  obtain ⟨D,hD,hd⟩ := lattice B hB R
  obtain ⟨A,hA,ha⟩ := lattice B hB F
  obtain ⟨M,hM,hm⟩ := lattice B hB U
  obtain ⟨N,hN,hn⟩ := lattice B hB V
  refine ⟨D,D*A,(D*A)*(D*M*N),hD,by positivity,by positivity,?_⟩
  intro t x y ht hx hy he hx0
  obtain ⟨k,hk⟩ := hd t ht
  obtain ⟨a,ea⟩ := ha t ht
  obtain ⟨m,em⟩ := hm t ht
  obtain ⟨n,en⟩ := hn t ht
  rw [hF,eval_mul] at hx
  have eq := congrArg (fun p : Polynomial ℚ => p.eval t) hUV
  change (U*R+V*Q).eval t = (1:Polynomial ℚ).eval t at eq
  rw [eval_add,eval_mul,eval_mul,eval_one] at eq
  have ex : D*A*x = k*a := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [← hk,← ea,← hx]
    ring
  have ey : D*M*N = N*m*k + D*M*n*y := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [← hk,← em,← en,← hy]
    linear_combination -(D:ℚ)*M*N*eq
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0,zero_mul] at ex
    exact (mul_ne_zero (mul_ne_zero hD.ne' hA.ne') hx0) ex
  have hkd : k ∣ D*A*x := ⟨a,ex⟩
  refine ⟨k,hk0,hk.symm,hkd,?_⟩
  intro p hpr hk'
  rcases hpr.dvd_or_dvd (hk'.trans hkd) with hd'|hp'
  · exact dvd_mul_of_dvd_left hd' _
  apply dvd_mul_of_dvd_right
  rw [ey]
  exact dvd_add (dvd_mul_of_dvd_right hk' _) (dvd_mul_of_dvd_right ((he p hpr).mp hp') _)

private def pol (p : Polynomial ℚ) : RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ) p

def boundaryProduct (p : Polynomial ℚ) := p*(p-1)
private theorem support_on_curve {z : ℤ × ℤ} {X : ℝ}
    (hs : z ∈ solutions X) {p q : Polynomial ℚ} {t : ℚ}
    (hp : p.eval t = (((coords z).1+1:ℕ):ℚ))
    (hq : q.eval t = (((coords z).2+1:ℕ):ℚ)) :
    (boundaryProduct p).eval t = ((z.1*(z.1+1):ℤ):ℚ) ∧
    (boundaryProduct q).eval t = ((z.2*(z.2+1):ℤ):ℚ) ∧
    samePrimes (z.1*(z.1+1)) (z.2*(z.2+1)) ∧
    z.1*(z.1+1) ≠ 0 ∧ z.2*(z.2+1) ≠ 0 := by
  obtain ⟨hx,hy,_,hh⟩ := mem_solutions.mp hs
  have he1 : ((coords z).1:ℚ) = z.1 := by
    exact_mod_cast (show ((coords z).1:ℤ) = z.1 by simp [coords,Int.toNat_of_nonneg (by omega : 0 ≤ z.1)])
  have he2 : ((coords z).2:ℚ) = z.2 := by
    exact_mod_cast (show ((coords z).2:ℤ) = z.2 by simp [coords,Int.toNat_of_nonneg (by omega : 0 ≤ z.2)])
  have h1 : 0 < z.1 := by omega
  have h2 : 0 < z.2 := by omega
  refine ⟨?_,?_,hh,by positivity,by positivity⟩
  · simp only [boundaryProduct,eval_mul,eval_sub,eval_one,hp,Nat.cast_add_one,he1]
    push_cast
    ring
  simp only [boundaryProduct,eval_mul,eval_sub,eval_one,hq,Nat.cast_add_one,he2]
  push_cast
  ring

def equalMarks (p q : Polynomial ℚ) : Prop :=
  ∀ α : ℂ, aeval α (boundaryProduct p) = 0 ↔ aeval α (boundaryProduct q) = 0

private theorem unmatched_factor {P Q : Polynomial ℚ} (hp : P ≠ 0) {α : ℂ}
    (hP : aeval α P = 0) (hQ : aeval α Q ≠ 0) :
    ∃ R : Polynomial ℚ, 0 < R.natDegree ∧ R ∣ P ∧ IsCoprime R Q := by
  have h : IsIntegral ℚ α := IsAlgebraic.isIntegral ⟨P,hp,hP⟩
  refine ⟨minpoly ℚ α,minpoly.natDegree_pos h,minpoly.dvd ℚ α hP,?_⟩
  apply (minpoly.irreducible h).coprime_iff_not_dvd.mpr
  rintro ⟨V,hv⟩
  exact hQ (by rw [hv,map_mul,minpoly.aeval,zero_mul])

private theorem endpoint_bound {x : ℤ} {X : ℝ} (hx : 1 < x) (hx' : (x:ℝ) < X) :
    |((x*(x+1):ℤ):ℝ)| ≤ 2*X^2 := by
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx1 : 1 < (x:ℝ) := by exact_mod_cast hx
  push_cast
  rw [abs_of_nonneg (by positivity)]
  nlinarith [pow_le_pow_left₀ hx0.le hx'.le 2]

private theorem factor_values {f : Functions} {p q : Polynomial ℚ}
    (hd : 1 ≤ q.natDegree) (hsub : rationalImage f ⊆ polyImage p q)
    (hbad : ¬ equalMarks p q) (hp : boundaryProduct p ≠ 0) (hq : boundaryProduct q ≠ 0) :
    ∃ (R : Polynomial ℚ) (D A K : ℤ), 0 < R.natDegree ∧ 0 < D ∧ 0 < A ∧ K ≠ 0 ∧
      ∀ (X : ℝ) (z : ℤ × ℤ), z ∈ curvePart f X →
        ∃ (t : ℚ) (k : ℤ), p.eval t = (((coords z).1+1:ℕ):ℚ) ∧
          q.eval t = (((coords z).2+1:ℕ):ℚ) ∧
          k ≠ 0 ∧ (k:ℚ) = D*R.eval t ∧ |(k:ℝ)| ≤ 2*A*X^2 ∧
          ∀ l : ℤ, Prime l → l ∣ k → l ∣ K := by
  obtain ⟨B,hB,h⟩ := bounded_denominator (r:=pol q) (by
    simpa [hasInfPole,pol] using (show 0 < q.natDegree by omega))
  unfold equalMarks at hbad
  obtain ⟨α,hα⟩ := Classical.not_forall.mp hbad
  have he : ∃ P Q R : Polynomial ℚ, 0 < R.natDegree ∧ R ∣ P ∧ IsCoprime R Q ∧
      ((P=boundaryProduct p ∧ Q=boundaryProduct q) ∨
       (P=boundaryProduct q ∧ Q=boundaryProduct p)) := by
    by_cases hP : aeval α (boundaryProduct p) = 0
    · obtain ⟨R,hr,hu,hv⟩ := unmatched_factor hp hP (fun hQ => hα (iff_of_true hP hQ))
      exact ⟨_,_,R,hr,hu,hv,Or.inl ⟨rfl,rfl⟩⟩
    have hQ : aeval α (boundaryProduct q) = 0 := by
      by_contra hQ
      exact hα (iff_of_false hP hQ)
    obtain ⟨R,hr,hu,hv⟩ := unmatched_factor hq hQ hP
    exact ⟨_,_,R,hr,hu,hv,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨P,Q,R,hr,hP,hQ,hori⟩ := he
  obtain ⟨D,A,K,hD,hA,hK,hw⟩ := factor_support P Q R hP hQ B hB
  refine ⟨R,D,A,K,hr,hD,hA,hK,?_⟩
  intro X z hz
  obtain ⟨hex,him⟩ := mem_filter.mp hz
  obtain ⟨t,hp',hq'⟩ := hsub him
  have ht := h t (by
    refine ⟨by simp [pol],(coords z).2+1,?_⟩
    simpa [pol,ratFuncEvalQ] using hq')
  have hsol := (mem_filter.mp hex).1
  obtain ⟨xp,yq,hs,hx,hy⟩ := support_on_curve hsol hp' hq'
  obtain ⟨hm,hn,hY,_⟩ := mem_solutions.mp hsol
  have hstep : ∃ x y : ℤ, P.eval t = x ∧ Q.eval t = y ∧ samePrimes x y ∧ x ≠ 0 ∧
      |(x:ℝ)| ≤ 2*X^2 := by
    rcases hori with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,_,xp,yq,hs,hx,endpoint_bound hm (lt_trans (by exact_mod_cast hn) hY)⟩
    exact ⟨_,_,yq,xp,(fun i hi => (hs i hi).symm),hy,endpoint_bound (hm.trans hn) hY⟩
  obtain ⟨x,y,h1,h2,hs',hx0,hx'⟩ := hstep
  obtain ⟨k,hk,he,hkd,hpr⟩ := hw t x y ht h1 h2 hs' hx0
  refine ⟨t,k,hp',hq',hk,he,?_,hpr⟩
  have hu := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hA.ne' hx0))
    ((abs_dvd_abs _ _).mpr hkd)
  have hv : |(k:ℝ)| ≤ |(A:ℝ)*x| := by exact_mod_cast hu
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (A:ℝ) by positivity)] at hv
  linarith [mul_le_mul_of_nonneg_left hx' (show 0 ≤ (A:ℝ) by positivity)]

private theorem tenth_floor {A k n d : ℤ} {X : ℝ} (hA : 0 < A) (hX : 1 ≤ X)
    (hd : d ≠ 0) (he : k=d*n^10) (hk : |(k:ℝ)| ≤ 2*A*X^2) :
    |n| ≤ ⌊(2*(A:ℝ))^((10:ℝ)⁻¹)*X^((5:ℝ)⁻¹)⌋ := by
  rw [he,Int.cast_mul,Int.cast_pow,abs_mul,abs_pow] at hk
  have hd1 : 1 ≤ |(d:ℝ)| := by exact_mod_cast (show 1 ≤ |d| by have := abs_pos.mpr hd; omega)
  have hn : |(n:ℝ)|^10 ≤ 2*A*X^2 :=
    (le_mul_of_one_le_left (by positivity) hd1).trans hk
  have hr := Real.rpow_le_rpow (by positivity) hn (show 0 ≤ (10:ℝ)⁻¹ by norm_num)
  rw [← Real.rpow_natCast_mul (abs_nonneg _),
    show (↑(10:ℕ):ℝ)*(10:ℝ)⁻¹=1 by norm_num,Real.rpow_one,
    Real.mul_rpow (by positivity) (sq_nonneg _),
    ← Real.rpow_natCast_mul (show 0 ≤ X by linarith),
    show (↑(2:ℕ):ℝ)*(10:ℝ)⁻¹=(5:ℝ)⁻¹ by norm_num] at hr
  exact Int.le_floor.mpr (by rwa [Int.cast_abs])

theorem sparse_unmatched {f : Functions} {p q : Polynomial ℚ}
    (hd : 1 ≤ q.natDegree) (hsub : rationalImage f ⊆ polyImage p q)
    (hbad : ¬ equalMarks p q) : Sparse (curvePart f) := by
  by_cases hnone : ∀ X, curvePart f X = ∅
  · apply IsBigO.of_bound 0
    filter_upwards with X
    simp [hnone]
  obtain ⟨X₀,hX₀⟩ := Classical.not_forall.mp hnone
  obtain ⟨z₀,hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hX₀
  obtain ⟨hex,him⟩ := mem_filter.mp hz₀
  obtain ⟨t,hp',hq'⟩ := hsub him
  obtain ⟨xp,yq,_,hx,hy⟩ := support_on_curve (mem_filter.mp hex).1 hp' hq'
  have hp : boundaryProduct p ≠ 0 := by
    intro h
    rw [h,eval_zero] at xp
    exact hx (by exact_mod_cast xp.symm)
  have hq : boundaryProduct q ≠ 0 := by
    intro h
    rw [h,eval_zero] at yq
    exact hy (by exact_mod_cast yq.symm)
  obtain ⟨R,D,A,K,hR,hD,hA,hK,h⟩ := factor_values hd hsub hbad hp hq
  let B := (2*(A:ℝ))^((10:ℝ)⁻¹)
  let S := Icc (-(|K|^9)) (|K|^9)
  apply IsBigO.of_bound (S.card * (2*B+1) * R.natDegree)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  let T := ⌊B * X^((5:ℝ)⁻¹)⌋
  let L := S ×ˢ Icc (-T) T
  let g (w : ℤ × ℤ) := R-C (((w.1*w.2^10:ℤ):ℚ)/D)
  let roots (w : ℤ × ℤ) := (g w).roots.toFinset
  let decode (s : ℚ) : ℤ × ℤ := (⌊p.eval s⌋-1,⌊q.eval s⌋-1)
  have hg (w) : (g w).natDegree = R.natDegree := natDegree_sub_C
  have hs : curvePart f X ⊆ (L.biUnion roots).image decode := by
    intro z hz
    obtain ⟨u,k,hu,hv,hk,he,hb,hpr⟩ := h X z hz
    obtain ⟨d,n,hdd,hdn,heq⟩ := tenth_signed hk hK hpr
    have hn : |n| ≤ T := tenth_floor hA hX hdn heq hb
    refine mem_image.mpr ⟨u,?_,?_⟩
    · refine mem_biUnion.mpr ⟨(d,n),mem_product.mpr
        ⟨mem_Icc.mpr (abs_le.mp hdd),mem_Icc.mpr (abs_le.mp hn)⟩,?_⟩
      have hne : g (d,n) ≠ 0 := by
        intro hzero
        have hh := hg (d,n)
        rw [hzero,natDegree_zero] at hh
        omega
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hne).mpr
      unfold Polynomial.IsRoot
      dsimp only [g]
      rw [eval_sub,eval_C,← heq,he,mul_comm, mul_div_cancel_right₀ _ (by positivity),sub_self]
    have hs' := (mem_filter.mp (mem_filter.mp hz).1).1
    obtain ⟨hm,hn',_,_⟩ := mem_solutions.mp hs'
    dsimp only [decode]
    rw [hu,hv,Int.floor_natCast,Int.floor_natCast]
    simp [coords,Int.toNat_of_nonneg (by omega : 0 ≤ z.1),Int.toNat_of_nonneg (by omega : 0 ≤ z.2)]
  have hcard : (curvePart f X).card ≤ L.card * R.natDegree := by
    apply (card_le_card hs).trans
    apply card_image_le.trans
    apply card_biUnion_le.trans
    calc ∑ w ∈ L, (roots w).card
      _ ≤ ∑ _w ∈ L, R.natDegree := by
        apply sum_le_sum
        intro w _
        exact (Multiset.toFinset_card_le _).trans ((card_roots' (g w)).trans_eq (hg w))
      _ = _ := by simp
  have hx : 0 ≤ X := by linarith
  have hb : 0 < B := by unfold B; positivity
  have ht : 0 ≤ T := Int.floor_nonneg.mpr (by positivity)
  have he : ((Icc (-T) T).card:ℝ) = (T:ℝ)+1-(-T) := by
    exact_mod_cast Int.card_Icc_of_le (-T) T (show -T ≤ T+1 by omega)
  have hT : (T:ℝ) ≤ B*X^((5:ℝ)⁻¹) := Int.floor_le _
  have hl : ((Icc (-T) T).card:ℝ) ≤ (2*B+1)*X^((5:ℝ)⁻¹) := by
    rw [he]
    linarith [Real.one_le_rpow hX (show 0 ≤ (5:ℝ)⁻¹ by norm_num)]
  simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (show 0 ≤ X^((5:ℝ)⁻¹) by positivity)]
  refine (Nat.cast_le.mpr hcard).trans ?_
  unfold L
  rw [card_product,Nat.cast_mul,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg S.card))
    (Nat.cast_nonneg R.natDegree)).trans_eq (by ring)

theorem matched_criterion :
    ∃ Z : Set Bridge.P1ProdQ, IsClosed Z ∧ Z ≠ Set.univ ∧
    ∃ s : Finset (Curves (candidatePairs Z)),
      (∀ i ∈ s, ∃ p q : Polynomial ℚ, 1 ≤ q.natDegree ∧ q.natDegree ≤ 4 ∧
        equalMarks p q ∧ rationalImage i.val ⊆ polyImage p q) ∧
      (Asymptotic ↔ ∀ i ∈ s, Sparse (curvePart i.val)) := by
  obtain ⟨Z,hz,hne,s,hl,h⟩ := low_degree_criterion
  let good (f : Functions) := ∃ p q : Polynomial ℚ, 1 ≤ q.natDegree ∧ q.natDegree ≤ 4 ∧
    equalMarks p q ∧ rationalImage f ⊆ polyImage p q
  refine ⟨Z,hz,hne,s.filter (fun i => good i.val),fun _ hi => (mem_filter.mp hi).2,?_⟩
  rw [h]
  constructor
  · exact fun h' i hi => h' i (mem_filter.mp hi).1
  intro h' i hi
  obtain ⟨p,q,hd,hg,hsub⟩ := hl i hi
  by_cases he : equalMarks p q
  · exact h' i (mem_filter.mpr ⟨hi,p,q,hd,hg,he,hsub⟩)
  exact sparse_unmatched hd hsub he

end ConsecutiveProducts
#print axioms ConsecutiveProducts.sparse_unmatched
#print axioms ConsecutiveProducts.matched_criterion
