import CurveBounds

/-!
An infinite image with a pole at infinity has polynomial coordinates.
The denominator of the parameter divides one fixed integer, while the
denominator polynomial of either coordinate can take only finitely
many values on this lattice. This applies also to poles in different
coordinates.
-/
noncomputable section
namespace ConsecutiveProducts
open Polynomial Erdos931 Erdos931.Arithmetic
open scoped Classical

def integerAt (r : RatFunc ℚ) (z : ℚ) :=
  r.denom.eval z ≠ 0 ∧ ∃ n : ℕ, ratFuncEvalQ r z = (n:ℚ)

theorem bounded_denominator {r : RatFunc ℚ} (hr : hasInfPole r) :
    ∃ B : ℕ, 0 < B ∧ ∀ z, integerAt r z → z.den ∣ B := by
  obtain ⟨m,P,hm,hP⟩ := clear_denoms r.num
  obtain ⟨n,Q,hn,hQ⟩ := clear_denoms r.denom
  have dP : P.natDegree = r.num.natDegree := by
    rw [← natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective P,hP,
      natDegree_C_mul (show (m:ℚ) ≠ 0 by positivity)]
  have dQ : Q.natDegree = r.denom.natDegree := by
    rw [← natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective Q,hQ,
      natDegree_C_mul (show (n:ℚ) ≠ 0 by positivity)]
  let U := C (n:ℤ) * P
  have hU : U.natDegree = r.num.natDegree := by
    rw [show U = C (n:ℤ)*P from rfl,natDegree_C_mul (by positivity : (n:ℤ) ≠ 0),dP]
  have hne : U ≠ 0 := by
    intro h0
    unfold hasInfPole at hr
    rw [h0,natDegree_zero] at hU
    omega
  refine ⟨U.leadingCoeff.natAbs,Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hne),?_⟩
  rintro z ⟨hz,a,ha⟩
  have he : r.num.eval z = (a:ℚ)*r.denom.eval z := (div_eq_iff hz).mp ha
  let V := C ((m:ℤ)*a)*Q
  have hv : V.natDegree < U.natDegree := by
    rw [hU]
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (dQ.trans_lt hr)
  have hroot : aeval z (U-V) = 0 := by
    rw [aeval_def,← eval_map]
    change ((U-V).map (Int.castRingHom ℚ)).eval z = 0
    unfold U V
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,hP,hQ,map_C,map_C]
    simp only [eval_sub,eval_mul,eval_C,Int.coe_castRingHom,Int.cast_natCast,Int.cast_mul,he]
    ring
  have hd := den_dvd_of_is_root hroot
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hv)] at hd
  simpa only [Rat.isFractionRingDen] using Int.natAbs_dvd_natAbs.mpr hd

theorem lattice (B : ℕ) (hB : 0 < B) (p : Polynomial ℚ) :
    ∃ A : ℤ, 0 < A ∧ ∀ z : ℚ, z.den ∣ B → ∃ k : ℤ, (A:ℚ)*p.eval z = k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha,hp⟩ := hp
    obtain ⟨b,hb,hq⟩ := hq
    refine ⟨a*b,by positivity,fun z hz => ?_⟩
    obtain ⟨k,hk⟩ := hp z hz
    obtain ⟨l,hl⟩ := hq z hz
    refine ⟨b*k+a*l,?_⟩
    rw [eval_add]
    push_cast
    rw [← hk,← hl]
    ring
  | monomial j a =>
    refine ⟨(a.den:ℤ)*(B:ℤ)^j,by positivity,fun z hz => ?_⟩
    obtain ⟨m,hm⟩ := hz
    refine ⟨a.num*(z.num*(m:ℤ))^j,?_⟩
    rw [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X]
    push_cast
    have ht : (z.num:ℚ)*m = z*B := by rw [hm,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num]
    rw [ht,← Rat.mul_den_eq_num a]
    ring

theorem finite_parameters {r s : RatFunc ℚ}
    (hr : hasInfPole r) (hs : s.denom.natDegree ≠ 0) :
    {z | integerAt r z ∧ integerAt s z}.Finite := by
  obtain ⟨B,hB,h⟩ := bounded_denominator hr
  obtain ⟨u,v,huv⟩ := s.isCoprime_num_denom
  obtain ⟨A,hA,ha⟩ := lattice B hB s.denom
  obtain ⟨L,hL,hl⟩ := lattice B hB u
  obtain ⟨M,hM,hm⟩ := lattice B hB v
  let N := A*L*M
  let T := (Set.Icc (-N) N).image (fun k : ℤ => (k:ℚ)/A)
  let : Filter.TendstoCofinite s.denom.eval := s.denom.tendstoCofinite_of_natDegree_ne_zero hs
  have hT : T.Finite := (Set.finite_Icc _ _).image _
  refine (Filter.TendstoCofinite.finite_preimage s.denom.eval hT).subset ?_
  rintro z ⟨hz,hd,n,hn⟩
  obtain ⟨a,ea⟩ := ha z (h z hz)
  obtain ⟨l,el⟩ := hl z (h z hz)
  obtain ⟨m,em⟩ := hm z (h z hz)
  have hc : s.num.eval z = (n:ℚ)*s.denom.eval z := (div_eq_iff hd).mp hn
  have eq := congrArg (fun p : Polynomial ℚ => p.eval z) huv
  change (u*s.num+v*s.denom).eval z = (1:Polynomial ℚ).eval z at eq
  rw [eval_add,eval_mul,eval_mul,eval_one,hc] at eq
  have dvd : a ∣ N := by
    refine ⟨l*M*n+m*L,?_⟩
    apply Int.cast_injective (α:=ℚ)
    unfold N
    push_cast
    rw [← ea,← el,← em]
    linear_combination -(A:ℚ)*L*M*eq
  have ha' := Int.le_of_dvd (by unfold N; positivity : 0 < N) ((abs_dvd _ _).mpr dvd)
  exact ⟨a,abs_le.mp ha', (div_eq_iff (by positivity)).mpr (by rw [← ea,mul_comm])⟩

theorem polynomial_at_infinity {S : Set (ℕ × ℕ)}
    (d : RationalParamData 2 2 .forward S) (hi : hasInfPole d.x_u ∨ hasInfPole d.y_u) :
    d.x_u.denom = 1 ∧ d.y_u.denom = 1 := by
  have hx (k : ℕ) : integerAt d.x_u (d.u k) := by
    obtain ⟨x,y,_,_,ex,_⟩ := d.u_vals k
    exact ⟨d.u_nonpole_x k,_,ex⟩
  have hy (k : ℕ) : integerAt d.y_u (d.u k) := by
    obtain ⟨x,y,_,_,_,ey⟩ := d.u_vals k
    exact ⟨d.u_nonpole_y k,_,ey⟩
  have h (s : RatFunc ℚ) (hs : ∀ k, integerAt s (d.u k)) : s.denom = 1 := by
    suffices hd : s.denom.natDegree = 0 by
      have hm : s.denom.coeff 0 = 1 := by
        rw [← hd,coeff_natDegree]
        exact s.monic_denom
      rw [eq_C_of_natDegree_eq_zero hd,hm,map_one]
    by_contra hn
    have hf : (Set.range d.u).Finite := by
      rcases hi with h|h
      · exact (finite_parameters h hn).subset (Set.range_subset_iff.mpr fun k => ⟨hx k,hs k⟩)
      exact (finite_parameters h hn).subset (Set.range_subset_iff.mpr fun k => ⟨hy k,hs k⟩)
    obtain ⟨M,hM⟩ := (hf.image (ratFuncEvalQ d.x_u)).bddAbove
    obtain ⟨N,hN⟩ := d.u_x_tendsto M
    exact not_le_of_gt (hN N le_rfl) (hM ⟨d.u N,Set.mem_range_self N,rfl⟩)
  exact ⟨h _ hx,h _ hy⟩

theorem high_at_infinity {S : Set (ℕ × ℕ)}
    (d : RationalParamData 2 2 .forward S) (hi : hasInfPole d.x_u ∨ hasInfPole d.y_u)
    (hg : 5 ≤ d.y_u.num.natDegree) : largePolynomial (d.x_u,d.y_u) := by
  obtain ⟨hx,hy⟩ := polynomial_at_infinity d hi
  refine ⟨d.x_u.num,d.y_u.num,hg,?_⟩
  rintro z ⟨t,_,_,ht,ht'⟩
  refine ⟨t,?_,?_⟩
  · simpa [ratFuncEvalQ,hx] using ht
  simpa [ratFuncEvalQ,hy] using ht'

end ConsecutiveProducts
#print axioms ConsecutiveProducts.polynomial_at_infinity
#print axioms ConsecutiveProducts.high_at_infinity

namespace ConsecutiveProducts
open Polynomial Erdos931 Erdos931.Arithmetic
open scoped Classical

private theorem small_denominator {r : RatFunc ℚ} (hn : IsNonconst r) (hi : ¬ hasInfPole r)
    (hp : (finitePoles r).card ≤ 1) :
    ∃ a : ℚ, 0 < r.denom.natDegree ∧ r.denom = (X - C a)^r.denom.natDegree := by
  have hpos : 0 < r.denom.natDegree := by
    unfold hasInfPole at hi
    unfold IsNonconst at hn
    omega
  obtain ⟨p,k,hs,hdiv,hpow⟩ := exists_squarefree_dvd_pow_of_ne_zero r.denom_ne_zero
  let φ := algebraMap ℚ ℂ
  have hp0 : p.map φ ≠ 0 := by
    intro h
    exact hs.ne_zero (Polynomial.map_injective φ φ.injective (by simpa using h))
  have hr0 : r.denom.map φ ≠ 0 := by
    intro h
    exact r.denom_ne_zero (Polynomial.map_injective φ φ.injective (by simpa using h))
  have hsub : (p.map φ).roots.toFinset ⊆ finitePoles r := by
    intro x hx
    change x ∈ (r.denom.map φ).roots.toFinset
    rw [Multiset.mem_toFinset,mem_roots hp0] at hx
    rw [Multiset.mem_toFinset,mem_roots hr0]
    unfold IsRoot at hx ⊢
    obtain ⟨s,h⟩ := hdiv
    rw [h,Polynomial.map_mul,eval_mul,hx,zero_mul]
  have hsep : p.Separable := PerfectField.separable_iff_squarefree.mpr hs
  have hdeg : p.natDegree ≤ 1 := by
    have ht := (Finset.card_le_card hsub).trans hp
    rwa [Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
      ← (IsAlgClosed.splits (p.map φ)).natDegree_eq_card_roots,natDegree_map] at ht
  have hd : p.natDegree = 1 := by
    have hs' := natDegree_le_of_dvd hpow (pow_ne_zero k hs.ne_zero)
    rw [natDegree_pow] at hs'
    by_contra hne
    rw [show p.natDegree = 0 by omega] at hs'
    simp at hs'
    omega
  let A := p.coeff 1
  let B := p.coeff 0
  have hA : A ≠ 0 := by
    unfold A
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hs.ne_zero
  let a := -B*A⁻¹
  have ep : p = C B + C A * X := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow,hd]
    simp [Finset.sum_range_succ,A,B]
  have hv : p ∣ X - C a := by
    refine ⟨C A⁻¹,?_⟩
    rw [ep,add_mul,mul_right_comm (C A),← map_mul,← map_mul,mul_inv_cancel₀ hA,map_one]
    simp [a,sub_eq_add_neg,add_comm]
  obtain ⟨m,_,he⟩ := (dvd_prime_pow (prime_X_sub_C a) k).mp
    (hpow.trans (pow_dvd_pow_of_dvd hv k))
  have h := eq_of_monic_of_associated r.monic_denom ((monic_X_sub_C a).pow m) he
  have hmd := congrArg natDegree h
  rw [natDegree_pow,natDegree_X_sub_C] at hmd
  refine ⟨a,hpos,?_⟩
  rw [show r.denom.natDegree = m by simpa using hmd]
  exact h

private theorem inverse_polynomial {r : RatFunc ℚ} (hn : IsNonconst r)
    (hi : ¬ hasInfPole r) (hp : (finitePoles r).card ≤ 1) :
    ∃ (a : ℚ) (p : Polynomial ℚ), p.natDegree = r.denom.natDegree ∧
      ∀ z : ℚ, r.denom.eval z ≠ 0 →
      z ≠ a ∧ p.eval (z-a)⁻¹ = ratFuncEvalQ r z := by
  obtain ⟨a,hpos,he⟩ := small_denominator hn hi hp
  let F := r.num.comp (X+C a)
  let N := r.denom.natDegree
  have hdeg : F.natDegree ≤ N := by
    unfold F N
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
    exact le_of_not_gt hi
  have hc : F.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    unfold F
    rw [eval_comp,eval_add,eval_X,eval_C,zero_add]
    obtain ⟨u,v,h⟩ := r.isCoprime_num_denom
    intro hzero
    have hc := congrArg (fun p : Polynomial ℚ => p.eval a) h
    change (u*r.num+v*r.denom).eval a = (1:Polynomial ℚ).eval a at hc
    rw [eval_add,eval_mul,eval_mul,hzero,he,eval_pow,eval_sub,eval_X,eval_C,
      sub_self,zero_pow hpos.ne',eval_one] at hc
    norm_num at hc
  refine ⟨a,reflect N F,?_,?_⟩
  · have hle : (reflect N F).natDegree ≤ N :=
      natDegree_reflect_le.trans (max_le le_rfl hdeg)
    have hge : N ≤ (reflect N F).natDegree := le_natDegree_of_ne_zero (by
      rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self]
      exact hc)
    exact le_antisymm hle hge
  intro z hz
  have hz' : z ≠ a := by
    intro ha
    subst z
    rw [he,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow hpos.ne'] at hz
    contradiction
  refine ⟨hz',?_⟩
  let : Invertible (z-a) := invertibleOfNonzero (sub_ne_zero.mpr hz')
  have hm := eval₂_reflect_mul_pow (RingHom.id ℚ) (z-a) N F hdeg
  rw [invOf_eq_inv,eval₂_id,eval₂_id] at hm
  unfold ratFuncEvalQ
  rw [he,eval_pow,eval_sub,eval_X,eval_C]
  apply (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hz'))).mpr
  rw [hm]
  simp [F,eval_comp]

end ConsecutiveProducts

namespace ConsecutiveProducts
open Polynomial Erdos931 Erdos931.Arithmetic
open scoped Classical

private theorem finite_pole_bound {S : Set (ℕ × ℕ)} (d : RationalParamData 2 2 .forward S)
    (f : RatFunc ℚ) (h : f = d.x_u ∨ f = d.y_u) : (finitePoles f).card ≤ 2 := by
  have hsub : (finitePoles f).image some ⊆ boundaryP1 d.x_u d.y_u 2 2 := by
    intro x hx
    have hm : x ∈ polesP1 f := Finset.mem_union_left _ hx
    unfold boundaryP1
    apply Finset.mem_union_left
    rcases h with rfl|rfl
    · exact Finset.mem_union_left _ hm
    exact Finset.mem_union_right _ hm
  have he := (Finset.card_le_card hsub).trans d.hD0
  rwa [Finset.card_image_of_injective _ (Option.some_injective ℂ)] at he

private theorem poly_eval_bound_on_ball_Q (f : Polynomial ℚ) (R : ℚ) (_hR : 1 ≤ R) :
    ∃ B : ℚ, ∀ z : ℚ, |z| ≤ R → |f.eval z| ≤ B := by
  refine ⟨∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| * R ^ i, fun z hz => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * z ^ i|
      ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i * z ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| * |z| ^ i := by
        refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_pow]
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| * R ^ i := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz i) (abs_nonneg _)

private theorem common_pole {S : Set (ℕ × ℕ)} (d : RationalParamData 2 2 .forward S)
    {a b : ℚ} {p q : Polynomial ℚ}
    (hx : ∀ z : ℚ, d.x_u.denom.eval z ≠ 0 →
      z ≠ a ∧ p.eval (z-a)⁻¹ = ratFuncEvalQ d.x_u z)
    (hy : ∀ z : ℚ, d.y_u.denom.eval z ≠ 0 →
      z ≠ b ∧ q.eval (z-b)⁻¹ = ratFuncEvalQ d.y_u z) :
    a = b := by
  by_contra hne
  have hpos : 0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let R := max 1 (3/|a-b|)
  obtain ⟨A,hA⟩ := poly_eval_bound_on_ball_Q p R (le_max_left _ _)
  obtain ⟨B,hB⟩ := poly_eval_bound_on_ball_Q q R (le_max_left _ _)
  obtain ⟨k,hk⟩ := d.u_x_tendsto (max A B)
  obtain ⟨x,y,ho,_,hx',hy'⟩ := d.u_vals k
  have hxy : ratFuncEvalQ d.x_u (d.u k) ≤ ratFuncEvalQ d.y_u (d.u k) := by
    have hh : x+2 ≤ y := ho.2.2
    rw [hx',hy']
    exact_mod_cast (show x+2-1 ≤ y+2-1 by omega)
  obtain ⟨ha,he⟩ := hx _ (d.u_nonpole_x k)
  obtain ⟨hb,hf⟩ := hy _ (d.u_nonpole_y k)
  have hclose (c : ℚ) (hc : d.u k ≠ c) (h : R < |(d.u k-c)⁻¹|) :
      3*|d.u k-c| < |a-b| := by
    have h' := lt_of_le_of_lt (le_max_right _ _) h
    rw [abs_inv,inv_eq_one_div] at h'
    simpa using (div_lt_div_iff₀ hpos (abs_pos.mpr (sub_ne_zero.mpr hc))).mp h'
  have h1 := hclose a ha (by
    by_contra! hs
    have ht := le_trans (hA _ hs) (le_max_left A B)
    rw [he] at ht
    exact (not_le_of_gt (hk _ le_rfl)) ((le_abs_self _).trans ht))
  have h2 := hclose b hb (by
    by_contra! hs
    have ht := le_trans (hB _ hs) (le_max_right A B)
    rw [hf] at ht
    exact (not_le_of_gt (hk _ le_rfl)) (hxy.trans ((le_abs_self _).trans ht)))
  have hu := abs_sub_le a (d.u k) b
  rw [abs_sub_comm a (d.u k)] at hu
  linarith

theorem polynomial_reparametrization {S : Set (ℕ × ℕ)} (d : RationalParamData 2 2 .forward S)
    (h : ¬ quadraticChart (d.x_u,d.y_u)) :
    ∃ p q : Polynomial ℚ, rationalImage (d.x_u,d.y_u) ⊆ polyImage p q := by
  by_cases hi : hasInfPole d.x_u ∨ hasInfPole d.y_u
  · obtain ⟨hx,hy⟩ := polynomial_at_infinity d hi
    refine ⟨d.x_u.num,d.y_u.num,?_⟩
    rintro z ⟨t,_,_,ht,ht'⟩
    exact ⟨t,by simpa [ratFuncEvalQ,hx] using ht,by simpa [ratFuncEvalQ,hy] using ht'⟩
  have hx : (finitePoles d.x_u).card ≤ 1 := by
    have := finite_pole_bound d d.x_u (Or.inl rfl)
    by_contra! hbad
    exact h (quadratic_of_first_factor (factor_of_two_finite_poles (by dsimp; omega)))
  have hy : (finitePoles d.y_u).card ≤ 1 := by
    have := finite_pole_bound d d.y_u (Or.inr rfl)
    by_contra! hbad
    exact h (quadratic_of_factor (factor_of_two_finite_poles (by dsimp; omega)))
  obtain ⟨a,p,_,hp⟩ := inverse_polynomial d.hx_nc (fun ha => hi (Or.inl ha)) hx
  obtain ⟨b,q,_,hq⟩ := inverse_polynomial d.hy_nc (fun hb => hi (Or.inr hb)) hy
  have he := common_pole d hp hq
  subst b
  refine ⟨p,q,?_⟩
  rintro z ⟨t,ht,ht',hx',hy'⟩
  refine ⟨(t-a)⁻¹,?_,?_⟩
  · rw [(hp t ht).2]; simpa using hx'
  rw [(hq t ht').2]; simpa using hy'

end ConsecutiveProducts
#print axioms ConsecutiveProducts.polynomial_reparametrization

namespace ConsecutiveProducts
open Polynomial Erdos931 Erdos931.Arithmetic
open scoped Classical

def lowDegree (f : Functions) : Prop :=
  ∃ p q : Polynomial ℚ, 1 ≤ q.natDegree ∧ q.natDegree ≤ 4 ∧
    rationalImage f ⊆ polyImage p q

theorem low_degree_criterion :
    ∃ Z : Set Bridge.P1ProdQ, IsClosed Z ∧ Z ≠ Set.univ ∧
    ∃ s : Finset (Curves (candidatePairs Z)),
      (∀ i ∈ s, lowDegree i.val) ∧
      (Asymptotic ↔ ∀ i ∈ s, Sparse (curvePart i.val)) := by
  obtain ⟨Z,hz,hne,s,hcases,hiff⟩ := reduced_criterion
  refine ⟨Z,hz,hne,s,?_,hiff⟩
  intro i hi
  obtain ⟨T,_,d,he⟩ := i.property
  obtain ⟨hl,hq⟩ := hcases i hi
  rw [← he] at hl hq ⊢
  obtain ⟨p,q,hcov⟩ := polynomial_reparametrization d hq
  have hle : q.natDegree ≤ 4 := by
    by_contra! hbad
    exact hl ⟨p,q,hbad,hcov⟩
  refine ⟨p,q,?_,hle,hcov⟩
  by_contra! hsmall
  obtain ⟨N,hN⟩ := d.u_x_tendsto (q.coeff 0)
  obtain ⟨x,y,ho,_,hx,hy⟩ := d.u_vals N
  obtain ⟨t,_,ht⟩ := hcov (show (x,y) ∈ rationalImage (d.x_u,d.y_u) from
    ⟨d.u N,d.u_nonpole_x N,d.u_nonpole_y N,hx,hy⟩)
  rw [eq_C_of_natDegree_eq_zero (by omega : q.natDegree=0),eval_C] at ht
  have hxy : x+2 ≤ y := ho.2.2
  have h := hN N le_rfl
  rw [hx,ht] at h
  have h' : y+2-1 < x+2-1 := by exact_mod_cast h
  omega

end ConsecutiveProducts
#print axioms ConsecutiveProducts.low_degree_criterion
