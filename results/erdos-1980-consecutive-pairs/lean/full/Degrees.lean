import Marks
import Erdos931.Geom.FibreTrace
import Erdos931.Geom.RiemannHurwitz

/-!
Polynomial consequences of equal fibres and an unbounded sequence of
ordered integral values. The elementary growth estimate follows the one
in Erdos931/Geom/Config.lean and works on both tails.
-/
noncomputable section
namespace ConsecutiveProducts
open Polynomial Erdos931 Erdos931.Arithmetic
open scoped Classical

def grows (p q : Polynomial ℚ) : Prop :=
  ∀ M : ℚ, ∃ t : ℚ, M < p.eval t ∧ p.eval t < q.eval t

theorem grows_of_curve {S : Set (ℕ × ℕ)} (i : Curves S) {p q : Polynomial ℚ}
    (hsub : rationalImage i.val ⊆ polyImage p q) : grows p q := by
  obtain ⟨T,_,d,he⟩ := i.property
  rw [← he] at hsub
  intro M
  obtain ⟨N,hN⟩ := d.u_x_tendsto M
  obtain ⟨x,y,ho,_,hx,hy⟩ := d.u_vals N
  obtain ⟨t,hp,hq⟩ := hsub (show (x,y) ∈ rationalImage (d.x_u,d.y_u) from
    ⟨d.u N,d.u_nonpole_x N,d.u_nonpole_y N,hx,hy⟩)
  have hxy : x+2 ≤ y := ho.2.2
  have h := hN N le_rfl
  rw [hx] at h
  refine ⟨t,?_,?_⟩
  · rw [hp]; simpa using h
  rw [hp,hq]
  exact_mod_cast (show x+1 < y+1 by omega)

theorem grows.first_pos {p q : Polynomial ℚ} (h : grows p q) : 1 ≤ p.natDegree := by
  obtain ⟨t,ht,_⟩ := h (p.coeff 0)
  by_contra! hn
  rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0),eval_C] at ht
  simp at ht

private theorem poly_eval_both_signs (p : Polynomial ℚ) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ z : ℚ, 1 ≤ |z| →
      |p.eval z - p.leadingCoeff * z ^ p.natDegree| ≤ C * |z| ^ (p.natDegree - 1) := by
  refine ⟨∑ i ∈ Finset.range p.natDegree, |p.coeff i|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro z hz
  have hsum : p.eval z =
      (∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i) +
      p.leadingCoeff * z ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
  rw [hsum, add_sub_cancel_right]
  calc |∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i|
      ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i * z ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * |z| ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_pow]
    _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * |z| ^ (p.natDegree - 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hz (by omega)) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) * |z| ^ (p.natDegree - 1) := by
        rw [Finset.sum_mul]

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

theorem grows.le {p q : Polynomial ℚ} (h : grows p q) : p.natDegree ≤ q.natDegree := by
  by_contra! hdeg
  obtain ⟨A,hA,ha⟩ := poly_eval_both_signs p
  obtain ⟨B,hB,hb⟩ := poly_eval_both_signs q
  have hp : 0 < |p.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr (by
    rintro rfl; simp at hdeg))
  let R := max 1 ((A+B+|q.leadingCoeff|)/|p.leadingCoeff|)
  obtain ⟨M,hM⟩ := poly_eval_bound_on_ball_Q p R (le_max_left _ _)
  obtain ⟨t,ht,hq⟩ := h (max M 0)
  have ht' : R < |t| := by
    by_contra! he
    exact not_le_of_gt ((le_max_left _ _).trans_lt ht) ((le_abs_self _).trans (hM t he))
  have ht1 := (le_max_left _ _).trans ht'.le
  have ht0 := (le_max_right _ _).trans_lt ht
  have hlow : |p.leadingCoeff| * |t|^p.natDegree ≤
      p.eval t + A*|t|^(p.natDegree-1) := by
    have h' := abs_sub_abs_le_abs_sub (p.leadingCoeff*t^p.natDegree) (p.eval t)
    rw [abs_sub_comm,abs_mul,abs_pow,abs_of_pos ht0] at h'
    linarith [ha t ht1]
  have hup : q.eval t ≤ (B+|q.leadingCoeff|) * |t|^(p.natDegree-1) := by
    have hh := (abs_le.mp (hb t ht1)).2
    have hx := le_abs_self (q.leadingCoeff*t^q.natDegree)
    rw [abs_mul,abs_pow] at hx
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1
      (show q.natDegree ≤ p.natDegree-1 by omega)) (abs_nonneg q.leadingCoeff),
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1
      (show q.natDegree-1 ≤ p.natDegree-1 by omega)) hB]
  have he := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt ht')
  have hlt := mul_lt_mul_of_pos_right he (show 0 < |t|^(p.natDegree-1) by
    have := (show 0 < |t| by linarith); positivity)
  rw [show |t|^p.natDegree=|t| *|t|^(p.natDegree-1) by
    rw [←pow_succ',Nat.sub_add_cancel h.first_pos]] at hlow
  linarith

def center (p : Polynomial ℚ) : Polynomial ℚ := 2*p-1

theorem center_degree (p : Polynomial ℚ) : (center p).natDegree = p.natDegree := by
  unfold center
  rw [show (1:Polynomial ℚ) = C 1 from rfl,show (2:Polynomial ℚ) = C 2 by norm_num [map_ofNat],
    natDegree_sub_C,natDegree_C_mul (by norm_num : (2:ℚ) ≠ 0)]

theorem boundary_degree (P : Polynomial ℚ) : (P^2-1).natDegree = 2*P.natDegree := by
  rw [show (1:Polynomial ℚ) = C 1 from rfl,natDegree_sub_C,natDegree_pow]

private theorem boundary_ne_zero {P : Polynomial ℚ} (h : 1 ≤ P.natDegree) : P^2-1 ≠ 0 := by
  intro h0
  have hd := boundary_degree P
  rw [h0,natDegree_zero] at hd
  omega

open UniqueFactorizationMonoid EuclideanDomain in
private theorem radical_dvd_of_zeros {P Q : Polynomial ℚ}
    (hp : P ≠ 0) (hq : Q ≠ 0) (hz : ∀ z : ℂ, aeval z P = 0 → aeval z Q = 0) :
    radical P ∣ Q := by
  apply (radical_dvd_iff_primeFactors_subset hq).mpr
  intro R hR
  obtain ⟨hr,hn,hdiv⟩ := (mem_normalizedFactors_iff' hp).mp (mem_primeFactors.mp hR)
  apply mem_primeFactors.mpr
  refine (mem_normalizedFactors_iff' hq).mpr ⟨hr,hn,?_⟩
  by_contra hnot
  obtain ⟨z,hz'⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ R (degree_pos_of_irreducible hr).ne'
  obtain ⟨s,hs⟩ := hdiv
  have hQ := hz z (by rw [hs,map_mul,hz',zero_mul])
  obtain ⟨u,v,h⟩ := hr.coprime_iff_not_dvd.mpr hnot
  have he := congrArg (aeval z) h
  rw [map_add,map_mul,map_mul,hz',hQ,mul_zero,mul_zero,add_zero,map_one] at he
  exact zero_ne_one he

open UniqueFactorizationMonoid EuclideanDomain in
theorem derivative_divisibility {p q : Polynomial ℚ}
    (hp : 1 ≤ p.natDegree) (hq : 1 ≤ q.natDegree) (hm : equalMarks p q) :
    (center q)^2-1 ∣ ((center p)^2-1)*derivative (center q) := by
  let P := center p
  let Q := center q
  have hP : P^2-1 ≠ 0 := boundary_ne_zero (by simpa [P,center_degree] using hp)
  have hQ : Q^2-1 ≠ 0 := boundary_ne_zero (by simpa [Q,center_degree] using hq)
  have he (r : Polynomial ℚ) : center r ^ 2 - 1 = 4*boundaryProduct r := by
    unfold center boundaryProduct
    ring
  have hrad : radical (Q^2-1) ∣ P^2-1 := by
    refine radical_dvd_of_zeros hQ hP (fun z hz => ?_)
    unfold Q at hz
    unfold P
    rw [he,map_mul,map_ofNat] at hz ⊢
    exact mul_eq_zero_of_right _ ((hm z).mpr ((mul_eq_zero.mp hz).resolve_left (by norm_num)))
  have htotal : Q^2-1 ∣ (P^2-1)*derivative (Q^2-1) := by
    have h := mul_dvd_mul hrad (divRadical_dvd_derivative (Q^2-1))
    rwa [radical_mul_divRadical] at h
  rw [map_sub,derivative_one,sub_zero,derivative_pow] at htotal
  norm_num only [Nat.cast_ofNat,pow_one] at htotal
  have hcop : IsCoprime (Q^2-1) (2*Q) := by
    refine ⟨-1,C ((2:ℚ)⁻¹)*Q,?_⟩
    have h2 : C ((2:ℚ)⁻¹)*2 = (1:Polynomial ℚ) := by
      rw [show (2:Polynomial ℚ)=C 2 by norm_num [map_ofNat],← map_mul]; norm_num
    linear_combination Q^2*h2
  apply hcop.dvd_of_dvd_mul_right
  rw [map_ofNat] at htotal
  change (Q^2-1) ∣ ((P^2-1)*derivative Q)*(2*Q)
  convert htotal using 1
  ring


private def overR (p : Polynomial ℚ) := p.map (algebraMap ℚ ℝ)
private def overC (p : Polynomial ℚ) := (overR p).map (algebraMap ℝ ℂ)

private lemma eval_overC (p : Polynomial ℚ) (z : ℂ) : (overC p).eval z = aeval z p := by
  unfold overC overR
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ ℝ ℂ, eval_map, aeval_def]

private lemma degree_overC (p : Polynomial ℚ) : (overC p).natDegree = p.natDegree := by
  simp [overC,overR]

private lemma degree_overR (p : Polynomial ℚ) : (overR p).natDegree = p.natDegree := by
  simp [overR]

private lemma boundary_iff (p : Polynomial ℚ) (z : ℂ) :
    aeval z (boundaryProduct p) = 0 ↔ (overC p).eval z = 0 ∨ (overC p).eval z = 1 := by
  rw [eval_overC,boundaryProduct,map_mul,map_sub,map_one,mul_eq_zero,sub_eq_zero]

private lemma marked_iff {p : Polynomial ℚ} (hp : 1 ≤ p.natDegree) (z : ℂ) :
    z ∈ polyMarks (overC p) 2 ↔ (overC p).eval z = 0 ∨ (overC p).eval z = 1 := by
  have hd : 1 ≤ (overC p).natDegree := by rwa [degree_overC]
  rw [polyMarks,Multiset.mem_toFinset,mem_roots (gridPoly_comp_ne_zero hd 2)]
  unfold IsRoot
  rw [gridPoly_comp_eq]
  simp [Finset.prod_range_succ,sub_eq_zero]

private lemma mark_card {p : Polynomial ℚ} (hp : 1 ≤ p.natDegree) :
    p.natDegree+1 ≤ (polyMarks (overC p) 2).card ∧
      (polyMarks (overC p) 2).card ≤ 2*p.natDegree := by
  have hd : 1 ≤ (overC p).natDegree := by rwa [degree_overC]
  simpa [degree_overC] using polyMarks_card_bounds hd 2 (by decide)

private lemma mark_bounds {p q : Polynomial ℚ} (hp : 1 ≤ p.natDegree)
    (hq : 1 ≤ q.natDegree) (hm : equalMarks p q) : q.natDegree + 1 ≤ 2*p.natDegree := by
  have he : polyMarks (overC p) 2 = polyMarks (overC q) 2 := by
    ext z
    rw [marked_iff hp,marked_iff hq,← boundary_iff,← boundary_iff,hm z]
  exact (mark_card hq).1.trans (by rw [← he]; exact (mark_card hp).2)

/- The following elementary sum facts adapt Erdos931/Geom/EqualDegree.lean. -/
private lemma multiset_sum_re (s : Multiset ℂ) :
    s.sum.re = (s.map Complex.re).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma multiset_sum_nonneg_eq_zero {α : Type*} (s : Multiset α) (φ : α → ℝ)
    (hnonneg : ∀ x ∈ s, 0 ≤ φ x) (hzero : (s.map φ).sum = 0) :
    ∀ x ∈ s, φ x = 0 := by
  classical
  intro x hx
  have hcons := Multiset.cons_erase hx
  have hsum : φ x + ((s.erase x).map φ).sum = 0 := by
    rw [← Multiset.sum_cons, ← Multiset.map_cons, hcons, hzero]
  have hrest : 0 ≤ ((s.erase x).map φ).sum := by
    refine Multiset.sum_nonneg fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    exact hnonneg z (Multiset.mem_of_mem_erase hz)
  linarith [hnonneg x hx]

private lemma sum_bounds (s : Multiset ℂ) (hc : 0 < s.card)
    (hs : ∀ z ∈ s, z = 0 ∨ z = 1) (x : ℝ) (hm : s.sum = (s.card:ℂ)*x) :
    0 ≤ x ∧ x ≤ 1 ∧ ((x = 0 ∨ x = 1) → ∀ z ∈ s, z = (x:ℂ)) := by
  have hsum : (s.map Complex.re).sum = (s.card:ℝ)*x := by rw [← multiset_sum_re,hm]; simp
  have hco : (s.map (fun z => 1-z.re)).sum = (s.card:ℝ)-(s.map Complex.re).sum := by
    clear hsum hc hs hm
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,ih]
      ring
  have h0 (z : ℂ) (hz : z ∈ s) : 0 ≤ z.re := by rcases hs z hz with rfl|rfl <;> simp
  have h1 (z : ℂ) (hz : z ∈ s) : 0 ≤ 1-z.re := by rcases hs z hz with rfl|rfl <;> simp
  have h0' : 0 ≤ (s.map Complex.re).sum := Multiset.sum_nonneg (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    exact h0 z hz)
  have h1' : 0 ≤ (s.map (fun z => 1-z.re)).sum := Multiset.sum_nonneg (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    exact h1 z hz)
  have hn : 0 < (s.card:ℝ) := by exact_mod_cast hc
  refine ⟨?_,?_,?_⟩
  · exact nonneg_of_mul_nonneg_right (by linarith only [hsum,h0'] : 0 ≤ (s.card:ℝ)*x) hn
  · apply le_of_mul_le_mul_left _ hn
    linarith
  rintro (hx|hx) z hz
  · have hy := multiset_sum_nonneg_eq_zero s Complex.re h0 (by rw [hsum,hx,mul_zero]) z hz
    rcases hs z hz with rfl|rfl <;> simp_all only [Complex.zero_re,Complex.one_re,
      Complex.ofReal_zero,one_ne_zero]
  · have hy := multiset_sum_nonneg_eq_zero s (fun z => 1-z.re) h1 (by rw [hco,hsum,hx]; ring) z hz
    rcases hs z hz with rfl|rfl <;> simp_all only [Complex.zero_re,Complex.one_re,
      Complex.ofReal_one,sub_zero,one_ne_zero]

private def ratio (p q : Polynomial ℚ) := (overR q).leadingCoeff / (overR p).leadingCoeff

private theorem endpoint_means {p q : Polynomial ℚ} (hp : 1 ≤ p.natDegree)
    (he : q.natDegree = p.natDegree) (hm : equalMarks p q) :
    ∃ b : ℝ, ∀ x : ℝ, x=0 ∨ x=1 →
      0 ≤ ratio p q*x+b ∧ ratio p q*x+b ≤ 1 ∧
      (ratio p q*x+b=0 ∨ ratio p q*x+b=1 →
        ∀ z : ℂ, (overC p).eval z = (x:ℂ) → (overC q).eval z = ((ratio p q*x+b:ℝ):ℂ)) := by
  have hp' : 1 ≤ (overR p).natDegree := by rwa [degree_overR]
  obtain ⟨b,hb⟩ := poly_fibre_mean_affine (g:=overR q) hp' (by rwa [degree_overR,degree_overR])
  refine ⟨b,fun x hx => ?_⟩
  let F : Polynomial ℂ := overC p - C (x:ℂ)
  let s := F.roots.map (overC q).eval
  have hdeg : F.natDegree = p.natDegree := by unfold F; rw [natDegree_sub_C,degree_overC]
  have hf : F ≠ 0 := by
    intro hzero
    rw [hzero,natDegree_zero] at hdeg
    omega
  have hcard : s.card = p.natDegree := by
    unfold s; rw [Multiset.card_map,complex_roots_card_eq_natDegree,hdeg]
  have hroot (z : ℂ) : z ∈ F.roots ↔ (overC p).eval z = (x:ℂ) := by
    rw [mem_roots hf]
    simp only [F,IsRoot,eval_sub,eval_C,sub_eq_zero]
  have hvals (y : ℂ) (hy : y ∈ s) : y = 0 ∨ y = 1 := by
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    rw [← boundary_iff,← hm z,boundary_iff,(hroot z).mp hz]
    rcases hx with rfl|rfl <;> simp
  have hmean : s.sum = (s.card:ℂ)*((ratio p q*x+b:ℝ):ℂ) := by
    rw [hcard,← degree_overR p]
    push_cast
    exact hb (x:ℂ)
  obtain ⟨h0,h1,h2⟩ := sum_bounds s (by omega) hvals _ hmean
  refine ⟨h0,h1,?_⟩
  intro h z hz
  exact h2 h _ (Multiset.mem_map.mpr ⟨z,(hroot z).mpr hz,rfl⟩)

private lemma eval_overC_rat (p : Polynomial ℚ) (t : ℚ) :
    (overC p).eval (t:ℂ) = ((p.eval t:ℚ):ℂ) := by
  unfold overC overR
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ ℝ ℂ]
  simp only [Polynomial.eval_eq_sum_range, natDegree_map, coeff_map, Rat.cast_sum,
    Rat.cast_mul,Rat.cast_pow]
  rfl

private lemma unit_interval {a d b c : ℝ} (had : a*d = 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (ha : 0 ≤ a+b) (ha' : a+b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d+c) (hd' : d+c ≤ 1) :
    (b=0 ∨ b=1) ∧ (a+b=0 ∨ a+b=1) := by
  rcases le_total 0 a with h|h
  · have h1 := mul_le_mul_of_nonneg_left (show d ≤ 1 by linarith) h
    exact ⟨Or.inl (by linarith),Or.inr (by linarith)⟩
  have h1 := mul_le_mul_of_nonpos_left (show -1 ≤ d by linarith) h
  exact ⟨Or.inr (by linarith),Or.inl (by linarith)⟩

private lemma affine_identity {p q : Polynomial ℚ} (hp : 1 ≤ p.natDegree)
    (he : q.natDegree = p.natDegree) {a b : ℝ}
    (h : ∀ z : ℂ, z ∈ polyMarks (overC p) 2 →
      (overC q).eval z = (a:ℂ)*(overC p).eval z+(b:ℂ)) :
    overC q = C (a:ℂ)*overC p + C (b:ℂ) := by
  let G := overC q - (C (a:ℂ)*overC p + C (b:ℂ))
  by_contra hne
  have hG : G ≠ 0 := sub_ne_zero.mpr hne
  have hd : G.natDegree ≤ p.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [degree_overC,he]
    rw [natDegree_add_C]
    exact (natDegree_C_mul_le _ _).trans_eq (degree_overC p)
  have hsub : polyMarks (overC p) 2 ⊆ G.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset,mem_roots hG]
    simp only [IsRoot,G,eval_sub,eval_mul,eval_add,eval_C,h z hz,sub_self]
  have hc := (mark_card hp).1.trans ((Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' G).trans hd)))
  omega

theorem grows.ne {p q : Polynomial ℚ} (hg : grows p q) (hm : equalMarks p q) :
    p.natDegree ≠ q.natDegree := by
  intro he
  have hp := hg.first_pos
  have hq : 1 ≤ q.natDegree := he ▸ hp
  obtain ⟨b,h⟩ := endpoint_means hp he.symm hm
  obtain ⟨c,k⟩ := endpoint_means hq he (fun z => (hm z).symm)
  have hab : ratio p q * ratio q p = 1 := by
    have hlc (r : Polynomial ℚ) (hr : 1 ≤ r.natDegree) : (overR r).leadingCoeff ≠ 0 := by
      apply leadingCoeff_ne_zero.mpr
      intro h0
      have h1 := degree_overR r
      rw [h0,natDegree_zero] at h1
      omega
    unfold ratio
    field_simp [hlc p hp,hlc q hq]
  have h0 := h 0 (.inl rfl)
  have h1 := h 1 (.inr rfl)
  have k0 := k 0 (.inl rfl)
  have k1 := k 1 (.inr rfl)
  simp only [mul_zero,zero_add,mul_one,Complex.ofReal_zero,Complex.ofReal_one] at h0 h1 k0 k1
  obtain ⟨hb,ha⟩ := unit_interval hab h0.1 h0.2.1 h1.1 h1.2.1 k0.1 k0.2.1 k1.1 k1.2.1
  have haff : overC q = C (ratio p q:ℂ)*overC p + C (b:ℂ) := by
    apply affine_identity hp he.symm
    intro z hz
    rcases (marked_iff hp z).mp hz with hz'|hz'
    · rw [hz',mul_zero,zero_add]; exact h0.2.2 hb z hz'
    rw [hz',mul_one,← Complex.ofReal_add]; exact h1.2.2 ha z hz'
  obtain ⟨t,ht,ht'⟩ := hg 1
  have hval : ((q.eval t:ℚ):ℝ) = ratio p q*((p.eval t:ℚ):ℝ)+b := by
    apply Complex.ofReal_injective
    push_cast
    rw [← eval_overC_rat,← eval_overC_rat,haff,eval_add,eval_mul,eval_C,eval_C]
  have htR : (1:ℝ) < ((p.eval t:ℚ):ℝ) := by exact_mod_cast ht
  have htR' : ((p.eval t:ℚ):ℝ) < ((q.eval t:ℚ):ℝ) := by exact_mod_cast ht'
  have ha1 : ratio p q ≤ 1 := by linarith [h0.1,h1.2.1]
  nlinarith only [htR',hval,mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr htR.le),h1.2.1]

theorem degree_pairs {p q : Polynomial ℚ} (hg : grows p q)
    (hq : 1 ≤ q.natDegree) (h4 : q.natDegree ≤ 4) (hm : equalMarks p q) :
    (p.natDegree=2 ∧ q.natDegree=3) ∨ (p.natDegree=3 ∧ q.natDegree=4) := by
  have := hg.le
  have := hg.ne hm
  have := mark_bounds hg.first_pos hq hm
  omega

def Classification (d e : ℕ) : Prop :=
  ∀ (P Q : Polynomial ℚ), P.natDegree = d → Q.natDegree = e →
    Q^2 - 1 ∣ (P^2 - 1)*derivative Q → P^2 - 1 ∣ (Q^2 - 1)*derivative P →
    ∀ z : ℤ × ℤ, 1 < z.1 ∧ z.1 < z.2 → ∀ t : ℚ,
      P.eval t = 2*(z.1:ℚ)+1 → Q.eval t = 2*(z.2:ℚ)+1 → rationalCurves z

private lemma eval_center {p : Polynomial ℚ} {t : ℚ} {m : ℤ} (hm : 0 ≤ m)
    (ht : p.eval t = ((m.toNat+1:ℕ):ℚ)) : (center p).eval t = 2*(m:ℚ)+1 := by
  have hc : (m.toNat:ℚ) = m := by exact_mod_cast Int.toNat_of_nonneg hm
  simp only [center,eval_sub,eval_mul,eval_ofNat,eval_one,ht,Nat.cast_add,Nat.cast_one,hc]
  ring

open Filter Asymptotics in
theorem asymptotic_of_classification (h23 : Classification 2 3) (h34 : Classification 3 4) :
    Asymptotic := by
  obtain ⟨Z,_,_,s,hs,hiff⟩ := matched_criterion
  apply hiff.mpr
  intro i hi
  obtain ⟨p,q,hq,hq4,hm,hsub⟩ := hs i hi
  have hg := grows_of_curve i hsub
  have h1 := derivative_divisibility hg.first_pos hq hm
  have h2 := derivative_divisibility hq hg.first_pos (fun z => (hm z).symm)
  have hempty (X : ℝ) : curvePart i.val X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hex,him⟩ := Finset.mem_filter.mp hz
    obtain ⟨hsol,hnot⟩ := Finset.mem_filter.mp hex
    obtain ⟨hx,hy,_,_⟩ := mem_solutions.mp hsol
    obtain ⟨t,ht,ht'⟩ := hsub him
    apply hnot
    apply (rational_iff hx hy).mp
    have hpval := eval_center (m:=z.1) (by omega) ht
    have hqval := eval_center (m:=z.2) (by omega) ht'
    rcases degree_pairs hg hq hq4 hm with ⟨hd,he⟩|⟨hd,he⟩
    · exact h23 (center p) (center q) ((center_degree p).trans hd) ((center_degree q).trans he)
        h1 h2 z ⟨hx,hy⟩ t hpval hqval
    exact h34 (center p) (center q) ((center_degree p).trans hd) ((center_degree q).trans he)
      h1 h2 z ⟨hx,hy⟩ t hpval hqval
  apply IsBigO.of_bound 0
  filter_upwards with X
  simp [hempty]

end ConsecutiveProducts
#print axioms ConsecutiveProducts.degree_pairs
#print axioms ConsecutiveProducts.derivative_divisibility
#print axioms ConsecutiveProducts.asymptotic_of_classification
