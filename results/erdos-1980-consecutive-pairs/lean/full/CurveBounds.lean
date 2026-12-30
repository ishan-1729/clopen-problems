import PairCover

/-!
Any curve admitting a polynomial parametrization of large enough degree
contributes at most the permitted error. The parametrization need not be
injective. The denominator argument is adapted from the local
clear_denoms and rat_den_dvd_of_inf_pole proofs in
Erdos931/Arithmetic/RationalParamAlgebra.lean. The real growth estimate
adapts Erdos931/Geom/Config.lean to both parameter signs.
-/
noncomputable section
namespace ConsecutiveProducts
open Polynomial Filter Finset Asymptotics
open scoped Classical
theorem clear_denoms (P : Polynomial ℚ) :
    ∃ (D : ℕ) (Pz : Polynomial ℤ), 0 < D ∧
      Pz.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * P := by
  let D : ℕ := ∏ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (P.coeff i).pos
  let Pz : Polynomial ℤ :=
    ∑ i ∈ Finset.range (P.natDegree + 1),
      Polynomial.C ((P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ)) * Polynomial.X ^ i
  refine ⟨D, Pz, hDpos, ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp only [Pz]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_ite_eq _ n, ite_eq_left_iff.mpr (fun h => (h hn).elim)]
    have hdvd : (P.coeff n).den ∣ D := Finset.dvd_prod_of_mem _ hn
    have hden_ne : ((P.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff n).den_nz
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    have hmul_div : ((D / (P.coeff n).den : ℕ) : ℚ) * ((P.coeff n).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hrat : P.coeff n = ((P.coeff n).num : ℚ) / ((P.coeff n).den : ℚ) :=
      (Rat.num_div_den (P.coeff n)).symm
    conv_rhs => rw [hrat]
    field_simp [hden_ne]
    linear_combination ((P.coeff n).num : ℚ) * hmul_div
  · rw [Finset.sum_ite_eq _ n, ite_eq_right_iff.mpr (fun h => (hn h).elim)]
    have hgt : P.natDegree < n := by
      rw [Finset.mem_range] at hn; omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private theorem rat_den_dvd_of_inf_pole {P : Polynomial ℚ} {a : ℕ} (hdeg : a < P.natDegree) :
    ∃ B : ℕ, 0 < B ∧ ∀ (z : ℚ) (n : ℤ), z ≠ 0 →
      P.eval z / z ^ a = (n : ℚ) → z.den ∣ B := by
  obtain ⟨D, Pz, hDpos, hPz⟩ := clear_denoms P
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPz_deg : Pz.natDegree = P.natDegree := by
    have h1 : (Pz.map (Int.castRingHom ℚ)).natDegree = Pz.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective Pz
    rw [← h1, hPz, Polynomial.natDegree_C_mul hDne]
  have hPz_lc : Pz.coeff P.natDegree ≠ 0 := by
    rw [← hPz_deg]
    intro h0
    have hP0 : P = 0 := by
      have hPz0 : Pz = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
      have h1 : Polynomial.C (D : ℚ) * P = 0 := by rw [← hPz, hPz0, Polynomial.map_zero]
      exact (mul_eq_zero.mp h1).resolve_left (Polynomial.C_ne_zero.mpr hDne)
    rw [hP0, Polynomial.natDegree_zero] at hdeg
    omega
  refine ⟨(Pz.coeff P.natDegree).natAbs, Int.natAbs_pos.mpr hPz_lc, fun z n hz hval => ?_⟩
  set m := P.natDegree
  have hza_ne : z ^ a ≠ 0 := pow_ne_zero a hz
  have heval_eq : (Pz.map (Int.castRingHom ℚ)).eval z = (D : ℚ) * ((n : ℚ) * z ^ a) := by
    rw [hPz, Polynomial.eval_mul, Polynomial.eval_C, (div_eq_iff hza_ne).mp hval]
  have hqne : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
  have hz_eq : z = (z.num : ℚ) / (z.den : ℚ) := (Rat.num_div_den z).symm
  have hlhs : (Pz.map (Int.castRingHom ℚ)).eval z * (z.den : ℚ) ^ m =
      ((∑ j ∈ Finset.range (m + 1),
        Pz.coeff j * z.num ^ j * (z.den : ℤ) ^ (m - j) : ℤ) : ℚ) := by
    rw [Polynomial.eval_eq_sum_range' (n := m + 1) (by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hPz_deg]; omega)]
    rw [Finset.sum_mul, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hzj : z ^ j = (z.num : ℚ) ^ j / (z.den : ℚ) ^ j := by rw [← div_pow, ← hz_eq]
    rw [hzj]
    simp only [Polynomial.coeff_map, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast]
    have hpow : (z.den : ℚ) ^ m = (z.den : ℚ) ^ j * (z.den : ℚ) ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow]
    field_simp [hqne]
  have hrhs : ((D : ℚ) * ((n : ℚ) * z ^ a)) * (z.den : ℚ) ^ m =
      (((D : ℤ) * n * z.num ^ a * (z.den : ℤ) ^ (m - a) : ℤ) : ℚ) := by
    have hza : z ^ a = (z.num : ℚ) ^ a / (z.den : ℚ) ^ a := by rw [← div_pow, ← hz_eq]
    rw [hza]
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow]
    have hpow : (z.den : ℚ) ^ m = (z.den : ℚ) ^ a * (z.den : ℚ) ^ (m - a) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow]
    field_simp [hqne]
  have hint : (∑ j ∈ Finset.range (m + 1),
      Pz.coeff j * z.num ^ j * (z.den : ℤ) ^ (m - j)) =
      (D : ℤ) * n * z.num ^ a * (z.den : ℤ) ^ (m - a) := by
    apply Int.cast_injective (α := ℚ)
    rw [← hlhs, ← hrhs, heval_eq]
  rw [Finset.sum_range_succ] at hint
  simp only [Nat.sub_self, pow_zero, mul_one] at hint
  have hdvd_sum : (z.den : ℤ) ∣ ∑ j ∈ Finset.range m,
      Pz.coeff j * z.num ^ j * (z.den : ℤ) ^ (m - j) := by
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - j ≠ 0)
    rw [hd', pow_succ']
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hdvd_rhs : (z.den : ℤ) ∣ (D : ℤ) * n * z.num ^ a * (z.den : ℤ) ^ (m - a) := by
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - a ≠ 0)
    rw [hd', pow_succ']
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hdvd_top : (z.den : ℤ) ∣ Pz.coeff m * z.num ^ m := by
    have hsub : Pz.coeff m * z.num ^ m =
        (D : ℤ) * n * z.num ^ a * (z.den : ℤ) ^ (m - a) -
        ∑ j ∈ Finset.range m, Pz.coeff j * z.num ^ j * (z.den : ℤ) ^ (m - j) := by
      linarith
    rw [hsub]
    exact dvd_sub hdvd_rhs hdvd_sum
  have hnat_dvd : z.den ∣ (Pz.coeff m).natAbs * z.num.natAbs ^ m := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_top
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hcop : Nat.Coprime z.den (z.num.natAbs ^ m) := z.reduced.symm.pow_right m
  exact hcop.dvd_of_dvd_mul_right hnat_dvd

private theorem poly_eval_both_signs (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 ≤ |z| →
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

private theorem growth {p : Polynomial ℝ} (hd : 5 ≤ p.natDegree) :
    ∃ C : ℝ, 0 < C ∧ ∀ z X : ℝ, 1 ≤ X → |p.eval z| ≤ 2*X →
      |z| ≤ C * X ^ ((5:ℝ)⁻¹) := by
  obtain ⟨D,hD,he⟩ := poly_eval_both_signs p
  let A := |p.leadingCoeff|
  have ha : 0 < A := abs_pos.mpr (leadingCoeff_ne_zero.mpr (by
    rintro rfl; simp at hd))
  let R := max 1 (2*D/A)
  have hr : 1 ≤ R := le_max_left _ _
  let K := max (R^5) (4/A)
  have hk : 0 < K := lt_of_lt_of_le (by positivity : 0 < 4/A) (le_max_right _ _)
  refine ⟨K ^ ((5:ℝ)⁻¹), by positivity, ?_⟩
  intro z X hX hv
  suffices h : |z|^5 ≤ K*X by
    have hx := Real.rpow_le_rpow (by positivity) h (show 0 ≤ (5:ℝ)⁻¹ by norm_num)
    rw [Real.mul_rpow hk.le (by linarith), ← Real.rpow_natCast_mul (abs_nonneg _),
      show (↑(5:ℕ):ℝ)*(5:ℝ)⁻¹ = 1 by norm_num, Real.rpow_one] at hx
    exact hx
  by_cases hs : |z| ≤ R
  · exact (pow_le_pow_left₀ (abs_nonneg _) hs 5).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right hk.le hX))
  have hz := lt_of_not_ge hs
  have hz1 := hr.trans hz.le
  have hma : 2*D ≤ |z| *A := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hz.le)
  have hD' := mul_le_mul_of_nonneg_right hma (show 0 ≤ |z| ^ (p.natDegree-1) by positivity)
  have hm : |z| ^ p.natDegree = |z| * |z|^(p.natDegree-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ p.natDegree by omega)]
  have hl : A * |z|^p.natDegree ≤ 2*X + D*|z|^(p.natDegree-1) := by
    unfold A
    rw [← abs_pow, ← abs_mul]
    have hdiff := abs_sub_abs_le_abs_sub (p.leadingCoeff * z^p.natDegree) (p.eval z)
    rw [abs_sub_comm (p.leadingCoeff * z^p.natDegree) (p.eval z)] at hdiff
    linarith [he z hz1]
  have hw : A * |z|^p.natDegree ≤ 4*X := by rw [hm] at hl ⊢; linarith
  apply le_trans (pow_le_pow_right₀ hz1 hd)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith : 0 ≤ X))
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ ha).mpr (by linarith)

def polyImage (p q : Polynomial ℚ) : Set (ℕ × ℕ) :=
  {z | ∃ u : ℚ, p.eval u = ((z.1+1 : ℕ):ℚ) ∧ q.eval u = ((z.2+1 : ℕ):ℚ)}

private theorem bounded_parameter {q : Polynomial ℚ} (hd : 5 ≤ q.natDegree) :
    ∃ (B : ℕ) (K : ℝ), 0 < B ∧ 0 < K ∧
      ∀ (X : ℝ) (u : ℚ) (y : ℕ), 1 ≤ X → (y:ℝ) < X →
      q.eval u = ((y+1:ℕ):ℚ) →
      ∃ k : ℤ, |k| ≤ ⌊K * X^((5:ℝ)⁻¹)⌋ ∧ (k:ℚ)/B = u := by
  obtain ⟨B,hB,hden⟩ := rat_den_dvd_of_inf_pole (P:=q) (a:=0) (by omega)
  let r := q.map (algebraMap ℚ ℝ)
  have hr : r.natDegree = q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective _
  obtain ⟨C,hC,hsize⟩ := growth (p:=r) (hr.symm ▸ hd)
  refine ⟨B,B*C,hB,by positivity,?_⟩
  intro X u y hX hy he
  have hu : u.den ∣ B := by
    by_cases hz : u = 0
    · simp [hz]
    exact hden u (y+1) hz (by simp [he])
  have hv : r.eval (u:ℝ) = ((q.eval u:ℚ):ℝ) := by
    unfold r
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Polynomial.coeff_map]
    rfl
  have hsz : |(u:ℝ)| ≤ C * X^((5:ℝ)⁻¹) := by
    refine hsize _ X hX ?_
    rw [hv,he]; push_cast; rw [abs_of_nonneg (by positivity)]; linarith
  obtain ⟨m,hm⟩ := hu
  let k : ℤ := u.num * m
  have hk : (k:ℚ) = u*B := by
    rw [hm,Nat.cast_mul,← mul_assoc, Rat.mul_den_eq_num]
    simp [k]
  refine ⟨k,Int.le_floor.mpr ?_,(div_eq_iff (by positivity)).mpr hk⟩
  have hkr : (k:ℝ) = (u:ℝ)*B := by exact_mod_cast hk
  rw [Int.cast_abs,hkr,abs_mul,abs_of_nonneg (show 0 ≤ (B:ℝ) by positivity)]
  linarith [mul_le_mul_of_nonneg_right hsz (show 0 ≤ (B:ℝ) by positivity)]

/-- The second coordinate may be any polynomial in a new rational
parameter, independent of the one used to extract the curve. -/
def largePolynomial (f : Functions) : Prop :=
  ∃ p q : Polynomial ℚ, 5 ≤ q.natDegree ∧ rationalImage f ⊆ polyImage p q

theorem sparse_large {f : Functions} (hf : largePolynomial f) : Sparse (curvePart f) := by
  obtain ⟨p,q,hd,hsub⟩ := hf
  obtain ⟨B,K,_,hK,h⟩ := bounded_parameter hd
  apply IsBigO.of_bound (2*K+1)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  let T : ℤ := ⌊K*X^((5:ℝ)⁻¹)⌋
  let mapPair (k : ℤ) : ℤ × ℤ := (⌊p.eval ((k:ℚ)/B)⌋-1,⌊q.eval ((k:ℚ)/B)⌋-1)
  have hs : curvePart f X ⊆ (Icc (-T) T).image mapPair := by
    intro z hz
    obtain ⟨hex,him⟩ := mem_filter.mp hz
    obtain ⟨hm,hn,hy,_⟩ := mem_solutions.mp (mem_filter.mp hex).1
    obtain ⟨u,hp,hq⟩ := hsub him
    have he1 : ((coords z).1:ℤ) = z.1 := by simp [coords,Int.toNat_of_nonneg (by omega : 0 ≤ z.1)]
    have he2 : ((coords z).2:ℤ) = z.2 := by simp [coords,Int.toNat_of_nonneg (by omega : 0 ≤ z.2)]
    have hyy : ((coords z).2:ℝ) < X := by rw [← he2] at hy; push_cast at hy; exact hy
    obtain ⟨k,hk,hu⟩ := h X u _ hX hyy hq
    refine mem_image.mpr ⟨k,mem_Icc.mpr (abs_le.mp hk),?_⟩
    dsimp only [mapPair]
    rw [hu,hp,hq,Int.floor_natCast,Int.floor_natCast]
    push_cast
    rw [he1,he2]
    simp
  have hr := Real.one_le_rpow hX (show 0 ≤ (5:ℝ)⁻¹ by norm_num)
  have ht : 0 ≤ T := Int.floor_nonneg.mpr (mul_nonneg hK.le (by linarith))
  have he : ((Icc (-T) T).card:ℝ) = (T:ℝ)+1-(-T) := by
    exact_mod_cast Int.card_Icc_of_le (-T) T (show -T ≤ T+1 by omega)
  simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (show 0 ≤ X^((5:ℝ)⁻¹) by linarith)]
  have hcard := (card_le_card hs).trans card_image_le
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [he]
  have hT : (T:ℝ) ≤ K*X^((5:ℝ)⁻¹) := Int.floor_le _
  linarith

theorem remaining_curve_criterion :
    ∃ Z : Set Bridge.P1ProdQ, IsClosed Z ∧ Z ≠ Set.univ ∧
    ∃ s : Finset (Curves (candidatePairs Z)),
      (∀ i ∈ s, ¬ largePolynomial i.val) ∧
      (Asymptotic ↔ ∀ i ∈ s, Sparse (curvePart i.val)) := by
  obtain ⟨Z,hz,hne,s,h⟩ := finite_curve_criterion
  refine ⟨Z,hz,hne,s.filter (fun i => ¬largePolynomial i.val),
    fun _ hi => (mem_filter.mp hi).2,?_⟩
  rw [h]
  constructor
  · exact fun h' i hi => h' i (mem_filter.mp hi).1
  intro h' i hi
  by_cases hlarge : largePolynomial i.val
  · exact sparse_large hlarge
  exact h' i (mem_filter.mpr ⟨hi,hlarge⟩)

end ConsecutiveProducts
#print axioms ConsecutiveProducts.sparse_large
#print axioms ConsecutiveProducts.remaining_curve_criterion

/-!
A quadratic inverse with integral output forces a bounded binary quadratic
form. A residue and dyadic argument counts its parameter values, uniformly
for either sign of the norm and also for nonsquarefree discriminants.
-/
namespace ConsecutiveProducts
open Polynomial Filter Finset Asymptotics
open scoped Classical

namespace Quadratic

private theorem det_bound {a b c d D K : ℤ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d)
    (hD : D ≠ 0) (hK : 0 < K) (hb' : b ≤ 2*d) (hd' : d ≤ 2*b)
    (h1 : |a^2-D*b^2| ≤ K) (h2 : |c^2-D*d^2| ≤ K) :
    |a*d-c*b| ≤ 4*K*(K+1) := by
  have aux {u v : ℤ} (hu : 0 < u) (h : |u^2-D*v^2| ≤ K) : v ≤ (K+1)*u := by
    obtain ⟨hb1,hb2⟩ := abs_le.mp h
    have hsq : v^2 ≤ u^2+K := by
      rcases lt_or_gt_of_ne hD with hn|hp
      · nlinarith [mul_le_mul_of_nonneg_right (show D ≤ -1 by omega) (sq_nonneg v)]
      · nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ D by omega) (sq_nonneg v)]
    have huv : v ≤ u+K := by
      by_contra! bad
      nlinarith [pow_lt_pow_left₀ bad (show 0 ≤ u+K by omega) (by decide : 2 ≠ 0)]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) hK.le]
  have hdet : |a*d-c*b| *(a*d+c*b) ≤ 4*K*(b*d) := by
    rw [← abs_of_nonneg (show 0 ≤ a*d+c*b by positivity), ← abs_mul,
      show (a*d-c*b)*(a*d+c*b)=(a^2-D*b^2)*d^2-(c^2-D*d^2)*b^2 by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg d),abs_of_nonneg (sq_nonneg b)]
    have hsq : d^2+b^2 ≤ 4*(b*d) := by
      linarith [mul_le_mul_of_nonneg_right hb' hb.le,mul_le_mul_of_nonneg_right hd' hd.le]
    linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg d),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg b),mul_le_mul_of_nonneg_left hsq hK.le]
  by_cases hzero : a=0 ∧ c=0
  · rw [hzero.1,hzero.2,zero_mul,zero_mul,sub_zero,abs_zero]
    positivity
  have hsum : 0 < a*d+c*b := by
    rcases eq_or_lt_of_le ha with hu|hu
    · have : 0 < c := by omega
      positivity
    · positivity
  have hprod : b*d ≤ (K+1)*(a*d+c*b) := by
    rcases eq_or_lt_of_le ha with hu|hu
    · have : 0 < c := by omega
      linarith [mul_le_mul_of_nonneg_right (aux this h2) hb.le,show 0 ≤ (K+1)*a*d by positivity]
    · linarith [mul_le_mul_of_nonneg_right (aux hu h1) hd.le,show 0 ≤ (K+1)*c*b by positivity]
  apply le_of_mul_le_mul_right _ hsum
  linarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4*K by positivity)]

def norm (D : ℤ) (u : ℚ) : ℤ := u.num^2-D*(u.den:ℤ)^2
def modulus (K : ℤ) := 4*K*(K+1)+1
def code (K : ℤ) (u : ℚ) : ℤ × ℤ × ℤ × ℕ :=
  (u.num.sign,|u.num| % modulus K,(u.den:ℤ) % modulus K,Nat.log 2 u.den)

private theorem dyadic {m n : ℕ} (_hm : 0 < m) (hn : 0 < n)
    (he : Nat.log 2 m = Nat.log 2 n) : m ≤ 2*n := by
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  rw [he,pow_succ] at hu
  have := Nat.pow_log_le_self 2 hn.ne'
  omega

theorem unique {D K : ℤ} (hD : D ≠ 0) (hK : 0 < K) {u v : ℚ}
    (hu : |norm D u| ≤ K) (hv : |norm D v| ≤ K)
    (he : code K u = code K v) : u=v := by
  unfold code at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨hs,ha,hb,hlog⟩ := he
  have hmu : 0 < (u.den:ℤ) := by exact_mod_cast u.pos
  have hmv : 0 < (v.den:ℤ) := by exact_mod_cast v.pos
  have hd := det_bound (a:=|u.num|) (c:=|v.num|) (abs_nonneg _) hmu (abs_nonneg _) hmv hD hK
    (by exact_mod_cast dyadic u.pos v.pos hlog)
    (by exact_mod_cast dyadic v.pos u.pos hlog.symm)
    (by simpa only [sq_abs,norm] using hu) (by simpa only [sq_abs,norm] using hv)
  have hdiv : modulus K ∣ |u.num| *(v.den:ℤ)-|v.num| *(u.den:ℤ) := by
    rw [show |u.num| *(v.den:ℤ)-|v.num| *(u.den:ℤ)=
      |u.num| *((v.den:ℤ)-u.den)-(|v.num| -|u.num|)*(u.den:ℤ) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hb) _)
      (dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp ha) _)
  have hdet : |u.num| *(v.den:ℤ)-|v.num| *(u.den:ℤ) = 0 := by
    by_contra bad
    have hl := Int.le_of_dvd (abs_pos.mpr bad) ((dvd_abs _ _).mpr hdiv)
    unfold modulus at hl
    omega
  have e : u.num * (v.den:ℤ) = v.num * (u.den:ℤ) := by
    have hh := congrArg (fun t => u.num.sign*t) (sub_eq_zero.mp hdet)
    rw [← mul_assoc, ← mul_assoc,Int.sign_mul_abs,hs,Int.sign_mul_abs] at hh
    exact hh
  calc
    u = (u.num:ℚ)/u.den := (Rat.num_div_den u).symm
    _ = (v.num:ℚ)/v.den := (div_eq_div_iff (by positivity) (by positivity)).mpr (by exact_mod_cast e)
    _ = v := Rat.num_div_den v

private theorem integral_values (P : Polynomial ℚ) :
    ∃ (D : ℕ), 0 < D ∧ ∀ z : ℚ,
      ∃ k : ℤ, (D:ℚ)*P.eval z*(z.den:ℚ)^P.natDegree = k := by
  obtain ⟨D, Pz, hDpos, hPz⟩ := clear_denoms P
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPz_deg : Pz.natDegree = P.natDegree := by
    have h1 : (Pz.map (Int.castRingHom ℚ)).natDegree = Pz.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective Pz
    rw [← h1, hPz, Polynomial.natDegree_C_mul hDne]
  refine ⟨D,hDpos,fun z => ?_⟩
  set m := P.natDegree
  have hqne : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
  have hz_eq : z = (z.num : ℚ) / (z.den : ℚ) := (Rat.num_div_den z).symm
  have hlhs : (Pz.map (Int.castRingHom ℚ)).eval z * (z.den : ℚ) ^ m =
      ((∑ j ∈ Finset.range (m + 1),
        Pz.coeff j * z.num ^ j * (z.den : ℤ) ^ (m - j) : ℤ) : ℚ) := by
    rw [Polynomial.eval_eq_sum_range' (n := m + 1) (by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hPz_deg]; omega)]
    rw [Finset.sum_mul, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hzj : z ^ j = (z.num : ℚ) ^ j / (z.den : ℚ) ^ j := by rw [← div_pow, ← hz_eq]
    rw [hzj]
    simp only [Polynomial.coeff_map, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast]
    have hpow : (z.den : ℚ) ^ m = (z.den : ℚ) ^ j * (z.den : ℚ) ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow]
    field_simp [hqne]
  rw [hPz,Polynomial.eval_mul,Polynomial.eval_C] at hlhs
  exact ⟨_,hlhs⟩

def inverseEq (D : ℤ) (p q : Polynomial ℚ) (z : ℚ) (n : ℕ) : Prop :=
  (z^2-D)*(p.eval z+n*q.eval z)=1

private theorem denominator_eq {D : ℤ} {p q : Polynomial ℚ} {z : ℚ} {n : ℕ}
    (he : inverseEq D p q z n) :
    (z.den:ℚ)^2 = (norm D z:ℚ)*(p.eval z+n*q.eval z) := by
  have h : (norm D z:ℚ) = (z^2-D)*(z.den:ℚ)^2 := by
    unfold norm
    push_cast
    rw [sub_mul,← mul_pow,Rat.mul_den_eq_num]
  rw [h,mul_right_comm,show (z^2-D)*(p.eval z+n*q.eval z)=1 from he,one_mul]

theorem norm_bound (D : ℤ) (p q : Polynomial ℚ) :
    ∃ K : ℤ, 0 < K ∧ ∀ z n, inverseEq D p q z n → |norm D z| ≤ K := by
  obtain ⟨A,hA,hp⟩ := integral_values p
  obtain ⟨B,hB,hq⟩ := integral_values q
  let K := (A:ℤ)*B
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,fun z n he => ?_⟩
  obtain ⟨u,hu⟩ := hp z
  obtain ⟨v,hv⟩ := hq z
  have hcop : IsCoprime (norm D z) (z.den:ℤ) := by
    apply IsCoprime.of_add_mul_right_left (z:=D*(z.den:ℤ))
    rw [show norm D z+D*(z.den:ℤ)*z.den = z.num^2 by unfold norm; ring]
    exact z.isCoprime_num_den.pow_left
  have hdiv : norm D z ∣ K*(z.den:ℤ)^(2+p.natDegree+q.natDegree) := by
    refine ⟨u*B*(z.den:ℤ)^q.natDegree + (n:ℤ)*v*A*(z.den:ℤ)^p.natDegree,?_⟩
    apply Int.cast_injective (α:=ℚ)
    unfold K
    push_cast
    rw [← hu,← hv,pow_add,pow_add,denominator_eq he]
    ring
  have hd : norm D z ∣ K := hcop.pow_right.dvd_of_dvd_mul_right hdiv
  exact Int.le_of_dvd hK ((abs_dvd _ _).mpr hd)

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

theorem parameter_bound {D K : ℤ} (hK : 0 < K) (p q : Polynomial ℚ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ℝ) (z : ℚ) (n : ℕ), 1 ≤ X → (n:ℝ) ≤ 2*X →
    |norm D z| ≤ K → inverseEq D p q z n → (z.den:ℝ) ≤ C*X := by
  let R := (K:ℚ) + |(D:ℚ)| + 1
  have hk : 0 < (K:ℚ) := by exact_mod_cast hK
  have hr : 1 ≤ R := by unfold R; linarith [abs_nonneg (D:ℚ)]
  obtain ⟨A,ha⟩ := poly_eval_bound_on_ball_Q p R hr
  obtain ⟨B,hb⟩ := poly_eval_bound_on_ball_Q q R hr
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hK
  refine ⟨(K:ℝ)*(|(A:ℝ)| + 2*|(B:ℝ)|)+1,by
    have : 0 ≤ (K:ℝ)*(|(A:ℝ)| + 2*|(B:ℝ)|) := by positivity
    linarith,?_⟩
  intro X z n hX hn hz he
  have hzb : 1 ≤ (z.den:ℚ) := by exact_mod_cast z.pos
  have hu : |(norm D z:ℚ)| ≤ K := by exact_mod_cast hz
  have hq : (norm D z:ℚ) = (z^2-D)*(z.den:ℚ)^2 := by
    unfold norm
    push_cast
    rw [sub_mul,← mul_pow,Rat.mul_den_eq_num]
  have hzR : |z| ≤ R := by
    have hj : z^2-D ≤ K := by
      by_contra! hg
      have h := (abs_le.mp hu).2
      rw [hq] at h
      exact (not_le_of_gt hg) ((le_mul_of_one_le_right (hk.trans hg).le (by nlinarith)).trans h)
    unfold R
    nlinarith [le_abs_self (D:ℚ),sq_abs z,sq_nonneg (|z| -1/2)]
  have h : (z.den:ℚ) ≤ (K:ℚ)*(|A| +n*|B|) := by
    calc
      (z.den:ℚ) ≤ (z.den:ℚ)^2 := by nlinarith
      _ = |(norm D z:ℚ)| * |p.eval z + n*q.eval z| := by
        rw [← abs_mul,← denominator_eq he,abs_of_nonneg (sq_nonneg _)]
      _ ≤ (K:ℚ)*(|A| +n*|B|) := by
        refine mul_le_mul hu ((abs_add_le _ _).trans ?_) (abs_nonneg _) hk.le
        rw [abs_mul,abs_of_nonneg (show 0 ≤ (n:ℚ) by positivity)]
        exact add_le_add ((ha z hzR).trans (le_abs_self _))
          (mul_le_mul_of_nonneg_left ((hb z hzR).trans (le_abs_self _)) (Nat.cast_nonneg _))
  have h' : (z.den:ℝ) ≤ (K:ℝ)*(|(A:ℝ)| +n*|(B:ℝ)|) := by exact_mod_cast h
  have ha' := mul_le_mul_of_nonneg_left hX (show 0 ≤ (K:ℝ)*|(A:ℝ)| by positivity)
  have hb' := mul_le_mul_of_nonneg_left hn (show 0 ≤ (K:ℝ)*|(B:ℝ)| by positivity)
  linarith

end Quadratic

/-- A quadratic reciprocal is a polynomial linear combination of 1
and an integer coordinate, possibly in another rational parameter. -/
def quadraticChart (f : Functions) : Prop :=
  ∃ (D : ℤ) (_ : D ≠ 0) (p q : Polynomial ℚ) (decode : ℚ → ℕ × ℕ),
    ∀ w ∈ rationalImage f, w.1 < w.2 → ∃ (z : ℚ) (n : ℕ), decode z = w ∧ n ≤ w.2 + 1 ∧
      Quadratic.inverseEq D p q z n

open Quadratic

private theorem count_quad (f : Functions) (h : quadraticChart f) :
    ∃ (A : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      (curvePart f X).card ≤ A * (Nat.log 2 (2*⌊C*X⌋₊+1)+1) := by
  obtain ⟨D,hD,p,q,decode,h⟩ := h
  obtain ⟨K,hK,hbound⟩ := norm_bound D p q
  obtain ⟨C,hC,hC'⟩ := parameter_bound (D:=D) hK p q
  let R := Icc (0:ℤ) (modulus K)
  let U := Icc (-1:ℤ) 1
  refine ⟨U.card * R.card * R.card,C,hC,?_⟩
  intro X hX
  let T := U ×ˢ R ×ˢ R ×ˢ range (Nat.log 2 (2*⌊C*X⌋₊+1)+1)
  have exists_z (w : ℤ × ℤ) (hw : w ∈ curvePart f X) :
      ∃ z : ℚ, (((decode z).1:ℤ),((decode z).2:ℤ)) = w ∧
        |Quadratic.norm D z| ≤ K ∧ z.den ≤ 2*⌊C*X⌋₊+1 := by
    obtain ⟨hex,him⟩ := mem_filter.mp hw
    obtain ⟨hm,hn,hy,_⟩ := mem_solutions.mp (mem_filter.mp hex).1
    obtain ⟨z,n,hd,hl,he⟩ := h _ him (by unfold coords; dsimp only; omega)
    have he1 : ((coords w).1:ℤ) = w.1 := by simp [coords,Int.toNat_of_nonneg (by omega : 0 ≤ w.1)]
    have he2 : ((coords w).2:ℤ) = w.2 := by simp [coords,Int.toNat_of_nonneg (by omega : 0 ≤ w.2)]
    have hyy : ((coords w).2:ℝ) < X := by rw [← he2] at hy; push_cast at hy; exact hy
    have nh : (n:ℝ) ≤ 2*X := by
      have h' : (n:ℝ) ≤ ((coords w).2:ℝ) + 1 := by exact_mod_cast hl
      linarith
    have hu := hbound z n he
    have hb : z.den ≤ ⌊C*X⌋₊ := Nat.le_floor (hC' X z n hX nh hu he)
    exact ⟨z,by rw [hd,he1,he2],hu,by omega⟩
  choose! z hz hn hb using exists_z
  let key (w : ℤ × ℤ) := code K (z w)
  have maps : Set.MapsTo key ↑(curvePart f X) ↑T := by
    intro w hw
    have hm : 0 < modulus K := by unfold modulus; positivity
    have rem (n : ℤ) : n % modulus K ∈ R :=
      mem_Icc.mpr ⟨Int.emod_nonneg _ hm.ne',(Int.emod_lt_of_pos n hm).le⟩
    have hs : (z w).num.sign ∈ U := by
      apply mem_Icc.mpr
      rcases lt_trichotomy (z w).num 0 with h'|h'|h'
      · rw [Int.sign_eq_neg_one_of_neg h']; decide
      · rw [h']; decide
      · rw [Int.sign_eq_one_of_pos h']; decide
    simp only [key,T,code,mem_coe,mem_product,mem_range]
    exact ⟨hs,rem _,rem _,Nat.lt_succ_of_le (Nat.log_mono_right (hb w hw))⟩
  have inj : Set.InjOn key ↑(curvePart f X) := by
    intro w hw v hv he
    have e := unique hD hK (hn w hw) (hn v hv) he
    exact (hz w hw).symm.trans (by rw [e]; exact hz v hv)
  have hh := Finset.card_le_card_of_injOn key maps inj
  simpa only [T,card_product,card_range,mul_assoc] using hh

private theorem logarithm_bound_fifth {X : ℝ} (hx : 1 ≤ X) :
    ((Nat.log 2 (2*⌊X⌋₊+1)+1:ℕ):ℝ) ≤
      (5*3^((5:ℝ)⁻¹)/Real.log 2+1)*X^((5:ℝ)⁻¹) := by
  let j := Nat.log 2 (2*⌊X⌋₊+1)
  have hx₀ : 0 ≤ X := by linarith
  have he : (2:ℝ)^j ≤ 2*(⌊X⌋₊:ℝ)+1 := by
    exact_mod_cast (Nat.pow_log_le_self 2 (show 2*⌊X⌋₊+1 ≠ 0 by omega))
  have hp := Real.log_le_log (by positivity : 0 < (2:ℝ)^j)
    (show (2:ℝ)^j ≤ 3*X by linarith [Nat.floor_le hx₀])
  rw [Real.log_pow] at hp
  have hb := Real.log_le_rpow_div (show 0 ≤ 3*X by positivity) (show 0 < (5:ℝ)⁻¹ by norm_num)
  rw [Real.mul_rpow (by norm_num) hx₀,div_inv_eq_mul] at hb
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (j:ℝ) ≤ (5*3^((5:ℝ)⁻¹)/Real.log 2)*X^((5:ℝ)⁻¹) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hl).mpr
    linarith
  change ((j+1:ℕ):ℝ) ≤ _
  push_cast
  linarith [Real.one_le_rpow hx (show 0 ≤ (5:ℝ)⁻¹ by norm_num)]

theorem sparse_quadratic {f : Functions} (hf : quadraticChart f) : Sparse (curvePart f) := by
  obtain ⟨A,C,hC,h⟩ := count_quad f hf
  let B := 5*3^((5:ℝ)⁻¹)/Real.log 2+1
  apply IsBigO.of_bound (A*B*C^((5:ℝ)⁻¹))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  have hc : 0 ≤ C := by linarith
  have hx : 0 ≤ X := by linarith
  have he := logarithm_bound_fifth (show 1 ≤ C*X from one_le_mul_of_one_le_of_one_le hC hX)
  rw [Real.mul_rpow hc hx] at he
  simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (show 0 ≤ X^((5:ℝ)⁻¹) by positivity)]
  have hcard : ((curvePart f X).card:ℝ) ≤
      (A:ℝ)*((Nat.log 2 (2*⌊C*X⌋₊+1)+1:ℕ):ℝ) := by exact_mod_cast h X hX
  apply hcard.trans
  simpa only [B,mul_assoc] using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg A)

/-- A squarefree quadratic factor after a rational affine substitution.
The integer discriminant parameter can have either sign. -/
def quadraticFactor (r : RatFunc ℚ) : Prop :=
  ∃ (a b : ℚ) (D : ℤ), a ≠ 0 ∧ D ≠ 0 ∧
    (C a * X + C b)^2 - C (D:ℚ) ∣ r.denom

open Erdos931.Arithmetic

private theorem quadratic_coordinate {f : Functions} {g : RatFunc ℚ}
    (hcoord : g = f.1 ∨ g = f.2) (hf : quadraticFactor g) :
    quadraticChart f := by
  obtain ⟨a,b,D,ha,hD,r,hr⟩ := hf
  obtain ⟨u,v,h⟩ := g.isCoprime_num_denom
  let L : Polynomial ℚ := (X-C b)*C a⁻¹
  let decode (t : ℚ) : ℕ × ℕ :=
    (⌊ratFuncEvalQ f.1 (L.eval t)⌋₊-1,⌊ratFuncEvalQ f.2 (L.eval t)⌋₊-1)
  refine ⟨D,hD,(v*r).comp L,(u*r).comp L,decode,?_⟩
  rintro w ⟨z,hx₀,hy,hx,he⟩ hw
  let t := a*z+b
  have hL : L.eval t = z := by
    simp only [L,t,eval_mul,eval_sub,eval_X,eval_C,add_sub_cancel_right]
    field_simp
  have hval : ∃ n : ℕ, n ≤ w.2 + 1 ∧ g.num.eval z = (n:ℚ)*g.denom.eval z := by
    rcases hcoord with rfl|rfl
    · exact ⟨w.1+2-1,by omega,(div_eq_iff hx₀).mp hx⟩
    exact ⟨w.2+2-1,by omega,(div_eq_iff hy).mp he⟩
  obtain ⟨n,hsmall,hn⟩ := hval
  refine ⟨t,n,?_,hsmall,?_⟩
  · simp only [decode,hL,hx,he,Nat.floor_natCast]
    exact Prod.ext (by dsimp) (by dsimp)
  have hh := congrArg (fun s : Polynomial ℚ => s.eval z) h
  change (u*g.num+v*g.denom).eval z = (1:Polynomial ℚ).eval z at hh
  rw [eval_add,eval_mul,eval_mul,eval_one,hn,hr,eval_mul,eval_sub,eval_pow,
      eval_add,eval_mul,eval_C,eval_X,eval_C,eval_C] at hh
  unfold inverseEq
  rw [eval_comp,eval_comp,hL,eval_mul,eval_mul]
  unfold t
  linear_combination hh

theorem quadratic_of_factor {f : Functions} (hf : quadraticFactor f.2) :
    quadraticChart f := quadratic_coordinate (Or.inr rfl) hf

theorem quadratic_of_first_factor {f : Functions} (hf : quadraticFactor f.1) :
    quadraticChart f := quadratic_coordinate (Or.inl rfl) hf

theorem reduced_criterion :
    ∃ Z : Set Bridge.P1ProdQ, IsClosed Z ∧ Z ≠ Set.univ ∧
    ∃ s : Finset (Curves (candidatePairs Z)),
      (∀ i ∈ s, ¬ largePolynomial i.val ∧ ¬ quadraticChart i.val) ∧
      (Asymptotic ↔ ∀ i ∈ s, Sparse (curvePart i.val)) := by
  obtain ⟨Z,hz,hne,s,hl,h⟩ := remaining_curve_criterion
  refine ⟨Z,hz,hne,s.filter (fun i => ¬quadraticChart i.val),
    fun i hi => ⟨hl i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩,?_⟩
  rw [h]
  constructor
  · exact fun h' i hi => h' i (mem_filter.mp hi).1
  intro h' i hi
  by_cases hq : quadraticChart i.val
  · exact sparse_quadratic hq
  exact h' i (mem_filter.mpr ⟨hi,hq⟩)

end ConsecutiveProducts
#print axioms ConsecutiveProducts.sparse_quadratic
#print axioms ConsecutiveProducts.quadratic_of_factor
#print axioms ConsecutiveProducts.reduced_criterion
namespace ConsecutiveProducts
open Erdos931.Arithmetic Polynomial
open scoped Classical

private theorem factor_of_quadratic {r : RatFunc ℚ} {p : Polynomial ℚ}
    (h : p ∣ r.denom) (hd : p.natDegree = 2) (hs : Squarefree p) :
    quadraticFactor r := by
  let A := p.coeff 2
  let B := p.coeff 1
  let E := p.coeff 0
  have hA : A ≠ 0 := by
    unfold A
    rw [← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hs.ne_zero
  have hp : p = C A * X^2 + C B * X + C E := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow,hd]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,A,B,E]
    ring
  let δ := B^2-4*A*E
  let m := (δ.den:ℚ)
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr δ.den_nz
  let D : ℤ := δ.num*δ.den
  have hD : (D:ℚ) = (B^2-4*A*E)*m^2 := by
    change ((δ.num*(δ.den:ℤ):ℤ):ℚ) = δ*(δ.den:ℚ)^2
    push_cast
    rw [sq,← mul_assoc,Rat.mul_den_eq_num]
  let a := 2*A*m
  let b := B*m
  have ha : a ≠ 0 := by unfold a; exact mul_ne_zero (mul_ne_zero (by norm_num) hA) hm
  have hfac : (C a * X + C b)^2 - C (D:ℚ) ∣ p := by
    have hu : (4*A*m^2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hA) (pow_ne_zero _ hm)
    have he : (C a * X + C b)^2 - C (D:ℚ) = C (4*A*m^2)*p := by
      rw [hD,hp]
      simp only [a,b,map_mul,map_pow,map_sub,map_ofNat]
      ring
    refine ⟨C (4*A*m^2)⁻¹,?_⟩
    rw [he,mul_right_comm,← map_mul,mul_inv_cancel₀ hu,map_one,one_mul]
  have hn : D ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero,map_zero,sub_zero,sq] at hfac
    have hunit := hs _ hfac
    have hd0 := natDegree_eq_of_degree_eq_some (degree_eq_zero_of_isUnit hunit)
    rw [natDegree_linear ha] at hd0
    contradiction
  exact ⟨a,b,D,ha,hn,hfac.trans h⟩

theorem factor_of_two_finite_poles {r : RatFunc ℚ} (hr : (finitePoles r).card = 2) :
    quadraticFactor r := by
  obtain ⟨p,k,hp,hdiv,hpow⟩ := exists_squarefree_dvd_pow_of_ne_zero r.denom_ne_zero
  let φ := algebraMap ℚ ℂ
  have hp0 : p.map φ ≠ 0 := by
    intro h
    exact hp.ne_zero (Polynomial.map_injective φ φ.injective (by simpa using h))
  have hr0 : r.denom.map φ ≠ 0 := by
    intro h
    exact r.denom_ne_zero (Polynomial.map_injective φ φ.injective (by simpa using h))
  have he : (p.map φ).roots.toFinset = finitePoles r := by
    ext x
    change x ∈ (p.map φ).roots.toFinset ↔ x ∈ (r.denom.map φ).roots.toFinset
    rw [Multiset.mem_toFinset,Multiset.mem_toFinset,mem_roots hp0,mem_roots hr0]
    unfold IsRoot
    constructor
    · intro hx
      obtain ⟨s,h⟩ := hdiv
      rw [h,Polynomial.map_mul,eval_mul,hx,zero_mul]
    intro hx
    obtain ⟨s,h⟩ := hpow
    have he : ((p.map φ).eval x)^k = 0 := by
      rw [← eval_pow,← Polynomial.map_pow,h,Polynomial.map_mul,eval_mul,hx,zero_mul]
    exact eq_zero_of_pow_eq_zero he
  have hsep : p.Separable := PerfectField.separable_iff_squarefree.mpr hp
  apply factor_of_quadratic hdiv _ hp
  rw [← hr,← he,Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
      ← (IsAlgClosed.splits (p.map φ)).natDegree_eq_card_roots,natDegree_map]

theorem sparse_two_finite_poles {f : Functions} (hr : (finitePoles f.2).card = 2) :
    Sparse (curvePart f) := sparse_quadratic (quadratic_of_factor (factor_of_two_finite_poles hr))

end ConsecutiveProducts
#print axioms ConsecutiveProducts.sparse_two_finite_poles
