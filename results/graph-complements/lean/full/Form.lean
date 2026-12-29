import Basic

open Finset Matrix
namespace CDV
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
set_option linter.unusedSectionVars false

lemma reflect (hs : M.IsSymm) (x y : V → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose,hs.eq,dotProduct_comm]

lemma face (hs : M.IsSymm) (hi : index M) {x y : V → ℝ}
    (hx : x ⬝ᵥ (M *ᵥ x) < 0) (hy : y ⬝ᵥ (M *ᵥ y) < 0) :
    x ⬝ᵥ (M *ᵥ y) ≠ 0 := by
  obtain ⟨d,hd⟩ := hi
  intro hz
  have hdx : d ⬝ᵥ x ≠ 0 := fun h => (not_le.mpr hx) (hd x h)
  have hdy : d ⬝ᵥ y ≠ 0 := fun h => (not_le.mpr hy) (hd y h)
  have hr := hd ((d ⬝ᵥ y) • x - (d ⬝ᵥ x) • y)
    (by rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  have hz' := (reflect hs y x).trans hz
  simp only [mulVec_sub,mulVec_smul,dotProduct_sub,sub_dotProduct,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,hz,hz',mul_zero,sub_zero,zero_sub] at hr
  nlinarith only [hr, mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hdx) hy,
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hdy) hx]

lemma lower_abs (hs : sign M) (x : V → ℝ) :
    (fun i => |x i|) ⬝ᵥ (M *ᵥ (fun i => |x i|)) ≤ x ⬝ᵥ (M *ᵥ x) := by
  simp only [mulVec,dotProduct,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · subst j
    rw [mul_left_comm,mul_left_comm (x i),←sq,←sq,sq_abs]
  · rw [mul_left_comm,mul_left_comm (x i),←abs_mul]
    exact mul_le_mul_of_nonpos_left (le_abs_self _) (hs.2 i j h)

lemma strong (hs : sign M) {x : V → ℝ} {i j : V} (hxi : x i ≠ 0) (hxj : x j = 0)
    (he : M j i < 0)
    (hn : ∀ y : V → ℝ, (∀ a, x a = 0 → a ≠ j → y a = 0) → 0 ≤ y ⬝ᵥ (M *ᵥ y)) :
    0 < x ⬝ᵥ (M *ᵥ x) := by
  by_contra! h
  let v := fun a => |x a|
  have hq : v ⬝ᵥ (M *ᵥ v) ≤ 0 := (lower_abs hs x).trans h
  let w : V → ℝ := Pi.single j 1
  have he' : w ⬝ᵥ (M *ᵥ v) < 0 := by
    rw [show w = Pi.single j 1 from rfl,single_dotProduct,one_mul,mulVec,dotProduct]
    refine sum_neg' (fun a _ => ?_) ⟨i,mem_univ _,mul_neg_of_neg_of_pos he (abs_pos.mpr hxi)⟩
    by_cases hj : j = a
    · subst a; simp [v,hxj]
    exact mul_nonpos_of_nonpos_of_nonneg (hs.2 j a hj) (abs_nonneg _)
  let t := (|w ⬝ᵥ (M *ᵥ w)|+1) / (-(w ⬝ᵥ (M *ᵥ v)))
  have ht : t * (w ⬝ᵥ (M *ᵥ v)) = -(|w ⬝ᵥ (M *ᵥ w)|+1) := by
    unfold t
    rw [div_neg,neg_mul,div_mul_cancel₀ _ he'.ne]
  have hy := hn (t • v + w) (by
    intro a ha hne
    simp [v,w,Pi.single_eq_of_ne hne,ha])
  simp only [mulVec_add,mulVec_smul,dotProduct_add,add_dotProduct,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,reflect hs.1 v w] at hy
  nlinarith only [hy,ht,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hq,
    le_abs_self (w ⬝ᵥ (M *ᵥ w)),abs_nonneg (w ⬝ᵥ (M *ᵥ w))]

end CDV
