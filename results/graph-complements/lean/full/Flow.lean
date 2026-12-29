import Group
open Finset Matrix
namespace CDV
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
  {r : V → V} {a i j : V} {b : ℕ} {ε : ℝ}
set_option linter.unusedSectionVars false

noncomputable def flux (M : Matrix V V ℝ) (r : V → V) (a i j : V) :=
  if r j = a then 0 else -M i j

theorem flux_nonneg (hs : sign M) (hi : i ∈ fiber r a) (j : V) : 0 ≤ flux M r a i j := by
  unfold flux
  split
  · exact le_rfl
  rename_i he
  exact neg_nonneg.mpr (hs.2 _ _ (by rintro rfl; exact he (mem_fiber.mp hi)))

theorem balance_i (M : Matrix V V ℝ) (r : V → V) (a i : V) (x : V → ℝ) :
    (∑ j ∈ fiber r a, M i j * x j) =
    M.mulVec x i + ∑ j, flux M r a i j * x j := by
  simp only [fiber,sum_filter,mulVec,dotProduct,←sum_add_distrib,flux]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

theorem balance (hs : sign M) (hn : Normal M r b ε) (ha : a ∈ roots r) (x : V → ℝ) :
    x a = (∑ i ∈ fiber r a, M.mulVec x i) +
       ∑ i ∈ fiber r a, ∑ j, flux M r a i j * x j := by
  rw [←sum_add_distrib]
  simp_rw [←balance_i]
  rw [sum_comm, sum_eq_single_of_mem a (show a ∈ fiber r a by simp [hn.fix ha])]
  · simp_rw [←sum_mul]
    have hr := hn.rows a
    simp only [hn.fix ha,↓reduceIte] at hr
    rw [show (∑ i ∈ fiber r a, M i a) = 1 from
      (sum_congr rfl fun i _ => hs.1.apply a i).trans hr,one_mul]
  · intro j hj hne
    rw [←sum_mul]
    have hr := hn.rows j
    simp only [mem_fiber.mp hj,hne,↓reduceIte] at hr
    rw [show (∑ i ∈ fiber r a, M i j) = 0 from
      (sum_congr rfl fun i _ => hs.1.apply j i).trans hr,zero_mul]

theorem flux_group (M : Matrix V V ℝ) (r : V → V) (a : V) (x : V → ℝ) :
    (∑ i ∈ fiber r a, ∑ j, flux M r a i j * x (r j)) =
       ∑ k, groupB M r a k * x k := by
  rw [sum_comm,←sum_fiberwise univ r (fun j => ∑ i ∈ fiber r a, flux M r a i j * x (r j))]
  refine sum_congr rfl fun k _ => ?_
  change ∑ j ∈ fiber r k, ∑ i ∈ fiber r a, flux M r a i j * x (r j) = _
  rw [sum_comm]
  by_cases he : a = k
  · subst k
    rw [groupB_diag,zero_mul]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun j hj => by simp [flux,mem_fiber.mp hj]
  simp only [groupB,he,↓reduceIte,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun j hj => by
    simp [flux,mem_fiber.mp hj,Ne.symm he]

theorem flux_total (M : Matrix V V ℝ) (r : V → V) (a : V) :
    (∑ i ∈ fiber r a, ∑ j, flux M r a i j) = row (groupB M r) a := by
  simpa only [mul_one,row] using flux_group M r a (fun _ => 1)

theorem lap_expand (hs : sign M) (S : Finset V) (x : V → ℝ) :
    lap M S x = 2 * (∑ i ∈ S, x i * (∑ j ∈ S, M i j * x j)) -
       2 * (∑ i ∈ S, x i ^ 2 * (∑ j ∈ S, M i j)) := by
  have swap : (∑ i ∈ S, ∑ j ∈ S, x j ^ 2 * M i j) =
      ∑ i ∈ S, ∑ j ∈ S, x i ^ 2 * M i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg _ (hs.1.apply i j)
  have he : lap M S x = (∑ i ∈ S, ∑ j ∈ S,
      (2 * (x i * (M i j * x j)) - x i ^ 2 * M i j - x j ^ 2 * M i j)) := by
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he]
  simp only [sum_sub_distrib,mul_sum,swap]
  simp only [←mul_sum]
  ring

end CDV
