import Dirichlet
import Flow
import Ball
namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    {r : V → V} {b K : ℕ} {ε t : ℝ} {T : Finset V} {a : V} {w : V → ℝ}
set_option linter.unusedSectionVars false

theorem fiber_sub {i : V} (hi : i ∈ T) : fiber r i ⊆ block r T := by
  intro j hj
  rw [mem_block,mem_fiber.mp hj]
  exact hi

theorem Potential.group_min (hw : Potential M (block r T) a w)
    (hp : PDOn M (block r T)) (hs : sign M) (hn : Normal M r b ε)
    {i : V} (hi : i ∈ T) {j : V} (hj : j ∈ fiber r i) : w i ≤ w j := by
  have ha := fiber_sub (r := r) hi
  have hz (k : V) (hk : k ∈ fiber r i) (hlt : w k - w i < 0) :
      0 ≤ ∑ l ∈ fiber r i, M k l * (w l - w i) := by
    have hne : k ≠ i := by rintro rfl; linarith
    have hr := hn.rows k
    simp only [mem_fiber.mp hk,hne,↓reduceIte] at hr
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hr,zero_mul,sub_zero]
    exact inside_ge hs hw hp ha k hk (fun l _ => hw.nn hp hs l)
  exact sub_nonneg.mp (minimum_principle hs (hp.mono ha) (fun k => w k - w i) hz j hj)

theorem Potential.step (hw : Potential M (block r T) a w)
    (hp : PDOn M (block r T)) (hs : sign M) (hn : Normal M r b ε)
    (ht : T ⊆ roots r) {i j : V} (hi : i ∈ T) (hj : j ∈ T) :
    groupB M r i j * w j ≤ w i := by
  rw [balance hs hn (ht hi) w]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg fun k hk => hw.nonneg hp k (fiber_sub hi hk)
  by_cases he : i = j
  · subst j
    rw [groupB_diag,zero_mul]
    exact sum_nonneg fun _ hk => sum_nonneg fun l _ =>
      mul_nonneg (flux_nonneg hs hk _) (hw.nn hp hs l)
  simp only [groupB,he,↓reduceIte,sum_mul]
  refine sum_le_sum fun k hk => le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ (fiber r j)) (fun l _ _ =>
      mul_nonneg (flux_nonneg hs hk _) (hw.nn hp hs l)))
  refine sum_le_sum fun l hl => ?_
  have he' : flux M r i k l = -M k l := by simp [flux,mem_fiber.mp hl,Ne.symm he]
  rw [←he']
  exact mul_le_mul_of_nonneg_left (hw.group_min hp hs hn hj hl) (flux_nonneg hs hk _)

theorem Potential.lower (hw : Potential M (block r T) a w) (hp : PDOn M (block r T))
    (hs : sign M) (hn : Normal M r b ε) (ht : T ⊆ roots r) (ha : a ∈ T)
    (hk : T.card ≤ K) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hl : linked T (groupB M r) t) (i : V) (hi : i ∈ block r T) :
    t^K ≤ w i := by
  have aux (k : ℕ) (j : V) (hj : j ∈ ball T (groupB M r) t a k) : t^k ≤ w j := by
    induction k generalizing j with
    | zero =>
      rw [ball,mem_singleton] at hj
      rw [hj,pow_zero,hw.anchor]
    | succ k ih =>
      rcases ball_succ.mp hj with hj | ⟨hj,z,hz,he⟩
      · exact (pow_le_pow_of_le_one ht0.le ht1 (Nat.le_succ _)).trans (ih _ hj)
      rw [pow_succ']
      exact (mul_le_mul he (ih _ hz) (by positivity) (groupB_nonneg hs _ _ _)).trans
        ((groupB_symm hs r z j ▸ hw.step hp hs hn ht hj (ball_subset ha hz) :
          groupB M r z j * w z ≤ w j))
  have h := mem_block.mp hi
  exact (aux K _ (ball_mono hk (hl _ ha _ h))).trans
    (hw.group_min hp hs hn h (by simp))

end CDV
