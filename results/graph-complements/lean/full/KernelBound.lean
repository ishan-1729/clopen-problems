import Flow
open Finset Matrix
namespace CDV
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
  {r : V → V} {a i j : V} {b : ℕ} {ε : ℝ}
set_option linter.unusedSectionVars false

theorem approximate (hs : sign M) (hn : Normal M r b ε) (hε : 0 < ε)
    (D : ℝ) (hD : 1 ≤ D) (U : Finset V) (hu : U ⊆ roots r)
    (hr : ∀ i ∈ U, row (groupB M r) i ≤ D) (x : V → ℝ)
    (hx : x ∈ LinearMap.ker M.mulVecLin) (hxs : ∀ i, r i ∉ U → x i = 0)
    (hl : (∑ i, x i ^ 2) = 1) :
    (∀ i ∈ U, |x i| ≤ (∑ j, groupB M r i j * |x j|) + ε*D*(2*D)) ∧
    (∀ i, |x i - x (r i)| ≤ ε*(2*D)) := by
  have h0 : M.mulVec x = 0 := hx
  have hd : 0 < D := by linarith
  have hb (j : V) : |x j| ≤ 1 := by
    have hy := (single_le_sum (s := univ) (f := fun k => x k^2)
      (fun k _ => sq_nonneg _) (mem_univ j)).trans_eq hl
    nlinarith [sq_abs (x j)]
  have he (i : V) : |x i - x (r i)| ≤ ε*(2*D) := by
    by_cases hi : r i ∈ U
    · have hq : (∑ k ∈ fiber r (r i), x k * (∑ j ∈ fiber r (r i), M k j * x j)) ≤ D := by
        refine le_trans ?_ ((flux_total M r (r i)).le.trans (hr _ hi))
        apply sum_le_sum
        intro k hk
        rw [balance_i,h0,Pi.zero_apply,zero_add,mul_sum]
        refine sum_le_sum fun j _ => ?_
        have hc : x k * x j ≤ 1 :=
          (le_abs_self _).trans ((abs_mul _ _).le.trans
            ((mul_le_mul (hb k) (hb j) (abs_nonneg _) zero_le_one).trans (by norm_num)))
        nlinarith [mul_le_mul_of_nonneg_left hc (flux_nonneg hs hk j)]
      have hz : 0 ≤ ∑ k ∈ fiber r (r i), x k^2 * (∑ j ∈ fiber r (r i), M k j) := by
        refine sum_nonneg fun k hk => mul_nonneg (sq_nonneg _) ?_
        have hy := hn.rows k
        rw [mem_fiber.mp hk] at hy
        rw [hy]
        split <;> simp
      have hle : lap M (fiber r (r i)) x ≤ (2*D)^2 := by
        rw [lap_expand hs]
        nlinarith
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by
        rw [sq_abs,mul_pow]
        exact (hn.osc x i).trans (mul_le_mul_of_nonneg_left hle (sq_nonneg _)))
    · rw [hxs _ hi,hxs _ (by rwa [hn.idemp]),sub_self,abs_zero]
      positivity
  refine ⟨?_,he⟩
  intro i hi
  have hi' := balance hs hn (hu hi) x
  simp only [h0,Pi.zero_apply,sum_const_zero,zero_add] at hi'
  rw [hi',←flux_group M r i (fun j => |x j|)]
  have hcost : (∑ k ∈ fiber r i, ∑ j, flux M r i k j * (ε*(2*D))) ≤ ε*D*(2*D) := by
    simp only [←sum_mul,flux_total]
    linarith [mul_le_mul_of_nonneg_right (hr i hi) (by positivity : 0 ≤ ε*(2*D))]
  refine le_trans ?_ (add_le_add_right hcost _)
  rw [←sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k hk => ?_)
  rw [←sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_of_nonneg (flux_nonneg hs hk j),←mul_add]
  exact mul_le_mul_of_nonneg_left (by
    linarith [he j, abs_sub_abs_le_abs_sub (x j) (x (r j))]) (flux_nonneg hs hk j)

end CDV
