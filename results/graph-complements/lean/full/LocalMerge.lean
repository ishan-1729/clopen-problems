import Oscillation

/-! On a selected union solve one Dirichlet problem. The positive solution,
scaled to unit energy, normalizes every row and controls the oscillation
on the new group. Only diagonal changes of variables are required. -/

namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    {r : V → V} {b K : ℕ} {ε η : ℝ}

theorem local_merge (hs : sign M) (hp : ∀ S : Finset V, S.card ≤ K*b → PDOn M S)
    (hn : Normal M r b ε) (hε : 0 < ε) (hη : 0 < η) (hle : ε ≤ η) (hu : η ≤ 1)
    (T : Finset V)
    (hf : T ⊆ roots r ∧ 2 ≤ T.card ∧ T.card ≤ K ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ linked T (groupB M r) t ∧
      ∃ a ∈ T, ∃ x : V → ℝ, x a = 1 ∧ (∀ i, i ∉ T → x i = 0) ∧
        energy (groupB M r) x ≤ goal K η t) :
    ∃ a ∈ T, ∃ w : V → ℝ, (∀ i ∈ block r T, 0 < w i) ∧
      (∀ i ∈ block r T, (∑ j ∈ block r T, scaled M w i j) = if i=a then 1 else 0) ∧
      (∀ (x : V → ℝ) i, i ∈ block r T →
        (x i - x a)^2 ≤ η^2 * lap (scaled M w) (block r T) x) := by
  obtain ⟨hT,_,hk,t,ht,ht1,hl,a,ha,x,hxa,hxs,hx⟩ := hf
  have hpd : PDOn M (block r T) := by
    apply hp
    have he : block r T = T.biUnion (fiber r) := by ext i; simp
    rw [he]
    exact (card_biUnion_le_card_mul _ _ b (fun i _ => hn.cap i)).trans
      (Nat.mul_le_mul_right _ hk)
  have ha' := hn.fix (hT ha)
  obtain ⟨w,hw⟩ := Potential.exists hpd (a := a) (by simpa only [mem_block,ha'] using ha)
  let q₀ := M.mulVec w a
  have hpos : 0 < q₀ := hw.pos hpd
  have hbound : q₀ ≤ goal K η t := by
    rw [←group_quad hn x (fun i hi => hxs i (fun h => hi (hT h)))] at hx
    exact (hw.minimum hpd hs (x ∘ r)
      (fun i hi => hxs (r i) (fun h => hi (mem_block.mpr h)))
      (by simp [ha',hxa])).trans hx
  let s (i : V) := w i / Real.sqrt q₀
  have hmin (i : V) (hi : i ∈ block r T) : t^K ≤ w i :=
    hw.lower hpd hs hn hT ha hk ht ht1 hl i hi
  have hfactor (i : V) (hi : i ∈ block r T) (j : V) (hj : j ∈ block r T) :
      1 ≤ (t * (η / (3*K+1))^2) * (s i * s j) := by
    unfold s
    rw [div_mul_div_comm,←sq,Real.sq_sqrt hpos.le,←mul_div_assoc,
      le_div_iff₀ hpos,one_mul]
    refine hbound.trans ?_
    unfold goal
    rw [mul_assoc,mul_comm, sq (t^K)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hmin i hi) (hmin j hj) (by positivity) (hw.nn hpd hs i)) (by positivity)
  refine ⟨a,ha,s,fun i hi => div_pos (lt_of_lt_of_le (by positivity) (hmin i hi))
    (Real.sqrt_pos.mpr hpos),?_,
    scaled_osc hs hn hT ht ht1 (by nlinarith) ha hl hk s η hη hfactor⟩
  intro i hi
  have he : (∑ j ∈ block r T, scaled M s i j) = w i * M.mulVec w i / q₀ := by
    have hm : M.mulVec w i = ∑ j ∈ block r T, M i j * w j :=
      (sum_subset (subset_univ _) (fun j _ hj => by rw [hw.supp j hj,mul_zero])).symm
    rw [hm,mul_sum,sum_div]
    refine sum_congr rfl fun j _ => ?_
    change (w i / Real.sqrt q₀) * M i j * (w j / Real.sqrt q₀) = _
    rw [div_mul_eq_mul_div,div_mul_div_comm,←sq,Real.sq_sqrt hpos.le,mul_assoc]
  rw [he]
  split
  · rename_i e
    subst i
    rw [hw.anchor,one_mul]
    exact div_self hpos.ne'
  · rename_i e
    rw [hw.zero _ hi e,mul_zero,zero_div]

end CDV
