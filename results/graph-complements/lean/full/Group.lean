import Basic
namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} {r : V → V}
  {b : ℕ} {ε : ℝ}
set_option linter.unusedSectionVars false

@[simp] theorem mem_fiber {i a : V} : i ∈ fiber r a ↔ r i = a := by simp [fiber]
@[simp] theorem mem_block {i : V} {T : Finset V} : i ∈ block r T ↔ r i ∈ T := by simp [block]
@[simp] theorem root_mem (r : V → V) (i : V) : r i ∈ roots r := mem_image_of_mem _ (mem_univ _)
theorem Normal.fix (hn : Normal M r b ε) {a : V} (ha : a ∈ roots r) : r a = a := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact hn.idemp i

theorem sum_block (r : V → V) (T : Finset V) (f : V → ℝ) :
    ∑ i ∈ block r T, f i = ∑ a ∈ T, ∑ i ∈ fiber r a, f i := by
  rw [← sum_fiberwise_of_maps_to (s := block r T) (t := T) (g := r)
    (fun _ hi => mem_block.mp hi) f]
  refine sum_congr rfl fun a ha => sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [mem_filter,mem_block,mem_fiber]
  exact ⟨And.right,fun h => ⟨h.symm ▸ ha,h⟩⟩

theorem groupB_nonneg (hs : sign M) (r : V → V) (i j : V) : 0 ≤ groupB M r i j := by
  unfold groupB
  split
  · exact le_rfl
  rename_i hij
  exact sum_nonneg fun k hk => sum_nonneg fun l hl => neg_nonneg.mpr
    (hs.2 _ _ fun e => hij ((mem_fiber.mp hk).symm.trans ((congrArg r e).trans (mem_fiber.mp hl))))

theorem groupB_symm (hs : sign M) (r : V → V) (i j : V) :
    groupB M r i j = groupB M r j i := by
  by_cases h : i = j
  · rw [h]
  simp only [groupB,h,Ne.symm h,↓reduceIte]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => congrArg Neg.neg (hs.1.apply k l)

@[simp] theorem groupB_diag (M : Matrix V V ℝ) (r : V → V) (i : V) :
    groupB M r i i = 0 := by simp [groupB]

theorem groupB_zero (M : Matrix V V ℝ) {i : V} (hi : i ∉ roots r) (j : V) :
    groupB M r i j = 0 := by
  have he : fiber r i = ∅ := eq_empty_of_forall_notMem fun k hk =>
    hi (mem_fiber.mp hk ▸ root_mem r k)
  simp [groupB,he]

theorem group_diag_sum (hn : Normal M r b ε) {a : V} (ha : a ∈ roots r) :
    (∑ i ∈ fiber r a, ∑ j ∈ fiber r a, M i j) = 1 := by
  have h (i : V) (hi : i ∈ fiber r a) :
      (∑ j ∈ fiber r a, M i j) = if i = a then 1 else 0 := by
    simpa only [mem_fiber.mp hi] using hn.rows i
  rw [sum_congr rfl h]
  simp [hn.fix ha]

theorem group_quad (hn : Normal M r b ε) (x : V → ℝ) (hx : ∀ i, i ∉ roots r → x i = 0) :
    dotProduct (x ∘ r) (M.mulVec (x ∘ r)) = energy (groupB M r) x := by
  have h (a i : V) (hi : i ∈ fiber r a) :
      x (r i) * (M.mulVec (x ∘ r)) i =
      ∑ j, ∑ l ∈ fiber r j, (M i l * x a * x j) := by
    simp only [mulVec,dotProduct,Function.comp_apply,mem_fiber.mp hi,mul_sum]
    rw [← sum_fiberwise univ r (fun l => x a * (M i l * x (r l)))]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l hl => ?_
    rw [mem_fiber.mp hl]
    ring
  change ∑ i, x (r i) * (M.mulVec (x ∘ r)) i = _
  rw [← sum_fiberwise univ r (fun i => x (r i) * (M.mulVec (x ∘ r)) i),energy,←sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  change ∑ i ∈ fiber r a, x (r i) * (M.mulVec (x ∘ r)) i = _
  rw [sum_congr rfl (h a),sum_comm,←sum_erase_add _ _ (mem_univ a)]
  simp only [←sum_mul]
  rw [add_comm]
  have hd : (∑ i ∈ fiber r a, ∑ l ∈ fiber r a, M i l) * x a * x a = x a^2 := by
    by_cases ha : a ∈ roots r
    · rw [group_diag_sum hn ha,one_mul,sq]
    · simp [hx a ha]
  rw [hd,←sum_erase_add _ (fun j => groupB M r a j * x a * x j) (mem_univ a)]
  simp only [groupB_diag,zero_mul,add_zero,sub_eq_add_neg,←sum_neg_distrib]
  refine congrArg (x a ^ 2 + ·) (sum_congr rfl fun j hj => ?_)
  simp [groupB,(mem_erase.mp hj).1.symm,sum_neg_distrib]


theorem group_mass {m : ℕ} (p : V → Fin m) (hs : sign M)
    (hp : localPD M p (2*b)) (hn : Normal M r b ε) :
    (∑ i, row (groupB M r) i) ≤ (2:ℝ)^(2*m) * Fintype.card V := by
  classical
  let color (a : V) := (fiber r a).image p
  let cls (s : Finset (Fin m)) := univ.filter (fun i => color i = s)
  have hpair (s t : Finset (Fin m)) :
      (∑ i ∈ cls s, ∑ j ∈ cls t, groupB M r i j) ≤ Fintype.card V := by
    let x (i : V) : ℝ := if i ∈ roots r ∧ (color i = s ∨ color i = t) then 1 else 0
    have he : 0 ≤ energy (groupB M r) x := by
      rw [←group_quad hn x (by intro i hi; simp [x,hi])]
      let S := (if s.card ≤ b then s else ∅) ∪ (if t.card ≤ b then t else ∅)
      have hS : S.card ≤ 2*b := by
        refine (card_union_le _ _).trans ?_
        split_ifs <;> (try simp only [card_empty]) <;> omega
      by_cases hx : x ∘ r = 0
      · simp [hx]
      exact (hp S hS _ (by
        intro i hi
        have hc : (color (r i)).card ≤ b := card_image_le.trans (hn.cap _)
        have hm : p i ∈ color (r i) := mem_image_of_mem _ (by simp)
        change x (r i) = 0
        unfold x
        split
        · rename_i h
          exfalso
          apply hi
          rcases h.2 with hs' | ht'
          · rw [hs'] at hc hm
            exact mem_union_left _ (by simpa [hc] using hm)
          · rw [ht'] at hc hm
            exact mem_union_right _ (by simpa [hc] using hm)
        · rfl) hx).le
    have hpos (i j : V) : 0 ≤ groupB M r i j * x i * x j := by
      have := groupB_nonneg hs r i j
      unfold x
      split_ifs <;> simp [*]
    have hu : (∑ i, x i^2) ≤ Fintype.card V :=
      calc
        _ ≤ ∑ _i : V, (1:ℝ) := sum_le_sum (by intro i _; unfold x; split <;> simp)
        _ = _ := by simp
    refine le_trans ?_ ((sub_nonneg.mp he).trans hu)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (cls s))
      (fun i _ _ => sum_nonneg (fun j _ => hpos i j)))
    refine sum_le_sum fun i hi => le_trans ?_
      (sum_le_sum_of_subset_of_nonneg (subset_univ (cls t)) (fun j _ _ => hpos i j))
    refine sum_le_sum fun j hj => ?_
    by_cases hi' : i ∈ roots r
    · by_cases hj' : j ∈ roots r
      · simp [x,hi',hj',(mem_filter.mp hi).2,(mem_filter.mp hj).2]
      · rw [groupB_symm hs r i j,groupB_zero M hj']
        simp
    · rw [groupB_zero M hi']
      simp
  have hr (s : Finset (Fin m)) :
      (∑ i ∈ cls s, row (groupB M r) i) ≤ ∑ _t : Finset (Fin m), (Fintype.card V : ℝ) := by
    refine le_trans ?_ (sum_le_sum (s := univ) (fun t _ => hpair s t))
    rw [sum_comm (s := univ) (t := cls s)]
    simp only [cls,sum_fiberwise,row,le_refl]
  rw [← sum_fiberwise univ color (row (groupB M r))]
  refine (sum_le_sum (fun s _ => hr s)).trans ?_
  simp [Fintype.card_finset,mul_comm 2 m,pow_mul,pow_two,mul_assoc]

end CDV
