import Leverage
import Group
namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
  {r : V → V} {b : ℕ} {ε : ℝ}
set_option linter.unusedSectionVars false

theorem block_bound (hn : Normal M r b ε) (S : Finset V) :
    ((block r S).card : ℝ) ≤ (b : ℝ) * S.card := by
  have he := sum_block r S (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  have hc := sum_le_sum (s:=S) fun a _ ↦ (show ((fiber r a).card : ℝ) ≤ b by exact_mod_cast hn.cap a)
  rw [sum_const,nsmul_eq_mul,mul_comm] at hc
  exact he.trans_le hc

theorem discard_large (B : V → V → ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (T : Finset V) {D δ C : ℝ} (hD : 1 ≤ D)
    (hbig : 8 * (b : ℝ) * C ≤ δ * D)
    (ht : (∑ i, row B i) ≤ C * Fintype.card V) :
    ∃ W ⊆ T, (∀ i ∈ W, row B i ≤ D) ∧
      (b:ℝ) * (T \ W).card ≤ δ/8 * Fintype.card V := by
  let W := T.filter (fun i ↦ row B i ≤ D)
  refine ⟨W,filter_subset _ _,fun _ h ↦ (mem_filter.mp h).2,?_⟩
  have haux : ((T \ W).card : ℝ) * D ≤ C * Fintype.card V := by
    rw [←nsmul_eq_mul,←sum_const]
    apply le_trans _ ((sum_le_sum_of_subset_of_nonneg (subset_univ (T \ W))
      (fun i _ _ ↦ show 0 ≤ row B i from sum_nonneg (fun j _ ↦ hB _ _))).trans ht)
    exact sum_le_sum fun i hi ↦ le_of_not_ge (fun h ↦ (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))
  apply le_of_mul_le_mul_right _ (show 0 < D by linarith)
  linarith [mul_le_mul_of_nonneg_left haux (Nat.cast_nonneg (α:=ℝ) b),
    mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

theorem kernel_choice (hn : Normal M r b ε) {δ : ℝ} (hd : 0 < δ)
    (hdim : δ * Fintype.card V ≤ (Module.finrank ℝ (LinearMap.ker M.mulVecLin) : ℝ))
    (W H : Finset V)
    (hw : (b:ℝ) * (roots r \ W).card ≤ δ/8 * Fintype.card V)
    (hh : (b:ℝ) * H.card ≤ δ/8 * Fintype.card V)
    (Z : Finset V) (hz : (Z.card : ℝ) < δ/8 * Fintype.card V) :
    ∃ x ∈ LinearMap.ker M.mulVecLin, (∀ i, r i ∉ W \ H → x i = 0) ∧
      (∀ i ∈ Z, x i = 0) ∧ (∑ j, x j ^ 2) = 1 ∧ ∃ i, δ/4 < x i ^ 2 := by
  let T := block r (roots r \ W) ∪ block r H ∪ Z
  have hc : (T.card : ℝ) ≤ ((block r (roots r \ W)).card : ℝ)
      + (block r H).card + Z.card := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hd' : 0 < δ * Fintype.card V := by
    linarith [Nat.cast_nonneg (α:=ℝ) Z.card]
  have ha : δ / 4 * Fintype.card V + T.card <
      (Module.finrank ℝ (LinearMap.ker M.mulVecLin) : ℝ) := by
    linarith [block_bound hn (roots r \ W), block_bound hn H]
  obtain ⟨x,hx,hxt,hl,hh⟩ := kernel_vec _ (δ/4) (by positivity) T ha
  refine ⟨x,hx,?_,fun i hi ↦ hxt i (mem_union_right _ hi),hl,hh⟩
  intro i hi
  apply hxt
  apply mem_union_left
  rw [mem_union,mem_block,mem_block]
  exact or_iff_not_imp_left.mpr fun h ↦ by
    by_contra h'
    exact h (mem_sdiff.mpr ⟨root_mem _ _,fun h'' ↦ hi (mem_sdiff.mpr ⟨h'',h'⟩)⟩)

end CDV
