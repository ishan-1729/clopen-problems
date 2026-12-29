import Discard
import Propagate
import KernelBound

namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
  {r : V → V} {b : ℕ} {ε D δ e κ t : ℝ} {U : Finset V}

private theorem from_kernel (hn : Normal M r b ε) (hs : sign M) (hε : 0 < ε)
    (hd : 0 < δ) (hD : 1 ≤ D)
    (hεd : ε*(2*D) ≤ δ/8) (hεe : ε*D*(2*D) ≤ e)
    (hεt : ε*D*(2*D) ≤ t)
    (hu : U ⊆ roots r) (hr : ∀ i ∈ U, row (groupB M r) i ≤ D)
    (hyp : ∀ f : V → ℝ, (∀ i, 0 ≤ f i) → (∀ i, i ∉ U → f i = 0) →
      (∑ j, f j^2) ≤ 1 → (∀ i ∈ U, f i ≤ (∑ j, groupB M r i j * f j) + t) →
      ∀ i ∈ U, ∀ j ∈ U, groupB M r i j * f j ≤ f i + κ)
    (Z : Finset V) (x : V → ℝ) (hx : x ∈ LinearMap.ker M.mulVecLin)
    (hxs : ∀ i, r i ∉ U → x i = 0) (hxz : ∀ i ∈ Z, x i = 0)
    (hl : (∑ i, x i^2) = 1) (hh : ∃ i, δ/4 < x i^2) :
    ∃ a ∈ U, ∃ f, Test U (groupB M r) e κ (δ/8) a f ∧ ∀ i ∈ Z, f i = 0 := by
  obtain ⟨hsub, hos⟩ := approximate hs hn hε D hD U hu hr x hx hxs hl
  let f (i : V) := if i ∈ U then |x i| else 0
  have hf (i : V) : 0 ≤ f i := by unfold f; split <;> simp
  have hfs (i : V) (hi : i ∉ U) : f i = 0 := by simp [f,hi]
  have hfl : (∑ i, f i^2) ≤ 1 := by
    refine (sum_le_sum (fun i _ ↦ ?_)).trans_eq hl
    unfold f
    split <;> simp [sq_abs,sq_nonneg]
  have hq (i : V) (hi : i ∈ U) :
      f i ≤ (∑ j, groupB M r i j * f j) + ε*D*(2*D) := by
    have hE : ∑ j, groupB M r i j * f j = ∑ j, groupB M r i j * |x j| := by
      refine sum_congr rfl (fun j _ ↦ ?_)
      by_cases hj : j ∈ U
      · simp [f,hj]
      by_cases hj' : j ∈ roots r
      · simp [hfs j hj,hxs j (by rwa [hn.fix hj'])]
      rw [groupB_symm hs r, groupB_zero M hj']
      simp
    rw [hE]
    simpa [f,hi] using hsub i hi
  obtain ⟨i,hi⟩ := hh
  have ha : r i ∈ U := by
    by_contra h
    rw [hxs i h] at hi
    linarith
  have hi' : δ/4 < |x i| := by
    have h2 := (single_le_sum (s:=univ) (f:= fun j ↦ x j^2)
      (fun j _ ↦ sq_nonneg _) (mem_univ i)).trans_eq hl
    have h3 : |x i| ≤ 1 := by nlinarith [sq_abs (x i)]
    nlinarith [sq_abs (x i), abs_nonneg (x i)]
  have high : δ/8 ≤ f (r i) := by
    simp only [f,ha,↓reduceIte]
    linarith [(abs_sub_abs_le_abs_sub (x i) (x (r i))),hos i]
  refine ⟨r i,ha,f,⟨high,hf,hfs,hfl,?_,?_⟩,?_⟩
  · exact fun j hj ↦ (hq j hj).trans (by gcongr)
  · exact hyp f hf hfs hfl (fun j hj ↦ (hq j hj).trans (by gcongr))
  · intro j hj
    simp [f,hxz j hj]

theorem prep (m b : ℕ) (δ : ℝ) (hd : 0 < δ) (_hu : δ < 1) (_hb : 0 < b) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ e κ : ℝ, 0 < e → 0 < κ → κ < 1 →
      ∃ ε : ℝ, 0 < ε ∧ ∃ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
        (M : Matrix V V ℝ) (r : V → V) (p : V → Fin m), n ≤ Fintype.card V →
        sign M → index M → localPD M p (2*b) → Normal M r b ε →
        δ * Fintype.card V ≤ (Module.finrank ℝ (LinearMap.ker M.mulVecLin) : ℝ) →
        ∃ U ⊆ roots r, ready U (groupB M r) D e κ (δ/8) := by
  let C := (2:ℝ)^(2*m)
  let D := max 1 (8*b*C/δ)
  have hD : 1 ≤ D := le_max_left _ _
  have hd' : 0 < D := by linarith
  have hbig : 8 * b * C ≤ δ * D := by
    rw [mul_comm δ,←div_le_iff₀ hd]
    exact le_max_right _ _
  refine ⟨D,hD,?_⟩
  intro e κ he hk hk'
  obtain ⟨t,ht,htrim⟩ := trim_scale D κ hD hk
  let ε := min (δ/8) (min e t) / (D*(2*D))
  have hε : 0 < ε := by unfold ε; positivity
  have heq : ε*D*(2*D) = min (δ/8) (min e t) := by unfold ε; field_simp
  have hεd : ε*(2*D) ≤ δ/8 := by
    apply le_trans _ (heq.le.trans (min_le_left _ _))
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε.le hD) (by positivity)
  let L := 1/t + 1
  let g := κ^2/2
  let R := (1+D)*L^2/g
  obtain ⟨n,hn⟩ := exists_nat_gt (8*b*R/δ)
  refine ⟨ε,hε,n,?_⟩
  intro V inst dec M r p hcard hs hi hp hnrm hdim
  have hn' : (8:ℝ)*b*R/δ ≤ Fintype.card V :=
    hn.le.trans (by exact_mod_cast hcard)
  rw [div_le_iff₀ hd] at hn'
  have hB := groupB_nonneg hs r
  have hS := groupB_symm hs r
  obtain ⟨W,hw,hr,hw'⟩ := discard_large _ hB (roots r) hD hbig (group_mass p hs hp hnrm)
  obtain ⟨H,_,hh,hh'⟩ := remove_negative hD (show 0 < L by unfold L; positivity)
    (show 0 < g by unfold g; positivity) hB hS W hr (negative_group hi hnrm hw)
  have hh0 : (b:ℝ) * H.card ≤ δ/8 * Fintype.card V := by
    change (H.card : ℝ) ≤ R at hh
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) b)]
  have hu : W \ H ⊆ roots r := sdiff_subset.trans hw
  have hr' : ∀ i ∈ W \ H, row (groupB M r) i ≤ D :=
    fun i h ↦ hr i (mem_sdiff.mp h).1
  refine ⟨W \ H,hu,hr',?_⟩
  intro Z _ hz
  obtain ⟨x,hx,hxs,hxz,hl,hhigh⟩ := kernel_choice hnrm hd hdim W H hw' hh0 Z hz
  refine from_kernel hnrm hs hε hd hD hεd (heq.le.trans ((min_le_right _ _).trans
    (min_le_left _ _))) (heq.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    hu hr' ?_ Z x hx hxs hxz hl hhigh
  intro f hf hu' hl' hsub
  exact propagate hk hk' ht hB hS (groupB_diag M r) hr' hh' f hf hu' hl' hsub
    (htrim V f hf hl')

end CDV
