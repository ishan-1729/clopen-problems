import Packing
import ScaleKeep
import Witness
import Rescale

namespace CDV
open Finset Matrix

/-- Iterate the merging argument. The permissible error is chosen
backwards, before the matrix size is chosen. -/
private theorem shrink_steps (δ : ℝ) (hd : 0 < δ) (hu : δ < 1) (K : ℕ) (hK : 0 < K)
    (hk : 8 ≤ δ/8*K) (m i : ℕ) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (p : V → Fin m)
      (h : ℕ), 2*K^i ≤ h → n ≤ Fintype.card V → sign M → index M → localPD M p h →
      δ * Fintype.card V ≤ (Module.finrank ℝ (LinearMap.ker M.mulVecLin) : ℝ) →
      ∃ (W : Matrix V V ℝ) (r : V → V), sign W ∧ index W ∧ localPD W p h ∧
        Normal W r (K^i) η ∧
        δ * Fintype.card V ≤ (Module.finrank ℝ (LinearMap.ker W.mulVecLin) : ℝ) ∧
        ((roots r).card : ℝ) + i * (δ/8/4 * Fintype.card V) ≤ Fintype.card V := by
  induction i generalizing η with
  | zero =>
    refine ⟨0,?_⟩
    intro V _ _ M p h hh _ hs hi hp hdim
    simp only [pow_zero,mul_one] at hh
    obtain ⟨s,hpos,hn⟩ := scaled_start hp (by omega) η
    obtain ⟨hs',hi',hp'⟩ := scaled_keep hs hi hp hpos
    refine ⟨scaled M s,id,hs',hi',hp',by simpa only [pow_zero] using hn,?_,?_⟩
    · exact hdim.trans (by exact_mod_cast scaled_ker (M := M) s)
    · simp [roots]
  | succ i ih =>
    have hδ : 0 < δ/8 := by positivity
    have hδ' : δ/8 < 1 := by linarith
    obtain ⟨D,hD,hDpre⟩ := prep m (K^i) δ hd hu (pow_pos hK _)
    obtain ⟨e,κ,he,hκ,hκ',pack⟩ :=
      packing K D (δ/8) hD hδ hδ' hk (goal K η) (fun t ht _ => goal_pos K η t hη ht)
    obtain ⟨ε,hε,n₁,H⟩ := hDpre e κ he hκ hκ'
    have hmin := lt_min hε hη
    obtain ⟨n₀,H₀⟩ := ih (min ε η) hmin ((min_le_right ..).trans hη')
    refine ⟨max n₀ n₁,?_⟩
    intro V _ _ M p h hh hn hs hi hp hdim
    have h' : 2*K^i ≤ h :=
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hK (Nat.le_succ i))).trans hh
    obtain ⟨W,r,hsW,hiW,hpW,hN,hWdim,hsize⟩ :=
      H₀ V M p h h' ((max_le_iff.mp hn).1) hs hi hp hdim
    obtain ⟨U,hU,hR⟩ := H V W r p ((max_le_iff.mp hn).2) hsW hiW (hpW.weaken h')
      (hN.weaken hmin (min_le_left ..)) hWdim
    obtain ⟨F,hF,hdis,hFam⟩ := pack V U _ (groupB_nonneg hsW r) (groupB_symm hsW r)
      (groupB_diag W r) hR
    have hlarge : K*K^i ≤ h := by rw [pow_succ'] at hh; omega
    obtain ⟨s,r',hpos,hN',hcard⟩ := rescale (K := K) hsW
      (fun _ hS => pdon_small hpW (hS.trans hlarge)) hN hmin hη (min_le_right ..) hη'
      hK F hdis (fun T hT => ⟨(hFam T hT).1.trans hU,(hFam T hT).2⟩)
    obtain ⟨hs',hi',hp'⟩ := scaled_keep hsW hiW hpW hpos
    refine ⟨scaled W s,r',hs',hi',hp',by rwa [pow_succ'],?_,?_⟩
    · exact hWdim.trans (by exact_mod_cast scaled_ker (M := W) s)
    · have hcard' : ((roots r').card : ℝ) + F.card ≤ (roots r).card := by exact_mod_cast hcard
      rw [Nat.cast_succ]
      linarith

/-- Local positive definiteness on bounded collections of whole classes
forces small nullity, uniformly over the labellings. -/
theorem small_nullity (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ h : ℕ, ∀ m : ℕ, ∃ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (M : Matrix V V ℝ) (p : V → Fin m), n ≤ Fintype.card V →
      M.IsSymm → (∀ i j, i ≠ j → M i j ≤ 0) →
      (∃ c : V → ℝ, ∀ x : V → ℝ, dotProduct c x = 0 → 0 ≤ dotProduct x (M.mulVec x)) →
      (∀ S : Finset (Fin m), S.card ≤ h → ∀ x : V → ℝ, (∀ i, p i ∉ S → x i = 0) →
        x ≠ 0 → 0 < dotProduct x (M.mulVec x)) →
      (Module.finrank ℝ (LinearMap.ker M.mulVecLin) : ℝ) < δ * Fintype.card V := by
  obtain ⟨K,hK⟩ := exists_nat_gt (64/δ)
  have hK' : 0 < K := by exact_mod_cast (show (0 : ℝ) < K from lt_trans (by positivity) hK)
  have hKδ := (div_lt_iff₀ hd).mp hK
  have hk : 8 ≤ δ / 8 * K := by linarith
  refine ⟨2*K^K,fun m => ?_⟩
  obtain ⟨n,h⟩ := shrink_steps δ hd hd' K hK' hk m K 1 one_pos le_rfl
  refine ⟨n+1,?_⟩
  intro V _ _ M p hn hs hneg hi hp
  by_contra! hdim
  obtain ⟨W,r,_,_,_,_,_,ht⟩ := h V M p _ le_rfl (by omega) ⟨hs,hneg⟩ hi hp hdim
  have hpos : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have hgt : 1 < (K:ℝ)*(δ/8/4) := by linarith
  linarith [mul_lt_mul_of_pos_right hgt hpos,Nat.cast_nonneg (α := ℝ) (roots r).card]

#print axioms small_nullity
end CDV
