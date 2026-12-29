import Wrap
namespace CDV

def Tiny : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ h : ℕ, ∀ m : ℕ, ∃ n : ℕ, Estimate δ h m n

lemma real_upper {V : Type} [Fintype V] (G : SimpleGraph V) (x : ℝ) (hx : 0 ≤ x)
    (hb : ∀ M, fits G M → (null M:ℝ) ≤ x) : (upper G:ℝ) ≤ x := by
  rw [← Nat.le_floor_iff hx]
  apply csSup_le'
  rintro d ⟨M,hM,rfl⟩
  exact (Nat.le_floor_iff hx).mpr (hb M hM)

def SmallPair (V : Type) [Fintype V] (G : SimpleGraph V) (ε : ℝ) : Prop :=
  G.Connected ∧ Gᶜ.Connected ∧
  (upper G : ℝ) + upper Gᶜ < ε * Fintype.card V

lemma make_pair (tiny : Tiny) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ L : ℕ, n ≤ L →
      ∃ (V : Type) (_ : Fintype V), Fintype.card V = L ∧
        ∃ G : SimpleGraph V, SmallPair V G ε := by
  let δ := min (ε/8) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hu : δ ≤ 1/2 := min_le_right _ _
  have hdε : δ ≤ ε/8 := min_le_left _ _
  obtain ⟨h,hm⟩ := tiny δ hd (by linarith)
  obtain ⟨t₀,ht₀⟩ := exists_nat_gt ((2 : ℝ) * ((2*(h+1)+1:ℕ):ℝ) / δ)
  let t := t₀ + (3*(h+1)+2)
  obtain ⟨k,hk,c,hc⟩ := large_graph t (h+1)
  let m := t*k
  have hmp : 0 < m := Nat.mul_pos (by unfold t; omega) hk
  have hms : (3*(h+1)+2)*k ≤ m := Nat.mul_le_mul_right k (by unfold t; omega)
  have hcost : 2 * (((2*(h+1)+1)*k:ℕ):ℝ) ≤ δ*m := by
    have ht : 2 * (((2*(h+1)+1):ℕ):ℝ) ≤ δ*t := by
      rw [mul_comm δ]
      apply ((div_lt_iff₀ hd).mp ht₀).le.trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show t₀ ≤ t by unfold t; omega)) hd.le
    unfold m
    rw [Nat.cast_mul,Nat.cast_mul,←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  obtain ⟨n,he⟩ := hm m
  obtain ⟨B,hB⟩ := exists_nat_gt (16 / ε)
  refine ⟨m + 2*n + B + 4, ?_⟩
  intro L hL
  let N := L - 4
  have hN : m ≤ N := by unfold N; omega
  have hN' : 2*n ≤ N := by unfold N; omega
  have hBN : (B:ℝ) ≤ N := by exact_mod_cast (show B ≤ N by unfold N; omega)
  have hb : 16 < (N:ℝ) * ε := ((div_lt_iff₀ hε).mp hB).trans_le
    (mul_le_mul_of_nonneg_right hBN hε.le)
  let p := assign (N:=N) hmp
  have bound (b : Bool) : (upper (family c p b):ℝ) ≤ 2*δ*N + 4 :=
    real_upper _ _ (by positivity) (control_family he hd hu hmp hN hN' hc hms hcost b)
  have hcard : Fintype.card (XN N) = L := by
    simp only [XN,Fintype.card_sum,Fintype.card_fin,N]; omega
  refine ⟨XN N,inferInstance,hcard,family c p true,family_connected _ _ _,?_⟩
  rw [complement]
  refine ⟨family_connected _ _ _,?_⟩
  simp only [XN,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat]
  nlinarith [bound true,bound false,mul_le_mul_of_nonneg_right hdε (Nat.cast_nonneg (α:=ℝ) N)]

end CDV
