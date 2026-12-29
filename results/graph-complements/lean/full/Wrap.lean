import Layout
namespace CDV
open Finset Matrix
variable {N m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- A well-signed graph matrix with arbitrary diagonal and at most one negative
direction. The form must be nonnegative on the kernel of one functional. -/
def fits (G : SimpleGraph V) (M : Matrix V V ℝ) : Prop :=
  M.IsSymm ∧ index M ∧ ∀ i j, i ≠ j →
    (G.Adj i j → M i j < 0) ∧ (¬G.Adj i j → M i j = 0)

/-- The Strong Arnold Property. -/
def SAP (G : SimpleGraph V) (M : Matrix V V ℝ) : Prop :=
  ∀ X : Matrix V V ℝ, X.IsSymm → M * X = 0 →
    (∀ i, X i i = 0) → (∀ i j, G.Adj i j → X i j = 0) → X = 0

/-- Maximum nullity with precisely one negative direction and SAP. -/
noncomputable def mu (G : SimpleGraph V) : ℕ :=
  sSup {d | ∃ M : Matrix V V ℝ, fits G M ∧ (∃ x, x ⬝ᵥ (M *ᵥ x) < 0) ∧ SAP G M ∧ null M = d}

/-- A larger parameter, which also allows positive semidefinite forms. -/
noncomputable def upper (G : SimpleGraph V) : ℕ :=
  sSup {d | ∃ M : Matrix V V ℝ, fits G M ∧ null M = d}

set_option linter.unusedSectionVars false
lemma mu_le_upper (G : SimpleGraph V) : mu G ≤ upper G := by
  apply csSup_le'
  rintro d ⟨M,hM,_,_,rfl⟩
  unfold upper
  refine le_csSup ?_ ⟨M,hM,rfl⟩
  refine ⟨Fintype.card V,?_⟩
  rintro d ⟨M,_,rfl⟩
  exact (Nat.le_add_left _ _).trans (rank_null M).le

abbrev XN (N : ℕ) := Fin 4 ⊕ Fin N

def pair (c : Paint m) (p : Fin N → Fin m) : XN N → XN N → Bool
  | .inl i, .inl j => decide (i.val+1 = j.val ∨ j.val+1 = i.val)
  | .inl i, .inr _ => decide (i = 0)
  | .inr _, .inl i => decide (i = 0)
  | .inr i, .inr j => c (key (p i) (p j))

def family (c : Paint m) (p : Fin N → Fin m) (b : Bool) : SimpleGraph (XN N) where
  Adj i j := i ≠ j ∧ pair c p i j = b
  symm := by
    constructor
    intro i j h
    refine ⟨h.1.symm,?_⟩
    rw [←h.2]
    cases i <;> cases j <;> simp [pair,key,min_comm,max_comm,or_comm]
  loopless := by exact ⟨fun i hi => hi.1 rfl⟩

lemma complement (c : Paint m) (p : Fin N → Fin m) :
    (family c p true)ᶜ = family c p false := by
  ext i j
  rw [SimpleGraph.compl_adj]
  change (i ≠ j ∧ ¬(i ≠ j ∧ pair c p i j = true)) ↔ i ≠ j ∧ pair c p i j = false
  cases pair c p i j <;> simp

lemma family_connected (c : Paint m) (p : Fin N → Fin m) (b : Bool) :
    (family c p b).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let v := fun i : Fin 4 => (Sum.inl i : XN N)
  have reach (i j : Fin 4) (hne : i ≠ j)
      (he : decide (i.val+1 = j.val ∨ j.val+1 = i.val) = b) :
      (family c p b).Reachable (v i) (v j) :=
    SimpleGraph.Adj.reachable ⟨fun h => hne (Sum.inl.inj h),he⟩
  refine ⟨v 0,?_⟩
  have all (i : Fin 4) : (family c p b).Reachable (v 0) (v i) := by
    cases b
    · have h02 := reach 0 2 (by decide) (by decide)
      have h03 := reach 0 3 (by decide) (by decide)
      have h31 := reach 3 1 (by decide) (by decide)
      fin_cases i
      · exact SimpleGraph.Reachable.refl _
      · exact h03.trans h31
      · exact h02
      · exact h03
    · have h01 := reach 0 1 (by decide) (by decide)
      have h12 := reach 1 2 (by decide) (by decide)
      have h23 := reach 2 3 (by decide) (by decide)
      fin_cases i
      · exact SimpleGraph.Reachable.refl _
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
  rintro (i|j)
  · exact all i
  · cases b
    · exact (all 1).trans (SimpleGraph.Adj.reachable ⟨by simp [v],rfl⟩)
    · exact SimpleGraph.Adj.reachable ⟨by simp [v],rfl⟩


lemma index_tail (M : Matrix (XN N) (XN N) ℝ) (hi : index M) :
    index (M.submatrix (Sum.inr : Fin N → XN N) Sum.inr) := by
  obtain ⟨c,hc⟩ := hi
  refine ⟨fun i => c (.inr i),?_⟩
  intro x hx
  let z : XN N → ℝ := Sum.elim (fun _ => 0) x
  have hz : c ⬝ᵥ z = 0 := by simpa [z,dotProduct,Fintype.sum_sum_type] using hx
  simpa [z,mulVec,dotProduct,Fintype.sum_sum_type] using hc z hz

lemma control_family {h k n : ℕ} {δ : ℝ} {c : Paint m}
    (he : Estimate δ h m n) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hm : 0 < m) (hs : m ≤ N) (hn : 2*n ≤ N)
    (hc : Rect c (h+1) k) (hsize : (3*(h+1)+2)*k ≤ m)
    (ht : 2 * (((2*(h+1)+1)*k:ℕ):ℝ) ≤ δ*m)
    (b : Bool) (M : Matrix (XN N) (XN N) ℝ)
    (hf : fits (family c (assign hm) b) M) :
    (null M : ℝ) ≤ 2*δ*N + 4 := by
  let e : Fin N → XN N := Sum.inr
  let A := M.submatrix e e
  have hidx : index A := index_tail M hf.2.1
  have hsign : sign A := by
    refine ⟨hf.1.submatrix _,?_⟩
    intro i j hij
    have heij : e i ≠ e j := fun h => hij (Sum.inr.inj h)
    obtain ⟨hp,hq⟩ := hf.2.2 _ _ heij
    exact (Classical.em _).elim (fun h => (hp h).le) (fun h => (hq h).le)
  have hr : respects A (assign hm) c b := by
    intro i j hij
    have hne : e i ≠ e j := fun h => hij (congrArg _ (Sum.inr.inj h))
    obtain ⟨hp,hq⟩ := hf.2.2 _ _ hne
    split_ifs with h
    · exact hp ⟨hne,h⟩
    exact hq (fun ha => h ha.2)
  have hna := control he hd hd' hm hs hn hc hsize ht A hr hsign hidx
  have hm' := rank_null M
  simp only [XN,Fintype.card_sum,Fintype.card_fin] at hm'
  have ha := rank_null A
  rw [Fintype.card_fin] at ha
  have hle : A.rank ≤ M.rank := rank_submatrix_le _ e e
  have : (null M : ℝ) ≤ (null A:ℝ) + 4 := by exact_mod_cast (show null M ≤ null A + 4 by omega)
  linarith

end CDV
