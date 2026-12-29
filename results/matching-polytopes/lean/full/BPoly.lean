import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Matching polytopes of simple bipartite graphs in the edge lattice. -/
namespace LS
open Finset Matrix
open scoped Pointwise
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (L R : E → V)

def matchPoly : Set (E → ℝ) := convexHull ℝ
  {f | ∃ S : Set E, S.InjOn L ∧ S.InjOn R ∧ f = S.indicator (fun _ => 1)}

def load (f : E → ℝ) (v : V) : ℝ := ∑ e, if L e = v then f e else 0

def capacity (t : ℝ) : Set (E → ℝ) :=
  {f | (∀ e, 0 ≤ f e) ∧ (∀ v, load L f v ≤ t) ∧ (∀ v, load R f v ≤ t)}

omit [Fintype V] in
private lemma load_lin (f g : E → ℝ) (a b : ℝ) (v : V) :
    load L (a • f + b • g) v = a * load L f v + b * load L g v := by
  simp only [load, mul_sum, ←sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl (by intro e _; split <;> simp)

omit [Fintype V] in
private lemma load_indicator {S : Set E} (h : S.InjOn L) (v : V) :
    load L (S.indicator (fun _ => 1)) v ≤ 1 := by
  by_cases hv : ∃ e ∈ S, L e = v
  · obtain ⟨e,he,rfl⟩ := hv
    unfold load
    rw [sum_eq_single e]
    · simp [he]
    · intro i _ hi
      by_cases h' : i ∈ S
      · exact ite_eq_right (fun heq => hi (h h' he heq))
      · simp [h']
    · simp
  · have : ∀ e, L e = v → e ∉ S := fun e he h => hv ⟨e,h,he⟩
    unfold load
    rw [sum_eq_zero (fun e _ => by split <;> simp_all)]
    exact zero_le_one

omit [Fintype V] in
private lemma poly_le : matchPoly L R ⊆ capacity L R 1 := by
  apply convexHull_min
  · rintro _ ⟨S,hL,hR,rfl⟩
    exact ⟨fun _ => Set.indicator_nonneg (by simp) _, load_indicator L hL, load_indicator R hR⟩
  · intro f hf g hg a b ha hb hab
    refine ⟨fun e => add_nonneg (mul_nonneg ha (hf.1 e)) (mul_nonneg hb (hg.1 e)), ?_, ?_⟩
    · intro v
      rw [load_lin]
      nlinarith [mul_le_mul_of_nonneg_left (hf.2.1 v) ha,
        mul_le_mul_of_nonneg_left (hg.2.1 v) hb]
    · intro v
      rw [load_lin]
      nlinarith [mul_le_mul_of_nonneg_left (hf.2.2 v) ha,
        mul_le_mul_of_nonneg_left (hg.2.2 v) hb]

private lemma complete_stochastic (M : Matrix V V ℝ) (hn : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ 1) (hc : ∀ j, ∑ i, M i j ≤ 1) :
    ∃ A : Matrix (V ⊕ V) (V ⊕ V) ℝ, A ∈ doublyStochastic ℝ (V ⊕ V) ∧
      ∀ i j, A (.inl i) (.inl j) = M i j := by
  let A := Matrix.fromBlocks M (diagonal fun i => 1 - ∑ j, M i j)
    (diagonal fun j => 1 - ∑ i, M i j) M.transpose
  refine ⟨A,mem_doublyStochastic_iff_sum.mpr ⟨?_,?_,?_⟩,fun _ _ => rfl⟩
  · rintro (i|i) (j|j)
    · exact hn i j
    · simp [A,diagonal_apply]; split <;> simp [hr]
    · simp [A,diagonal_apply]; split <;> simp [hc]
    · exact hn j i
  · rintro (i|i) <;> simp [A,Fintype.sum_sum_type,diagonal_apply]
  · rintro (j|j) <;> simp [A,Fintype.sum_sum_type,diagonal_apply]

private lemma le_poly (hi : Function.Injective (fun e => (L e,R e))) :
    capacity L R 1 ⊆ matchPoly L R := by
  classical
  intro f hf
  let M : Matrix V V ℝ := Matrix.of fun i j => ∑ e, if L e = i ∧ R e = j then f e else 0
  have row (i : V) : ∑ j, M i j ≤ 1 := by
    simp only [M, of_apply]
    rw [sum_comm]
    apply le_trans _ (hf.2.1 i)
    apply le_of_eq
    unfold load
    refine sum_congr rfl fun e _ => ?_
    by_cases h : L e = i <;> simp [h]
  have col (j : V) : ∑ i, M i j ≤ 1 := by
    simp only [M, of_apply]
    rw [sum_comm]
    apply le_trans _ (hf.2.2 j)
    apply le_of_eq
    unfold load
    refine sum_congr rfl fun e _ => ?_
    by_cases h : R e = j <;> simp [h]
  have hn (i j : V) : 0 ≤ M i j := sum_nonneg fun e _ => by split; exact hf.1 e; exact le_rfl
  obtain ⟨A,hA,he⟩ := complete_stochastic M hn row col
  obtain ⟨w,hw,hw',hw''⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
  let z := fun (σ : Equiv.Perm (V ⊕ V)) (e : E) => σ.permMatrix ℝ (.inl (L e)) (.inl (R e))
  apply mem_convexHull_of_exists_fintype w z hw hw'
  · intro σ
    let S : Set E := {e | σ (.inl (L e)) = .inl (R e)}
    refine ⟨S,?_,?_,?_⟩
    · intro a ha b hb hab
      change σ (.inl (L a)) = .inl (R a) at ha
      change σ (.inl (L b)) = .inl (R b) at hb
      apply hi
      rw [hab,hb] at ha
      exact Prod.ext hab (Sum.inl.inj ha.symm)
    · intro a ha b hb hab
      change σ (.inl (L a)) = .inl (R a) at ha
      change σ (.inl (L b)) = .inl (R b) at hb
      apply hi
      rw [hab,←hb] at ha
      exact Prod.ext (Sum.inl.inj (σ.injective ha)) hab
    · ext e
      simp [z,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,
        Set.indicator,S,Option.mem_def]
  · ext e
    have h := congrArg (fun B : Matrix (V ⊕ V) (V ⊕ V) ℝ =>
      B (.inl (L e)) (.inl (R e))) hw''
    simpa only [Matrix.sum_apply,Matrix.smul_apply,he,Finset.sum_apply,Pi.smul_apply,z] using
      h.trans (show A (.inl (L e)) (.inl (R e)) = f e by
        rw [he]
        simp only [M,of_apply]
        rw [sum_eq_single e]
        · simp
        · exact fun i _ hi' => ite_eq_right fun h => hi' (hi (Prod.ext h.1 h.2))
        · simp)

omit [Fintype V] in
private lemma load_smul (f : E → ℝ) (a : ℝ) (v : V) :
    load L (a • f) v = a * load L f v := by simpa using load_lin L f f a 0 v

theorem dilate_eq (hi : Function.Injective (fun e => (L e,R e))) (t : ℝ) (ht : 0 ≤ t) :
    t • matchPoly L R = capacity L R t := by
  ext f
  constructor
  · intro hf
    obtain ⟨g,hg,rfl⟩ := Set.mem_smul_set.mp hf
    have h := poly_le L R hg
    exact ⟨fun e => mul_nonneg ht (h.1 e),
      fun v => by rw [load_smul]; exact mul_le_of_le_one_right ht (h.2.1 v),
      fun v => by rw [load_smul]; exact mul_le_of_le_one_right ht (h.2.2 v)⟩
  · intro hf
    rcases ht.eq_or_lt with rfl|ht
    · have hf0 : f = 0 := by
        ext e
        have hle : f e ≤ load L f (L e) := by
          have h := Finset.single_le_sum (s := univ)
            (f := fun i => if L i = L e then f i else 0)
            (fun i _ => by split; exact hf.1 i; exact le_rfl) (mem_univ e)
          simpa [load] using h
        exact (hle.trans (hf.2.1 _)).antisymm (hf.1 e)
      refine Set.mem_smul_set.mpr ⟨0,le_poly L R hi ?_,by simp [hf0]⟩
      simp [capacity,load]
    · rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
      refine le_poly L R hi ⟨fun e => mul_nonneg (inv_nonneg.mpr ht.le) (hf.1 _), ?_,?_⟩
      · intro v
        rw [load_smul, inv_mul_le_iff₀ ht,mul_one]
        exact hf.2.1 v
      · intro v
        rw [load_smul, inv_mul_le_iff₀ ht,mul_one]
        exact hf.2.2 v

end
end LS
