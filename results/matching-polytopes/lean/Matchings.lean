import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin

section
namespace LS
open Finset
def kernel (t u v : ℕ) : ℕ :=
  ∑ p ∈ range (min u v + 1), ∑ x ∈ range (u-p+1), ∑ z ∈ range (v-p+1), (t+1-max x z)
def K (t : ℕ) : Matrix (Fin (t+1)) (Fin (t+1)) ℕ :=
  Matrix.of fun i j => kernel t i.val j.val
end LS
end

section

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
end

section

namespace LS
open Finset
open scoped Pointwise
noncomputable section

abbrev Cell := Fin 104
abbrev Edge := Cell × Fin 5
abbrev Side := Cell × Bool

/- The disjoint sides are indexed by (i,false),(i,true), for (aᵢ,dᵢ)
on the left, (bᵢ,cᵢ) on the right. The fifth edge enters aᵢ from bᵢ₋₁. -/
def left (e : Edge) : Side := (e.1, ![false,false,true,true,false] e.2)
def right (e : Edge) : Side :=
  ![(e.1,false),(e.1,true),(e.1,false),(e.1,true),((finRotate _).symm e.1,false)] e.2

private lemma no_fixed (i : Cell) : (finRotate _).symm i ≠ i := by
  rw [Ne, Equiv.symm_apply_eq,finRotate_apply]
  exact fun h => (show (0 : Cell) ≠ 1 by decide)
    (add_left_cancel (show i + 0 = i + 1 by rwa [add_zero]))

/-- Distinct edges have distinct left-right endpoint pairs. -/
theorem simple : Function.Injective (fun e => (left e,right e)) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have he : i = j := congrArg (fun p : Side × Side => p.1.1) h
  subst j
  have hne := no_fixed i
  fin_cases k <;> fin_cases l <;>
    simp [left,right, -finRotate_apply, -finRotate_symm_apply,hne, Ne.symm hne] at h ⊢

def polytope := matchPoly left right
def Ehrhart (t : ℕ) : ℕ :=
  Nat.card {x : Edge → ℤ // (fun e => (x e : ℝ)) ∈ (t : ℝ) • polytope}

private lemma left_load (f : Edge → ℝ) (i : Cell) :
    load left f (i,false) = f (i,0)+f (i,1)+f (i,4) ∧
    load left f (i,true) = f (i,2)+f (i,3) := by
  simp [load,Fintype.sum_prod_type,Fin.sum_univ_five,left,sum_add_distrib]

private lemma right_load (f : Edge → ℝ) (i : Cell) :
    load right f (i,false) = f (i,0)+f (i,2)+f (finRotate _ i,4) ∧
    load right f (i,true) = f (i,1)+f (i,3) := by
  simp [load,Fintype.sum_prod_type,Fin.sum_univ_five,right,sum_add_distrib,
    Equiv.symm_apply_eq,-finRotate_apply, -finRotate_symm_apply]

def Feasible (t : ℕ) (f : Edge → ℤ) : Prop :=
  ∀ i : Cell, 0 ≤ f (i,0) ∧ 0 ≤ f (i,1) ∧ 0 ≤ f (i,2) ∧ 0 ≤ f (i,3) ∧
    0 ≤ f (i,4) ∧ f (i,4) ≤ ↑t ∧
    f (i,0) + f (i,1) + f (i,4) ≤ ↑t ∧
    f (i,0) + f (i,2) + f (finRotate _ i,4) ≤ ↑t ∧
    f (i,1) + f (i,3) ≤ ↑t ∧ f (i,2) + f (i,3) ≤ ↑t

theorem mem_iff (t : ℕ) (f : Edge → ℤ) :
    (fun e => (f e : ℝ)) ∈ (t : ℝ) • polytope ↔ Feasible t f := by
  unfold polytope
  rw [dilate_eq left right simple _ (Nat.cast_nonneg _)]
  let g (e : Edge) := (f e : ℝ)
  constructor
  · intro hf i
    have nn (e : Edge) : 0 ≤ f e := by exact_mod_cast (show (0 : ℝ) ≤ (f e : ℝ) from hf.1 e)
    have a := hf.2.1 (i,false)
    have d := hf.2.1 (i,true)
    have b := hf.2.2 (i,false)
    have c := hf.2.2 (i,true)
    rw [(left_load g i).1] at a
    rw [(left_load g i).2] at d
    rw [(right_load g i).1] at b
    rw [(right_load g i).2] at c
    unfold g at a b c d
    have a' : f (i,0) + f (i,1) + f (i,4) ≤ (t : ℤ) := by exact_mod_cast a
    exact ⟨nn _,nn _, nn _,nn _,nn _, by linarith [nn (i,0),nn (i,1)], a',
      by exact_mod_cast b, by exact_mod_cast c, by exact_mod_cast d⟩
  · intro h
    refine ⟨?_,?_,?_⟩
    · rintro ⟨i,k⟩
      obtain ⟨a,b,c,d,e,_⟩ := h i
      fin_cases k <;> simp <;> assumption
    · rintro ⟨i,_|_⟩
      · rw [(left_load g i).1]
        unfold g
        exact_mod_cast (h i).2.2.2.2.2.2.1
      · rw [(left_load g i).2]
        unfold g
        exact_mod_cast (h i).2.2.2.2.2.2.2.2.2
    · rintro ⟨i,_|_⟩
      · rw [(right_load g i).1]
        unfold g
        exact_mod_cast (h i).2.2.2.2.2.2.2.1
      · rw [(right_load g i).2]
        unfold g
        exact_mod_cast (h i).2.2.2.2.2.2.2.2.1

end
end LS
end

section

namespace LS
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

private def weight (M : Matrix V V ℕ) (a b : V) {n : ℕ} (f : Fin n → V) :=
  ∏ i : Fin (n+1), M (@Fin.cons n (fun _ => V) a f i) (@Fin.snoc n (fun _ => V) f b i)

private theorem path_sum (M : Matrix V V ℕ) (a b : V) (n : ℕ) :
    (∑ f : Fin n → V, weight M a b f) = (M ^ (n+1)) a b := by
  induction n generalizing a with
  | zero => simp [weight, Fin.snoc]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => V)),
      Fintype.sum_prod_type, pow_succ', Matrix.mul_apply]
    refine sum_congr rfl fun u _ => ?_
    rw [← ih, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    change weight M a b (@Fin.cons n (fun _ => V) u f) = _
    unfold weight
    rw [Fin.prod_univ_succ,←Fin.cons_snoc_eq_snoc_cons]
    simp

theorem cycle_sum (M : Matrix V V ℕ) (n : ℕ) :
    (∑ f : Fin (n+1) → V, ∏ i, M (f i) (f (finRotate _ i))) = (M ^ (n+1)).trace := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => V)),
    Fintype.sum_prod_type,Matrix.trace]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply,←path_sum]
  refine sum_congr rfl fun f _ => ?_
  unfold weight
  rw [Fin.snoc_eq_cons_rotate]
  rfl

abbrev Block (t u v : ℕ) :=
  Σ p : Fin (min u v + 1), Σ x : Fin (u-p.val+1), Σ z : Fin (v-p.val+1),
    Fin (t+1-max x.val z.val)

theorem block_card (t u v : ℕ) : Nat.card (Block t u v) = kernel t u v := by
  simp [Block, kernel, Nat.card_eq_fintype_card,Fintype.card_sigma,←Fin.sum_univ_eq_sum_range]

abbrev Chains (t : ℕ) :=
  Σ f : Fin 104 → Fin (t+1), ∀ i : Fin 104, Block t (f i) (f (finRotate _ i))

theorem chains_card (t : ℕ) : Nat.card (Chains t) = (K t ^ 104).trace := by
  unfold Chains
  rw [Nat.card_sigma,←cycle_sum (K t) 103]
  refine sum_congr rfl fun f _ => ?_
  rw [Nat.card_pi]
  exact prod_congr rfl fun i _ => block_card _ _ _

end LS
end

section

/-! The transfer identity for all nonnegative dilations of the 104-block graph. -/
namespace LS
open scoped Pointwise
noncomputable section
variable {t : ℕ}

private def values (d : Chains t) (e : Edge) : ℤ :=
  let u := d.1 e.1
  let b := d.2 e.1
  ![(b.1.val : ℤ),(b.2.1.val : ℤ),(b.2.2.1.val : ℤ),(b.2.2.2.val : ℤ), (t : ℤ) - u.val] e.2

private lemma valid_weights (d : Chains t) : Feasible t (values d) := by
  intro i
  have hp := (d.2 i).1.isLt
  have hx := (d.2 i).2.1.isLt
  have hz := (d.2 i).2.2.1.isLt
  have hy := (d.2 i).2.2.2.isLt
  simp [values, -finRotate_apply]
  omega

private lemma block_inj {u v : ℕ} (a b : Block t u v)
    (hp : a.1.val = b.1.val) (hx : a.2.1.val = b.2.1.val)
    (hz : a.2.2.1.val = b.2.2.1.val) (hy : a.2.2.2.val = b.2.2.2.val) : a = b := by
  rcases a with ⟨p,x,z,y⟩
  rcases b with ⟨q,r,s,w⟩
  have h : p = q := Fin.ext hp
  subst q
  have h : x = r := Fin.ext hx
  subst r
  have h : z = s := Fin.ext hz
  subst s
  have h : y = w := Fin.ext hy
  subst w
  rfl

private lemma inj : Function.Injective (values (t:=t)) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ h
  have he : u = v := by
    ext i
    have e := congrFun h (i,4)
    simpa [values] using e
  subst v
  have he : a = b := by
    funext i
    apply block_inj
    · simpa [values] using congrFun h (i,0)
    · simpa [values] using congrFun h (i,1)
    · simpa [values] using congrFun h (i,2)
    · simpa [values] using congrFun h (i,3)
  rw [he]

private lemma surj (f : Edge → ℤ) (h : Feasible t f) : ∃ d : Chains t, values d = f := by
  let u := fun i : Cell => (⟨((t : ℤ) - f (i,4)).toNat, by
    have h' := h i
    omega⟩ : Fin (t+1))
  have hu (i : Cell) : (u i).val = ((t : ℤ) - f (i,4)).toNat := rfl
  have hb (i : Cell) :
      (f (i,0)).toNat < min (u i).val (u (finRotate _ i)).val + 1 := by
    rw [hu, hu]
    have h' := h i
    omega
  have hx (i : Cell) :
      (f (i,1)).toNat < (u i).val - (f (i,0)).toNat + 1 := by
    rw [hu]
    have h' := h i
    omega
  have hz (i : Cell) :
      (f (i,2)).toNat < (u (finRotate _ i)).val - (f (i,0)).toNat + 1 := by
    rw [hu]
    have h' := h i
    omega
  have hy (i : Cell) :
      (f (i,3)).toNat < t + 1 - max (f (i,1)).toNat (f (i,2)).toNat := by
    have h' := h i
    omega
  refine ⟨⟨u,fun i => ⟨⟨_,hb i⟩,⟨_,hx i⟩,⟨_,hz i⟩,⟨_,hy i⟩⟩⟩,?_⟩
  funext e
  rcases e with ⟨i,k⟩
  have h' := h i
  fin_cases k <;> simp [values,hu] <;> omega

theorem count_eq_trace (t : ℕ) : Ehrhart t = (K t ^ 104).trace := by
  let e : Chains t → {x : Edge → ℤ // (fun e => (x e : ℝ)) ∈ (t : ℝ) • polytope} :=
    fun d => ⟨values d,(mem_iff _ _).mpr (valid_weights d)⟩
  have hb : Function.Bijective e := by
    refine ⟨fun a b h => inj (congrArg Subtype.val h),?_⟩
    rintro ⟨f,h⟩
    obtain ⟨d,rfl⟩ := surj f ((mem_iff _ _).mp h)
    exact ⟨d, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective e hb).symm).trans (chains_card t)

end
end LS
end

#print axioms LS.simple
#print axioms LS.mem_iff
#print axioms LS.count_eq_trace
