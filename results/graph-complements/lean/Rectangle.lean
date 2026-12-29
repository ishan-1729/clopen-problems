import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset Function
namespace CDV

variable {U I : Type} [Fintype U] [DecidableEq U] [DecidableEq I]

def avoids (A : Finset U) (b : Bool) (c : U → Bool) : Prop :=
  ∃ u ∈ A, c u ≠ b

noncomputable section
open scoped Classical in
def many (E : I → Finset U) (b : Bool) (S : Finset I) : Finset (U → Bool) :=
  univ.filter (fun c => ∀ i ∈ S, avoids (E i) b c)

omit [DecidableEq I] in
lemma mem_many {E : I → Finset U} {b : Bool} {S : Finset I} {c : U → Bool} :
    c ∈ many E b S ↔ ∀ i ∈ S, avoids (E i) b c := by simp [many]

private lemma step (E : I → Finset U) (b : Bool) (S : Finset I) (i : I)
    (he : ∀ j ∈ S, Disjoint (E i) (E j)) :
    (many E b (insert i S)).card * 2^(E i).card ≤
      (many E b S).card * (2^(E i).card - 1) := by
  classical
  let D := E i
  let T := (univ : Finset (D → Bool)).erase (fun _ => b)
  let replace (c : U → Bool) (r : D → Bool) := fun u => if hu : u ∈ D then r ⟨u,hu⟩ else c u
  have keep (c : ↥(many E b (insert i S))) (r : D → Bool) : replace c r ∈ many E b S := by
    apply mem_many.mpr
    intro j hj
    obtain ⟨u,hu,hn⟩ := mem_many.mp c.2 j (mem_insert_of_mem hj)
    have : u ∉ D := fun h => disjoint_left.mp (he j hj) h hu
    exact ⟨u,hu,by simpa [replace,this] using hn⟩
  have hit (c : ↥(many E b (insert i S))) : (fun u : D => c.val u.val) ∈ T := by
    obtain ⟨u,hu,hn⟩ := mem_many.mp c.2 i (mem_insert_self _ _)
    exact mem_erase.mpr ⟨fun h => hn (congrFun h ⟨u,hu⟩),mem_univ _⟩
  let f : ↥(many E b (insert i S)) × (D → Bool) → ↥(many E b S) × T :=
    fun p => (⟨replace p.1 p.2, keep _ _⟩,⟨_,hit p.1⟩)
  have hf : Injective f := by
    rintro ⟨c,r⟩ ⟨d,s⟩ h
    have h1 : replace c r = replace d s := congrArg (fun p => p.1.val) h
    have h2 : (fun u : D => c.val u.val) = (fun u : D => d.val u.val) :=
      congrArg (fun p => p.2.val) h
    have heq : c = d := by
      ext u
      by_cases hu : u ∈ D
      · exact congrFun h2 ⟨u,hu⟩
      · simpa [replace,hu] using congrFun h1 u
    have hr : r = s := by
      ext u
      simpa [replace,u.property] using congrFun h1 u.val
    rw [heq,hr]
  have hh := Fintype.card_le_of_injective _ hf
  simpa [T,D,Fintype.card_fun,card_erase_of_mem] using hh

def prob (h : ℕ) := 1 - ((2:ℝ)^h)⁻¹

lemma prob_mem (h : ℕ) : 0 ≤ prob h ∧ prob h < 1 := by
  unfold prob
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))),by
    exact sub_lt_self _ (by positivity)⟩

theorem rectangle (E : I → Finset U) (b : Bool) (h : ℕ) (S : Finset I)
    (hd : ∀ i j, i ≠ j → Disjoint (E i) (E j)) (hE : ∀ i, (E i).card ≤ h) :
    ((many E b S).card : ℝ) ≤ (Fintype.card (U → Bool) : ℝ) * (prob h)^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [many]
  | @insert i s hi ih =>
    have hn : 1 ≤ 2^(E i).card := Nat.one_le_pow _ _ (by decide)
    have m := step E b s i (fun j hj => hd i j (by rintro rfl; contradiction))
    have hm := Nat.cast_le (α := ℝ) |>.mpr m
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hn] at hm
    push_cast at hm
    rw [card_insert_of_notMem hi,pow_succ,←mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (prob_mem h).1)
    have hprob : prob (E i).card ≤ prob h := by
      unfold prob
      gcongr
      · norm_num
      · exact hE i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hprob (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(E i).card by positivity)
    unfold prob
    rw [mul_assoc,sub_mul,inv_mul_cancel₀ (by positivity),one_mul]
    exact hm
end
end CDV
#print axioms CDV.rectangle
