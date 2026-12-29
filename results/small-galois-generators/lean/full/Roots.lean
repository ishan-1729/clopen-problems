import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Polynomial.Selmer
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Tactic.ComputeDegree

namespace Amoroso
open NumberField Polynomial
noncomputable section

def sel (n : ℕ) : ℚ[X] := X^n-X-1
abbrev SF (n : ℕ) := (sel n).SplittingField
abbrev Idx (n : ℕ) := (sel n).rootSet (SF n)
variable {n : ℕ}

instance nf (n : ℕ) : NumberField (SF n) := by constructor
theorem irr (hn : 2 ≤ n) : Irreducible (sel n) :=
  Polynomial.X_pow_sub_X_sub_one_irreducible_rat (by omega)

theorem deg (hn : 2 ≤ n) : (sel n).natDegree = n := by
  unfold sel
  compute_degree!
  all_goals first | omega | split_ifs <;> first | omega | rfl | norm_num

theorem size (hn : 2 ≤ n) : Fintype.card (Idx n) = n := by
  classical
  simp_rw [Idx,rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup, ← Splits.natDegree_eq_card_roots, natDegree_map, deg hn]
  · exact SplittingField.splits _
  · exact nodup_roots ((separable_map (algebraMap ℚ (SF n))).mpr (irr hn).separable)

theorem eqn (i : Idx n) : (i.1 : SF n) ^ n = i.1 + 1 := by
  have e := (mem_rootSet.mp i.2).2
  simp [sel] at e
  exact (sub_eq_iff_eq_add'.mp (sub_eq_zero.mp e))

def root (hn : 2 ≤ n) (i : Idx n) : 𝓞 (SF n) := by
  refine ⟨i.1, ⟨(X^n-X-1:ℤ[X]),?_,?_⟩⟩
  · monicity!
    all_goals first | omega | split_ifs <;> first | omega | rfl
  · simp [eqn]

theorem root_inj (hn : 2 ≤ n) : Function.Injective (root hn) :=
  fun _ _ e => Subtype.ext (congrArg (fun x : 𝓞 (SF n) => (x : SF n)) e)

theorem root_eq (hn : 2 ≤ n) (i : Idx n) : root hn i ^ n = root hn i + 1 := by
  apply Subtype.ext
  change (algebraMap (𝓞 (SF n)) (SF n)) (root hn i ^ n) = (algebraMap (𝓞 (SF n)) (SF n)) (root hn i + 1)
  rw [map_pow,map_add,map_one]
  exact eqn i
end
end Amoroso
