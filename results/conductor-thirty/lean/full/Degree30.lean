import Transfer
import DUnit
namespace C30
open Polynomial Finset Cyclovariety.AnnihilatorDescent Cyclovariety.ConductorThirty
noncomputable section
def fc : ℂ[X] := f.map (algebraMap ℚ ℂ)
theorem fc_separable : fc.Separable := by
  have h : f.Separable := by
    have e : (Bez.d : ℚ) ≠ 0 := by exact_mod_cast Bez.d_ne
    refine ⟨C ((Bez.d : ℚ)⁻¹) * Bez.U, C ((Bez.d : ℚ)⁻¹) * Bez.V, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, Bez.bezout, ← map_mul, inv_mul_cancel₀ e, map_one]
  exact h.map

theorem fc_deg : fc.natDegree = 36 := by
  rw [fc, natDegree_map, f_deg]

open scoped Classical in
def singularities : Finset ℂ := fc.roots.toFinset.image (fun v => v⁻¹)

theorem cardinality : singularities.card = 36 := by
  classical
  unfold singularities
  rw [card_image_of_injective _ inv_injective, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots fc_separable),
    ← (IsAlgClosed.splits fc).natDegree_eq_card_roots,fc_deg]

theorem degree_bound (p : ℂ[X]) (van : ∀ v : ℂ, aeval v f = 0 → p.eval v⁻¹ = 0) (hp : p ≠ 0) :
    36 ≤ p.natDegree := by
  classical
  have hn : fc ≠ 0 := fun h => by have := fc_deg; rw [h,natDegree_zero] at this; contradiction
  have sub : singularities ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset,mem_roots hp]
    apply van v
    rw [aeval_def, ← eval_map]
    exact (mem_roots hn).mp (Multiset.mem_toFinset.mp hv)
  have h := Finset.card_le_card sub
  rw [cardinality] at h
  exact h.trans ((Multiset.toFinset_card_le _).trans (card_roots' p))

theorem nonreal_pair (p : ℂ[X]) (van : ∀ v : ℂ, aeval v f = 0 → p.eval v⁻¹ = 0) :
    ∃ z : ℂ, z.im ≠ 0 ∧ p.eval z = 0 ∧ p.eval (star z) = 0 := by
  obtain ⟨_,_,_,_,u,hu,roots⟩ := complex_roots
  have h := f_at_root (Or.inl ((roots u).mpr (by simp)))
  refine ⟨u⁻¹, ?_, van u h, ?_⟩
  · rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hu.ne') (mt Complex.normSq_eq_zero.mp (f_root_ne h))
  · rw [star_inv₀]
    exact van _ (f_at_root (Or.inl ((roots (star u)).mpr (by simp))))

end
end C30
