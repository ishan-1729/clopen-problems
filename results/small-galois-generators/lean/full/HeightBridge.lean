import SelmerHeight
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Amoroso
open NumberField

/-- Absolute logarithmic Weil height of an algebraic integer. At every
finite place an integral element has absolute value at most one. -/
noncomputable def intHeight {K : Type} [Field K] [NumberField K] (α : 𝓞 K) : ℝ :=
  (∑ σ : K →ₐ[ℚ] ℂ, Real.log (max 1 ‖σ (α : K)‖)) / Fintype.card (K →ₐ[ℚ] ℂ)

/-- Normality identifies every complex embedding with the fixed embedding
composed with a unique automorphism. Full symmetry then gives the precise
permutation average, including multiplicities. -/
theorem height_bridge (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (n : ℕ) (hn : 16 ≤ n) (I : Type) [Fintype I] [DecidableEq I]
    (hc : Fintype.card I = n) (x : I → 𝓞 K)
    (hx : ∀ i, x i ^ n = x i + 1) (hi : Function.Injective x)
    (e : Gal(K/ℚ) ≃* Equiv.Perm I)
    (he : ∀ g : Gal(K/ℚ), ∀ i, g (x i : K) = (x (e g i) : K))
    (q : ℕ) (hq : q^4 ≤ 16*n) (a : Fin 4 → I → ℕ) (ha : ∀ i j, a i j < q) :
    intHeight (gen a x : 𝓞 K) ≤ 500 := by
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let : Algebra K ℂ := φ.toRingHom.toAlgebra
  let : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  let ρ : 𝓞 K →+* ℂ := φ.toRingHom.comp (algebraMap (𝓞 K) K)
  let z (i : I) := ρ (x i)
  have hz (i : I) : z i ^ n = z i + 1 := by
    unfold z
    rw [←map_pow,hx,map_add,map_one]
  have hzi : Function.Injective z :=
    (φ.injective.comp RingOfIntegers.coe_injective).comp hi
  let E := (Normal.algHomEquivAut ℚ ℂ K).symm
  have heval (g : Gal(K/ℚ)) :
      (E g) ((gen a x : 𝓞 K) : K) = gen a (z ∘ e g) := by
    let f : 𝓞 K →+* ℂ := (φ.toRingHom.comp g.toAlgHom.toRingHom).comp (algebraMap (𝓞 K) K)
    change f (gen a x) = _
    rw [map_gen]
    congr 1
    funext i
    change φ (g (x i : K)) = φ (x (e g i) : K)
    rw [he]
  let P := e.toEquiv.symm.trans E
  have hsum : (∑ σ : K →ₐ[ℚ] ℂ, Real.log (max 1 ‖σ ((gen a x : 𝓞 K) : K)‖)) =
      ∑ p : Equiv.Perm I, Real.log (max 1 ‖gen a (z ∘ p)‖) := by
    symm
    refine Fintype.sum_equiv P _ _ ?_
    intro p
    change Real.log (max 1 ‖gen a (z ∘ p)‖) =
      Real.log (max 1 ‖E (e.symm p) ((gen a x : 𝓞 K) : K)‖)
    rw [heval,e.apply_symm_apply]
  unfold intHeight
  rw [hsum,←Fintype.card_congr P,div_le_iff₀ (by positivity)]
  exact selmer_gen_bound n q hn hc hq a ha z hz hzi

#print axioms height_bridge
end Amoroso
