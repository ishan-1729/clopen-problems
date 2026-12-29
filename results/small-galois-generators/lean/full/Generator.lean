import Primitive
import HeightBridge

namespace Amoroso
open Equiv NumberField
open scoped NumberField IntermediateField

/-- A full permutation action on the Selmer roots furnishes one algebraic integer
generating the entire Galois field with a uniform absolute height bound. -/
theorem integral_generator (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (n : ℕ) (hn : 16 ≤ n) (I : Type) [Fintype I] [DecidableEq I]
    (hc : Fintype.card I = n) (x : I → 𝓞 K) (hx : ∀ i, x i ^ n = x i + 1)
    (hi : Function.Injective x) (e : Gal(K/ℚ) ≃* Perm I)
    (he : ∀ g : Gal(K/ℚ), ∀ i, g (x i : K) = (x (e g i) : K)) :
    ∃ α : 𝓞 K, ℚ⟮(α : K)⟯ = ⊤ ∧ intHeight α ≤ 500 := by
  obtain ⟨q,a,hq,ha,hgen⟩ := primitive_code K n hn I hc x hx hi e he
  exact ⟨gen a x, hgen, height_bridge K n hn I hc x hx hi e he q hq a ha⟩

#print axioms integral_generator

end Amoroso
