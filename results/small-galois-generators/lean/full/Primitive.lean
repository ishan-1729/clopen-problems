import Rigidity
import Collision
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-!
A prime over two separates the roots of the Selmer polynomial. Applying rigidity to
that reduction detects the stabilizer in a Galois field with full permutation action.
-/
namespace Amoroso
open Equiv NumberField IntermediateField
open scoped NumberField IntermediateField

theorem mod_two (K : Type) [Field K] [NumberField K] :
    ∃ (P : Ideal (𝓞 K)), P.IsMaximal ∧ Ideal.Quotient.mk P 2 = 0 := by
  let p : Ideal ℤ := Ideal.span {2}
  have hp : p.IsPrime := (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two
  have h₂ : (2 : ℤ) ∈ p := Ideal.subset_span (Set.mem_singleton _)
  have hmax := hp.isMaximal (by intro h; rw [h] at h₂; exact two_ne_zero h₂)
  obtain ⟨P,hP,hPp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p
  refine ⟨P,hP,Ideal.Quotient.eq_zero_iff_mem.mpr ?_⟩
  simpa only [← one_add_one_eq_two, map_add, map_one] using (Ideal.mem_of_liesOver P p 2).mp h₂

private theorem inj_mod_two {I R k : Type*} [CommRing R] [IsDomain R] [Field k]
    {n : ℕ} (hn : 2 ≤ n) (x : I → R) (hx : ∀ i, x i ^ n = x i + 1)
    (hi : Function.Injective x) (f : R →+* k) (hf : f 2 = 0) :
    Function.Injective (f ∘ x) := by
  intro i j he
  by_contra hij
  obtain ⟨_,hn0,hn1⟩ := collision f hn (hx i) (hx j) (hi.ne hij) he
  have ht : (2 : k) = 0 := by simpa only [← one_add_one_eq_two, map_add, map_one] using hf
  have h : (n : k) = ((n%2 : ℕ) : k) := by
    simpa [ht] using (congrArg (Nat.cast : ℕ → k) (Nat.mod_add_div n 2)).symm
  rcases (by omega : n%2 = 0 ∨ n%2 = 1) with h'|h'
  · exact hn0 (by rw [h, h', Nat.cast_zero])
  · exact hn1 (by rw [h, h', Nat.cast_one])

variable {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I]

theorem act_gen (x : I → 𝓞 K) (e : Gal(K/ℚ) ≃* Perm I)
    (he : ∀ g : Gal(K/ℚ), ∀ i, g (x i : K) = (x (e g i) : K))
    (a : Fin 4 → I → ℕ) (g : Gal(K/ℚ)) :
    g ((gen a x : 𝓞 K) : K) = ((gen a (x ∘ e g) : 𝓞 K) : K) := by
  let f := algebraMap (𝓞 K) K
  change (g.toAlgHom.toRingHom.comp f) (gen a x) = f (gen a (x ∘ e g))
  rw [map_gen, map_gen]
  exact congrArg (gen a) (funext (he g))

theorem primitive_of_rigid [IsGalois ℚ K] (x : I → 𝓞 K) (e : Gal(K/ℚ) ≃* Perm I)
    (he : ∀ g : Gal(K/ℚ), ∀ i, g (x i : K) = (x (e g i) : K))
    (a : Fin 4 → I → ℕ)
    (hr : ∀ σ : Perm I, (∀ p : Perm I, gen a (x ∘ p ∘ σ) = gen a (x ∘ p)) → σ = 1) :
    ℚ⟮((gen a x : 𝓞 K) : K)⟯ = ⊤ := by
  let L := ℚ⟮((gen a x : 𝓞 K) : K)⟯
  have hb : L.fixingSubgroup = ⊥ := by
    apply bot_unique
    intro g hg
    have hfix : g ((gen a x : 𝓞 K) : K) = ((gen a x : 𝓞 K) : K) :=
      (mem_fixingSubgroup_iff L g).mp hg _ (mem_adjoin_simple_self _ _)
    apply Subgroup.mem_bot.mpr
    apply e.injective
    rw [map_one]
    refine hr (e g) ?_
    intro p
    obtain ⟨u,rfl⟩ := e.surjective p
    apply RingOfIntegers.ext
    have h : ((gen a (x ∘ e (u*g)) : 𝓞 K) : K) = ((gen a (x ∘ e u) : 𝓞 K) : K) := by
      rw [←act_gen x e he a, ←act_gen x e he a]
      change u (g ((gen a x : 𝓞 K) : K)) = _
      rw [hfix]
    rw [map_mul] at h
    exact h
  exact (IsGalois.fixedField_fixingSubgroup L).symm.trans (by rw [hb,fixedField_bot])

theorem primitive_code (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (n : ℕ) (hn : 16 ≤ n) (I : Type) [Fintype I]
    (hc : Fintype.card I = n) (x : I → 𝓞 K) (hx : ∀ i, x i ^ n = x i + 1)
    (hi : Function.Injective x) (e : Gal(K/ℚ) ≃* Perm I)
    (he : ∀ g : Gal(K/ℚ), ∀ i, g (x i : K) = (x (e g i) : K)) :
    ∃ (q : ℕ) (a : Fin 4 → I → ℕ), q^4 ≤ 16*n ∧ (∀ i j, a i j < q) ∧
      ℚ⟮((gen a x : 𝓞 K) : K)⟯ = ⊤ := by
  obtain ⟨P,hP,h₂⟩ := mod_two K
  let := Ideal.Quotient.field P
  have hn' : 2 ≤ n := by omega
  obtain ⟨q,a,hq,ha,hr⟩ := exists_gen n hn hc x (Ideal.Quotient.mk P) h₂
    (inj_mod_two hn' x hx hi _ h₂) (fun i ↦ red_ne_zero _ hn' (hx i))
  exact ⟨q,a,hq,ha,primitive_of_rigid x e he a hr⟩

end Amoroso
