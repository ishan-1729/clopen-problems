import Gen
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-!
The reduction of the four-column code detects its first column. Full permutation symmetry
and a root count show that the column is preserved before reduction as well. Cancelling
and iterating detects the whole code.
-/

namespace Amoroso

open Finset Equiv Polynomial

variable {I k R : Type*} [Fintype I] [Field k] [CommRing R]

private theorem pow_card_le (x : I → k) (hx : Function.Injective x)
    {d : ℕ} (hd : 0 < d) (c : k) (h : ∀ i, x i ^ d = c) : Fintype.card I ≤ d := by
  classical
  have hs : (univ.image x).val ≤ ((X : k[X]) ^ d - C c).roots := by
    refine val_le_iff_val_subset.mpr ?_
    intro a ha
    change a ∈ univ.image x at ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    rw [mem_roots (X_pow_sub_C_ne_zero hd c)]
    simp [Polynomial.IsRoot, h i]
  have hh := (Multiset.card_le_card hs).trans (card_roots_X_pow_sub_C hd c)
  simpa only [Finset.card_val, card_image_of_injective _ hx, card_univ] using hh

private theorem pair_product {i j : I} (hij : i ≠ j) (u v : I → k)
    (hu : ∀ t, u t ≠ 0) (he : (∏ t, u t) = ∏ t, v t)
    (hout : ∀ t, t ≠ i → t ≠ j → u t = v t) : u i * u j = v i * v j := by
  classical
  have hj : j ∈ (univ.erase i : Finset I) := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  let s := (univ.erase i).erase j
  have hs : ∏ t ∈ s, u t = ∏ t ∈ s, v t := by
    refine prod_congr rfl (fun t ht ↦ ?_)
    exact hout t (mem_erase.mp (mem_erase.mp ht).2).1 (mem_erase.mp ht).1
  rw [← univ.mul_prod_erase u (mem_univ i), ← univ.mul_prod_erase v (mem_univ i),
    ← mul_prod_erase _ u hj, ← mul_prod_erase _ v hj, ← hs, ← mul_assoc,
    ← mul_assoc] at he
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun t _ ↦ hu t) he

private theorem swapped (x : I → k) (h0 : ∀ t, x t ≠ 0) (a b : I → ℕ)
    (he : ∀ p : Perm I, mon a (x ∘ p) = mon b (x ∘ p)) (i j : I) (hij : i ≠ j)
    (p : Perm I) :
    x (p i) ^ (a i + b j) * x (p j) ^ (b i + a j) =
      x (p i) ^ (b i + a j) * x (p j) ^ (a i + b j) := by
  classical
  let w := (swap i j).trans p
  let u (t : I) := x (p t) ^ a t * x (w t) ^ b t
  let v (t : I) := x (p t) ^ b t * x (w t) ^ a t
  have hu (t : I) : u t ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (h0 _)) (pow_ne_zero _ (h0 _))
  have huv : (∏ t, u t) = ∏ t, v t := by
    unfold u v
    rw [prod_mul_distrib, prod_mul_distrib]
    exact congrArg₂ (· * ·) (he p) (he w).symm
  have hout (t : I) (hi : t ≠ i) (hj : t ≠ j) : u t = v t := by
    simp only [u, v, w, trans_apply, swap_apply_of_ne_of_ne hi hj]
    exact mul_comm _ _
  have hp := pair_product hij u v hu huv hout
  simp only [u, v, w, trans_apply, swap_apply_left, swap_apply_right] at hp
  simp only [pow_add]
  convert hp using 1 <;> ring

theorem mon_separates (x : I → k) (hinj : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) (a b : I → ℕ) (hs : ∑ i, a i = ∑ i, b i)
    (hb : ∀ i j, a i + b j < Fintype.card I)
    (he : ∀ p : Perm I, mon a (x ∘ p) = mon b (x ∘ p)) : a = b := by
  classical
  have hn (i j : I) (hi : b i < a i) (hj : a j < b j) : False := by
    have hij : i ≠ j := by rintro rfl; omega
    let d := a i + b j - (b i + a j)
    have hd : 0 < d := by unfold d; omega
    have hlt : d < Fintype.card I := (Nat.sub_le _ _).trans_lt (hb _ _)
    apply (not_le_of_gt hlt)
    refine pow_card_le x hinj hd (x i ^ d) ?_
    intro t
    by_cases ht : t = i
    · rw [ht]
    have hu := swapped x h0 a b he i j hij (swap j t)
    have hd' : a i + b j = d + (b i + a j) := by unfold d; omega
    rw [swap_apply_of_ne_of_ne hij (Ne.symm ht), swap_apply_left, hd', pow_add, pow_add] at hu
    symm
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (b i + a j) (h0 i))
      (pow_ne_zero (b i + a j) (h0 t)))
    convert hu using 1 <;> ring
  have hle (i : I) : a i ≤ b i := by
    by_contra! h
    have hl (j : I) (_ : j ∈ univ) : b j ≤ a j := le_of_not_gt (hn i j h)
    exact (sum_lt_sum hl ⟨i, mem_univ _, h⟩).ne hs.symm
  funext i
  exact le_antisymm (hle i) (le_of_not_gt fun h ↦
    (sum_lt_sum (fun j _ ↦ hle j) ⟨i, mem_univ _, h⟩).ne hs)

private theorem mon_perm (a : I → ℕ) (x : I → R) (σ : Perm I) :
    mon a (x ∘ σ) = mon (a ∘ σ.symm) x := by
  refine Fintype.prod_equiv σ _ _ (fun i ↦ ?_)
  simp

variable [IsDomain R] [CharZero R]

private theorem peel (x : I → R) (f : R →+* k) (hf : f 2 = 0)
    (hinj : Function.Injective (f ∘ x)) (h0 : ∀ i, f (x i) ≠ 0)
    (σ : Perm I) (a : I → ℕ) (ha : ∀ i j, a i + a j < Fintype.card I)
    (u : (I → R) → R)
    (h : ∀ p : Perm I, mon a (x ∘ p ∘ σ) + 2 * u (x ∘ p ∘ σ) =
      mon a (x ∘ p) + 2 * u (x ∘ p)) :
    (∀ i, a (σ i) = a i) ∧ ∀ p : Perm I, u (x ∘ p ∘ σ) = u (x ∘ p) := by
  have he : a ∘ σ.symm = a := by
    apply mon_separates (f ∘ x) hinj h0 _ _ (σ.symm.sum_comp a) (fun i j ↦ ha _ _)
    intro p
    have hp := congrArg f (h p)
    simp only [map_add, map_mul, hf, zero_mul, add_zero, map_mon] at hp
    exact (mon_perm a ((f ∘ x) ∘ p) σ).symm.trans hp
  constructor
  · intro i
    simpa using (congrFun he (σ i)).symm
  · intro p
    have hn := h p
    change mon a ((x ∘ p) ∘ σ) + _ = _ at hn
    rw [mon_perm, he] at hn
    exact mul_left_cancel₀ two_ne_zero (add_left_cancel hn)

theorem gen_rigid (x : I → R) (f : R →+* k) (hf : f 2 = 0)
    (hinj : Function.Injective (f ∘ x)) (h0 : ∀ i, f (x i) ≠ 0)
    (a : Fin 4 → I → ℕ) (ha : ∀ i j k, a i j + a i k < Fintype.card I)
    (hs : Function.Injective (fun j i ↦ a i j))
    (σ : Perm I) (h : ∀ p : Perm I, gen a (x ∘ p ∘ σ) = gen a (x ∘ p)) : σ = 1 := by
  obtain ⟨h₀, h₁⟩ := peel x f hf hinj h0 σ (a 0) (ha 0)
    (fun y ↦ mon (a 1) y + 2 * (mon (a 2) y + 2 * mon (a 3) y)) h
  obtain ⟨h₁, h₂⟩ := peel x f hf hinj h0 σ (a 1) (ha 1)
    (fun y ↦ mon (a 2) y + 2 * mon (a 3) y) h₁
  obtain ⟨h₂, h₃⟩ := peel x f hf hinj h0 σ (a 2) (ha 2) (mon (a 3)) h₂
  obtain ⟨h₃, _⟩ := peel x f hf hinj h0 σ (a 3) (ha 3) (fun _ ↦ 0) (by simpa using h₃)
  apply Equiv.ext
  intro j
  apply hs
  funext i
  exact Fin.cases (h₀ j) (fun i ↦ Fin.cases (h₁ j) (fun i ↦
    Fin.cases (h₂ j) (fun i ↦ Fin.cases (h₃ j) (fun i ↦ Fin.elim0 i) i) i) i) i


private theorem parameter (n : ℕ) (hn : 16 ≤ n) :
    ∃ q : ℕ, n ≤ q^4 ∧ q^4 ≤ 16*n ∧ q + q - 2 < n := by
  let d := Nat.sqrt (Nat.sqrt n)
  have hd : 2 ≤ d :=
    Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hn)
  have h₁ : d^4 ≤ n := by
    rw [show d^4 = (d^2)^2 by ring]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) _).trans (Nat.sqrt_le' _)
  have h₂ : n < (d+1)^4 := by
    rw [show (d+1)^4 = ((d+1)^2)^2 by ring]
    exact Nat.sqrt_lt'.mp (Nat.sqrt_lt'.mp (Nat.lt_succ_self _))
  refine ⟨d+1, h₂.le, ?_, ?_⟩
  · calc
      (d+1)^4 ≤ (2*d)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 16 * d^4 := by ring
      _ ≤ 16 * n := Nat.mul_le_mul_left _ h₁
  · have h₃ : 8*d ≤ d^4 := by
      rw [show d^4 = d^3*d by ring]
      exact Nat.mul_le_mul_right d (Nat.pow_le_pow_left hd 3)
    omega

/-- For every sufficiently long list of roots separated and nonzero modulo 2,
there is a four-column code of fourth-root scale with trivial stabilizer under
the full symmetric group acting on the roots. -/
theorem exists_gen (n : ℕ) (hn : 16 ≤ n) (hc : Fintype.card I = n)
    (x : I → R) (f : R →+* k) (hf : f 2 = 0)
    (hinj : Function.Injective (f ∘ x)) (h0 : ∀ i, f (x i) ≠ 0) :
    ∃ (q : ℕ) (a : Fin 4 → I → ℕ), q^4 ≤ 16*n ∧ (∀ i j, a i j < q) ∧
      ∀ σ : Perm I, (∀ p : Perm I, gen a (x ∘ p ∘ σ) = gen a (x ∘ p)) → σ = 1 := by
  obtain ⟨q, hq, hq', hq''⟩ := parameter n hn
  have hcard : Fintype.card I ≤ Fintype.card (Fin 4 → Fin q) := by
    simpa [hc, Fintype.card_fun] using hq
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let a (i : Fin 4) (j : I) := (e j i).val
  have ha (i : Fin 4) (j : I) : a i j < q := (e j i).isLt
  refine ⟨q, a, hq', ha, gen_rigid x f hf hinj h0 a ?_ ?_⟩
  · intro i j k
    have := ha i j
    have := ha i k
    omega
  · intro j k h
    apply e.injective
    funext i
    exact Fin.ext (congrFun h i)

end Amoroso
