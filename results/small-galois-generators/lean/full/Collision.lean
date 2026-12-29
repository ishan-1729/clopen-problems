import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Amoroso
open Polynomial
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] {n : ℕ}
variable {x y z : R}

lemma double_factor (hx : x^n = x+1) (hy : y^n = y+1) (hne : x ≠ y) :
    ∃ q : R[X], X^n - X - 1 = (X - C x) * ((X - C y) * q) := by
  have e : IsRoot (X^n - X - 1) x := by simp [IsRoot, hx]
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr e
  have e' : IsRoot p y := by
    have : eval y (X^n - X - 1) = 0 := by simp [hy]
    rw [hp,eval_mul,eval_sub,eval_X,eval_C] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne.symm)
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr e'
  exact ⟨q,by rw [hp,hq]⟩

lemma collision (f : R →+* k) (hn : 2 ≤ n)
    (hx : x^n = x+1) (hy : y^n = y+1) (hne : x ≠ y) (h : f x = f y) :
    (n : k) * (f x + 1) = f x ∧ (n : k) ≠ 0 ∧ (n : k) ≠ 1 := by
  obtain ⟨q,hq⟩ := double_factor hx hy hne
  have hq' := congrArg (Polynomial.map f) hq
  simp only [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,Polynomial.map_pow,
    Polynomial.map_mul,map_C,← h] at hq'
  have hd := congrArg (fun p : k[X] => eval (f x) (derivative p)) hq'
  simp [derivative_X_pow,derivative_mul] at hd
  have he : (n:k) * f x ^ (n-1) = 1 := sub_eq_zero.mp hd
  have hp : f x ^ n = f x + 1 := by simpa using congrArg f hx
  have hm : (n:k) * (f x + 1) = f x := by
    rw [←hp,show f x ^ n = f x ^ (n-1) * f x by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    rw [←mul_assoc,he,one_mul]
  exact ⟨hm,left_ne_zero_of_mul_eq_one he,by intro h'; simp [h'] at hm⟩

omit [IsDomain R] in
lemma red_ne_zero (f : R →+* k) (hn : 2 ≤ n) (hx : x^n = x+1) : f x ≠ 0 := by
  have hp : f x ^ n = f x + 1 := by simpa using congrArg f hx
  intro h
  simp [h,zero_pow (by omega : n ≠ 0)] at hp

lemma no_triple (f : R →+* k) (hn : 2 ≤ n)
    (hx : x^n = x+1) (hy : y^n = y+1) (hz : z^n = z+1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h : f x = f y) (e : f x = f z) : False := by
  obtain ⟨_,hn0,hn1⟩ := collision f hn hx hy hxy h
  obtain ⟨q,hq⟩ := double_factor hx hy hxy
  have e' : IsRoot q z := by
    have : eval z (X^n - X - 1) = 0 := by simp [hz]
    rw [hq,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C] at this
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
      (sub_ne_zero.mpr hxz.symm))).resolve_left (sub_ne_zero.mpr hyz.symm)
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr e'
  rw [hp] at hq
  have hq' := congrArg (Polynomial.map f) hq
  simp only [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,Polynomial.map_pow,
    Polynomial.map_mul,map_C,← h,← e] at hq'
  have hd := congrArg (fun p : k[X] => eval (f x) (derivative (derivative p))) hq'
  have hm : ((n-1:ℕ) : k) ≠ 0 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    exact sub_ne_zero.mpr hn1
  simp [derivative_X_pow,derivative_mul,hm,hn0,red_ne_zero f hn hx] at hd

lemma perm_swap {I : Type*} [DecidableEq I] (r : I → R) (hi : Function.Injective r)
    (f : R →+* k) (hn : 2 ≤ n) (hr : ∀ i, (r i)^n = r i+1)
    (σ : Equiv.Perm I) (hσ : σ ≠ 1) (h : ∀ i, f (r (σ i)) = f (r i)) :
    σ.IsSwap := by
  obtain ⟨i,hni : σ i ≠ i⟩ := Function.ne_iff.mp (show (⇑σ : I → I) ≠ ⇑(1 : Equiv.Perm I) from
    fun e => hσ (Equiv.ext (congrFun e)))
  obtain ⟨h0,_,h1⟩ := collision f hn (hr i) (hr (σ i)) (hi.ne hni.symm) (h i).symm
  have fix : ∀ j, j ≠ i → j ≠ σ i → σ j = j := by
    intro j hji hjs
    by_contra hnj
    have eq := (collision f hn (hr j) (hr (σ j)) (hi.ne (Ne.symm hnj)) (h j).symm).1
    have he : f (r i) = f (r j) := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show ((n:k)-1) * (f (r i)-f (r j)) = 0 by
        linear_combination h0 - eq)).resolve_left (sub_ne_zero.mpr h1)
    exact no_triple f hn (hr i) (hr (σ i)) (hr j) (hi.ne hni.symm)
      (hi.ne hji.symm) (hi.ne hjs.symm) (h i).symm he
  have hsi : σ (σ i) = i := by
    by_contra hne
    exact σ.injective.ne hni (σ.injective (fix _ hne (σ.injective.ne hni)))
  refine ⟨σ i,i,hni,?_⟩
  ext j
  rw [Equiv.swap_apply_def]
  split_ifs with h' h''
  · exact h' ▸ hsi
  · rw [h'']
  · exact fix j h'' h'

end Amoroso
