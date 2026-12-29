import Core
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bits

namespace LS
open Finset

private theorem below (b : ℕ) (f : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, f i < b) :
    (∑ i ∈ range n, b ^ i * f i) < b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    calc
      _ < b ^ n + b ^ n * f n := Nat.add_lt_add_right (ih fun i hi => h i (by omega)) _
      _ = b ^ n * (f n + 1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (h n (by omega))

private theorem top_digit (b m n : ℕ) (hb : 0 < b) (hm : m = b^(n+1)) (hn : n ≠ 0)
    (f : ℕ → ℕ) (hf : ∀ i ≤ n, f i < b) (a c u : ℕ) (hc : c < m)
    (h : -(c : ZMod m) = (a : ZMod m) *
      ∑ i ∈ range (n+1), if i = 0 then 0 else (b : ZMod m)^i * (f i : ZMod m))
    (hu : u*a % m = 1) :
    (u * (m-c)) % m / b^n = f n := by
  let g := fun i => if i = 0 then 0 else f i
  have hg : ∀ i ≤ n, g i < b := by
    intro i hi
    dsimp only [g]; split
    · exact hb
    · exact hf i hi
  have htop : (∑ i ∈ range (n+1), b^i * g i) < m := hm.symm ▸ below b g (n+1)
    (fun i hi => hg i (by omega))
  have hu' : (u : ZMod m) * a = 1 := by
    rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    have h1 := Nat.mod_lt (u*a) (show 0 < m by omega)
    rw [hu] at h1
    exact hu.trans (Nat.mod_eq_of_lt h1).symm
  have hs : ((u * (m-c) : ℕ) : ZMod m) =
      ((∑ i ∈ range (n+1), b^i * g i : ℕ) : ZMod m) := by
    rw [Nat.cast_mul,Nat.cast_sub hc.le,ZMod.natCast_self,zero_sub,h,←mul_assoc,hu',one_mul,
      Nat.cast_sum]
    refine sum_congr rfl (fun i _ => ?_)
    dsimp only [g]
    split <;> simp
  have he := congrArg ZMod.val hs
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt htop, sum_range_succ] at he
  rw [he, Nat.add_mul_div_left _ _ (pow_pos hb n), Nat.div_eq_of_lt (below b g n
    (fun i hi => hg i hi.le)), Nat.zero_add]
  simp [g,hn]

theorem digits (f : ℕ → ℕ) (hf : ∀ i ≤ 104, f i < base) (D : LS.D) (hd : D.2 < modulus)
    (h : -(D.2 : ZMod modulus) = (D.1 : ZMod modulus) *
      ∑ i ∈ range (104+1), if i = 0 then 0 else (base : ZMod modulus)^i * (f i : ZMod modulus))
    {count : ℕ}
    (hv : (let u := LS.inv D.1 7
           ((u*D.1)%modulus == 1) && (((u*(modulus-D.2))%modulus) >>> (104*k) == count)) = true) :
    f 104 = count := by
  let u := LS.inv D.1 7
  change ((u*D.1%modulus == 1) && (((u*(modulus-D.2))%modulus) >>> (104*k) == count)) = true at hv
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hv
  have hb : base = 2^k := by rw [base,Nat.shiftLeft_eq,Nat.one_mul]
  have hm : modulus = base^(104+1) := by
    rw [modulus,Nat.shiftLeft_eq,Nat.one_mul,hb,← Nat.pow_mul,Nat.mul_comm k]
  have hh := top_digit base modulus 104 (hb.symm ▸ Nat.two_pow_pos k) hm (by decide)
    f hf D.1 D.2 u hd h hv.1
  rw [← hh, ← hv.2, Nat.shiftRight_eq_div_pow, hb, ← Nat.pow_mul, Nat.mul_comm k]

end LS
