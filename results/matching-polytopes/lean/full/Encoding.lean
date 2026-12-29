import Encode
import Mathlib.Tactic.Ring

/-! The six-term recurrence, encoded as a pair of residues. -/
namespace LS

private lemma nxt_bounded (i : ℕ) : nxt i ≤ 15 := by
  unfold nxt
  split_ifs <;> decide

private lemma slack {M a c e : ℕ} (ha : a < M) (hc : c < M) (he : e < M)
    (i x y z : ℕ) :
    let w := 31*M+x+y+z
    a ≤ w ∧ nxt (i-1)*c ≤ w-a ∧ nxt i*e ≤ w-a-nxt (i-1)*c := by
  intro w
  have h₁ := Nat.mul_le_mul (nxt_bounded (i-1)) hc.le
  have h₂ := Nat.mul_le_mul (nxt_bounded i) he.le
  omega

private lemma cast_bpart (i a b c d e f : ℕ)
    (ha : a < modulus) (hc : c < modulus) (he : e < modulus) :
    (bpart i a b c d e f : Z) =
    (outer (i-2) : Z) * b + (mid i : Z) * d + (outer i : Z) * f -
    a - (nxt (i-1) : Z)*c - (nxt i : Z)*e := by
  have h := slack ha hc he i (outer (i-2)*b) (mid i*d) (outer i*f)
  unfold bpart
  rw [Nat.cast_sub h.2.2, Nat.cast_sub h.2.1, Nat.cast_sub h.1]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]

private lemma cast_rpart (t i c d e : ℕ) (hd : d < modulus) :
    (rpart t i c d e : Z) =
      ((↑(i+t+1 : ℕ) : Z)*c + (↑(i+t+2 : ℕ) : Z)*e + (rm t i : Z) * (-(d : Z))) *
        (base : Z) := by
  unfold base rpart
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd.le,ZMod.natCast_self,zero_sub]

theorem positive_mod : 0 < modulus := by
  rw [modulus,Nat.shiftLeft_eq,one_mul]
  exact Nat.two_pow_pos _

theorem step_good (t i : ℕ) (a b c d e f : D) : goodD (step t i a b c d e f) :=
  ⟨Nat.mod_lt _ positive_mod,Nat.mod_lt _ positive_mod⟩

set_option maxHeartbeats 800000 in
theorem decode_step (t i : ℕ) {a b c d e f : D} (ha : goodD a) (_hb : goodD b)
    (hc : goodD c) (hd : goodD d) (he : goodD e) (_hf : goodD f) :
    decode (step t i a b c d e f) =
      -decode a + (outer (i-2) : U) * decode b +
      (-(nxt (i-1) : U) + zz * (↑(i+t+1 : ℕ) : U)) * decode c +
      ((mid i : U) - zz * (rm t i : U)) * decode d +
      (-(nxt i : U) + zz * (↑(i+t+2 : ℕ) : U)) * decode e +
      (outer i : U) * decode f := by
  apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_neg,TrivSqZeroExt.snd_neg,TrivSqZeroExt.fst_sub,TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.fst_natCast,TrivSqZeroExt.snd_natCast,
      TrivSqZeroExt.fst_mul,DualNumber.snd_mul] <;>
    simp only [decode,step,zz,TrivSqZeroExt.fst,TrivSqZeroExt.snd,ZMod.natCast_mod,
      Nat.cast_add,cast_bpart _ _ _ _ _ _ _ ha.1 hc.1 he.1,
      cast_bpart _ _ _ _ _ _ _ ha.2 hc.2 he.2,cast_rpart _ _ _ _ _ hd.1,
      cast_rpart _ _ _ _ _ hd.2] <;>
    ring

end LS
