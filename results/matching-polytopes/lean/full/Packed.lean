import Encoding
import Mathlib.Data.Fin.VecNotation

namespace LS
open TrivSqZeroExt

private lemma good_mul (a b : D) : goodD (dmul a b) :=
  ⟨Nat.mod_lt _ positive_mod, Nat.mod_lt _ positive_mod⟩

theorem packed_good (t : ℕ) : goodD (packed t) :=
  ⟨Nat.mod_lt _ positive_mod, Nat.mod_lt _ positive_mod⟩

private lemma decode_mul (a b : D) : decode (dmul a b) = decode a * decode b := by
  apply TrivSqZeroExt.ext <;>
    simp only [fst_mul,DualNumber.snd_mul] <;>
    simp only [decode,dmul,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_add,fst,snd]

private lemma decode_add (a b : D) : decode (dadd a b) = decode a + decode b := by
  apply TrivSqZeroExt.ext <;>
    simp only [fst_add,snd_add] <;>
    simp only [decode,dadd,ZMod.natCast_mod,Nat.cast_add,fst,snd]

private lemma decode_sub (a b : D) (hb : goodD b) : decode (dsub a b) = decode a - decode b := by
  have h₁ := hb.1.le.trans (Nat.le_add_left modulus a.1)
  have h₂ := hb.2.le.trans (Nat.le_add_left modulus a.2)
  apply TrivSqZeroExt.ext <;>
    simp only [fst_sub,snd_sub] <;>
    simp only [decode,dsub,ZMod.natCast_mod,Nat.cast_sub h₁,Nat.cast_sub h₂,
      Nat.cast_add,ZMod.natCast_self,add_zero,fst,snd]

private lemma decode_cross (a b c d : D) :
    decode (cross a b c d) = decode a * decode b - decode c * decode d := by
  unfold cross
  rw [decode_sub _ _ (good_mul _ _),decode_mul,decode_mul]

theorem decode_det {a b c : Triple}
    (_ha : goodD a.1 ∧ goodD a.2.1 ∧ goodD a.2.2)
    (_hb : goodD b.1 ∧ goodD b.2.1 ∧ goodD b.2.2)
    (_hc : goodD c.1 ∧ goodD c.2.1 ∧ goodD c.2.2) :
    decode (det a b c) =
      (Matrix.of ![![decode a.1, decode a.2.1, decode a.2.2],
        ![decode b.1, decode b.2.1, decode b.2.2],
        ![decode c.1, decode c.2.1, decode c.2.2]]).det := by
  unfold det
  rw [decode_add, decode_sub _ _ (good_mul _ _),Matrix.det_fin_three]
  simp [decode_mul,decode_cross]
  ring

end LS
