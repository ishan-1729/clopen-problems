import Bound
import Encode
import Resolvent
import Digits

namespace LS

theorem count_of_valid (t count : ℕ) (ht : t ≤ 520) (hv : valid t count = true)
    (hd : (packed t).2 < modulus)
    (he : decode (packed t) = ((B t).map (Int.cast : ℤ → U) -
      zz • (LS.R t).map (Int.cast : ℤ → U)).det) :
    (K t ^ 104).trace = count := by
  have hx : (base : Z) ^ (104 + 1) = 0 := by
    have hm : modulus = base ^ (104+1) := by
      rw [modulus,base,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.one_mul,
        ←Nat.pow_mul,Nat.mul_comm k]
    rw [←Nat.cast_pow,←hm]
    exact ZMod.natCast_self _
  refine digits (fun i => (K t ^ i).trace) (fun i hi => trace_bound t i ht hi) (packed t) hd ?_ hv
  change -(decode (packed t)).snd = (decode (packed t)).fst * _
  rw [he]
  exact resolvent t 104 (base:Z) hx

end LS
