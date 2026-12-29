import Counts

namespace LS
/-- Binomial coefficient, factorial and scaled alternating sum, in that order. -/
def accum (f : List Nat) : Nat → Nat × Nat × Int
  | 0 => (1,1,0)
  | n+1 =>
    let x := accum f n
    let b := x.1 * (520 - n) / (n+1)
    let a : Int := (-1 : Int)^(520-(n+1)) * (b : Int)
    (b, (n+1)*x.2.1, ((n+1 : Nat) : Int)*x.2.2 +
      a*x.2.1*((f[n+1]! : Int) - (f[0]! : Int)))

set_option maxRecDepth 100000 in
theorem sign_test : 88 * ((accum counts 520).2.1 : Int) < (accum counts 520).2.2 ∧
    (accum counts 520).2.2 < 89 * ((accum counts 520).2.1 : Int) := by decide +kernel

end LS
