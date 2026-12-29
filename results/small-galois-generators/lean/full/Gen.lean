import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
A four-column code with coefficients 1, 2, 4, 8.
-/

namespace Amoroso

variable {I R S : Type*} [Fintype I] [CommRing R] [CommRing S]

def mon (a : I → ℕ) (x : I → R) : R :=
  ∏ i, x i ^ a i

def gen (a : Fin 4 → I → ℕ) (x : I → R) : R :=
  mon (a 0) x + 2 * (mon (a 1) x + 2 * (mon (a 2) x + 2 * mon (a 3) x))

theorem map_mon (f : R →+* S) (a : I → ℕ) (x : I → R) :
    f (mon a x) = mon a (f ∘ x) := by
  simp [mon, map_prod]

theorem map_gen (f : R →+* S) (a : Fin 4 → I → ℕ) (x : I → R) :
    f (gen a x) = gen a (f ∘ x) := by
  simp only [gen, map_mon, map_add, map_mul, ← one_add_one_eq_two, map_one]

end Amoroso
