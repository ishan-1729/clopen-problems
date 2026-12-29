import WoodBridge
import WoodBig
import WoodSmall

namespace Hadwiger
open KtMinor45
variable {V : Type*} [DecidableEq V]

/-- Sum of the degrees inside S, bounded in terms of the largest clique minor on S.
The finite table is used for orders 3 to 49. The quadratic estimate is uniform
starting at order 50. -/
theorem mass_lt_bound (G : SimpleGraph V) (S : Finset V) (h3 : 3 ≤ h G S) :
    mass G S < bound (h G S) * S.card := by
  classical
  let J := G.induce (S : Set V)
  have hcard : Fintype.card (S : Set V) = S.card := Fintype.card_coe _
  have hn := card_pos_of_h G S h3
  by_contra! he
  rw [mass_eq] at he
  let b := h G S
  have hd : (↑(bound b) : ℝ) / 2 ≤ density J := by
    unfold density densOf
    rw [hcard,ite_eq_right (by omega : S.card ≠ 0),le_div_iff₀ (by positivity)]
    have hl : (↑(bound b) : ℝ) * S.card ≤ 2 * eC J := by exact_mod_cast he
    linarith
  have hex : HasKMinor J (b+1) := by
    by_cases hs : b < 50
    · apply finite_minor J b h3 hs
      rw [bound, ite_eq_left hs, Nat.cast_mul, Nat.cast_ofNat] at hd
      linarith
    · rw [bound, ite_eq_right hs] at hd
      exact quadratic_minor J b (by omega) hd
  exact Nat.not_succ_le_self b (wood_le G S hex)

end Hadwiger
