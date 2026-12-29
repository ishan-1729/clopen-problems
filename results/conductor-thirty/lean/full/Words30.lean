import Root30
import StepWords

/-! The ordinary period counts exactly the vanishing sums of ordered
thirtieth roots, including repetitions and the empty word. -/
namespace C30
noncomputable section
open Finset
open scoped Classical

namespace Root
theorem root_steps {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 30) {n : ℕ} (g : Fin n → Move) :
    (∑ a, step (g a)) = 0 ↔ (∑ a, ζ ^ (code (g a)).val) = 0 := by
  have he : (∑ a, ζ ^ (code (g a)).val) = value (weight g) ζ := by
    rw [show (∑ a, ζ ^ (code (g a)).val) = ∑ a, value (digit (code (g a)).val) ζ from
      sum_congr rfl fun a _ => (value_digit hζ _).symm]
    simp only [value, weight, Int.cast_sum, sum_mul]
    rw [sum_comm]
  rw [weight_zero,he]
  constructor
  · intro hw
    simp only [value,hw,Int.cast_zero,zero_mul,sum_const_zero]
  · exact independent hζ (weight g)
end Root

theorem period_roots (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 30) (n : ℕ) :
    PowerSeries.coeff n period = ((Finset.univ.filter
      (fun g : Fin n → Fin 30 => ∑ i, ζ ^ (g i).val = 0)).card : ℚ) := by
  rw [period,PowerSeries.coeff_mk,Root.walk_words,Finset.card_filter]
  refine congrArg (fun x : ℕ => (x : ℚ)) ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) Root.enc) _ _ ?_
  intro g
  rw [zero_add]
  change (if (∑ a, step (g a)) = 0 then 1 else 0 : ℕ) =
    if (∑ i, ζ ^ (Root.code (g i)).val) = 0 then 1 else 0
  simp only [Root.root_steps hζ g]

/-- Ordinary generating series for ordered vanishing words. -/
def rootSeries (ζ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ((Finset.univ.filter
    (fun g : Fin n → Fin 30 => ∑ i, ζ ^ (g i).val = 0)).card : ℂ)

theorem period_map (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 30) :
    PowerSeries.map (algebraMap ℚ ℂ) period = rootSeries ζ := by
  ext n
  rw [PowerSeries.coeff_map,period_roots ζ hζ,rootSeries,PowerSeries.coeff_mk,map_natCast]

end
end C30
