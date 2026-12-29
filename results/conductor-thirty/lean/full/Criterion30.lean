import Force30
import Connection30
namespace C30
open Polynomial

theorem independentCriterion (U : I → PowerSeries ℚ) (hs : Scaled U) (lo : Low U)
    (hw : ∀ i j k, 1+w i < w j+k → N k i j = 0)
    (nilp : Mcoef 0 ^ 9 = 0) (f : ℚ[X]) (E : Mat) (hf : aeval A f = 0)
    (hu : IsUnit (aeval A (derivative f))) (he : E^3=E)
    (hc : Commute A E) (hm : ∃ H, (6:ℕ) • (B + (4:ℕ) • (1 : Mat)) - E = A * H - H * A) :
    Independent U := by
  obtain ⟨s,p,d,⟨g⟩,cv⟩ := reduced U
  apply no_rows g lo cv
  apply forceEmpty g lo cv nilp f E hf hu he hc hm
  intro i
  obtain ⟨hb,top,nxt⟩ := delta_bd hw (g.bounds i) (layer_limit g lo i)
  have h := extract g lo cv i (delta_rel hs (g.rels i)) hb
  rw [top,nxt,delta_zero] at h
  exact h

end C30
