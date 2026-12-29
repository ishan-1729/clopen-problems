import CertOrigin
import CertBasis
import CertSlope
import OriginLow
import Weight

noncomputable section
namespace C30
open Pk

private theorem whi (i : I) : w i ≤ 8 := of_decide_eq_true (of_every weight_checked i)

theorem nilpotent : Mcoef 0 ^ 9 = 0 :=
  nil_of_checked whi weight_bound om_checked nil_checked

private theorem slots_valid : Slots := by
  intro i d hd
  have h := of_every (of_every src_checked i) ⟨d, by omega⟩
  simp only [hd, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  exact h

private theorem F_initial (i : I) : Q F i 0 = if i = 0 then 1 else 0 := by
  have h : F i 0 = if i = 0 then 1 else 0 := eq_of_beq (of_every init_checked i)
  simp [Q, h, Int.cast_ite]

theorem low_series (U : I → PowerSeries ℚ) (hs : Scaled U) (hi : Initial U) : Low U :=
  dual_low slots_valid (of_prod basis_checked) U
    (unique_coeff U hs hi nilpotent whi (fun i n => Q F i n) F_initial
      (slope_eq whi weight_bound (of_prod slope_checked)))

end C30
