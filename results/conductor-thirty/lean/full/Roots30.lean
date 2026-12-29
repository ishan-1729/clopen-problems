import Thirty
import Polynomial30

namespace C30
noncomputable section
open Polynomial Cyclovariety.ConductorThirty
open scoped Polynomial

private def cofactor : ℚ[X] :=
    (-279902143111008337920000000) * X^0 +
    (-1360500109345237201920000000) * X^1 +
    (-2772880952175644636620800000) * X^2 +
    (-3052199808019330770470400000) * X^3 +
    (-1907505856548080619281280000) * X^4 +
    (-590822207677067547059481600) * X^5 +
    (16383747984466146725606400) * X^6 +
    (87359618690844295651370496) * X^7 +
    (32238450975071639968836416) * X^8 +
    (4209198934297784958283968) * X^9 +
    (-520965348522935505382160) * X^10 +
    (-266406976980322221535904) * X^11 +
    (-31064581349124479046744) * X^12 +
    (1659941465202114610992) * X^13 +
    (789901719817284066189) * X^14 +
    (57566874405365400347) * X^15 +
    (-4970009700929118750) * X^16 +
    (-1019747739025616760) * X^17 +
    (-25789191989436597) * X^18 +
    (6247647778269162) * X^19 +
    (505710756990671) * X^20 +
    (-9621881465971) * X^21 +
    (-2706674880140) * X^22 +
    (-66137526749) * X^23 +
    (6167651269) * X^24 +
    (348698634) * X^25 +
    (-3198400) * X^26 +
    (-606952) * X^27 +
    (-8162) * X^28 +
    (337) * X^29 +
    (8) * X^30

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem f_factor : f = criticalValue (X : ℚ[X]) * (X^2-X+7) * cofactor := by
  rw [f_eq]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [show coeffs 0 = -5299947079806942878515200000000 by decide,
    show coeffs 1 = -29210583582152133174881280000000 by decide,
    show coeffs 2 = -69074812872552606617657088000000 by decide,
    show coeffs 3 = -91639137649696307826778483200000 by decide,
    show coeffs 4 = -74793908899561331107961884800000 by decide,
    show coeffs 5 = -38549569143499193976761932416000 by decide,
    show coeffs 6 = -12014241244838264423358353894400 by decide,
    show coeffs 7 = -1481619635016295483487196541440 by decide,
    show coeffs 8 = 694353566510505494445395088064 by decide,
    show coeffs 9 = 569297897809009913076082769472 by decide,
    show coeffs 10 = 218461320348822329789050630928 by decide,
    show coeffs 11 = 43022485280188525921909638816 by decide,
    show coeffs 12 = -374138449841174414474235016 by decide,
    show coeffs 13 = -2342337760206796580894141568 by decide,
    show coeffs 14 = -478935319636493172477391669 by decide,
    show coeffs 15 = -6145085553836464075946903 by decide,
    show coeffs 16 = 11727807675051534489445932 by decide,
    show coeffs 17 = 1520960293385656690294789 by decide,
    show coeffs 18 = -60262240672119552219683 by decide,
    show coeffs 19 = -28508443309470728135020 by decide,
    show coeffs 20 = -1340914607057744413285 by decide,
    show coeffs 21 = 230175569171511872181 by decide,
    show coeffs 22 = 25927404875911393067 by decide,
    show coeffs 23 = -583905122036927061 by decide,
    show coeffs 24 = -208808133747624568 by decide,
    show coeffs 25 = -4719499616090506 by decide,
    show coeffs 26 = 918130508323405 by decide,
    show coeffs 27 = 49751379420017 by decide,
    show coeffs 28 = -2063137197768 by decide,
    show coeffs 29 = -209299611609 by decide,
    show coeffs 30 = 798152483 by decide,
    show coeffs 31 = 469551758 by decide,
    show coeffs 32 = 6756333 by decide,
    show coeffs 33 = -537159 by decide,
    show coeffs 34 = -13831 by decide,
    show coeffs 35 = 233 by decide,
    show coeffs 36 = 8 by decide]
  unfold criticalValue cofactor
  norm_num only [Int.cast_neg,Int.cast_ofNat,map_neg,map_ofNat]
  ring

theorem f_at_root {v : ℂ} (h : criticalValue v = 0 ∨ v^2-v+7 = 0) : aeval v f = 0 := by
  rw [f_factor,map_mul,map_mul]
  have hv : aeval v (criticalValue (X : ℚ[X])) = criticalValue v := by
    simp [criticalValue,map_ofNat]
  rcases h with h | h <;> simp [hv,h,map_ofNat]

theorem f_root_ne {v : ℂ} (h : aeval v f = 0) : v ≠ 0 := by
  rintro rfl
  rw [← coeff_zero_eq_aeval_zero',f_coeff,ite_eq_left (by decide),
    show coeffs 0 = -5299947079806942878515200000000 by decide] at h
  norm_num at h

end
end C30
