import OriginData
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
namespace C30.Pk
theorem weight_checked : every (fun i => decide (w i ≤ 8)) = true := by decide +kernel

theorem src_checked : every (fun i => every (fun d : Fin 5 =>
    if d.val + w i ≤ 4 then src (slot i d.val) == i && off (slot i d.val) == d.val
    else true)) = true := by decide +kernel

theorem init_checked : every (fun i => F i 0 == if i = 0 then 1 else 0) = true := by
  decide +kernel

theorem om_checked : bounded (om 0) (2^24) = true := by decide +kernel
theorem nil_checked : every (fun i => vecpow (om 0) (2^280) 9 i == 0) = true := by
  decide +kernel
end C30.Pk
