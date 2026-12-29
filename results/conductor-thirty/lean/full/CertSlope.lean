import OriginData
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
namespace C30.Pk
theorem slope_checked : prod flat shifts slope (2^24) (2^290) (2^240) = true := by
  decide +kernel

end C30.Pk
