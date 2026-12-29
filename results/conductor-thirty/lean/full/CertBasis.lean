import OriginData
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
namespace C30.Pk
theorem basis_checked : prod basis Pinv (diag 50 pd) (2^222) (2^1401) (2^1402) = true := by
  decide +kernel
end C30.Pk
