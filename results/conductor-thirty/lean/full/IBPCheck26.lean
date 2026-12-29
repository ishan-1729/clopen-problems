import IBPFast
import IBPData
namespace C30
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem check26 : (rowTree 26 d26 wid26 n26 data26).zeroTest = true := by rw [←fastTree_eq]; decide +kernel
theorem check27 : (rowTree 27 d27 wid27 n27 data27).zeroTest = true := by rw [←fastTree_eq]; decide +kernel
theorem check28 : (rowTree 28 d28 wid28 n28 data28).zeroTest = true := by rw [←fastTree_eq]; decide +kernel
theorem check29 : (rowTree 29 d29 wid29 n29 data29).zeroTest = true := by rw [←fastTree_eq]; decide +kernel
theorem check30 : (rowTree 30 d30 wid30 n30 data30).zeroTest = true := by rw [←fastTree_eq]; decide +kernel
theorem check31 : (rowTree 31 d31 wid31 n31 data31).zeroTest = true := by rw [←fastTree_eq]; decide +kernel
theorem check32 : (rowTree 32 d32 wid32 n32 data32).zeroTest = true := by rw [←fastTree_eq]; decide +kernel
end C30
