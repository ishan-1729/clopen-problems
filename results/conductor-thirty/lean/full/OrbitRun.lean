import OrbitFast
namespace C30
set_option maxHeartbeats 0
set_option maxRecDepth 8000
theorem checkedOrbit0 : every (fun i : Fin 32 => testState (i.val+0)) = true := by decide +kernel
theorem checkedOrbit32 : every (fun i : Fin 32 => testState (i.val+32)) = true := by decide +kernel
theorem checkedOrbit64 : every (fun i : Fin 32 => testState (i.val+64)) = true := by decide +kernel
theorem checkedOrbit96 : every (fun i : Fin 32 => testState (i.val+96)) = true := by decide +kernel
theorem checkedOrbit128 : every (fun i : Fin 32 => testState (i.val+128)) = true := by decide +kernel
theorem checkedOrbit160 : every (fun i : Fin 32 => testState (i.val+160)) = true := by decide +kernel
theorem checkedOrbit192 : every (fun i : Fin 32 => testState (i.val+192)) = true := by decide +kernel
theorem checkedOrbit224 : every (fun i : Fin 32 => testState (i.val+224)) = true := by decide +kernel
theorem checkedOrbit256 : every (fun i : Fin 32 => testState (i.val+256)) = true := by decide +kernel
theorem checkedOrbit288 : every (fun i : Fin 32 => testState (i.val+288)) = true := by decide +kernel
theorem checkedOrbit320 : every (fun i : Fin 32 => testState (i.val+320)) = true := by decide +kernel
theorem checkedOrbit352 : every (fun i : Fin 32 => testState (i.val+352)) = true := by decide +kernel
theorem checkedOrbit384 : every (fun i : Fin 32 => testState (i.val+384)) = true := by decide +kernel
theorem checkedOrbit416 : every (fun i : Fin 32 => testState (i.val+416)) = true := by decide +kernel
theorem checkedOrbit448 : every (fun i : Fin 32 => testState (i.val+448)) = true := by decide +kernel
theorem checkedOrbit480 : every (fun i : Fin 32 => testState (i.val+480)) = true := by decide +kernel
theorem checkedOrbit512 : every (fun i : Fin 32 => testState (i.val+512)) = true := by decide +kernel
theorem checkedOrbit544 : every (fun i : Fin 32 => testState (i.val+544)) = true := by decide +kernel
theorem checkedOrbit576 : every (fun i : Fin 32 => testState (i.val+576)) = true := by decide +kernel
theorem checkedOrbit608 : every (fun i : Fin 32 => testState (i.val+608)) = true := by decide +kernel
theorem checkedOrbit640 : every (fun i : Fin 32 => testState (i.val+640)) = true := by decide +kernel
theorem checkedOrbit672 : every (fun i : Fin 32 => testState (i.val+672)) = true := by decide +kernel
theorem checkedOrbit704 : every (fun i : Fin 32 => testState (i.val+704)) = true := by decide +kernel
theorem checkedOrbit736 : every (fun i : Fin 32 => testState (i.val+736)) = true := by decide +kernel
theorem checkedOrbit768 : every (fun i : Fin 32 => testState (i.val+768)) = true := by decide +kernel
theorem checkedOrbit800 : every (fun i : Fin 32 => testState (i.val+800)) = true := by decide +kernel
theorem checkedOrbit832 : every (fun i : Fin 32 => testState (i.val+832)) = true := by decide +kernel
theorem checkedOrbit864 : every (fun i : Fin 32 => testState (i.val+864)) = true := by decide +kernel
theorem checkedOrbit896 : every (fun i : Fin 32 => testState (i.val+896)) = true := by decide +kernel
theorem checkedOrbit928 : every (fun i : Fin 32 => testState (i.val+928)) = true := by decide +kernel
theorem checkedOrbit960 : every (fun i : Fin 32 => testState (i.val+960)) = true := by decide +kernel
theorem checkedOrbit992 : every (fun i : Fin 32 => testState (i.val+992)) = true := by decide +kernel
theorem checkedOrbit1024 : every (fun i : Fin 32 => testState (i.val+1024)) = true := by decide +kernel
theorem checkedOrbit1056 : every (fun i : Fin 32 => testState (i.val+1056)) = true := by decide +kernel
theorem checkedOrbit1088 : every (fun i : Fin 32 => testState (i.val+1088)) = true := by decide +kernel
theorem checkedOrbit1120 : every (fun i : Fin 11 => testState (i.val+1120)) = true := by decide +kernel
end C30
