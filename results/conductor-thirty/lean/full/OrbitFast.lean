import Orbit
namespace C30

def slot (raw : ℕ) (i j : ℕ) := (raw >>> (8*(5*i+j))) &&& 255

def valStep (m : Move) (i : Fin 3) (j : Fin 5) : ℕ :=
  if i.val == m.2.1.val then
    if j.val == m.2.2.val then (if m.1 then 0 else 16)
    else (if m.1 then 10 else 6)
  else if j.val == m.2.2.val then (if m.1 then 12 else 4)
  else (if m.1 then 7 else 9)

def testSlot (v a b : ℕ) (m : Move) (i : Fin 3) (j : Fin 5) : Bool :=
  let left := slot a i.val j.val + valStep m i j
  let right := slot b (rowPerm v i).val (colPerm v j).val
  if negFlag v then left + right == 136 else left == 8 + right

def testEdge (s : ℕ) (m : Move) : Bool :=
  let v := edge s m
  every fun i : Fin 3 ↦ every fun j : Fin 5 ↦
    testSlot v (rawState s) (rawState (dest s m)) m i j

def testState (s : ℕ) : Bool :=
  every (fun i : Fin 3 ↦ every fun j : Fin 5 ↦
    testEdge s (false,i,j) && testEdge s (true,i,j))
end C30
