namespace Hadwiger

/-- Half of the average-degree threshold supplied by the finite minor certificates. -/
def threshold (h : Nat) : Nat :=
  ([0, 0, 0, 2, 4, 6, 12, 19, 30, 38, 48, 56, 66, 75, 85, 95, 103, 114, 123, 133, 145, 153, 164, 174, 186, 195, 206, 217, 228, 238, 248, 259, 270, 280, 290, 299, 312, 321, 332, 342, 353, 364, 374, 384, 395, 401, 412, 423, 432, 442] : List Nat)[h]!

def bound (h : Nat) : Nat := if h < 50 then 2 * threshold h else h*h

end Hadwiger
