import Pencil
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic

namespace LS
abbrev Z := ZMod modulus
abbrev U := DualNumber Z
def decode (x : D) : U := ⟨x.1,x.2⟩
def goodD (x : D) : Prop := x.1 < modulus ∧ x.2 < modulus
def zz : U := ⟨base,base⟩
end LS
