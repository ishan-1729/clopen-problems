import Multi
import Small
import Sharp
import Wood

namespace Hadwiger
open Finset
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-- A cover of all pairs of S by finitely many graphs, allowing overlaps. -/
theorem cover_product (F : ι → SimpleGraph V) (J : Finset ι) (S : Finset V)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i ∈ J, (F i).Adj x y) :
    S.card ≤ ∏ i ∈ J, h (F i) S :=
  assemble F J S hcov small_independent mass_lt_bound

/-- Hogben–Lin–Young, Conjecture 1.7. The least possible product over
all r-part edge decompositions of the complete graph on n vertices is n. -/
theorem minimum_product (n r : ℕ) (hr : 2 ≤ r) :
    IsLeast {k : ℕ | ∃ F : Fin r → SimpleGraph (Fin n),
      (∀ x y, x ≠ y → ∃! i, (F i).Adj x y) ∧
      ∏ i, h (F i) univ = k} n := by
  constructor
  · let j : Fin r := ⟨0,by omega⟩
    let F (i : Fin r) : SimpleGraph (Fin n) := if i = j then ⊤ else ⊥
    obtain ⟨hc,hup⟩ := sharp_upper (V := Fin n) univ univ j (mem_univ _)
    have he : ∀ x y, x ≠ y → ∃! i, (F i).Adj x y := by
      intro x y hxy
      simpa only [mem_univ,true_and] using hc x (mem_univ _) y (mem_univ _) hxy
    refine ⟨F,he,?_⟩
    have hlow := cover_product F univ univ fun x _ y _ hxy =>
      (hc x (mem_univ _) y (mem_univ _) hxy).exists
    simpa using le_antisymm hup hlow
  · rintro k ⟨F,hcov,rfl⟩
    have hlow := cover_product F univ univ fun x _ y _ hxy => by
      obtain ⟨i,hi,_⟩ := hcov x y hxy
      exact ⟨i,mem_univ _,hi⟩
    simpa using hlow

#print axioms minimum_product
end Hadwiger
