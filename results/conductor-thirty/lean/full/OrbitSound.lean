import OrbitFast

namespace C30

private theorem step_code (m : Move) (i : Fin 3) (j : Fin 5) :
    (valStep m i j : ℤ) = step m i j + 8 := by
  rcases m with ⟨b,r,c⟩
  cases b <;> by_cases h : i = r <;> by_cases h' : j = c <;>
    simp [step,signed,valStep,beq_iff_eq,← Fin.ext_iff,h,h']

private theorem check_slot (s : ℕ) (m : Move) (i : Fin 3) (j : Fin 5)
    (ht : testSlot (edge s m) (rawState s) (rawState (dest s m)) m i j = true) :
    state s i j + step m i j =
      signed (negFlag (edge s m)) *
        state (dest s m) (rowPerm (edge s m) i) (colPerm (edge s m) j) := by
  rw [show step m i j = (valStep m i j : ℤ) - 8 from by rw [step_code]; omega]
  change ((slot (rawState s) i.val j.val : ℤ) - 64) + _ =
    _ * ((slot (rawState (dest s m)) (rowPerm (edge s m) i).val
      (colPerm (edge s m) j).val : ℤ) - 64)
  unfold signed
  cases h : negFlag (edge s m) <;>
    simp only [testSlot,h,ite_true,ite_false,Bool.false_eq_true,beq_iff_eq,
      one_mul,neg_one_mul] at ht ⊢ <;> omega

theorem test_sound (s : ℕ) (h : testState s = true) (m : Move) :
    expWalk (state s + step m) = expWalk (state (dest s m)) := by
  apply edge_sound s _ m
  have htest (a : Move) (he : testEdge s a = true) : cellCheck s a = true := by
    refine every_iff.mpr fun i ↦ every_iff.mpr fun j ↦ decide_eq_true ?_
    exact check_slot s a i j (every_iff.mp (every_iff.mp he i) j)
  refine every_iff.mpr fun i ↦ every_iff.mpr fun j ↦ ?_
  obtain ⟨h1,h2⟩ := (Bool.and_eq_true _ _).mp (every_iff.mp (every_iff.mp h i) j)
  exact (Bool.and_eq_true _ _).mpr ⟨htest _ h1,htest _ h2⟩

theorem extendTest {lower n : ℕ}
    (h : every (fun i : Fin n ↦ testState (i.val + lower)) = true)
    (hh : ∀ s, s < lower → testState s = true) :
    ∀ s, s < lower+n → testState s = true := by
  intro s hs
  by_cases h' : s < lower
  · exact hh _ h'
  have h₁ := every_iff.mp h ⟨s-lower,by omega⟩
  simpa [Nat.sub_add_cancel (Nat.le_of_not_gt h')] using h₁

end C30
