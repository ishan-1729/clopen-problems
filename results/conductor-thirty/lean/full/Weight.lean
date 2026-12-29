import Core30

namespace C30

set_option maxHeartbeats 0 in
private theorem weight_check :
    ∀ i j : I, ∀ k : Fin 7, 1+w i < w j+k.val → num k.val i j = 0 := by
  decide +kernel

theorem weight_bound (i j : I) (k : ℕ) (h : 1+w i < w j+k) : N k i j = 0 := by
  by_cases hk : k < 7
  · simp [N,weight_check i j ⟨k,hk⟩ h]
  · simp [N,num,hk]

theorem weight_zero : w 0 = 0 := by decide +kernel

theorem weight_pos (i : I) (h : i ≠ 0) : 0 < w i := by
  have e : ∀ i : I, i ≠ 0 → 0 < w i := by decide +kernel
  exact e i h

end C30
