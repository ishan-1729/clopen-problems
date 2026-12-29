import Group
namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    {S A : Finset V} {a : V} {w : V → ℝ}
set_option linter.unusedSectionVars false

noncomputable def scaled (M : Matrix V V ℝ) (s : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => s i * M i j * s j

@[simp] lemma scaled_apply (M : Matrix V V ℝ) (s : V → ℝ) (i j : V) :
    scaled M s i j = s i * M i j * s j := rfl

noncomputable def goal (K : ℕ) (η t : ℝ) := (t^K)^2 * t * (η / (3*K+1))^2

theorem goal_pos (K : ℕ) (η t : ℝ) (hη : 0 < η) (ht : 0 < t) :
    0 < goal K η t := by unfold goal; positivity

def PDOn (M : Matrix V V ℝ) (S : Finset V) :=
  ∀ x : V → ℝ, (∀ i, i ∉ S → x i = 0) → x ≠ 0 → 0 < dotProduct x (M.mulVec x)

theorem PDOn.mono (h : PDOn M S) (hA : A ⊆ S) : PDOn M A :=
  fun x hx => h x (fun i hi => hx i (fun e => hi (hA e)))

theorem pdon_small {m h : ℕ} {p : V → Fin m} (hp : localPD M p h)
    (hs : S.card ≤ h) : PDOn M S := by
  intro x hx
  exact hp (S.image p) (card_image_le.trans hs) x fun i hi => hx i
    fun he => hi (mem_image_of_mem p he)
end CDV
