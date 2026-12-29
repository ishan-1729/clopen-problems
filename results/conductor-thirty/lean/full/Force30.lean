import ReduceStep
import Trace30
open Polynomial Finset Matrix
namespace C30
noncomputable section

variable {s : ℕ} {U : I → PowerSeries ℚ} {p : Fin s → Row} {d : Fin s → ℕ}
set_option maxHeartbeats 1000000 in
lemma forceEmpty (g : Stage U p d) (lo : Low U) (cv : ∀ n, covers U p d n)
    (nilp : Mcoef 0 ^ 9 = 0)
    (f : ℚ[X]) (E : Mat) (hf : aeval A f = 0)
    (hu : IsUnit (aeval A (derivative f))) (he : E^3=E)
    (hc : Commute A E) (hm : ∃ H, (6:ℕ) • (B + (4:ℕ) • (1 : Mat)) - E = A * H - H * A)
    (steps : ∀ i, ∃ a b c : Fin s → ℚ,
      term (p i) (d i) ᵥ* A = a ᵥ* leads p d ∧
      (d i:ℚ) • term (p i) (d i) + term (p i) (d i) ᵥ* B + term (p i) (d i-1) ᵥ* A =
        a ᵥ* prev p d + b ᵥ* leads p d ∧
      val0 (p i) ᵥ* Mcoef 0 = c ᵥ* base p ∧ b i = c i) : s = 0 := by
  choose a b c h using steps
  let C₁ : Matrix (Fin s) (Fin s) ℚ := Matrix.of a
  let T : Matrix (Fin s) (Fin s) ℚ := Matrix.of b
  let C₀ : Matrix (Fin s) (Fin s) ℚ := Matrix.of c
  let D : Matrix (Fin s) (Fin s) ℚ := Matrix.diagonal fun i => (d i : ℚ)
  let L := leads p d
  let H := prev p d
  let P := base p
  have ca : C₁ * L = L * A := by
    ext i j
    exact congrFun (h i).1.symm j
  have cp : C₀ * P = P * Mcoef 0 := by
    ext i j
    exact congrFun (h i).2.2.1.symm j
  have cb : D * L + L * B + H * A = C₁ * H + T * L := by
    ext i j
    rw [Matrix.add_apply,Matrix.add_apply,Matrix.add_apply, Matrix.diagonal_mul]
    exact congrFun (h i).2.1 j
  have trT : trace T = 0 := by
    obtain ⟨R,hR⟩ := rightInv (ev_inj g lo cv)
    have pow : C₀^9 * P = 0 := by rw [transPow cp,nilp,Matrix.mul_zero]
    have nil : IsNilpotent C₀ := by
      refine ⟨9,?_⟩
      change P * R = 1 at hR
      simpa only [Matrix.mul_assoc,hR,Matrix.mul_one,Matrix.zero_mul] using congrArg (· * R) pow
    have e : trace T = trace C₀ := by
      unfold Matrix.trace
      exact sum_congr rfl fun i _ => (h i).2.2.2
    exact e.trans (Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero
  have trD : 5 * (s:ℚ) ≤ trace D := by
    have e : (∑ _i : Fin s, (5:ℚ)) ≤ ∑ i, (d i:ℚ) :=
      sum_le_sum fun i _ => by exact_mod_cast (show 5 ≤ d i from layer_limit g lo i)
    simpa [D,Matrix.trace,mul_comm] using e
  let Z := T - D + (4:ℕ) • (1 : Matrix (Fin s) (Fin s) ℚ)
  have e : L * (B + (4:ℕ) • (1 : Mat)) = Z * L + (C₁ * H - H * A) := by
    unfold Z
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.sub_mul,
        Matrix.smul_mul,Matrix.one_mul]
    calc
      _ = (D*L + L*B + H*A) - D*L - H*A + (4:ℕ) • L := by abel
      _ = _ := by rw [cb]; abel
  obtain ⟨R,hR⟩ := rightInv g.inj
  have t := obstruction f _ E hf hu (innerD _ _ _ hf hc hm) he R hR H Z ca e
  unfold Z at t
  rw [trace_add,trace_sub,trT,trace_smul,trace_one,Fintype.card_fin,nsmul_eq_mul] at t
  norm_num at t
  by_contra hs
  have pos : (0:ℚ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  linarith

end
end C30
