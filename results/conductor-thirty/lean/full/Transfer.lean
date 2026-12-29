import Symbol30
import Roots30

/-! Reciprocal singularities for the scalar period over ℂ. -/
noncomputable section
namespace C30
open Finset Polynomial Cyclovariety.AnnihilatorDescent Cyclovariety.ConductorThirty

variable {Y : I → ScalarSeries} {F : ScalarSeries}

theorem transfer_rational
    (hr : Raw Y) (hind : Independent (scaled Y))
    (he : ∀ n : ℕ, PowerSeries.coeff n F = (n.factorial : ℚ) * PowerSeries.coeff n (Y 0))
    (hA : aeval A f = 0)
    (hk : ∃ K : Matrix I (Fin 36) ℚ,
      (Matrix.of fun (j : Fin 36) (i : I) => (A ^ j.val) 0 i) * K = 1)
    {v : ℂ} (hv : aeval v f = 0)
    (r : ℕ) (p : Fin (r+1) → ℚ[X]) (hp : action p F = 0) :
    aeval v⁻¹ (p (Fin.last r)) = 0 := by
  obtain ⟨b,hb,hrow⟩ := symbolRow_zero hr hind he r p hp
  have hdiv := krylov_dvd hA hk (symbolPoly (p (Fin.last r)) b r)
    (fun j => by rw [symbol_first, hrow, Pi.zero_apply])
  obtain ⟨g,hg⟩ := hdiv
  have hvan := congrArg (aeval v) hg
  have hne := f_root_ne hv
  rw [symbol_reciprocal _ _ _ hb v hne, map_mul, hv, zero_mul] at hvan
  exact (mul_eq_zero.mp hvan).resolve_left (pow_ne_zero _ hne)

/-- For every homogeneous polynomial differential operator annihilating the
ordinary period, its highest-order coefficient vanishes at the reciprocal
of every root of the cyclic polynomial. -/
theorem transfer
    (hr : Raw Y) (hind : Independent (scaled Y))
    (he : ∀ n : ℕ, PowerSeries.coeff n F = (n.factorial : ℚ) * PowerSeries.coeff n (Y 0))
    (hA : aeval A f = 0)
    (hk : ∃ K : Matrix I (Fin 36) ℚ,
      (Matrix.of fun (j : Fin 36) (i : I) => (A ^ j.val) 0 i) * K = 1)
    {v : ℂ} (hv : aeval v f = 0)
    {r : ℕ} (p : Fin (r+1) → ℂ[X])
    (hp : action p (PowerSeries.map (algebraMap ℚ ℂ) F) = 0) :
    (p (Fin.last r)).eval v⁻¹ = 0 :=
  all_complex_at (transfer_rational hr hind he hA hk hv) p hp

theorem transfer_special
    (hr : Raw Y) (hind : Independent (scaled Y))
    (he : ∀ n : ℕ, PowerSeries.coeff n F = (n.factorial : ℚ) * PowerSeries.coeff n (Y 0))
    (hA : aeval A f = 0)
    (hk : ∃ K : Matrix I (Fin 36) ℚ,
      (Matrix.of fun (j : Fin 36) (i : I) => (A ^ j.val) 0 i) * K = 1)
    {v : ℂ} (hv : criticalValue v = 0 ∨ v^2-v+7 = 0)
    {r : ℕ} (p : Fin (r+1) → ℂ[X])
    (hp : action p (PowerSeries.map (algebraMap ℚ ℂ) F) = 0) :
    (p (Fin.last r)).eval v⁻¹ = 0 :=
  transfer hr hind he hA hk (f_at_root hv) p hp

end C30
