import Final
import Lean.Util.CollectAxioms
import Lean.Elab.Command

noncomputable section
namespace ConsecutiveProducts
open Finset Filter Asymptotics UniqueFactorizationMonoid
open scoped Classical

/-- The count with the literal radical condition and strict real cutoff. -/
def F (X : ℝ) : ℕ :=
  (((Icc 2 ⌊X⌋ : Finset ℤ) ×ˢ (Icc 2 ⌊X⌋ : Finset ℤ)).filter fun z =>
    z.1 < z.2 ∧ (z.2:ℝ) < X ∧
      radical (z.1*(z.1+1)).natAbs = radical (z.2*(z.2+1)).natAbs).card

lemma literal {m n : ℤ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    radical (m*(m+1)).natAbs = radical (n*(n+1)).natAbs ↔ sameSupport m n := by
  have pm : (m*(m+1)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by positivity)
  have pn : (n*(n+1)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by positivity)
  constructor
  · intro h p hp
    have e := congrArg Nat.primeFactors h
    rw [Nat.primeFactors_radical,Nat.primeFactors_radical] at e
    have h' := Finset.ext_iff.mp e p.natAbs
    simpa only [Nat.mem_primeFactors,Int.prime_iff_natAbs_prime.mp hp,
      Int.natAbs_dvd_natAbs,pm,pn,ne_eq,not_false_eq_true,true_and,and_true] using h'
  intro h
  rw [Nat.radical_eq_prod_primeFactors,Nat.radical_eq_prod_primeFactors]
  apply Finset.prod_congr _ (by intros; rfl)
  ext p
  rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
  by_cases pr : p.Prime
  · have e := h p (Int.prime_iff_natAbs_prime.mpr (by simpa using pr))
    rw [← Int.natAbs_dvd_natAbs,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at e
    simp only [pr,e,pm,pn,ne_eq,not_false_eq_true,true_and,and_true]
  simp [pr]

lemma count_eq (X : ℝ) : F X = (solutions X).card := by
  unfold F solutions
  congr 1
  apply filter_congr
  intro z hz
  obtain ⟨a,b⟩ := mem_product.mp hz
  rw [literal (mem_Icc.mp a).1 (mem_Icc.mp b).1]

theorem erdos_1980 :
    (fun X : ℝ => (F X:ℝ) -
      (4^((3:ℝ)⁻¹)/3 * X^((3:ℝ)⁻¹) + (3/4 : ℝ)^((4:ℝ)⁻¹)/3 * X^((4:ℝ)⁻¹)))
      =O[atTop] (fun X : ℝ => X^((5:ℝ)⁻¹)) := by
  simp only [count_eq]
  exact asymptotic

end ConsecutiveProducts

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ConsecutiveProducts.classify23, ``ConsecutiveProducts.classify34,
      ``ConsecutiveProducts.asymptotic, ``ConsecutiveProducts.erdos_1980] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms ConsecutiveProducts.classify23
#print axioms ConsecutiveProducts.classify34
#print axioms ConsecutiveProducts.asymptotic
#print axioms ConsecutiveProducts.count_eq
#print axioms ConsecutiveProducts.erdos_1980
