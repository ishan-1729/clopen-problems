import Surface
import Consecutive

/-!
The count uses a strict real cutoff X. The only surviving error term is
now supported on a proper Zariski closed subset, with the two rational
families removed. No hypothesis about Vojta or an exceptional set is used.
-/
noncomputable section
namespace ConsecutiveProducts
open Bridge Bridge.Pairs Erdos931 Finset Filter Asymptotics
open scoped Classical

theorem block_two (x : ℕ) : blockProd 2 x = x*(x+1) := by
  simp [blockProd, Finset.prod_range_succ]

theorem support_nat {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : sameSupport x y) :
    (blockProd 2 x).primeFactors = (blockProd 2 y).primeFactors := by
  rw [block_two,block_two]
  ext p
  rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
  by_cases hp : p.Prime
  · have h' := h p (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))
    have hp' : p ∣ x*(x+1) ↔ p ∣ y*(y+1) := by exact_mod_cast h'
    simp only [hp,hp',ne_eq,show x*(x+1) ≠ 0 by positivity,
      show y*(y+1) ≠ 0 by positivity,not_false_eq_true,and_true,true_and]
  · simp [hp]

def coords (z : ℤ × ℤ) := (z.1.toNat,z.2.toNat)
def point (z : ℤ × ℤ) : P1ProdQ := (ptOfEnds 2 2 z.1.toNat z.2.toNat).support
def onLocus (Z : Set P1ProdQ) (X : ℝ) := (exceptions X).filter fun z => point z ∈ Z

private theorem height_of_bound {x y : ℕ} {C X : ℝ} (_hx : 1 ≤ x)
    (he : (blockProd 2 x).primeFactors = (blockProd 2 y).primeFactors)
    (hu : (x:ℝ)*y ≤ C*X^((500:ℝ)⁻¹)*(rad (blockProd 2 x):ℝ)) :
    heightOK (threshold C X) (x,y) := by
  have ex : rad (blockProd 2 x) ∣ blockProd 2 x := Nat.prod_primeFactors_dvd _
  have ey : rad (blockProd 2 x) ∣ blockProd 2 y := by
    unfold rad; rw [he]; exact Nat.prod_primeFactors_dvd _
  have hr : 0 < rad (blockProd 2 x) := by
    unfold rad
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  rw [block_two x] at ex ey hr hu
  rw [block_two y] at ey
  have h : C*X^((500:ℝ)⁻¹) ≤ (threshold C X:ℝ) := by
    unfold threshold
    rw [Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  have hw := hu.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  exact ⟨(rad (x*(x+1)) : ℕ),by exact_mod_cast hr, by dsimp only; exact_mod_cast ex,
    by dsimp only; exact_mod_cast ey,by dsimp only; exact_mod_cast hw⟩

theorem residual_on_closed :
    ∃ (Z : Set P1ProdQ) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ 0 < C ∧
      ∀ X : ℝ, residual C X ⊆ onLocus Z X := by
  obtain ⟨Z,C,hz,hne,hc,h⟩ := surface
  refine ⟨Z,C,hz,hne,hc,?_⟩
  intro X z hz'
  obtain ⟨hex,hbad⟩ := mem_sdiff.mp hz'
  have hs := (mem_filter.mp hex).1
  obtain ⟨hm,hn,hX,hp⟩ := mem_solutions.mp hs
  apply mem_filter.mpr
  refine ⟨hex,?_⟩
  by_contra hout
  let x := z.1.toNat
  let y := z.2.toNat
  have hx : 1 ≤ x := by unfold x; omega
  have hy : 1 ≤ y := by unfold y; omega
  have ex : (x:ℤ) = z.1 := by unfold x; omega
  have ey : (y:ℤ) = z.2 := by unfold y; omega
  have he := support_nat hx hy (by rwa [ex,ey])
  have hXy : (y:ℝ) ≤ X := by rw [← ey] at hX; push_cast at hX; exact hX.le
  have hXx : (x:ℝ) ≤ X := le_trans (by exact_mod_cast (show x ≤ y by omega)) hXy
  have hw := height_of_bound hx he (h x y hx hy he hout X hXx hXy)
  rw [ex,ey] at hw
  exact hbad (mem_filter.mpr ⟨hs,hw⟩)

def Small (Z : Set P1ProdQ) : Prop :=
  (fun X : ℝ => ((onLocus Z X).card:ℝ)) =O[atTop] (fun X : ℝ => X^((5:ℝ)⁻¹))

def Asymptotic : Prop :=
  (fun X : ℝ => ((solutions X).card:ℝ) - mainTerm X) =O[atTop]
    (fun X : ℝ => X^((5:ℝ)⁻¹))

theorem proper_closed_iff :
    ∃ Z : Set P1ProdQ, IsClosed Z ∧ Z ≠ Set.univ ∧ (Asymptotic ↔ Small Z) := by
  obtain ⟨Z,C,hz,hne,hc,hr⟩ := residual_on_closed
  refine ⟨Z,hz,hne,?_⟩
  constructor
  · intro h
    refine IsBigO.trans (IsBigO.of_bound' ?_) (asymptotic_iff.mp h)
    filter_upwards with X
    simp only [Real.norm_eq_abs,Nat.abs_cast]
    exact_mod_cast card_le_card (show onLocus Z X ⊆ exceptions X from filter_subset _ _)
  intro h
  refine (residual_iff hc.le).mpr (IsBigO.trans (IsBigO.of_bound' ?_) h)
  filter_upwards with X
  simp only [Real.norm_eq_abs,Nat.abs_cast]
  exact_mod_cast card_le_card (hr X)

end ConsecutiveProducts
#print axioms ConsecutiveProducts.residual_on_closed
#print axioms ConsecutiveProducts.proper_closed_iff
