import PairGeometry
import PairReduction

/-!
The parametrization theorem gives a sequence only. To control the count, apply
it to every infinite subset and diagonalize over pairs of rational functions.
This produces a *single finite collection* covering the whole set up to
finitely many points. Neither the collection nor the omitted set depends on X.
-/
noncomputable section
namespace ConsecutiveProducts
open Bridge Bridge.Pairs Erdos931 Erdos931.Arithmetic
open scoped Classical

theorem diagonal_cover {ι α : Type} [Countable ι] [Countable α]
    (G : ι → Set α) (S : Set α)
    (h : ∀ T ⊆ S, T.Infinite → ∃ i, (T ∩ G i).Infinite) :
    ∃ s : Finset ι, (S \ ⋃ i ∈ s, G i).Finite := by
  by_contra hn
  have hall (s : Finset ι) : (S \ ⋃ i ∈ s, G i).Infinite := fun hf => hn ⟨s,hf⟩
  obtain ⟨code,hcode⟩ := Countable.exists_injective_nat ι
  obtain ⟨rank,hrank⟩ := Countable.exists_injective_nat α
  let s (n : ℕ) := ((Set.finite_Iic n).preimage hcode.injOn).toFinset
  have step (n : ℕ) : ∃ a ∈ S, n < rank a ∧ ∀ i, code i ≤ n → a ∉ G i := by
    obtain ⟨a,⟨ha,hout⟩,hhigh⟩ :=
      ((hall (s n)).sdiff ((Set.finite_Iic n).preimage hrank.injOn)).nonempty
    refine ⟨a,ha,lt_of_not_ge hhigh,fun i hi hmem => hout ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨i,(Set.Finite.mem_toFinset _).mpr hi,hmem⟩
  choose f hf using step
  have hinf : (Set.range f).Infinite := by
    intro hfin
    obtain ⟨n,hn'⟩ := (hfin.image rank).bddAbove
    exact (not_le_of_gt (hf n).2.1) (hn' ⟨f n,Set.mem_range_self n,rfl⟩)
  obtain ⟨i,hi⟩ := h (Set.range f) (Set.range_subset_iff.mpr fun n => (hf n).1) hinf
  apply hi
  refine ((Set.finite_Iic (code i)).image f).subset ?_
  rintro _ ⟨⟨n,rfl⟩,hmem⟩
  exact ⟨n,le_of_not_ge (fun hle => (hf n).2.2 i hle hmem),rfl⟩

abbrev Functions := RatFunc ℚ × RatFunc ℚ

private theorem countable_functions : Countable Functions := by
  have h : Function.Injective (fun r : RatFunc ℚ => (r.num,r.denom)) := by
    intro a b h
    obtain ⟨hn,hd⟩ := Prod.mk.inj h
    calc
      a = _ := (RatFunc.num_div_denom a).symm
      _ = b := by rw [hn,hd,RatFunc.num_div_denom]
  let : Countable (Polynomial ℚ) := Polynomial.toFinsupp_injective.countable
  let : Countable (RatFunc ℚ) := h.countable
  unfold Functions
  infer_instance

def rationalImage (f : Functions) : Set (ℕ × ℕ) :=
  {p | ∃ u : ℚ, f.1.denom.eval u ≠ 0 ∧ f.2.denom.eval u ≠ 0 ∧
      ratFuncEvalQ f.1 u = ((p.1 + 2 - 1 : ℕ) : ℚ) ∧
      ratFuncEvalQ f.2 u = ((p.2 + 2 - 1 : ℕ) : ℚ)}

abbrev Curves (S : Set (ℕ × ℕ)) :=
  {f : Functions // ∃ T ⊆ S, ∃ d : RationalParamData 2 2 .forward T, (d.x_u,d.y_u) = f}

theorem cover_disjoint (S : Set (ℕ × ℕ))
    (Z : Set P1ProdQ) (hz : IsClosed Z) (hne : Z ≠ Set.univ)
    (hs : ∀ p ∈ S, (ptOfEnds 2 2 p.1 p.2).support ∈ Z)
    (ho : ∀ p ∈ S, OrderedStarts 2 2 .forward p.1 p.2 ∧
      (blockProd 2 p.1).primeFactors = (blockProd 2 p.2).primeFactors) :
    ∃ s : Finset (Curves S), (S \ ⋃ i ∈ s, rationalImage i.val).Finite := by
  let : Countable Functions := countable_functions
  let : Countable (Curves S) := by unfold Curves; infer_instance
  apply diagonal_cover (fun i : Curves S => rationalImage i.val)
  intro T ht hi
  obtain ⟨d⟩ := parametrization hi Z hz hne (fun p hp => hs p (ht hp))
      (fun p hp => ho p (ht hp))
  let i : Curves S := ⟨(d.x_u,d.y_u),T,ht,d,rfl⟩
  refine ⟨i,?_⟩
  intro hf
  obtain ⟨M,hM⟩ := (hf.image (fun p => ((p.1 + 2 - 1 : ℕ) : ℚ))).bddAbove
  obtain ⟨N,hN⟩ := d.u_x_tendsto M
  obtain ⟨x,y,_,ht',hx,hy⟩ := d.u_vals N
  exact (not_le_of_gt (hN N le_rfl))
    (hM ⟨(x,y),⟨ht',d.u N,d.u_nonpole_x N,d.u_nonpole_y N,hx,hy⟩,hx.symm⟩)

end ConsecutiveProducts
#print axioms ConsecutiveProducts.cover_disjoint

/-!
The reduced counting problem on finitely many rational curves, with all
uniformity in X explicit. The two original families are excluded throughout.
-/
namespace ConsecutiveProducts
open Bridge Bridge.Pairs Erdos931 Erdos931.Arithmetic Finset Filter Asymptotics
open scoped Classical

private theorem four_dvd {n : ℕ} (hn : 2 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p = 2) : 4 ∣ n := by
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hd : 2 ∣ n := (h p hp hpn) ▸ hpn
  obtain ⟨m,hm⟩ := hd
  obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have eq := h q hq (hm.symm ▸ dvd_mul_of_dvd_right hqm 2)
  have hd' : 2 ∣ m := eq ▸ hqm
  omega

theorem adjacent {x : ℕ} (hx : 1 < x)
    (he : (blockProd 2 x).primeFactors = (blockProd 2 (x+1)).primeFactors) :
    x = 2 := by
  rw [block_two,block_two] at he
  have eq (p : ℕ) (hp : p.Prime) :
      p ∣ x*(x+1) ↔ p ∣ (x+1)*(x+2) := by
    simpa only [Nat.mem_primeFactors, hp, ne_eq, show x*(x+1) ≠ 0 by positivity,
      show (x+1)*(x+2) ≠ 0 by positivity, not_false_eq_true, true_and, and_true]
      using (show p ∈ (x*(x+1)).primeFactors ↔ p ∈ ((x+1)*(x+2)).primeFactors by rw [he])
  have hleft (p : ℕ) (hp : p.Prime) (hd : p ∣ x) : p = 2 := by
    have lb := hp.two_le
    rcases hp.dvd_mul.mp ((eq p hp).mp (dvd_mul_of_dvd_left hd _)) with hh|hh
    · have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_iff_right hd).mpr hh)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right hd).mpr hh)
      omega
  have hright (p : ℕ) (hp : p.Prime) (hd : p ∣ x+2) : p = 2 := by
    rcases hp.dvd_mul.mp ((eq p hp).mpr (dvd_mul_of_dvd_right hd _)) with hh|hh
    · exact hleft p hp hh
    · have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_iff_right hh).mpr hd)
      have := hp.two_le
      omega
  by_contra hne
  have := four_dvd (show 2 < x by omega) hleft
  have := four_dvd (show 2 < x+2 by omega) hright
  omega

def candidatePairs (Z : Set P1ProdQ) : Set (ℕ × ℕ) :=
  {p | p.1 + 2 ≤ p.2 ∧ ∃ X : ℝ, ((p.1:ℤ),(p.2:ℤ)) ∈ onLocus Z X}

def curvePart (f : Functions) (X : ℝ) : Finset (ℤ × ℤ) :=
  (exceptions X).filter (fun z => coords z ∈ rationalImage f)

private theorem nat_pair {z : ℤ × ℤ} {X : ℝ} (hs : z ∈ solutions X) :
    1 < (coords z).1 ∧ (coords z).1 < (coords z).2 ∧
    (((coords z).1:ℤ), ((coords z).2:ℤ)) = z ∧
    (blockProd 2 (coords z).1).primeFactors = (blockProd 2 (coords z).2).primeFactors := by
  obtain ⟨hm,hn,_,he⟩ := mem_solutions.mp hs
  unfold coords
  dsimp only
  refine ⟨by omega,by omega,Prod.ext (by dsimp; omega) (by dsimp; omega),
    support_nat (by omega) (by omega) ?_⟩
  rwa [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]

theorem closed_cover (Z : Set P1ProdQ) (hz : IsClosed Z) (hne : Z ≠ Set.univ) :
    ∃ (s : Finset (Curves (candidatePairs Z))) (E : Finset (ℤ × ℤ)),
      ∀ X : ℝ, onLocus Z X ⊆ E ∪ s.biUnion (fun i => curvePart i.val X) := by
  have h (p : ℕ × ℕ) (hp : p ∈ candidatePairs Z) :
      (ptOfEnds 2 2 p.1 p.2).support ∈ Z ∧
      OrderedStarts 2 2 .forward p.1 p.2 ∧
      (blockProd 2 p.1).primeFactors = (blockProd 2 p.2).primeFactors := by
    obtain ⟨hd,X,hm⟩ := hp
    obtain ⟨hex,hpt⟩ := mem_filter.mp hm
    obtain ⟨hx,hy,_,he⟩ := nat_pair (mem_filter.mp hex).1
    simp only [coords,Int.toNat_natCast] at hx hy he
    simp only [point,Int.toNat_natCast] at hpt
    exact ⟨hpt,⟨by omega,by omega,hd⟩,he⟩
  obtain ⟨s,hs⟩ := cover_disjoint (candidatePairs Z) Z hz hne
    (fun p hp => (h p hp).1) (fun p hp => (h p hp).2)
  let lift (p : ℕ × ℕ) : ℤ × ℤ := (p.1,p.2)
  refine ⟨s,insert (2,3) (hs.toFinset.image lift),?_⟩
  intro X z hm
  obtain ⟨hex,_⟩ := mem_filter.mp hm
  obtain ⟨hx,hy,eq,he⟩ := nat_pair (mem_filter.mp hex).1
  by_cases hd : (coords z).1 + 2 ≤ (coords z).2
  · have hc : coords z ∈ candidatePairs Z := ⟨hd,X,by rwa [eq]⟩
    by_cases ht : coords z ∈ ⋃ i ∈ s, rationalImage i.val
    · obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp ht
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hex,hi'⟩⟩)
    exact mem_union_left _ (mem_insert_of_mem
      (mem_image.mpr ⟨coords z,(Set.Finite.mem_toFinset _).mpr ⟨hc,ht⟩,eq⟩))
  have heq : (coords z).2 = (coords z).1+1 := by omega
  rw [heq] at he
  have htwo := adjacent hx he
  rw [heq,htwo] at eq
  exact mem_union_left _ (mem_insert.mpr (Or.inl (by simpa using eq.symm)))

end ConsecutiveProducts
#print axioms ConsecutiveProducts.closed_cover

namespace ConsecutiveProducts
open Bridge Finset Filter Asymptotics
open scoped Classical

def Sparse (F : ℝ → Finset (ℤ × ℤ)) : Prop :=
   (fun X : ℝ => ((F X).card:ℝ)) =O[atTop] (fun X : ℝ => X^((5:ℝ)⁻¹))

private theorem Sparse.mono {F G : ℝ → Finset (ℤ × ℤ)}
    (h : Sparse G) (hsub : ∀ X, F X ⊆ G X) : Sparse F := by
  refine IsBigO.trans (IsBigO.of_bound' ?_) h
  filter_upwards with X
  simp only [Real.norm_eq_abs,Nat.abs_cast]
  exact_mod_cast card_le_card (hsub X)

private theorem Sparse.union {F G : ℝ → Finset (ℤ × ℤ)}
    (hf : Sparse F) (hg : Sparse G) : Sparse (fun X => F X ∪ G X) := by
  unfold Sparse at hf hg
  refine IsBigO.trans (IsBigO.of_bound' ?_) (hf.add hg)
  filter_upwards with X
  simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg
    (show 0 ≤ ((F X).card:ℝ) + (G X).card by positivity)]
  exact_mod_cast card_union_le (F X) (G X)

private theorem sparse_constant (F : Finset (ℤ × ℤ)) : Sparse (fun _ => F) := by
  apply IsBigO.of_bound (F.card:ℝ)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  have h := Real.one_le_rpow hX (show 0 ≤ (5:ℝ)⁻¹ by norm_num)
  simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (show 0 ≤ X^((5:ℝ)⁻¹) by linarith)]
  exact le_mul_of_one_le_right (by positivity) h

private theorem sparse_finite {ι : Type} (F : ι → ℝ → Finset (ℤ × ℤ))
    (s : Finset ι) (h : ∀ i ∈ s, Sparse (F i)) :
    Sparse (fun X => s.biUnion (fun i => F i X)) := by
  induction s using Finset.induction_on with
  | empty => simpa using sparse_constant ∅
  | @insert i s hi ih =>
    simp only [biUnion_insert]
    exact (h i (mem_insert_self _ _)).union (ih fun j hj => h j (mem_insert_of_mem hj))

theorem finite_curve_criterion :
    ∃ Z : Set P1ProdQ, IsClosed Z ∧ Z ≠ Set.univ ∧
    ∃ s : Finset (Curves (candidatePairs Z)),
      (Asymptotic ↔ ∀ i ∈ s, Sparse (curvePart i.val)) := by
  obtain ⟨Z,hz,hne,hiff⟩ := proper_closed_iff
  obtain ⟨s,E,hcov⟩ := closed_cover Z hz hne
  refine ⟨Z,hz,hne,s,?_⟩
  constructor
  · intro h i _
    have h' : Sparse exceptions := asymptotic_iff.mp h
    exact h'.mono fun X => filter_subset _ _
  intro h
  have hs := sparse_finite (fun i : Curves (candidatePairs Z) => curvePart i.val) s h
  exact hiff.mpr (((sparse_constant E).union hs).mono (F:=onLocus Z) hcov)

end ConsecutiveProducts
#print axioms ConsecutiveProducts.finite_curve_criterion
