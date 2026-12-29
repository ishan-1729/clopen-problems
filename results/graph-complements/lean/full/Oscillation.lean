import Lower
namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    {r : V → V} {b K : ℕ} {ε t : ℝ} {T S : Finset V} {a : V}
set_option linter.unusedSectionVars false

theorem lap_term (hs : sign M) (x : V → ℝ) (i j : V) :
    0 ≤ -M i j * (x i - x j)^2 := by
  by_cases he : i = j
  · simp [he]
  exact mul_nonneg (neg_nonneg.mpr (hs.2 i j he)) (sq_nonneg _)

theorem lap_nonneg (hs : sign M) (S : Finset V) (x : V → ℝ) : 0 ≤ lap M S x :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => lap_term hs x i j

theorem lap_rect (hs : sign M) {A C : Finset V} (ha : A ⊆ S) (hc : C ⊆ S)
    (x : V → ℝ) :
    (∑ i ∈ A, ∑ j ∈ C, -M i j * (x i - x j)^2) ≤ lap M S x := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ha
    (fun i _ _ => sum_nonneg (fun j _ => lap_term hs x i j)))
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hc
    (fun j _ _ => lap_term hs x i j)

theorem lap_scale (hs : sign M) (s x : V → ℝ) (k : ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, 1 ≤ k * (s i * s j)) :
    lap M S x ≤ k * lap (scaled M s) S x := by
  simp only [lap,mul_sum,scaled_apply]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  linarith only [mul_le_mul_of_nonneg_right (h i hi j hj) (lap_term hs x i j)]

private theorem edge (hs : sign M) (hn : Normal M r b ε)
    (hsr : T ⊆ roots r) (ht : 0 < t) {i j : V}
    (hi : i ∈ T) (hj : j ∈ T) (hij : t ≤ groupB M r i j)
    (x : V → ℝ) (y : ℝ) (h : lap M (block r T) x ≤ t*y^2) :
    ∃ u ∈ fiber r i, ∃ v ∈ fiber r j, (x u - x v)^2 ≤ y^2 := by
  have hne : i ≠ j := by rintro rfl; rw [groupB_diag] at hij; linarith
  have hu : i ∈ fiber r i := mem_fiber.mpr (hn.fix (hsr hi))
  have hv : j ∈ fiber r j := mem_fiber.mpr (hn.fix (hsr hj))
  obtain ⟨⟨u,v⟩,hm,hmin⟩ := exists_min_image (fiber r i ×ˢ fiber r j)
    (fun p => (x p.1 - x p.2)^2) ⟨(i,j),mem_product.mpr ⟨hu,hv⟩⟩
  refine ⟨u,(mem_product.mp hm).1,v,(mem_product.mp hm).2,?_⟩
  have hq : groupB M r i j * (x u - x v)^2 ≤ lap M (block r T) x := by
    refine le_trans ?_ (lap_rect hs (fiber_sub hi) (fiber_sub hj) x)
    simp only [groupB,hne,↓reduceIte,sum_mul]
    refine sum_le_sum fun k hk => sum_le_sum fun l hl => ?_
    have hkl : k ≠ l := fun e => hne ((mem_fiber.mp hk).symm.trans
      ((congrArg r e).trans (mem_fiber.mp hl)))
    exact mul_le_mul_of_nonneg_left (hmin (k,l) (mem_product.mpr ⟨hk,hl⟩))
      (neg_nonneg.mpr (hs.2 _ _ hkl))
  exact (mul_le_mul_iff_right₀ ht).mp
    ((mul_le_mul_of_nonneg_right hij (sq_nonneg _)).trans (hq.trans h))

private theorem oscillate (hs : sign M) (hn : Normal M r b ε)
    (hsr : T ⊆ roots r) (ht : 0 < t) (ht1 : t ≤ 1)
    (he : ε^2 ≤ 1) (ha : a ∈ T) (hl : linked T (groupB M r) t) (hk : T.card ≤ K)
    (x : V → ℝ) (y : ℝ) (hy : 0 ≤ y) (h : lap M (block r T) x ≤ t*y^2)
    (i : V) (hi : i ∈ block r T) : |x i - x a| ≤ (3*(K:ℝ)+1)*y := by
  have one (v : V) (hv : r v ∈ T) : |x v - x (r v)| ≤ y := by
    have hs' := fiber_sub (r := r) hv
    exact (sq_le_sq₀ (abs_nonneg _) hy).mp (by
      rw [sq_abs]
      exact (hn.osc x v).trans
        ((mul_le_of_le_one_left (lap_nonneg hs _ _) he).trans
          ((lap_rect hs hs' hs' x).trans (h.trans
            (mul_le_of_le_one_left (sq_nonneg y) ht1)))))
  have step (u v : V) (hu : u ∈ T) (hv : v ∈ T) (he : t ≤ groupB M r u v) :
      |x u - x v| ≤ 3*y := by
    obtain ⟨k,hk,l,hl,hkl⟩ := edge hs hn hsr ht hu hv he x y h
    have h1 := one k (by rwa [mem_fiber.mp hk])
    have h2 := one l (by rwa [mem_fiber.mp hl])
    rw [mem_fiber.mp hk] at h1
    rw [mem_fiber.mp hl] at h2
    have h3 : |x k - x l| ≤ y := (sq_le_sq₀ (abs_nonneg _) hy).mp (by rwa [sq_abs])
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  have path (n : ℕ) (j : V) (hj : j ∈ ball T (groupB M r) t a n) :
      |x j - x a| ≤ 3*(n:ℝ)*y := by
    induction n generalizing j with
    | zero => rw [ball,mem_singleton] at hj; simp [hj]
    | succ n ih =>
      rw [Nat.cast_succ]
      rcases ball_succ.mp hj with hj | ⟨hj,z,hz,he⟩
      · linarith [ih j hj]
      have h1 := ih z hz
      have h2 := step z j (ball_subset ha hz) hj he
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
  have h1 := path K _ (ball_mono hk (hl _ ha _ (mem_block.mp hi)))
  have h2 := one i (mem_block.mp hi)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem scaled_osc (hs : sign M) (hn : Normal M r b ε)
    (hsr : T ⊆ roots r) (ht : 0 < t) (ht1 : t ≤ 1)
    (he : ε^2 ≤ 1) (ha : a ∈ T) (hl : linked T (groupB M r) t) (hk : T.card ≤ K)
    (s : V → ℝ) (η : ℝ) (hη : 0 < η)
    (h : ∀ i ∈ block r T, ∀ j ∈ block r T,
      1 ≤ (t * (η / (3*K+1))^2) * (s i * s j))
    (x : V → ℝ) (i : V) (hi : i ∈ block r T) :
    (x i - x a)^2 ≤ η^2 * lap (scaled M s) (block r T) x := by
  let L := lap (scaled M s) (block r T) x
  have h0 := lap_scale hs s x _ h
  have hp : 0 < (3*(K:ℝ)+1) := by positivity
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_right ((lap_nonneg hs _ _).trans h0)
    (by positivity)
  let y := η / (3*K+1) * Real.sqrt L
  have hy : 0 ≤ y := by unfold y; positivity
  have hx : lap M (block r T) x ≤ t*y^2 := by
    unfold y
    rw [mul_pow,Real.sq_sqrt hL,←mul_assoc]
    exact h0
  have hu := oscillate hs hn hsr ht ht1 he ha hl hk x y hy hx i hi
  have heq : (3*(K:ℝ)+1)*y = η * Real.sqrt L := by unfold y; field_simp
  rw [heq] at hu
  have := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt hL] at this

end CDV
