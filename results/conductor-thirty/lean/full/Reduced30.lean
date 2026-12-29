import Core30
open Polynomial Finset Matrix
namespace C30
noncomputable section
abbrev Row := I → ℚ[X]
abbrev Vect := I → ℚ

def rel (U : I → PowerSeries ℚ) (p : Row) := (∑ i, (p i : PowerSeries ℚ) * U i) = 0
def term (p : Row) (n : ℕ) : Vect := fun i => (p i * X ^ w i).coeff n
def val0 (p : Row) : Vect := fun i => (p i).coeff 0
def bound (p : Row) (n : ℕ) := ∀ m, n < m → term p m = 0
variable {s : ℕ}
def leads (p : Fin s → Row) (d : Fin s → ℕ) : Matrix (Fin s) I ℚ :=
  Matrix.of fun i => term (p i) (d i)
def gen (p : Fin s → Row) (d : Fin s → ℕ) (n : ℕ) (v : Vect) :=
  ∃ a : Fin s → ℚ, a ᵥ* leads p d = v ∧ ∀ i, n < d i → a i = 0


lemma consRow (p : Fin s → Row) (d : Fin s → ℕ) (q : Row) (n : ℕ) (c : Fin (s+1) → ℚ) :
    c ᵥ* leads (Fin.cons q p) (Fin.cons n d) =
    c 0 • term q n + (fun i : Fin s => c i.succ) ᵥ* leads p d := by
  ext j
  simp only [vecMul, dotProduct, Fin.sum_univ_succ, leads, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

def covers (U : I → PowerSeries ℚ) (p : Fin s → Row) (d : Fin s → ℕ) (n : ℕ) :=
  ∀ q : Row, rel U q → bound q n → gen p d n (term q n)

structure Stage (U : I → PowerSeries ℚ) (p : Fin s → Row) (d : Fin s → ℕ) where
  rels : ∀ i, rel U (p i)
  bounds : ∀ i, bound (p i) (d i)
  inj : Function.Injective (leads p d).vecMul
  m : ℕ
  small : ∀ i, d i ≤ m
  ok : ∀ n < m, covers U p d n

variable {U : I → PowerSeries ℚ} {p : Fin s → Row} {d : Fin s → ℕ}
lemma extend (g : Stage U p d) (no : ¬ ∀ n, covers U p d n) :
    ∃ (p' : Fin (s+1) → Row) (d' : Fin (s+1) → ℕ), Nonempty (Stage U p' d') := by
  classical
  have hex := not_forall.mp no
  let n := Nat.find hex
  have hn : ¬ covers U p d n := Nat.find_spec hex
  have early : ∀ r < n, covers U p d r := fun r hr => by
    by_contra bad
    exact Nat.find_min hex hr bad
  have hm : g.m ≤ n := le_of_not_gt fun h => hn (g.ok n h)
  unfold covers at hn
  push Not at hn
  obtain ⟨q,rq,bq,hq⟩ := hn
  let p' : Fin (s+1) → Row := Fin.cons q p
  let d' : Fin (s+1) → ℕ := Fin.cons n d
  refine ⟨p',d',⟨⟨?_,?_,?_,n,?_,?_⟩⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [p'] using rq
    | succ i => simpa [p'] using g.rels i
  · intro i
    cases i using Fin.cases with
    | zero => simpa [p',d'] using bq
    | succ i => simpa [p',d'] using g.bounds i
  · have ker : ∀ a, a ᵥ* leads p' d' = 0 → a = 0 := by
      intro a ha
      unfold p' d' at ha
      rw [consRow] at ha
      let u := fun i : Fin s => a i.succ
      have az : a 0 = 0 := by
        by_contra h
        apply hq
        refine ⟨(-(a 0)⁻¹) • u, ?_,fun i hi => False.elim (hi.not_ge ((g.small i).trans hm))⟩
        have eq : u ᵥ* leads p d = -(a 0 • term q n) := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ha)
        rw [smul_vecMul, eq, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ h, neg_smul, one_smul, neg_neg]
      rw [az, zero_smul, zero_add] at ha
      have hz : u = 0 := g.inj (ha.trans (zero_vecMul _).symm)
      funext i
      cases i using Fin.cases with
      | zero => exact az
      | succ i => exact congrFun hz i
    intro a b h
    exact sub_eq_zero.mp (ker _ (by rw [sub_vecMul]; exact sub_eq_zero.mpr h))
  · intro i
    cases i using Fin.cases with
    | zero => simp [d']
    | succ i => simpa [d'] using (g.small i).trans hm
  · intro k hk v hv hb
    obtain ⟨a,e,ha⟩ := early k hk v hv hb
    refine ⟨Fin.cons 0 a,?_,?_⟩
    · unfold p' d'
      rw [consRow]
      simpa using e
    · intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa [d'] using ha i

theorem reduced (U : I → PowerSeries ℚ) :
    ∃ (s : ℕ) (p : Fin s → Row) (d : Fin s → ℕ), Nonempty (Stage U p d) ∧ ∀ n, covers U p d n := by
  classical
  by_contra h
  have aux : ∀ s : ℕ, ∃ (p : Fin s → Row) (d : Fin s → ℕ), Nonempty (Stage U p d) := by
    intro r
    induction r with
    | zero =>
      refine ⟨0,0,⟨⟨fun i => i.elim0,fun i => i.elim0,?_,0,fun i => i.elim0,?_⟩⟩⟩
      · exact fun _ _ _ => Subsingleton.elim _ _
      · exact fun _ h => False.elim (Nat.not_lt_zero _ h)
    | succ k ih =>
      obtain ⟨q,e,⟨g⟩⟩ := ih
      exact extend g fun full => h ⟨k,q,e,⟨g⟩,full⟩
  obtain ⟨q,e,⟨g⟩⟩ := aux 41
  have hh := (Matrix.vecMul_injective_iff.mp g.inj).fintype_card_le_finrank
  simp [I] at hh

theorem rightInv {L : Matrix (Fin s) I ℚ} (h : Function.Injective L.vecMul) :
    ∃ R : Matrix I (Fin s) ℚ, L * R = 1 := by
  obtain ⟨u, hu⟩ := LinearMap.exists_leftInverse_of_injective L.vecMulLinear
    (LinearMap.ker_eq_bot.mpr h)
  refine ⟨(LinearMap.toMatrix' u)ᵀ, ?_⟩
  apply Matrix.ext_iff_vecMul.mpr
  intro v
  rw [← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec, Matrix.vecMul_one]
  exact DFunLike.congr_fun hu v

lemma bd_iff (q : Row) (n : ℕ) : bound q n ↔ ∀ i, q i ≠ 0 → (q i).natDegree + w i ≤ n := by
  constructor
  · intro h i hi
    by_contra! e
    have eq := congrFun (h _ e) i
    simp only [term, coeff_mul_X_pow, coeff_natDegree, Pi.zero_apply] at eq
    exact leadingCoeff_ne_zero.mpr hi eq
  · intro h m hm
    funext i
    by_cases hi : q i = 0
    · simp [term,hi]
    exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_mul_X_pow _ hi]; exact lt_of_le_of_lt (h i hi) hm)

lemma shrink {q : Row} {n : ℕ} (hb : bound q n) (ht : term q n = 0) :
    bound q (n-1) := by
  intro k hk
  rcases (show k = n ∨ n < k by omega) with rfl|h
  · exact ht
  exact hb _ h

lemma bd_some (q : Row) : ∃ n, bound q n := by
  refine ⟨univ.sup fun i => (q i).natDegree + w i, (bd_iff q _).mpr ?_⟩
  intro i _
  exact le_sup (f := fun j => (q j).natDegree + w j) (mem_univ i)
end
end C30
