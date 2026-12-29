import Mathlib.Algebra.Polynomial.Div
import Reduced30
open Polynomial Finset Matrix
namespace C30
noncomputable section

variable {s : ℕ} {U : I → PowerSeries ℚ} {p : Fin s → Row} {d : Fin s → ℕ}

def base (p : Fin s → Row) : Matrix (Fin s) I ℚ := Matrix.of fun i => val0 (p i)
def prev (p : Fin s → Row) (d : Fin s → ℕ) : Matrix (Fin s) I ℚ :=
  Matrix.of fun i => term (p i) (d i - 1)

def combo (p : Fin s → Row) (a : Fin s → ℚ) (b : Fin s → ℕ) : Row :=
  fun i => ∑ j, C (a j) * (p j i * X ^ b j)

lemma coesum {α : Type} [Fintype α] (f : α → ℚ[X]) :
    ((∑ x, f x : ℚ[X]) : PowerSeries ℚ) = ∑ x, (f x : PowerSeries ℚ) :=
  map_sum Polynomial.coeToPowerSeries.ringHom _ _

lemma rel_combo (g : Stage U p d) (a b) : rel U (combo p a b) := by
  unfold rel combo
  simp only [coesum, Polynomial.coe_mul, Finset.sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  have h := g.rels i
  unfold rel at h
  calc
    _ = ((C (a i) : ℚ[X]) : PowerSeries ℚ) * (↑(X^b i : ℚ[X]) * ∑ j, (p i j : PowerSeries ℚ) * U j) := by
      simp only [Finset.mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ = 0 := by rw [h]; simp

lemma rel_sub {q r} (hq : rel U q) (hr : rel U r) : rel U (q - r) := by
  unfold rel at *
  simp only [Pi.sub_apply, Polynomial.coe_sub, sub_mul, sum_sub_distrib,hq,hr,sub_zero]

lemma term_sub (q r : Row) (m : ℕ) : term (q - r) m = term q m - term r m := by
  ext i
  simp [term,sub_mul]

lemma val_sub (q r : Row) : val0 (q - r) = val0 q - val0 r := by
  ext i
  simp [val0]

lemma coeff_combo (a : Fin s → ℚ) (b : Fin s → ℕ) (p : Fin s → Row) (k : ℕ) (i : I) :
    term (combo p a b) k i =
      ∑ j, a j * (if b j ≤ k then term (p j) (k - b j) i else 0) := by
  unfold term combo
  rw [Finset.sum_mul, finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, mul_right_comm (p j i), coeff_C_mul, coeff_mul_X_pow']

lemma base_combo (a : Fin s → ℚ) (b : Fin s → ℕ) (p : Fin s → Row) :
    val0 (combo p a b) = (fun i => if b i = 0 then a i else 0) ᵥ* base p := by
  funext i
  simp only [val0, combo, vecMul, dotProduct, base, Matrix.of_apply, finsetSum_coeff, coeff_C_mul,
    coeff_mul_X_pow']
  apply sum_congr rfl
  intro j _
  by_cases h : b j = 0 <;> simp [h]

lemma bd_combo (g : Stage U p d) (a b) (n : ℕ) (ha : ∀ i, n < d i + b i → a i = 0) :
    bound (combo p a b) n := by
  intro k hk
  funext i
  rw [coeff_combo]
  refine sum_eq_zero fun j _ => ?_
  by_cases e : n < d j + b j
  · rw [ha j e,zero_mul]
  rw [ite_eq_left (by omega : b j ≤ k), g.bounds j _ (by omega), Pi.zero_apply,mul_zero]

def shiftBy (d : Fin s → ℕ) (n : ℕ) (j : Fin s) := n - d j
def layer (d : Fin s → ℕ) (n : ℕ) (a : Fin s → ℚ) (j : Fin s) := if n ≤ d j then a j else 0

lemma layer_limit (g : Stage U p d) (lo : Low U) (j : Fin s) : 4 < d j := by
  by_contra! e
  have hz : p j = 0 := lo (p j) (fun i hi => ((bd_iff _ _ |>.mp (g.bounds j)) i hi).trans e) (g.rels j)
  have he : Pi.single j (1:ℚ) ᵥ* leads p d = 0 := by
    rw [single_vecMul]
    ext i
    simp [leads,term,hz]
  have eq := g.inj (he.trans (zero_vecMul _).symm)
  simpa using congrFun eq j

lemma eliminate (g : Stage U p d) (lo : Low U) (cv : ∀ n, covers U p d n)
    {q : Row} {n : ℕ} (hr : rel U q) (hb : bound q n) :
    ∃ (a : Fin s → ℚ) (r : Row), (∀ i, n < d i → a i = 0) ∧ rel U r ∧ bound r (n-1) ∧
      term q n = a ᵥ* leads p d ∧
      term q (n-1) = a ᵥ* prev p d + term r (n-1) ∧
      val0 q = layer d n a ᵥ* base p + val0 r := by
  obtain ⟨a,ha,hs⟩ := cv n q hr hb
  let b := shiftBy d n
  let z := combo p a b
  have lead : term z n = a ᵥ* leads p d := by
    funext i
    rw [coeff_combo]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : n < d j
    · rw [hs _ hj,zero_mul,zero_mul]
    have h : b j = n - d j := rfl
    rw [ite_eq_left (by omega : b j ≤ n),show n-b j = d j by omega]
    rfl
  have second : term z (n-1) = a ᵥ* prev p d := by
    funext i
    rw [coeff_combo]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : n < d j
    · rw [hs _ hj,zero_mul,zero_mul]
    have h : b j = n - d j := rfl
    have := layer_limit g lo j
    rw [ite_eq_left (by omega : b j ≤ n-1),show n-1-b j = d j-1 by omega]
    rfl
  have ev : val0 z = layer d n a ᵥ* base p := by
    rw [base_combo]
    simp only [b,shiftBy,Nat.sub_eq_zero_iff_le]
    rfl
  have bz : bound z n := bd_combo g a b n (by
    intro i h
    unfold b shiftBy at h
    exact hs _ (by omega))
  refine ⟨a, q-z, hs, rel_sub hr (rel_combo g a b), shrink (n:=n) ?_ ?_,ha.symm,?_,?_⟩
  · intro k hk
    rw [term_sub,hb _ hk,bz _ hk, sub_zero]
  · rw [term_sub,lead,ha,sub_self]
  · rw [term_sub,second,add_sub_cancel]
  · rw [val_sub,ev,add_sub_cancel]

lemma evSpan (g : Stage U p d) (lo : Low U) (cv : ∀ n, covers U p d n)
    {n : ℕ} {q : Row} (hr : rel U q) (hb : bound q n) :
    ∃ a : Fin s → ℚ, val0 q = a ᵥ* base p ∧ ∀ i, n < d i → a i = 0 := by
  induction n generalizing q with
  | zero =>
    have hz := lo q (fun i hi => ((bd_iff _ _ |>.mp hb) i hi).trans (by decide)) hr
    subst q
    exact ⟨0, by ext i; simp [val0],fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨a,r,h,hr',hb',_,_,ev⟩ := eliminate g lo cv hr hb
    obtain ⟨b,e,eb⟩ := ih hr' hb'
    refine ⟨layer d (n+1) a + b, by rw [ev,e,add_vecMul], ?_⟩
    intro i hi
    simp [layer, h i hi, eb i (by omega)]

lemma ev_inj (g : Stage U p d) (lo : Low U) (cv : ∀ n, covers U p d n) :
    Function.Injective (base p).vecMul := by
  classical
  suffices ker : ∀ a, a ᵥ* base p = 0 → a = 0 by
    intro a b h
    exact sub_eq_zero.mp (ker _ (by rw [sub_vecMul]; exact sub_eq_zero.mpr h))
  intro a h
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  let F := univ.filter fun j => a j ≠ 0
  obtain ⟨j,hj,hm⟩ := exists_max_image F d ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have aj := (mem_filter.mp hj).2
  let n := d j
  have pos : 4 < n := layer_limit g lo _
  have ha : ∀ i, n < d i → a i = 0 := by
    intro i h
    by_contra e
    exact h.not_ge (hm i (mem_filter.mpr ⟨mem_univ _,e⟩))
  let q := combo p a 0
  have hq : rel U q := rel_combo g _ _
  have bq : bound q n := bd_combo g a 0 n (by simpa using ha)
  have vq : val0 q = 0 := by rw [base_combo]; simpa using h
  have ex : ∀ i, ∃ r, q i = X * r := fun i => X_dvd_iff.mpr (congrFun vq i)
  choose r eq using ex
  have hr : rel U r := by
    apply (mul_eq_zero.mp (show PowerSeries.X * (∑ i, (r i : PowerSeries ℚ) * U i) = 0 from ?_)).resolve_left
      PowerSeries.X_ne_zero
    simpa only [rel,eq,Polynomial.coe_mul,Polynomial.coe_X,mul_assoc,Finset.mul_sum] using hq
  have sh : ∀ k, term r k = term q (k+1) := by
    intro k
    funext i
    simp only [term,eq,mul_assoc,coeff_X_mul]
  have br : bound r (n-1) := by
    intro k hk
    rw [sh,bq _ (by omega)]
  obtain ⟨b,eb,hb⟩ := cv (n-1) r hr br
  have eqb : layer d n a = b := by
    apply g.inj
    change layer d n a ᵥ* leads p d = b ᵥ* leads p d
    rw [eb,sh,show n-1+1=n by omega]
    funext i
    rw [coeff_combo]
    simp only [vecMul, dotProduct]
    refine sum_congr rfl fun k _ => ?_
    simp only [Pi.zero_apply,Nat.zero_le,↓reduceIte,tsub_zero,layer,leads,Matrix.of_apply]
    rcases lt_trichotomy n (d k) with e|e|e
    · simp [ha _ e]
    · rw [e]; simp
    · simp [e.not_ge,g.bounds _ _ e]
  have hz := congrFun eqb j
  rw [layer,ite_eq_left (le_refl _),hb j (show n-1 < n by omega)] at hz
  exact aj hz

lemma extract (g : Stage U p d) (lo : Low U) (cv : ∀ n, covers U p d n)
    (i : Fin s) {q : Row} (hr : rel U q) (hb : bound q (d i+1)) :
    ∃ a b c : Fin s → ℚ, term q (d i+1) = a ᵥ* leads p d ∧
      term q (d i) = a ᵥ* prev p d + b ᵥ* leads p d ∧
      val0 q = c ᵥ* base p ∧ b i = c i := by
  obtain ⟨a,r,_,hr',hb',top,nxt,ev⟩ := eliminate g lo cv hr hb
  change bound r (d i) at hb'
  change term q (d i) = _ + term r (d i) at nxt
  obtain ⟨b,t,_,ht,bt,top',_,ev'⟩ := eliminate g lo cv hr' hb'
  obtain ⟨c,ec,hc⟩ := evSpan g lo cv ht bt
  refine ⟨a,b,layer d (d i+1) a + (layer d (d i) b + c),top,?_,?_,?_⟩
  · rw [nxt,top']
  · rw [ev,ev',ec,add_vecMul,add_vecMul]
  · have h := layer_limit g lo i
    simp [layer,hc i (by omega)]

lemma no_rows (g : Stage U p d) (lo : Low U) (cv : ∀ n, covers U p d n)
    (h : s = 0) : Independent U := by
  subst s
  intro q hr
  obtain ⟨n,hb⟩ := bd_some q
  induction n with
  | zero => exact lo _ (fun i hi => ((bd_iff _ _).mp hb i hi).trans (by decide)) hr
  | succ n ih =>
    obtain ⟨a,e,_⟩ := cv (n+1) q hr hb
    exact ih (shrink hb (by rw [← e]; simp))

end
end C30
