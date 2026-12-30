import Mathlib

/-! Section 4. Equality of the prime supports on the two parametrized curves.
All divisibility is in the integers so the factors may be freely rearranged. -/
namespace ConsecutiveProducts

def sameSupport (m n : ℤ) : Prop :=
  ∀ p : ℤ, Prime p → (p ∣ m*(m+1) ↔ p ∣ n*(n+1))

private theorem from_two {p : ℤ} (hp : p ∣ 2) (n : ℤ) :
    p ∣ n*(n+1) := hp.trans (Int.two_dvd_mul_add_one n)

theorem cubic_support (t m n : ℤ)
    (hm : 3*m = t^2-4) (hn : 4*n = t^3-3*t-2)
    (hclass : t^2 % 9 = 1 ∨ t^2 % 9 = 4) : sameSupport m n := by
  have e : 16*(n*(n+1)) = 27*(m*(m+1))*(m+1) := by
    linear_combination (4*n+t^3-3*t+2)*hn -
      ((3*m+3)^2+(t^2-4)*(3*m+3)+(t^2-4)*(t^2-1))*hm
  have d : 3 ∣ m*(m+1) := by
    rcases hclass with h|h
    · exact dvd_mul_of_dvd_right (show (3:ℤ) ∣ m+1 by omega) _
    · exact dvd_mul_of_dvd_left (show (3:ℤ) ∣ m by omega) _
  intro p hp
  constructor
  · intro h
    have a : p ∣ 16*(n*(n+1)) := e.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    rcases hp.dvd_mul.mp a with u|u
    · exact from_two (hp.dvd_of_dvd_pow (n:=4) (a:=(2:ℤ)) (by norm_num; exact u)) _
    · exact u
  · intro h
    have a : p ∣ 27*(m*(m+1))*(m+1) := by rw [← e]; exact dvd_mul_of_dvd_right h _
    rcases hp.dvd_mul.mp a with u|u
    · rcases hp.dvd_mul.mp u with z|z
      · exact (hp.dvd_of_dvd_pow (n:=3) (a:=(3:ℤ)) (by norm_num; exact z)).trans d
      · exact z
    · exact dvd_mul_of_dvd_right u _

theorem quartic_support (t m n : ℤ)
    (hm : 2*m = 2*t^3-3*t-1) (hn : 3*(n+1) = 4*(t^2-1)^2)
    (hclass : t % 6 = 1 ∨ t % 6 = 5) : sameSupport m n := by
  obtain ⟨a,ha⟩ : (6:ℤ) ∣ t^2 - 1 := by
    rcases hclass with h|h
    · have e : t = 6*(t/6)+1 := by omega
      refine ⟨6*(t/6)^2+2*(t/6), ?_⟩
      linear_combination (t+6*(t/6)+1)*e
    · have e : t = 6*(t/6)+5 := by omega
      refine ⟨6*(t/6)^2+10*(t/6)+4, ?_⟩
      linear_combination (t+6*(t/6)+5)*e
  have n1 : n+1 = 48*a^2 := by rw [ha] at hn; linarith
  have e : 2*(m*(m+1)) = 9*a*n := by
    have e1 : 4*(m*(m+1)) = (t^2-1)*(4*(t^2-1)^2-3) := by
      linear_combination (2*m+2*t^3-3*t+1)*hm
    have e2 : 4*(t^2-1)^2-3 = 3*n := by linarith
    rw [e2,ha] at e1
    linarith
  have d3 : (3:ℤ) ∣ n+1 := ⟨16*a^2, by rw [n1]; ring⟩
  intro p hp
  constructor
  · intro h
    have h' : p ∣ 9*a*n := by rw [← e]; exact dvd_mul_of_dvd_right h _
    rcases hp.dvd_mul.mp h' with u|u
    · apply dvd_mul_of_dvd_right
      rcases hp.dvd_mul.mp u with v|v
      · exact (hp.dvd_of_dvd_pow (a:=(3:ℤ)) (n:=2) (by norm_num; exact v)).trans d3
      · rw [n1]; exact dvd_mul_of_dvd_right (dvd_pow v (by decide : 2 ≠ 0)) _
    · exact dvd_mul_of_dvd_left u _
  · intro h
    have cancel : p ∣ 9*a*n → p ∣ m*(m+1) := by
      rw [← e]
      exact fun h' => (hp.dvd_mul.mp h').elim (fun h2 => from_two h2 _) id
    rcases hp.dvd_mul.mp h with u|u
    · exact cancel (dvd_mul_of_dvd_right u _)
    · rw [n1] at u
      rcases hp.dvd_mul.mp u with z|z
      · rw [show (48:ℤ)=2^4*3 by norm_num] at z
        rcases hp.dvd_mul.mp z with w|w
        · exact from_two (hp.dvd_of_dvd_pow w) _
        · exact cancel (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (w.trans (show (3:ℤ) ∣ 9 by decide)) _) _)
      · exact cancel (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow z) _) _)

theorem cubic_family (t : ℤ) (h : 5 ≤ t) (h4 : ¬4 ∣ t)
    (h9 : t^2 % 9 = 1 ∨ t^2 % 9 = 4) :
    ∃ m n : ℤ, 3*m = t^2-4 ∧ 4*n = t^3-3*t-2 ∧ 1 < m ∧ m < n ∧ sameSupport m n := by
  obtain ⟨m,em⟩ : (3:ℤ) ∣ t^2-4 := by omega
  have hn : (4:ℤ) ∣ t^3 - 3*t - 2 := by
    let r := t%4
    have hr : r = 1 ∨ r = 2 ∨ r = 3 := by dsimp [r]; omega
    have hd : (4:ℤ) ∣ t-r := by dsimp [r]; omega
    have hu : (4:ℤ) ∣ r^3-3*r-2 := by rcases hr with eq|eq|eq <;> rw [eq] <;> decide
    rw [show t^3-3*t-2 = (t-r)*(t^2+t*r+r^2-3)+(r^3-3*r-2) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) hu
  obtain ⟨n,en⟩ := hn
  refine ⟨m,n,em.symm,en.symm,?_,?_,cubic_support t m n em.symm en.symm h9⟩
  · nlinarith
  · have : 0 < 3*(t^3-3*t-2) - 4*(t^2-4) := by
      generalize he : t-5 = u
      have hu : 0 ≤ u := by omega
      rw [show t=u+5 by omega]
      ring_nf
      positivity
    linarith

theorem quartic_family (t : ℤ) (h : 5 ≤ t) (h6 : t % 6 = 1 ∨ t % 6 = 5) :
    ∃ m n : ℤ, 2*m = 2*t^3-3*t-1 ∧ 3*(n+1) = 4*(t^2-1)^2 ∧
      1 < m ∧ m < n ∧ sameSupport m n := by
  obtain ⟨m,em⟩ : (2:ℤ) ∣ 2*t^3-3*t-1 := by omega
  have hd : (3:ℤ) ∣ t^2-1 := by
    rw [show t^2-1 = (t-1)*(t+1) by ring]
    rcases h6 with h6|h6
    · exact dvd_mul_of_dvd_left (by omega : (3:ℤ) ∣ t-1) _
    · exact dvd_mul_of_dvd_right (by omega : (3:ℤ) ∣ t+1) _
  obtain ⟨v,ev⟩ : (3:ℤ) ∣ 4*(t^2-1)^2 :=
    dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _
  have en : 3*((v-1)+1) = 4*(t^2-1)^2 := by linarith
  refine ⟨m,v-1,em.symm,en,?_,?_,quartic_support t m (v-1) em.symm en h6⟩
  · have : 0 < 2*t^3-3*t-3 := by
      generalize he : t-5 = u
      have hu : 0 ≤ u := by omega
      rw [show t=u+5 by omega]
      ring_nf
      positivity
    linarith
  · have : 0 < 2*(4*(t^2-1)^2-3) - 3*(2*t^3-3*t-1) := by
      generalize he : t-5 = u
      have hu : 0 ≤ u := by omega
      rw [show t=u+5 by omega]
      ring_nf
      positivity
    linarith

end ConsecutiveProducts
#print axioms ConsecutiveProducts.cubic_support
#print axioms ConsecutiveProducts.quartic_support
#print axioms ConsecutiveProducts.cubic_family
#print axioms ConsecutiveProducts.quartic_family

namespace ConsecutiveProducts
open Finset
noncomputable section
open scoped Classical

def admissible3 (t : ℕ) : Bool :=
  decide (¬4 ∣ t ∧ (t^2 % 9 = 1 ∨ t^2 % 9 = 4))

def admissible4 (t : ℕ) : Bool :=
  decide (t % 6 = 1 ∨ t % 6 = 5)

private theorem full_period (A : ℕ → Bool)
    (h : ∀ i j, A (36*i+j) = A j)
    (h₀ : ((range 36).filter fun t => A t).card = 12) (q : ℕ) :
    ((range (36*q)).filter fun t => A t).card = 12*q := by
  rw [card_filter] at h₀ ⊢
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.mul_succ]
    apply congrArg (fun x : ℕ => 12*q+x)
    refine Eq.trans ?_ h₀
    apply sum_congr rfl
    intro i hi
    rw [h]

private theorem step3 (i j : ℕ) : admissible3 (36*i+j) = admissible3 j := by
  have : (36*i+j)^2 % 9 = j^2 % 9 := by
    rw [show (36*i+j)^2 = 9*(144*i^2 + 8*i*j)+j^2 by ring]
    omega
  unfold admissible3
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, this]
  omega

private theorem step4 (i j : ℕ) : admissible4 (36*i+j) = admissible4 j := by
  unfold admissible4
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem count_blocks (q : ℕ) :
    ((range (36*q)).filter fun t => admissible3 t).card = 12*q ∧
    ((range (36*q)).filter fun t => admissible4 t).card = 12*q := by
  exact ⟨full_period _ step3 (by decide +kernel) q,
         full_period _ step4 (by decide +kernel) q⟩

/-- Count any cutoff between the two outer parameter intervals. -/
private theorem count_near (A : ℕ → Bool) (S : Finset ℕ)
    (h : ∀ q, ((range (36*q)).filter fun t => A t).card = 12*q)
    {r : ℝ} (hr : 0 ≤ r)
    (lower : ∀ t : ℕ, A t → 5 ≤ t → (t:ℝ) < r → t ∈ S)
    (upper : ∀ t ∈ S, A t ∧ (t:ℝ) < r+2) :
    |(S.card : ℝ) - r/3| ≤ 17 := by
  let q := ⌊r / 36⌋₊
  have hq : (q:ℝ) ≤ r / 36 := Nat.floor_le (by positivity)
  have hq' : r / 36 < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have l : ((range (36*q)).filter fun t => A t) ⊆ S ∪ range 5 := by
    intro t ht
    obtain ⟨ht,ha⟩ := mem_filter.mp ht
    apply mem_union.mpr
    by_cases h₅ : 5 ≤ t
    · have ht' : (t:ℝ) < 36*q := by exact_mod_cast mem_range.mp ht
      exact Or.inl (lower t ha h₅ (by linarith))
    · exact Or.inr (mem_range.mpr (by omega))
  let p := ⌊(r+2)/36⌋₊
  have hp : (p:ℝ) ≤ (r+2)/36 := Nat.floor_le (by positivity)
  have hp' : (r+2)/36 < (p:ℝ)+1 := Nat.lt_floor_add_one _
  have u : S ⊆ ((range (36*(p+1))).filter fun t => A t) := by
    intro t ht
    obtain ⟨ha,ht⟩ := upper t ht
    refine mem_filter.mpr ⟨mem_range.mpr ?_,ha⟩
    have : (t:ℝ) < 36*((p:ℝ)+1) := by linarith
    exact_mod_cast this
  have l' := (card_le_card l).trans (card_union_le S (range 5))
  have u' := card_le_card u
  rw [h, card_range] at l'
  rw [h] at u'
  have a : 12*(q:ℝ) ≤ S.card + (5:ℝ) := by exact_mod_cast l'
  have b : (S.card:ℝ) ≤ 12*((p:ℝ)+1) := by exact_mod_cast u'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end ConsecutiveProducts

namespace ConsecutiveProducts
open Finset
noncomputable section
open scoped Classical

def pair3 (t : ℕ) : ℤ × ℤ :=
  (((t:ℤ)^2-4)/3, ((t:ℤ)^3-3*t-2)/4)

def pair4 (t : ℕ) : ℤ × ℤ :=
  ((2*(t:ℤ)^3-3*t-1)/2, (4*((t:ℤ)^2-1)^2)/3-1)

theorem pair3_spec {t : ℕ} (ht : 5 ≤ t) (ha : admissible3 t) :
    3*(pair3 t).1 = (t:ℤ)^2-4 ∧ 4*(pair3 t).2 = (t:ℤ)^3-3*t-2 ∧
    1 < (pair3 t).1 ∧ (pair3 t).1 < (pair3 t).2 ∧
    sameSupport (pair3 t).1 (pair3 t).2 := by
  simp only [admissible3, decide_eq_true_eq] at ha
  have h4 : ¬(4:ℤ) ∣ (t:ℤ) := by exact_mod_cast ha.1
  have h9 : (t:ℤ)^2 % 9 = 1 ∨ (t:ℤ)^2 % 9 = 4 := by exact_mod_cast ha.2
  obtain ⟨m,n,hm,hn,h⟩ := cubic_family t (by omega) h4 h9
  have ep : pair3 t = (m,n) := by
    unfold pair3
    rw [← hm, ← hn, Int.ediv_eq_of_eq_mul_right (by decide : (3:ℤ) ≠ 0) rfl,
        Int.ediv_eq_of_eq_mul_right (by decide : (4:ℤ) ≠ 0) rfl]
  rw [ep]
  exact ⟨hm,hn,h⟩

theorem pair4_spec {t : ℕ} (ht : 5 ≤ t) (ha : admissible4 t) :
    2*(pair4 t).1 = 2*(t:ℤ)^3-3*t-1 ∧ 3*((pair4 t).2+1) = 4*((t:ℤ)^2-1)^2 ∧
    1 < (pair4 t).1 ∧ (pair4 t).1 < (pair4 t).2 ∧
    sameSupport (pair4 t).1 (pair4 t).2 := by
  simp only [admissible4, decide_eq_true_eq] at ha
  have h6 : (t:ℤ)%6=1 ∨ (t:ℤ)%6=5 := by exact_mod_cast ha
  obtain ⟨m,n,hm,hn,h⟩ := quartic_family t (by omega) h6
  have ep : pair4 t = (m,n) := by
    unfold pair4
    rw [← hm, ← hn, Int.ediv_eq_of_eq_mul_right (by decide : (2:ℤ) ≠ 0) rfl,
        Int.ediv_eq_of_eq_mul_right (by decide : (3:ℤ) ≠ 0) rfl]
    simp
  rw [ep]
  exact ⟨hm,hn,h⟩

theorem distinct_families {u v m n : ℤ} (hv : 5 ≤ v) (h : 0 < n)
    (hm : 3*m = u^2-4) (hn : 4*n = u^3-3*u-2)
    (hm' : 2*m = 2*v^3-3*v-1) (hn' : 3*(n+1) = 4*(v^2-1)^2) : False := by
  have e3 : 16*(n*(n+1)) = 27*(m*(m+1))*(m+1) := by
    linear_combination (4*n+u^3-3*u+2)*hn -
      ((3*m+3)^2+(u^2-4)*(3*m+3)+(u^2-4)*(u^2-1))*hm
  have e4 : 4*(m*(m+1)) = 3*(v^2-1)*n := by
    linear_combination (2*m+2*v^3-3*v+1)*hm' - (v^2-1)*hn'
  have eq : 64*(n+1) = 81*(m+1)*(v^2-1) := by
    apply mul_left_cancel₀ h.ne'
    linear_combination 4*e3 + 27*(m+1)*e4
  have p : 0 < v^2-1 := by nlinarith
  have q : 256*(v^2-1) = 243*(m+1) := by
    apply mul_left_cancel₀ p.ne'
    linear_combination 3*eq - 64*hn'
  have z : 2*(v^2-1) < m+1 := by
    have : 0 < 2*v^3-4*v^2-3*v+5 := by
      generalize he : v-5 = t
      have ht : 0 ≤ t := by omega
      rw [show v=t+5 by omega]
      ring_nf
      positivity
    linarith
  linarith

theorem disjoint_pairs {u v : ℕ} (hu : 5 ≤ u) (hv : 5 ≤ v)
    (ha : admissible3 u) (hb : admissible4 v) : pair3 u ≠ pair4 v := by
  intro he
  have h := pair3_spec hu ha
  rw [he] at h
  obtain ⟨hm,hn,_⟩ := pair4_spec hv hb
  exact distinct_families (by exact_mod_cast hv : (5:ℤ) ≤ v)
    ((show 0 < (pair4 v).1 by linarith [h.2.2.1]).trans h.2.2.2.1) h.1 h.2.1 hm hn

end
end ConsecutiveProducts

namespace ConsecutiveProducts
open Finset
noncomputable section
open scoped Classical

/-- The exact set counted in Erdős's question, with a strict real cutoff. -/
def solutions (X : ℝ) : Finset (ℤ × ℤ) :=
  ((Icc 2 ⌊X⌋ : Finset ℤ) ×ˢ (Icc 2 ⌊X⌋ : Finset ℤ)).filter
    (fun z => z.1 < z.2 ∧ (z.2:ℝ) < X ∧ sameSupport z.1 z.2)

theorem mem_solutions {X : ℝ} {z : ℤ × ℤ} :
    z ∈ solutions X ↔ 1 < z.1 ∧ z.1 < z.2 ∧ (z.2:ℝ) < X ∧ sameSupport z.1 z.2 := by
  constructor
  · intro hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    have := (mem_Icc.mp (mem_product.mp hz).1).1
    exact ⟨by omega,h⟩
  rintro ⟨a,b,c,d⟩
  have : z.2 ≤ ⌊X⌋ := Int.le_floor.mpr c.le
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩,b,c,d⟩

def root3 (X : ℝ) := (4*X)^((3:ℝ)⁻¹)
def root4 (X : ℝ) := (3*X/4)^((4:ℝ)⁻¹)

private theorem bound3 {X : ℝ} (hx : 0 ≤ X) {t : ℕ} (ht : 5 ≤ t) (ha : admissible3 t) :
    ((t:ℝ) < root3 X → ((pair3 t).2:ℝ) < X) ∧
    (((pair3 t).2:ℝ) < X → (t:ℝ) < root3 X + 2) := by
  have er : root3 X ^ 3 = 4*X := by
    simpa only [root3,Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (show 0 ≤ 4*X by positivity) (by decide : 3 ≠ 0)
  have hr : 0 ≤ root3 X := by unfold root3; positivity
  have et : (5:ℝ) ≤ t := by exact_mod_cast ht
  have e : 4*((pair3 t).2:ℝ) = (t:ℝ)^3-3*t-2 := by exact_mod_cast (pair3_spec ht ha).2.1
  constructor
  · intro h
    have := pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0)
    linarith
  intro h
  have w : ((t:ℝ)-2)^3 < root3 X ^ 3 := by nlinarith [sq_nonneg ((t:ℝ)-5)]
  linarith [(pow_lt_pow_iff_left₀ (by linarith : 0 ≤ (t:ℝ)-2) hr (by decide : 3 ≠ 0)).mp w]

private theorem bound4 {X : ℝ} (hx : 0 ≤ X) {t : ℕ} (ht : 5 ≤ t) (ha : admissible4 t) :
    ((t:ℝ) < root4 X → ((pair4 t).2:ℝ) < X) ∧
    (((pair4 t).2:ℝ) < X → (t:ℝ) < root4 X + 2) := by
  have er : root4 X ^ 4 = 3*X/4 := by
    simpa only [root4,Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (show 0 ≤ 3*X/4 by positivity) (by decide : 4 ≠ 0)
  have hr : 0 ≤ root4 X := by unfold root4; positivity
  have et : (5:ℝ) ≤ t := by exact_mod_cast ht
  have e : 3*(((pair4 t).2:ℝ)+1) = 4*((t:ℝ)^2-1)^2 := by
    exact_mod_cast (pair4_spec ht ha).2.1
  constructor
  · intro h
    have := pow_lt_pow_left₀ h (by positivity) (by decide : 4 ≠ 0)
    nlinarith
  intro h
  have aux : 0 < 4*((t:ℝ)^2-1)^2-3-4*((t:ℝ)-2)^4 := by
    generalize he : (t:ℝ)-5 = u
    have : 0 ≤ u := by linarith
    rw [show (t:ℝ)=u+5 by linarith]
    ring_nf
    positivity
  have w : ((t:ℝ)-2)^4 < root4 X ^ 4 := by linarith
  linarith [(pow_lt_pow_iff_left₀ (by linarith : 0 ≤ (t:ℝ)-2) hr (by decide : 4 ≠ 0)).mp w]

def parameters (A : ℕ → Bool) (P : ℕ → ℤ × ℤ) (r X : ℝ) : Finset ℕ :=
  (range (⌊r⌋₊+3)).filter (fun t => A t ∧ 5 ≤ t ∧ ((P t).2:ℝ) < X)

def cubic (X : ℝ) := parameters admissible3 pair3 (root3 X) X
def quartic (X : ℝ) := parameters admissible4 pair4 (root4 X) X

private theorem mem_param {A : ℕ → Bool} {P : ℕ → ℤ × ℤ} {r X : ℝ}
    (upper : ∀ t : ℕ, 5 ≤ t → A t → ((P t).2:ℝ) < X → (t:ℝ) < r+2) {t : ℕ} :
    t ∈ parameters A P r X ↔ A t ∧ 5 ≤ t ∧ ((P t).2:ℝ) < X := by
  rw [parameters,mem_filter,mem_range]
  refine and_iff_right_of_imp ?_
  rintro ⟨ha,ht,hx⟩
  have : (t:ℝ) < (⌊r⌋₊:ℝ)+3 := by linarith [upper t ht ha hx, Nat.lt_floor_add_one r]
  exact_mod_cast this

theorem mem_cubic {X : ℝ} (hx : 0 ≤ X) {t : ℕ} :
    t ∈ cubic X ↔ admissible3 t ∧ 5 ≤ t ∧ ((pair3 t).2:ℝ) < X :=
  mem_param (fun _ ht ha => (bound3 hx ht ha).2)

theorem mem_quartic {X : ℝ} (hx : 0 ≤ X) {t : ℕ} :
    t ∈ quartic X ↔ admissible4 t ∧ 5 ≤ t ∧ ((pair4 t).2:ℝ) < X :=
  mem_param (fun _ ht ha => (bound4 hx ht ha).2)

theorem count3 {X : ℝ} (hx : 0 ≤ X) : |((cubic X).card:ℝ) - root3 X/3| ≤ 17 := by
  apply count_near admissible3 _ (fun q => (count_blocks q).1) (by unfold root3; positivity)
  · intro t ha ht h
    exact (mem_cubic hx).mpr ⟨ha,ht,(bound3 hx ht ha).1 h⟩
  intro t h
  obtain ⟨ha,ht,h⟩ := (mem_cubic hx).mp h
  exact ⟨ha,(bound3 hx ht ha).2 h⟩

theorem count4 {X : ℝ} (hx : 0 ≤ X) : |((quartic X).card:ℝ) - root4 X/3| ≤ 17 := by
  apply count_near admissible4 _ (fun q => (count_blocks q).2) (by unfold root4; positivity)
  · intro t ha ht h
    exact (mem_quartic hx).mpr ⟨ha,ht,(bound4 hx ht ha).1 h⟩
  intro t h
  obtain ⟨ha,ht,h⟩ := (mem_quartic hx).mp h
  exact ⟨ha,(bound4 hx ht ha).2 h⟩

private theorem inj3 {X : ℝ} (hx : 0 ≤ X) : Set.InjOn pair3 (cubic X : Set ℕ) := by
  intro s hs t ht e
  obtain ⟨as',bs,_⟩ := (mem_cubic hx).mp hs
  obtain ⟨at',bt,_⟩ := (mem_cubic hx).mp ht
  have h := (pair3_spec bs as').1
  rw [e, (pair3_spec bt at').1] at h
  have a : (t:ℤ)^2=(s:ℤ)^2 := by linarith
  exact_mod_cast (pow_left_inj₀ (by positivity : (0:ℤ) ≤ s)
    (by positivity : (0:ℤ) ≤ t) (by decide : 2 ≠ 0)).mp a.symm

private theorem inj4 {X : ℝ} (hx : 0 ≤ X) : Set.InjOn pair4 (quartic X : Set ℕ) := by
  intro s hs t ht e
  obtain ⟨as',bs,_⟩ := (mem_quartic hx).mp hs
  obtain ⟨at',bt,_⟩ := (mem_quartic hx).mp ht
  have h := (pair4_spec bs as').2.1
  rw [e, (pair4_spec bt at').2.1] at h
  have a : (t:ℤ)^2-1 = (s:ℤ)^2-1 := by
    have et : (5:ℤ) ≤ t := by exact_mod_cast bt
    have es : (5:ℤ) ≤ s := by exact_mod_cast bs
    exact (pow_left_inj₀ (by nlinarith : 0 ≤ (t:ℤ)^2-1)
      (by nlinarith : 0 ≤ (s:ℤ)^2-1) (by decide : 2 ≠ 0)).mp (by linarith)
  exact_mod_cast (pow_left_inj₀ (by positivity : (0:ℤ) ≤ s)
    (by positivity : (0:ℤ) ≤ t) (by decide : 2 ≠ 0)).mp (by linarith)

def families (X : ℝ) := (cubic X).image pair3 ∪ (quartic X).image pair4

theorem families_subset {X : ℝ} (hx : 0 ≤ X) : families X ⊆ solutions X := by
  intro z hz
  apply mem_solutions.mpr
  rcases mem_union.mp hz with h|h
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨ha,ht,hx⟩ := (mem_cubic hx).mp ht
    obtain ⟨_,_,a,b,c⟩ := pair3_spec ht ha
    exact ⟨a,b,hx,c⟩
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  obtain ⟨ha,ht,hx⟩ := (mem_quartic hx).mp ht
  obtain ⟨_,_,a,b,c⟩ := pair4_spec ht ha
  exact ⟨a,b,hx,c⟩

theorem families_exact {X : ℝ} (hx : 0 ≤ X) :
    (families X).card = (cubic X).card + (quartic X).card := by
  have h : Disjoint ((cubic X).image pair3) ((quartic X).image pair4) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨t,ht,e⟩ := mem_image.mp hz'
    obtain ⟨as',bs,_⟩ := (mem_cubic hx).mp hs
    obtain ⟨at',bt,_⟩ := (mem_quartic hx).mp ht
    exact disjoint_pairs bs bt as' at' e.symm
  rw [families,card_union_of_disjoint h,card_image_of_injOn (inj3 hx),card_image_of_injOn (inj4 hx)]

/-- The two main terms from the paper, with real powers. -/
def mainTerm (X : ℝ) : ℝ :=
  4^((3:ℝ)⁻¹)/3 * X^((3:ℝ)⁻¹) +
  (3/4 : ℝ)^((4:ℝ)⁻¹)/3 * X^((4:ℝ)⁻¹)

theorem families_estimate {X : ℝ} (hx : 0 ≤ X) :
    |((families X).card:ℝ) - mainTerm X| ≤ 34 := by
  have h₃ := abs_le.mp (count3 hx)
  have h₄ := abs_le.mp (count4 hx)
  have he : mainTerm X = root3 X/3 + root4 X/3 := by
    unfold mainTerm root3 root4
    rw [show 3*X/4 = (3/4)*X by ring, Real.mul_rpow (by norm_num) hx,
        Real.mul_rpow (by norm_num) hx]
    ring
  rw [families_exact hx,Nat.cast_add,he]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem two_term_lower {X : ℝ} (hx : 0 ≤ X) :
    mainTerm X - 34 ≤ ((solutions X).card:ℝ) := by
  have h := abs_le.mp (families_estimate hx)
  have a : ((families X).card:ℝ) ≤ (solutions X).card := by
    exact_mod_cast card_le_card (families_subset hx)
  linarith

end
end ConsecutiveProducts

namespace ConsecutiveProducts
open Finset
noncomputable section
open scoped Classical

theorem necessary3 {t : ℕ} {m n : ℤ} (hm : 3*m = (t:ℤ)^2-4)
    (hn : 4*n = (t:ℤ)^3-3*t-2) (hs : sameSupport m n) : admissible3 t := by
  let u := (t:ℤ)
  have h4 : ¬(4:ℤ) ∣ u := by
    intro h
    have d : (4:ℤ) ∣ u^3 := dvd_pow h (by decide)
    change 4*n = u^3-3*u-2 at hn
    omega
  have e : 16*(n*(n+1)) = 27*(m*(m+1))*(m+1) := by
    linear_combination (4*n+(t:ℤ)^3-3*t+2)*hn -
      ((3*m+3)^2+((t:ℤ)^2-4)*(3*m+3)+((t:ℤ)^2-4)*((t:ℤ)^2-1))*hm
  have p : Prime (3:ℤ) := by norm_num
  have d : (3:ℤ) ∣ 16*(n*(n+1)) := by
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _
  have h3 := (hs 3 p).mpr ((p.dvd_mul.mp d).resolve_left (by norm_num))
  have h9 : (t:ℤ)^2 % 9 = 1 ∨ (t:ℤ)^2 % 9 = 4 := by
    rcases p.dvd_mul.mp h3 with h|h <;> omega
  simp only [admissible3,decide_eq_true_eq]
  exact ⟨by exact_mod_cast (show ¬(4:ℤ) ∣ (t:ℤ) from h4), by exact_mod_cast h9⟩

theorem necessary4 {t : ℕ} {m n : ℤ} (hm : 2*m = 2*(t:ℤ)^3-3*t-1)
    (hn : 3*(n+1) = 4*((t:ℤ)^2-1)^2) : admissible4 t := by
  have h3 : ¬(3:ℤ) ∣ (t:ℤ) := by
    intro h
    have d : (3:ℤ) ∣ (t:ℤ)^2 := dvd_pow h (by decide)
    have e : (3:ℤ) ∣ (t:ℤ)^4 := dvd_pow h (by decide)
    rw [show ((t:ℤ)^2-1)^2 = (t:ℤ)^4-2*(t:ℤ)^2+1 by ring] at hn
    omega
  simp only [admissible4,decide_eq_true_eq]
  omega

def onCurves (z : ℤ × ℤ) : Prop :=
  ∃ t : ℕ, 5 ≤ t ∧
    ((3*z.1 = (t:ℤ)^2-4 ∧ 4*z.2 = (t:ℤ)^3-3*t-2) ∨
     (2*z.1 = 2*(t:ℤ)^3-3*t-1 ∧ 3*(z.2+1) = 4*((t:ℤ)^2-1)^2))

theorem mem_families {X : ℝ} (hx : 0 ≤ X) {z : ℤ × ℤ} :
    z ∈ families X ↔ z ∈ solutions X ∧ onCurves z := by
  constructor
  · intro hz
    refine ⟨families_subset hx hz,?_⟩
    rcases mem_union.mp hz with h|h
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨ha,ht,_⟩ := (mem_cubic hx).mp ht
      obtain ⟨a,b,_⟩ := pair3_spec ht ha
      exact ⟨t,ht,Or.inl ⟨a,b⟩⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨ha,ht,_⟩ := (mem_quartic hx).mp ht
    obtain ⟨a,b,_⟩ := pair4_spec ht ha
    exact ⟨t,ht,Or.inr ⟨a,b⟩⟩
  rintro ⟨hz,t,ht,h⟩
  obtain ⟨_,_,hn,hs⟩ := mem_solutions.mp hz
  apply mem_union.mpr
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · have ha := necessary3 a b hs
    obtain ⟨c,d,_⟩ := pair3_spec ht ha
    have e : pair3 t = z := Prod.ext (by linarith) (by linarith)
    exact Or.inl (mem_image.mpr ⟨t,(mem_cubic hx).mpr ⟨ha,ht,by rwa [e]⟩,e⟩)
  have ha := necessary4 a b
  obtain ⟨c,d,_⟩ := pair4_spec ht ha
  have e : pair4 t = z := Prod.ext (by linarith) (by linarith)
  exact Or.inr (mem_image.mpr ⟨t,(mem_quartic hx).mpr ⟨ha,ht,by rwa [e]⟩,e⟩)

def exceptions (X : ℝ) := (solutions X).filter (fun z => ¬onCurves z)

theorem two_term_reduction {X : ℝ} (hx : 0 ≤ X) :
    |((solutions X).card:ℝ) - mainTerm X - (exceptions X).card| ≤ 34 := by
  have e : exceptions X = solutions X \ families X := by
    ext z
    rw [exceptions,mem_filter,mem_sdiff,mem_families hx]
    tauto
  have h := card_sdiff_add_card_eq_card (families_subset hx)
  rw [e,← h,Nat.cast_add]
  convert families_estimate hx using 2
  ring

open Filter Asymptotics

/-- The remaining estimate has the exact exponent of the requested error term. -/
theorem asymptotic_iff :
    (fun X : ℝ => ((solutions X).card:ℝ) - mainTerm X) =O[atTop]
      (fun X : ℝ => X^((5:ℝ)⁻¹)) ↔
    (fun X : ℝ => ((exceptions X).card:ℝ)) =O[atTop]
      (fun X : ℝ => X^((5:ℝ)⁻¹)) := by
  rw [isBigO_iff,isBigO_iff]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C+34,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ),hC] with X hx h
    have hx' := (show (0:ℝ) ≤ 1 by norm_num).trans hx
    have hp := Real.one_le_rpow hx (show 0 ≤ (5:ℝ)⁻¹ by norm_num)
    have h' := abs_le.mp (two_term_reduction hx')
    simp only [Real.norm_eq_abs,abs_of_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans hp)] at h ⊢
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  rintro ⟨C,hC⟩
  refine ⟨C+34,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hC] with X hx h
  have hx' := (show (0:ℝ) ≤ 1 by norm_num).trans hx
  have hp := Real.one_le_rpow hx (show 0 ≤ (5:ℝ)⁻¹ by norm_num)
  have h' := abs_le.mp (two_term_reduction hx')
  simp only [Real.norm_eq_abs,abs_of_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans hp)] at h ⊢
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

end
end ConsecutiveProducts
#print axioms ConsecutiveProducts.count_blocks
#print axioms ConsecutiveProducts.distinct_families
#print axioms ConsecutiveProducts.mem_solutions
#print axioms ConsecutiveProducts.count3
#print axioms ConsecutiveProducts.count4
#print axioms ConsecutiveProducts.mem_families
#print axioms ConsecutiveProducts.families_exact
#print axioms ConsecutiveProducts.families_estimate
#print axioms ConsecutiveProducts.two_term_lower
#print axioms ConsecutiveProducts.two_term_reduction
#print axioms ConsecutiveProducts.asymptotic_iff

namespace ConsecutiveProducts
open Finset
noncomputable section
open scoped Classical

/-- A gap in every fixed residue class of the norm equation.
The proof applies to both square and nonsquare D. -/
theorem norm_gap {D M u v w z : ℤ} (hd : 0 < D) (hm : 0 < M)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : v < z)
    (e : u^2-D*v^2 = M) (f : w^2-D*z^2 = M)
    (a : u % M = w % M) (b : v % M = z % M) : 2*v < z := by
  let r := u*z-w*v
  let t := u*w-D*v*z
  have pz : 0 < z := hv.trans hz
  have aux : (u*z)^2-(w*v)^2 = M*(z^2-v^2) := by
    linear_combination z^2*e - v^2*f
  have sqv : v^2 < z^2 := pow_lt_pow_left₀ hz hv.le (by decide)
  have sqp := mul_pos hm (sub_pos.mpr sqv)
  have hr : 0 < r := sub_pos.mpr
    ((pow_lt_pow_iff_left₀ (mul_pos hw hv).le (mul_pos hu pz).le
      (by decide : 2 ≠ 0)).mp (by linarith only [aux,sqp]))
  have td : M ∣ t := by
    have ha : M ∣ w-u := Int.modEq_iff_dvd.mp a
    have hb : M ∣ z-v := Int.modEq_iff_dvd.mp b
    rw [show t = M + (u*(w-u)-D*v*(z-v)) by dsimp [t]; linear_combination e]
    exact dvd_add (dvd_refl _) (dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))
  have ht : 0 < t := by
    have he : t*z = w*r + M*v := by dsimp [t,r]; linear_combination v*f
    apply pos_of_mul_pos_left _ pz.le
    rw [he]
    exact add_pos (mul_pos hw hr) (mul_pos hm hv)
  have hh : M < t := by
    have he : t^2-M^2 = D*r^2 := by
      dsimp [t,r]
      linear_combination (w^2-D*z^2)*e + M*f
    have hp : 0 < D*r^2 := by positivity
    exact (pow_lt_pow_iff_left₀ hm.le ht.le (by decide : 2 ≠ 0)).mp (by linarith only [he,hp])
  have ht2 : 2*M ≤ t := by
    obtain ⟨k,he⟩ := td
    have hk : 2 ≤ k := by
      by_contra! hk
      have hk' : k ≤ 1 := by omega
      linarith only [he,hh,mul_le_mul_of_nonneg_left hk' hm.le]
    linarith only [he,mul_le_mul_of_nonneg_left hk hm.le]
  have he : M*z-t*v = u*r := by dsimp [t,r]; linear_combination -z*e
  exact lt_of_mul_lt_mul_left (by
    linarith only [he, mul_pos hu hr, mul_le_mul_of_nonneg_right ht2 hv.le] :
      M*(2*v) < M*z) hm.le

private theorem log_gap {v z : ℤ} (hv : 0 < v) (hz : 2*v < z) :
    Nat.log 2 v.toNat < Nat.log 2 z.toNat := by
  have h := Nat.pow_log_le_self 2 (show v.toNat ≠ 0 by omega)
  have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) z.toNat
  rw [pow_succ] at h'
  by_contra! bad
  have hb := (Nat.pow_le_pow_right (by decide : 0 < 2) bad).trans h
  omega

end
end ConsecutiveProducts
#print axioms ConsecutiveProducts.norm_gap

namespace ConsecutiveProducts
open Finset
noncomputable section
open scoped Classical

private def normCode (M u v : ℤ) :=
  ((u % M).toNat, (v % M).toNat, Nat.log 2 v.toNat)

private theorem code_inj {D M u v w z : ℤ} (hd : 0 < D) (hm : 0 < M)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (e : u^2-D*v^2 = M) (f : w^2-D*z^2 = M)
    (h : normCode M u v = normCode M w z) : u = w ∧ v = z := by
  simp only [normCode,Prod.mk.injEq] at h
  have a : u % M = w % M := by
    have h₁ := Int.emod_nonneg u hm.ne'
    have h₂ := Int.emod_nonneg w hm.ne'
    omega
  have b : v % M = z % M := by
    have h₁ := Int.emod_nonneg v hm.ne'
    have h₂ := Int.emod_nonneg z hm.ne'
    omega
  have eq : v = z := by
    rcases lt_trichotomy v z with hvz|hvz|hvz
    · exact False.elim (ne_of_lt (log_gap hv (norm_gap hd hm hu hv hw hvz e f a b)) h.2.2)
    · exact hvz
    · exact False.elim (ne_of_lt
        (log_gap hz (norm_gap hd hm hw hz hu hvz f e a.symm b.symm)) h.2.2.symm)
  refine ⟨?_,eq⟩
  rw [eq] at e
  exact (pow_left_inj₀ hu.le hw.le (by decide : 2 ≠ 0)).mp (by linarith)

private def U (b : ℕ) (x : ℤ × ℤ) := (b:ℤ)*(2*x.1+1)
private def V (x : ℤ × ℤ) := 2*x.2+1
private def modulusAB (a b : ℕ) := (b:ℤ)*((b:ℤ)-(a:ℤ))

private theorem norm_data {a b : ℕ} {x : ℤ × ℤ} (ha : 0 < a) (hb : a < b)
    (h₁ : 1 < x.1) (h₂ : x.1 < x.2)
    (e : (b:ℤ)*(x.1*(x.1+1)) = (a:ℤ)*(x.2*(x.2+1))) :
    0 < modulusAB a b ∧ 0 < U b x ∧ 0 < V x ∧
    U b x ^ 2 - ((a:ℤ)*b)*V x ^ 2 = modulusAB a b := by
  have hp : (0:ℤ) < b := by omega
  refine ⟨mul_pos hp (by omega),mul_pos hp (by omega),by unfold V; omega,?_⟩
  unfold U V modulusAB
  linear_combination 4*(b:ℤ)*e

/-- Finite norm-equation bound used on the nonexceptional locus.
Only the existence of a sufficiently small ratio b/a is required. -/
theorem small_ratio_count (S : Finset (ℤ × ℤ)) (B N : ℕ)
    (hS : ∀ x ∈ S, 1 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ (N:ℤ))
    (hq : ∀ x ∈ S, ∃ a b : ℕ, 0 < a ∧ a < b ∧ b ≤ B ∧
      (b:ℤ)*(x.1*(x.1+1)) = (a:ℤ)*(x.2*(x.2+1))) :
    S.card ≤ (B+1)^6 * (Nat.log 2 (2*N+1)+1) := by
  choose! a b ha hb hB e using hq
  let f := fun x => (a x,b x,normCode (modulusAB (a x) (b x)) (U (b x) x) (V x))
  let T := range (B+1) ×ˢ range (B+1) ×ˢ range ((B+1)^2) ×ˢ range ((B+1)^2) ×ˢ
    range (Nat.log 2 (2*N+1)+1)
  have maps : Set.MapsTo f ↑S ↑T := by
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hS x hx
    have h₄ := hb x hx
    have h₅ := hB x hx
    have h₆ : 0 < modulusAB (a x) (b x) :=
      (norm_data (ha x hx) h₄ h₁ h₂ (e x hx)).1
    have h₇ : modulusAB (a x) (b x) < ((B:ℤ)+1)^2 := by
      have hy : (b x:ℤ) ≤ B := by exact_mod_cast h₅
      unfold modulusAB
      nlinarith [show 0 ≤ (b x:ℤ)*(a x:ℤ) by positivity]
    have rem : ∀ n : ℤ, (n % modulusAB (a x) (b x)).toNat < (B+1)^2 := by
      intro n
      have k := (Int.emod_lt_of_pos n h₆).trans h₇
      have l := Int.emod_nonneg n h₆.ne'
      exact_mod_cast (show (((n % modulusAB (a x) (b x)).toNat):ℤ) < ((B:ℤ)+1)^2 by omega)
    have h₈ : (V x).toNat ≤ 2*N+1 := by unfold V; omega
    simp only [f,T,normCode,mem_coe,mem_product,mem_range]
    exact ⟨by omega,by omega,rem _,rem _, Nat.lt_succ_of_le (Nat.log_mono_right h₈)⟩
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy hf
    simp only [f, Prod.mk.injEq] at hf
    obtain ⟨eq₁,eq₂,hf⟩ := hf
    obtain ⟨h₁,h₂,_⟩ := hS x hx
    obtain ⟨h₃,h₄,_⟩ := hS y hy
    obtain ⟨hm,hu,hv,ex⟩ := norm_data (ha x hx) (hb x hx) h₁ h₂ (e x hx)
    obtain ⟨_,hw,hz,ey⟩ := norm_data (ha y hy) (hb y hy) h₃ h₄ (e y hy)
    rw [← eq₁, ← eq₂] at ey hf
    rw [← eq₂] at hw
    have hp : (0:ℤ) < b x := by exact_mod_cast (ha x hx).trans (hb x hx)
    have hq' : (0:ℤ) < a x := by exact_mod_cast ha x hx
    obtain ⟨hu',hv'⟩ := code_inj (mul_pos hq' hp) hm hu hv hw hz ex ey hf
    unfold U at hu'
    unfold V at hv'
    have := mul_left_cancel₀ hp.ne' hu'
    exact Prod.ext (by omega) (by omega)
  have h := Finset.card_le_card_of_injOn f maps inj
  simp only [T,card_product,card_range] at h
  convert h using 1
  ring

end
end ConsecutiveProducts
#print axioms ConsecutiveProducts.small_ratio_count

namespace ConsecutiveProducts
open Finset Filter Asymptotics
noncomputable section
open scoped Classical

/-- Multiplicative height condition. One may use the common radical for R. -/
def heightOK (L : ℕ) (z : ℤ × ℤ) : Prop :=
  ∃ R : ℤ, 0 < R ∧ R ∣ z.1*(z.1+1) ∧ R ∣ z.2*(z.2+1) ∧ z.1*z.2 ≤ (L:ℤ)*R

private theorem small_quotients {L : ℕ} {x : ℤ × ℤ} (h₁ : 1 < x.1)
    (h₂ : x.1 < x.2) (h : heightOK L x) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ b ≤ 4*L^2 ∧
      (b:ℤ)*(x.1*(x.1+1)) = (a:ℤ)*(x.2*(x.2+1)) := by
  obtain ⟨R,hr,⟨a,ea⟩,⟨b,eb⟩,e⟩ := h
  have hm : 0 < x.1 := by omega
  have hn : 0 < x.2 := by omega
  have ha : 0 < a := by
    apply pos_of_mul_pos_right _ hr.le
    rw [← ea]
    positivity
  have hb : a < b := by
    apply lt_of_mul_lt_mul_left _ hr.le
    rw [← ea,← eb]
    nlinarith [mul_pos (sub_pos.mpr h₂) hm]
  have hr' : R ≤ 2*x.1^2 := by
    have k := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) hr.le
    nlinarith
  have hnm : x.2 ≤ 2*L*x.1 := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [e,mul_le_mul_of_nonneg_left hr' (show (0:ℤ) ≤ L by positivity)]
  have hb' : b ≤ 4*(L:ℤ)^2 := by
    apply le_of_mul_le_mul_left _ hr
    have q : x.2*(x.2+1) ≤ 2*x.2^2 := by nlinarith
    linarith only [eb,q,mul_le_mul_of_nonneg_left hnm hn.le,
      mul_le_mul_of_nonneg_left e (show (0:ℤ) ≤ L by positivity)]
  have ua : (a.toNat:ℤ) = a := by omega
  have ub : (b.toNat:ℤ) = b := by omega
  refine ⟨a.toNat,b.toNat,by omega,by omega,?_,?_⟩
  · exact_mod_cast (show (b.toNat:ℤ) ≤ 4*(L:ℤ)^2 by rwa [ub])
  rw [ua,ub,ea,eb]
  ring

def controlled (L : ℕ) (X : ℝ) := (solutions X).filter (heightOK L)

theorem controlled_count (L : ℕ) (X : ℝ) :
    (controlled L X).card ≤ (4*L^2+1)^6 * (Nat.log 2 (2*⌊X⌋₊+1)+1) := by
  apply small_ratio_count
  · intro x hx
    obtain ⟨h₁,h₂,h₃,_⟩ := mem_solutions.mp (mem_filter.mp hx).1
    have : x.2 ≤ ⌊X⌋ := Int.le_floor.mpr h₃.le
    have hpos : 0 ≤ X := le_trans (by exact_mod_cast (show 0 ≤ x.2 by omega)) h₃.le
    rw [Int.natCast_floor_eq_floor hpos]
    exact ⟨h₁,h₂,by omega⟩
  intro x hx
  obtain ⟨h₁,h₂,_⟩ := mem_solutions.mp (mem_filter.mp hx).1
  exact small_quotients h₁ h₂ (mem_filter.mp hx).2

end
end ConsecutiveProducts
#print axioms ConsecutiveProducts.controlled_count

namespace ConsecutiveProducts
open Finset Filter Asymptotics
noncomputable section
open scoped Classical

def threshold (C X : ℝ) : ℕ := ⌊C*X^((500:ℝ)⁻¹)⌋₊+1

private theorem polynomial_bound {C X : ℝ} (hc : 0 ≤ C) (hx : 1 ≤ X) :
    ((4*(threshold C X)^2+1 : ℕ):ℝ)^6 ≤
      (4*(C+1)^2+1)^6 * X^((500:ℝ)⁻¹*12) := by
  have hx₀ : 0 ≤ X := by linarith
  let r := X^((500:ℝ)⁻¹)
  have hr : 1 ≤ r := Real.one_le_rpow hx (by norm_num)
  have hp : (threshold C X:ℝ) ≤ (C+1)*r := by
    change ((⌊C*r⌋₊+1:ℕ):ℝ) ≤ _
    have hp := Nat.floor_le (show 0 ≤ C*r from mul_nonneg hc (le_trans (by norm_num) hr))
    push_cast
    linarith
  have hq : ((4*(threshold C X)^2+1 : ℕ):ℝ) ≤ (4*(C+1)^2+1)*r^2 := by
    have hw := pow_le_pow_left₀ (by positivity) hp 2
    push_cast
    nlinarith [show 1 ≤ r^2 by nlinarith]
  have h := pow_le_pow_left₀ (by positivity) hq 6
  rw [mul_pow,← pow_mul] at h
  rw [show (12:ℝ) = ↑(2*6:ℕ) by norm_num,Real.rpow_mul_natCast hx₀]
  exact h

private theorem logarithm_bound {X : ℝ} (hx : 1 ≤ X) :
    ((Nat.log 2 (2*⌊X⌋₊+1)+1:ℕ):ℝ) ≤
      (8*3^((8:ℝ)⁻¹)/Real.log 2+1)*X^((8:ℝ)⁻¹) := by
  let j := Nat.log 2 (2*⌊X⌋₊+1)
  have hx₀ : 0 ≤ X := by linarith
  have he : (2:ℝ)^j ≤ 2*(⌊X⌋₊:ℝ)+1 := by
    exact_mod_cast (Nat.pow_log_le_self 2 (show 2*⌊X⌋₊+1 ≠ 0 by omega))
  have hp := Real.log_le_log (by positivity : 0 < (2:ℝ)^j)
    (show (2:ℝ)^j ≤ 3*X by linarith [Nat.floor_le hx₀])
  rw [Real.log_pow] at hp
  have hb := Real.log_le_rpow_div (show 0 ≤ 3*X by positivity) (show 0 < (8:ℝ)⁻¹ by norm_num)
  rw [Real.mul_rpow (by norm_num) hx₀,div_inv_eq_mul] at hb
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (j:ℝ) ≤ (8*3^((8:ℝ)⁻¹)/Real.log 2)*X^((8:ℝ)⁻¹) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hl).mpr
    linarith
  change ((j+1:ℕ):ℝ) ≤ _
  push_cast
  linarith [Real.one_le_rpow hx (show 0 ≤ (8:ℝ)⁻¹ by norm_num)]

/-- The contribution satisfying the height test has the required order.
This is unconditional and independent of the source of that test. -/
theorem controlled_error {C : ℝ} (hc : 0 ≤ C) :
    (fun X : ℝ => ((controlled (threshold C X) X).card:ℝ)) =O[atTop]
      (fun X : ℝ => X^((5:ℝ)⁻¹)) := by
  let A := (4*(C+1)^2+1)^6
  let B := 8*3^((8:ℝ)⁻¹)/Real.log 2+1
  apply IsBigO.of_bound (A*B)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hx
  have hx₀ : 0 < X := by linarith
  have h : ((controlled (threshold C X) X).card:ℝ) ≤
      ((4*(threshold C X)^2+1:ℕ):ℝ)^6 * ((Nat.log 2 (2*⌊X⌋₊+1)+1:ℕ):ℝ) := by
    exact_mod_cast controlled_count (threshold C X) X
  have p := polynomial_bound hc hx
  have q := logarithm_bound hx
  have hu := h.trans (mul_le_mul p q (by positivity) (by positivity))
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hab : 0 ≤ A*B := by unfold A B; positivity
  simp only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg hx₀.le _)]
  have hv := Real.rpow_le_rpow_of_exponent_le hx
    (show (500:ℝ)⁻¹ * 12 + (8:ℝ)⁻¹ ≤ (5:ℝ)⁻¹ by norm_num)
  rw [Real.rpow_add hx₀] at hv
  exact hu.trans (by
    unfold A B at *
    linarith only [mul_le_mul_of_nonneg_left hv hab])

end
end ConsecutiveProducts
#print axioms ConsecutiveProducts.controlled_error

namespace ConsecutiveProducts
open Finset Filter Asymptotics
noncomputable section
open scoped Classical

/-- Only pairs off the two parametrized families whose common divisors
are all too small for the height test can affect the stated remainder. -/
def residual (C X : ℝ) := exceptions X \ controlled (threshold C X) X

theorem residual_iff {C : ℝ} (hc : 0 ≤ C) :
    (fun X : ℝ => ((solutions X).card:ℝ) - mainTerm X) =O[atTop]
      (fun X : ℝ => X^((5:ℝ)⁻¹)) ↔
    (fun X : ℝ => ((residual C X).card:ℝ)) =O[atTop]
      (fun X : ℝ => X^((5:ℝ)⁻¹)) := by
  rw [asymptotic_iff]
  constructor
  · intro h
    refine IsBigO.trans (IsBigO.of_bound' ?_) h
    filter_upwards with X
    simp only [Real.norm_eq_abs,Nat.abs_cast]
    exact_mod_cast (card_le_card (show residual C X ⊆ exceptions X from sdiff_subset))
  intro h
  refine IsBigO.trans (IsBigO.of_bound' ?_) (h.add (controlled_error hc))
  filter_upwards with X
  have hsub : exceptions X ⊆ residual C X ∪ controlled (threshold C X) X := by
    intro z hz
    by_cases hd : z ∈ controlled (threshold C X) X
    · exact mem_union.mpr (Or.inr hd)
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hz,hd⟩))
  have hn : 0 ≤ ((residual C X).card:ℝ) + (controlled (threshold C X) X).card := by positivity
  simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg hn]
  exact_mod_cast ((card_le_card hsub).trans (card_union_le _ _))

end
end ConsecutiveProducts
#print axioms ConsecutiveProducts.residual_iff

namespace ConsecutiveProducts
open Finset
noncomputable section

private theorem monic_parameter {A B : ℤ} {t : ℚ} (h : t^3 = (A:ℚ)*t+B) :
    ∃ u : ℤ, (u:ℚ) = t := by
  have d : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have eq : (t.num:ℚ)^3 = (t.den:ℚ)*((A:ℚ)*t.num*t.den+(B:ℚ)*(t.den:ℚ)^2) := by
    rw [← t.num_div_den] at h
    field_simp at h
    linarith
  have e : t.num^3 = (t.den:ℤ)*(A*t.num*t.den+B*(t.den:ℤ)^2) := by exact_mod_cast eq
  have h' := congrArg Int.natAbs e
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at h'
  have hd : t.den = 1 :=
    Nat.eq_one_of_dvd_coprimes (t.reduced.pow_left 3) ⟨_,h'⟩ (dvd_refl _)
  exact ⟨t.num,t.den_eq_one_iff.mp hd⟩

private theorem integral3 {m : ℤ} {t : ℚ} (hm : 3*(m:ℚ) = t^2-4) :
    ∃ u : ℤ, (u:ℚ) = t := by
  apply monic_parameter (A:=3*m+4) (B:=0)
  push_cast
  linear_combination -t*hm

private theorem integral4 {m : ℤ} {t : ℚ} (hm : 2*(m:ℚ) = 2*t^3-3*t-1) :
    ∃ u : ℤ, (u:ℚ) = t := by
  obtain ⟨u,hu⟩ := monic_parameter (A:=6) (B:=8*m+4) (t:=2*t)
    (by push_cast; linear_combination -4*hm)
  have h : (u:ℚ)^3 = 6*(u:ℚ)+8*m+4 := by rw [hu]; linarith
  have h' : u^3 = 6*u+8*m+4 := by exact_mod_cast h
  have p : Prime (2:ℤ) := by norm_num
  obtain ⟨w,hw⟩ := p.dvd_of_dvd_pow (show (2:ℤ) ∣ u^3 by omega)
  have e : (u:ℚ) = 2*(w:ℚ) := by exact_mod_cast hw
  exact ⟨w,by linarith⟩

/-- Both parameter images with arbitrary rational parameter, including
the small and negative branches of the two polynomials. -/
def rationalCurves (z : ℤ × ℤ) : Prop :=
  ∃ t : ℚ,
    ((3*(z.1:ℚ) = t^2-4 ∧ 4*(z.2:ℚ) = t^3-3*t-2) ∨
     (2*(z.1:ℚ) = 2*t^3-3*t-1 ∧ 3*((z.2:ℚ)+1) = 4*(t^2-1)^2))

theorem rational_iff {z : ℤ × ℤ} (hm : 1 < z.1) (hn : z.1 < z.2) :
    rationalCurves z ↔ onCurves z := by
  constructor
  · rintro ⟨t,h⟩
    have hi : ∃ u : ℤ, (u:ℚ) = t := h.elim (fun e => integral3 e.1) (fun e => integral4 e.1)
    obtain ⟨u,rfl⟩ := hi
    have hh : (3*z.1 = u^2-4 ∧ 4*z.2 = u^3-3*u-2) ∨
        (2*z.1 = 2*u^3-3*u-1 ∧ 3*(z.2+1) = 4*(u^2-1)^2) := by exact_mod_cast h
    have hu : 5 ≤ u := by
      by_contra! lt
      rcases hh with ⟨a,b⟩|⟨a,b⟩
      · by_cases hx : u ≤ 2
        · have aux := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg (u+1))
          linarith
        have : 3 ≤ u := by omega
        interval_cases u <;> norm_num at a b <;> omega
      by_cases hx : u ≤ -2
      · have hq : 0 ≤ 2*u^2-3 := by nlinarith
        have aux := mul_nonpos_of_nonpos_of_nonneg (by omega : u ≤ 0) hq
        linarith
      have : -1 ≤ u := by omega
      interval_cases u <;> norm_num at a b <;> omega
    refine ⟨u.toNat,by omega,?_⟩
    rwa [show (u.toNat:ℤ) = u by omega]
  rintro ⟨t,_,h⟩
  exact ⟨t,by exact_mod_cast h⟩

end
end ConsecutiveProducts
#print axioms ConsecutiveProducts.rational_iff
