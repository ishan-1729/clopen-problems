import Rectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset Function Filter
namespace CDV

lemma avoid_union {X W : Type} [Fintype X] [Fintype W] [DecidableEq X]
    (F : W → Finset X) (p : ℝ) (hp : (Fintype.card W : ℝ) * p < 1)
    (hb : ∀ w, ((F w).card : ℝ) ≤ (Fintype.card X : ℝ) * p) [Nonempty X] :
    ∃ x, ∀ w, x ∉ F w := by
  by_contra! h
  have he : univ.biUnion F = univ := by
    ext x
    simp [h x]
  have hn : (Fintype.card X : ℝ) ≤ ∑ w, ((F w).card : ℝ) := by
    have hle := card_biUnion_le (s:=univ) (t:=F)
    rw [he,card_univ] at hle
    exact_mod_cast hle
  have hle := hn.trans (sum_le_sum (fun w _ => hb w))
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm] at hle
  exact (not_lt_of_ge hle) (mul_lt_of_lt_one_right (by positivity) hp)

abbrev lab (m h k : ℕ) := Fin k → Fin h → Fin m
abbrev Paint (m : ℕ) := Fin m × Fin m → Bool

def sep {m h k : ℕ} (L R : lab m h k) : Prop :=
  (∀ i j a b, L i a = L j b → i = j) ∧
  (∀ i j a b, R i a = R j b → i = j) ∧
  ∀ i j a b, L i a ≠ R j b

def key {m : ℕ} (x y : Fin m) := (min x y, max x y)

def cell {m h k : ℕ} (L R : lab m h k) (i : Fin k × Fin k) :=
  (univ : Finset (Fin h × Fin h)).image (fun p => key (L i.1 p.1) (R i.2 p.2))

lemma key_eq {m : ℕ} {a b c d : Fin m} (he : key a b = key c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [key,Prod.mk.injEq, min_def,max_def] at he
  split_ifs at he <;> omega

lemma cell_disjoint {m h k : ℕ} {L R : lab m h k} (hs : sep L R) :
    ∀ i j, i ≠ j → Disjoint (cell L R i) (cell L R j) := by
  intro i j hn
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  obtain ⟨b,_,h⟩ := mem_image.mp hj
  rcases key_eq h with e | e
  · exact hn (Prod.ext (hs.1 _ _ _ _ e.1).symm (hs.2.1 _ _ _ _ e.2).symm)
  · exact hs.2.2 _ _ _ _ e.1

def Rect {m : ℕ} (c : Paint m) (h k : ℕ) : Prop :=
  ∀ L R : lab m h k, sep L R → ∀ b : Bool, ∃ i j, ∀ a d, c (key (L i a) (R j d)) = b

lemma choose_graph (m h k : ℕ)
    (hm : 2 * ((m:ℝ)^(h*k))^2 * (prob (h*h))^(k*k) < 1) :
    ∃ c : Paint m, Rect c h k := by
  classical
  let W := Bool × lab m h k × lab m h k
  let bad (w : W) := if sep w.2.1 w.2.2 then many (cell w.2.1 w.2.2) w.1 univ else ∅
  have hp : (Fintype.card W : ℝ) * prob (h*h) ^ (k*k) < 1 := by
    simpa [W,lab,Fintype.card_fun,pow_mul,sq,mul_assoc] using hm
  have hb (w : W) : ((bad w).card : ℝ) ≤ (Fintype.card (Paint m) : ℝ) * prob (h*h) ^ (k*k) := by
    unfold bad
    split_ifs with hs
    · have hle := rectangle (cell w.2.1 w.2.2) w.1 (h*h) univ (cell_disjoint hs)
        (by intro i; exact card_image_le.trans (by simp))
      simpa [Paint] using hle
    · have h0 := (prob_mem (h*h)).1
      simp only [card_empty,Nat.cast_zero]
      positivity
  obtain ⟨c,hc⟩ := avoid_union bad _ hp hb
  refine ⟨c,?_⟩
  intro L R hs b
  specialize hc (b,L,R)
  simp only [bad,ite_eq_left hs,mem_many,mem_univ,true_implies] at hc
  by_contra! h
  apply hc
  intro i
  obtain ⟨a,d,hd⟩ := h i.1 i.2
  exact ⟨_,mem_image.mpr ⟨(a,d),mem_univ _,rfl⟩,hd⟩

lemma large_graph (t h : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∃ c : Paint (t*k), Rect c h k := by
  have h0 := (prob_mem (h*h)).1
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one (h*2) h0
    (prob_mem (h*h)).2).const_mul ((t:ℝ)^(h*2))
  rw [mul_zero] at hlim
  obtain ⟨k,hp,hk⟩ := ((hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    (eventually_ge_atTop 1)).exists
  refine ⟨k,hk,choose_graph _ _ _ ?_⟩
  have e : (((t*k:ℕ):ℝ)^(h*2) * (prob (h*h))^k) < 1/2 := by
    rw [Nat.cast_mul,mul_pow,mul_assoc]
    exact hp
  have e' := pow_le_of_le_one (by positivity) (e.le.trans (by norm_num)) (by omega : k ≠ 0)
  have eq : 2 * (((t*k:ℕ):ℝ)^(h*k))^2 * prob (h*h)^(k*k) =
      2 * ((((t*k:ℕ):ℝ)^(h*2) * (prob (h*h))^k)^k) := by
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,show h*k*2=h*2*k by ring,mul_assoc]
  rw [eq]
  linarith
end CDV
