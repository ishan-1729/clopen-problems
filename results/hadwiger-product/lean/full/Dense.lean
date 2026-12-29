import HBase
import Mathlib.Algebra.BigOperators.Ring.Finset
set_option linter.unusedSectionVars false

/-! Connected domination in a graph with a sparse complement. -/
namespace Hadwiger
open Finset
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {S U T : Finset V} {x : V}

lemma deg_card (G : SimpleGraph V) (S : Finset V) (x : V) [DecidablePred (G.Adj x)] :
    deg G S x = (S.filter (G.Adj x)).card := by
  unfold deg
  congr 1
  ext y
  simp

lemma deg_mono (G : SimpleGraph V) (hs : U ⊆ S) (x : V) :
    deg G U x ≤ deg G S x := by
  classical
  exact card_le_card (filter_subset_filter _ hs)

open Classical in
lemma deg_sum (G : SimpleGraph V) (S : Finset V) (x : V) :
    deg G S x = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
  classical
  exact card_filter _ _

lemma deg_symm (G : SimpleGraph V) (S T : Finset V) :
    ∑ x ∈ S, deg G T x = ∑ y ∈ T, deg G S y := by
  classical
  simp only [deg_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [G.adj_comm x y]

lemma deg_add_compl (G : SimpleGraph V) (hx : x ∈ S) :
    deg G S x + deg Gᶜ S x + 1 = S.card := by
  classical
  simp only [deg_sum,←sum_add_distrib]
  rw [←sum_erase_add _ _ hx]
  have h : ∀ y ∈ S.erase x,
      (if G.Adj x y then 1 else 0) + (if Gᶜ.Adj x y then 1 else 0) = (1 : ℕ) := by
    intro y hy
    have hn := (mem_erase.mp hy).1.symm
    by_cases he : G.Adj x y <;> simp [SimpleGraph.compl_adj,hn,he]
  simpa [SimpleGraph.compl_adj] using
    (show (∑ y ∈ S.erase x, ((if G.Adj x y then 1 else 0) +
        (if Gᶜ.Adj x y then 1 else 0))) + 1 = S.card by
      rw [sum_const_nat h, mul_one,card_erase_add_one hx])

lemma mass_add_compl (G : SimpleGraph V) (S : Finset V) :
    mass G S + mass Gᶜ S + S.card = S.card*S.card := by
  have he := sum_const_nat (s := S) (m := S.card)
    (f := fun x => deg G S x + deg Gᶜ S x + 1) (fun _ hx => deg_add_compl G hx)
  simpa [sum_add_distrib,mass] using he

lemma mass_erase (G : SimpleGraph V) (hx : x ∈ S) :
    mass G (S.erase x) + 2*deg G S x = mass G S := by
  classical
  have hs (y : V) : deg G S y = deg G (S.erase x) y +
      (if G.Adj x y then 1 else 0) := by
    rw [deg_sum,deg_sum,←sum_erase_add _ _ hx]
    simp [G.adj_comm x y]
  have hx' : deg G S x = ∑ y ∈ S.erase x, if G.Adj x y then 1 else 0 := by
    rw [deg_sum,←sum_erase_add _ _ hx]
    simp
  unfold mass
  rw [←sum_erase_add S (deg G S) hx,
    sum_congr (s₁ := S.erase x) rfl (fun y _ => hs y),sum_add_distrib,←hx']
  omega

private theorem trim (G : SimpleGraph V) (S : Finset V) (d : ℕ) :
    ∃ W ⊆ S, (∀ x ∈ W, deg G W x ≤ d) ∧ 2*d*S.card ≤ 2*d*W.card + mass G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ x ∈ S, deg G S x ≤ d
    · exact ⟨S,Subset.rfl,h,Nat.le_add_right _ _⟩
    push Not at h
    obtain ⟨x,hx,hd⟩ := h
    obtain ⟨W,hw,hw',hle⟩ := ih _ (erase_ssubset hx)
    refine ⟨W,hw.trans (erase_subset _ _),hw',?_⟩
    have hc := congrArg (fun k => 2*d*k) (card_erase_add_one hx)
    rw [mul_add,mul_one] at hc
    have := mass_erase G hx
    omega

private lemma hit (G : SimpleGraph V) (C T : Finset V) (d l : ℕ)
    (hc : 2*d < C.card) (ht : T.card < 2^l) (hd : ∀ y ∈ T, deg Gᶜ C y ≤ d)
    (hs : Disjoint C T) :
    ∃ B ⊆ C, B.card ≤ l ∧ ∀ y ∈ T, ∃ z ∈ B, G.Adj z y := by
  classical
  induction l generalizing T with
  | zero =>
    have h : T = ∅ := card_eq_zero.mp (by simp only [pow_zero] at ht; omega)
    exact ⟨∅,by simp [h]⟩
  | succ l ih =>
    have he : ∑ z ∈ C, 2*deg Gᶜ T z ≤ ∑ _z ∈ C, T.card := by
      rw [←mul_sum,deg_symm,sum_const,smul_eq_mul]
      have h' : ∑ y ∈ T, deg Gᶜ C y ≤ ∑ _y ∈ T, d := sum_le_sum hd
      rw [sum_const,smul_eq_mul] at h'
      nlinarith
    obtain ⟨z,hz,hle⟩ := exists_le_of_sum_le (card_pos.mp (by omega)) he
    let T' := T.filter (Gᶜ.Adj z)
    have ht' : T'.card < 2^l := by
      have h' : 2*T'.card ≤ T.card := by rw [deg_card] at hle; exact hle
      rw [pow_succ] at ht
      omega
    have hsub : T' ⊆ T := filter_subset _ _
    obtain ⟨B,hb,hl,hcover⟩ := ih T' ht' (fun y hy => hd _ (hsub hy)) (hs.mono_right hsub)
    refine ⟨insert z B,insert_subset hz hb,(card_insert_le ..).trans (by omega),?_⟩
    intro y hy
    by_cases he : G.Adj z y
    · exact ⟨z,mem_insert_self _ _,he⟩
    have hn : z ≠ y := fun heq => disjoint_left.mp hs hz (heq.symm ▸ hy)
    obtain ⟨u,hu,he⟩ := hcover y (mem_filter.mpr ⟨hy,(G.compl_adj _ _).mpr ⟨hn,he⟩⟩)
    exact ⟨u,mem_insert_of_mem hu,he⟩
private theorem high_degree_minor (G : SimpleGraph V) (S : Finset V) (k d l : ℕ)
    (hs : 3*d+k*(l+1) < S.card) (hd : ∀ y ∈ S, deg Gᶜ S y ≤ d)
    (hl : d < 2^l) : k ≤ h G S := by
  classical
  induction k generalizing S with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    let C := S.filter (G.Adj x)
    let T := S.filter (Gᶜ.Adj x)
    have hct : C.card + T.card + 1 = S.card := by
      have h := deg_add_compl G hx
      rw [deg_card,deg_card] at h
      exact h
    have htd : T.card ≤ d := by simpa only [T,←deg_card] using hd x hx
    have hc : C ⊆ S := filter_subset _ _
    have ht : T ⊆ S := filter_subset _ _
    rw [Nat.succ_mul k (l+1)] at hs
    obtain ⟨B,hb,hlb,hcov⟩ := hit G C T d l (by omega) (htd.trans_lt hl)
      (fun y hy => (deg_mono Gᶜ hc y).trans (hd y (ht hy)))
      (disjoint_left.mpr fun y hy hy' =>
        ((G.compl_adj _ _).mp (mem_filter.mp hy').2).2 (mem_filter.mp hy).2)
    have ha : insert x B ⊆ S := insert_subset hx (hb.trans hc)
    have hm := dominates (star G x B (fun y hy => (mem_filter.mp (hb hy)).2)) ha (by
      intro y hy
      obtain ⟨hys,hn⟩ := mem_sdiff.mp hy
      by_cases he : G.Adj x y
      · exact ⟨x,mem_insert_self _ _,he⟩
      have hn' : x ≠ y := fun hxy => hn (by simp [hxy])
      obtain ⟨z,hz,hzy⟩ := hcov y (mem_filter.mpr ⟨hys,(G.compl_adj _ _).mpr ⟨hn',he⟩⟩)
      exact ⟨z,mem_insert_of_mem hz,hzy⟩)
    have hp := ih (S \ insert x B) (by
      rw [card_sdiff_of_subset ha]
      have := card_insert_le x B
      omega) (fun y hy => (deg_mono Gᶜ sdiff_subset _).trans (hd y (mem_sdiff.mp hy).1))
    omega

theorem dense (G : SimpleGraph V) (S : Finset V) (H D d l : ℕ)
    (hm : mass Gᶜ S < S.card * D) (h₁ : d < 2^l)
    (h₂ : 2*d*(3*d+(H+1)*(l+1)) + S.card*D ≤ S.card*(2*d)) :
    H < h G S := by
  obtain ⟨W,hw,hd,hs⟩ := trim Gᶜ S d
  rw [Nat.mul_comm S.card (2*d)] at h₂
  have hlt : 3*d+(H+1)*(l+1) < W.card := by
    by_contra! hn
    have := Nat.mul_le_mul_left (2*d) hn
    omega
  exact (high_degree_minor G W (H+1) d l hlt hd h₁).trans (h_mono G hw)

#print axioms dense
end Hadwiger
