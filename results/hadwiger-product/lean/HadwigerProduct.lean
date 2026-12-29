import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

set_option linter.unusedSectionVars false
open Finset
namespace Hadwiger
variable {V : Type*} [DecidableEq V]
variable {G H : SimpleGraph V} {S A B : Finset V} {x y : V}

def Connected (G : SimpleGraph V) (A : Finset V) : Prop :=
  (G.induce (A : Set V)).Connected

def Touch (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

lemma Touch.symm (h : Touch G A B) : Touch G B A := by
  obtain ⟨x,hx,y,hy,h⟩ := h
  exact ⟨y,hy,x,hx,h.symm⟩

/-- A complete minor in the subgraph on S, represented by its branch sets. -/
structure Model (G : SimpleGraph V) (S : Finset V) (M : Finset (Finset V)) : Prop where
  contained : ∀ A ∈ M, A ⊆ S
  connected : ∀ A ∈ M, Connected G A
  pairs : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B ∧ Touch G A B

open Classical in
noncomputable def h (G : SimpleGraph V) (S : Finset V) : ℕ :=
  S.powerset.powerset.sup fun M => if Model G S M then M.card else 0

variable {M : Finset (Finset V)}

lemma Model.le (hm : Model G S M) : M.card ≤ h G S := by
  classical
  have hM : M ∈ S.powerset.powerset := mem_powerset.mpr fun A ha =>
    mem_powerset.mpr (hm.contained A ha)
  unfold h
  exact le_sup_of_le (f := fun M => if Model G S M then M.card else 0) hM (by simp [hm])

lemma h_le {k : ℕ} (hp : ∀ M, Model G S M → M.card ≤ k) : h G S ≤ k := by
  classical
  unfold h
  apply Finset.sup_le
  intro M _
  split
  · exact hp M ‹_›
  · exact Nat.zero_le _

lemma h_mono (G : SimpleGraph V) (hAB : A ⊆ B) : h G A ≤ h G B :=
  h_le fun M hm => Model.le (M := M) ⟨fun _ ha => (hm.contained _ ha).trans hAB,
    hm.connected, hm.pairs⟩

lemma Connected.nonempty (ha : Connected G A) : A.Nonempty := by
  obtain ⟨x,hx⟩ := ha.2.some
  exact ⟨x,hx⟩

lemma point (G : SimpleGraph V) (x : V) : Connected G {x} := by
  rw [Connected, SimpleGraph.connected_iff]
  refine ⟨fun a b => ?_, ⟨⟨x,by simp⟩⟩⟩
  have ea : a.val = x := by simpa using a.property
  have eb : b.val = x := by simpa using b.property
  have e : a = b := Subtype.ext (ea.trans eb.symm)
  exact e ▸ SimpleGraph.Reachable.refl _

lemma star (G : SimpleGraph V) (x : V) (B : Finset V)
    (he : ∀ y ∈ B, G.Adj x y) : Connected G (insert x B) := by
  let a : (insert x B : Finset V) := ⟨x,mem_insert_self _ _⟩
  have hr : ∀ b, (G.induce (↑(insert x B) : Set V)).Reachable a b := by
    rintro ⟨y,hy⟩
    rcases mem_insert.mp hy with rfl | hy
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (he y hy)
  rw [Connected, SimpleGraph.connected_iff]
  exact ⟨fun p q => (hr p).symm.trans (hr q), ⟨a⟩⟩

lemma insert_model (hm : Model G S M) (ha : Connected G A) (hs : A ⊆ S)
    (hd : ∀ B ∈ M, Disjoint A B ∧ Touch G A B) :
    Model G S (insert A M) ∧ (insert A M).card = M.card + 1 := by
  have hA : A ∉ M := fun hA => by
    obtain ⟨x,hx⟩ := ha.nonempty
    exact disjoint_left.mp (hd A hA).1 hx hx
  refine ⟨⟨?_,?_, ?_⟩, card_insert_of_notMem hA⟩
  · simpa [hs] using hm.contained
  · simpa [ha] using hm.connected
  intro X hX Y hY hne
  rcases mem_insert.mp hX with rfl | hXm
  · rcases mem_insert.mp hY with rfl | hY
    · contradiction
    · exact hd _ hY
  · rcases mem_insert.mp hY with rfl | hY
    · exact ⟨(hd X hXm).1.symm,(hd X hXm).2.symm⟩
    · exact hm.pairs X hXm Y hY hne

lemma model_one (ha : Connected G A) (hs : A ⊆ S) : Model G S {A} :=
  ⟨by simpa, by simpa, by simp⟩

lemma h_pos (G : SimpleGraph V) (hne : S.Nonempty) : 1 ≤ h G S := by
  obtain ⟨x,hx⟩ := hne
  simpa using (model_one (point G x) (singleton_subset_iff.mpr hx)).le

lemma h_two (hx : x ∈ S) (hy : y ∈ S) (he : G.Adj x y) : 2 ≤ h G S := by
  have m := model_one (point G x) (singleton_subset_iff.mpr hx)
  obtain ⟨hm,hc⟩ := insert_model m (point G y) (singleton_subset_iff.mpr hy) (by
    simp [he.ne.symm, Touch, he.symm])
  have h := hm.le
  rwa [hc,card_singleton] at h

lemma dominates (ha : Connected G A) (hs : A ⊆ S)
    (hd : ∀ y ∈ S \ A, ∃ x ∈ A, G.Adj x y) :
    h G (S \ A) + 1 ≤ h G S := by
  have hp : 1 ≤ h G S := h_pos G (ha.nonempty.mono hs)
  suffices h G (S \ A) ≤ h G S - 1 by omega
  apply h_le
  intro M hm
  have hm' : Model G S M := ⟨fun X hX => (hm.contained X hX).trans sdiff_subset,
    hm.connected, hm.pairs⟩
  obtain ⟨hm'',hc⟩ := insert_model hm' ha hs (by
    intro B hB
    obtain ⟨y,hy⟩ := (hm.connected _ hB).nonempty
    obtain ⟨x,hx,hxy⟩ := hd y (hm.contained _ hB hy)
    exact ⟨disjoint_left.mpr fun z hz hz' => (mem_sdiff.mp (hm.contained _ hB hz')).2 hz,
      x,hx,y,hy,hxy⟩)
  have := hm''.le
  omega

end Hadwiger
set_option linter.unusedSectionVars false
open Finset
namespace Hadwiger
variable {V : Type*} [DecidableEq V]
variable {G H : SimpleGraph V} {S A B : Finset V} {x y : V}

lemma triangle (ha : Connected G A) (hs : A ⊆ S)
    (hx : x ∈ S) (hy : y ∈ S) (hxa : x ∉ A) (hya : y ∉ A) (he : G.Adj x y)
    (tx : ∃ z ∈ A, G.Adj x z) (ty : ∃ z ∈ A, G.Adj y z) :
    3 ≤ h G S := by
  obtain ⟨hm,hc⟩ := insert_model (model_one ha hs) (point G x)
    (singleton_subset_iff.mpr hx) (by simp [Touch,tx,hxa])
  obtain ⟨hm',hc'⟩ := insert_model hm (point G y)
    (singleton_subset_iff.mpr hy) (by simp [Touch,ty,hya,he.symm,he.ne.symm])
  have := hm'.le
  rwa [hc', hc, card_singleton] at this

lemma extend (ha : Connected G A) (he : ∃ z ∈ A, G.Adj x z) : Connected G (insert x A) := by
  obtain ⟨z,hz,hxz⟩ := he
  let W : Set V := ↑(insert x A)
  have hs : (A : Set V) ⊆ W := coe_subset.mpr (subset_insert _ _)
  let p : W := ⟨x,mem_insert_self _ _⟩
  let f := (G.induceHomOfLE hs).toHom
  have he : (G.induce W).Adj p (f ⟨z,hz⟩) := hxz
  have hr : ∀ q, (G.induce W).Reachable p q := by
    rintro ⟨b,hb⟩
    rcases mem_insert.mp hb with hbx | hb'
    · subst b
      exact SimpleGraph.Reachable.refl _
    · exact he.reachable.trans ((ha.1 ⟨z,hz⟩ ⟨b,hb'⟩).map f)
  rw [Connected, SimpleGraph.connected_iff]
  exact ⟨fun a b => (hr a).symm.trans (hr b), ⟨p⟩⟩

lemma leaf (hne : S.Nonempty) (hsmall : h G S ≤ 2) :
    ∃ x ∈ S, ∀ y ∈ S, G.Adj x y → ∀ z ∈ S, G.Adj x z → y = z := by
  classical
  by_contra! hmin
  let good (A : Finset V) := Connected G A ∧
    ∃ x ∈ S, x ∉ A ∧ (∃ z ∈ A, G.Adj x z) ∧ ∃ y ∈ S, y ∉ A ∧ G.Adj x y
  have hex : (S.powerset.filter good).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy,hxy,z,hz,hxz,hn⟩ := hmin x hx
    refine ⟨{y},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hy),
      point G y,x,hx,?_,⟨y,mem_singleton_self _,hxy⟩,z,hz,?_,hxz⟩⟩
    · simpa using hxy.ne
    · simpa using hn.symm
  obtain ⟨A,hA,hmax⟩ := exists_max_image _ Finset.card hex
  obtain ⟨hs,ha,x,hx,hxa,ht,y,hy,hya,hxy⟩ := mem_filter.mp hA
  have hs' := mem_powerset.mp hs
  have ht' : ∀ z ∈ S, G.Adj y z → z ≠ x → z ∉ A := by
    intro z _ hyz _ hz
    have := triangle ha hs' hx hy hxa hya hxy ht ⟨z,hz,hyz⟩
    omega
  obtain ⟨z,hz,hyz,hzx⟩ : ∃ z ∈ S, G.Adj y z ∧ z ≠ x := by
    obtain ⟨z,hz,hyz,w,hw,hyw,hwz⟩ := hmin y hy
    by_cases he : z = x
    · exact ⟨w,hw,hyw,(he ▸ hwz : x ≠ w).symm⟩
    · exact ⟨z,hz,hyz,he⟩
  have hc := hmax (insert x A) (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset hx hs'),extend ha ht,y,hy,by simp [hxy.ne.symm,hya],
    ⟨x,mem_insert_self _ _,hxy.symm⟩,z,hz,by simp [hzx,ht' z hz hyz hzx],hyz⟩)
  rw [card_insert_of_notMem hxa] at hc
  omega

end Hadwiger
set_option linter.unusedSectionVars false
open Finset
namespace Hadwiger
variable {V : Type*} [DecidableEq V]
variable {G H : SimpleGraph V} {S A B : Finset V} {x y : V}

lemma blocks {U : Finset V} {k m : ℕ}
    (hsize : U.card ≤ k * m)
    (hall : ∀ B ⊆ U, B.card ≤ m → ∃ y ∈ S, H.Adj x y ∧ ∀ u ∈ B, H.Adj y u) :
    ∃ T ⊆ S, T.card ≤ k ∧ (∀ y ∈ T, H.Adj x y) ∧ (∀ u ∈ U, ∃ y ∈ T, H.Adj y u) := by
  induction k generalizing U with
  | zero =>
    have h : U = ∅ := by simpa using hsize
    exact ⟨∅,by simp [h]⟩
  | succ k ih =>
    obtain ⟨B,hB,hc⟩ := exists_subset_card_eq (min_le_left U.card m)
    obtain ⟨y,hy,hxy,hallB⟩ := hall B hB (hc ▸ min_le_right _ _)
    have hc' : (U \ B).card ≤ k * m := by
      rw [card_sdiff_of_subset hB,hc]
      rw [Nat.succ_mul] at hsize
      omega
    obtain ⟨T,hT,ht,hxe,hue⟩ := ih hc' (fun D hD => hall D (hD.trans sdiff_subset))
    refine ⟨insert y T, insert_subset hy hT, (card_insert_le ..).trans (by omega),?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact hxy
      · exact hxe _ hz'
    · intro u hu
      by_cases hb : u ∈ B
      · exact ⟨y,mem_insert_self _ _,hallB _ hb⟩
      obtain ⟨v,hv,hev⟩ := hue _ (mem_sdiff.mpr ⟨hu,hb⟩)
      exact ⟨v,mem_insert_of_mem hv,hev⟩

def Obstruct (G : SimpleGraph V) (S : Finset V) (b : ℕ) : Prop :=
  ∀ A ⊆ S, Connected G A → A.card ≤ b → ∃ y ∈ S \ A, ∀ z ∈ A, ¬G.Adj z y

lemma no_dominator (ih : ∀ T ⊂ S, T.card ≤ h G T * h H T)
    (hbad : h G S * h H S < S.card) : Obstruct G S (h H S) := by
  intro A hA ha hc
  by_contra! hdom
  have he := dominates ha hA hdom
  have hstrict : S \ A ⊂ S := by
    obtain ⟨x,hx⟩ := ha.nonempty
    exact ⟨sdiff_subset,fun hsub => (mem_sdiff.mp (hsub (hA hx))).2 hx⟩
  have h1 := (ih _ hstrict).trans (Nat.mul_le_mul_left _ (h_mono H hstrict.1))
  have h2 := Nat.mul_le_mul_right (h H S) he
  rw [Nat.succ_mul] at h2
  rw [card_sdiff_of_subset hA] at h1
  omega

/-- The star argument in both colours forces large neighbourhoods. -/
lemma forced (hx : x ∈ S)
    (hcov : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b ∨ H.Adj a b)
    (hg : Obstruct G S (h H S)) (hh : Obstruct H S (h G S))
    (hb : 1 ≤ h G S) (hd : 1 ≤ h H S)
    {U : Finset V} (hu : U ⊆ S) (he : ∀ y ∈ U, G.Adj x y)
    (hef : ∀ y ∈ S, y ≠ x → y ∉ U → H.Adj x y) :
    (h G S - 1) * (h H S - 1) < U.card := by
  by_contra! hsmall
  obtain ⟨T,hT,ht,hte,htc⟩ := blocks (x := x) (S := S) (H := H) hsmall (by
    intro B hB hcard
    obtain ⟨y,hym,hymiss⟩ := hg (insert x B) (insert_subset hx (hB.trans hu))
      (star G x B (fun y hy => he _ (hB hy))) ((card_insert_le ..).trans (by omega))
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hym
    have hU : ∀ z ∈ insert x B, H.Adj y z := by
      intro z hz
      have hzS := insert_subset hx (hB.trans hu) hz
      have hne : z ≠ y := by rintro rfl; contradiction
      exact ((hcov z hzS y hy hne).resolve_left (hymiss z hz)).symm
    exact ⟨y,hy,(hU x (mem_insert_self _ _)).symm,fun u h => hU u (mem_insert_of_mem h)⟩)
  obtain ⟨y,hy,hn⟩ := hh (insert x T) (insert_subset hx hT) (star H x T hte)
    ((card_insert_le ..).trans (by omega))
  obtain ⟨hyS,hne⟩ := mem_sdiff.mp hy
  by_cases hyu : y ∈ U
  · obtain ⟨v,hv,hvy⟩ := htc y hyu
    exact hn v (mem_insert_of_mem hv) hvy
  exact hn x (mem_insert_self _ _) (hef y hyS (by rintro rfl; simp at hne) hyu)

lemma big (hne : S.Nonempty) (hcov : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b ∨ H.Adj a b)
    (hg : Obstruct G S (h H S)) (hh : Obstruct H S (h G S))
    (hb : 1 ≤ h G S) (hd : 1 ≤ h H S) :
    3 ≤ h G S := by
  have ha' : 2 ≤ h G S := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy,hn⟩ := hh {x} (singleton_subset_iff.mpr hx) (point H x)  (by simpa using hb)
    obtain ⟨hyS,hne⟩ := mem_sdiff.mp hy
    exact h_two hx hyS ((hcov x hx y hyS (by simpa using (Ne.symm (show y ≠ x from by simpa using hne)))).resolve_right (hn _ (mem_singleton_self _)))
  have hb' : 2 ≤ h H S := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy,hn⟩ := hg {x} (singleton_subset_iff.mpr hx) (point G x)  (by simpa using hd)
    obtain ⟨hyS,hne⟩ := mem_sdiff.mp hy
    exact h_two hx hyS ((hcov x hx y hyS (by simpa using (Ne.symm (show y ≠ x from by simpa using hne)))).resolve_left (hn _ (mem_singleton_self _)))
  by_contra! ht
  classical
  obtain ⟨x,hx,hdeg⟩ := leaf hne (by omega : h G S ≤ 2)
  let U := S.filter (G.Adj x)
  have hs := forced hx hcov hg hh hb hd (U := U) (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2) (by
      intro y hy hne hny
      exact (hcov x hx y hy hne.symm).resolve_left (fun he => hny (mem_filter.mpr ⟨hy,he⟩)))
  have hc : U.card ≤ 1 := card_le_one.mpr fun a ha b hb => hdeg a (mem_filter.mp ha).1
    (mem_filter.mp ha).2 b (mem_filter.mp hb).1 (mem_filter.mp hb).2
  rw [show h G S - 1 = 1 by omega,one_mul] at hs
  omega

theorem two_colors (G H : SimpleGraph V) (S : Finset V)
    (hcov : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b ∨ H.Adj a b) :
    S.card ≤ h G S * h H S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  by_contra! hb
  have hne := card_pos.mp (Nat.zero_le _ |>.trans_lt hb)
  have ih' (T) (ht : T ⊂ S) := ih T ht fun a ha b hb' => hcov a (ht.1 ha) b (ht.1 hb')
  have hi := no_dominator ih' hb
  have hj := no_dominator (G := H) (H := G)
    (fun T ht => (Nat.mul_comm (h G T) (h H T)) ▸ ih' T ht) (by rwa [Nat.mul_comm])
  have hc' : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → H.Adj a b ∨ G.Adj a b :=
    fun a ha b hb hn => (hcov a ha b hb hn).symm
  have hp := h_pos G hne
  have hq := h_pos H hne
  have hp' := big hne hcov hi hj hp hq
  have hq' := big hne hc' hj hi hq hp
  obtain ⟨x,hx⟩ := hne
  let U := (S.erase x).filter (G.Adj x)
  let W := (S.erase x).filter (fun y => ¬G.Adj x y)
  have hu := forced hx hcov hi hj hp hq (U := U)
    ((filter_subset _ _).trans (erase_subset _ _)) (fun _ h => (mem_filter.mp h).2) (by
      intro y hy hne hny
      exact (hcov x hx y hy hne.symm).resolve_left (fun he =>
        hny (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hy⟩,he⟩)))
  have hw := forced hx hc' hj hi hq hp (U := W)
    ((filter_subset _ _).trans (erase_subset _ _)) (by
      intro y hy
      obtain ⟨hey,hgy⟩ := mem_filter.mp hy
      obtain ⟨hne,hy⟩ := mem_erase.mp hey
      exact (hcov x hx y hy hne.symm).resolve_left hgy)
    (fun y hy hn hny => by
      by_contra no
      exact hny (mem_filter.mpr ⟨mem_erase.mpr ⟨hn,hy⟩,no⟩))
  have hsum : U.card + W.card = (S.erase x).card := card_filter_add_card_filter_not _
  have hc := (ih' _ (erase_ssubset hx)).trans (Nat.mul_le_mul
    (h_mono G (erase_subset x S)) (h_mono H (erase_subset x S)))
  have h1 := h G S - 1
  have h2 := h H S - 1
  generalize ha : h G S = a at *
  generalize hh : h H S = b at *
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq'
  rw [show 3+i-1 = i+2 by omega,show 3+j-1 = j+2 by omega] at hu hw
  nlinarith

#print axioms two_colors
end Hadwiger
