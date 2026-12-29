import LocalMerge
import Glue

namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    {r : V → V} {b K : ℕ} {ε η : ℝ}

/-- Rescale the groups in the selected family simultaneously. Groups
outside the family retain their previous roots and coordinates. -/
theorem rescale (hs : sign M) (hp : ∀ S : Finset V, S.card ≤ K*b → PDOn M S)
    (hn : Normal M r b ε) (hε : 0 < ε) (hη : 0 < η) (hle : ε ≤ η) (hu : η ≤ 1)
    (hK : 1 ≤ K) (F : Finset (Finset V))
    (hd : ∀ T ∈ F, ∀ S ∈ F, T ≠ S → Disjoint T S)
    (hf : ∀ T ∈ F, T ⊆ roots r ∧ 2 ≤ T.card ∧ T.card ≤ K ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ linked T (groupB M r) t ∧
        ∃ a ∈ T, ∃ x : V → ℝ, x a = 1 ∧ (∀ i, i ∉ T → x i = 0) ∧
          energy (groupB M r) x ≤ goal K η t) :
    ∃ (s : V → ℝ) (r' : V → V), (∀ i, 0 < s i) ∧ Normal (scaled M s) r' (K*b) η ∧
      (roots r').card + F.card ≤ (roots r).card := by
  apply glue hn hε hle hK F hd (fun T ht =>
    ⟨(hf T ht).1,(hf T ht).2.1,(hf T ht).2.2.1⟩)
  intro T ht
  obtain ⟨a,ha,w,hw⟩ := local_merge hs hp hn hε hη hle hu T (hf T ht)
  exact ⟨a,w,ha,hw⟩

end CDV
