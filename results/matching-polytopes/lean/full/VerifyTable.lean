import Recurrence
import Count
import Values

namespace LS
theorem exact_count (t : ℕ) (ht : t ≤ 520) : (K t ^ 104).trace = counts[t]! :=
  count_of_valid t _ ht (all_valid t ht) (packed_good t).2 (Transfer.decoded t)
end LS
