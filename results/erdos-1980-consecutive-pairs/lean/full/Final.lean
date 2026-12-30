import Degrees
import Classify

namespace ConsecutiveProducts

/-- Two-term asymptotic for pairs with identical prime support, with
the count taken over all integers satisfying 1 < m < n < X. -/
theorem asymptotic : Asymptotic :=
  asymptotic_of_classification classify23 classify34

end ConsecutiveProducts
#print axioms ConsecutiveProducts.asymptotic
