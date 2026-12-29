# Lean verification of the conductor-thirty period

[Manuscript](../conductor-thirty.pdf) · [Base file](Thirty.lean) · [Base report](axioms.txt) · [Full project](full/) · [Theorems](full/Result.lean) · [Full report](full/axioms.txt)

The main result is `C30.conductor_thirty`, which rules out the existence of an all-real annihilator at the canonical complex root of unity. The theorem `C30.no_real_only_operator` gives the obstruction for every choice of primitive root. For any primitive thirtieth root of unity, any order r and any tuple of complex polynomial coefficients that annihilates the series, the top coefficient has a nonreal conjugate pair of zeros. The proof also specifies 36 points with `C30.leading`, counts them with `C30.cardinality`, and proves the lower bound on degree with `C30.leading_degree`.

[Words30](full/Words30.lean) defines the series by counting ordered words whose roots sum to zero. [Thirty](Thirty.lean) defines the action as a sum of polynomial multiples of ordinary iterated derivatives. For the order-r conclusion, the top polynomial is required to be nonzero. The pointwise vanishing theorems allow it to be zero.

## Replay

From the repository root, run

```sh
bash results/conductor-thirty/lean/full/replay.sh
```

The [full project guide](full/) explains the chain of proofs. The [base file](Thirty.lean) alone proves the quartic root configuration, algebraic descent and formal solution-rank assertions. Section 5 provides the independent route used for the final Lean theorems. The stationary-phase and monodromy arguments in Sections 1–4 remain outside the formal verification.
