# The sharp three-cube bound

[Lean source](MatrixCubes.lean) · [Axiom report](axioms.txt) · [Manuscript](../matrix-three-cubes.pdf)

The theorem `OrderCubes.waring_number` proves `IsLeast {n : ℕ | Covers R n} 3`. Here `Covers R n` quantifies over every two-by-two matrix over the given order and asks for a sum of cubes indexed by `Fin n`. The entry `OrderCubes.gadreKatre` states the two bounds together with the explicit two-cube obstruction. The proof of `OrderCubes.threeCubes` and the obstruction `OrderCubes.notTwo` can also be checked individually.

The order is modeled by a commutative domain of characteristic zero with a finite integral basis `B`. The arithmetic hypothesis is `¬3 ∣ Algebra.discr ℤ B`. No maximality or unique factorization assumption is used. The local congruences and lifting steps are all proved in the same file.

The proof imports Mathlib under the [repository pin](lakefile.toml). From the repository root run

```sh
bash results/matrix-three-cubes/lean/replay.sh
```

All four reports use only `propext`, `Classical.choice` and `Quot.sound`.
