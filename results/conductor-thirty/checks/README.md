# Critical fibers at conductor 30

Run from this directory with assertions enabled. Both scripts use the Python standard library and were tested with Python 3.14.4. They print JSON to standard output. The second script subdivides an interval cover and takes longer.

```sh
python3 -B -W error verify_critical_fibers.py
python3 -B -W error verify_period_detection.py
```

The first script factors the restricted derivative, computes the critical value polynomial by a norm and interpolation, and checks the nonvanishing of the Hessian factors. The polynomial is
\(v^4-12v^3-180v^2+2147v+2705\), with discriminant \(-78257788855051\). Coefficient arrays in the output start with the constant term.

The second script encloses the lower real critical value in \([-13.085936,-13.085933]\). It uses rational bounds for π and outward rounding for trigonometric intervals. Every surviving five-column multiset satisfies the cosine bounds in the paper's Morse index argument. The expected output has 12 certified leaves at each of depths 9 and 10 and zero unresolved leaves. These counts refer to boxes in the cover. An unresolved depth-18 box raises an exception.

The paper proves the reduction to this cover, the Hessian index criterion and the analytic arguments for detecting the singularity. The scripts check the finite computations in those arguments.

## Polynomial relations and the scalar equation

The [connection certificate](connection/connection.json) supplies 1,131 exponent arrays, their 40 selected indices, the weights, 7,663 integration-by-parts terms and a rational matrix for the trace identity. Run the following commands from this directory with Python 3.10 or later.

```sh
python3 -B -W error connection/verify_connection.py
python3 -B -W error connection/audit_connection.py
python3 -B -W error connection/audit_data.py
python3 -B -W error connection/verify_witnesses.py ../lean/full
python3 -B -W error connection/verify_words.py
python3 -B -W error connection/audit_words.py
```

[Reconstruction](connection/verify_connection.py) identifies every orbit after adding a step, combines the indicated integer identities, and checks the Laurent connection, nilpotence, both ranks and the matrix derivative identity. [Independent enumeration](connection/audit_connection.py) computes the series using triangular-lattice walks and tests the equations and rank on the resulting coefficients. [Table checks](connection/audit_data.py) compare the Lean orbit witnesses and integer rows with the certificate and deliberately corrupt five inputs. [Matrix checks](connection/verify_witnesses.py) operate directly on the data in the Lean files. [Word checks](connection/verify_words.py) and [perturbation tests](connection/audit_words.py) examine the change of coordinates and the transfer of differential operators. These programs accompany Section 5 of the [paper](../conductor-thirty.pdf).
