# n-body-lean

Zero-dependency Lean 4 (`leanprover/lean4:v4.23.0`) formalization for:

> **Universal Parabolic-Shear Generation, Rationality Obstructions, and PSPACE-Completeness of Generalized $N$-Body Scattering Maps**

## Highlights
- **Zero external dependencies** (`leanprover/lean4:v4.23.0`, standard axioms only: subset of `[propext, Classical.choice, Quot.sound]`, zero `sorry`s, zero `native_decide` / `ofReduceBool`).
- **23 verified headline theorems** indexed in [`Statements.lean`](Statements.lean) with mandatory non-vacuity witness `example`s over the exact rational field `Q`.

## Modules
| Module | Contents |
| --- | --- |
| `NBody/Algebra.lean` | Minimal `CommRing`, `Field`, `OrderedCommRing` hierarchy and exact rational field `Q` via `Quotient`. |
| `NBody/Mat2.lean` | $2\times 2$ matrices over any `CommRing`, $\mathrm{SL}_2$ adjugate, parabolic shears, block Jacobian `blockJac`. |
| `NBody/TraceParabolicity.lean` | **Theorem 1** (Antisymmetry fixed point, Exact Trace-Parabolicity Law $\operatorname{tr}(M(u_2)M(u_1)) = 2 + (u_1u_2)^2 - (u_1+u_2)^2$, Exact $\mathrm{SL}_2$ parabolic-shear conjugation) & **Theorem 2** (Universal realization across power-law $1/r^\alpha$, logarithmic point-vortex, curved $\mathbb{S}^2/\mathbb{H}^2$, and rational Pythagorean scattering). |
| `NBody/RationalObstruction.lean` | **Theorem 3(a)** (Lowest-terms coprimality & numerator $\ge 27$ proving $c(p/q) \ne 1/k$ for all rational $y=p/q>1$ and $k \ge 1$). |
| `NBody/SanovFreeGroup.lean` | **Theorem 3(b)** (Sanov Ping-Pong Free-Group Theorem for $c \ge 2$ over any `OrderedCommRing`, ruling out forward-only positive-word inversion). |
| `NBody/PositiveWordTQBF.lean` | **Theorem 3(c)** (Exact commutator AND-gate, 64-letter forward-only positive-word replacements at $c=1/6$, and sound recursive QBF compiler `compilePosQBF`). |
| `NBody/QuadraticBootstrap.lean` | **Theorem 4** (Discrete Alekseev–Gröbner Quadratic Bootstrap Lemma and dyadic polynomial-space precision collapse theorem). |

## Build & Verify
```bash
lake build
```
