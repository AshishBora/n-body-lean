# n-body-lean

Zero-dependency Lean 4 (`leanprover/lean4:v4.23.0`) formalization library accompanying our research program on the classical and power-law $`N`$-body problem, including unconditional continuous-ODE power-law ($`U_\alpha(q) \propto r^{-\alpha}`$) extensions of OpenAI's December 29, 2026 Newtonian $`N`$-body paper.

- **Interactive Web Simulator:** [N-Body Problem Explorer (`/labs/n-body/`)](https://ashishbora.github.io/labs/n-body/)
- **Verification Bar:** `leanprover/lean4:v4.23.0` · **zero external dependencies** (no Mathlib download) · **132 audited headline theorems across 27 modules** indexed in [`Statements.lean`](Statements.lean) · **0 `sorry`s** · **standard axioms only** (`[propext, Classical.choice, Quot.sound]`, zero `native_decide` / `ofReduceBool` / `trustCompiler`) · mandatory non-vacuity witness `example`s over the exact rational field `Q`.

> **Scope Transparency (Lean 4 vs. Continuous-ODE Proofs):** Every continuous-ODE, Liouville-invariance, section-sweep, regularization, and measure-theoretic step is proved analytically in the accompanying LaTeX manuscripts. The Lean 4 modules below machine-verify the exact algebraic cancellations, exponent identities, cubic/quadratic monotonicity and root brackets, effective-potential convexity, flux-summability inequalities, and rational numerical witnesses that anchor each proof.

---

## Flagship Series: Power-Law ($`1/r^\alpha`$) Extensions of OpenAI (Dec 29, 2026)

In December 2026, OpenAI established sharp Newtonian ($`\alpha = 1`$) phase-volume thresholds for explosion and superhyperbolic escape ($`N \le 5`$ vs. $`N \ge 6`$). The five Lean 4 modules below verify the algebraic, exponent, and witness cores for our unconditional continuous-ODE generalizations across homogeneous power-law potentials $`U_\alpha(q) = \sum_{i<j} m_i m_j / |q_i - q_j|^\alpha`$:

| Paper / Preprint | Status | Lean 4 Module | Theorems | What Lean 4 Verifies |
| --- | --- | --- | :---: | --- |
| **Four-Body Power-Law Completeness & Strong-Force Barriers** ($`N=4`$, $`d=2,3`$, $`\alpha \in (0, 6/5)`$ / $`(0, 4/3)`$) | [Hexagon 2701.00560](https://hexagonmath.org/2701.00560) | `NBody/PowerLawCompleteness.lean` | 7 | Planar & spatial exponent balancing, positivity of $`\theta_{4,2}(\alpha)`$ & $`\theta_{4,3}(\alpha)`$, strong-force Lagrange–Jacobi barrier ($`\alpha \ge 2`$), Newtonian $`1/7`$ recovery |
| **Spatial Four-Body Power-Law Superhyperbolic Exclusion & Normal Asymptotics** ($`N=4`$, $`d=3`$, $`\alpha \in (3/4, 2)`$) | [Hexagon 2701.00577](https://hexagonmath.org/2701.00577) | `NBody/PowerLawSuperhyperbolic.lean` | 6 | Similarity flux conversion $`V^{-(12/\alpha-6)}`$, weak/strong middle-section flux exponents, dyadic summability on $`(3/4, 2)`$, rational witnesses |
| **Spatial Five-Body Power-Law Completeness Past Newton** ($`N=5`$, $`d=3`$, $`\alpha \in (0, \alpha_\star)`$, $`\alpha_\star \approx 1.0169 > 1`$) | [Hexagon 2701.00617](https://hexagonmath.org/2701.00617) | `NBody/PowerLawFiveBody.lean` | 7 | Sum-of-squares positivity of cubic $`P_5'`$ ($`24\alpha^3-9\alpha^2+4\alpha-20`$), effective-potential convexity, 4-regime positivity, $`10/377`$ Newtonian recovery & super-Newtonian witness at $`\alpha = 101/100`$ |
| **Planar Regularizable Four-Body Superhyperbolic Exclusion & Delay Integrability** ($`N=4`$, $`d=2`$, all McGehee $`\alpha_k = 2 - 2/k`$) | Under review (`2701.01620`) | `NBody/PowerLawPlanarSuperhyperbolic.lean` | 4 | Exact Bohlin–Levi-Civita cancellation $`2k - 2 - \alpha_k k = 0`$, planar flux $`4/(k-1)`$, large-gap summability, isolated-triple stop-time tail $`2(k-1)/(2k-1)`$ |
| **General $`N`$-Body Completeness ($`N \ge 4, d \ge 2`$) & Planar Five-Body Cubic Refinement** ($`\alpha < \alpha_{\mathrm{dbl}}(N,d)`$; $`\alpha_{2\mathrm{D}}^\star \approx 0.6994 > 2/3`$) | [Hexagon 2701.01619](https://hexagonmath.org/2701.01619) | `NBody/PowerLawGeneralNBody.lean` + `NBody/PowerLawFiveBodyPlanar.lean` | 4 + 6 | $`N`$-independent balance cancellation ($`E_d + E_s = (4d-2)/\alpha + 1`$), positivity of $`\theta_{N,d}`$, asymptotic frontier ratios $`< 3/4, 5/7`$, planar 5-body cubic $`41\alpha^3-36\alpha^2+28\alpha-16`$ & $`\alpha = 69/100`$ witness |

---

## Additional Modules (Scattering Complexity, Central Configurations & Flux Scaling)

| Group | Modules | Highlights |
| --- | --- | --- |
| **Foundations** | `Algebra.lean`, `Mat2.lean` | Self-contained `CommRing`, `Field`, `OrderedField`, exact rationals `Q` via `Quotient`, and $`2\times 2`$ $`\mathrm{SL}_2`$ matrix algebra. |
| **Scattering Complexity & Turing Barriers** | `TraceParabolicity.lean`, `RationalObstruction.lean`, `SanovFreeGroup.lean`, `PositiveWordTQBF.lean`, `QuadraticBootstrap.lean`, `VariableGronwall.lean`, `CocycleBootstrap.lean`, `SensitivityBarrier.lean`, `SymplecticMinsky.lean`, `PrecisionVolumeBarrier.lean`, `RobustUnboundedMinsky.lean`, `ShiftOracleBarrier.lean`, `AnalyticKeplerBarrier.lean` | Universal trace-parabolicity law, rational shear obstruction ($`\mathrm{num} \ge 27`$), Sanov ping-pong free-group theorem, 64-letter QBF compiler, quadratic/cocycle bootstraps, symplectic Minsky counter embeddings, and precision/volume/Keplerian energy-depletion barriers. |
| **Central Configurations & Point Vortices** ([Hexagon 2701.00585](https://hexagonmath.org/2701.00585)) | `Dziobek.lean`, `InverseRealizability.lean`, `RhombusDichotomy.lean`, `ConvexUniqueness.lean` | Dziobek sign-coherence identity, mixed-sign 4-vortex crystal witness $`(11, -4, 11, -4)`$, force-law-invariant rhombus aspect-ratio dichotomy $`(1/3, 3)`$, and calculus-free global rhombus uniqueness across all $`\alpha \ge 0`$. |
| **Phase-Volume Flux Scaling** ([Hexagon 2701.00586](https://hexagonmath.org/2701.00586)) | `PowerLawFlux.lean`, `OpenSetFluxBarrier.lean`, `BoundaryLogFlux.lean`, `FiveBodyComputation.lean` | Universal $`N`$-invariant action–flux gap $`f - k_d = 3d - 2`$, critical explosion exponents $`\alpha_{\mathrm{expl}}(N,d)`$, boundary log-flux identities, and aiming-window scaling. |

---

## Build & Verify

Requires Lean 4 `v4.23.0` (automatically selected by [`lean-toolchain`](lean-toolchain)):

```bash
lake build
```

All 132 headline declarations are typechecked in [`Statements.lean`](Statements.lean). To verify axioms for any theorem (e.g., `NBody.general_nbody_balance_cancellation`):

```bash
lake env lean --stdin <<'EOF'
import NBody.PowerLawGeneralNBody
#print axioms NBody.general_nbody_balance_cancellation
#print axioms NBody.general_nbody_theta_pos
#print axioms NBody.general_nbody_below_explosion_frontier
#print axioms NBody.general_nbody_witnesses_Q
EOF
```
