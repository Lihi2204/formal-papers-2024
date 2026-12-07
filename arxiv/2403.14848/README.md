# Learning WENO for Entropy Stable Schemes to Solve Conservation Laws

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory of Deep Sign-Preserving WENO (DSP-WENO)
reconstructions and TeCNO high-order entropy stable finite-difference schemes for hyperbolic
conservation laws, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

All items below refer to the compiled LaTeX source (`main.tex` including `shared.tex`,
`manuscript.tex`, and `supplement.tex`) of `arXiv:2403.14848` (Philip Charles and Deep Ray,
*Learning WENO for entropy stable schemes to solve conservation laws*). Each item is
accompanied by a verified Lean counterexample on genuine mathematical carriers and a
corresponding amended theorem in `namespace Papers.arxiv_2403_14848`.

### 1. Unclipped SP-WENOc Perturbations and Weight Consistency

- **Location**: `manuscript.tex` (`arXiv:2403.14848`), Section 3.2 (SP-WENOc),
  lines 222–225 and 232.
- **Note**: In the compiled text of Section 3.2, the SP-WENOc perturbation modification
  is stated as
  $\overline{C}_1 = C_1 - \frac{1}{4}\frac{\mathcal{G}}{1 - \theta_i^+}$,
  $\overline{C}_2 = C_2 - \frac{1}{4}\frac{\mathcal{G}}{1 - \theta_{i+1}^-}$
  without clamping to $[-3/8, 1/8]$, while line 232 states that SP-WENOc retains all properties
  enumerated in Section 3.1 (including consistency, $-3/8 \le C_1, C_2 \le 1/8$) except the
  bound $|\llbracket z\rrbracket_{i+1/2}| \le 2|\Delta z_{i+1/2}|$. Without clamping,
  $\overline{C}_1$ or $\overline{C}_2$ can exit $[-3/8, 1/8]$ inside the C-region when
  $\theta_i^+$ or $\theta_{i+1}^-$ is close to $1$.
- **Lean counterexample**: `Papers.arxiv_2403_14848.spWenocUnclippedCounterexample_discrepancy`
  in `Papers/arxiv-2403.14848/SpWeno.lean`. On the C-region stencil
  `spWenocUnclippedCounterexample = ![-14 / 5, -1, 1, 5]` (where $\theta_i^+ = 9/10 < 1$,
  $\theta_{i+1}^- = 2 > 1$, and $\mathcal{G} = 8$), `spWenocUnclippedPerturbations` violates
  `IsConsistentPerturbation` (its first coordinate falls below $-3/8$) and also exceeds
  $2|\Delta z_{i+1/2}|$.
- **Formalized statement**: Coordinatewise clamping
  $C_k^\# = \min(\max(\overline{C}_k, -3/8), 1/8)$ (`spWenocClampedPerturbations`) restores
  consistency (`spWenocClampedPerturbations_consistent`) while preserving the sign property
  (`spWenocClamped_hasSignProperty`), negation symmetry (`spWenocClamped_neg`), mirror symmetry
  (`spWenocClamped_mirrorStencil`), and inner-jump monotonicity
  (`spWenocClamped_innerJump_sign_eq`), and still fails the $2|\Delta z_{i+1/2}|$ jump bound on
  `spWenocClampedCounterexample = ![17, -1, 1, 5]` (`spWenocClampedCounterexample_jump_gt`).

### 2. Sign of the First Component of the Compressible Euler Entropy Variables

- **Location**: `manuscript.tex` (`arXiv:2403.14848`), Section 5.3 (Compressible Euler equations),
  line 595.
- **Note**: For the compressible Euler mathematical entropy
  $\eta = -\rho s / (\gamma - 1)$ with $s = \ln p - \gamma \ln \rho$ and $\beta = \rho / (2p)$,
  the compiled inline formula writes the entropy-variable vector $\bm{v} = \nabla_{\bm{u}}\eta$
  as $[-\beta|\mathbf{u}|^2 - (\gamma - s)/(\gamma - 1),\, 2\beta\mathbf{u}^\top,\, -2\beta]^\top$,
  with a minus sign rather than a plus sign in front of $(\gamma - s)/(\gamma - 1)$.
- **Lean counterexample**: `Papers.arxiv_2403_14848.not_hasFDerivAt_tadmorEntropy_compiledEulerEntropyVar1`
  (with concrete specializations `_dim1` and `_dim3`) in `Papers/arxiv-2403.14848/EulerKepec.lean`.
  At the admissible stationary diatomic air state `stationaryAirCons d = (1, 0, 5 / 2)` with
  $\gamma = 7/5$ ($\rho = 1$, $\mathbf{u} = \mathbf{0}$, $p = 1$, $s = 0$), the true density
  partial derivative $\partial\eta/\partial\rho$ equals $+7/2$
  (`fderiv_tadmorEntropy_stationaryAirCons_density_dir`), whereas the compiled inline expression
  `compiledEulerEntropyVar1` evaluates to $-7/2$ (`compiledEulerEntropyVar1_stationaryAirCons`),
  so no vector with that first component can represent the Fréchet derivative of $\eta$.
- **Formalized statement**: With first component $+(\gamma - s)/(\gamma - 1) - \beta|\mathbf{u}|^2$,
  `hasFDerivAt_tadmorEntropy_beta` and `hasFDerivAt_tadmorEntropyFlux_beta` establish the exact
  Fréchet derivative $\nabla_{\bm{u}}\eta = \bm{v}$ and entropy-flux compatibility on
  `eulerAdmissibleSet d` in every dimension $d$ for all $\gamma > 1$.

### 3. Swapped Coordinates in the Section SM2 Prose Description of Case 4a

- **Location**: `supplement.tex` (`arXiv:2403.14848`), Section SM2 (Vertex Selection Algorithm),
  line 48.
- **Note**: For Case 4a ($\theta_{i+1}^- = 1$, $\theta_i^+ > 1$), line 48 correctly
  identifies the feasible segment as $C_1 = 1/8$, $-3/8 \le C_2 \le 1/8$, but then lists the
  other endpoint and midpoint with swapped coordinates as $(-3/8, 1/8)$ and $(-1/8, 1/8)$ (the
  Case 5a coordinates, where $C_2 = 1/8$ and $C_1$ varies). Algorithm SM1 (`supplement.tex`,
  line 136) lists the correct Case 4a vertices
  $[(1/8, -3/8), (1/8, 1/8), (1/8, 1/8), (1/8, -3/8), (1/8, -1/8)]$.
- **Lean counterexample**: `Papers.arxiv_2403_14848.case4a_prose_swapped_not_isSignFeasible`
  in `Papers/arxiv-2403.14848/VertexSelection.lean`. On the Case 4a jump-ratio pair
  $(\theta_i^+, \theta_{i+1}^-) = (2, 1)$, the swapped prose points give
  `signPropFactor 2 1 (-3 / 8, 1 / 8) = -1 < 0` and
  `signPropFactor 2 1 (-1 / 8, 1 / 8) = -1 / 2 < 0`, violating `IsSignFeasible 2 1`.
- **Formalized statement**: Algorithm SM1 (`vertexSelectionAlg`) emits the segment along
  $C_1 = 1/8$, $-3/8 \le C_2 \le 1/8$, and every output vertex satisfies `IsSignFeasible`
  (`vertexSelectionAlg_isSignFeasible`) with midpoint $(1/8, -1/8)$
  (`vertexSelectionAlg_case4a_midpoint`).

## Source & Attribution

- **Title**: *Learning WENO for Entropy Stable Schemes to Solve Conservation Laws*
- **Author(s)**: Philip Charles, Deep Ray
- **Copyright**: Copyright © 2025 Philip Charles, Deep Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14848 (`arXiv:2403.14848v2`); DOI: https://doi.org/10.1137/24m1697566; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematics**: All analytical definitions, structural properties, lemmas,
  algorithms, and conservation/stability theorems from the compiled manuscript
  (`manuscript.tex`, Sections 2–5) and supplementary material (`supplement.tex`,
  Sections SM1–SM3), including Lemma 1 (TeCNO semi-discrete entropy stability), Definition 1
  (feasible perturbation regions), Table SM1 (case classification), Algorithm SM1
  (vertex selection), Lemma SM1 (three-jump stability bound), all SP-WENO,
  SP-WENOc, and DSP-WENO properties and counterexamples, and end-to-end TeCNO4 entropy
  stability for linear advection, inviscid Burgers' equation, and the 1D compressible Euler
  equations with Chandrashekar's KEPEC flux and Roe/Rusanov dissipation.
- **Outside formal scope**: Empirical neural-network training experiments (Adam optimization,
  synthetic training dataset sampling), C++/PyTorch wall-clock timings, and floating-point
  simulation convergence tables/plots in Section 5 and Section SM4.
- **Source notes**: Three minor statement discrepancies in the compiled source are documented
  with Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Architecture & Source Correspondence

All declarations are exported through `Papers/arxiv-2403.14848.lean` inside
`namespace Papers.arxiv_2403_14848`:

| Module | Source sections & labels | Main mathematical results |
|:--- |:--- |:--- |
| `SpWeno.lean` | `manuscript.tex` §3 (SP-WENO, SP-WENOc, Definition 1); `supplement.tex` §SM1 (Table SM1) | Undivided jumps/averages, `HasSignProperty`/`HasVecSignProperty`, third-order WENO operator $\mathcal{P}$ and $\Delta z_{i+1/2} = 0$ guard, affine/quadratic exactness, SP-WENO and all six properties, SP-WENOc unclipped counterexample and clamped repair, functional $\mathcal{L}$, convexity of `IsSignFeasible`, and complete classification of all ten feasible-region cases. |
| `EulerKepec.lean` | `manuscript.tex` §5.3 (Compressible Euler equations) | Multi-dimensional polytropic Euler thermodynamics ($\beta = \rho/(2p)$, $s = \ln p - \gamma\ln\rho$, $\eta = -\rho s/(\gamma-1)$), stationary-air counterexample to the inline $v_1$ sign and repaired Fréchet derivatives, Chandrashekar's 1D KEPEC flux (consistency, symmetry, Jameson kinetic-energy preservation, Tadmor entropy conservation), Roe vs. Rusanov wave-speed dissipation dominance, and Modified Sod witness. |
| `EntropyStable.lean` | `manuscript.tex` §2 (Lemma 1), §5.2–§5.3 (linear advection, Burgers, Euler) | Uniform 1D mesh, 2nd- and 4th-order entropy conservative fluxes ($\tilde{\mathbf{f}}$, $\tilde{\mathbf{f}}^4$) with semi-discrete and periodic total entropy conservation, 1st-order matrix-dissipation entropy stability, Lemma 1 (`tecno_semiDiscrete_entropy_stable`) and TeCNO4 entropy stability, 4th-order degree-4 exactness for linear advection, scalar TeCNO4 for linear advection and Burgers, and 1D Euler KEPEC TeCNO4 with Roe/Rusanov dissipation. |
| `VertexSelection.lean` | `manuscript.tex` §4 (DSP-WENO, vertex selection); `supplement.tex` §SM2 (Algorithm SM1) | Stencil scaling $z^*$ and jump-ratio invariance, feature maps $\mathcal{S}$ and $\mathcal{F}$ (negation invariance and uniform bounds), adaptive box parameters $\gamma_1, \gamma_2$, orthogonal projection point $(\hat{x}, \hat{y})$, Algorithm SM1 across all twelve leaf branches, universal vertex sign-feasibility (`vertexSelectionAlg_isSignFeasible`), convex-hull closure, non-asymptotic $\mathcal{O}(h)$ bounds in pentagonal and flipped-triangular branches, centroid identities, and Case 4a prose discrepancy witness. |
| `DspWeno.lean` | `manuscript.tex` §4 (§4.3–§4.4, Remark 5), §5.1; `supplement.tex` §SM3 (Lemma SM1) | 120-parameter ReLU MLP (`dspWenoMlpSpec`, `finrank_dspWenoMlpSpec_parameters`) with softmax output (`dspWenoNetwork`), full DSP-WENO perturbation/reconstruction/scaled-jump pipeline, training objective $\Pi(\boldsymbol{\Phi})$ and interface error $\mathcal{E}_h$, consistency/sign-property/negation-symmetry/inner-jump/affine-exactness and quantitative third-order smooth error bounds, Lemma SM1 (`dspWenoGridJump_stability_bound`), concrete mirror-symmetry and positivity-preservation counterexamples, and end-to-end TeCNO4 + DSP-WENO semi-discrete entropy stability for general systems, linear advection, Burgers, and 1D Euler KEPEC. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2403_14848'
```
