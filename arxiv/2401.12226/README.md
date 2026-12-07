# High Order Multiscale Methods for Advection-Diffusion Equation in Highly Oscillatory Regimes (`arXiv:2401.12226v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, spatial finite-difference and ghost-point discretizations, and uniform-in-$\varepsilon$ time-integration propositions of Clarissa Astuto, *"High order multiscale methods for advection-diffusion equation in highly oscillatory regimes: application to surfactant diffusion and generalization to arbitrary domains"* (`arXiv:2401.12226v2`).

## Formalization Notes

Source inspected: `paper_final.tex` (`arXiv:2401.12226v2`, Clarissa Astuto, 2024).

During formalization in `namespace Papers.arxiv_2401_12226`, five mathematical formula and operator-ordering discrepancies were noted in compiled sections of `paper_final.tex`. Each item below records the compiled source location, the mathematical discrepancy, the compiling counterexample on canonical carriers, and the amended statement proved in Lean.

---

### 1. Swapped Stencil Weights in 1D Near-Boundary Extrapolation (Section 2.1.2, lines 316 & 320)

- **Source location**: Section 2.1.2, unnumbered display equations on `paper_final.tex:316` and `paper_final.tex:320`.
- **Statement in source**: Eliminating derivatives up to third order from the Taylor expansions of $c(x \pm h)$ and $c(x \pm 2h)$ (`paper_final.tex:299-302`) is written as
  $$c(x) = \frac{4 c(x + 2h) + 4 c(x - 2h) - c(x + h) - c(x - h)}{6}$$
  and discretely $c_j = \frac{4 c_{j+2} + 4 c_{j-2} - c_{j+1} - c_{j-1}}{6}$.
- **Mathematical note**: In the symmetric combinations $c(x + h) + c(x - h) = 2 c(x) + h^2 c''(x) + O(h^4)$ and $c(x + 2h) + c(x - 2h) = 2 c(x) + 4 h^2 c''(x) + O(h^4)$, eliminating $h^2 c''(x)$ places weight $4$ on $x \pm h$ and weight $-1$ on $x \pm 2h$. With the swapped weights printed on lines 316 and 320, evaluating on the quadratic polynomial $c(t) = t^2$ at $x = 0$ gives $5 h^2 \neq 0$ for every $h \neq 0$, yielding $\Theta(h^2)$ rather than $O(h^4)$ accuracy. Notably, the subsequent reduced stencil displayed on `paper_final.tex:324` already reflects the unswapped fourth-order relation $6 c_j = 4 c_{j+1} + 4 c_{j-1} - c_{j+2} - c_{j-2}$ applied along both axes.
- **Lean counterexample & repair** (`SpatialDiscretization.lean`):
  - Verbatim formula & counterexample: `paperBoundaryExtrap1D` and `paperBoundaryExtrap1D_quadratic_counterexample`.
  - Amended formula, $O(h^4)$ Taylor bound, cubic exactness, and line-324 stencil reduction: `fourthOrderExtrap1D`, `fourthOrderExtrap1D_consistency`, `fourthOrderExtrap1D_polynomial_exact`, and `fourthOrderLaplacianStencil_nearBoundary_reduction`.

---

### 2. Sign of Radial Direction in Closest Boundary Point on $\Gamma_{\mathcal{B}}$ (Section 2.2.1, line 483)

- **Source location**: Section 2.2.1, unnumbered display equation on `paper_final.tex:483`.
- **Statement in source**: For a circular bubble $\mathcal{B}$ centered at $O$ of radius $R_{\mathcal{B}}$ and a ghost point $G \in \mathcal{B}$, the closest boundary point $B \in \Gamma_{\mathcal{B}}$ is written as
  $$B = O + R_{\mathcal{B}} \frac{O - G}{|O - G|}.$$
- **Mathematical note**: While $(O - G) / |O - G|$ is the outward unit normal from the fluid domain $\Omega = \mathcal{S} \setminus \mathcal{B}$ into the bubble $\mathcal{B}$ (`paper_final.tex:562`), adding $R_{\mathcal{B}} (O - G) / |O - G|$ to $O$ projects across $O$ to the antipodal point on $\Gamma_{\mathcal{B}}$ at Euclidean distance $R_{\mathcal{B}} + |G - O|$ from $G$. For every ghost point $G$ strictly inside the bubble with $0 < |G - O| < R_{\mathcal{B}}$, the distance-minimizing point on $\Gamma_{\mathcal{B}}$ is $B = O + R_{\mathcal{B}} \frac{G - O}{|G - O|}$ at strictly smaller distance $R_{\mathcal{B}} - |G - O|$.
- **Lean counterexample & repair** (`GhostPointDiscretization.lean`):
  - Verbatim formula & counterexample: `paperAntipodalCirclePoint` and `paperAntipodalCirclePoint_errata_counterexample`.
  - Repaired projection & global interface minimality: `closestCirclePoint`, `closestCirclePoint_mem_bubbleInterface`, and `euclDist_closestCirclePoint_le`.

---

### 3. Parameter Rescaling in 1D Cubic Lagrange Interpolation Weights $l(\vartheta_\alpha)$ and $l'(\vartheta_\alpha)$ (Section 2.2.1, lines 534–535)

- **Source location**: Section 2.2.1, unnumbered display equations for $l(\vartheta_\alpha)$ and $l'(\vartheta_\alpha)$ on `paper_final.tex:534-535` (compared with $l''(\vartheta_\alpha)$ on `paper_final.tex:536`).
- **Statement in source**: For normalized offset $\vartheta_\alpha = s_\alpha (x_B - x_G) / h \in [0, 1)$ on the four-point stencil $\{0, 1, 2, 3\}$, `paper_final.tex:534` writes
  $$l(\vartheta_\alpha) = \left(\tfrac{1}{2}\big(1-\tfrac{1}{2}\vartheta_\alpha\big)\big(\tfrac{3}{2}\vartheta_\alpha-1\big)\big(\tfrac{3}{2}\vartheta_\alpha-2\big),\; \tfrac{9}{4}\vartheta_\alpha\big(\tfrac{3}{2}\vartheta_\alpha-2\big)\big(\tfrac{3}{2}\vartheta_\alpha-1\big),\; \tfrac{9}{4}\vartheta_\alpha\big(1-\tfrac{3}{2}\vartheta_\alpha\big)\big(\tfrac{1}{2}\vartheta_\alpha-1\big),\; \tfrac{1}{4}\vartheta_\alpha\big(\tfrac{3}{2}\vartheta_\alpha-1\big)\big(\tfrac{3}{2}\vartheta_\alpha-2\big)\right),$$
  and `paper_final.tex:535` writes
  $$l'(\vartheta_\alpha) = \frac{1}{h}\left(-\tfrac{1}{6}\big(\tfrac{27}{4}\vartheta_\alpha^2-18\vartheta_\alpha+11\big),\; \tfrac{3}{2}\big(\tfrac{9}{4}\vartheta_\alpha^2-5\vartheta_\alpha+2\big),\; -\tfrac{3}{2}\big(\tfrac{9}{4}\vartheta_\alpha^2-4\vartheta_\alpha+1\big),\; \tfrac{1}{6}\big(\tfrac{27}{4}\vartheta_\alpha^2-9\vartheta_\alpha+2\big)\right).$$
- **Mathematical note**: Relative to the unscaled second-derivative weights $l''(\vartheta_\alpha) = \frac{1}{h^2}\big(-2(\frac{1}{2}\vartheta_\alpha - 1),\, 3\vartheta_\alpha - 5,\, -2(\frac{3}{2}\vartheta_\alpha - 2),\, \vartheta_\alpha - 1\big)$ on line 536 (which equal $L_m''(\vartheta_\alpha) / h^2$ for the standard $\{0, 1, 2, 3\}$ cubic Lagrange basis), the displayed formula for $l(\vartheta_\alpha)$ introduces mixed $\frac{3}{2}\vartheta_\alpha$ and $\frac{1}{2}\vartheta_\alpha$ rescalings while $l'(\vartheta_\alpha)$ evaluates $L'(\frac{3}{2}\vartheta_\alpha) / h$:
  - At $\vartheta_\alpha = 2/3 \in [0, 1)$, all four components of $l(2/3)$ on line 534 vanish simultaneously, so $\sum_{m=0}^3 l_m(2/3) = 0 \neq 1$ and constant functions are not reproduced.
  - Because $l'(\vartheta_\alpha) = L'(\frac{3}{2}\vartheta_\alpha) / h$, `paper_final.tex:535` reproduces derivatives of degree $\le 1$ polynomials ($\sum_m l'_m(\vartheta_\alpha) = 0$ and $\sum_m m\,l'_m(\vartheta_\alpha) = 1/h$), but fails already on quadratic polynomials: evaluating on $P(x) = x^2$ at $\vartheta_\alpha = 1/3 \in [0, 1)$ with $h = 1$ gives $\sum_{m=0}^3 l'_m(1/3)\, m^2 = 1 \neq \frac{2}{3} = P'(1/3)$.
  Using the standard $\{0, 1, 2, 3\}$ Lagrange basis `Lagrange.basis` gives partition of unity, reproduces `paper_final.tex:536` identically upon differentiating twice, and yields exactness on all bivariate bicubic polynomials.
- **Lean counterexamples & repair** (`GhostPointDiscretization.lean`):
  - Verbatim weights & counterexamples: `paperCubicBasisWeights`, `paperRescaledCubicBasis_errata_counterexample` ($\vartheta = 2/3$), `paperCubicDeriv1Weights`, and `paperRescaledCubicDeriv1_errata_counterexample` ($\vartheta = 1/3$, $P(x) = x^2$).
  - Repaired basis, line-536 second-derivative agreement, and 16-point bicubic exactness: `cubicLagrangeBasis`, `cubicLagrangeDeriv1`, `cubicLagrangeDeriv2`, `cubicLagrangeDeriv2_formulas`, `interp16Val_bicubic_exact`, and `ghostRobinExpr_interp16_bicubic_exact`.

---

### 4. Operator Ordering in Factored Expressions for $\mathbb{M}_2$ and $\mathbb{M}_3$ (Section 2.3, Propositions 2 & 3, lines 679–680 & 698–703)

- **Source location**: Proposition 2 (`paper_final.tex:675-691`, specifically `paper_final.tex:679-680`) and Proposition 3 (`paper_final.tex:694-715`, specifically `paper_final.tex:698-703`). (Note also a minor differential notation omission in the second line of $\mathbb{M}_3$ on `paper_final.tex:698`, where the outer `ds` is omitted from the triple integral but included in the proof on `paper_final.tex:755`.)
- **Statement in source**: In Propositions 2 and 3, the multi-integral correction terms $\mathbb{M}_2$ and $\mathbb{M}_3$ place operator products such as $(Q^{\mathrm{4th}}_h)^2$, $Q^{\mathrm{4th}}_h L^{\mathrm{4th}}_h$, $Q^{\mathrm{4th}}_h L^{\mathrm{4th}}_h Q^{\mathrm{4th}}_h$, $(Q^{\mathrm{4th}}_h)^2 L^{\mathrm{4th}}_h$, and $(Q^{\mathrm{4th}}_h)^3$ to the left of the integrated velocity field $\vec{u}_h$, whereas the proof of Proposition 3 (Eq. (2.33), `paper_final.tex:754-756`) derives the scheme from the ordered non-commuting backward-Duhamel operator integrals of $L^{\mathrm{4th}}_h + Q^{\mathrm{4th}}_h(\vec{u}_h(s/\varepsilon))$.
- **Mathematical note**: When the velocity separates into a scalar $1$-periodic time factor multiplying a spatial field, $\vec{u}_h(t/\varepsilon) = \psi(t/\varepsilon) \vec{w}_h$ (as in every numerical test in Section 3, `paper_final.tex:996-998`), the scalar factor $\psi$ commutes with $L^{\mathrm{4th}}_h$ and $Q^{\mathrm{4th}}_h(\vec{w}_h)$, so the factored expressions in Propositions 2 and 3 coincide identically with the ordered operator integrals and achieve uniform $O(\Delta t^2)$ and $O(\Delta t^3)$ convergence verbatim. However, when a spatially varying velocity vector acts diagonally via Eq. (2.11) (`fourthOrderAdvectionOp h N (diagVel v) = (fourthOrderConstAdvectionOp 1 h N) ∘ diagMulOp v`), spatial finite differencing does not commute with pointwise velocity multiplication; on the 25-node grid `GridState 4` with $h = 1 > 0$, pulling $(Q^{\mathrm{4th}}_h)^2$ and $(Q^{\mathrm{4th}}_h)^3$ left of the pointwise velocity integrals yields a global error bounded below by $128 \Delta t = \Omega(\Delta t)$ at $t_{\mathrm{fin}} = 1$, preventing $O(\Delta t^2)$ and $O(\Delta t^3)$ convergence unless the ordered operator integrals of Eq. (2.33) (`schemeM2`, `schemeM3`) or separable scalar modulation are used.
- **Lean counterexample & repair** (`PicardScheme.lean`, `NonCommutativityCounterexample.lean`, & `MainPropositions.lean`):
  - Non-commutativity & order-reduction counterexamples (`NonCommutativityCounterexample.lean`): `fourthOrderAdvectionOp_noncomm_diagMulOp`, `factoredDiagOp2_not_second_order`, and `factoredDiagOp3_not_third_order`.
  - Ordered operator-integral theorems (valid for arbitrary continuous $1$-periodic space-time velocities) & scalar-modulated theorems (matching the factored $\mathbb{M}_2, \mathbb{M}_3$ displays verbatim): `schemeM2_smul_eq_scalar`, `schemeM3_smul_eq_scalar`, `pro_2nd`, `pro_3rd`, `pro_2nd_scalarModulated`, `pro_3rd_scalarModulated`, `pro_2nd_ghost`, `pro_3rd_ghost`, and `pro_3rd_ghost_scalarModulated`.

---

### 5. Missing Factor $\frac{1}{2}$ on the $t^{n+1}$ Manufactured Forcing Term in Crank–Nicolson Discretizations (Section 3, Eqs. (3.1) and (3.5), lines 920–924 & 942–945)

- **Source location**: Section 3, Eq. (3.1) (`paper_final.tex:920-924`) and Eq. (3.5) (`paper_final.tex:942-945`).
- **Statement in source**: Both manufactured-solution Crank–Nicolson equations write the artificial forcing term on the right-hand side as
  $$+ \frac{1}{2} F(c^{\mathrm{exa}}(x_h, y_h, t^n)) + F(c^{\mathrm{exa}}(x_h, y_h, t^{n+1})),$$
  omitting parentheses around $F(\dots, t^n) + F(\dots, t^{n+1})$ (so the factor $\frac{1}{2}$ applies only to the $t^n$ evaluation).
- **Mathematical note**: For a Crank–Nicolson time discretization (`paper_final.tex:925`), the source must be averaged symmetrically as $\frac{1}{2}\big(F(\dots, t^n) + F(\dots, t^{n+1})\big)$. Without parentheses, as $\Delta t \to 0$ the forcing term limits to $\frac{3}{2} F$ rather than $F$, producing an $O(1)$ residual error $-\frac{1}{2} F$ whenever $F \neq 0$. Evaluating on $c^{\mathrm{exa}}(x, y, t) = t$ ($c^n = 0$, $c^{n+1} = \Delta t$, $F \equiv 1$, zero velocity) at the deep interior grid node `(2, 2)` of `GridState 4` yields residual $-1/2 \neq 0$ for every $\Delta t \neq 0$ and $h \in \mathbb{R}$, whereas the symmetric average $\frac{1}{2}(F^n + F^{n+1})$ yields residual `0`.
- **Lean counterexample & repair** (`CrankNicolsonManufactured.lean`):
  - Verbatim formulas & $O(1)$ counterexample: `paperCrankNicolsonConstResidual`, `paperCrankNicolsonVarResidual`, and `paperCrankNicolson_errata_counterexample`.
  - Repaired symmetric Crank–Nicolson residuals & linear-in-time exactness: `crankNicolsonConstResidual`, `crankNicolsonVarResidual`, `crankNicolsonConstResidual_zero_of_linear_time`, and `crankNicolsonVarResidual_zero_of_linear_time`.

## Source & Attribution

- **Title**: *High order multiscale methods for advection-diffusion equation in highly oscillatory regimes: application to surfactant diffusion and generalization to arbitrary domains*
- **Author(s)**: Clarissa Astuto
- **Copyright**: Copyright © 2024 Clarissa Astuto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12226 (`arXiv:2401.12226`, `arXiv:2401.12226v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements, discretizations, and proofs have been translated into Lean 4, with formula and operator-ordering discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiomatic foundation**: All declarations and theorems in `Papers.arxiv_2401_12226` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conjecture hypotheses.
- **Formalized mathematical content**:
  - **Section 1 (Multiscale surfactant model)**: Lennard-Jones attractive-repulsive potential $V(x)$, dimensionless rescaled potential $U(\zeta)$, and positivity of the effective boundary adsorption parameter $\mathcal{M} = \delta \int_0^{L+1} \exp(-U(\zeta)) \, d\zeta$.
  - **Section 2.1 (Cartesian spatial discretizations)**: Uniform 2D Cartesian grid state and velocity spaces on `EuclideanSpace ℝ (GridIdx N)`; second-order 5-point and fourth-order 9-point Laplacian and advection stencils and bounded linear operators; polynomial exactness and explicit $O(h^2)$ and $O(h^4)$ Taylor consistency bounds; near-boundary fourth-order 1D extrapolation and 2D Laplacian stencil reduction; and variable-coefficient fourth-order divergence advection operators $Q_h^{\mathrm{4th}}(\vec{u}_h)$.
  - **Section 2.2 (Irregular domains and ghost-point interpolation)**: Level-set domain decomposition ($\Omega$, $\mathcal{B}$, $\Gamma_{\mathcal{B}}$), normal and tangential boundary differential combinations, circular signed-distance geometry, active/internal/ghost/inactive Cartesian grid partitions satisfying $\mathcal{N} = N_I + N_G$, closest-point projection onto $\Gamma_{\mathcal{B}}$, 16-point upwind tensor-product cubic Lagrange interpolation built on `Lagrange.basis` with bicubic polynomial exactness, and coupled active-grid bounded linear operators $L_{\mathrm{i},h}^{\mathrm{4th}}$ and $Q_{\mathrm{i},h}^{\mathrm{4th}}$ for both sorption Robin/Wentzell and homogeneous Dirichlet boundary conditions.
  - **Section 2.3 (Uniformly accurate multiscale time integration)**: Exact semi-discrete linear oscillatory solutions via `TauCeti.dysonSeriesLeft`, $\varepsilon$-uniform Grönwall and time-derivative bounds, recursive backward-Duhamel expansions, shifted geometric error recurrences, and Propositions 1, 2, and 3 (`pro_1st`, `pro_2nd`, `pro_3rd`) establishing $\varepsilon$-uniform invertibility and $O(\Delta t)$, $O(\Delta t^2)$, and $O(\Delta t^3)$ global convergence on both the regular Cartesian fourth-order system and the coupled ghost-point active-grid system (in both general non-commuting operator-integral form and space-time separable scalar-modulated form).
  - **Section 3 (Benchmark operators, level sets, and non-vacuity)**: Crank–Nicolson manufactured-solution residuals, ellipsoidal, flower-shaped, and cardioid-shaped level-set functions, oscillatory test velocities (`cubicOscVelocity` and `radialOscVelocity`), Gaussian initial profiles, and joint intended-domain non-vacuity theorems on $[-1, 1]^2$ and the perforated bubble domain $[-1, 1]^2 \setminus \mathcal{B}((0,0), 3/10)$.
- **Simulation benchmarks**: Alongside the formalized Section 3 manufactured-solution residuals, benchmark operators, level-set geometries, and non-vacuity theorems above, Section 3 reports empirical Matlab simulation data (floating-point convergence Tables 1–3, error and detector-concentration figures, and CPU runtime measurements) illustrating the schemes.
- **Statement discrepancies**: Five formula and operator-ordering notes in compiled `paper_final.tex` (`arXiv:2401.12226v2`) are recorded with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2401_12226/SpatialDiscretization.lean` | Surfactant Lennard-Jones adsorption constant, 2nd- and 4th-order Cartesian Laplacian/advection stencils and bounded operators, $O(h^2)$/$O(h^4)$ Taylor consistency, and near-boundary extrapolation |
| `Papers/arxiv_2401_12226/CrankNicolsonManufactured.lean` | Manufactured exact two-Gaussian test solution, stationary cubic spatial velocity, literal vs. repaired Crank–Nicolson manufactured residuals, and forcing-omission counterexamples |
| `Papers/arxiv_2401_12226/GhostPointDiscretization.lean` | Level-set geometry, active/ghost grid partitions, closest circle projection, and 16-point upwind cubic Lagrange interpolation via `Lagrange.basis` |
| `Papers/arxiv_2401_12226/GhostPointOperators.lean` | Active-grid Euclidean spaces, coupled Robin/Dirichlet ghost-point operators, ellipsoidal/flower/cardioid level sets, and perforated-grid non-emptiness witnesses |
| `Papers/arxiv_2401_12226/PicardScheme.lean` | Non-autonomous oscillatory Dyson solutions, $\varepsilon$-uniform Grönwall bounds, recursive backward-Duhamel expansions, shifted error recurrences, and abstract 1st/2nd/3rd-order $\varepsilon$-uniform Picard schemes |
| `Papers/arxiv_2401_12226/MainPropositions.lean` | Concrete Propositions 1, 2, and 3 on Cartesian and ghost-point fourth-order operators, and Section 3 benchmark non-vacuity theorems |
| `Papers/arxiv_2401_12226/NonCommutativityCounterexample.lean` | Non-commutativity and `Ω(Δt)` order-reduction counterexamples for diagonally factored $\mathbb{M}_2$ and $\mathbb{M}_3$ |
| `Papers/arxiv_2401_12226.lean` | Top-level umbrella re-exporting all modules in `namespace Papers.arxiv_2401_12226` |
