# Formalization of `arxiv-2411.00482`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Andrej Brojatsch and Bastian Harrach, *On the
required number of electrodes for uniqueness and convex reformulation in an inverse coefficient
problem* (`arXiv:2411.00482v2`, `requirednumberofelectrodes.tex`), in
`namespace Papers.arxiv_2411_00482`.

## Formalization Notes

Source paper: Andrej Brojatsch and Bastian Harrach, *On the required number of electrodes for
uniqueness and convex reformulation in an inverse coefficient problem* (`arXiv:2411.00482v2`,
DOI: `10.1088/1361-6420/ae1055`, `requirednumberofelectrodes.tex`).

Each entry below records a statement discrepancy in the compiled TeX source together with a
compiling Lean 4 counterexample under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2411_00482/Errata.lean) (satisfying
all remaining hypotheses of the corresponding source statement) and the formalized amended statement,
followed by a summary of minor notational and typographical adjustments.

---

### 1. Step-Count Formula in Theorem 2 and Section 2.2 Remark (`-4n - 3` vs `-4n + 5`)

- **Source location**: `requirednumberofelectrodes.tex`, Section 2 (Theorem 2) and Section 2.2
  (Remark).
- **Mathematical discrepancy and counterexample**: Ensuring that the finite grid
  $z_{j,k} = \frac{a}{2} e'_j + \bigl(a + k \frac{a}{4C}\bigr) e_j$ covers $[a, b + \frac{a}{4C}]$ at
  $C = n - 1$ requires
  $$K \ge \frac{4(n - 1)(b - a)}{a} + 1 = \frac{4(n - 1)b}{a} - 4n + 5.$$
  The printed statements write $-4n - 3$ in place of $-4n + 5$ (a constant shift of $8$). At
  $(n, a, b) = (2, 1, 3)$, the printed formula evaluates to
  $$K_{\mathrm{lit}} = \max(\lceil 4 \cdot 1 \cdot 3 / 1 \rceil - 4 \cdot 2 - 3,\, 2) = \max(1, 2) = 2,$$
  giving $a + K_{\mathrm{lit}} \frac{a}{4(n-1)} = \frac{3}{2} < \frac{13}{4} = b + \frac{a}{4(n-1)}$
  and leaving $[3/2, 13/4]$ untested. Consequently, the $C^1$, symmetric, Loewner-antitone,
  Loewner-convex map
  $$F_1(x) = \mathrm{diag}\!\left(\mathbf{1}_{t \le 5/2}(x_i)\,(5/2 - x_i)^2\right)_{i=0,1}$$
  satisfies the finite-grid directional condition up to $K_{\mathrm{lit}} = 2$ (at
  $z_{j,2} = \frac{1}{2} e'_j + \frac{3}{2} e_j$), yet $F_1(5/2, 5/2) = 0 = F_1(3, 3)$, so $F_1$ is
  not injective on $[1, 3]^2$ and $\hat\gamma = (3, 3)$ is not the unique minimizer of
  $\sum_i \gamma_i$ over $\{\gamma \in [1, 3]^2 \mid F_1(\gamma) \preceq F_1(3, 3)\}$.
- **Lean 4 counterexample**:
  [`literalConvexStepBound`](Papers/arxiv_2411_00482/Errata.lean#L109),
  [`not_convex_step_suffices_literal`](Papers/arxiv_2411_00482/Errata.lean#L118),
  [`hingeDiagMap`](Papers/arxiv_2411_00482/Errata.lean#L145), and
  [`erratum_literal_stepBound_criterion_noninjective`](Papers/arxiv_2411_00482/Errata.lean#L344).
- **Formalization**:
  [`convexStepBound`](Papers/arxiv_2411_00482/LoewnerCalculus.lean#L199)
  (`max (Int.toNat (⌈4 * (n - 1) * b / a⌉ - 4 * n + 5)) 2`, coinciding with `uniqStepBound` at
  $n = 2$ via [`convexStepBound_two`](Papers/arxiv_2411_00482/LoewnerCalculus.lean#L209)),
  [`convexStepBound_sufficient`](Papers/arxiv_2411_00482/AbstractCriteria.lean#L575),
  [`mainsemidefishunt_a`](Papers/arxiv_2411_00482/AbstractCriteria.lean#L895),
  [`mainsemidefishunt_b`](Papers/arxiv_2411_00482/AbstractCriteria.lean#L956), and
  [`mainsemidefishunt`](Papers/arxiv_2411_00482/MainTheorems.lean#L319).

### 2. Strict Positive Definiteness $\mathcal{F}(\gamma) \in \mathbb{S}^m_+$ for Non-Separated Electrodes

- **Source location**: `requirednumberofelectrodes.tex`, Section 2 (Equation (2)).
- **Mathematical discrepancy and counterexample**: Section 2 assumes only that the electrodes
  $\mathcal{E}_1, \ldots, \mathcal{E}_m \subseteq \partial\Omega$ are measurable subsets of positive
  surface measure, without requiring separation or linear independence of the electrode voltage
  functionals, and then concludes strict positive definiteness $\mathcal{F}(\gamma) \in \mathbb{S}^m_+$
  from coercivity of the bilinear form $b$. On concentric disks
  $\Omega_1 = B(0, 1) \subset \Omega = B(0, 2) \subset \mathbb{R}^2$ with two coinciding
  full-boundary electrodes $\mathcal{E}_0 = \mathcal{E}_1 = \partial\Omega$ and a two-semicircle
  partition of $\partial\Omega_1$, all standing domain, electrode, and interface hypotheses of
  Section 2 hold, yet the nonzero current vector $I = (1, -1)$ produces zero boundary forcing
  $\sum_k I_k v|_{\mathcal{E}_k} = 0$ on $H^1_\square(\Omega)$ and hence
  $I^T \mathcal{F}(\gamma) I = 0$.
- **Lean 4 counterexample**:
  [`errOuterDomain`](Papers/arxiv_2411_00482/Errata.lean#L403),
  [`errInnerDomain`](Papers/arxiv_2411_00482/Errata.lean#L414),
  [`errOverlapElectrodes`](Papers/arxiv_2411_00482/Errata.lean#L425),
  [`isShuntDomain_errConcentric`](Papers/arxiv_2411_00482/Errata.lean#L460),
  [`isElectrodeConfiguration_errOverlap`](Papers/arxiv_2411_00482/Errata.lean#L502),
  [`isFrontierPartition_errHalf`](Papers/arxiv_2411_00482/Errata.lean#L512), and
  [`erratum_nonseparated_electrodes_not_posDef`](Papers/arxiv_2411_00482/Errata.lean#L595).
- **Formalization**:
  [`shuntForwardMap_posSemidef`](Papers/arxiv_2411_00482/ForwardProblem.lean#L359) establishes positive semidefiniteness
  unconditionally; [`shuntForwardMap_posDef_iff_linearIndependent`](Papers/arxiv_2411_00482/ForwardProblem.lean#L408) proves
  that $\mathcal{F}(\gamma)$ is strictly positive definite if and only if the electrode voltage
  functionals are linearly independent on $H^1_\square(\Omega)$; and
  [`shuntForwardMap_posDef_of_isSeparatedElectrodes`](Papers/arxiv_2411_00482/ForwardProblem.lean#L447) proves strict
  positive definiteness whenever the electrodes have pairwise disjoint closures
  (`IsSeparatedElectrodes`).

### 3. Box Scope $[a, b]^n$ vs Global Orthant Scope $\mathbb{R}^n_+$ in Injectivity and Converse Monotonicity

- **Source location**: `requirednumberofelectrodes.tex`, Section 2 (Theorem 1(b) and the converse
  monotonicity remark following Theorem 2) and Section 2.2 (Theorem 3(b)).
- **Mathematical discrepancy and counterexample**: Theorem 1(b) and Theorem 3(b) state global
  injectivity on $\mathbb{R}^n_+$ and the remark after Theorem 2 states that
  $\mathcal{F}(y) \preceq \mathcal{F}(x)$ implies $\sum_{i=1}^n (y_i - x_i) > 0$ for all distinct
  $x, y \in \mathbb{R}^n_+$, whereas the finite-grid hypothesis only samples coordinates calibrated
  to the compact box $[a, b]^n$. For $(n, m, a, b) = (2, 2, 1, 3)$ and
  $$F_3(x) = \mathrm{diag}\!\left(\mathbf{1}_{t \le 4}(x_i)\,(4 - x_i)^2\right)_{i=0,1},$$
  every grid coordinate satisfies $1 + k/4 \le 13/4 < 4$ for $2 \le k \le 9$, so both the $C = 1$
  and repaired $C = n - 1$ finite-grid conditions hold on $[1, 3]^2$; nevertheless, the points
  $x = (5, 5)$ and $y = (4, 4)$ in $\mathbb{R}^2_+$ satisfy $x \ne y$, $F_3(y) = 0 = F_3(x)$, and
  $\sum_{i=0}^1 (y_i - x_i) = -2 \le 0$.
- **Lean 4 counterexample**:
  [`erratum_converse_monotonicity_not_global`](Papers/arxiv_2411_00482/Errata.lean#L650) and
  [`erratum_injectivity_not_global`](Papers/arxiv_2411_00482/Errata.lean#L683).
- **Formalization**:
  [`converse_monotonicity_on_box`](Papers/arxiv_2411_00482/AbstractCriteria.lean#L871),
  [`shuntForwardMap_converse_monotonicity`](Papers/arxiv_2411_00482/MainTheorems.lean#L233),
  [`uniqshunt2`](Papers/arxiv_2411_00482/AbstractCriteria.lean#L663), and
  [`uniqshunt`](Papers/arxiv_2411_00482/MainTheorems.lean#L207), scoped to `box n a b`.

### 4. Pointwise vs Box-Wide Quantifier Scope on $x$ in Lemma 2(a)

- **Source location**: `requirednumberofelectrodes.tex`, Section 2.1 (Lemma 2(a)).
- **Mathematical discrepancy and counterexample**: Lemma 2(a) assumes the directional condition
  $F'(x)(e'_j - e_j) \npreceq 0$ ($j = 1, \ldots, n$) *"for some $x \in \mathbb{R}^n_+$"*, while
  concluding that $F'(x)$ is injective *"for all $x \in [a, b]^n$"*. Testing a single point
  $x_0 \in [a, b]^n \subseteq \mathbb{R}^n_+$ does not propagate derivative injectivity across all of
  $[a, b]^n$: for $F_1$ on $(n, m, a, b) = (2, 2, 1, 3)$, the point $x_0 = (1, 1) \in [1, 3]^2$
  satisfies $F_1'(x_0)(e'_j - e_j) \npreceq 0$ for every $j$, while $F_1'(3, 3) = 0$ is not
  injective at $(3, 3) \in [1, 3]^2$.
- **Lean 4 counterexample**:
  [`erratum_lem11_pointwise_not_box`](Papers/arxiv_2411_00482/Errata.lean#L721).
- **Formalization**:
  [`lem11_a_pointwise`](Papers/arxiv_2411_00482/AbstractCriteria.lean#L201) (pointwise derivative injectivity and lower norm
  bound at a given $x \in \mathbb{R}^n_+$) and [`lem11_a_box`](Papers/arxiv_2411_00482/AbstractCriteria.lean#L246) (box-wide
  derivative injectivity when the directional condition holds for all $x \in [a, b]^n$).

### 5. Minor Notational and Typographical Adjustments

- **Conductivity factor $\sigma$ in the variational form (Section 2)**: The unnumbered variational
  display in Section 2 omits the piecewise-constant conductivity weight
  $\sigma = \sigma_1 \chi_{\Omega_1} + \sigma_2 \chi_{\Omega_2}$ inside
  $\int_\Omega \nabla u \nabla v\,\mathrm{d}x$, whereas Equation (1) and the discretized stiffness
  matrix $\mathcal{B}_0$ in Section 3.1 include $\sigma$. The formalization retains $\sigma$ in
  `conductivityForm` and `shuntBilinearForm` ([`ShuntSpace.lean`](Papers/arxiv_2411_00482/ShuntSpace.lean)).
- **Surface measure notation in Lemma 1 and Section 2.1**: Lemma 1 (and the localized-potential
  identity following Equation (8) in Section 2.1) writes $\mathrm{d}x$ rather than boundary surface
  measure $\mathrm{d}s$ on $\Gamma_i \subseteq \Gamma$. The formalization integrates with respect
  to `euclideanSurfaceMeasure Ω₁` restricted to $\Gamma_i$
  ([`shuntForwardMap_fderiv_dotProduct`](Papers/arxiv_2411_00482/ForwardProblem.lean#L727)).
- **Subscript in Theorem 2(b)**: Theorem 2(b) defines
  $\lambda := \min_{j,k} \lambda_{\max}(\mathcal{F}'(z_{j,k}) d_k)$ with subscript $d_k$ instead of
  $d_j$. The formalization uses $d_j$ ([`convexStabilityConst`](Papers/arxiv_2411_00482/AbstractCriteria.lean#L613)).
- **Parameter notation in the proof of Lemma 3 (Section 2.2) and summation index in Section 3.4**:
  The proof of Lemma 3 temporarily writes $(n - 1)$ in place of the general constant $C > 0$ (and
  lowercase $c$ in $t := x_j + \frac{a}{2c}$), and Section 3.4 writes
  $\sum_{i=1}^n \gamma_j \mathcal{B}_j$; the formalization proves Lemma 3 for arbitrary $C > 0$
  ([`lemma2`](Papers/arxiv_2411_00482/AbstractCriteria.lean#L395)) and uses consistent summation indices in
  [`discretizedSystemMatrix`](Papers/arxiv_2411_00482/DiscretizedForward.lean#L88).

## Source & Attribution

- **Title**: *On the required number of electrodes for uniqueness and convex reformulation in an inverse coefficient problem*
- **Author(s)**: Andrej Brojatsch, Bastian Harrach
- **Copyright**: Copyright © 2024–2025 Andrej Brojatsch, Bastian Harrach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.00482 (`arXiv:2411.00482v2`); DOI: https://doi.org/10.1088/1361-6420/ae1055 (*Inverse Problems*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: formalizes every mathematical definition, construction, lemma,
  corollary, remark, and theorem in Sections 2 and 3 of `requirednumberofelectrodes.tex`, including
  the variational shunt Sobolev problem on bounded Lipschitz domains, Peetre compact-error
  coercivity, smoothness and Loewner monotonicity/convexity of the continuous and Galerkin
  measurement operators, finite-grid uniqueness and Lipschitz stability criteria, noiseless and
  noisy convex semidefinite reconstructions, Schur-complement linear matrix inequality equivalence,
  and concentric-disc geometric and Galerkin witnesses. Empirical `MATLAB` plots and floating-point
  finite-element benchmark numbers (`Figures 3–4` in Section 2 and `Figures 5–9` and numerical
  descriptions in `Examples 1–2` in Section 3; `Figure 2` is the Section 2 schematic domain diagram)
  are non-theorem numerical illustrations; their underlying concentric-disc geometry,
  equidistant sector/cap partitions, and explicit $D = 2$ Sobolev Galerkin SDP satisfiability on
  $[1, 3]^2$ at $\hat\gamma = (2, 2)$ are formalized in [`Witness.lean`](Papers/arxiv_2411_00482/Witness.lean).

## Module Architecture

| Module | Mathematical Content |
|:--- |:--- |
| [`LoewnerCalculus.lean`](Papers/arxiv_2411_00482/LoewnerCalculus.lean) | Positive orthant `posOrthant`, boxes `box`, basis directions `stdBasis`/`negStdBasis`, grid points `evalPoint`/`testDir`, step bounds `uniqStepBound`/`convexStepBound`, symmetric spectral–Loewner bridge (`symmMaxEigenvalue`, `symm_norm_sub_le_iff_loewner_sandwich`), and first-order Fréchet characterizations (`isLoewnerAntitoneOn_iff_forall_fderiv_nonpos`, `isLoewnerConvexOn_iff_forall_fderiv_le`). |
| [`AbstractCriteria.lean`](Papers/arxiv_2411_00482/AbstractCriteria.lean) | Abstract criteria (`pointwiseStabilityConst`, `lem11_a_pointwise`, `lem11_a_box`, `lem11_b`), parameter-shifting (`lemma2_eval`, `lemma2`), finite-grid transfer (`coro2_single`, `gridMinMaxEig`, `coro2`), step-bound sufficiency (`uniqStepBound_sufficient`, `convexStepBound_sufficient`), abstract uniqueness and Lipschitz stability (`uniqshunt2`, `convex_criterion_uniqshunt2`), converse monotonicity (`converse_monotonicity_estimate`, `converse_monotonicity_on_box`), and noiseless/noisy convex reconstructions (`mainsemidefishunt_a`, `mainsemidefishunt_b`). |
| [`DiscretizedForward.lean`](Papers/arxiv_2411_00482/DiscretizedForward.lean) | Discretized system matrix `discretizedSystemMatrix`, forward map `discretizedForwardMap`, `ContDiffOn ℝ ⊤` and exact `fderiv` (`discretizedForwardMap_fderiv`), Loewner antitonicity and convexity, Schur-complement LMI equivalence (`discretizedForwardMap_le_iff_block_posSemidef`), and discretized inverse theorems (`discretized_uniqshunt`, `discretized_mainsemidefishunt_a`, `discretized_mainsemidefishunt_b`, `discretized_mainsemidefishunt`). |
| [`ShuntSpace.lean`](Papers/arxiv_2411_00482/ShuntSpace.lean) | Domain/electrode/partition predicates (`IsShuntDomain`, `IsElectrodeConfiguration`, `IsSeparatedElectrodes`, `IsFrontierPartition`), closed Hilbert subspace $H^1_\square(\Omega)$ (`shuntSubmodule`), electrode voltage functionals (`electrodeVoltageL`, `currentForcingL`), dual basis under separation (`linearIndependent_electrodeVoltageL_of_isSeparatedElectrodes`), Robin trace `robinTraceL`, bilinear forms (`conductivityForm`, `boundaryRobinForm`, `shuntMeasBilinearForm`, `shuntBilinearForm`), and Peetre compact-error coercivity (`isCoercive_shuntMeasBilinearForm`, `isCoercive_shuntBilinearForm`). |
| [`ForwardProblem.lean`](Papers/arxiv_2411_00482/ForwardProblem.lean) | General $L^\infty_+(\Gamma)$ Lax–Milgram solvability (`shuntMeasSolution`, `existsUnique_shuntMeasSolution`), piecewise-constant forward map `shuntForwardMap`, variational quadratic identity `dotProduct_shuntForwardMap_mulVec`, positive semidefiniteness, exact `PosDef ↔ LinearIndependent` equivalence and `IsSeparatedElectrodes → PosDef`, `ContDiffOn ℝ ⊤`, exact `fderiv` formula (`shuntForwardMap_fderiv_dotProduct`), and Loewner antitonicity and convexity. |
| [`MainTheorems.lean`](Papers/arxiv_2411_00482/MainTheorems.lean) | Continuous-PDE theorems (`shuntForwardMap_localized_potential_identity`, `uniqshunt`, `shuntForwardMap_converse_monotonicity`, `shuntForwardMap_mainsemidefishunt_a`, `shuntForwardMap_mainsemidefishunt_b`, `mainsemidefishunt`) and Section 3.1/3.4 Galerkin FEM discretization bridge (`galerkinStiffnessMatrix`, `galerkinRobinMatrix`, `galerkinLoadMatrix`, `galerkinForwardMap`, `galerkinSystemMatrix_posDef_of_linearIndependent`, `galerkinSolution`, `galerkin_uniqshunt`, `galerkin_mainsemidefishunt_a`, `galerkin_mainsemidefishunt_b`, `galerkin_mainsemidefishunt`). |
| [`Errata.lean`](Papers/arxiv_2411_00482/Errata.lean) | Compiling counterexamples under standard Lean axioms for all four statement discrepancies (`not_convex_step_suffices_literal`, `erratum_literal_stepBound_criterion_noninjective`, `erratum_nonseparated_electrodes_not_posDef`, `erratum_converse_monotonicity_not_global`, `erratum_injectivity_not_global`, `erratum_lem11_pointwise_not_box`). |
| [`Witness.lean`](Papers/arxiv_2411_00482/Witness.lean) | Concentric-disc geometry in `ℝ²` (`isShuntDomain_witness`), general `m ≥ 2` separated cap electrodes (`witnessCapElectrodes`), general `n ≥ 2` angular sectors (`witnessSectorPartition`), joint `ForwardProblem` non-vacuity (`witness_forward_joint_properties`), and explicit `D = 2` Sobolev Galerkin basis jointly satisfying `discretized_*` and `galerkin_*` uniqueness and noiseless/noisy SDP reconstruction on `[1, 3]^2` (`witness_discretized_joint_satisfiability`, `witness_galerkin_joint_satisfiability`). |
| [`../arxiv_2411_00482.lean`](Papers/arxiv_2411_00482/) | Root umbrella module re-exporting all eight submodules. |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2411_00482
lake exe axioms --module Papers.arxiv_2411_00482
```
