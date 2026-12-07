# Formalization of `arXiv:2403.14512v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Unconditional, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Sections 2–4
of:

> Le Van Hien, *Some Results on the Strict Fréchet Differentiability of the Metric Projection
> Operator in Hilbert Spaces*, `arXiv:2403.14512v1` (`main.tex`).

## Formalization Notes

The notes below record the mathematical discrepancies identified in Le Van Hien, *Some Results on the
Strict Fréchet Differentiability of the Metric Projection Operator in Hilbert Spaces*,
`arXiv:2403.14512v1` (`main.tex`), together with compiling Lean
counterexamples (in `Papers/arxiv_2403_14512/Errata.lean`, namespace `Papers.arxiv_2403_14512`) and
sharp amended theorems.

---

### 1. Section 3 (`main.tex:311`): Intermediate Bound for the Orthogonal Complement Operator

1. **Source location**: `main.tex` (`arXiv:2403.14512v1`),
   Section 3, line 311 (third displayed property of `o(x, ·)`).
2. **Note**: The source writes
   $$\|o(x, h)\| \le \|h\| + \frac{|\langle x, h \rangle|}{\|x\|^2}\|x\| \le \|h\|\left(1 + \frac{1}{\|x\|}\right).$$
   The outer inequality $\|o(x, h)\| \le \|h\|(1 + 1/\|x\|)$ is true (indeed $\|o(x, h)\| \le \|h\|$
   since $o(x, \cdot)$ is an orthogonal projection), and the first inequality follows by the triangle
   inequality. However, the second inequality comparing the intermediate expression $\|h\| +
   \frac{|\langle x, h \rangle|}{\|x\|^2}\|x\|$ to $\|h\|(1 + 1/\|x\|)$ simplifies at $h = x \ne 0$
   to $2\|x\| \le \|x\| + 1$, which fails whenever $\|x\| > 1$ (by Cauchy–Schwarz the factor
   multiplying $\|h\|$ in the middle term is $1$, not $1/\|x\|$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2403_14512/Errata.lean`):
   - `Papers.arxiv_2403_14512.erratum1_intermediate_bound_false_of_one_lt_norm`: for any real inner
     product space `H` and any `x : H` with `1 < ‖x‖`,
     `¬ (‖x‖ + (|⟪x, x⟫| / ‖x‖ ^ 2) * ‖x‖ ≤ ‖x‖ * (1 + 1 / ‖x‖))`.
   - `Papers.arxiv_2403_14512.erratum1_intermediate_bound_counterexample_real`: concrete witness on
     `H = ℝ` at `x = 2` (`4 > 3`).
4. **Sharp amended theorems** (`Papers/arxiv_2403_14512/BallProjection.lean`):
   - `Papers.arxiv_2403_14512.norm_orthProjCompCLM_le`: sharp nonexpansiveness bound
     `‖orthProjCompCLM x h‖ ≤ ‖h‖`.
   - `Papers.arxiv_2403_14512.norm_orthProjCompCLM_le_mul`: the outer bound
     `‖orthProjCompCLM x h‖ ≤ ‖h‖ * (1 + 1 / ‖x‖)` proved directly from
     `norm_orthProjCompCLM_le`.

---

### 2. Theorem 3.4(iii)(a) (`main.tex:486`): Second Directional-Derivative Branch for `B(c, r)`

1. **Source location**: `main.tex` (`arXiv:2403.14512v1`),
   Section 3, Theorem 3.4(iii)(a), line 486.
2. **Note**: For $\bar{x} \in \mathrm{bd}\,B(c, r)$, the second branch of
   $P'_{\B(c, r)}(\bar{x})(w)$ is printed as `0 if w = \ox` instead of `0 if w = \ox - c`. When
   $c \ne 0$, the outward normal direction at $\bar{x}$ is $\bar{x} - c$, whereas $w = \bar{x}$
   need not point along $\bar{x} - c$: if $\langle \bar{x} - c, \bar{x} \rangle < 0$ then
   $\bar{x} \in \bar{x}^\downarrow_{(c, r)}$ and $P'_C(\bar{x})(\bar{x}) = \bar{x} \ne 0$; even when
   $\langle \bar{x} - c, \bar{x} \rangle \ge 0$, $P'_C(\bar{x})(\bar{x}) = \bar{x} -
   \frac{\langle \bar{x} - c, \bar{x} \rangle}{r^2}(\bar{x} - c)$ is nonzero whenever $\bar{x}$
   and $\bar{x} - c$ are linearly independent.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2403_14512/Errata.lean`):
   - `Papers.arxiv_2403_14512.erratum2_not_hasDirDerivAt_zero_of_inner_lt`: general counterexample on
     any real Hilbert space `H` whenever `⟪x₀ - c, x₀⟫ < 0`.
   - `Papers.arxiv_2403_14512.erratum2_not_hasDirDerivAt_zero_of_noncollinear`: general counterexample
     when `0 ≤ ⟪x₀ - c, x₀⟫` and `x₀` is not a scalar multiple of `x₀ - c`.
   - `Papers.arxiv_2403_14512.erratum2_closedBall_real_counterexample`: 1D witness on `H = ℝ` with
     `c = 2`, `r = 1`, `x₀ = 1` (`P_{[1, 3]}'(1)(1) = 1 ≠ 0`).
   - `Papers.arxiv_2403_14512.erratum2_closedBall_euclidean2_counterexample`: 2D witness on
     `EuclideanSpace ℝ (Fin 2)` with `c = (1, 0)`, `r = 1`, `x₀ = (1, 1)` (`⟪x₀ - c, x₀⟫ = 1 > 0`
     and `P_{B(c, 1)}'(x₀)(x₀) = (1, 0) ≠ 0`).
4. **Sharp amended theorem** (`Papers/arxiv_2403_14512/BallProjection.lean`):
   - `Papers.arxiv_2403_14512.hasDirDerivAt_metricProj_closedBall_sub_center`:
     `HasDirDerivAt (Optimization.metricProj (closedBall c r)) 0 x₀ (x₀ - c)` for
     `x₀ ∈ frontier (closedBall c r)` (`r > 0`).

---

### 3. Proposition 4.1(iv) (`main.tex:581, 584`): Domain and Second-Branch Condition on `bd K`

1. **Source location**: `main.tex` (`arXiv:2403.14512v1`),
   Section 4, Proposition 4.1(iv), lines 581 and 584.
2. **Note**: Line 581 states Gâteaux directional differentiability only at
   $z \in \mathrm{bd}\,\mathcal{K}$ (omitting $-\mathrm{bd}\,\mathcal{K}$), and line 584 repeats
   the branch condition `if z ∈ bd K \ {0}` (identical to line 583) instead of
   `if z ∈ -bd K \ {0}` (as correctly printed in Theorem 4.2(iv)(a), line 608).
   On $z \in \mathrm{bd}\,\mathcal{K} \setminus \{0\}$, the second-branch formula
   $2(c_2(z)^T h)_+ c_2(z)$ disagrees with the true directional derivative
   $h - 2(c_1(z)^T h)_- c_1(z)$ (for instance, at $h = -z$ the true derivative is $-z \ne 0$
   while the second-branch formula gives $0$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2403_14512/Errata.lean`):
   - `Papers.arxiv_2403_14512.erratum3_soc_second_branch_ne_true_dirDeriv`: for every `m ≥ 2` and
     every `z ∈ frontier K \ {0}`, the two branch formulas differ at `h = -z`.
   - `Papers.arxiv_2403_14512.erratum3_soc_second_branch_counterexample_r3`: concrete `ℝ³` witness at
     `z = (1, 1, 0)` and `h = -z`.
4. **Sharp amended theorems** (`Papers/arxiv_2403_14512/SecondOrderConeProjection.lean`):
   - `Papers.arxiv_2403_14512.hasDirDerivAt_metricProj_secondOrderConeEuc_frontier` (`z ∈ bd K \ {0}`),
     `Papers.arxiv_2403_14512.hasDirDerivAt_metricProj_secondOrderConeEuc_neg_frontier`
     (`z ∈ -bd K \ {0}`), `Papers.arxiv_2403_14512.hasDirDerivAt_metricProj_secondOrderConeEuc_zero`
     (`z = 0`), and `Papers.arxiv_2403_14512.dirDifferentiableOn_metricProj_secondOrderConeEuc_bdUnion`
     (on `-bd K ∪ bd K`).

---

### 4. Example 4.3(iii) (`main.tex:731`): `(3, 3)` Entry of the `ℝ³` Jacobian Matrix

1. **Source location**: `main.tex` (`arXiv:2403.14512v1`),
   Section 4, Example 4.3(iii), line 731.
2. **Note**: In the `3 × 3` Jacobian matrix for `z = (z₁, z₂, z₃) ∈ ℝ³` with
   `|z₁| < √(z₂² + z₃²)`, the `(3, 3)` numerator entry is printed as
   `√((z₂² + z₃²)³) + z₁² z₂²` instead of `√((z₂² + z₃²)³) + z₁ z₂²` (matching the `(2, 2)` entry
   `√((z₂² + z₃²)³) + z₁ z₃²` and the general matrix formula in Theorem 4.2(iii)).
   Whenever `z₁ ∉ {0, 1}` and `z₂ ≠ 0`, the printed matrix disagrees with `∇ P_K(z)`.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2403_14512/Errata.lean`):
   - `Papers.arxiv_2403_14512.erratum4_printed_jacobian_ne_fderiv`: general discrepancy whenever
     `|z₀| < √(z₁² + z₂²)`, `z₀ ≠ 0`, `z₀ ≠ 1`, and `z₁ ≠ 0`.
   - `Papers.arxiv_2403_14512.erratum4_printed_jacobian_counterexample_r3`: concrete `ℝ³` witness at
     `z = (-1, 2, 0)` and `h = (0, 0, 1)`, where `fderiv ℝ P_K z h` has third coordinate `1/4`
     while the literal printed matrix yields `3/4`.
4. **Sharp amended theorem** (`Papers/arxiv_2403_14512/SecondOrderConeProjection.lean`):
   - `Papers.arxiv_2403_14512.example43JacobianNumer` and
     `Papers.arxiv_2403_14512.example43_secondOrderCone_three`, using `z₁ z₂²` (`z 0 * z 1 ^ 2`) in the
     zero-indexed `(2, 2)` entry.

## Source & Attribution

- **Title**: *Some Results on the Strict Fréchet Differentiability of the Metric Projection
  Operator in Hilbert Spaces*
- **Author**: Le Van Hien
- **Source**: https://arxiv.org/abs/2403.14512 (`arXiv:2403.14512v1`)
- **Copyright**: Copyright © 2024 Le Van Hien (retained under the license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties (see Section 5 of CC BY 4.0).
- **Modifications & Non-Endorsement**: These Lean 4 modules, and `README.md` are an
  AI-generated formalization adapted from the source preprint; no endorsement by the original author
  is implied.

## Scope

Formalizes all mathematical definitions, remarks, propositions, lemmas, theorems, and examples in
Sections 2–4 of `main.tex` (`arXiv:2403.14512v1`). Section 1 (background survey) and Section 5
(concluding narrative) contain no formal theorems. (Note: the informal summary in Section 1, line
185, writes strict inequality `|z₁| > ‖z₂‖` when referring to `K`, whereas Section 4, line 552,
defines the closed cone `K = {(z₁, z₂): z₁ ≥ ‖z₂‖}`; the formalization uses the closed cone
definition from Section 4.)

## Architecture & Section-to-Module Map

- **Umbrella**: `Papers/arxiv_2403_14512.lean` (`Papers.arxiv_2403_14512`).
- **Section 2 & Lemma 3.1 (`Papers/arxiv_2403_14512/Preliminaries.lean`, namespace
  `Papers.arxiv_2403_14512`)**:
  - Definition 2.1 (`IsLipschitzOn`, `isLipschitzOn_iff_exists_lipschitzOnWith`), Definition 2.2
    (`HasDirDerivAt`, `DirDifferentiableAt`, `DirDifferentiableAtPoint`, `DirDifferentiableOn`,
    `dirDeriv`), Definition 2.3 (`StrictDifferentiableAt`, `StrictDifferentiableOn`,
    `ContinuouslyDiffAt`, `ContinuouslyDiffOn`, `hasStrictFDerivAt_iff_tendsto_quotient`).
  - Remark 2.4(i) (`StrictDifferentiableAt.differentiableAt`, `HasFDerivAt.hasDirDerivAt`,
    `DifferentiableAt.dirDifferentiableAtPoint`, `DifferentiableAt.dirDeriv_eq_fderiv`),
    Proposition 2.5 (`differentiableAt_linearComb`, `fderiv_linearComb`,
    `hasStrictFDerivAt_linearComb`, `strictDifferentiableAt_linearComb`,
    `continuouslyDiffAt_linearComb`), Proposition 2.6 (`fderiv_comp_of_differentiableAt`,
    `strictDifferentiableAt_comp`, `continuouslyDiffAt_comp`), and Lemma 3.1
    (`hasStrictFDerivAt_of_lipschitzOn_fderiv`, `strictDifferentiableAt_of_lipschitzOn_fderiv`).
- **Section 3 & Remark 2.4(ii) (`Papers/arxiv_2403_14512/BallProjection.lean`, namespace
  `Papers.arxiv_2403_14512`)**:
  - Metric projection onto `Metric.closedBall c r` (`metricProj_closedBall`), boundary directional
    cones (`upwardCone`, `downwardCone`, `mem_upwardCone_iff_inner`, `mem_downwardCone_iff_inner`),
    and orthogonal decomposition operators (`radialCoeffCLM`, `orthProjCompCLM`).
  - Proposition 3.2 on `closedBall 0 r`, Lemma 3.3 (`metricProj_closedBall_eq_add_sub`), Theorem
    3.4 on `closedBall c r` (with repaired center-shifted branch
    `hasDirDerivAt_metricProj_closedBall_sub_center`), Remark 2.4(ii) boundary witnesses
    (`remark24_ii_ball_projection_counterexample`, `remark24_ii_witness_real`), Example 3.5
    (`example35_closedBall_real`), and Example 3.6 (`example36_closedBall_euclidean2`).
- **Section 4 & Remark 2.4(ii) (`Papers/arxiv_2403_14512/SecondOrderConeProjection.lean`,
  namespace `Papers.arxiv_2403_14512`)**:
  - `m`-dimensional Lorentz second-order cone `secondOrderConeEuc m hm` in
    `EuclideanSpace ℝ (Fin m)` (`m ≥ 2`), isometric splitting `socSplit`, Jordan eigenvalues
    `socLambda₁`/`socLambda₂`, spectral vectors `socSpecVec₁`/`socSpecVec₂`, spectral projection
    `metricProj_secondOrderConeEuc_spectral`, and exterior Jacobian `socDerivMatrix`/`socDerivCLM`.
  - Proposition 4.1 (Fréchet differentiability on `interior K`, `interior (-K)`, `(-K ∪ K)ᶜ`, and
    repaired Gâteaux directional differentiability on `-bd K ∪ bd K`), Theorem 4.2 (strict Fréchet
    differentiability off `-bd K ∪ bd K`, three-branch directional differentiability on
    `-bd K ∪ bd K`, and failure of Fréchet differentiability everywhere on `-bd K ∪ bd K`),
    Remark 2.4(ii) (`remark24_ii_soc_counterexample`), and repaired Example 4.3
    (`example43_secondOrderCone_three`).
- **Source Discrepancies (`Papers/arxiv_2403_14512/Errata.lean`, namespace
  `Papers.arxiv_2403_14512`)**:
  - Compiling Lean counterexamples for all four verified source discrepancies (see
    `## Formalization Notes`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2403_14512'
```
