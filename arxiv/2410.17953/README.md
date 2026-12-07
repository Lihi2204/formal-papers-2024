# A Concept of Antifragility for Dynamical Systems (`arXiv:2410.17953v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Eduardo D. Sontag's paper *A concept of antifragility for
dynamical systems* (`arXiv:2410.17953v2`).

## Formalization Notes

Compiled source checked: `2024_11_arxiv_v2_fragility_sontag.tex`
(`arXiv:2410.17953v2`).

### Statement and Proof Discrepancies

#### 1. Reversed residual product order in Section 3 (line 683)

* **Source location**: `2024_11_arxiv_v2_fragility_sontag.tex` (`arXiv:2410.17953v2`), Section 3,
  line 683.
* **Note**: Expanding $(P(u_2) + W_2(t))(P(u_1) + W_1(t))$ from line 676 produces the
  matrix residual $P(u_2) W_1(t) + W_2(t) P(u_1) + W_2(t) W_1(t)$, whereas line 683 prints the
  last term with reversed matrix order $W_1(t) W_2(t)$. Because $W_1$ and $W_2$ need not commute,
  the printed identity fails on general irreducible positive linear systems (even at $t = 0$).
* **Lean counterexample**: `Papers.arxiv_2410_17953.erratum_seqResidual_factor_order_ne` in
  [`Sequential.lean`](Papers/arxiv_2410_17953/Sequential.lean) exhibits two $2 \times 2$ irreducible Metzler matrices with
  strictly positive off-diagonal entries for which the expression with $W_1 W_2$ differs from the
  exact residual at $t = 0$.
* **Formalization**: `Papers.arxiv_2410_17953.seqResidual` and `Papers.arxiv_2410_17953.seqState_eq_exp_mul` in
  [`Sequential.lean`](Papers/arxiv_2410_17953/Sequential.lean) use $W_2((1 - \alpha)t) W_1(\alpha t)$, recovering the
  exact factorization $(P(u_2) + W_2)((P(u_1) + W_1)) = P(u_2)P(u_1) + W(t)$. (The asymptotic limit
  $W(t) \to 0$ and Theorem 2 `th:alternation` remain unaffected.)

#### 2. Row-sum vs column-sum net growth formula in Section 4 (line 730)

* **Source location**: `2024_11_arxiv_v2_fragility_sontag.tex` (`arXiv:2410.17953v2`), Section 4,
  lines 723–730.
* **Note**: The displayed compartmental matrix at lines 723–728 places
  $-\sum_{j \neq i} a_{ji} + b_i$ on diagonal entry $(i, i)$, which corresponds to the column-sum
  conservation identity $b_i = a_{ii} + \sum_{j \neq i} a_{ji}$. Line 730 instead defines
  $b_i := a_{ii} + \sum_{j \neq i} a_{ij}$ (summing across row $i$).
* **Lean counterexample**: `Papers.arxiv_2410_17953.erratum_fluxMatrix_rowSum_ne` in
  [`FluxAndDIP.lean`](Papers/arxiv_2410_17953/FluxAndDIP.lean) verifies on $A = \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix}$
  (strictly positive off-diagonal entries) that substituting the row-sum formula into the displayed
  matrix fails to reconstruct $A$.
* **Formalization**: `Papers.arxiv_2410_17953.fluxGrowthRate` and `Papers.arxiv_2410_17953.eq_fluxMatrix` in
  [`FluxAndDIP.lean`](Papers/arxiv_2410_17953/FluxAndDIP.lean) define $b_i = A_{ii} + \sum_{j \neq i} A_{ji}$ and prove
  $A = \mathrm{fluxMatrix}(A, \mathrm{fluxGrowthRate}(A))$ identically.

#### 3. Left vs right eigenvector of $A_0$ in Remark 4 (lines 746–748)

* **Source location**: `2024_11_arxiv_v2_fragility_sontag.tex` (`arXiv:2410.17953v2`), Section 4,
  Remark 4 (`rem:fast`), lines 746–748.
* **Note**: Lines 746–748 state that because every column sum of $A_0$ is zero, $A_0$ has
  eigenvalue $\lambda = 0$ corresponding to the right eigenvector $\mathbf{1} = [1, \dots, 1]^\top$.
  Zero column sums mean $\mathbf{1}^\top A_0 = 0$ (i.e., $\mathbf{1}$ is a *left* eigenvector,
  $A_0^\top \mathbf{1} = 0$), not a right eigenvector when row sums are nonzero.
* **Lean counterexample**: `Papers.arxiv_2410_17953.erratum_zeroGrowth_right_eigenvector_ne` in
  [`FluxAndDIP.lean`](Papers/arxiv_2410_17953/FluxAndDIP.lean) verifies on the irreducible conservative matrix
  $A_0 = \begin{pmatrix} -1 & 2 \\ 1 & -2 \end{pmatrix}$ (zero column sums and strictly positive
  off-diagonal entries) that $A_0 \mathbf{1} \neq 0$.
* **Formalization**: `Papers.arxiv_2410_17953.zeroGrowthMatrix_transpose_mulVec_ones` and
  `Papers.arxiv_2410_17953.zeroGrowthMatrix_frobeniusEig_eq_zero` in [`FluxAndDIP.lean`](Papers/arxiv_2410_17953/FluxAndDIP.lean)
  prove $A_0^\top \mathbf{1} = 0$ and use `IsIrreducibleMetzler.frobeniusEig_transpose` to deduce
  $\lambda_F(A_0) = 0$ and $\mathrm{Re}(\mu) < 0$ for every $\mu \in \sigma_{\mathbb{C}}(A_0) \setminus \{0\}$.

#### 4. Sign of $\sqrt{T^2 - 4D}$ in the largest eigenvalue formula (Section 4.2, line 874)

* **Source location**: `2024_11_arxiv_v2_fragility_sontag.tex` (`arXiv:2410.17953v2`), Section 4.2,
  proof of Theorem 3 (`theo:equal-DIP`), line 874.
* **Note**: Line 874 writes $\lambda(a, b, k, u) = \frac{1}{2}(T - \sqrt{T^2 - 4D})$ for
  the largest eigenvalue of $A(u)$, immediately equating it to $\frac{1}{2}(-x + \sqrt{x^2 - px + q})$.
  Because $\sqrt{T^2 - 4D} > 0$, $\frac{1}{2}(T - \sqrt{T^2 - 4D})$ is the *smaller* eigenvalue,
  whereas the larger (Frobenius) eigenvalue equals $\frac{1}{2}(T + \sqrt{T^2 - 4D})$.
* **Lean counterexample**: `Papers.arxiv_2410_17953.erratum_twoDim_sub_sqrt_ne` in
  [`FluxAndDIP.lean`](Papers/arxiv_2410_17953/FluxAndDIP.lean) verifies on `twoDimMatrix 1 0 0 1 1` ($a = k = u = 1 > 0$,
  $b = d = 0$) that $\lambda_F = 0 \neq -2 = \frac{1}{2}(T - \sqrt{T^2 - 4D})$.
* **Formalization**: `Papers.arxiv_2410_17953.twoDimMatrix_frobeniusEig` in
  [`FluxAndDIP.lean`](Papers/arxiv_2410_17953/FluxAndDIP.lean) proves
  $\lambda_F(A(u)) = \frac{1}{2}(T + \sqrt{T^2 - 4D})$ for all $a, k, u > 0$ and $b, d \in \mathbb{R}$,
  matching $\frac{1}{2}(-x + \sqrt{x^2 - px + q})$ and yielding Theorem 3 (`theo:equal-DIP`).

### Minor Notational Notes

The following typographical slips in `arXiv:2410.17953v2` do not affect mathematical validity and
are handled silently by the formalization:

* Line 796 defines $k = k_{\mathrm{off}} / k_{\mathrm{on}}^*$, while line 832 prints
  $k = k_{\mathrm{on}}^* / k_{\mathrm{on}}$ in prose.
* Lines 834–835 and Theorem 3 (`theo:equal-DIP`, line 839) write $c$ in place of $b$ in
  $\rho(a, c, k, u)$ and when holding $c, d, k$ constant; the formalization uses the parameters
  `b d k u` matching `eq:2d` and `eq:dip`.
* Line 843 states the limit `eq:lhopital` for positive $p, q$, whereas line 860 sets
  $p = -4(bk + du)/(k + u)$ (which is negative whenever $bk + du > 0$). The formalization proves
  `Papers.arxiv_2410_17953.tendsto_neg_add_sqrt_quad_atTop` for all $p, q \in \mathbb{R}$. Line 906 also
  prints $x + p/2$ in the denominator after differentiating $-x - \sqrt{x^2 - px + q}$, whereas
  lines 902 and 908 write $x - p/2$.

## Source & Attribution

* **Title**: *A concept of antifragility for dynamical systems*
* **Author**: Eduardo D. Sontag (Northeastern University)
* **Copyright**: Copyright © 2024 Eduardo D. Sontag (retained by the author under CC BY 4.0)
* **Source**: [https://arxiv.org/abs/2410.17953](https://arxiv.org/abs/2410.17953) (formalized
  version: `arXiv:2410.17953v2`, `2024_11_arxiv_v2_fragility_sontag.tex`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see
  Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules in
  `Papers/arxiv_2410_17953/`, the umbrella module `Papers/arxiv_2410_17953.lean`, and the companion
  `README.md` files are an AI-generated formalization adapted and translated from
  the source preprint above. No endorsement by or affiliation with the original author or copyright
  holder is implied.

## Scope

Every formalizable definition, equation, remark, and main theorem (Theorems 1–3) in the compiled
manuscript (`arXiv:2410.17953v2`) is formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), using genuine finite-dimensional real matrix,
exponential semigroup, spectral, and calculus types from Mathlib and
`PaperLib.LinearAlgebra.Matrix.MetzlerPerron`:

* **Theorem 1 (`theo:linear-positive`)**: Proven in full generality for arbitrary finite nonempty
  dimension `n`, irreducible Metzler matrix `A u`, strictly positive initial state `x₀`, and
  strictly positive readout `c`.
* **Theorem 2 (`th:alternation`)**: Proven in full generality for `0 < α < 1`, irreducible Metzler
  matrices `A u₁, A u₂`, and strictly positive `x₀, c`, together with operational `logRate`
  convexity/concavity characterizations (`isAntifragileReward_iff_posLinear_logRate_le_seqOutput`)
  and eventual time-domain superiority (`eventually_uniform_lt_seqOutput`).
* **Theorem 3 (`theo:equal-DIP`)**: Proven via exact closed-form Frobenius eigenvalue and the
  conjugate limit `eq:lhopital` (generalized to all `p, q ∈ ℝ`), yielding convergence of both
  `(twoDimMatrix a b d k u).frobeniusEig` and the output logarithmic rate to `dipRate b d k u` as
  `a → +∞`.
* **Remark 4 (`rem:fast`) boundary**: The paper's qualitative general-`n` perturbation commentary
  (`lines 755–763`, invoking continuous dependence of eigenvalues on matrix entries for $A = A_0 + B$
  as off-diagonal fluxes grow) is formalized at its exact conservative zero-growth core for general
  `n` (`zeroGrowthMatrix_transpose_mulVec_ones`, `zeroGrowthMatrix_frobeniusEig_eq_zero`,
  `zeroGrowthMatrix_re_lt_zero`) and proved quantitatively via spectral-gap divergence
  (`tendsto_twoDim_spectralGap_atTop`) in the two-dimensional model of Sections 4.1–4.2.

## Section-to-Module Mapping

All Lean declarations in `Papers/arxiv_2410_17953/` reside in `namespace Papers.arxiv_2410_17953`:

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1.1 (`eq:convex`) | [`Basic.lean`](Papers/arxiv_2410_17953/Basic.lean) | `avgRate`, `pulsedPop`, `uniformPop`, `uniformPop_le_pulsedPop_iff`, `uniformPop_le_pulsedPop_of_convex`, `exists_fin_two_exp_mul_ne_exp_add` |
| Section 1.2 (`eq:nonlinear`, `def:rate`, `rem:lyap_exponents`) | [`Basic.lean`](Papers/arxiv_2410_17953/Basic.lean) | `IsParamODESolution`, `logRate`, `logRate_one_dim_linear`, `incrementalLogRate`, `incrementalLogRate_one_dim_linear` |
| Section 1.3 (`def:antifragility`, `rem:stochastic`) | [`Basic.lean`](Papers/arxiv_2410_17953/Basic.lean) | `IsAntifragileReward`, `IsAntifragileCost`, `IsAntifragileReward.midpoint_le`, `IsAntifragileCost.le_midpoint` |
| Section 2 (`eq:positive`, `eq:gensolpos`, `eq:output`, `theo:linear-positive`) | [`PositiveLinear.lean`](Papers/arxiv_2410_17953/PositiveLinear.lean) | `posLinearState`, `posLinearOutput`, `posLinearState_isParamODESolution`, `posLinearState_eq_gensolpos`, `posLinearOutput_eq_output`, `positiveLinear_logRate_eq_frobeniusEig`, `positiveLinear_logRate_independent` |
| Section 3 (`th:alternation`, lines 708–715) | [`Sequential.lean`](Papers/arxiv_2410_17953/Sequential.lean) | `seqState`, `seqOutput`, `seqState_eq_exp_mul`, `seqOutput_logRate_eq`, `isAntifragileReward_iff_posLinear_logRate_le_seqOutput`, `eventually_uniform_lt_seqOutput` |
| Section 4 (`rem:fast`, `eq:2dgeneral`, `eq:2d`, `eq:dip`, `theo:equal-DIP`, `eq:lhopital`) | [`FluxAndDIP.lean`](Papers/arxiv_2410_17953/FluxAndDIP.lean) | `fluxMatrix`, `eq_fluxMatrix`, `zeroGrowthMatrix_re_lt_zero`, `tendsto_twoDim_spectralGap_atTop`, `twoDimMatrix_frobeniusEig`, `dipRate`, `tendsto_twoDimMatrix_logRate_dipRate`, `isAntifragileReward_dipRate`, `twoDim_intended_domain_witness` |

## Intended-Domain Non-Vacuity

`Papers.arxiv_2410_17953.twoDim_intended_domain_witness` in [`FluxAndDIP.lean`](Papers/arxiv_2410_17953/FluxAndDIP.lean)
instantiates
the non-diagonal two-compartment drug model `twoDimMatrix a 1 (-1) 1` with `u₁ = 1`, `u₂ = 3`,
`α = 1 / 2`, `c = ![1, 1]`, and `x₀ = ![1, 1]`, verifying simultaneously that:

* `A u₁`, `A u₂`, and `A uMid` are irreducible Metzler (`IsIrreducibleMetzler`),
* `posLinearState` is a positive-orthant `IsParamODESolution`,
* Theorems 1 and 2 compute the exact logarithmic rates at `a = 1`,
* `dipRate 1 (-1) 1` is convex (`IsAntifragileReward`) with strict midpoint inequality, and
* for all sufficiently large `a`, the finite-`a` Frobenius eigenvalues satisfy strict convexity and
  `posLinearOutput Aa c uMid x₀ t < seqOutput Aa c u₁ u₂ α x₀ t` eventually as `t → +∞`.
