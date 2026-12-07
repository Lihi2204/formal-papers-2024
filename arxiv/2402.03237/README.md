# Declipping and the Recovery of Vectors from Saturated Measurements (`arXiv:2402.03237v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Declipping and the recovery of vectors from saturated measurements*
- **Author(s)**: Wedad Alharbi, Daniel Freeman, Dorsa Ghoreishi, Brody Johnson, N. Lovasoa Randrianarivony
- **Copyright**: Copyright © 2025 Wedad Alharbi, Daniel Freeman, Dorsa Ghoreishi, Brody Johnson, N. Lovasoa Randrianarivony (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03237 (`arXiv:2402.03237v1`); DOI: https://doi.org/10.1007/s00041-025-10194-3; *Journal of Fourier Analysis and Applications* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2402.03237v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical definitions, propositions, theorems, and corollaries of `arXiv:2402.03237v1` are
formalized in Lean 4 inside `namespace Papers.arxiv_2402_03237` and proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
external megatheorems. Open research questions posed in the paper (Problems 3.1, 3.2, 3.4, and 4.2)
and Monte Carlo MATLAB plots in Section 6 are contextual rather than theorem statements; the
mathematical error-reduction metric (`10 log₁₀ (‖y_k - x‖ / ‖ỹ_k - x‖)²`) and `β_k = 0` reduction in
Section 6 are formalized in `OvershootAndBenchmarks.lean`. Four minor statement discrepancies in
`arXiv:2402.03237v1` (repaired alongside compiling counterexamples) are recorded in
[Formalization Notes](#formalization-notes).

Reusable paper-independent theory is factored into three `PaperLib` leaf modules under standard
Lean axioms:

- `PaperLib.LinearAlgebra.Projectivization.AngularMetric`: open-ball packings, $L$-fold
  multi-packings, the metric midpoint property, and the projective angular (Fubini–Study geodesic)
  metric on `ℙ 𝕜 E`.
- `PaperLib.Analysis.EquiangularTightFrame.WelchBound`: mutual coherence, the Welch (1974) lower
  bound, the Strohmer–Heath (2003) equality characterization for equiangular tight frames, the
  regular simplex ETF of `n + 1` unit vectors in `ℝⁿ`, and an icosahedral non-tight equiangular
  full-spark frame in `ℝ³`.
- `PaperLib.Analysis.InnerProductSpace.FrameAlgorithm`: the Duffin–Schaeffer linear frame
  algorithm, optimal contraction rates, optimal Hilbert-space frame bounds, weighted-subfamily
  bound monotonicity, and quadratic frame perturbations.

## Module Structure

| Module | Source Section | Main Formalized Results |
| :--- | :--- | :--- |
| `Papers.arxiv_2402_03237.Defs` | Sections 1–2 | `saturate`, `saturateLp`, `IsFrame`, `unsatSet`, `strictUnsatSet`, `saturatedMeasurement`, `DoesSaturationRecovery`, `DoesStableSaturationRecovery`, `criticalSaturationLevel` |
| `Papers.arxiv_2402_03237.SaturationCharacterization` | Section 2 | Theorem 2.1 (`doesSaturationRecovery_closedBall_tfae`), positivity of `λ_c`, orthonormal-basis `λ_c = 1`, Theorem 2.2 (attainment at `λ_c`, strict unsaturated subframes above `λ_c`, boundary witness on the unit sphere, and $3^{|J|}$ finiteness bound) |
| `Papers.arxiv_2402_03237.ProjectiveMultiPacking` | Section 3 | `IsFullSparkFrame`, Proposition 3.3 (`doesSaturationRecovery_iff_isMultiPacking`), Eq. (3.2) minimax attainment (`isGreatest_criticalSaturationLevel_fullSpark`), Corollary 3.5, regular simplex ETF critical value, and Corollary 3.6 (Eq. (3.3)) |
| `Papers.arxiv_2402_03237.StabilityAndPerturbation` | Section 4 | Theorem 4.1 (`exists_doesStableSaturationRecovery_of_gt_criticalSaturationLevel`), frame perturbation stability for `λ > λ_c` and radial instability at `λ_c`, Theorem 4.3 (`exists_isOpen_doesStableSaturationRecovery_tfae`) |
| `Papers.arxiv_2402_03237.SaturatedFrameAlgorithm` | Section 5 | Theorem 5.1, `saturatedFrameAlgSeq` (Eq. (5.2)), `β = 0` unsaturated linear reduction, Theorem 5.2, first-step Parseval bound `‖y₁‖ ≤ ‖x‖`, Theorem 5.3 |
| `Papers.arxiv_2402_03237.OvershootAndBenchmarks` | Sections 5–6 | Proposition 5.4 overshoot analysis and literal-boundary refutation, decibel `errorReductionDB` API and benchmarks, and non-degenerate 2D/3D Euclidean witnesses |

## Formalization Notes

All notes below refer to the compiled LaTeX source `AFGJR_saturation_recovery.tex` of
`arXiv:2402.03237v1`. Each discrepancy is accompanied by a compiling Lean 4 counterexample on
genuine inner-product / projective carriers inside `namespace Papers.arxiv_2402_03237` under
standard Lean axioms.

### 1. Inequality Direction in the Definition of $L$-fold Multi-Packing (Section 3, line 289)

- **Source text (`arXiv:2402.03237v1`, `AFGJR_saturation_recovery.tex:289`)**: Defines a family of
  open balls $(B^o_\varepsilon(x_j))_{j=1}^m$ in a metric space $(X, d)$ to be an *$L$-fold multi
  packing* if for every $x \in X$, $d(x, x_j) > \varepsilon$ holds for at most $L$ indices
  $j \in \{1, \dots, m\}$, and immediately notes that $(B^o_\varepsilon(x_j))_{j=1}^m$ is a packing
  if and only if it is a $1$-fold multi-packing.
- **Note & repair**: The inequality $d(x, x_j) > \varepsilon$ on line 289 is a typographical
  reversal of $d(x, x_j) < \varepsilon$ (counting how many open balls $B^o_\varepsilon(x_j)$ contain
  $x$), which is the direction used in the proof of Proposition 3.3 (line 318:
  *"$d([x], [x_j]) < \varepsilon$ for at most $m - n$ values of $j$"*). Under $d(x, x_j) <
  \varepsilon$, $1$-fold multi-packings coincide with pairwise-disjoint open-ball packings
  (`Metric.isMultiPacking_one_iff_isBallPacking`); under $d(x, x_j) > \varepsilon$, the three
  equiangular lines in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^2)$ at radius $\varepsilon = \pi / 6$
  form a disjoint open-ball packing while $d(p_0, p_j) > \pi / 6$ holds for $2 > 1$ indices
  (`mercedesLine_isBallPacking_and_gt_count_gt_one` in `ProjectiveMultiPacking.lean`).

### 2. Tightness in the Equality Characterization of Corollary 3.5 (line 345)

- **Source text (`arXiv:2402.03237v1`, `AFGJR_saturation_recovery.tex:345` & `239`)**: States for a
  full-spark unit-vector family $(x_j)_{j=1}^{n+1} \subseteq S_{\mathbb{R}^n}$ that equality in
  $\lambda_c \ge 2^{-1/2}(1 + 1/n)^{1/2}$ holds *"if and only if $(x_j)_{j=1}^{n+1}$ is an
  equiangular frame"*.
- **Note & repair**: As written in the proof on line 353 citing Strohmer and Heath (`[SH03]`),
  equality in the Welch bound $\alpha \ge 1/n$ holds if and only if $(x_j)_{j=1}^{n+1}$ is an
  *equiangular tight frame* (`criticalSaturationLevel_eq_sqrt_one_add_inv_finrank_iff` in
  `ProjectiveMultiPacking.lean`). In $\mathbb{R}^3$ ($n = 3$, $n + 1 = 4$), four icosahedral unit
  vectors (`FiniteFrame.icosahedralEquiangularFrame`) form a full-spark equiangular frame of unit
  vectors with constant off-diagonal inner-product magnitude $1 / \sqrt{5} > 1 / 3$ that is not
  tight, yielding $\lambda_c = \sqrt{(1 + 1/\sqrt{5}) / 2} > \sqrt{(1 + 1/3) / 2}$
  (`icosahedralEquiangularFrame_criticalSaturationLevel_gt` in `ProjectiveMultiPacking.lean`).

### 3. Step-Size Range in Theorem 5.1 (line 480) and Optimal Lower Frame Bound in Theorem 5.2 (line 524)

- **Theorem 5.1 (`arXiv:2402.03237v1`, `AFGJR_saturation_recovery.tex:480`)**: Line 480 writes
  $0 < \alpha < B / 2$ for the step-size parameter of the linear frame algorithm, whereas line 476
  states $0 < \alpha < 2 / B$. With $0 < \alpha < B / 2$, a $6$-tight frame in $\mathbb{R}^2$ at
  $\alpha = 1 / 2 \in (0, B / 2)$ has $1 - \alpha B = -2$ and diverges for nonzero targets
  (`exists_euclidean_fin2_not_tendsto_linearFrameAlgSeq_lt_half_upperBound` in
  `OvershootAndBenchmarks.lean`, alongside `exists_not_tendsto_linearFrameAlgSeq_lt_half_upperBound`
  in `SaturatedFrameAlgorithm.lean`). Convergence `tendsto_linearFrameAlgSeq` is formalized under
  $0 < \alpha < 2 / B$, while the one-step and geometric bounds with $C_\alpha = \max\{\lvert 1 -
  \alpha A\rvert, \lvert 1 - \alpha B\rvert\}$ hold for all $\alpha \in \mathbb{R}$.
- **Theorem 5.2 (`arXiv:2402.03237v1`, `AFGJR_saturation_recovery.tex:524`)**: Line 524 assumes
  arbitrary frame bounds $A \le B$ for $(x_j)_{j \in J}$, whereas line 537 of the proof uses
  $A'' \le A$ (matching Section 6, line 626, where $A$ and $B$ are the optimal frame bounds of the
  full frame). If $A$ is chosen strictly smaller than the optimal lower frame bound of
  $(x_j)_{j \in J}$, step size $\alpha = \beta = 2 / (A + B)$ can overshoot on the saturated-active
  coordinates and satisfy $\|x - y_1\| > C_{2/(A+B)} \|x - y_0\|$ even when the optimal lower frame
  bound on $J_\lambda(x) \cup J_S$ strictly exceeds that on $J_\lambda(x)$
  (`exists_euclidean_fin2_nonoptimal_bounds_saturatedFrameAlg_worse` in `OvershootAndBenchmarks.lean`
  and `exists_nonoptimal_bounds_saturatedFrameAlg_worse` in `SaturatedFrameAlgorithm.lean`).
  Theorem 5.2 is formalized with $A$ equal to the optimal lower frame bound of $(x_j)_{j \in J}$
  (`exists_pos_norm_sub_saturatedFrameAlgSeq_succ_le` and
  `exists_pos_norm_sub_saturatedFrameAlgSeq_succ_le_of_isFrame`).

### 4. Boundary Equality $\langle x, x_2 \rangle = \lambda$ in Proposition 5.4 (line 598)

- **Source text (`arXiv:2402.03237v1`, `AFGJR_saturation_recovery.tex:594-603`)**: Assumes for a
  Parseval frame $(x_j)_{j=1}^N$, target $x \in H$, and $\lambda > 0$ that (a) $\langle x, x_1
  \rangle > \lambda$, (b) $\langle x, x_2 \rangle = \lambda$, (c) $|\langle x, x_j \rangle| +
  |\langle x, x_1 \rangle - \lambda| |\langle x_1, x_j \rangle| \le \lambda$ for $2 < j \le N$, and
  (d) $\langle x, x_1 \rangle \|x_1\|^2 < -\langle x_1, x_2 \rangle \lambda$, concluding that
  $\|y_2\| > \|x\|$ for the $\lambda$-saturated frame algorithm (with $\alpha_k = \beta_k = 1$).
- **Note & repair**: In Equation (5.2) (line 506), the unsaturated index set
  $J_\lambda(x) = \{j \in J : |\langle x, x_j \rangle| \le \lambda\}$ depends only on $x$ and uses
  the non-strict inequality $\le \lambda$. Under condition (b) $\langle x, x_2 \rangle = \lambda$,
  index $2$ belongs to $J_\lambda(x)$ rather than $J_\lambda^+(x)$, so at step $k = 1$ index $2$
  remains included in the $J_\lambda(x)$ sum even though $\langle y_1, x_2 \rangle > \lambda$.
  Consequently, Equation (5.2) yields $y_2 = x - (\langle x, x_1 \rangle - \lambda) \|x_1\|^2 x_1$
  and $\|y_2\| < \|x\|$ for every configuration satisfying (a)–(d), verified both universally
  (`norm_saturatedFrameAlgSeq_two_lt_of_eq_lam`) and on an explicit rational Parseval frame in
  $\mathbb{R}^3$ (`exists_parsevalFrame_prop54_literal_norm_two_lt` in
  `OvershootAndBenchmarks.lean`). Replacing (b) $\langle x, x_2 \rangle = \lambda$ by strict
  saturation $\langle x, x_2 \rangle > \lambda$ close to $\lambda$ places index $2$ in
  $J_\lambda^+(x)$, yielding the paper's two-term residual formula and $\|y_2\| > \|x\|$
  (`norm_lt_saturatedFrameAlgSeq_two_of_gt_lam`, `norm_lt_saturatedFrameAlgSeq_two_of_gt_lam_small`,
  and `exists_parsevalFrame_overshoot_norm_two_gt` in `OvershootAndBenchmarks.lean`).
