# Formalization of `arXiv:2402.04803v1`: Two-Time-Scale Non-Linear Discrete Population Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Non-linear population discrete models with two time scales: re-scaling of part of the slow process*
- **Author(s)**: Luis Sanz, Rafael Bravo de la Parra, Marcos Marvá, Eva Sánchez
- **Copyright**: Copyright © 2024 Luis Sanz, Rafael Bravo de la Parra, Marcos Marvá, Eva Sánchez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.04803 (`arXiv:2402.04803v1`); DOI `https://doi.org/10.1186/s13662-019-2303-1`; Sanz, L., Bravo de la Parra, R., Marvá, M., & Sánchez, E., *Advances in Difference Equations*, 2019(1), 401 (2019).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This repository contains a `sorry`-free Lean 4 (`v4.36.0`, module system) formalization of
every compiled (and, where noted in [Formalization Notes](#formalization-notes), counterexample-audited and sharply
repaired) definition, lemma, proposition, theorem, remark, and concrete numerical witness in
`ADE2019.tex` (`arXiv:2402.04803v1`), housed in
`namespace Papers.arxiv_2402_04803` and exported through `Papers/arxiv_2402_04803.lean`.

- **Source Statement Repairs**: Three statements in `ADE2019.tex` (Section 2 Theorem 1(1.a)
  Euclidean-ball trapping, Section 2 Theorem 1(2) universal-sphere instability, and Section 4.2
  Proposition 8 strict inequality $\tilde{R}_0 < \bar{R}_0$ without survival heterogeneity) fail
  under literal universal quantification on the paper's standing assumptions. We commit explicit
  standard-Lean-axioms disproofs for all three, prove the sharp repaired statements, and formalize
  all downstream theorems without weakening or omitting any results. See
  [Formalization Notes](#formalization-notes) for details.

---

## Module Architecture

### Reusable Infrastructure (`PaperLib/Dynamics/DifferenceEquation/`)

1. [`PaperLib/Dynamics/DifferenceEquation/SteinInnerNorm.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/DifferenceEquation/SteinInnerNorm.lean)
   — Quadratic inner-product norms $\|x\|_P = \sqrt{x^\top P x}$ for positive-definite real
   matrices, ellipsoidal balls (`Matrix.steinInnerBall`, `Matrix.steinInnerClosedBall`) with
   compactness, convexity, and interior characterization, induced operator norm (`Matrix.steinOpNorm`),
   and strict Stein contraction (`Matrix.IsSchurStable.exists_steinInnerNorm_contraction`,
   `Matrix.IsSchurStable.steinOpNorm_lt_one`).
2. [`PaperLib/Dynamics/DifferenceEquation/CubicJuryCriterion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/DifferenceEquation/CubicJuryCriterion.lean)
   — Exact real cubic Jury / Schur–Cohn criterion (`Dynamics.cubic_roots_norm_lt_one_iff_jury`)
   and real-root escape outside $[-1, 1]$
   (`Dynamics.exists_real_root_lt_neg_one_of_cubic_eval_neg_one_pos`,
   `Dynamics.exists_real_root_gt_one_of_cubic_eval_one_neg`).
3. [`PaperLib/Dynamics/DifferenceEquation/SpectralInstabilityExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/DifferenceEquation/SpectralInstabilityExt.lean)
   — Sylvester nonzero-spectrum invariance (`Dynamics.mem_complexifiedSpectrum_comp_iff_of_ne_zero`,
   `Dynamics.isDiscreteHyperbolic_comp_iff`, `Dynamics.isDiscreteAttracting_comp_iff`), real
   operator-norm expansion, Lyapunov first-method instability
   (`Dynamics.not_isDiscreteLyapunovStable_of_exists_one_lt_norm`), and the full hyperbolic
   stability/instability dichotomy on finite-dimensional real normed spaces.

### Paper Formalization (`Papers/arxiv_2402_04803/` & `Papers/arxiv_2402_04803.lean`)

- [`Papers/arxiv_2402_04803.lean`](Papers/arxiv_2402_04803/) — Public root module importing all 9 submodules.
- [`Papers/arxiv_2402_04803/SlowFastReduction.lean`](Papers/arxiv_2402_04803/SlowFastReduction.lean) — Section 2
  Hypotheses 1–3, Definition 1 (trapping region), Appendix Lemma 9, Section 2 Theorem 1 repairs and
  counterexamples, Remark 1 (lines 599–605), and a concrete nonlinear witness.
- [`Papers/arxiv_2402_04803/PerronMatrixSmoothness.lean`](Papers/arxiv_2402_04803/PerronMatrixSmoothness.lean) — Primitive column-stochastic
  matrices, smooth Perron probability vectors via $(I - M)^\top(I - M) + \mathbf{1}\mathbf{1}^\top$,
  and explicit `2 × 2` dispersal Perron vector (`ADE2019.tex:1323-1325`).
- [`Papers/arxiv_2402_04803/MatrixPowerLimit.lean`](Papers/arxiv_2402_04803/MatrixPowerLimit.lean) — Appendix Proposition 10:
  uniform convergence of $(S_k(Y) M(Y))^k$ and $(M(Y) S_k(Y))^k$ on compact sets.
- [`Papers/arxiv_2402_04803/MetapopulationReduction.lean`](Papers/arxiv_2402_04803/MetapopulationReduction.lean) — Sections 3 and 3.1 general
  `q`-stage `r`-patch metapopulation models (Eqs. (11)–(12)), verification of
  Hypotheses 1–3, reduction to Eqs. (13)–(14), and Section 2 Theorem 1 transfer.
- [`Papers/arxiv_2402_04803/ThreeStageDefs.lean`](Papers/arxiv_2402_04803/ThreeStageDefs.lean) — Section 4 vital-rate parameter record
  `ThreeStageTwoPatchRates`, local and 6D projection matrices, aggregated maps (Eqs. (17)–(18)),
  net reproduction numbers (Eqs. (19) and (24)), and synchrony
  coefficients (Eqs. (20)–(22) and (25)).
- [`Papers/arxiv_2402_04803/ThreeStageBifurcation.lean`](Papers/arxiv_2402_04803/ThreeStageBifurcation.lean) — Section 4 Proposition 2:
  stability of extinction at `0` ($R_0 < 1$) and instability plus uniform
  persistence ($R_0 > 1$) for both `slowReducedMap` and `fastReducedMap`.
- [`Papers/arxiv_2402_04803/ThreeStageSyncBifurcation.lean`](Papers/arxiv_2402_04803/ThreeStageSyncBifurcation.lean) — Section 4 Proposition 3:
  `R₀`-parameterized simultaneous bifurcation of positive equilibria and
  synchronous 2-cycles (existence, Jury stability intervals, and saddle/flip loss of stability) for
  both `slowReducedMapOfR0` and `fastReducedMapOfR0`.
- [`Papers/arxiv_2402_04803/DispersalComparison.lean`](Papers/arxiv_2402_04803/DispersalComparison.lean) — Sections 4.1–4.2 Propositions 4–8,
  sharp Proposition 8 + counterexample, survival reversal example
  ($\bar{R}_0 < 1 < \tilde{R}_0$), and concrete Figure 2, Figure 3, and Figure 10 parameter
  witnesses.
- [`Papers/arxiv_2402_04803/ThreeStageMetapopulation.lean`](Papers/arxiv_2402_04803/ThreeStageMetapopulation.lean) — End-to-end instantiation of
  `MetapopulationModel 3 2` (`threeStageMetapopulationModel`, `threeStageMetapopulationModelCanonical`),
  exact recovery of `slowReducedMap`/`fastReducedMap`, Section 2 Theorem 1 stability/instability
  transfer to the 6D systems (Eqs. (15)–(16)), and the full Figure 10 witness.

---

## Source-to-Lean Correspondence

| Paper Item | Source Location (`ADE2019.tex`) | Primary Lean Declarations (`Papers.arxiv_2402_04803`) |
| --- | --- | --- |
| Hypotheses 1–3 & Definition 1 (Section 2, trapping region) | Section 2, lines 305–361 | `SatisfiesH1`, `SatisfiesH2`, `SatisfiesH3`, `IsTrappingRegion` (`SlowFastReduction.lean`) |
| `[Sanz08]` periodic/spectral equivalence | Section 2, lines 360–370, 450–457, 511–512 | `iterate_comp_eq_comp_iterate_pred`, `isDiscreteHyperbolicPt_iterate_iff_reduced`, `isDiscreteAttractingPt_iterate_iff_reduced` (`SlowFastReduction.lean`) |
| Theorem 1(1.a) (Section 2, repaired + counterexample) | Section 2, lines 413–434 | `theorem1_1a_stein_trapping`, `theorem1_1a_nhds`, `theorem1_1a_euclidean_ball_counterexample` (`SlowFastReduction.lean`) |
| Theorem 1(1.b) (Section 2, asymptotic capture) | Section 2, lines 435–438 | `theorem1_1b_orbit_capture` (`SlowFastReduction.lean`) |
| Theorem 1(2) (Section 2, repaired + counterexample) | Section 2, lines 440–446 | `theorem1_2_exists_escape_and_not_stable`, `theorem1_2_universal_sphere_counterexample` (`SlowFastReduction.lean`) |
| Section 2 Remark 1 & Lean-authored witness | Section 2, lines 599–605 (prose Remark; plus Lean-authored witness) | `nonlinearWitness_satisfiesH1`..`H3`, `nonlinearWitness_zero_attracting_and_trapping` (`SlowFastReduction.lean`) |
| Appendix Lemma 9 | Appendix, lines 1805–1846 | `tendstoUniformlyOn_iterate_of_H1_H3` (`SlowFastReduction.lean`) |
| Appendix Proposition 10 | Appendix, lines 1848–1948 | `tendstoUniformlyOn_pow_exp_mul_and_mul_exp` (`MatrixPowerLimit.lean`), `contDiffOn_perronProbVec` (`PerronMatrixSmoothness.lean`) |
| Sections 3–3.1 general models (Eqs. (11)–(14)) | Sections 3–3.1, lines 607–837 | `MetapopulationModel`, `mod1Map`, `mod1ReducedMap`, `mod2Map`, `mod2ReducedMap`, `mod1_satisfiesH1_H2_H3`, `mod2_satisfiesH1_H2_H3`, `mod1_theorem1_*`, `mod2_theorem1_*` (`MetapopulationReduction.lean`) |
| Section 4 models (Eqs. (15)–(18)) | Section 4, lines 854–1089 | `ThreeStageTwoPatchRates`, `slowReducedMap`, `fastReducedMap`, `slowR0`, `fastR0` (`ThreeStageDefs.lean`), `threeStageMetapopulationModelCanonical`, `threeStage_mod1ReducedMap_eq_slowReducedMap`, `threeStage_mod2ReducedMap_eq_fastReducedMap`, `threeStage_mod1_theorem1_*`, `threeStage_mod2_theorem1_*` (`ThreeStageMetapopulation.lean`) |
| Proposition 2 | Section 4, lines 1113–1127 | `slowReducedMap_prop1`, `fastReducedMap_prop1` (`ThreeStageBifurcation.lean`) |
| Proposition 3 | Section 4, lines 1136–1259 | `slowReducedMapOfR0_prop2`, `fastReducedMapOfR0_prop2`, `*_eqBranch`, `*_twoCycleBranch` (`ThreeStageSyncBifurcation.lean`) |
| Propositions 4–7 | Section 4.1, lines 1292–1628 | `prop3_local_extinction_to_global_survival`, `prop4_local_survival_to_global_extinction`, `prop5_global_asynchrony_exists`, `prop6_global_synchrony_iff` (`DispersalComparison.lean`) |
| Proposition 8 & reversal | Section 4.2, lines 1632–1716 | `prop7_fastR0_le_slowR0`, `prop7_fastR0_lt_slowR0_iff`, `prop7_exists_interval_fastR0_lt_one_lt_slowR0`, `prop7_counterexample_homogeneous_survival`, `reversal_example_*` (`DispersalComparison.lean`) |
| Figures 2, 3, and 10 witnesses | Lines 1277–1290, Figs. 2, 3, 10 | `fig2Rates`/`fig2_local_synchrony_to_global_asynchrony`, `fig3Rates`/`fig3_local_asynchrony_to_global_synchrony`, `fig10Rates`/`fig10_survival_and_synchrony` (`DispersalComparison.lean`), `fig10_metapopulation_witness` (`ThreeStageMetapopulation.lean`) |

## Formalization Notes

This section records statement discrepancies and minor typographical notes found while formalizing
Luis Sanz, Rafael Bravo de la Parra, Marcos Marvá, and Eva Sánchez, *Non-linear population discrete
models with two time scales: re-scaling of part of the slow process* (`arXiv:2402.04803v1`, DOI
`10.1186/s13662-019-2303-1`, source file `ADE2019.tex`).

Each of the three mathematical discrepancies below is repairable under sharp hypotheses, so the
formalization provides both a standard-Lean-axioms counterexample to the literal source statement
and the sharp repaired theorem alongside all downstream proofs.

---

### Statement Discrepancies (Repaired)

### 1. Theorem 1(1.a) (Section 2) — Euclidean Closed Balls as Trapping Regions
- **Source location**: `ADE2019.tex:413-434` (Section 2, Theorem 1, item (1.a)), `arXiv:2402.04803v1`.
- **Literal claim**: Given a compact, convex neighborhood of $X^* = T(Y^*)$ inside a small
  Euclidean neighborhood $U$, specifically a Euclidean closed ball $\overline{B}(X^*, \delta)$ with
  $\delta > 0$, one has $H_k^m(\overline{B}(X^*, \delta)) \subset \operatorname{int}(\overline{B}(X^*, \delta))$
  for sufficiently large $k$.
- **Counterexample**: Even when all eigenvalues of $DH^m(X^*)$ vanish, the Euclidean norm need not
  contract in a single step ($m = 1$) unless the transient off-diagonal / projection geometry is
  taken into account. Choosing $N = 2$, $q = 1$, $G(x_1, x_2) = (2x_2)$, $T(y) = (y, 0)$, and
  $H_k \equiv H = T \circ G$ on $\mathbb{R}^2$, we have $(G \circ T)(y) = 0$ (hyperbolic and
  locally asymptotically stable at $Y^* = 0$), $X^* = T(0) = 0$, and Hypotheses 1–3 hold; yet for every
  $\delta > 0$ and every $k \in \mathbb{N}$, the point $(0, \delta) \in \overline{B}(0, \delta)$ maps
  to $H_k(0, \delta) = (2\delta, 0) \notin \overline{B}(0, \delta)$.
- **Formalized disproof**: `Papers.arxiv_2402_04803.theorem1_1a_euclidean_ball_counterexample`
  (`Papers/arxiv_2402_04803/SlowFastReduction.lean`).
- **Sharp repair**: Using the Stein inner-product norm $\|X\|_P = \sqrt{X^\top P X}$ adapted to the
  Schur-stable Jacobian $DH^m(X^*)$ (via `Matrix.IsSchurStable.exists_steinInnerNorm_contraction`),
  every small Stein ellipsoid `steinEllipsoid P (T Ystar) δ` is a compact, convex trapping region
  for $(H_k)^m$ inside any neighborhood $U \in \mathcal{N}(T(Y^*))$ for large $k$
  (`Papers.arxiv_2402_04803.theorem1_1a_stein_trapping` and
  `Papers.arxiv_2402_04803.theorem1_1a_nhds`), from which asymptotic orbit capture
  (`theorem1_1b_orbit_capture`) follows verbatim.

### 2. Theorem 1(2) (Section 2) — Universal Quantifier on the Sphere $\|X - X^*\| = \delta$
- **Source location**: `ADE2019.tex:440-446` (Section 2, Theorem 1, item (2)), `arXiv:2402.04803v1`.
- **Literal claim**: When $Y^*$ is hyperbolic and unstable for $(G \circ T)^m$, there exists
  $\delta_0 > 0$ such that for every $\delta \in (0, \delta_0)$ and *any* point $X$ satisfying
  $\|X - X^*\| = \delta$, there exists $k_\delta$ such that $\|H_k^m(X) - X^*\| > \delta$ for all
  $k \ge k_\delta$.
- **Counterexample**: Because $T \circ G$ factors through $\mathbb{R}^q$ with $q < N$,
  $DH(X^*) = DT(Y^*) DG(X^*)$ has nontrivial kernel in $\mathbb{R}^N$. Choosing $N = 2$, $q = 1$,
  $G(x_1, x_2) = (x_1)$, $T(y) = (2y, 0)$, and $H_k \equiv H = T \circ G$, we have
  $(G \circ T)(y) = 2y$ (hyperbolic and Lyapunov unstable at $Y^* = 0$), $X^* = 0$, and Hypotheses 1–3 hold;
  yet for every $\delta > 0$, $X = (0, \delta)$ satisfies $\|X - 0\| = \delta$ and
  $H_k(X) = 0 \in \overline{B}(0, \delta)$ for all $k \in \mathbb{N}$. Moreover, even along unstable
  eigenvectors, non-normal projections require choosing the adapted Stein expansion cone rather
  than an arbitrary sphere point.
- **Formalized disproof**: `Papers.arxiv_2402_04803.theorem1_2_universal_sphere_counterexample`
  (`Papers/arxiv_2402_04803/SlowFastReduction.lean`).
- **Sharp repair**: Under the exact same hypotheses, $(H)^m$ is not Lyapunov stable at $X^*$, and
  there exists $\delta_0 > 0$ such that for every $\delta \in (0, \delta_0)$ there *exists* a point
  $X \in \Omega_N$ on the Euclidean sphere $\|X - X^*\| = \delta$ escaping $\overline{B}(X^*, \delta)$
  under $(H_k)^m$ for all $k \ge k_\delta$, proving $\overline{B}(X^*, \delta)$ fails to be
  invariant (`Papers.arxiv_2402_04803.theorem1_2_exists_escape_and_not_stable`).

### 3. Proposition 8 (Section 4.2) — Strict Inequality $\tilde{R}_0 < \bar{R}_0$ Without Survival Heterogeneity
- **Source location**: `ADE2019.tex:1651-1687` (Section 4.2, Proposition 8),
  `arXiv:2402.04803v1`.
- **Literal claim**: Assuming equal inherent fecundities across patches ($\phi^1 = \phi^2 = \phi$)
  implies $\tilde{R}_0 < \bar{R}_0$ strictly and guarantees a nonempty open interval $I$ of common
  fecundity values $\phi \in I$ for which $\tilde{R}_0 < 1 < \bar{R}_0$.
- **Counterexample**: When all stage survival probabilities coincide across the two patches
  ($s_i^1 = s_i^2$ for $i = 1, 2, 3$), weighted geometric and arithmetic means are equal
  ($\tilde{s}_i = \bar{s}_i$), giving $\tilde{R}_0 = \bar{R}_0$ (as noted in the preceding
  discussion at `ADE2019.tex:1641-1645`). With `s i α = 1/2`, `phi α = 1`, `c α = 1`, `d α = 1`,
  and `v i α = 1/2` (`prop7CounterexampleRates`), $\phi^1 = \phi^2$ holds while
  $\tilde{R}_0 = \bar{R}_0$ and no $\phi > 0$ yields $\tilde{R}_0 < 1 < \bar{R}_0$.
- **Formalized disproof**: `Papers.arxiv_2402_04803.prop7_counterexample_homogeneous_survival`
  (`Papers/arxiv_2402_04803/DispersalComparison.lean`).
- **Sharp repair**: Assuming $\phi^1 = \phi^2$, we always have $\tilde{R}_0 \le \bar{R}_0$
  (`prop7_fastR0_le_slowR0`), strict inequality $\tilde{R}_0 < \bar{R}_0$ holds if and only if
  there exists a stage $i \in \{1, 2, 3\}$ with $s_i^1 \ne s_i^2$ (`prop7_fastR0_lt_slowR0_iff`), and
  under this heterogeneity hypothesis there exists a nonempty open interval $I \subset (0, \infty)$
  with $\tilde{R}_0 < 1 < \bar{R}_0$ for all $\phi \in I$
  (`prop7_exists_interval_fastR0_lt_one_lt_slowR0`).

---

### Minor Source Notes (Typographical)

1. **Matrix dimension transpose in Section 3.1 (`ADE2019.tex:815`)**: The column-block
   disaggregation matrix $\tilde{\mathbf{V}}$ has dimension $qr \times q$ (consistent with
   Eq. (14) and lines 817–827), whereas line 815 prints $\mathbb{R}_+^{q \times qr}$.
   Formalized with the intended $qr \times q$ dimensions in
   `Papers.arxiv_2402_04803.rankOneColBlockMatrix`.
2. **Figure 1 transition arrow labels (`ADE2019.tex:932, 937`)**: The self-loop labels for
   inactive adults in patches 1 and 2 print $1 - g^1 s_3^1$ (`ADE2019.tex:932`) and
   $1 - g^2 s_3^2$ (`ADE2019.tex:937`) in the diagram source, whereas every displayed model and
   matrix equation (`ADE2019.tex:954-955, 968-969, 1047, 1072, 1337, 1450`) uses
   $(1 - g^\alpha) s_3^\alpha$. Formalized with $(1 - g^\alpha) s_3^\alpha$ in
   `Papers.arxiv_2402_04803.demographyMatrix` and `localMatrix`.
3. **Reversal example survival subscript (`ADE2019.tex:1693-1695`)**: The reversal example lists
   $s_1^1 = s_1^2 = s_1$, $s_2^2 = 0.5$, $s_3^1 = s_3^2 = 0.8$, $v_2^1 = v_2^2 = 0.5$,
   $\phi^1 = \phi$, and $\phi^2 = \alpha\phi$, and prints $s_1^2 = 0.7$ where $s_2^1 = 0.7$ is
   intended—confirmed by the immediately following formulas (`ADE2019.tex:1697-1699`) containing
   $\sqrt{35} = 10\sqrt{0.7 \cdot 0.5}$ and $0.52 = 1 - 0.6 \cdot 0.8$. Formalized with
   $s_2^1 = 0.7$ in `Papers.arxiv_2402_04803.reversal_example_diff_formula` and `reversalRates`.
4. **Synchrony sign relation subscript (`ADE2019.tex:1505`)**: Line 1505 prints
   $\tilde{a}_{-} = s_2 \bar{a}$ (omitting the subscript $-$ on $\bar{a}_{-}$), whereas the
   immediately preceding formula (Eq. (31), lines 1500–1502) and text confirm
   $\tilde{a}_{-} = s_2 \bar{a}_{-}$, proved in
   `Papers.arxiv_2402_04803.aTildeMinus_eq_s2_mul_aBarMinus`.
