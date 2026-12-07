# Formalization of `arXiv:2408.09661v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, and Bo Wang, *"Enhanced
Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth Mappings"* (`arXiv:2408.09661v2`).

## Scope

- All formal definitions, theorems, lemmas, repaired statements, and counterexamples live strictly
  inside `namespace Papers.arxiv_2408_09661` and are verified under **standard Lean axioms**
  only (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems,
  and zero conjecture or preprint hypotheses.
- All compiled mathematical content in Sections 2–4 (`Assumption`s 2.1–2.2, 3.1–3.2, and 4.1,
  `Lemma`s 2.1, 2.2, 3.1, and 3.2, `Theorem`s 2.1, 3.1–3.3, 4.1–4.6, `Algorithm` 4.1, and
  `Remark` 4.1) plus the mathematical stopping/evaluation metrics in Section 5 (`Infease`, $R_F$,
  $R_f$, `Res_k`, and the six-clause stopping predicate) are formalized on canonical `Mathlib`,
  `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `VariationalAnalysis`,
  `Optimization.NonlinearProgram`, `Optimization.backtrackArmijoExp`, and
  `BoxProjection.extendedEuclideanBoxProj`).
- Empirical MATLAB/BOLIB benchmark tables, timings, and performance-profile plots in Section 5 are
  experimental evaluations outside formal theorem scope.
- Several source claims require sharpened hypotheses or dimensional constants; all verified
  repaired statements and explicit counterexamples are cataloged in
  [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2408_09661.lean](Papers/arxiv_2408_09661/): top-level re-export umbrella for
  `Papers.arxiv_2408_09661`.
- `ProblemDefs.lean`: `BilevelProblem`, lower-level `NonlinearProgram`, `HasExtendedLowerLICQ`,
  `IsLowerKKT`, `HasLowerStrongRegularity`, `HasBoundedInverseCLM`, and block matrix helpers.
- `Defs.lean`: `negOrthantProj`, KKT operator `kktOperatorA` / `kktOperatorRhs`,
  `bouligandBoundSet`, `clarkeBoundSet`, `HasENNAMCQ`, `IsCStationarySP`, `IsBStationarySP`.
- `SBALDefs.lean` & `SBAL.lean`: smoothing map `sbalZ`, `sbalKappa`, `sbalPsi`, `sbalPhi`,
  `sbalMapC`, `sbalDiagW`, `sbalOperatorB`, `sbalOperatorRhs`, `upperAugLagrangian`, and Lemma 2.2.
- `ProjectionJacobian.lean` & `Sensitivity.lean`: generalized Jacobians of `negOrthantProj`,
  Clarke inverse-function construction of `(y(x), u(x))`, Lemma 2.1 (convexified), and
  `exists_counterexample_lemma_2_1_clarke_not_subset`.
- `SmoothingJacobian.lean` & `SmoothingBounds.lean`: `ContDiff` calculus and block
  factorization of $C^{r,\rho}$, Lemma 3.1 uniform invertibility, repaired Lemma 3.2 ($\sqrt{m}$
  factor), `exists_counterexample_lemma_3_2`, and derivation of `HasUniformInverseBound`.
- `SmoothingMapping.lean` & `SmoothingExistence.lean`: implicit existence, uniqueness, $C^1$
  regularity in $x$, joint Lipschitz continuity in $(x, \sqrt{r})$ (Theorem 3.1), and
  `exists_counterexample_thm_3_1_not_lipschitz_in_r`.
- `SmoothingError.lean`: chordal stability and repaired Theorem 3.3
  (`norm_smoothing_sol_sub_kkt_sol_le`) with `exists_counterexample_thm_3_3_taylor`.
- `GradientConsistencyCore.lean` & `GradientConsistency.lean`: Clarke and Bouligand gradient
  consistency (Theorem 3.2(a)–(b)).
- `SingleLevelStationarity.lean`: constructive proof of C-stationarity for local minimizers of
  `(SP)` (Theorem 2.1).
- `EBSASpecs.lean` & `SubproblemAndArmijo.lean`: `EBSASettings`, `EBSASequence`, `IsEBSARun`,
  Section 5 metrics, Theorem 4.1 (`infinite_inK1_and_tendsto_γ_zero`,
  `isBounded_s_of_inK1_subseq`), `exists_counterexample_thm_4_1_subsequence`, and Armijo
  backtracking bounds (Theorem 4.3).
- `IterationError.lean` & `SensitivityConsistency.lean`: Theorem 4.2
  (`norm_iterate_sub_smoothing_sol_le`, `eventually_err_solu_r_of_subseq`) and Remark 4.1
  (`infDist_vtilde_clarkeBoundSet_tendsto_zero`, `infDist_vtilde_bouligandBoundSet_tendsto_zero`).
- `DescentConvergence.lean`: lower-level KKT limits, uniform `Vtilde` boundedness on $K_1$,
  repaired Theorem 4.4 (`infinite_inStationary_of_bounded_of_trial_consistent`), and
  `exists_counterexample_thm_4_4_two_cycle`.
- `StationarityConvergence.lean` & `StationarityCounterexample.lean`: $K_2$-subsequence C- and
  B-stationarity (Theorem 4.5), ENNAMCQ multiplier boundedness (Theorem 4.6), and
  `exists_counterexample_thm_4_5_non_k2_accum`.
- `Witnesses.lean`: joint non-degenerate regularity witness (`exists_joint_regular_witness`) and
  non-trivial EBSA trace (`exists_nontrivial_isEBSARun`).

## Source & Attribution

- **Title**: *Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth Mappings*
- **Authors / Creators**: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo Wang
- **Copyright**: Copyright © 2024 Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo Wang
- **Source**: <https://arxiv.org/abs/2408.09661> (`arXiv:2408.09661v2`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>; legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see Section 5 of the
  CC BY 4.0 legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This AI-generated Lean 4 formalization and accompanying documentation are
  adapted from the `arXiv:2408.09661v2` LaTeX source (`InteriorPenaltyBL-240820.tex`),
  translating and formalizing the paper's mathematical definitions, theorems, proofs, and repaired
  statements/counterexamples into Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or arXiv is
  implied.

## Formalization Notes

This note documents mathematical discrepancies observed while formalizing compiled `arXiv:2408.09661v2`
(`InteriorPenaltyBL-240820.tex`), together with the sharpened
theorems proved and explicit counterexamples formalized in Lean 4 under standard Lean axioms.

1. **Missing convex hull in Clarke inclusion of Lemma 2.1 (`\label{implicit-sub}`, lines 624–634)**
   - *Source statement*: Asserts $\partial_C (y(x), u(x))^T \subseteq M(x)$ directly, where $M(x)$
     collects single-matrix solutions $-\mathcal{A}(x, W)^{-1} a(x, W)$ for $W \in \partial_C
     \Pi_{\mathbb{R}_-^m}(u(x) + g(x, y(x)))$.
   - *Observation & resolution*: Because the matrix inversion map $W \mapsto -\mathcal{A}(x, W)^{-1}
     a(x, W)$ is nonlinear in $W$, $M(x)$ need not be convex even though $\partial_C \Pi_{\mathbb{R}_-^m}$
     is convex, whereas the Clarke generalized Jacobian $\partial_C (y(x), u(x))^T$ is the convex
     hull of limit Jacobians. In `Sensitivity.lean`, `exists_counterexample_lemma_2_1_clarke_not_subset`
     constructs a smooth strictly convex lower-level problem ($d = l = m = 2$) where
     $\partial_C (y(0), u(0))^T \not\subseteq M(0)$, and `exists_local_kkt_solution_mapping` proves
     the sharp convexified inclusions into $\mathrm{co}\, M^B(x)$ and $\mathrm{co}\, M(x)$.

2. **Lipschitz vs. $\frac{1}{2}$-Hölder continuity in $r$ in Theorem 3.1 (`\label{implicit-c}`, lines 1457–1458)**
   - *Source statement*: Claims the smoothing primal-dual solution mapping $(y_r^\rho(x), s_r^\rho(x))$
     is Lipschitz continuous in $(x, r, \rho)$ on a neighborhood of $(\bar{x}, 0, \bar{\rho})$.
   - *Observation & resolution*: At active or biactive lower-level constraints $g_i(\bar{x}, y(\bar{x})) = 0$,
     the barrier complementarity $z_i s_i = \rho r$ gives $s_r^\rho(\bar{x})_i \sim \sqrt{r\rho}$, which
     is $\frac{1}{2}$-Hölder rather than Lipschitz in $r$ as $r \to 0^+$. In `SmoothingExistence.lean`,
     `exists_counterexample_thm_3_1_not_lipschitz_in_r` gives a strongly regular counterexample to
     Lipschitz continuity in $r$, and `exists_smoothing_solution_mapping` establishes uniform joint
     Lipschitz continuity in $(x, \sqrt{r})$ independent of $\rho > 0$ (and $C^1$ regularity in $x$).

3. **Missing $\sqrt{m}$ Euclidean norm factor in Lemma 3.2 (`\label{constrainterr}`, lines 1819–1894), Theorem 3.3 (`\label{err}`, lines 1896–1921), and Theorem 4.2 (`\label{err-solu-r}`, lines 2311–2314)**
   - *Source statement*: Bounds $\|z^{y,u} + g(x, y(x))\| \le \sqrt{r\rho}$ and
     $\|C^{r,\rho}(x, y(x), u(x))\| \le (1 + m C / \rho)\sqrt{r\rho}$ from coordinatewise inequalities
     $0 \le z_i + g_i \le \sqrt{r\rho}$, and carries $(1 + m C/\rho)\sqrt{r\rho}$ into Theorem 3.3
     and `(\ref{serr-2})`.
   - *Observation & resolution*: Summing $m$ components each bounded by $\sqrt{r\rho}$ in Euclidean
     norm introduces a factor of $\sqrt{m}$ for $m \ge 2$. In `SmoothingJacobian.lean`,
     `exists_counterexample_lemma_3_2` exhibits an $m = 2$ violation of the coefficient $1$, and
     `norm_sbalMapC_le_of_isLowerKKT` (and `eventually_err_solu_r_of_subseq` in `IterationError.lean`)
     proves the sharp bound with $\sqrt{m} + m C / \rho$.

4. **Taylor linearization remainder and unshrunk radius in Theorem 3.3 (`\label{err}`, lines 1896–1921)**
   - *Source statement*: Proves the error estimate on the Theorem 3.1 neighborhood $\mathbb{B}_\delta(\bar{x})$
     by applying a first-order Taylor expansion of $C^{r,\rho}(x, \cdot, \cdot)$ at $(y_r^\rho(x),
     s_r^\rho(x))$ with remainder claimed to be $o(\|(y(x), u(x)) - (y_r^\rho(x), s_r^\rho(x))\|)$
     as $r \to 0^+$.
   - *Observation & resolution*: Because $\nabla_{(y,s)} C^{r,\rho}$ has $\ell_2$-curvature singularities
     of order $1/\sqrt{r\rho}$ across the $r$-scale transition at biactive indices when $\rho \ne 1$, the
     linearization remainder fails to be $o(\|(y(x), u(x)) - (y_r^\rho(x), s_r^\rho(x))\|)$ as $r \to 0^+$.
     In `SmoothingError.lean`, `exists_counterexample_thm_3_3_taylor` gives an explicit strongly regular
     counterexample for $\bar{\rho} = \rho = 100$, while `norm_sub_root_le_of_norm_sbalMapC` and
     `norm_smoothing_sol_sub_kkt_sol_le` prove the uniform error bound on a shrunk neighborhood via exact
     chordal intermediate dual points.

5. **Full-sequence vs. subsequential convergence in Theorem 4.1 (`\label{sbound}`, lines 2165–2247)**
   - *Source statement*: Assumes only that $\{(x_k, y_{k+1})\}$ has an accumulation point (and proves
     boundedness of $\{s_{k+1}\}_{K_1}$) while taking full-sequence limits $(x_k, y_{k+1}) \to (\bar{x}, \bar{y})$
     in lines 2214–2226.
   - *Observation & resolution*: When $\{(x_k, y_{k+1})\}$ oscillates, a full-sequence limit need not
     exist and $K_1$ can even remain empty (`exists_counterexample_thm_4_1_subsequence` in
     `SubproblemAndArmijo.lean`). In `SubproblemAndArmijo.lean`, `infinite_inK1_and_tendsto_γ_zero`
     proves $K_1$ is infinite and $\gamma_k \to 0$ when $\{(x_k, y_{k+1})\}$ converges upon eventual
     failure of $K_1$, and `isBounded_s_of_inK1_subseq` proves boundedness along any convergent
     $K_1$-subsequence.

6. **Omitted trial-point consistency and iterate boundedness in Theorem 4.4 (`\label{al-d}`, lines 2595–2689)**
   - *Source statement*: Concludes $\|d_k\| < \tau_k$ holds infinitely often and $\tau_k \to 0$ without
     assuming iterate boundedness or lower-level trial-point consistency $y_{k+1} - y(x_k) \to 0$ and
     $\tilde{y}_{k+1} - y(x_{k+1}) \to 0$ along $K_1$.
   - *Observation & resolution*: Without $\tilde{y}_{k+1} - y(x_{k+1}) \to 0$, a smooth strongly regular
     2-cycle with $K_1 = \mathbb{N}$, bounded iterates, exact $y_{k+1} = y(x_k)$, and global LICQ/strong
     regularity/ENNAMCQ can keep $\|d_k\| = 1 \ge \tau_k$ for all $k$ (`exists_counterexample_thm_4_4_two_cycle`
     in `DescentConvergence.lean`). Adding bounded iterates and trial consistency yields the repaired global
     descent theorem `infinite_inStationary_of_bounded_of_trial_consistent`.

7. **Accumulation points outside $K_2$ in Theorem 4.5 (`\label{alsta}`, lines 2880–2943) and divergent subsequence selection in Theorem 4.6 (`\label{penaty}`, line 2963)**
   - *Source statements*: Theorem 4.5 asserts C- and B-stationarity for *any* accumulation point of
     $\{(x_k, y_{k+1})\}$; Theorem 4.6 proof line 2963 extracts the diverging multiplier subsequence
     $\bar{K}_0$ from $K_2$.
   - *Observation & resolution*: The proof of Theorem 4.5 applies along $K_2$-accumulation points,
     whereas a smooth strongly regular ENNAMCQ-regular 4-periodic trace with bounded iterates, bounded
     multipliers, and infinite $K_2$ can admit an infeasible non-$K_2$ accumulation point
     (`exists_counterexample_thm_4_5_non_k2_accum` in `StationarityCounterexample.lean`); C- and
     B-stationarity hold at all $K_2$-accumulation points (`cStationarySP_of_inK2_subseq`,
     `bStationarySP_of_inK2_subseq` in `StationarityConvergence.lean`). Likewise, in Theorem 4.6,
     extracting $\bar{K}_0$ from the stationary-acceptance set `inStationary` rather than possibly empty
     $K_2$ gives an unconditional contradiction under ENNAMCQ (`isBounded_multipliers_of_ENNAMCQ`,
     `isBounded_multipliers_and_cStationarySP_of_ENNAMCQ`).
