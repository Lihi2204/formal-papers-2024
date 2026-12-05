# Formalization of *Percolation games on rooted, edge-weighted random trees* (`arXiv:2406.00831v1`)

## Formalization Notes

- **Paper**: Sayar Karmakar, Moumanti Podder, Souvik Roy, Soumyarup Sadhukhan, *Percolation games on rooted, edge-weighted random trees*, `arXiv:2406.00831v1` (`2024-06-02`, https://arxiv.org/abs/2406.00831).
- **Compiled TeX file**: `Percolation_games_on_edge_weighted_random_tree_final_submission.tex` (lines 1–1680 up to `\end{document}`).

---

### 1. Boundary Identity Case in `Lemma~\ref{lem:max_derivative_leq_1}` (§6.6, lines 1419–1424)

- **Compiled statement**: In §6.6 (`Percolation_games_on_edge_weighted_random_tree_final_submission.tex`, lines 1419–1424), `Lemma~\ref{lem:max_derivative_leq_1}` states that for $\kappa = 2$, as long as the derivative $h'(x)$ of $h = g \circ g$ (where $g(x) = 1 - p_1 - p_0 G(x)$ in `\eqref{g_h_defn_kappa=2}`) satisfies $h'(x) \le 1$ for all $x \in [0, 1]$, $h$ has a unique fixed point in $[0, 1]$.
- **Observation and counterexample**: By the Mean Value Theorem, $h' \le 1$ on $(0, 1)$ implies that $x \mapsto h(x) - x$ is non-increasing on $[0, 1]$, which rules out multiple isolated fixed points unless $h(x) = x$ identically on an interval. At the valid boundary choice $\chi = \delta_1$ ($G(x) = x$) and $(p_{-1}, p_0, p_1) = (0, 1, 0)$, we have $g(x) = 1 - x$ and $h(x) = x$ for all $x \in [0, 1]$: thus $h'(x) = 1 \le 1$ everywhere on $[0, 1]$, yet every $x \in [0, 1]$ is a fixed point of $h$ and the draw probability is $d_{1,1} = 1 > 0$. This counterexample is formalized on the paper's canonical Ulam–Harris Galton–Watson game carriers in `Papers.arxiv_2406_00831.lem_max_derivative_leq_1_counterexample` (`Papers/arxiv_2406_00831/KappaTwoBase.lean`).
- **Formalization**: Adding the explicit parameter condition `hp0_or : p0 < 1 ∨ 0 < χ.real {0}` (which, using real-analyticity of $h = g \circ g$ on $(0, 1)$ when $p_0 > 0$, is equivalent under $h' \le 1$ on $(0, 1)$ to $h$ not being identically the identity on $[0, 1]$) restores uniqueness of the fixed point in $[0, 1]$ and $d_{1,1} = 0$; see `Papers.arxiv_2406_00831.lem_max_derivative_leq_1_repaired` and `Papers.arxiv_2406_00831.drawProb_kappa2_eq_zero_of_deriv_le_one` (`Papers/arxiv_2406_00831/KappaTwoBase.lean`). All four offspring-distribution criteria in `Theorem~\ref{thm:kappa=2}` (`Binomial(d, \pi)` with $d \ge 2$ and $0 < \pi < 1$, `Poisson(\lambda)` with $\lambda > 0$, `NegativeBinomial(r, \pi)` with $r \ge 1$ and $0 < \pi \le 1$, and $\{0, d\}$-supported laws with $d \ge 2$ and $0 < \pi < 1$) satisfy $\chi(\{0\}) > 0$ and hold verbatim as stated (`Papers.arxiv_2406_00831.thm_kappa2` in `Papers/arxiv_2406_00831/KappaTwoExamples.lean`).

---

### 2. Inner-Step Domain in `Theorem~\ref{thm:kappa=3_special}` Part `(2)` (§4, lines 308–312; §6.7.4, lines 1635–1648)

- **Compiled statement**: In §4 (`Theorem~\ref{thm:kappa=3_special}` part `(2)`, lines 304–312) and its proof in §6.7.4 (`\eqref{Lipschitz_cond}`, lines 1635–1648), when $\kappa = 3$ and $p_0 = 0$ ($p_1 = 1 - p_{-1}$), the paper states that the inequality
  $$p_{-1}(1 - p_{-1}) G'\!\left[1 - (1 - p_{-1})G(p_{-1})\right] G'\!\left[p_{-1}\{1 - G(p_{-1})\}\right] < 1$$
  implies that $b^{(2)} \circ a^{(2)}$ and $b \circ a^{(2)} \circ b$ (with $a(x) = G(p_{-1} - p_{-1}x)$ and $b(x) = G(1 - p_1 x)$) have unique fixed points in $[0, 1]$, and hence $d_{1,1} = d_{1,2} = d_{2,1} = d_{2,2} = 0$.
- **Observation and counterexample**: In §6.7.4 (`\eqref{g_Lipschitz}`–`\eqref{h_Lipschitz}`, lines 1636–1643), the Lipschitz constants on $[G(p_{-1}), 1]$ are applied to all four composition steps of $b(b(a(a(x))))$. While $x \in [G(p_{-1}), 1]$ gives $p_{-1}(1 - x) \le p_{-1}(1 - G(p_{-1}))$ on the first step, the image $a(x) \in [0, G(p_{-1})]$ need not lie in $[G(p_{-1}), 1]$; consequently, the second step $a(a(x))$ evaluates $G$ on $[0, p_{-1}]$ (up to slope $G'(p_{-1})$) and the third step $b(a(a(x)))$ evaluates $G$ on $[1 - p_1 G(p_{-1}), 1]$ (up to slope $G'(1)$). For the two-atom offspring distribution $\chi = 0.001\,\delta_{64} + 0.999\,\delta_{512 \times 10^9}$ ($\chi(\{0\}) = 0 < 1$, strictly increasing and differentiable PGF $G$ on $[0, 1]$) with $p_1 = 3 / 1024000000000$, $p_{-1} = 1 - p_1$, and $p_0 = 0$, the printed product is strictly less than $1$, yet $(b^{(2)} \circ a^{(2)})(1/4) < 1/4$ and $(b^{(2)} \circ a^{(2)})(3/10) > 3/10$, yielding multiple fixed points in $[0, 1]$ for both $b^{(2)} \circ a^{(2)}$ and $b \circ a^{(2)} \circ b$ and strictly positive draw probabilities $d_{i,j} > 0$ for all $(i, j) \in \{1, 2\}^2$. See `Papers.arxiv_2406_00831.thm_kappa3_special_part2_counterexample` (`Papers/arxiv_2406_00831/KappaThreeSpecialCounterexample.lean`).
- **Formalization**: Tracking the exact four-step intervals $[G(p_{-1}), 1] \xrightarrow{a} [0, 1] \xrightarrow{a} [0, G(p_{-1})] \xrightarrow{b} [G(p_{-1}), 1] \xrightarrow{b} [G(p_{-1}), 1]$ gives the sharp four-factor contraction criterion
  $$p_{-1}^2 (1 - p_{-1})^2 G'(1) G'(p_{-1}) G'\!\left[1 - (1 - p_{-1})G(p_{-1})\right] G'\!\left[p_{-1}\{1 - G(p_{-1})\}\right] < 1,$$
  formalized in `Papers.arxiv_2406_00831.thm_kappa3_special_part2_repaired` (`Papers/arxiv_2406_00831/KappaThreeSpecial2.lean`). Moreover, both fixed-point equivalences in `Theorem~\ref{thm:kappa=3_special}` part `(2)` (`thm_kappa3_special_part2_iff`) and `Corollary~\ref{cor_1}` (`cor_1`, covering $\chi = \delta_2$ and $\chi = \mathrm{Poisson}(2)$) hold verbatim as stated in the paper under standard Lean axioms.

---

### 3. Numerical Contraction Values $E_{i,j}$ in §5.1 Tables `\ref{kappa=3_Poisson_11}` and `\ref{regular_kappa=3_11}` (lines 550, 560, 700)

- **Compiled statement**: In the worked calculation of §5.1 (line 550) and row 2 of Table `\ref{kappa=3_Poisson_11}` (line 560), for $\kappa = 3$, $\chi = \mathrm{Poisson}(5)$, and $(p_{-1}, p_0, p_1) = (0.35, 0.30, 0.35)$, the paper lists $E_{1,1} \approx 0.68$, $E_{1,2} \approx 0.773$, $E_{2,1} \approx 0.749$, and $E_{2,2} \approx 0.851$ (all $< 1$); similarly, row 1 of Table `\ref{regular_kappa=3_11}` (line 700) for the $5$-regular tree $\chi = \delta_5$ at $(p_{-1}, p_0, p_1) = (0.34, 0.32, 0.34)$ lists $E_{1,1} \approx 0.901$, $E_{1,2} \approx 0.950$, $E_{2,1} \approx 0.884$, and $E_{2,2} \approx 0.932$ (all $< 1$).
- **Observation and verification**: Evaluating the compiled expression `\eqref{E_{i,j}_defn}` (`kappa3E`) rigorously shows that $E_{i,j} > 1$ for every $(i, j) \in \{1, 2\}^2$ in both configurations; see `Papers.arxiv_2406_00831.kappa3_poisson_5_35_E_gt_one` and `Papers.arxiv_2406_00831.kappa3_dirac_5_34_E_gt_one` (`Papers/arxiv_2406_00831/KappaThreeWitnesses.lean`). `Theorem~\ref{thm:kappa=3}` itself holds verbatim as stated (`Papers.arxiv_2406_00831.thm_kappa3` in `Papers/arxiv_2406_00831/KappaThreeContraction.lean`) and is verified non-vacuous on intended-domain parameters such as the $10$-regular tree $\chi = \delta_{10}$ at $(p_{-1}, p_0, p_1) = (0.35, 0.30, 0.35)$, where every $E_{i,j} < 1$ and $d_{i,j} = 0$ (`Papers.arxiv_2406_00831.kappa3_dirac_10_35_drawProb_zero` in `Papers/arxiv_2406_00831/KappaThreeWitnesses.lean`).

## Source & Attribution

- **Title**: *Percolation games on rooted, edge-weighted random trees*
- **Author(s)**: Sayar Karmakar, Moumanti Podder, Souvik Roy, Soumyarup Sadhukhan
- **Copyright**: Copyright © 2024 Sayar Karmakar, Moumanti Podder, Souvik Roy, Soumyarup Sadhukhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00831 (`arXiv:2406.00831v1` / `arXiv:2406.00831v1`, submitted `2024-06-02`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes the mathematical definitions, lemmas, theorems, corollaries, and analytical remarks of `arXiv:2406.00831v1` inside `namespace Papers.arxiv_2406_00831`, exported via `Papers/arxiv_2406_00831.lean`.

- **Canonical shared carriers**:
  - Rooted Galton–Watson trees on the Ulam–Harris space `List ℕ → ℕ` (`ProbabilityTheory.gwTreeMeasure`, `ulamHarrisAliveSet`, `ulamHarrisShift`, `gwExtinctionProb`, `HasInfiniteUlamHarrisRay`) from `PaperLib.Probability.BranchingProcess.{UlamHarrisTree,TreeMeasure,Extinction}`.
  - Probability generating functions (`TauCeti.Probability.pgf`) and offspring laws (`ProbabilityTheory.binomial`, `ProbabilityTheory.poissonMeasure`, `TauCeti.Probability.negativeBinomialMeasure`, `Measure.dirac`) from `Mathlib` and `TauCeti`.
  - Non-negative irreducible matrices and Perron–Frobenius spectral bounds (`Matrix.IsIrreducible`, `Matrix.perronRoot`, `Matrix.IsIrreducible.perronRoot_lt_of_rowSum_le_of_exists_lt`) from `PaperLib.LinearAlgebra.Matrix.{PerronPrimitive,Substochastic}`.
- **Simulation boundary & source repairs**: Exploratory R simulation tables in Section 5 reporting floating-point root counts are outside theorem scope, except where rows claim rigorous analytic contraction bounds $E_{i,j} < 1$ under `Theorem~\ref{thm:kappa=3}` (`KappaThreeWitnesses.lean`). Two minor analytical repairs (`Lemma~\ref{lem:max_derivative_leq_1}` at the boundary identity case $\chi = \delta_1, p_0 = 1$, and the inner-step derivative factor in `Theorem~\ref{thm:kappa=3_special}` part `(2)`) are accompanied by compiling counterexamples on the paper's canonical carriers and documented in `## Formalization Notes`.

---

## Module Map & Source Correspondence

| Module (`Papers/arxiv_2406_00831/`) | Compiled TeX Correspondence (`arXiv:2406.00831v1`) | Key Declarations |
|:--- |:--- |:--- |
| `GameDefs.lean` | §3.1: Deterministic two-player capital game $\mathcal{G}(i, j, \kappa, t)[u]$ | `GameTree`, `ValidCapitals`, `capStep`, `PlayOutcome`, `Strategy`, `playTrace`, `winSet`, `lossSet`, `drawSet`, `gameDuration` |
| `GameHorizon.lean` | §6.1: Finite-horizon sets $W^{(n)}_{i,j}, L^{(n)}_{i,j}, D^{(n)}_{i,j}$ & `Lemma~\ref{lem:containment}` (finite horizon) | `winFinSet`, `lossFinSet`, `drawFinSet`, `winFinSet_mono_left`, `winFinSet_antitone_right`, `lossFinSet_antitone_left`, `lossFinSet_mono_right` |
| `GameExhaustion.lean` | §6.1 & §6.5: `Lemma~\ref{lem:compact}`, `Remark~\ref{rem:1}`, `\eqref{eq:compact}`, `Lemma~\ref{lem:containment}` (infinite horizon), `\eqref{exp_time_1}` | `winPrime_eq_empty`, `lossPrime_eq_empty`, `winSet_eq_iUnion_winFinSet`, `lossSet_eq_iUnion_lossFinSet`, `drawSet_eq_iInter_drawFinSet`, `winSet_mono_left`, `lossSet_antitone_left` |
| `GameMeasurability.lean` | §3.1, §6.1 & §6.5: Cylinder measurability of finite- and infinite-horizon outcome sets and `gameDuration` | `measurableSet_root_winFinSet`, `measurableSet_root_winSet`, `measurableSet_root_lossSet`, `measurableSet_root_drawSet`, `measurable_gameDuration` |
| `TreeMeasureBase.lean` | §3.2 & §6.2: Edge-weight law on $\{-1, 0, 1\}$, `gwEdgeWeightedMeasure`, subtree shifts, root-weight invariance | `edgeWeightMeasure`, `gwEdgeWeightedMeasure`, `shiftSubtree`, `eraseRootWeight`, `RootWeightInvariant` |
| `TreeDisintegration.lean` | §6.2: Root–children independence and recursive subtree disintegration | `infinitePi_prod_infinitePi_map_zip`, `gwEdgeWeightedMeasure_map_root_shift`, `gwEdgeWeightedMeasure_map_root_pair` |
| `OneStepRecurrences.lean` | §6.2: One-step generating-function identities for root–child events | `gwEdgeWeightedMeasure_real_forall_child`, `gwEdgeWeightedMeasure_real_exists_child`, `gwEdgeWeightedMeasure_real_forall_child_and`, `gwEdgeWeightedMeasure_real_exists_child_and` |
| `OutcomeProbabilities.lean` | §3.2 & §6.1: Outcome probabilities $w_{i,j}, \ell_{i,j}, d_{i,j}$, finite horizons, `\eqref{eq:limits}` | `winProb`, `lossProb`, `drawProb`, `winFinProb`, `lossFinProb`, `drawFinProb`, `tendsto_winFinProb_winProb`, `tendsto_lossFinProb_lossProb` |
| `GameRecurrences.lean` | §6.2 & §6.3: Exact one-step recurrences `\eqref{recurrence_1}`–`\eqref{recurrence_4}` | `lossFinProb_succ`, `winFinProb_succ`, `lossProb_eq`, `winProb_eq` |
| `FixedPointThm1.lean` | §4 & §6.3: Matrix operators $P, f, g, h$, `Lemma~\ref{lem:monotone_h}`, `Theorem~\ref{thm:1}` | `matS`, `matLE`, `matP`, `matF`, `matG`, `matH`, `matH_monotoneOn`, `thm_1`, `matG_unique_fixed_point_of_matH_unique` |
| `DrawZeroDichotomy.lean` | §4 & §6.4: Zero-draw propagation equivalences `Theorem~\ref{thm:2}` (parts 1–4) | `thm_2_part1`, `thm_2_part2`, `thm_2_part3`, `thm_2_part4`, `thm_2` |
| `ExpectedDurationBase.lean` | §4 & §6.5: Matrix $C$, irreducibility, `Theorem~\ref{thm:perron_frobenius}`, `\eqref{spec_radius_bound}` | `alphaCap`, `betaCap`, `cEntry`, `cMatrix`, `expectedGameDuration`, `cMatrix_isIrreducible`, `perronRoot_cMatrix_lt_one` |
| `ExpectedDurationThm3.lean` | §4 & §6.5: Exponential tail of `drawFinProb`, `Theorem~\ref{thm:3}`, `Remark~\ref{rem:thm_3}` | `thm_3`, `rem_thm_3`, `diracOne_expectedGameDuration_lt_top` |
| `KappaTwoBase.lean` | §6.6: Scalar maps $g, h$ for $\kappa = 2$, counterexample & repair for `Lemma~\ref{lem:max_derivative_leq_1}`, $\{0, d\}$ law | `gKappa2`, `hKappa2`, `lem_max_derivative_leq_1_counterexample`, `lem_max_derivative_leq_1_repaired`, `twoPointOffspringMeasure` |
| `KappaTwoNegBinomial.lean` | §4 & §6.6.3: Negative binomial phase transition (`Theorem~\ref{thm:kappa=2}` part 3) & geometric remark ($r = 1$) | `thm_kappa2_negBinomial`, `rem_kappa2_geometric_drawProb_zero` |
| `KappaTwoExamples.lean` | §4 & §6.6.1–§6.6.4: Binomial, Poisson, and $\{0, d\}$ phase transitions & combined `Theorem~\ref{thm:kappa=2}` | `thm_kappa2_binomial`, `thm_kappa2_poisson`, `thm_kappa2_zeroD`, `thm_kappa2` |
| `KappaThreeBoundary.lean` | §4 (lines 268–275): Reduction of $\kappa = 3, p_{-1} = 0$ to $\kappa = 2$ and strict positivity corollaries | `kappa3_pm1_zero_drawProb_22_eq`, `kappa3_p1_zero_drawProb_11_eq`, `kappa3_pm1_zero_binomial_pos`, `kappa3_pm1_zero_poisson_pos`, `kappa3_pm1_zero_negBinomial_pos`, `kappa3_pm1_zero_zeroD_pos` |
| `KappaThreeBounds.lean` | §4 & §6.7.1: Box endpoints $A_{i,j} \le \ell_{i,j}$, $1 - w_{i,j} \le B_{i,j}$, and `kappa3E` (`\eqref{E_{i,j}_defn}`) | `kappa3A11`–`kappa3B22`, `kappa3f1`, `kappa3f2`, `kappa3E`, `kappa3_bounds` |
| `KappaThreeContraction.lean` | §4 & §6.7.2: Box contraction estimate and `Theorem~\ref{thm:kappa=3}` | `matH_l1_contraction_box`, `thm_kappa3` |
| `KappaThreeSpecial1.lean` | §4 & §6.7.3: $2$-regular tree with geometric-progression weights (`Theorem~\ref{thm:kappa=3_special}` part 1) | `thm_kappa3_special_part1` |
| `KappaThreeSpecial2.lean` | §4, §6.7.4 & §6.8: $p_0 = 0$ equivalences & repaired contraction (`Theorem~\ref{thm:kappa=3_special}` part 2) and `Corollary~\ref{cor_1}` | `kappa3a`, `kappa3b`, `thm_kappa3_special_part2_iff`, `thm_kappa3_special_part2_repaired`, `thm_kappa3_special`, `cor_1` |
| `KappaThreeSpecialCounterexample.lean` | §4 & §6.7.4: Genuine-carrier counterexample to printed derivative bound in `Theorem~\ref{thm:kappa=3_special}` part 2 | `thm_kappa3_special_part2_counterexample` |
| `KappaThreeWitnesses.lean` | §5.1: Rigorous table discrepancy witnesses (`Poisson(5)` and `Dirac(5)`) and `Dirac(10)` non-vacuity witness for `Theorem~\ref{thm:kappa=3}` | `kappa3_poisson_5_35_E_gt_one`, `kappa3_dirac_5_34_E_gt_one`, `kappa3_dirac_10_35_drawProb_zero` |
