# Guaranteed Feasibility in Differentially Private Linearly Constrained Convex Optimization (`arXiv:2409.08364v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Guaranteed Feasibility in Differentially Private Linearly Constrained Convex Optimization* (`arXiv:2409.08364v1`), formalizing the privacy mechanism, guaranteed feasibility and solution-attainment theorems, expected objective-gap accuracy bounds via Hoffman perturbation theory and Slater margins, and constrained Markov decision process (CMDP) policy-synthesis application.

## Formalization Notes

The notes below record mathematical statement discrepancies observed while formalizing Alexander Benvenuti, Brendan Bialy, Miriam Dennis, and Matthew Hale, *Guaranteed Feasibility in Differentially Private Linearly Constrained Convex Optimization* (`arXiv:2409.08364v1`, the source archive). For each item, we cite the compiled LaTeX source location, describe the discrepancy, reference a compiling Lean counterexample on concrete intended-domain objects in [`Counterexamples.lean`](Papers/arxiv_2409_08364/Counterexamples.lean), and record the repaired formalization.

---

### 1. Lemma 2: Scale Condition `\sigma \ge k / \varepsilon`

- **Source location (`arXiv:2409.08364v1`)**: `ACC/LCSS/3-Private_Constraints.tex:38-49` (Lemma 2).
- **Note**: Lemma 2 asserts that for `\varepsilon > 0`, `\delta \in (0, 1/2]`, and truncation radius
  $$s = \frac{k}{\varepsilon}\log\left(\frac{m(e^\varepsilon - 1)}{\delta} + 1\right),$$
  the truncated Laplace mechanism `\mathcal{L}_T(\sigma, [-s, s])^m` is `(\varepsilon, \delta)`-differentially private whenever `\sigma \ge k / \varepsilon`. When `\sigma > k / \varepsilon` while `s` remains fixed at the `\sigma = k / \varepsilon` formula, enlarging `\sigma` flattens the density inside `[-s, s]` and increases the probability mass on the non-overlapping tail strip `[-s, -s + k)`, which can exceed `\delta`.
- **Counterexample in Lean**: `Papers.arxiv_2409_08364.lem2_large_scale_not_dp` in [`Counterexamples.lean`](Papers/arxiv_2409_08364/Counterexamples.lean) (and `InformationTheory.not_isApproxIndistinguishable_truncatedLaplaceMeasure_large_scale` in [`PaperLib/InformationTheory/DifferentialPrivacy/TruncatedLaplace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/TruncatedLaplace.lean)) proves that for `m = 1`, `k = 1`, `\varepsilon = 1`, `\delta = 1/10`, and `s = \log(10(e - 1) + 1)`, choosing `\sigma = 100 > k/\varepsilon = 1` violates `(1, 1/10)`-differential privacy because the non-overlapping boundary interval `[-s, 1 - s)` carries mass exceeding `97 / 600 > 1 / 10`.
- **Amended formalization**: `Papers.arxiv_2409_08364.truncatedLaplaceMechanism_dp` in [`ProblemSetup.lean`](Papers/arxiv_2409_08364/ProblemSetup.lean) (via `isApproxIndistinguishable_truncatedLaplacePiMeasure_of_card_le`) states the theorem with the exact calibrated scale `\sigma = k / \varepsilon` (as used in Algorithm 1, line 1), proving `(\varepsilon, \delta/(2m))`-differential privacy and hence `(\varepsilon, \delta)`-differential privacy.

---

### 2. Theorem 1: `\delta = 0` Boundary and Shared Zero-Entry Support

- **Source locations (`arXiv:2409.08364v1`)**: `ACC/LCSS/3-Private_Constraints.tex:211-212` (Theorem 1), `ACC/LCSS/3-Private_Constraints.tex:6-11,148-156` (Algorithm 1), and `ACC/LCSS/5-Appendix.tex:7-14` (Appendix § A, Proof of Theorem 1).
- **Discrepancy (a) — `\delta = 0`**: Theorem 1 quantifies `\delta \in [0, 1/2)`, including `\delta = 0`. In Algorithm 1, the truncation radius
  $$s_i = \frac{k}{\varepsilon}\log\left(\frac{n_i^0(e^\varepsilon - 1)}{\delta} + 1\right)$$
  divides by `\delta`, which is undefined at `\delta = 0`. More fundamentally, any bounded-support shifted-and-clamped truncated Laplace perturbation on bounded intervals of positive length cannot achieve `(\varepsilon, 0)`-differential privacy, because adjacent inputs produce shifted supports with a non-empty boundary strip carrying positive probability under one output law and zero probability under the other.
- **Discrepancy (b) — shared zero support**: Algorithm 1 leaves zero entries `a_{i,j} = 0` unchanged (`0`) and perturbs only nonzero entries (`\tilde{a}^0_{i,j}`), reflecting the discussion in `ACC/LCSS/3-Private_Constraints.tex:6-11` that zero entries correspond to publicly absent couplings. This condition is omitted from the formal statement of Theorem 1: if an adjacent pair `A, A'` differs at an entry that is `0` in `A` and nonzero in `A'`, the mechanism assigns probability `1` to `M_{i,j} = 0` under `A` and probability `0` under `A'`, violating `(\varepsilon, \delta)`-differential privacy for every `\delta < 1/2`.
- **Counterexamples in Lean** ([`Counterexamples.lean`](Papers/arxiv_2409_08364/Counterexamples.lean)):
  - `thm1_algorithm1_delta_zero_eq_zero`: verifies that Algorithm 1's literal formula collapses to the zero measure at `\delta = 0` whenever `A` has a nonzero entry (due to division by `0` in `s_i`).
  - `thm1_no_bounded_mechanism_delta_zero`: on the concrete family `err2Fam = {[[1]], [[2]]}` with `b = [4]` (satisfying Assumptions 1–3, shared zero support, and `matrixAdjacent 1`), proves that no shifted-and-clamped truncated Laplace mechanism with positive scale `\sigma > 0` and finite radius `s > 0` satisfies `(\varepsilon, 0)`-indistinguishability for any `\varepsilon > 0`.
  - `thm1_without_sameZeroSupport_not_dp`: on `err2SuppFam = {[[0]], [[1]]}` with `b = [2]` (satisfying Assumptions 1–3 and `matrixAdjacent 1`, but differing in zero support), proves that `privatizeMatrixMeasure` violates `(\varepsilon, \delta)`-indistinguishability for all `k > 0`, `\varepsilon > 0`, and `\delta \in (0, 1/2)`.
- **Amended formalization**: `algorithm1_privacy`, `algorithm1_solution_privacy`, and `algorithm1_privacy_of_rowNonzeroCount_eq` in [`PrivateMechanism.lean`](Papers/arxiv_2409_08364/PrivateMechanism.lean) require `0 < \delta`, `\delta < 1/2`, and either `SameZeroSupport A A'` or `∀ i, rowNonzeroCount A i = rowNonzeroCount A' i` (which under `matrixAdjacent` implies `SameZeroSupport A A'` via `sameZeroSupport_of_matrixAdjacent_of_rowNonzeroCount_eq`).

---

### 3. Assumption 3, Theorem 2, and Appendix § B: Omitted `x \ge 0`, Closure `\bar{A} \in \overline{\mathscr{A}}`, and Compactness

- **Source locations (`arXiv:2409.08364v1`)**: `ACC/LCSS/3-Private_Constraints.tex:94-96` (Assumption 3), `ACC/LCSS/3-Private_Constraints.tex:312-315` (Theorem 2), and `ACC/LCSS/5-Appendix.tex:40-49` (Appendix § B, Proof of Theorem 2).
- **Discrepancy (a) — omitted nonnegativity `x \ge 0`**: Problems `(P)` and `(DP-P)` constrain `x \ge 0` in addition to `A x \le b`, yet Assumption 3 states only `S = \bigcap_{A \in \mathscr{A}} \{x : A x \le b\} \ne \emptyset` (`HasCommonHalfspaceFeasible`) and Appendix § B asserts `\{x : \bar{A} x \le b\} = \bigcap_{A \in \mathscr{A}} \{x : A x \le b\}` without `x \ge 0`. Without `x \ge 0`, taking the entrywise supremum `\bar{A}` can destroy intersections of half-spaces in both directions: the common intersection of `\{x : A x \le b\}` can be empty while `\{x : \bar{A} x \le b\}` is nonempty, and conversely `S` can be nonempty (via vectors with negative coordinates) while `(DP-P)` has empty nonnegative feasible set.
- **Discrepancy (b) — closure `\bar{A} \in \overline{\mathscr{A}}`**: Even when `x \ge 0` is included in Assumption 3 (`HasCommonPrimalFeasible`), Appendix § B's reverse implication (`x \in \bigcap_{A \in \mathscr{A}} \{z \ge 0 : A z \le b\} \implies x \in \{z \ge 0 : \bar{A} z \le b\}`) does not hold for general bounded families `\mathscr{A}` (e.g., finite or non-rectangular families where different rows or columns attain their suprema at different matrices in `\mathscr{A}` so `\bar{A} \notin \overline{\mathscr{A}}`).
- **Discrepancy (c) — compactness for optimal attainment**: The prose immediately following Theorem 2 (`3-Private_Constraints.tex:327`) states that a privatized optimal solution `\tilde{x}^*` always exists, whereas Assumptions 1–3 do not ensure boundedness of the feasible region of `(P)` or `(DP-P)`.
- **Counterexamples in Lean** ([`Counterexamples.lean`](Papers/arxiv_2409_08364/Counterexamples.lean)):
  - `appendixB_intersection_fails_without_nonneg`: for `appBFam = {[[-1]], [[1]]}` and `b = [-1]`, proves `\bigcap_{A \in \mathscr{A}} \{x : A x \le b\} = \emptyset` while `\{x : \bar{A} x \le b\} = (-\infty, -1]` is nonempty.
  - `thm2_infeasible_without_nonneg`: on `err3Fam = {err3Mat0, err3Mat1}` (`3 × 2`) with `err3Rhs = (-1, 1, 4)`, verifies Assumptions 1–2, literal Assumption 3 (`HasCommonHalfspaceFeasible` at `(0, -2)`), shared zero support, compact nonempty nominal feasible set `primalFeasibleSet err3Mat0 err3Rhs`, and `\bar{A} \in \mathscr{A}`, yet `perturbMatrix err3Mat0 \bar{A} 1 1 (1/4) 0 = err3Mat1` has empty nonnegative feasible set `primalFeasibleSet _ err3Rhs = \emptyset`.
  - `thm2_infeasible_without_closure`: on `err3ClosedFam = {err3Closed0, err3Closed1}` with `err3ClosedRhs = (-1, 4, 4)`, verifies Assumptions 1–2, repaired common primal feasibility (`HasCommonPrimalFeasible` at `(2, 2)`), and compact nonempty nominal feasible set, yet `\bar{A} \notin \overline{\mathscr{A}}` and `(DP-P)` at `Z = 0` is infeasible.
  - `thm2_unoptimal_without_compactness`: on `A = [[-1]]`, `b = [-1]`, `g(x) = x_0`, proves that `(DP-P)` is nonempty and satisfies all non-compactness hypotheses while `primalOptimalSet` is empty.
- **Repaired formalization** ([`PrivateMechanism.lean`](Papers/arxiv_2409_08364/PrivateMechanism.lean)):
  - `primalFeasibleSet_privatized_subset_original` proves unconditionally that `primalFeasibleSet \tilde{A} b ⊆ primalFeasibleSet A b`.
  - `primalFeasibleSet_supremumMatrix_eq_iInter` establishes `primalFeasibleSet \bar{A} b = \bigcap_{A \in \mathscr{A}} primalFeasibleSet A b` under `supremumMatrix 𝒜 ∈ closure 𝒜`.
  - `privatizedProblem_feasible_and_subset` proves nonemptiness and containment from `(primalFeasibleSet \bar{A} b).Nonempty`; `privatizedProblem_feasible_and_attained` and `privatizedProblem_feasible_and_attained_of_commonPrimalFeasible` additionally establish attainment of `\tilde{x}^*` assuming `IsCompact (primalFeasibleSet A b)`.

---

### 4. Theorem 3 and Appendix § C: Augmented Hoffman Constant `H_{2,2}([\tilde{A}; -I_n])` and Moment Algebra

- **Source locations (`arXiv:2409.08364v1`)**: `ACC/LCSS/4-Accuracy.tex:109-125` (Theorem 3) and `ACC/LCSS/5-Appendix.tex:143-228` (Appendix § C, Proof of Theorem 3).
- **Discrepancy (a) — Hoffman constant `H_{2,2}(A)` on `F(A)` vs perturbed augmented matrix `[\tilde{A}; -I_n]`**: Theorem 3 bounds the expected objective gap by
  $$\mathbb{E}[|g(x^*) - g(\tilde{x}^*)|] \le L \|\bar{x}\|_2 H_{2,2}(A) \xi,$$
  where `H_{2,2}(A)` is the Hoffman constant of `F(A) = \{x \in \mathbb{R}^n : A x \le b\}` alone and `\bar{x} \in \arg\max_{x \in F(A)} \|x\|_2`. In the proof (`5-Appendix.tex:143-150`), Lemma 4 is invoked to project a point `x^*` feasible for `(P)` onto the privatized feasible set of `(DP-P)` (and the resulting perturbation bound `H_{2,2}(A)` in `4-Accuracy.tex:114` omits both the sign-flip onto the target system `\tilde{A}` and the nonnegativity constraints `-I_n x \le 0`). Because changing `A` to `\tilde{A}` and intersecting with `x \ge 0` can create nearly antiparallel active rows with an arbitrarily large Hoffman constant for `[\tilde{A}; -I_n]` even while `H_{2,2}(A)` is small and `\|A - \bar{A}\|_F` is arbitrarily tiny, the literal bound with `H_{2,2}(A)` does not hold in general.
- **Discrepancy (b) — Appendix § C moment expansion (`5-Appendix.tex:195-214`)**: In bounding `\sqrt{\mathrm{Tr}(\mathbb{E}[Z^T Z])}`, Appendix § C sets the second moment of each truncated Laplace variable `\eta_{i,j}` to `2(k/\varepsilon)^2`, whereas truncation strictly decreases the second moment below `2(k/\varepsilon)^2` for finite `s_i > 0`; it also writes `\mathbb{E}[(Z^T Z)_{i,i}] = 2 n_i^0 (k/\varepsilon)^2 + \sum_{j=1}^{n_i^0} s_j^2` (mixing row indices and column indices in `Z^T Z \in \mathbb{R}^{n \times n}`) and sums `m` copies to `\sum_{j=1}^m (2 m (k/\varepsilon)^2 n_j^0 + n_j^0 s_j^2)`. The resulting weakened bound `\xi^2` in the definition of `\xi` remains true (and is in fact strictly conservative relative to the sharp second-moment bound `\sum_{i=1}^m (2(k/\varepsilon)^2 n_i^0 + n_i^0 s_i^2)`).
- **Counterexamples in Lean** ([`Counterexamples.lean`](Papers/arxiv_2409_08364/Counterexamples.lean)):
  - `thm3_unrepaired_hoffman_bound_fails`: constructs `err4Fam = {err4MatA, err4MatAbar}` (`3 × 2`), `err4Rhs = (0, 1, 1)`, and `err4Obj(x) = x_1` (`L = 1`) satisfying Assumptions 1–4, `HasCommonPrimalFeasible`, compactness, `SameZeroSupport`, and `\bar{A} \in \mathscr{A}`, with `x^* = (0, 1)`, `\bar{x} = (-2, 1)` (`\|\bar{x}\|_2 = \sqrt{5} \le 3`), `H_{2,2}(A) \le 4`, and `\xi = \|A - \bar{A}\|_F = 1 / 50`, so the literal Theorem 3 RHS is at most `6 / 25`; yet for every measurable optimal selector `\tilde{x}(Z)` of `(DP-P)`, `\mathbb{E}[|g(x^*) - g(\tilde{x}(Z))|] > 99 / 100 > 6 / 25`.
  - `appendixC_moment_strict_ineq`: proves strict inequality `<` for both the single-entry shifted truncated Laplace second moment and the expected squared Frobenius norm on a concrete `2 × 1` matrix relative to the Appendix § C expressions.
- **Repaired formalization** ([`AccuracyBounds.lean`](Papers/arxiv_2409_08364/AccuracyBounds.lean)):
  - `integral_sq_perturbMatrix_sub_le` and `integral_frobeniusNorm_perturb_sub_le_xi` prove the sharp second-moment bound and its weakening to `xiBound`.
  - `expected_objective_gap_le_of_hoffmanBound`, `expected_objective_gap_le_of_hoffmanBound_halfspace`, and `expected_objective_gap_privatizeMatrixMeasure_le_of_hoffmanBound` prove Theorem 3 under any uniform bound `H_sup` on the augmented perturbed Hoffman constant `hoffmanConstant (augConstraintMatrix \tilde{A})` (replacing `[A]` by `[\tilde{A}; -I_n]`).
  - `expected_objective_gap_le_of_slaterMargin` provides an alternative Hoffman-free accuracy bound requiring only a uniform Slater margin `\eta > 0` for `supremumMatrix 𝒜`.

## Source & Attribution

- **Title**: *Guaranteed Feasibility in Differentially Private Linearly Constrained Convex Optimization*
- **Author(s)**: Alexander Benvenuti, Brendan Bialy, Miriam Dennis, Matthew Hale
- **Copyright**: Copyright © 2024 Alexander Benvenuti, Brendan Bialy, Miriam Dennis, Matthew Hale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.08364 (`arXiv:2409.08364v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, proofs, instantiations, and counterexamples in `Papers.arxiv_2409_08364` and its supporting library modules compile with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms.

- **Amended hypotheses and sharp statements**: Four mathematical statements in `arXiv:2409.08364v1` require corrected or additional hypotheses to hold as written (Lemma 2 scale equality `\sigma = k / \varepsilon`, Theorem 1 `\delta \in (0, 1/2)` and shared zero-entry support, Assumption 3/Theorem 2 nonnegativity `x \ge 0` together with `\bar{A} \in \overline{\mathscr{A}}` and compactness, and Theorem 3 augmented Hoffman constant `H_{2,2}([\tilde{A}; -I_n])` / Slater margin plus the Appendix § C moment factor correction). Both the sharp amended theorems and compiling counterexamples to the unamended formulations are formalized in full; see [Formalization Notes](#formalization-notes) and [`Counterexamples.lean`](Papers/arxiv_2409_08364/Counterexamples.lean).
- **Out-of-scope empirical content**: The Monte Carlo simulation runs and numerical performance curves in `main.tex:372-373` and `Figures/MDP_COP.tex` (reporting empirical cost-of-privacy averages over 100 samples for `\varepsilon \in [0.01, 5]`), as well as Section 6 conclusion prose (`main.tex:416-423`), are empirical/narrative commentary and out of scope, while the exact mathematical `6 × 6` gridworld CMDP of Section 5 and Figure 1 (`Figures/safety_MDP_grid.tex` / `Figures/gridworld.pdf`) is formalized in [`CmdpApplication.lean`](Papers/arxiv_2409_08364/CmdpApplication.lean). Commented-out LaTeX draft passages in the source are excluded.

## Paper-to-Module Mapping

### Umbrella Entrypoint

- [`Papers/arxiv_2409_08364.lean`](Papers/arxiv_2409_08364/): re-exports all five modules of `Papers.arxiv_2409_08364`.

### Formalized Paper Modules (`namespace Papers.arxiv_2409_08364`)

| Source Section / Statement | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 (`ACC/LCSS/2-Prelims.tex`): Problem `(P)`, Assumptions 1–2, Remark 1, Definitions 1–2, Lemmas 1–4, Assumption 3, Assumption 4 | [`ProblemSetup.lean`](Papers/arxiv_2409_08364/ProblemSetup.lean) | `halfspaceRegion`, `primalFeasibleSet`, `primalOptimalSet`, `IsBoundedMatrixFamily`, `supremumMatrix`, `HasNonemptyInteriorFeasible`, `HasCommonHalfspaceFeasible`, `HasCommonPrimalFeasible`, `IsLipschitzConcaveOn`, `interior_halfspacePolyhedron_eq_empty_of_opposite_row`, `equality_perturbation_infeasible`, `vecAdjacent`, `matrixAdjacent`, `IsVecDP`, `IsMatDP`, `postProcessing_dp`, `truncatedLaplaceMechanism_dp`, `parallelComposition_dp`, `hoffmanPerturbationBound` |
| §3 (`ACC/LCSS/3-Private_Constraints.tex`) & §A–B (`5-Appendix.tex`): perturbed-entry definitions (`\tilde{a}^0_{i,j}`, `\tilde{a}_{i,j}`), Algorithm 1, Problem `(DP-P)`, Theorem 1, Theorem 2 | [`PrivateMechanism.lean`](Papers/arxiv_2409_08364/PrivateMechanism.lean) | `rowNonzeroCount`, `SameZeroSupport`, `rowTruncationRadius`, `perturbMatrixRaw`, `perturbMatrix`, `noiseSupportBox`, `noiseMatrixMeasure`, `privatizeMatrixMeasure`, `algorithm1_privacy`, `algorithm1_solution_privacy`, `algorithm1_privacy_of_rowNonzeroCount_eq`, `primalFeasibleSet_privatized_subset_original`, `primalFeasibleSet_supremumMatrix_eq_iInter`, `privatizedProblem_feasible_and_subset`, `privatizedProblem_feasible_and_attained`, `privatizedProblem_feasible_and_attained_of_commonPrimalFeasible` |
| §3–4 (`3-Private_Constraints.tex:221-226`, `4-Accuracy.tex`) & §C (`5-Appendix.tex`): accuracy factor `\xi`, norm maximizer `\bar{x}`, Frobenius deviation bounds, Theorem 3 | [`AccuracyBounds.lean`](Papers/arxiv_2409_08364/AccuracyBounds.lean) | `frobeniusNorm`, `mulVec_norm_le_frobeniusNorm_mul_euclNorm`, `xiBound`, `integral_sq_perturbMatrix_sub_le`, `integral_frobeniusNorm_perturb_sub_le_xi`, `augConstraintMatrix`, `augConstraintRhs`, `objective_gap_le_of_hoffmanBound`, `expected_objective_gap_le_of_hoffmanBound`, `expected_objective_gap_le_of_hoffmanBound_halfspace`, `expected_objective_gap_privatizeMatrixMeasure_le_of_hoffmanBound`, `expected_objective_gap_le_of_slaterMargin` |
| §5 (`main.tex:193-358`, `Figures/safety_MDP_grid.tex`): CMDP definition, Problem `(MDP-D)`, policy extraction, hazard matrix, cost of privacy, `6 × 6` gridworld & `2 × 2` witness | [`CmdpApplication.lean`](Papers/arxiv_2409_08364/CmdpApplication.lean) | `ConstrainedMDP`, `cmdpOccupancySet`, `cmdpPrivateOccupancySet`, `cmdpConstraintMatrixFin`, `isLipschitzConcaveOn_cmdpObjectiveFin`, `policyFromOccupancy`, `sum_cmdpOccupancyFlow_mul_eq_randPolicyValue`, `cmdpObjective_eq_randPolicyValue`, `cmdpCost_le_of_mem_cmdpOccupancySet`, `hazardCostMatrix`, `costOfPrivacyPercent`, `cmdpPrivatize_dp`, `cmdpPrivatize_policy_dp`, `cmdpPrivatized_feasible_and_attained`, `gridworldCMDPFin`, `gridworldCMDPFin_privatize_dp`, `gridworldCMDPFin_privatized_feasible_and_attained`, `witness_algorithm1_privacy`, `witness_privatizedProblem_feasible_and_attained`, `witness_expected_objective_gap_le_of_slaterMargin` |
| Compiled counterexamples to unamended statements | [`Counterexamples.lean`](Papers/arxiv_2409_08364/Counterexamples.lean) | `lem2_large_scale_not_dp`, `thm1_algorithm1_delta_zero_eq_zero`, `thm1_no_bounded_mechanism_delta_zero`, `thm1_without_sameZeroSupport_not_dp`, `appendixB_intersection_fails_without_nonneg`, `thm2_infeasible_without_nonneg`, `thm2_infeasible_without_closure`, `thm2_unoptimal_without_compactness`, `thm3_unrepaired_hoffman_bound_fails`, `appendixC_moment_strict_ineq` |

### Reusable Supporting Library Modules

- [`PaperLib/Probability/Distributions/TruncatedLaplace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/TruncatedLaplace.lean): truncated Laplace density, product measure `truncatedLaplacePiMeasure`, interval probabilities, zero mean, and truncated second-moment bounds (`< 2 * σ ^ 2`).
- [`PaperLib/InformationTheory/DifferentialPrivacy/TruncatedLaplace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/TruncatedLaplace.lean): coordinatewise adjacency (`CoordinateAdj`), disjoint-block parallel composition (`isApproxIndistinguishable_pi_of_disjoint`), calibrated truncated Laplace `(\varepsilon, \delta)`-indistinguishability, and large-scale failure witness.
- [`PaperLib/Optimization/Convex/HoffmanConstant.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/HoffmanConstant.lean): Hoffman surjective index sets, subset moduli, exact Hoffman constant `H_{2,2}(A)` (`hoffmanConstant`), and Hoffman error/perturbation bounds (`hoffman_error_bound`, `hoffman_perturbation_bound`).
- [`PaperLib/Probability/Decision/MarkovDecisionProcess/LinearProgramming.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Decision/MarkovDecisionProcess/LinearProgramming.lean): Bellman occupancy flows and randomized policy return equivalence (`IsBellmanOccupancyFlow`, `randPolicyValue`, `sum_policy_occupancy_mul_reward_eq`).

## Building

```bash
lake build
```
