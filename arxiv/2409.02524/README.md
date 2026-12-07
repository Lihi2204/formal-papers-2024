# Formalization of `arXiv:2409.02524v2`: Enforcing Katz and PageRank Centrality Measures in Complex Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Enforcing Katz and PageRank Centrality Measures in Complex Networks*
- **Author(s)**: Stefano Cipolla, Fabio Durastante, Beatrice Meini
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.02524 (`arXiv:2409.02524v2`); arXiv physics.soc-ph (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

This project formalizes all mathematical definitions, feasibility theorems, norm lower bounds,
quadratic programming (QP) reformulations, rank-correlation measures, and regularized Schur
complement conditioning results from `enforcingcentralities.tex`
(`arXiv:2409.02524v2`) inside `namespace Papers.arxiv_2409_02524`, verified entirely **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, building
on Mathlib, PaperLib, and allowlisted megatheorems from TauCeti (Perron–Frobenius theory).

- **Formalized coverage**:
  - Sections 1.1 & 2 (`Defs.lean`): graph sparsity pattern subspaces $\mathbb{S}(M)$, Frobenius
    and entrywise/operator $\ell^1/\ell_\infty$ norms, Katz centrality $\boldsymbol{\mu}$, and
    PageRank centrality $\boldsymbol{\pi}$.
  - Section 3 (`Katz.lean`): Katz enforcement problem (`eq:Katz_1_alpha_beta`), linear-system
    equivalence (`eq:Katz_1_alpha_1`), constructive feasible perturbation and spectral radius
    preservation (Proposition 3.1, `\label{pro:feasibility-conditions}`, and the irreducible
    corollary immediately following it), exact pattern feasibility criterion + Remark 1
    (`\label{remark:generalpattern}`) counterexample, and perturbation lower bounds
    (Proposition 3.2, `\label{prop:bound_delta}`).
  - Section 3.1 (`KatzQP.lean`): Kronecker vectorization (`eq:p1katz_ref`), pattern projection
    `P_M` (`eq:p1katz_ref2`), shifted nonnegative QP (`eq:QP1`), standard convex block QP
    (`eq:p1katz_standard_form_L1_Final`, `eq:Katz_QP_Formulation_Blocks`) with global-minimizer
    equivalence, and symmetric lower-triangular variable reduction (Remark 2).
  - Section 4 (`PageRank.lean`): PageRank enforcement problem (`eq:Pagerank_complete`),
    row-sum invariance of $D$, singular irreducible M-matrix and group-inverse structure,
    constructive feasibility (Proposition 4.1, `\label{pro:feasibility-conditions-PR}`, and
    generalized-pattern Remark 3), stochastic shift-and-scale interpretability
    (Proposition 4.2, `\label{pro:interpretability}`, `eq:hatPPR`, Remark 4 `\label{rema:r_hat}`),
    and PageRank perturbation lower bounds (Proposition 4.3).
  - Section 4.1 (`PageRankQP.lean`): commutation matrix $K$ and vectorized PageRank QP
    (`eq:pagerank_ref`), diagonal/off-diagonal coordinate partition $\mathcal{F}/\mathcal{C}$
    (`eq:pagerank_vec`), shifted nonnegative formulation (`eq:QP1_PR`), standard convex block QP
    (`eq:p1PR_standard_form_Final`, `eq:PR_QP_formulation_Blocks`), global-minimizer equivalence,
    and a concrete `Fin 3` joint witness.
  - Sections 5.2 & 5.4 (`KendallAndIPM.lean`): Kendall's $\tau$ rank correlation (`eq:kendall-tau`,
    via `Papers.arxiv_2409_02524.kendallTauB`) and the PS-IPM primal-dual regularized Schur complement
    $S_{\rho,\delta} = L(Q + \Theta^{-1} + \rho I)^{-1}L^T + \delta I$ (`eq:schur_IPM`): symmetry,
    positive definiteness, invertibility, and uniform eigenvalue/conditioning bounds independent of
    the active-set diagonal $\Theta^{-1} \ge 0$.
  - Section 4 Example, Counterexamples & Joint Witnesses (`ExamplesAndErrata.lean`): explicit
    path-graph computations and disproofs for Example 1 (`\label{example:negative}`), sharpness
    witness for strict positivity in Proposition 4.1 (`\label{pro:feasibility-conditions-PR}`),
    counterexamples for Remark 3, Proposition 4.3, and `eq:pagerank_ref`, and joint non-vacuity
    witnesses for the main Katz and PageRank feasibility/bound/QP results.
- **Empirical / non-formalized content**: Sections 5.1, 5.3, 5.5, and 5.6 report empirical
  numerical experiments on the `SuiteSparse` matrix collection (Tables 1–7, Figures 1–5, and MATLAB
  `chol`/PS-IPM runtime statistics), and Section 6 summarizes conclusions; these empirical numerical
  studies do not contain formal mathematical theorems and are not part of the Lean formalization.
- **Generalizations, sharpness, & minor notation conventions**:
  - Proposition 3.1 (`\label{pro:feasibility-conditions}`) assumes $\rho(A) < 1/\alpha$, even
    though the proof constructs $\Delta \in \mathbb{S}(A)$ and proves $\rho(A + \Delta) < 1/\alpha$
    without referencing $\rho(A)$. `Papers.arxiv_2409_02524.katz_feasibility` establishes all
    feasibility and spectral-radius conclusions without `Matrix.perronRoot A < α⁻¹`, while
    `Papers.arxiv_2409_02524.katz_feasibility_with_orig` retains it when pairing the perturbed
    solution with the unperturbed `katzCentrality α A`.
  - Proposition 4.1 (`\label{pro:feasibility-conditions-PR}`) assumes strict positivity
    $\widehat{\boldsymbol{\pi}} > \mathbf{0}$, which `Papers.arxiv_2409_02524.pageRank_feasibility`
    formalizes directly. `Papers.arxiv_2409_02524.pageRank_feasibility_zero_piHat_counterexample`
    shows that strict positivity is sharp and cannot be relaxed to $\widehat{\boldsymbol{\pi}} \ge
    \mathbf{0}$: on the 2-cycle $A = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ with
    personalization vector $\mathbf{t} = (1/2, 1/2)^T$, $\alpha = 1/2$, and
    $\widehat{\boldsymbol{\pi}} = (1, 0)^T$, no PageRank-feasible perturbation $\Delta$ exists.
  - The Lean code uses `v : ι → ℝ` for the PageRank personalization vector denoted $\mathbf{t}$ in
    `enforcingcentralities.tex` (`arXiv:2409.02524v2`).
  - Minor typographic conventions in `enforcingcentralities.tex` (`arXiv:2409.02524v2`): `eq:QP1`
    has an extra closing parenthesis in $P_M \operatorname{vec}(A))$; `eq:Katz_QP_Formulation_Blocks`
    lists row count $n + 3s_M$ for $L$ and $\mathbf{b}$ where the block sizes give $n + s_M$;
    Section 4.1 writes $\mathbf{x}_{\mathcal{C}} - \mathbf{a}_{\mathcal{C}}$ for
    $\bar{\mathbf{x}}_{\mathcal{C}} - \mathbf{a}_{\mathcal{C}}$ when defining
    $\boldsymbol{\ell}^+, \boldsymbol{\ell}^-$, lists transposed dimensions
    $(s_{M+I} + 2|\mathcal{C}|) \times (2n + |\mathcal{C}|)$ for $L$ in
    `eq:PR_QP_formulation_Blocks`, and writes $i, j \in \mathcal{C}$ for the off-diagonal
    coordinate projection matrix $I_{|\mathcal{C}| \times s_{M+I}}$ (`offDiagPatternSel M`).

## Module Structure

| Module / Document | Contents |
| :--- | :--- |
| [Papers/arxiv_2409_02524.lean](Papers/arxiv_2409_02524/) | Top-level module importing all seven paper leaves |
| [Defs.lean](Papers/arxiv_2409_02524/Defs.lean) | Adjacency patterns, matrix norms, Katz & PageRank centralities (Secs 1.1, 2) |
| [Katz.lean](Papers/arxiv_2409_02524/Katz.lean) | Katz feasibility, constructive witness, pattern condition, norm bounds (Sec 3) |
| [PageRank.lean](Papers/arxiv_2409_02524/PageRank.lean) | PageRank feasibility, M-matrix structure, interpretability, bounds (Sec 4) |
| [KatzQP.lean](Papers/arxiv_2409_02524/KatzQP.lean) | Katz vectorized/shifted/standard QP & symmetric reduction (Sec 3.1) |
| [PageRankQP.lean](Papers/arxiv_2409_02524/PageRankQP.lean) | PageRank vectorized/shifted/standard QP & minimizer equivalence (Sec 4.1) |
| [KendallAndIPM.lean](Papers/arxiv_2409_02524/KendallAndIPM.lean) | Kendall's $\tau$ & PS-IPM Schur complement conditioning (Secs 5.2, 5.4) |
| [ExamplesAndErrata.lean](Papers/arxiv_2409_02524/ExamplesAndErrata.lean) | Sec 4 path-graph example, discrepancy counterexamples & joint witnesses |

## Canonical Building Blocks

The formalization builds directly on canonical Mathlib, TauCeti, and PaperLib carriers rather
than duplicating matrix analysis or graph infrastructure:

- **Mathlib**: `Matrix.IsIrreducible`, `Matrix.rowStochastic`, `Matrix.colStochastic`,
  `Matrix.kronecker` (`⊗ₖ`), `Matrix.hadamard` (`⊙`), `Matrix.vec`,
  `Matrix.frobeniusNormedAddCommGroup`, `Matrix.PosDef`, `Matrix.PosSemidef`, `Seminorm`.
- **TauCeti**: `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible`
  (`Matrix.IsIrreducible.exists_eq_smul_of_mulVec_eq_smul`).
- **PaperLib**: `PaperLib.Analysis.Matrix.SparsityNorm` (`Matrix.entryL1Norm`),
  `PaperLib.Statistics.HighDimensional.RestrictedIsometry` (`Matrix.vecL2Norm`),
  `PaperLib.LinearAlgebra.Matrix.PerronReducible` (`Matrix.perronRoot`),
  `PaperLib.LinearAlgebra.Matrix.Substochastic` (`Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic`,
  `Matrix.isUnit_smul_one_sub_of_perronRoot_lt`), `PaperLib.LinearAlgebra.Matrix.PerronSensitivity`
  (`Matrix.l1OpNorm`, `Matrix.linftyOpNorm`, `Matrix.l1VecNorm`, `Matrix.linftyVecNorm`),
  `PaperLib.LinearAlgebra.Matrix.MMatrix`, `PaperLib.LinearAlgebra.Matrix.SmallGain`, and
  `PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix` (`Matrix.vec3`, `Matrix.fromBlocks3`).

## Key Declarations (`namespace Papers.arxiv_2409_02524`)

- **Centrality & Feasibility**: `katzCentrality`, `googleMatrix`, `pageRankVector`,
  `IsKatzFeasible`, `IsKatzLinearFeasible`, `isKatzFeasible_iff_isKatzLinearFeasible`,
  `katz_feasibility`, `katz_feasibility_with_orig`, `exists_isKatzLinearFeasible_iff`,
  `IsPageRankFeasible`, `pageRank_feasibility`, `pageRank_feasibility_of_pattern`.
- **Interpretability & Norm Bounds**: `diagRatioMin`, `rHat`, `alphaHat`, `pHat`, `gHat`,
  `pageRank_interpretability_neg`, `abs_diagRatioMin_le_of_diag_zero`, `katz_norm_bound_any`,
  `katz_frobenius_bound`, `katz_l1_bound`, `pageRank_diff_identity`, `pageRank_entryL1_bound`,
  `pageRank_l1OpNorm_bound`.
- **QP Formulations & Conditioning**: `IsKatzQPRefFeasible`, `IsKatzStandardQPFeasible`,
  `isMin_katzShiftedObjective_iff_isMin_katzStandardQPObjective`,
  `isKatzLinearFeasible_symmFromLower_iff`, `IsPRQPRefFeasible`, `IsPRStandardQPFeasible`,
  `isMin_prShiftedObjective_iff_isMin_prStandardQPObjective`, `schurIPM`, `schurIPM_posDef`,
  `schurIPM_eigenvalues_mem_Icc`, `schurIPM_eigenvalue_ratio_le`, `kendallTauB`,
  `kendallTauB_katzCentrality_eq_one`, `kendallTauB_pageRankVector_eq_one`.
- **Witnesses & Counterexamples**: `katz_main_results_joint_witness`,
  `pageRank_feasibility_joint_witness`, `prStandardQP_nonempty_witness`,
  `katz_remark_L252_counterexample`, `exampleL614_printed_sigma_disproof`,
  `exampleL614_nonneg_conclusion_disproof`, `pageRank_feasibility_zero_piHat_counterexample`,
  `pageRank_remark_L558_sigma_neg_one_counterexample`, `pageRank_prop_L756_l1OpNorm_counterexample`,
  `pageRankQP_ref_diag_one_counterexample`.

## Formalization Notes

All formalization notes below refer strictly to the compiled TeX source
`enforcingcentralities.tex` (`arXiv:2409.02524v2`). All
formalized repairs and counterexamples are verified in `namespace Papers.arxiv_2409_02524`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Section 3, Remark 1 on arbitrary patterns $\Delta \in \mathbb{S}(M)$ (`\label{remark:generalpattern}`)**:
   - Remark 1 states that Proposition 3.1 (`\label{pro:feasibility-conditions}`) extends verbatim
     to $\Delta \in \mathbb{S}(M)$ for any $M \in \mathbb{R}^{n \times n}$ satisfying $M \ge 0$
     and $M\mathbf{1} > \mathbf{0}$. Without constraining the unperturbed entries outside
     $\mathbb{S}(M)$, this fails even when $\Omega_M \subseteq \Omega_A$ and $\rho(A) < 1/\alpha$.
   - `Papers.arxiv_2409_02524.katz_remark_L252_counterexample` exhibits
     $A = \begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$, $M = I_2$, $\alpha = 1/3$, and
     $\widehat{\boldsymbol{\mu}} = (1, 1)^T$: all hypotheses of Remark 1 hold (with
     `InPattern A M` and `Matrix.perronRoot A < α⁻¹`), yet no feasible $\Delta \in \mathbb{S}(M)$
     exists.
   - `Papers.arxiv_2409_02524.exists_isKatzLinearFeasible_iff` gives the exact necessary and
     sufficient condition $\alpha \sum_{j \notin \mathbb{S}_i(M)} A_{ij} \widehat{\mu}_j \le
     \widehat{\mu}_i - 1$ for every $i$, and `Papers.arxiv_2409_02524.katz_feasibility_of_pattern`
     establishes feasibility under $\Omega_A \subseteq \Omega_M$ (`InPattern M A`).

2. **Section 4, Remark 3 on generalized PageRank patterns $\Delta \in \mathbb{S}(M + I)$**:
   - For $\Delta = D_{\boldsymbol{\sigma}}(M - D)$ with $M \ge 0$ irreducible and
     $M\mathbf{1} = A\mathbf{1}$, the proof of Proposition 4.1 (`\label{pro:feasibility-conditions-PR}`)
     relies on $\boldsymbol{\sigma} \ge -\mathbf{1}$ for off-diagonal nonnegativity of $A + \Delta$.
     When $M \ne A$, entries $(i, j)$ with $A_{ij} = 0$ and $M_{ij} > 0$ become
     $A_{ij} + \sigma_i M_{ij} = \sigma_i M_{ij}$, which requires $\sigma_i \ge 0$ rather than
     $\sigma_i \ge -1$.
   - `Papers.arxiv_2409_02524.pageRank_remark_L558_sigma_neg_one_counterexample` constructs
     $A = \mathbf{1}\mathbf{1}^T - I_3$, a cyclic $M$ with row sums $2$, and
     $\boldsymbol{\sigma} = (-3/4, -3/4, -3/4)^T \ge -\mathbf{1}$, giving
     $(A + D_{\boldsymbol{\sigma}}(M - D))_{0,1} = -1/2 < 0$.
   - `Papers.arxiv_2409_02524.pageRank_feasibility_of_pattern` chooses the shift parameter
     $\gamma$ large enough that $\boldsymbol{\sigma} \ge \mathbf{0}$, ensuring off-diagonal
     nonnegativity of $A + D_{\boldsymbol{\sigma}}(M - D)$ for any nonnegative $M$ with
     $M\mathbf{1} = A\mathbf{1}$ and preserving the existence conclusion of Remark 3.

3. **Section 4, Example 1 (`\label{example:negative}`)**:
   - **Verified matrices/vectors**: For the 3-node path $A$,
     $\mathbf{t} = \widehat{\boldsymbol{\pi}} = \frac{1}{3}(1,1,1)^T$, and $\alpha = 3/4$, the
     printed $D^{-1}A$, $\mathbf{w} = \frac{1}{4}(1, 2, 1)^T$, and
     $(I - D^{-1}A + \mathbf{1}\mathbf{w}^T)^{-1}$ are verified in
     `Papers.arxiv_2409_02524.exampleL614_transition_and_w`.
   - **Discrepancy in $\boldsymbol{\sigma}_*$**: The text prints
     $\boldsymbol{\sigma}_{\text{paper}}^T = \frac{1}{6}[5, 2, 5]$ (and corresponding matrices
     $A + D_{\boldsymbol{\sigma}}(A - D)$ and $\widetilde{G}$), whereas solving `eq:sigmahatpi`
     gives $\boldsymbol{\sigma}_*^T = [-\frac{1}{4}, \frac{1}{2}, -\frac{1}{4}]$
     (`Papers.arxiv_2409_02524.exampleL614_sigmaStar_eq`). Using
     $\boldsymbol{\sigma}_{\text{paper}}$ gives LHS $(2/9, -4/9, 2/9)^T \ne (-1/6, 1/3, -1/6)^T$
     RHS in `eq:sigmahatpi` and fails $\widetilde{G}^T\widehat{\boldsymbol{\pi}} =
     \widehat{\boldsymbol{\pi}}$ (`Papers.arxiv_2409_02524.exampleL614_printed_sigma_disproof`).
   - **Discrepancy in entrywise nonnegativity range**: Using the true
     $\boldsymbol{\sigma}_*$, $A + \Delta_\gamma$ is entrywise nonnegative if and only if
     $\gamma \in [-1, -1/3]$ (`Papers.arxiv_2409_02524.exampleL614_true_nonneg_iff`), rather than
     the disjoint printed bounds $\gamma \ge -8/9$ and $\gamma \le -10/9$. Thus $\gamma = -1/2$
     yields an entrywise nonnegative, row-stochastic, PageRank-feasible perturbation
     (`Papers.arxiv_2409_02524.exampleL614_nonneg_conclusion_disproof`), while $\gamma = 0$
     provides a valid instance of negative diagonal ratio $\theta = -1/2 < 0$, $\widehat{r} = 11/8$
     illustrating Proposition 4.2 (`\label{pro:interpretability}`)
     (`Papers.arxiv_2409_02524.exampleL614_interpretability_witness`).

4. **Section 4, Proposition 4.3 (PageRank Perturbation Lower Bound)**:
   - **Proof sign discrepancy**: Subtracting the stationary equations for
     $\boldsymbol{\pi}$ and $\widehat{\boldsymbol{\pi}}$ yields
     $(I - \alpha D^{-1}A)^T(\widehat{\boldsymbol{\pi}} - \boldsymbol{\pi}) =
     \alpha \Delta^T D^{-1}\widehat{\boldsymbol{\pi}}$ rather than $\boldsymbol{\pi} -
     \widehat{\boldsymbol{\pi}}$ on the left-hand side (`Papers.arxiv_2409_02524.pageRank_diff_identity`).
   - **Norm discrepancy**: Under Section 1.1's declared definition of $\|\cdot\|_1$ as the induced
     matrix 1-norm (`Matrix.l1OpNorm`), the first inequality of Proposition 4.3 can fail because
     submultiplicativity on $\Delta^T$ produces $\|\Delta\|_\infty$ rather than $\|\Delta\|_1$:
     `Papers.arxiv_2409_02524.pageRank_prop_L756_l1OpNorm_counterexample` gives a $2 \times 2$
     feasible perturbation (`A = [[100, 1], [1, 100]]`, `α = 1/2`, `Δ = [[1/2, -1/2], [1/2, -1/2]]`)
     with `Matrix.l1OpNorm Δ = 1 < 101/52` (while `Matrix.entryL1Norm Δ = 2`). The inequality holds
     as stated when $\|\Delta\|_1$ denotes the entrywise $\ell^1$ norm `Matrix.entryL1Norm Δ`
     (`Papers.arxiv_2409_02524.pageRank_entryL1_bound`).
   - **Repairs**: Replacing `Matrix.entryL1Norm Δ` by `(Fintype.card ι : ℝ) * Matrix.l1OpNorm Δ`,
     or pairing `Matrix.linftyVecNorm (πHat - π)` with
     `Matrix.l1OpNorm ((1 - α • transitionMatrix A)⁻¹)` (without a dimension factor), yields valid
     induced-norm bounds in `Papers.arxiv_2409_02524.pageRank_l1OpNorm_bound`.

5. **Section 4.1, Equation `eq:pagerank_ref` (Diagonal Pattern Selector)**:
   - Section 4.1 takes $M \in \{0, 1\}^{n \times n}$ with $\Omega_{M+I} \subseteq \Omega_{A+I}$,
     and `eq:pagerank_ref` enforces $\Delta \in \mathbb{S}(M + I)$ via
     $\operatorname{diag}(\operatorname{vec}(\mathbf{1}\mathbf{1}^T - (M+I) \circ
     \mathbf{1}\mathbf{1}^T))\operatorname{vec}(\Delta) = \mathbf{0}$. Whenever $M_{ii} = 1$,
     $(M + I)_{ii} = 2$, so $1 - (M + I)_{ii} = -1 \ne 0$ erroneously constrains $\Delta_{ii} = 0$.
   - `Papers.arxiv_2409_02524.pageRankQP_ref_diag_one_counterexample` exhibits a $2 \times 2$
     example (`A = M = [[1, 1], [1, 1]]`, `α = 1/2`, `v = πHat = [1/2, 1/2]`, `Δ = [[1, -1], [-1, 1]]`)
     satisfying $M \in \{0, 1\}^{2 \times 2}$, $\Omega_{M+I} \subseteq \Omega_{A+I}$, and
     `IsPageRankFeasible M A α v πHat Δ` while `¬ IsPRQPRefFeasible M A α v πHat Δ`.
   - Assume `∀ i, M i i = 0` so `M + 1` stays `{0, 1}`-valued
     (`Papers.arxiv_2409_02524.isPageRankFeasible_iff_prQPRefFeasible`), or replace `M + 1` by
     its `{0, 1}` indicator `patternIndicator (M + 1)`
     (`Papers.arxiv_2409_02524.diagonal_vec_allOnes_sub_hadamard_patternIndicator_mulVec_eq_zero_iff`).
