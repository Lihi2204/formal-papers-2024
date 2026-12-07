# `$qt$`RSK`${}^*$: A Probabilistic Dual RSK Correspondence for Macdonald Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials*
- **Author(s)**: Gabriel Frieden, Florian Schreier-Aigner
- **Copyright**: Copyright © 2024 Gabriel Frieden, Florian Schreier-Aigner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16243 (`arXiv:2403.16243v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Frieden and
Schreier-Aigner (`arXiv:2403.16243`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axiomatized theorems.

All declarations live in `namespace Papers.arxiv_2403_16243` and are built on canonical
`Mathlib` and `TauCeti` combinatorial carriers (`YoungDiagram`, `SemistandardYoungTableau`,
`TauCeti.BoundedSSYT`, `YoungDiagram.armLength`, `YoungDiagram.legLength`, `YoungDiagram.IsCorner`,
`YoungDiagram.IsAddable`, `YoungDiagram.InterlacedBy`, `YoungDiagram.IsVerticalStrip`,
`TauCeti.diagramSchurPoly`), together with the Chen--Louck symmetric polynomial Lagrange
interpolation theorem proved independently in
`PaperLib.Combinatorics.SymmetricFunction.Interpolation`.

Every compiled definition, lemma, proposition, theorem, corollary, and key remark/example proved in
Sections 2–7 and Appendix A is formalized (background infinite-variable identities recalled without
proof in §§2.1 and 3.1 — Theorems 2.2, 3.1, and 3.2, with Theorem 3.4 adopted as the combinatorial
definition of `macdonaldP` per §3.1 — serve as context, while the finite-variable Schur and
Macdonald dual Cauchy identities of Theorem 2.3 and Corollary 3.6, the squarefree Macdonald Cauchy
identity, and all original results are proved). Three statement discrepancies in the preprint
(Lemmas 6.1 and 6.3 and Corollary 7.2) are recorded with compiling counterexamples and sharp
repaired theorems under `## Formalization Notes` below.

## Module Map

All modules are re-exported by [`Papers/arxiv_2403_16243.lean`](Papers/arxiv_2403_16243/):

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Corners.lean` | §§2.2, 4.2–4.3 | `IsCompatiblePair`, `removableCorners`, `addableCorners`, `card_addableCorners`, `ptLR`, `ptUL`, `ptLt` |
| `CornerSets.lean` | §2.2 | `DSet`, `USet`, `DSetUnion`, `muOfIdxEquiv`, `nuOfIdxEquiv`, `rowRule`, `colRule` |
| `MacdonaldWeights.lean` | §§3.1, 4.1, 4.2 | `hl`, `ha`, `bWeight`, `psiSkew`, `phiStarSkew`, `phiSkew`, `macdonaldP`, `macdonaldQ`, `ProbabilisticBijection` (Lemma 4.1), `omegaLocal`, `omegaBarLocal` |
| `CellWeights.lean` | §5.3 (Table 2) | `cellWeight`, eq. (5.5) cell-by-cell hook ratio table |
| `ProbDefs.lean` | §§4.2, 4.3 | `IsGenericQT`, `QTRatFunc`, `fwdProbIdx`, `bwdProbIdx`, `fwdProb`, `bwdProb`, `fwdProb_inv_eq_transpose` (Lemma 4.5), `τ · ζ` factorization |
| `SumToOne.lean` | §§4.2, 5.1 | `preProb`, `sum_preProb_right` (Lemma 5.2), `limitProb`, `sum_fwdProb_USet_eq_one`, `sum_bwdProb_DSetUnion_eq_one` (Theorem 4.3) |
| `PathLimits.lean` | §4.3 | `tauIdx_eq_pow` (Lemma 4.6), `tauIdx_eq_path_prod` (Lemma 4.8), `tendsto_fwdProb_zero`, `tendsto_fwdProb_atTop`, `fwdProbIdx_nonneg_of_Ioo`, `fwdProb_nonneg`, `fwdProb_mem_Icc`, `fwdProbReducedIdx_mem_Icc` (Corollary 4.7) |
| `HookPieces.lean` | §5.2 | Lemmas 5.4 and 5.5 (`lem:alpha beta gamma pieces`, `lem:alpha beta gamma pieces2`) |
| `HookFormula.lean` | §§4.2, 5.2–5.3 | `zetaIdx_eq_alpha_mul_beta_div_gamma` (Proposition 5.3), `omegaLocal_mul_fwdProb_eq_bwdProb_mul_omegaBarLocal` (Theorem 4.4) |
| `Operators.lean` | §§2.2, 3.2 | `qtUpOp`, `qtDualDownOp`, `qtDualDownOp_comp_qtUpOp` (Theorem 3.5), `schurDualDownOp_comp_schurUpOp`, `mulOneSubXY_comp_schurDownOp_comp_schurUpOp` (Theorem 2.5) |
| `GrowthDiagrams.lean` | §2.3 | `boundedSSYTChainEquiv`, `dualBoundedSSYTChainEquiv`, `DualGrowth` (Definition 2.6), `DualGrowth.transposeEquiv` |
| `GrowthRules.lean` | §2.3 | `LocalDualGrowthRule` (Definition 2.8), `rowLocalRule`, `colLocalRule`, `rskStarEquiv`, transpose symmetry |
| `GrowthInsertion.lean` | §2.4 | `growthInsert`, `insertionQueueAt`, `growth_insertion_eq_next_column` (Lemma 2.10) |
| `DualGrowthBase.lean` | §§4.3, 4.4, 6.2 | `dualGrowthFwdProb`, `dRSKFwdProb`, `dRSKBwdProb` (Definition 4.10), `dualGrowth_compat` (Lemma 4.12), `fwdProbReduced_mem_Icc`, `bwdProbReduced_mem_Icc`, `dRSKJackPProb` |
| `DualGrowthProb.lean` | §4.4 | `sum_dRSKFwdProb_eq_one`, `sum_dRSKBwdProb_eq_one`, `[0, 1]` bounds on `(0, 1)²` and `(1, ∞)²` |
| `DualQtRSK.lean` | §§2.1, 3.2, 4.4 | `dRSKProbBijection` (Theorem 4.11), `macdonald_dual_cauchy` (Corollary 3.6), `schur_dual_cauchy` (Theorem 2.3), `skewDRSKProbBijection` (Remark 4.13), `dRSKFwdProb_transpose` (Theorem 4.14), `qtRSKInsertProb` (Definition 4.15) |
| `Degenerations.lean` | §6.1 | `tendsto_fwdProbIdx_qWhittaker` (repaired Lemma 6.1), `tendsto_fwdProbIdx_hallLittlewood` (repaired Lemma 6.3), `tendsto_fwdProb_qWhittaker_dualCol`, `tendsto_fwdProb_hallLittlewood_dualCol` (Remark 6.4) |
| `DegenerationExamples.lean` | §6.1 | Counterexamples `lemma61_counterexample_zero_in_shift`, `lemma61_counterexample_neg_balDiff`, `lemma63_counterexample_neg_balDiff` |
| `JackCases.lean` | Appendix A | `jackFwdProb`, non-generic cancellation (Remark A.2), Lemma A.1 (`lem:Jack Case 1`) |
| `JackCase2.lean` | Appendix A | Lemma A.3 (`lem:Jack Case 2`), unified `jackCaseI_eq_jackCaseII` |
| `JackLimit.lean` | §6.2 | `jack_swap_adj_cols` (Theorem 6.5), `jack_permute_cols`, `jack_swap_adj_rows`, `jack_permute_rows` |
| `JackCounterexample.lean` | §6.2 | Explicit `3 × 3` counterexample (`dRSKJackPProb_jackCounterexampleA_swap_ne`) showing necessity of the column-sparsity hypothesis in Theorem 6.5 |
| `Words.lean` | §7 | `qtResDownOp_comp_qtUpOp` (Theorem 7.1), `qrstWordProbBijection` (repaired Corollary 7.2), `cor72_literal_weight_counterexample`, `qrstInsertProb` (Definition 7.3) |

## Formalization Notes

During formalization under standard Lean axioms, three statement discrepancies were identified in
compiled results of `arXiv:2403.16243`. In each case, a concrete counterexample satisfying all
standing assumptions of the paper is formalized alongside the sharp repaired statement.

### 1. Support Condition in Lemma 6.1 (`$q$`-Whittaker Specialization)

- **Source location**: `degenerations.tex:8-19` (`\label{lem:q Whittaker spez}`, eq. (6.1), `arXiv:2403.16243`).
- **Discrepancy**: For a compatible pair $(\lambda, \rho)$ with $d$ removable inner corners,
  $\mu = \mu^{(\mathbf{R})}$, $\nu = \nu^{(\mathbf{S})}$, and
  $\mathrm{shift}(\mathbf{R}, \mathbf{S}) = \{i : |\mathbf{R} \cap [i+1, d]| > |\mathbf{S} \cap [i+1, d]|\}$,
  the lemma states that $p_{\mathbf{R}, \mathbf{S}}[q, 0] = 0$ unless
  $\mathrm{shift}(\mathbf{R}, \mathbf{S}) \subseteq \alpha \cup \{0\}$, in which case
  eq. (6.1) holds. Two issues arise in this support condition:
  1. The inclusion of $0$ in $\alpha \cup \{0\}$ is spurious: $0 \in \mathrm{shift}(\mathbf{R}, \mathbf{S}) \setminus \alpha$ forces a strictly positive $t$-exponent in $\tau_{\mathbf{R}, \mathbf{S}}$ (in $0$-based Lean indexing, `r0 ∈ shiftSet R S` when `r0 ∉ alphaSet`).
  2. The condition omits the nonnegativity bound
     $|\mathbf{R} \cap [i+1, d]| \ge |\mathbf{S} \cap [i+1, d]|$ for every $i$ (equivalently
     $0 \le |\mathbf{R} \cap [i+1, d]| - |\mathbf{S} \cap [i+1, d]| \le 1$, matching the proof's
     pairing constraint $p(i) \in \{i, i - 1\}$). When $|\mathbf{R} \cap [i+1, d]| < |\mathbf{S} \cap [i+1, d]|$
     for some $i$, $\mathrm{shift}(\mathbf{R}, \mathbf{S}) \subseteq \alpha$ can still hold
     while the $t$-exponent of $\tau_{\mathbf{R}, \mathbf{S}}$ is strictly positive, so the limit
     as $t \to 0^+$ is $0$ whereas eq. (6.1) evaluates to a nonzero rational function of $q$.
- **Compiling counterexamples** (`Papers/arxiv_2403_16243/DegenerationExamples.lean`):
  On the staircase partition $\lambda = \rho = (2, 1)$ (`staircase21`, $d = 2$) at $q = 1/2$:
  - `Papers.arxiv_2403_16243.lemma61_counterexample_zero_in_shift`: with $\mathbf{R} = \{2\}$ and $\mathbf{S} = \{0\}$
    (0-indexed `R = {1}`, `S = {0}`), $\mathrm{shift}(\mathbf{R}, \mathbf{S}) \subseteq \alpha \cup \{0\}$,
    yet `tauExpT = 1`, $\lim_{t \to 0^+} p_{\mathbf{R}, \mathbf{S}}[1/2, t] = 0$, and eq. (6.1)
    evaluates to $1/6 \neq 0$.
  - `Papers.arxiv_2403_16243.lemma61_counterexample_neg_balDiff`: with $\mathbf{R} = \{1\}$ and $\mathbf{S} = \{2\}$
    (0-indexed `R = {0}`, `S = {2}`), $\mathrm{shift}(\mathbf{R}, \mathbf{S}) = \emptyset \subseteq \alpha$,
    yet `tauExpT = 1`, $\lim_{t \to 0^+} p_{\mathbf{R}, \mathbf{S}}[1/2, t] = 0$, and eq. (6.1)
    evaluates to $1/4 \neq 0$.
- **Repaired statement** (`Papers/arxiv_2403_16243/Degenerations.lean`):
  `Papers.arxiv_2403_16243.tendsto_fwdProbIdx_qWhittaker` proves that for $q \in (0, 1)$,
  $\lim_{t \to 0^+} p_{\mathbf{R}, \mathbf{S}}[q, t]$ equals `qWhittakerFormula` on the exact
  support `(∀ i, 0 ≤ balDiff R S i.1) ∧ shiftSet R S ⊆ alphaSet lam rho hcompat R` and vanishes
  outside it; `Papers.arxiv_2403_16243.sum_qWhittaker_eq_one` confirms that these sharpened
  weights sum to $1$.

### 2. Support Condition in Lemma 6.3 (Hall--Littlewood Specialization)

- **Source location**: `degenerations.tex:189-201` (`\label{lem:Hall-Littlewood spez}`, eq. (6.2), `arXiv:2403.16243`).
- **Discrepancy**: Analogously to Lemma 6.1, the statement asserts that
  $p_{\mathbf{R}, \mathbf{S}}[0, t] = 0$ unless
  $\mathrm{shift}(\mathbf{R}^c, \mathbf{S}^c) \subseteq \beta$, in which case eq. (6.2)
  holds. This omits the nonnegativity condition
  $|\mathbf{R}^c \cap [i+1, d]| \ge |\mathbf{S}^c \cap [i+1, d]|$ for all $i$. When that difference
  is negative for some $i$, $\mathrm{shift}(\mathbf{R}^c, \mathbf{S}^c) \subseteq \beta$ can
  hold while the $q$-exponent of $\tau_{\mathbf{R}, \mathbf{S}}$ is strictly positive, causing
  $\lim_{q \to 0^+} p_{\mathbf{R}, \mathbf{S}}[q, t] = 0$ while eq. (6.2) is nonzero.
- **Compiling counterexample** (`Papers/arxiv_2403_16243/DegenerationExamples.lean`):
  - `Papers.arxiv_2403_16243.lemma63_counterexample_neg_balDiff`: on $\lambda = \rho = (2, 1)$ at $t = 1/2$, with
    $\mathbf{R} = \{2\}$ and $\mathbf{S} = \{0\}$ (0-indexed `R = {1}`, `S = {0}`),
    $\mathrm{shift}(\mathbf{R}^c, \mathbf{S}^c) = \emptyset \subseteq \beta$, yet
    `tauExpQ = 3`, $\lim_{q \to 0^+} p_{\mathbf{R}, \mathbf{S}}[q, 1/2] = 0$, and eq. (6.2)
    evaluates to $1/4 \neq 0$.
- **Repaired statement** (`Papers/arxiv_2403_16243/Degenerations.lean`):
  `Papers.arxiv_2403_16243.tendsto_fwdProbIdx_hallLittlewood` proves that for $t \in (0, 1)$,
  $\lim_{q \to 0^+} p_{\mathbf{R}, \mathbf{S}}[q, t]$ equals `hallLittlewoodFormula` on the exact
  support `(∀ i, 0 ≤ balDiff Rᶜ Sᶜ i.1) ∧ shiftSet Rᶜ Sᶜ ⊆ betaSet lam rho hcompat R` and vanishes
  outside it; `Papers.arxiv_2403_16243.sum_hallLittlewood_eq_one` confirms that these sharpened
  weights sum to $1$.

### 3. Matrix Weight Factor in Corollary 7.2 (`$q\mathrm{RS}t$` for Words)

- **Source location**: `words.tex:131-138` (`\label{cor:qrst is prob bij}`, `arXiv:2403.16243`).
- **Discrepancy**: Corollary 7.2 states that $q\mathrm{RS}t$ for words defines a probabilistic
  bijection between $m \times n$ $\{0, 1\}$-matrices with at most one $1$ per column weighted by
  $\omega(A) = \prod_{i, j} (x_i y_j)^{A_{i, j}}$ and pairs $(P, Q) \in \bigsqcup_\lambda \mathrm{SSYT}(\lambda) \times \mathrm{SYT}^{\le n}(\lambda)$
  weighted by $\overline{\omega}^{\mathrm{RS}}(P, Q) = \psi_P(q, t) \varphi_Q(q, t) \mathbf{x}^P \mathbf{y}^Q$.
  However, Theorem 7.1 (`words.tex:26-33`) has commutation factor
  $\frac{1 - t}{1 - q} x$, and each single-box skew ratio satisfies
  $\varphi_{\rho/\mu}(q, t) = \frac{1 - t}{1 - q} \varphi^*_{\rho/\mu}(q, t)$. Consequently,
  each $1$-entry in $A$ contributes a factor of $\frac{1 - t}{1 - q}$ to $\varphi_Q(q, t)$, so
  compatibility $\omega(A)\mathcal{P}(A \to P, Q) = \overline{\mathcal{P}}(A \leftarrow P, Q)\overline{\omega}^{\mathrm{RS}}(P, Q)$
  requires the matrix weight
  $\omega^{\mathrm{RS}}(A) = \prod_{i, j} \bigl(\frac{1 - t}{1 - q} x_i y_j\bigr)^{A_{i, j}}$
  (matching the squarefree-in-$\mathbf{y}$ coefficient of the Macdonald Cauchy identity
  $\prod_{i, j} \frac{(t x_i y_j; q)_\infty}{(x_i y_j; q)_\infty}$).
- **Compiling counterexamples** (`Papers/arxiv_2403_16243/Words.lean`):
  - `Papers.arxiv_2403_16243.cor72_literal_weight_counterexample` (over any field $K$ with generic $q \neq t$) and
    `Papers.arxiv_2403_16243.cor72_literal_weight_counterexample_ratFunc` (in $\mathbb{Q}(q, t)$): for $m = n = 1$,
    $A = (1)$ (`singleOneWordMatrix`), and the unique single-box pair $(P, Q)$
    (`singleBoxWordPair`), both transition probabilities equal $1$, while
    $\omega(A) = x_1 y_1 \neq \frac{1 - t}{1 - q} x_1 y_1 = \overline{\omega}^{\mathrm{RS}}(P, Q)$.
- **Repaired statement** (`Papers/arxiv_2403_16243/Words.lean`):
  `Papers.arxiv_2403_16243.qrstWordProbBijection` proves the probabilistic bijection with the
  corrected matrix weight `wordMatrixWeightCorrected`, and
  `Papers.arxiv_2403_16243.macdonald_cauchy_squarefree` deduces the corresponding
  squarefree-in-$\mathbf{y}$ Macdonald Cauchy identity.

## Verification

Build the full formalization and its `PaperLib` dependency with:

```bash
lake build PaperLib.Combinatorics.SymmetricFunction.Interpolation
```
