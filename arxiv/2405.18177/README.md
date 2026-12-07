# Formalization of *On the resistance regular graphs* (`arXiv:2405.18177`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haritha T and Chithra A, *"On the resistance regular graphs"*
([arXiv:2405.18177](https://arxiv.org/abs/2405.18177), `resreg.tex`,
dated 2025-06-12), implemented inside `namespace Papers.arxiv_2405_18177`.

## Source & Attribution

- **Title**: *On the resistance regular graphs*
- **Author(s)**: Haritha T, Chithra A
- **Copyright**: Copyright © 2025 Haritha T, Chithra A (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18177 (`arXiv:2405.18177v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every formalizable mathematical definition, lemma, proposition, theorem, corollary,
  and figure-based example in `resreg.tex` (Sections 1–5) is proved
  with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`), with zero external axiom pillars (`megatheorem`s).
- **Statement Repairs**: Four minor statement/proof discrepancies in the source preprint
  (`reslexico`, `irr`, the Section 4 Kirchhoff-index remark, and Theorem `4.2ineq`) are explicitly
  witnessed by Lean counterexamples and proved in sharp repaired form; see [Formalization Notes](#formalization-notes).
- **Explicit Domain Nondegeneracy Conditions**: Connected graphs requiring positive vertex degrees,
  orthonormal eigenbases, or strictly positive denominators explicitly carry standard nondegeneracy
  hypotheses (`Nontrivial V`, `Nonempty V₂` in Lemma `L`, `2 ≤ p` for $CP(2p)$, `3 ≤ n` for $C_n$,
  `1 ≤ n` for $K_{n,n}$ and $K_n \square K_2$). Section 6 (*Conclusion*) and Section 7
  (*Declarations*) contain narrative summary prose only and introduce no additional claims.

## Module Structure

| Module | Sections / Source Items | Key Lean Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv-2405.18177.lean](Papers/arxiv_2405_18177/) | Root export module | Re-exports all 11 submodules |
| [Defs.lean](Papers/arxiv_2405_18177/Defs.lean) | §1 Definitions & bridges | `resDist`, `resMatrix`, `resSpectrum`, `resSpectralRadius`, `resEnergy`, `kirchhoffIndex`, `resSqSum`, `resDegree`, `IsResRegular`, `secondResDegree`, `avgResDegree`, `IsPseudoResRegular`, `doubleGraph`, `shiftedLaplacianInv` |
| [Preliminaries.lean](Papers/arxiv_2405_18177/Preliminaries.lean) | §2 `L`, `pinv`, `rescycle`, `resdouble`, `reslexico` | `isInnerInverse_lapMatrix_fromBlocks_of_const_cols`, `isInnerInverse_fromBlocks_schur`, `resDist_cycleGraph`, `resDist_doubleGraph`, `resDist_lexProd_top`, `reslexico_two_branch_counterexample` |
| [LaplacianSpectrum.lean](Papers/arxiv_2405_18177/LaplacianSpectrum.lean) | §2 `lldagger`, `evectorformX`, `resreg`, `distinct`, `BS` | `lapMatrix_mul_hermitianPseudoInverse`, `exists_orderedLaplacianEigenbasis`, `shiftedLaplacianInv_entry_eq_sum`, `isResRegular_iff_pinv_diag_eq`, `eq_top_of_card_resSpectrum_le_two`, `roots_charpoly_fromBlocks_symm_block` |
| [SpectralInertia.lean](Papers/arxiv_2405_18177/SpectralInertia.lean) | §2 `kf`, `twobds`, `irr` & `R(G)` inertia | `resEigenvalues_zero_pos`, `resEigenvalues_neg_of_ne_zero`, `two_mul_kirchhoffIndex_div_card_le_resSpectralRadius`, `resSpectralRadius_bounds`, `exists_poly_aeval_eq_allOnes_of_isIrreducible`, `not_exists_poly_aeval_eq_allOnes_signed_symmetric` |
| [ResistanceRegular.lean](Papers/arxiv_2405_18177/ResistanceRegular.lean) | §3 Criteria, `CP(2p)`, eigenbasis criterion | `IsWalkRegular.isResRegular`, `IsDistanceRegularGraph.isWalkRegular`, `IsDistanceRegularGraph.isResRegular`, `IsDistanceRegular.isWalkRegular`, `IsDistanceRegular.isResRegular`, `isResRegular_of_isRegularOfDegree_card_adjSpectrum_le_four`, `isResRegularOf_cocktailPartyGraph`, `isResRegular_iff_neighbor_sum_eq` |
| [ResistanceRegularExamples.lean](Papers/arxiv_2405_18177/ResistanceRegularExamples.lean) | §1 Fig. 1 & §3 `fig7.11`, `fig7.1` | `fig1Graph_isResRegularOf`, `fig7_11Graph_resMatrix_eq`, `fig7_11Graph_isResRegularOf`, `fig7_11Graph_not_isDistanceRegularGraph`, `fig7_11Graph_not_isDistanceRegular`, `fig7_1Graph_resMatrix_eq`, `fig7_1Graph_not_isResRegular` |
| [ResistanceEnergy.lean](Papers/arxiv_2405_18177/ResistanceEnergy.lean) | §4 `E_R = 2ρ₁`, `cor7.3.1`, Remark, `K_n`, `C_n`, `K_{n,n}` | `resEnergy_eq_two_mul_resSpectralRadius`, `two_mul_sqrt_mean_sq_resDegree_le_resEnergy`, `four_mul_kirchhoffIndex_div_card_le_resEnergy`, `IsResRegularOf.resEnergy_eq`, `kirchhoffIndex_eq_of_isResRegularOf`, `exists_isResRegular_kirchhoffIndex_ne`, `resEnergy_completeGraph`, `resEnergy_cycleGraph`, `resEnergy_completeBipartite_self` |
| [ResistanceEnergyBounds.lean](Papers/arxiv_2405_18177/ResistanceEnergyBounds.lean) | §4 `∑ Tᵢ = ∑ Rᵢ²`, `ti`, `4.2ineq` | `sum_secondResDegree_eq_sum_sq_resDegree`, `resAlpha`, `resAlpha_le_resSpectralRadius`, `two_mul_resAlpha_le_resEnergy`, `resEnergy_le_resAlpha_add_sqrt`, `resEnergy_eq_resAlpha_add_sqrt_iff`, `ineq4_2_literal_counterexample`, `ineq4_2_proof_step_counterexample` |
| [AvgResistanceBounds.lean](Papers/arxiv_2405_18177/AvgResistanceBounds.lean) | §4 `upperbd`, `lowerbd`, and energy corollary | `resSpectralRadius_le_sup'_sqrt_mul_avgResDegree`, `inf'_sqrt_mul_avgResDegree_le_resSpectralRadius`, `resEnergy_avgResDegree_bounds` |
| [ResistanceSpectrum.lean](Papers/arxiv_2405_18177/ResistanceSpectrum.lean) | §5 `RJ`, `D₂G`, `G[K₂]`, `Kf` bound | `aeval_resAllOnesPoly_eq_allOnes`, `resSpectrum_doubleGraph`, `resSpectrum_lexProd_top`, `kirchhoffIndex_le_half_sqrt_card_mul_resSqSum` |
| [CompleteBoxSpectrum.lean](Papers/arxiv_2405_18177/CompleteBoxSpectrum.lean) | §5 `K_n × K₂` | `resSpectrum_completeGraph_boxProd_top_bool`, `resEnergy_completeGraph_boxProd_top_bool`, `isResRegularOf_completeGraph_boxProd_top_bool`, `resSpectrum_completeGraph_boxProd_top_fin_two`, `resEnergy_completeGraph_boxProd_top_fin_two`, `isResRegularOf_completeGraph_boxProd_top_fin_two` |

## Upstream Carriers Reused

- **`Mathlib`**: `SimpleGraph`, `lapMatrix`, `degMatrix`, `adjMatrix`, `⊤`, `cycleGraph`,
  `completeEquipartiteGraph`, `boxProd` (`□`), `Matrix.PosDef`, `Matrix.IsHermitian`,
  `OrthonormalBasis`, `Mathlib.LinearAlgebra.Vandermonde`, `Mathlib.Algebra.Order.Chebyshev`.
- **`TauCeti`**: `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible` (`Matrix.IsIrreducible`,
  `exists_mulVec_eq_smul`, `rootMultiplicity_charpoly_eq_one`, `exists_eq_smul_of_mulVec_eq_smul`),
  `TauCeti.Combinatorics.SimpleGraph.CycleGraph`.
- **`PaperLib`**:
  - `PaperLib.Combinatorics.DistanceRegular.Defs` (`SimpleGraph.IsDistanceRegularGraph`,
    `SimpleGraph.IsDistanceRegular`)
  - `PaperLib.Combinatorics.ElectricalNetwork.Basic` (`SimpleGraph.resistorNetwork`,
    `SimpleGraph.effectiveResistance`, `ResistorNetwork.shiftedLaplacian`)
  - `PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance` (`mpEffectiveResistance`)
  - `PaperLib.Combinatorics.FailedZeroForcing.Products` (`SimpleGraph.lexProd`)
  - `PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra` (`SimpleGraph.cocktailPartyGraph`)
  - `PaperLib.Combinatorics.SpectralGraph.SpectralProjection` (`SimpleGraph.spectralProj`,
    `sum_pow_smul_spectralProj_eq_adjMatrix_pow`)
  - `PaperLib.Combinatorics.SpectralGraph.SpectralRadius` (`Matrix.realSpectralRadius`,
    `realSpectralRadius_eq_maxEigenvalue_of_nonneg`)
  - `PaperLib.Combinatorics.SpectralGraph.WalkEntropy` (`SimpleGraph.IsWalkRegular`,
    `isWalkRegular_iff_adjMatrix_real_pow_diag_eq`, `isWalkRegular_iff_spectralProj_diag_eq`)
  - `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse` (`Matrix.IsInnerInverse`,
    `allOnesMatrix`)
  - `PaperLib.Analysis.Matrix.SpectralPseudoinverse` (`Matrix.hermitianPseudoInverse`)

## Formalization Notes

This note documents minor statement discrepancies identified during the Lean 4 formalization of
Haritha T and Chithra A, *"On the resistance regular graphs"*
([arXiv:2405.18177](https://arxiv.org/abs/2405.18177), `resreg.tex`,
dated 2025-06-12). In each case, a compiling counterexample under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and a sharp repaired theorem are provided in
`namespace Papers.arxiv_2405_18177`.

### 1. Proposition `reslexico` (`resreg.tex:173-177`, `704-706`)

- **Source statement**: Proposition `reslexico` writes $r_{ij}(G[K_2])$ as a two-branch formula
  giving $\frac{1}{\deg_G(v_i)+1}$ when $v_i = v_j$ and $u_i \neq u_j$, and
  $\frac{r_{ij}(G)}{4} + \frac{1}{4\deg_G(v_i)+4} + \frac{1}{4\deg_G(v_j)+4}$ otherwise.
- **Discrepancy**: For a diagonal pair $w_i = w_j$ (so $v_i = v_j$ and $u_i = u_j$), the condition
  $v_i = v_j \land u_i \neq u_j$ is false, so the literal "otherwise" branch evaluates to
  $\frac{2}{4\deg_G(v_i)+4} > 0$ rather than $0$.
- **Lean witness**: `Papers.arxiv_2405_18177.reslexico_two_branch_counterexample`
  (`Papers/arxiv-2405.18177/Preliminaries.lean`) evaluates the literal two-branch formula on
  $K_2$ at $(0, \mathrm{false})$ to $1/4 \neq 0$.
- **Repaired statement**: `Papers.arxiv_2405_18177.resDist_lexProd_top` adds the diagonal branch
  `if x = y then 0`, matching the three-branch structure used in Theorem `resdouble` (`resreg.tex:166-167`).

### 2. Theorem `irr` (`resreg.tex:214-217`)

- **Source statement**: *"Let $M$ be a real symmetric irreducible square matrix in which the sum of
  each row is the same constant. Then there exists a polynomial $Q(x)$ such that $Q(M) = J$."*
- **Discrepancy**: Entrywise nonnegativity ($0 \le M_{ij}$, standard in Perron–Frobenius theory as
  cited via Indulal–Gutman) is omitted from the theorem statement. Without nonnegativity, the
  constant row sum $k$ need not be a simple eigenvalue of $M$, in which case no polynomial $Q(x)$
  can map the $k$-eigenspace both onto $\mathrm{span}(\mathbf{1})$ and to $0$ on the rest of that
  eigenspace.
- **Lean witness**: `Papers.arxiv_2405_18177.not_exists_poly_aeval_eq_allOnes_signed_symmetric`
  (`Papers/arxiv-2405.18177/SpectralInertia.lean`) exhibits the $3 \times 3$ symmetric matrix
  $\begin{bmatrix} 2 & 1 & -2 \\ 1 & 2 & -2 \\ -2 & -2 & 5 \end{bmatrix}$, which has all entries
  nonzero (hence strongly connected support), constant row sum $1$, and a two-dimensional
  $1$-eigenspace spanned by $(1,1,1)^T$ and $(1,-1,0)^T$, precluding any polynomial $Q$ with
  $Q(M) = J$.
- **Repaired statement**: `Papers.arxiv_2405_18177.exists_poly_aeval_eq_allOnes_of_isIrreducible`
  assumes `M.IsIrreducible` (which includes entrywise nonnegativity in `TauCeti`) and proves the
  explicit Lagrange interpolation polynomial `lagrangeAllOnesPoly` satisfies `Q(M) = J`.

### 3. Remark on Kirchhoff Index (`resreg.tex:387-389`)

- **Source statement**: *"All resistance regular graphs have the same Kirchhoff index."*
- **Discrepancy**: By Corollary `cor7.3.1` (`resreg.tex:382-386`), a $k$-resistance regular graph
  on $n$ vertices has Kirchhoff index $\mathcal{K}f(G) = nk/2$, which depends on both $n$ and $k$
  rather than being universal across all resistance regular graphs (or even across all resistance
  regular graphs of the same order).
- **Lean witness**: `Papers.arxiv_2405_18177.exists_isResRegular_kirchhoffIndex_ne`
  (`Papers/arxiv-2405.18177/ResistanceEnergy.lean`) proves that on $4$ vertices, $K_4$ and $C_4$
  are both connected and resistance regular with $\mathcal{K}f(K_4) = 3 \neq 5 = \mathcal{K}f(C_4)$.
- **Repaired statement**: `Papers.arxiv_2405_18177.kirchhoffIndex_eq_of_isResRegularOf` proves
  that any two $k$-resistance regular graphs of the same order share the same Kirchhoff index.

### 4. Theorem `4.2ineq` and Proof Step (`resreg.tex:501-551`)

- **Source statement**: Equation (`4.2ineq`, `resreg.tex:504`) states
  $E_R(G) \le \alpha(G) + \sqrt{(n-1)(S(G) - \alpha(G))}$ and claims equality holds if and only
  if $G = K_n$. In addition, the intermediate inequality in the proof (`resreg.tex:530`) writes
  $\sum_{i=1}^n T_i^2 \ge S(G)^2$.
- **Discrepancy**:
  1. Inside the radical, $\alpha(G)$ is missing its exponent $2$; dimensionally and algebraically
     from Cauchy–Schwarz (`resreg.tex:513`), the term should be $S(G) - \alpha(G)^2$. With the
     unsquared $\alpha(G)$, equality fails even for the complete graph $K_3$ (where
     $E_R(K_3) = 8/3$, $\alpha(K_3) = 4/3$, $S(K_3) = 8/3$, and the literal right-hand side is
     $4/3 + \sqrt{8/3} \neq 8/3$).
  2. The intermediate step $\sum_{i=1}^n T_i^2 \ge S(G)^2$ at `resreg.tex:530` fails on $K_2$
     (where $R_i = T_i = 1$, so $\sum T_i^2 = 2 < 4 = S(K_2)^2$). The monotonicity bound
     $\alpha(G) \ge \sqrt{S(G)/n}$ (`resreg.tex:534`) instead follows from
     $\sum T_i^2 \ge \frac{1}{n}(\sum T_i)^2 = \frac{1}{n}(\sum R_i^2)^2$ and
     $\sum R_i^2 \ge \sum_{i,j} r_{ij}^2 = S(G)$.
- **Lean witnesses**: `Papers.arxiv_2405_18177.ineq4_2_literal_counterexample` (refuting the
  equality characterization of the literal `S(G) - α(G)` formula on $K_3$) and
  `Papers.arxiv_2405_18177.ineq4_2_proof_step_counterexample` (refuting $S(G)^2 \le \sum T_i^2$
  on $K_2$) in `Papers/arxiv-2405.18177/ResistanceEnergyBounds.lean`.
- **Repaired statements**: `Papers.arxiv_2405_18177.resEnergy_le_resAlpha_add_sqrt` and
  `Papers.arxiv_2405_18177.resEnergy_eq_resAlpha_add_sqrt_iff` prove the sharp inequality
  $E_R(G) \le \alpha(G) + \sqrt{(n-1)(S(G) - \alpha(G)^2)}$ and its complete-graph equality
  characterization via the valid Cauchy–Schwarz chain.
