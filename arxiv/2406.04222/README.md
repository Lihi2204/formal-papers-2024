# Coarse embeddability, $L^1$-compression and Percolations on General Graphs

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the results and proofs of Chiranjib Mukherjee and Konstantin Recke's paper *"Coarse embeddability, $L^1$-compression and Percolations on General Graphs"* (`arXiv:2406.04222v4`).

## Formalization Notes

- **Title**: *Coarse embeddability, $L^1$-compression and Percolations on General Graphs*
- **Authors**: Chiranjib Mukherjee, Konstantin Recke
- **Source**: https://arxiv.org/abs/2406.04222 (`arXiv:2406.04222v4`; source TeX `General_percolation.tex`, version `20 October, 2026`)

1. **Diagonal convention at $\alpha = 0$ in `equ-DefL1Compression`, `equ-TPFstretchedexp`, and `rem-Lp` (`General_percolation.tex`, Sections 1 and 4: Theorem 1.3 `theorem-L1NE`, Corollary 1.4 `cor-L1NE-groups`, Theorem 4.2 `theorem-L1-Compression-Exponent`, and the $L^p$-compression remark `rem-Lp`)**:
   - **Note**: In the compiled text, both the $L^p$/$L^1$-compression inequality (Equation (1.2) `equ-DefL1Compression` and the $L^p$ lower bound `equ-LpBound` with $\rho(t) = t^\alpha$)
     $$\Vert f(u)-f(v) \Vert \ge c \, d(u,v)^\alpha$$
     and the stretched-exponential percolation condition (Equation (1.6) `equ-TPFstretchedexp` and the $L^p$ two-point decay bound `equ-LpTPFDecay` with $\rho(t) = t^\alpha$)
     $$\mathrm{e}^{-\beta d(u,v)^p} \le \mathbf{P}[u \leftrightarrow v] \le \mathrm{e}^{-\gamma d(u,v)^{\alpha p}} \quad (\text{and } p = 1)$$
     quantify $\alpha \in [0, 1]$ and write all $u, v \in V$ without excluding the diagonal $u = v$. Under the standard real-power convention $0^0 = 1$, setting $u = v$ at $\alpha = 0$ gives $c \le 0$ in the compression lower bound (contradicting $c > 0$) and $1 = \mathbf{P}[v \leftrightarrow v] \le \mathrm{e}^{-\gamma} < 1$ in the percolation upper bound (impossible on any nonempty space or graph). When $\alpha > 0$, or when using $\rho : [0, \infty] \to [0, \infty]$ with $\rho(0) = 0$ as in Theorem 4.3 (`theorem-L1-Compression-Functions`), the diagonal $u = v$ is vacuous; at $\alpha = 0$, both inequalities must be scoped to $u \ne v$ (or $\rho(0) = 0$).
   - **Formalized counterexamples & repair**:
     - `Papers.arxiv_2406_04222.not_lpCompression_forall_zero_of_nonempty` (`Papers/arxiv-2406.04222/CompressionExponents.lean`) proves that on any nonempty pseudo-metric space $X$, any $c > 0$, and any map $f : X \to E$, the unguarded inequality $c \, d(u, v)^0 \le \|f(u) - f(v)\|$ fails at $u = v$.
     - `Papers.arxiv_2406_04222.not_stretchedExp_forall_zero_of_nonempty` (`Papers/arxiv-2406.04222/CompressionExponents.lean`) proves that for any nonempty vertex type $V$, graph $G$, probability measure $P$, and $\gamma > 0$, the unguarded inequality $\tau(u, v) \le \exp(-\gamma \, d_G(u, v)^0)$ fails at $u = v$.
     - `HasLpCompressionExp` (`Papers/arxiv-2406.04222/Defs.lean`), `HasStretchedExpPercolation`, `rem_Lp_exponent_ge`, and `rem_Lp_percolation_of_compression` (`Papers/arxiv-2406.04222/CompressionExponents.lean`) scope the power inequalities to $u \ne v$, while `hasStretchedExpPercolation_iff_forall_of_pos` proves equivalence with the unguarded condition for every $\alpha > 0$ and `hasStretchedExpPercolation_zero` confirms that every locally finite connected graph achieves $\alpha = 0$ off the diagonal, matching the $\rho(0) = 0$ formulation of `theorem_L1_Compression_Functions` and `rem_Lp_percolation_of_compression_fun`.

## Source & Attribution

- **Title**: *Coarse embeddability, $L^1$-compression and Percolations on General Graphs*
- **Author(s)**: Chiranjib Mukherjee, Konstantin Recke
- **Copyright**: Copyright © 2026 Chiranjib Mukherjee, Konstantin Recke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04222 (`arXiv:2406.04222v4`); arXiv math.PR (2026); source TeX `General_percolation.tex` (`20 October, 2026`), `SOURCE_LICENSE.txt` publication date `2026-10-28`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace isolation**: All paper declarations reside inside `namespace Papers.arxiv_2406_04222`.
- **Canonical carriers**: Graphs, percolation configurations, clusters, connectivity events, conditionally negative definite kernels, Hilbert spaces, $L^p$ / $\ell^p$ spaces, compression exponents, Cayley graphs, and Poisson random measures are built directly on upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers (including `Group.intSymmGenSet` and `TauCeti.Probability.isPoissonRandomMeasure_poissonLaw`), with general $\sigma$-finite Poisson Harris–FKG positive association added in `PaperLib.Probability.PointProcess.PoissonFKG`.
- **Non-formalized expository material**: Introductory discussion, survey remarks on Yu's property A / Kazhdan's property (T) / Haagerup property in Sections 1 and 5, and bibliographic references are expository context; all 16 numbered mathematical theorems, propositions, lemmas, and corollaries plus the quantitative Lipschitz-ratio and $L^p$-extension remarks are formalized, together with non-vacuity and sharpness witnesses on finite graphs, simplicial trees, and `Multiplicative ℤ`. `lemma_TPF_PD`, `lemma_TPF_MD`, and `lemma_TPF_MD_compl` hold for arbitrary vertex types `V : Type u` without countability assumptions, matching the compiled paper. In the quantitative ratio remarks (`rem_L1_Lipschitz_forward`, `rem_Lp_percolation_of_compression_fun`, and `rem_Lp_percolation_of_compression`), `[Nontrivial V]` incorporates and generalizes the infinite-graph setting of Section 1.1 and Remark `rem-Lp` (deriving `0 < L` internally), while `theorem_L1_Compression_Functions` covers arbitrary connected graphs including `Subsingleton V`.
- **Formalization notes**: The diagonal power convention $0^0 = 1$ at $\alpha = 0$, $u = v$ across `equ-DefL1Compression`, `equ-TPFstretchedexp`, and `rem-Lp` is documented with compiling Lean counterexamples (`not_lpCompression_forall_zero_of_nonempty` and `not_stretchedExp_forall_zero_of_nonempty`) and repairs in `## Formalization Notes`.

## Module Map

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2406.04222.lean`](Papers/arxiv_2406_04222/) | Root export module | Re-exports all modules below |
| [`Defs.lean`](Papers/arxiv_2406_04222/Defs.lean) | Bond percolation, FKG, kernels, wall space, coarse embeddability, $L^p$/$L^1$ exponents | `twoPointFun`, `SatisfiesFKG`, `satisfiesFKG_iff_integral_mul_ge`, `IsMeasureDefiniteKernel`, `IsL1Kernel`, `WallSpace`, `graphL1CompressionExp`, `groupL1CompressionExp` |
| [`KernelTheory.lean`](Papers/arxiv_2406_04222/KernelTheory.lean) | Cone closure, $L^1$/measure-definite equivalence, wall-space Borel measure, pointwise limits, general-$V$ two-point kernels | `prop_L1_MD`, `lemma_CSV`, `prop_MD_PW_convergence`, `lemma_TPF_PD`, `lemma_TPF_MD` |
| [`HilbertKernels.lean`](Papers/arxiv_2406_04222/HilbertKernels.lean) | Hilbert & Schoenberg CND characterizations, $L^p$ norm powers ($1 < p \le 2$), finite $\sqrt{k}$ $L^1$-embeddings, geodesic union bound, coarse embeddability TFAE | `isCondNegDefKernel_iff_hilbert`, `isCondNegDefKernel_iff_schoenberg`, `isCondNegDefKernel_lp_norm_rpow`, `exists_isL1Kernel_sqrt_of_finite`, `twoPointFun_ge_one_sub_dist_mul`, `graphAdmitsHilbertCoarseEmbedding_tfae` |
| [`LpCompressionBridge.lean`](Papers/arxiv_2406_04222/LpCompressionBridge.lean) | Bridge between $L^p(Y,\nu)$ and $\ell^p(\mathbb{N})$ compression exponents on graphs and groups; simplicial tree evaluation | `hasLpCompressionExp_iff_hasLpCompressionWith`, `graphLpCompressionExp_eq_lpCompressionExponent`, `IsCayleyGenSet.groupL1CompressionExp_eq_lpCompressionExponent`, `graphL1CompressionExp_eq_one_of_isTree` |
| [`PoissonPercolation.lean`](Papers/arxiv_2406_04222/PoissonPercolation.lean) | Measure definiteness & wall measure of $\sqrt{k}$; coupled wall-space Poisson percolation families | `isMeasureDefiniteKernel_sqrt_of_isCondNegDefKernel`, `lemma_RS`, `wallPoissonPercolation`, `prop_GeneralConstruction`, `cor_ConstructionL1` |
| [`CoarseEmbeddability.lean`](Papers/arxiv_2406_04222/CoarseEmbeddability.lean) | Coarse embeddability via percolations (graphs & groups), infinite-graph FKG decay, finite-graph sharpness, `Multiplicative ℤ` (`Group.intSymmGenSet`) witness | `theorem_Coarse_Embeddability_fkg`, `theorem_CE`, `cor_CE_groups`, `prop_GeneralDecay`, `not_prop_GeneralDecay_of_finite`, `multiplicativeInt_fkg_percolation_witness` |
| [`CompressionExponents.lean`](Papers/arxiv_2406_04222/CompressionExponents.lean) | Compression functions, quantitative Lipschitz bounds, $L^1$-compression exponent (graphs & groups), $L^p$-extensions ($p \ge 1$, $p \in (1, 2]$), tree & `Multiplicative ℤ` witnesses | `rem_L1_Lipschitz_forward`, `theorem_L1_Compression_Functions`, `not_lpCompression_forall_zero_of_nonempty`, `theorem_L1NE`, `cor_L1NE_groups`, `rem_Lp_exponent_ge`, `rem_Lp_percolation_of_compression_fun`, `rem_Lp_percolation_of_compression`, `isTree_stretchedExp_fkg_witness`, `multiplicativeInt_compression_and_percolation_witness`, `multiplicativeInt_rem_Lp_witness` |

## Upstream Horizon Dependency

- [`PaperLib/Probability/PointProcess/PoissonFKG.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/PointProcess/PoissonFKG.lean): proves the Harris–FKG positive-association inequality (`covariance_poissonLaw_nonneg_of_monotone`, `poissonLaw_real_mul_le_inter_of_isLowerSet`, `isAssociated_of_isPoissonRandomMeasure`) for arbitrary $\sigma$-finite Poisson point processes under standard Lean axioms.

## Verification

Verified under Lean `v4.36.0` with zero `sorry`s, zero linter warnings, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Scoped build & lint: `lake build PaperLib.Probability.PointProcess.PoissonFKG` and `lake exe runLinter --no-build PaperLib.Probability.PointProcess.PoissonFKG`
- Scoped module-system & axiom audit: `lake exe module-system 'Papers.arxiv_2406_04222' PaperLib.Probability.PointProcess.PoissonFKG`, `lake exe axioms --module 'Papers.arxiv_2406_04222'`, and `lake exe axioms --module PaperLib.Probability.PointProcess.PoissonFKG`
