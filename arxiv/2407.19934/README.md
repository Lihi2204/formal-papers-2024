# Graph Fourier Transform Enhancement through Envelope Extensions (`arXiv:2407.19934v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, examples, and network-metric formulas from:

> Ali Bagheri Bardi, Taher Yazdanpanah, Milos Dakovic, and Ljubisa Stankovic,
> *Graph Fourier Transform Enhancement through Envelope Extensions*,
> arXiv preprint [`arXiv:2407.19934v1`](https://arxiv.org/abs/2407.19934) (`Invertibility.tex`, submitted 2024-07-29).

All Lean modules live strictly inside `namespace Papers.arxiv_2407_19934` and are verified with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled LaTeX source `Invertibility.tex` of *Graph Fourier Transform Enhancement through Envelope Extensions* (`arXiv:2407.19934v1`). Each discrepancy is witnessed by an explicit counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2407_19934`, paired with its adjusted formulation.

1. **Proof of Theorem 3, Step 2 (`Invertibility.tex:341`): Missing permutation signs in the determinant formula**
   - **Source statement**: Line 341 writes
     $$|\det(\mathbf{A}_{\text{Inv}})| = \sum_{\sigma} \prod_{0 \le i \le N-1} a_{i,\sigma(i)},$$
     omitting the permutation sign $\mathrm{sgn}(\sigma)$ (evaluating the permanent instead of the absolute value of the determinant).
   - **Counterexample**: [`Papers.arxiv_2407_19934.erratum_edge_step2_abs_det_eq_sum_prod_false`](Papers/arxiv_2407_19934/ExtensionTheorem.lean) and [`Papers.arxiv_2407_19934.fin3_abs_det_ne_sum_prod_witness`](Papers/arxiv_2407_19934/ExtensionTheorem.lean) exhibit an invertible $\{0, 1\}$-adjacency matrix on `Fin 3` with $|\det A| = 1 \neq 3 = \sum_\sigma \prod_i a_{i,\sigma(i)}$.
   - **Formalization**: [`Papers.arxiv_2407_19934.exists_perm_prod_ne_zero_of_det_ne_zero`](Papers/arxiv_2407_19934/ExtensionTheorem.lean) proves directly from the signed Leibniz formula that $\det M \neq 0$ implies the existence of a permutation $\sigma$ with $\prod_i M_{i,\sigma(i)} \neq 0$, preserving Step 2 and all downstream results.

2. **Proof of Theorem 3, Step 3 (`Invertibility.tex:351`): Absolute vs. modular differences in $\Gamma_0$**
   - **Source statement**: Line 351 defines $\Gamma_0 = \{|a - b| : (a, b) \in E\}$ and $\Gamma = \Gamma_0 \cup \{1\}$, whereas the Cayley digraph definition in Appendix A (`Invertibility.tex:930–933`) places an arc $(m, n)$ iff $n - m \in \Gamma \pmod N$.
   - **Counterexample**: [`Papers.arxiv_2407_19934.erratum_edge_step3_abs_diff_cayley_false`](Papers/arxiv_2407_19934/ExtensionTheorem.lean) constructs a Hamiltonian `Fin 4` digraph ($0 \to 1 \to 2 \to 3 \to 0$ plus $(1, 0)$) for which the literal $|a - b|$ formula produces $\Gamma_{\mathrm{lit}} = \{1\}$ and fails to admit any bijective digraph homomorphism into $\mathrm{Cay}(\mathbb{Z}_4, \Gamma_{\mathrm{lit}})$.
   - **Formalization**: [`Papers.arxiv_2407_19934.exists_bijective_hom_cayleyDigraphZMod_of_hasDirectedHamiltonCycle`](Papers/arxiv_2407_19934/ExtensionTheorem.lean) and [`Papers.arxiv_2407_19934.theorem_edge_embed_cayley`](Papers/arxiv_2407_19934/ExtensionTheorem.lean) use modular differences $\psi^{-1}(v) - \psi^{-1}(u) \in \mathbb{Z}_N$.

3. **Section II.B (`Invertibility.tex:443`): Sign of the column perturbation term**
   - **Source statement**: Line 443 writes $\mathbf{A}\mathbf{w}_k - \lambda_k \mathbf{w}_k = \mathbf{Q}\mathbf{w}_k$, whereas $\mathbf{A}_e = \mathbf{A} + \mathbf{Q}$ (line 424) and $-(\mathbf{A}\mathbf{V} - \mathbf{V}\mathbf{D}) = \mathbf{Q}\mathbf{V}$ (line 437) give $\mathbf{A}\mathbf{w}_k - \lambda_k \mathbf{w}_k = -\mathbf{Q}\mathbf{w}_k$.
   - **Counterexample**: [`Papers.arxiv_2407_19934.erratum_spectral_col_sign_false`](Papers/arxiv_2407_19934/SpectralPerturbationAndExamples.lean) exhibits the $N = 2$ line shift $S$ and cyclic extension $C_1$ at column $k = 0$.
   - **Formalization**: [`Papers.arxiv_2407_19934.mulVec_col_sub_smul_col_eq`](Papers/arxiv_2407_19934/SpectralPerturbationAndExamples.lean) establishes the signed identity `A *ᵥ Vmat.col k - d k • Vmat.col k = -(Q *ᵥ Vmat.col k)`; norm-based indices $(\delta_{\mathbf{V}}, \Delta_{\mathbf{V}})$ are unaffected.

4. **Example 6 (`Invertibility.tex:524`): Condition number of $\mathbf{V}_w$ when $w > 1$**
   - **Source statement**: Line 524 writes $k(\mathbf{V}_w) = 1 / w^{(N-1)/N}$ unconditionally after discussing $w \le 1$ at line 519. When $w > 1$ and $N \ge 2$, the diagonal scaling matrix $\mathbf{E}_w$ has maximum singular value $w^{(N-1)/N}$ and minimum singular value $1$, giving $k(\mathbf{V}_w) = w^{(N-1)/N} > 1 > 1 / w^{(N-1)/N}$.
   - **Counterexample**: [`Papers.arxiv_2407_19934.erratum_ex10_cond_gt_one_false`](Papers/arxiv_2407_19934/SpectralPerturbationAndExamples.lean) refutes $k(\mathbf{V}_w) = 1 / w^{(N-1)/N}$ for all $N \ge 2$ and $w > 1$.
   - **Formalization**: [`Papers.arxiv_2407_19934.l2CondNumber_weightedCyclic_of_le_one`](Papers/arxiv_2407_19934/SpectralPerturbationAndExamples.lean) ($0 < w \le 1$) and [`Papers.arxiv_2407_19934.l2CondNumber_weightedCyclic_of_one_le`](Papers/arxiv_2407_19934/SpectralPerturbationAndExamples.lean) ($1 \le w$).

5. **Example 10 (`Invertibility.tex:629–634`): Impulse normalization factor and wrap-around weight discrepancy**
   - **Source statement**: Lines 629–630 write $\delta[m] \ast \delta[n] = \sqrt{N}\delta[m+n]$ (instead of $\frac{1}{\sqrt{N}}\delta[m+n]$ under the normalized convolution Eq. (547)), and lines 630–634 conclude that $w^{-(m+n)/N} \mathbf{E}_w(\delta[m+n]) = \delta[m+n]$ and hence $\ostar_w = \ast$ for arbitrary positive $w > 0$. Because $\mathbf{E}_w$ evaluates $(m+n) \bmod N$, wrap-around pairs with $m + n \ge N$ acquire an extra factor $w^{-1}$.
   - **Counterexamples**: [`Papers.arxiv_2407_19934.erratum_ex6_sqrt_factor_false`](Papers/arxiv_2407_19934/SpectralPerturbationAndExamples.lean) refutes the $\sqrt{N}$ scalar at $N = 2, w = 1$, and [`Papers.arxiv_2407_19934.erratum_ex6_ne_dspCyclicConv_of_ne_one`](Papers/arxiv_2407_19934/SpectralPerturbationAndExamples.lean) refutes $\ostar_w = \ast$ on $\delta[N-1] \ostar_w \delta[1]$ whenever $N \ge 2$, $w > 0$, and $w \neq 1$.
   - **Formalization**: [`Papers.arxiv_2407_19934.dspCyclicConv_impulse`](Papers/arxiv_2407_19934/SpectralPerturbationAndExamples.lean), [`Papers.arxiv_2407_19934.weightedCyclicConv_impulse`](Papers/arxiv_2407_19934/SpectralPerturbationAndExamples.lean), and [`Papers.arxiv_2407_19934.weightedCyclicConv_one_eq_dspCyclicConv`](Papers/arxiv_2407_19934/SpectralPerturbationAndExamples.lean) (which recovers $\ostar_1 = \ast$ when $w = 1$, sharpening the paper's optimality conclusion for $w = 1$).

6. **Appendix A (`Invertibility.tex:941`, Eq. (17)): Sign of the exponent in $\mathbf{D}$**
   - **Source statement**: Line 941 writes $\mathbf{D} = \mathrm{diag}(1, \exp(-2\pi i/N), \dots, \exp(-2\pi i(N-1)/N))$ in $\mathbf{C} = \mathfrak{F}^{-1} \mathbf{D} \mathfrak{F}$, inverting the positive exponent $+2\pi i k/N$ from Eq. (218) and Eq. (301).
   - **Counterexample**: [`Papers.arxiv_2407_19934.cayley_appendix_sign_discrepancy`](Papers/arxiv_2407_19934/FrameworkAndConvolution.lean) proves the two sides differ at $N = 3$, and [`Papers.arxiv_2407_19934.invNormDFT_mul_neg_cyclicEig_mul_normDFT`](Papers/arxiv_2407_19934/FrameworkAndConvolution.lean) shows the negative-exponent diagonal produces $\mathbf{C}^T$ instead of $\mathbf{C}$.
   - **Formalization**: [`Papers.arxiv_2407_19934.cyclicBackwardShiftMatrix_eq_conj`](Papers/arxiv_2407_19934/FrameworkAndConvolution.lean) and [`Papers.arxiv_2407_19934.cayleyAdjMatrix_eq_eigendecomp`](Papers/arxiv_2407_19934/FrameworkAndConvolution.lean) use $+2\pi i k/N$.

7. **Section II.A (`Invertibility.tex:311, 328–330`): Under-specified literal pseudo-permutation condition**
   - **Source statement**: Line 311 states: *"For a given pair $(\mathcal{R}, \mathcal{C})$, we define an $N \times N$ matrix $\mathbf{Q}$ with rank $g$ and unit non-zero entries located exclusively at the intersections of $\mathcal{R}$ and $\mathcal{C}$ as a pseudo-permutation. Notably, there are $g!$ distinct pseudo-permutations corresponding to each pair $(\mathcal{R}, \mathcal{C})$."* Taken literally, requiring only rank $g$ and $\{0, 1\}$-entries supported on $\mathcal{R} \times \mathcal{C}$ neither enforces $|\mathcal{R}| = |\mathcal{C}| = g$ nor restricts to matrices with exactly one $1$ per row in $\mathcal{R}$ and per column in $\mathcal{C}$, so that neither the $g!$ enumeration (line 311) nor Step 1 ($|\det(\mathbf{A} + \mathbf{Q})| = |\det \mathbf{A}_0|$ with $g$ added edges, lines 328–330) holds without the exact permutation-support condition.
   - **Counterexample**: [`Papers.arxiv_2407_19934.erratum_pseudoPerm_rank_literal_false`](Papers/arxiv_2407_19934/PseudoPermutation.lean) exhibits three counterexamples: (i) on `Fin 2`, $\mathcal{R} = \{0\}$, $\mathcal{C} = \{0, 1\}$, and $Q_1 = \begin{pmatrix}1 & 1\\ 0 & 0\end{pmatrix}$ satisfies the literal phrasing with $|\mathcal{R}| \neq |\mathcal{C}|$; (ii) on `Fin 2`, $\mathcal{R} = \mathcal{C} = \{0, 1\}$ and $Q_2 = \begin{pmatrix}1 & 1\\ 0 & 1\end{pmatrix}$ has rank $2$ without being a bijection; and (iii) on `Fin 3` with $\mathbf{A} = 0$, the non-bijective $Q_3$ with $6 \neq 3$ non-zero entries yields $|\det(\mathbf{A} + Q_3)| = 2 \neq 1 = |\det \mathbf{A}_0|$.
   - **Formalization**: [`Papers.arxiv_2407_19934.IsPseudoPermutation`](Papers/arxiv_2407_19934/Defs.lean) incorporates $|\mathcal{R}| = |\mathcal{C}|$ and unique-$1$-per-row-in-$\mathcal{R}$-and-column-in-$\mathcal{C}$, and [`Papers.arxiv_2407_19934.isPseudoPermutation_iff_exists_pseudoPermMatrix`](Papers/arxiv_2407_19934/PseudoPermutation.lean), [`Papers.arxiv_2407_19934.card_isPseudoPermutation`](Papers/arxiv_2407_19934/PseudoPermutation.lean), [`Papers.arxiv_2407_19934.det_add_of_isPseudoPermutation`](Papers/arxiv_2407_19934/PseudoPermutation.lean), and [`Papers.arxiv_2407_19934.totalInvCount_eq_card_isPseudoPermutation_triples`](Papers/arxiv_2407_19934/ExtensionTheorem.lean) prove the exact bijection characterization, $g!$ count, Step 1 determinant identity, and `TotalInvCount` formula directly over `IsPseudoPermutation`.

## Source & Attribution

- **Title**: *Graph Fourier Transform Enhancement through Envelope Extensions*
- **Author(s)**: Ali Bagheri Bardi, Taher Yazdanpanah, Milos Dakovic, Ljubisa Stankovic
- **Copyright**: Copyright © 2024 Ali Bagheri Bardi, Taher Yazdanpanah, Milos Dakovic, Ljubisa Stankovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19934 (`arXiv:2407.19934v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Disclosed Discrepancies

- **Formalized scope**:
  - **Section I.A–I.B (`FrameworkAndConvolution.lean`)**: GFT framework, shift-invariant filters and polynomial systems (reusing Sandryhaila–Moura cyclic-endomorphism commutativity), Definition 1 (`IsNonsingularDigraph`, `IsAdmissibleDigraph`), line and cyclic backward shift matrices (`S`, `C`), nilpotency/singularity of `lineDigraph N`, unitarity of the normalized DFT `𝔉`, and embedding of `lineDigraph N` into `Cay(ℤ_N, {1})`.
  - **Theorem 2 & Appendix A (`FrameworkAndConvolution.lean`)**: explicit power formula `A_Γ = ∑ g ∈ Γ, C ^ g.val`, DFT eigendecomposition `A_Γ = 𝔉⁻¹ * D_Γ * 𝔉`, and exact eigenvalue characterizations of non-singular and admissible Cayley digraphs.
  - **Theorem 3 & Algorithm 1 (`PseudoPermutation.lean`, `ExtensionTheorem.lean`)**: existence and cardinality of row/column dependency lists (`IsRowDepList`, `IsColDepList`), exact bijection equivalence (`IsPseudoPermutation R C Q ↔ ∃ e : R ≃ C, Q = pseudoPermMatrix K e`) and `g!` enumeration (`card_isPseudoPermutation`), rank-based non-singularization (`|det(A + Q)| = |det A₀|` directly over `IsPseudoPermutation`), 1-factor extraction and Hamiltonian cycle splicing (`≤ k` arcs, matching Figure 3), bijective Cayley digraph embedding (`theorem_edge_embed_cayley`, `theorem_edge_embed_cayley_iso`, `theorem_edge_embed_cayley_all`), Algorithm 1 soundness, `TotalInvCount = β_Dep_Col * β_Dep_Row * g!`, and the sharpness example showing unweighted simple extensions need not preserve invertibility without general/weighted support (`exists_digraph_no_simple_isNonsingularExtension`).
  - **Section II.B & Example 6 (`SpectralPerturbationAndExamples.lean`)**: eigenvector perturbation identities (`-(A * V - V * D) = Q * V`), linear scaling of `(δ_V, Δ_V)` vs. scale invariance of `κ(V)`, `δ_V ≤ Δ_V`, Bauer–Fike spectral perturbation bounds, characteristic polynomial `λ^N - w` and eigendecomposition `V_w = E_w * 𝔉⁻¹` for weighted cyclic extensions `C_w`, exact formulas for `Δ_{V_w}`, `δ_{V_w}`, and `κ(V_w)` (covering both `0 < w ≤ 1` and `1 ≤ w`), and formal verification of the `N = 16, w = 0.01` condition-number bound `74.989 < κ(V_w) < 74.990`.
  - **Section II.C, Theorem 8 & Example 10 (`FrameworkAndConvolution.lean`, `SpectralPerturbationAndExamples.lean`)**: classical normalized DSP convolution theorem, uniqueness of polynomial filter convolution kernels, Theorem 8 constructing commutative bilinear convolution products for every admissible digraph via Lagrange interpolation, Remark 9 (`s_h = V * d_h`), and exact closed-form analysis of the weighted cyclic convolution `⋆_w` on unit impulses.
  - **Section III & Appendix B (`NetworkMetrics.lean`)**: formal definitions and analytic properties of PageRank step (`pageRankStep`, nonnegativity, mass conservation, `ℓ¹`-contraction, fixed-point uniqueness), tie-free Kendall's tau (`kendallTauNoTies`, bridged to `ProbabilityTheory.kendallTauB`), motif density (`motifDensity`), core-periphery score (`corePeripheryScore`), and local clustering coefficient (`localClusteringCoeff`, bridged to `SimpleGraph.vertexClusteringCoeff`), together with `Fin 5` line/cycle witnesses and the Section III combinatorial product `15495 * 5 * 4! = 1859400`.
- **Out of formal scope**: Empirical numerical experiments and plots on the 70-vertex Illinois high-school friendship dataset in Section III (spectral clustering, exhaustive enumeration of the 7,243-sample set, and empirical distributions of Kendall's tau and envelope heatmaps) are empirical data analyses rather than mathematical theorems; only the combinatorial count `TotalInvCount` arithmetic and the exact definitions of all Appendix B metrics are formalized.
- **Compiled formula discrepancies repaired (`## Formalization Notes`)**: Seven minor statement/formula discrepancies in `Invertibility.tex` are formally shown not to hold as stated via counterexample under standard Lean axioms and repaired with their exact statements in `## Formalization Notes`.

## Module Map

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2407_19934/Defs.lean) | Sec. I.A–I.B, II.A–II.C, App. A | `gftMatrix`, `IsNonsingularDigraph`, `IsAdmissibleDigraph`, `lineDigraph`, `cyclicBackwardShiftMatrix`, `normDFT`, `cayleyDigraphZMod`, `IsRowDepList`, `IsColDepList`, `IsPseudoPermutation`, `pseudoPermMatrix`, `spectralErrorDelta`, `spectralErrorSmallDelta`, `weightedCyclicMatrix`, `dspCyclicConv`, `IsConvolutionProduct` |
| [`FrameworkAndConvolution.lean`](Papers/arxiv_2407_19934/FrameworkAndConvolution.lean) | Sec. I.A–I.B, Sec. II.A (Thm. 2), Sec. II.C (Thm. 8), App. A | `isShiftInvariantFilter_iff_exists_systemMatrix_of_isAdmissible`, `not_isAdmissibleDigraph_lineDigraph`, `cayleyAdjMatrix_eq_eigendecomp`, `isAdmissibleDigraph_cayleyDigraphZMod_iff`, `cayley_appendix_sign_discrepancy`, `normDFT_mulVec_dspCyclicConv`, `lagrange_reconstruct_signal`, `exists_isConvolutionProduct_of_isAdmissibleDigraph` |
| [`PseudoPermutation.lean`](Papers/arxiv_2407_19934/PseudoPermutation.lean) | Sec. II.A (Dep. Lists, Thm. 3 Step 1, Rem. 4) | `exists_isRowDepList`, `exists_isColDepList`, `isPseudoPermutation_iff_exists_pseudoPermMatrix`, `card_isPseudoPermutation`, `det_add_of_isPseudoPermutation`, `isUnit_add_of_isPseudoPermutation`, `abs_det_add_of_isPseudoPermutation`, `erratum_pseudoPerm_rank_literal_false` |
| [`ExtensionTheorem.lean`](Papers/arxiv_2407_19934/ExtensionTheorem.lean) | Sec. II.A (Thm. 3 Steps 2–3, Algorithm 1, Eq. (14)) | `exists_hasDirectedHamiltonCycle_by_splicing`, `theorem_edge_embed_cayley`, `theorem_edge_embed_cayley_all`, `erratum_edge_step2_abs_det_eq_sum_prod_false`, `erratum_edge_step3_abs_diff_cayley_false`, `isAdmissibleExtension_of_isPseudoPermutation`, `totalInvCount_eq_card_isPseudoPermutation_triples` |
| [`SpectralPerturbationAndExamples.lean`](Papers/arxiv_2407_19934/SpectralPerturbationAndExamples.lean) | Sec. II.B, Ex. 6, Ex. 10 | `mulVec_col_sub_smul_col_eq`, `erratum_spectral_col_sign_false`, `exists_norm_sub_le_l2CondNumber_mul_of_extension_hasEigenvalue`, `charpoly_weightedCyclicMatrix`, `l2CondNumber_weightedCyclic_of_le_one`, `erratum_ex10_cond_gt_one_false`, `l2CondNumber_weightedCyclic_16_bounds`, `weightedCyclicConv_impulse`, `erratum_ex6_sqrt_factor_false`, `erratum_ex6_ne_dspCyclicConv_of_ne_one`, `weightedCyclicConv_one_eq_dspCyclicConv` |
| [`NetworkMetrics.lean`](Papers/arxiv_2407_19934/NetworkMetrics.lean) | Sec. I.B (Figs. 1–2), Sec. III, App. B | `pageRankStep_fixedPoint_unique`, `kendallTauNoTies_eq_kendallTauB`, `motifDensity_mem_Icc`, `corePeripheryScore_pos_iff`, `vertexClusteringCoeff_eq_localClusteringCoeff`, `not_isNonsingularDigraph_lineDigraph_five`, `totalInvCount_highschool_arithmetic` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2407_19934
lake exe axioms --module Papers.arxiv_2407_19934
```
