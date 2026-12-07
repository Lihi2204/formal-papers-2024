# Discrete Zak Transform and Multi-window Gabor Systems on Discrete Periodic Sets

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Discrete Zak Transform and Multi-window Gabor Systems on Discrete Periodic Sets*
- **Author(s)**: Najib Khachiaa
- **Copyright**: Copyright © 2024 Najib Khachiaa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03423 (`arXiv:2409.03423v3`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Namespace**: `Papers.arxiv_2409_03423`
- **Umbrella Module**: `Papers/arxiv_2409_03423.lean`

## Scope

This formalization covers the mathematical definitions, lemmas, propositions, theorems, remarks, and worked examples of `arXiv:2409.03423v3` (Sections 1–4) in Lean 4 under standard Lean axioms.

## Module Structure

| Module | Source Section | Contents |
| --- | --- | --- |
| `Papers/arxiv_2409_03423/Defs.lean` | Sections 1–3 | Periodic sets (`IsPeriodicSet`), period sections (`periodSection`), sequence subspaces (`l2Subspace`), modulation/translation operators (`modulateOp`, `translateOp`, `modulateSubspace`, `translateSubspace`), multi-window Gabor systems (`gaborSystem`), index sets (`indexSetK` / $\mathcal{K}_j$), projection matrices (`projMatrixK` / $\mathcal{K}(j)$, Lemma 9), $K\mathbb{Z}$-congruence (`IsCongruentMod`, Lemma 2), Bézout/Euclidean decompositions (Lemmas 4 and 5), and periodicity of $\operatorname{card}(\mathcal{K}_j)$ (Remark 1). |
| `Papers/arxiv_2409_03423/ZakTransform.lean` | Sections 1–3 | Discrete Zak transform (`zakFun`), Plancherel/Parseval identities and reconstruction on $\ell^2(\mathbb{Z})$ and $\ell^2(\mathbb{S})$ (Lemma 1), Zak matrices `zakMatrixF` ($Z_f$) and `zakMatrixG` ($Z_g$), reconstruction of $f \in \ell^2(\mathbb{S})$ from $Z_f$ (Lemma 3), column projection identity $Z_f(j, \theta)\mathcal{K}(j) = Z_f(j, \theta)$ (Lemma 8), rank invariance under $(M, N)$-shifts (Lemma 10), periodicity of $\operatorname{rank}(Z_g(j, \theta))$, and $\operatorname{rank}(Z_g(j, \theta)) \le \operatorname{card}(\mathcal{K}_j)$ (Proposition 2). |
| `Papers/arxiv_2409_03423/GaborZak.lean` | Sections 2–3 | Zak transform of Gabor atoms, inner-product representation via $Z_{g_l}(j, \theta)$ and $F_f(j, \theta)$, orthogonality criterion for Gabor systems in $\ell^2(\mathbb{Z})$ (Lemma 11), bounded-Zak dense subspace (`isBoundedZak`), and integral frame sandwich characterization (Lemma 12). |
| `Papers/arxiv_2409_03423/MatrixRankHelpers.lean` | Section 3 | Measurable bounded kernel-vector selection (`exists_measurable_bounded_ker_vec`), full-column-rank injectivity (`mulVec_eq_zero_of_rank_eq_ncols`), minor invertibility, and periodic a.e. lift (`ae_real_of_ae_Ico_periodic`). |
| `Papers/arxiv_2409_03423/CompletenessCharacterization.lean` | Section 3 | **Theorem 1** (`isCompleteFamily_gaborSystem_iff`, `isCompleteFamily_gaborSystem_iff_fin_div`, `isCompleteFamily_gaborSystem_iff_int`, `rank_zakMatrixG_fin_div_iff_int`): completeness of $\mathcal{G}(g, L, M, N)$ in $\ell^2(\mathbb{S})$ iff $\operatorname{rank}(Z_g(j, \theta)) = \operatorname{card}(\mathcal{K}_j)$, plus the $\mathbb{S} = \mathbb{Z}$ remark (`isCompleteFamily_gaborSystem_univ_iff`). |
| `Papers/arxiv_2409_03423/FrameCharacterization.lean` | Section 3 | **Theorem 2** (`isHilbertFrame_gaborSystem_iff`, `zakGramian_sandwich_fin_div_iff_fin`): $\mathcal{G}(g, L, M, N)$ is a frame for $\ell^2(\mathbb{S})$ with bounds $0 < A \le B$ iff $\frac{A}{M}\mathcal{K}(j) \le \sum_{l=0}^{L-1} Z_{g_l}(j, \theta)^* Z_{g_l}(j, \theta) \le \frac{B}{M}\mathcal{K}(j)$, plus the $\mathbb{S} = \mathbb{Z}$ remark (`isHilbertFrame_gaborSystem_univ_iff`). |
| `Papers/arxiv_2409_03423/PeriodCounting.lean` | Sections 2, 4 | **Lemma 13** (`card_periodSection_eq_sum_card_indexSetK`, `card_periodSection_le_of_card_indexSetK_le`, `card_periodSection_eq_iff_card_indexSetK_eq`) and **Proposition 1 (part 1)** (`card_periodSection_le_mul_of_isHilbertFrame`: $\operatorname{card}(\mathbb{S}_N) \le LM$ for any Gabor frame). |
| `Papers/arxiv_2409_03423/ModulationSets.lean` | Sections 2, 4 | **Lemma 7** (`isParsevalFrame_iff_orthonormal_iff_norm_eq_one`), **Lemma 6** (`characterization_modulate_indicator`), and **Lemmas 14, 15, and 16** (`isCompleteFamily_modulate_iUnion_iff`, `isTightFrame_modulate_iUnion_iff`, `characterization_modulate_iUnion`). |
| `Papers/arxiv_2409_03423/RieszAdmissibility.lean` | Sections 2, 4 | **Proposition 1 (part 2)** (`isRieszBasis_gaborSystem_iff_card_periodSection_eq`): a Gabor frame $\mathcal{G}(g, L, M, N)$ for $\ell^2(\mathbb{S})$ is a Riesz basis iff $\operatorname{card}(\mathbb{S}_N) = LM$. |
| `Papers/arxiv_2409_03423/TightFrameAdmissibility.lean` | Section 4 | **Theorem 3** (`exists_isCompleteFamily_gaborSystem_iff`) and **Proposition 3** (`exists_disjoint_sets_isTightFrame_gaborSystem_iff`). |
| `Papers/arxiv_2409_03423/BasisAdmissibility.lean` | Section 4 | **Theorem 4** (`exists_isParsevalFrame_gaborSystem_iff`), **Theorem 5** (`exists_orthonormalBasis_gaborSystem_iff`), and the Section 4 remark specializing to $\mathbb{S} = \mathbb{Z}$ ($N \le LM$ and $N = LM$). |
| `Papers/arxiv_2409_03423/Examples.lean` | Section 4 | Section 4 worked example $M = 3, N = 5, \mathbb{S} = \{0, 1, 2, 4\} + 5\mathbb{Z}$ ($L = 2$ frame with frame bounds $3$ and $6$, non-existence for $L = 1$, existence for $L \ge 2$) and an explicit Gabor orthonormal basis witness on $\mathbb{S}' = \{0, 1, 2\} + 5\mathbb{Z}$ ($L = 1$). |

## Main Theorem Correspondence

All statement numbers below follow the compiled continuous numbering of `khachiaa.tex` (Lemmas 1–16, Propositions 1–3, Theorems 1–5), with LaTeX `\label` tags noted where present.

| Source Result | Description | Lean Declaration(s) |
| --- | --- | --- |
| Lemma 1 (`\label{lem1.1}`) | Unitarity of discrete Zak transform $z_K : \ell^2(\mathbb{S}) \to L^2(\mathbb{S}_K \times [0,1))$ | `zak_norm_sq_l2Subspace_eq`, `zak_inner_eq`, `exists_unique_l2Subspace_of_zakData` |
| Lemma 2 | $\Delta = \{j + kM - rN\}$ is $qN$-congruent to $\mathbb{N}_{pM}$ | `isCongruentMod_delta_Ico` |
| Lemma 3 | Unique reconstruction of $f \in \ell^2(\mathbb{S})$ from Zak matrix $Z_f$ | `exists_unique_lp_of_zakMatrixF`, `exists_unique_l2Subspace_of_zakMatrixF` |
| Lemma 4 (`\label{lem1.4}`) | Unique Bézout-Euclidean decomposition $j = k_0 q + (m_0 q + r_0) p$ | `existsUnique_bezout_quot_rem` |
| Lemma 5 (`\label{lem2.5}`) | Unique index decomposition $m = j + kM - rN + \ell q N$ | `existsUnique_decomp_param` |
| Proposition 1 (`\label{KRK}`) | $\operatorname{card}(\mathbb{S}_N) \le LM$ for frames; Riesz basis iff $\operatorname{card}(\mathbb{S}_N) = LM$ | `card_periodSection_le_mul_of_isHilbertFrame`, `isRieszBasis_gaborSystem_iff_card_periodSection_eq` |
| Lemma 6 (`\label{lem2.6}`) | Finite-set modulation tight-frame, completeness, and congruence equivalence | `characterization_modulate_indicator` |
| Lemma 7 (`\label{PRO}`) | Equivalence of Riesz basis, orthonormal basis, and unit norms for Parseval frames | `isParsevalFrame_iff_orthonormal_iff_norm_eq_one` |
| Lemma 8 (`\label{lem2.8}`) | $Z_f(j, \theta)\mathcal{K}(j) = Z_f(j, \theta)$ | `zakMatrixF_mul_projMatrixK` |
| Lemma 9 (`\label{lem2.9}`) | $\mathcal{K}(j)^2 = \mathcal{K}(j)$ and $\mathcal{K}(j)^* = \mathcal{K}(j)$ | `projMatrixK_mul_self`, `conjTranspose_projMatrixK` |
| Proposition 2 (`\label{prop2.1}`) | Periodicity of $\operatorname{rank}(Z_g(j, \theta))$ and $\operatorname{rank}(Z_g(j, \theta)) \le \operatorname{card}(\mathcal{K}_j)$ | `rank_zakMatrixG_periodic_j`, `rank_zakMatrixG_periodic_theta`, `rank_zakMatrixG_le_card_indexSetK` |
| Lemma 10 (`\label{lem2.2}`) | $\operatorname{rank}(Z_g(j, \theta)) = \operatorname{rank}(Z_g(j + k'M + r'N, \theta))$ | `rank_zakMatrixG_add_mul` |
| Remark 1 (`\label{rem1}`) | $\frac{M}{q}$-periodicity of $\operatorname{card}(\mathcal{K}_j)$ | `card_indexSetK_eq_tsum`, `card_indexSetK_periodic`, `forall_card_indexSetK_iff_fin` |
| Lemma 11 (`\label{lem2.4}`) | Orthogonality characterization of $\mathcal{G}(g, L, M, N)$ in $\ell^2(\mathbb{Z})$ | `orthogonal_gaborSystemAmbient_iff` |
| Theorem 1 (`\label{prop3.5}`) | Completeness characterization of $\mathcal{G}(g, L, M, N)$ in $\ell^2(\mathbb{S})$ | `isCompleteFamily_gaborSystem_iff`, `isCompleteFamily_gaborSystem_iff_fin_div`, `rank_zakMatrixG_fin_div_iff_int` |
| Theorem 2 (`\label{prop3.6}`) | Frame characterization of $\mathcal{G}(g, L, M, N)$ in $\ell^2(\mathbb{S})$ | `isHilbertFrame_gaborSystem_iff`, `zakGramian_sandwich_fin_div_iff_fin` |
| Lemma 12 (`\label{lem3.7}`) | Integral Zak Gramian frame sandwich on dense bounded-Zak subspace | `isHilbertFrame_gaborSystem_iff_integral_boundedZak` |
| Section 3 Remark | Specialization of Theorems 1 and 2 to $\mathbb{S} = \mathbb{Z}$ | `isCompleteFamily_gaborSystem_univ_iff`, `isHilbertFrame_gaborSystem_univ_iff` |
| Lemma 13 (`\label{lem4.1}`) | $\operatorname{card}(\mathbb{S}_N) = \sum_{j} \operatorname{card}(\mathcal{K}_j)$ and $\operatorname{card}(\mathcal{K}_j) \le qL$ bounds | `card_periodSection_eq_sum_card_indexSetK`, `card_periodSection_le_of_card_indexSetK_le`, `card_periodSection_eq_iff_card_indexSetK_eq` |
| Lemma 14 (`\label{lem4.2}`) | Disjoint-union modulation completeness characterization | `isCompleteFamily_modulate_iUnion_iff` |
| Lemma 15 (`\label{lem4.3}`) | Disjoint-union modulation tight-frame characterization | `isTightFrame_modulate_iUnion_iff` |
| Lemma 16 (`\label{lem4.4}`) | Disjoint-union modulation four-way equivalence | `characterization_modulate_iUnion` |
| Theorem 3 (`\label{prop4.5}`) | Admissibility of complete $L$-window Gabor systems: $\operatorname{card}(\mathcal{K}_j) \le qL$ | `exists_isCompleteFamily_gaborSystem_iff` |
| Proposition 3 (`\label{prop4.6}`) | Tight indicator frames with bound $M$ from disjoint subsets iff $\operatorname{card}(\mathcal{K}_j) \le qL$ | `exists_disjoint_sets_isTightFrame_gaborSystem_iff` |
| Theorem 4 (`\label{cor4.7}`) | Admissibility of Parseval and general $L$-window Gabor frames: $\operatorname{card}(\mathcal{K}_j) \le qL$ | `exists_isParsevalFrame_gaborSystem_iff` |
| Theorem 5 (`\label{prop4.8}`) | Admissibility of $L$-window Gabor orthonormal and Riesz bases: $\operatorname{card}(\mathcal{K}_j) = qL$ | `exists_orthonormalBasis_gaborSystem_iff` |
| Section 4 Remark | Specialization of Theorems 4 and 5 to $\mathbb{S} = \mathbb{Z}$ ($N \le LM$ and $N = LM$) | `exists_isParsevalFrame_gaborSystem_univ_iff`, `exists_orthonormalBasis_gaborSystem_univ_iff` |
| Section 4 Example | $M=3, N=5, \mathbb{S}=\{0,1,2,4\}+5\mathbb{Z}, L=2$, frame bounds $3$ and $6$ | `isHilbertFrame_exampleWindows`, `not_exists_single_window_gaborFrame_example` |

## Formalization Notes

- **Explicit finiteness hypotheses (`E.Finite`)**: In Lemmas 6 and 14–16 (`characterization_modulate_indicator`, `isCompleteFamily_modulate_iUnion_iff`, `isTightFrame_modulate_iUnion_iff`, and `characterization_modulate_iUnion`), the formalization includes the explicit hypothesis `E.Finite` (resp. `∀ l, (E l).Finite`). This condition is mathematically forced by the requirement $\chi_E \in \ell^2(E)$ (since $\sum_{j \in E} 1^2 < \infty$ iff $E$ is finite). Similarly, Proposition 3 (`exists_disjoint_sets_isTightFrame_gaborSystem_iff`) includes `∀ l, (E l).Finite` and `∀ l, E l ⊆ S` inside the existential witness, both forced by $\chi_{E_l} \in \ell^2(\mathbb{S})$.
- **Self-contained proofs of background citations**: Results cited without proof in the source preprint—namely Proposition 1 (`\label{KRK}`), Lemma 6 (`\label{lem2.6}`), Lemma 7 (`\label{PRO}`, generalized to arbitrary complex Hilbert spaces and index types), and Lemma 11 (`\label{lem2.4}`)—are proved in full from first principles under standard Lean axioms.
- **Theorem 1 equivalences**: `isCompleteFamily_gaborSystem_iff` exports `(1) ↔ (2) ∧ (3)` in parallel with Theorem 2 (`isHilbertFrame_gaborSystem_iff`), while `rank_zakMatrixG_fin_div_iff_int` (`(2) ↔ (3)`), `isCompleteFamily_gaborSystem_iff_fin_div` (`(1) ↔ (2)`), and `isCompleteFamily_gaborSystem_iff_int` (`(1) ↔ (3)`) are exported separately for direct application.
