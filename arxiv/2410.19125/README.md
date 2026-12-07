# A Spectral Method for Multi-View Subspace Learning Using the Product of Projections (`arXiv:2410.19125v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This note records repairable discrepancies identified in the compiled LaTeX source of Renat Sergazinov, Armeen Taeb, and Irina Gaynanova, *"A spectral method for multi-view subspace learning using the product of projections"* (`arXiv:2410.19125v2`). Every discrepancy below is formally refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv-2410.19125/Errata.lean` and paired with a sharp amended theorem in the main modules.

### 1. Sign of the quadratic term `Δ₁ Δ₂` in `ε₁`, `ε₂`, and `R_𝒥`

- **Source location**: `paper_arxiv_R1.tex:228, 257` and `supplement1_technical_details_v0_arxiv_R1.tex:53, 59, 60, 109, 267, 286, 307` (`arXiv:2410.19125v2`).
- **Note**: With $\Delta_k := P_{\operatorname{col}(X_k)} - P_{\operatorname{col}(\widehat{X}_k)}$, the exact algebraic difference is
  $$P_{\operatorname{col}(X_1)} P_{\operatorname{col}(X_2)} - P_{\operatorname{col}(\widehat{X}_1)} P_{\operatorname{col}(\widehat{X}_2)} = P_{\operatorname{col}(X_1)} \Delta_2 + \Delta_1 P_{\operatorname{col}(X_2)} - \Delta_1 \Delta_2,$$
  and consequently
  $$P_{\operatorname{col}(X_1)}\bigl(P_{\operatorname{col}(X_1)} P_{\operatorname{col}(X_2)} - P_{\operatorname{col}(\widehat{X}_1)} P_{\operatorname{col}(\widehat{X}_2)}\bigr)P_{\operatorname{col}(X_2)} = P_{\operatorname{col}(X_1)}(\Delta_1 + \Delta_2 - \Delta_1 \Delta_2) P_{\operatorname{col}(X_2)}.$$
  The compiled source writes $+ \Delta_1 \Delta_2$ in $\varepsilon_1$, $\varepsilon_2$, and $R_{\mathcal{J}}$ (as well as in the perturbation expansion of $\widehat{M}$).
- **Formal counterexamples**:
  - `Papers.arxiv_2410_19125.theorem_main_literal_refuted`: on a $2 \times 2$ rank-$1$ witness with $P_1 = P_2 = \operatorname{diag}(1,0)$, $u_1 = (\tfrac{24}{25}, \tfrac{7}{25})^\top$, and $u_2 = (\tfrac{24}{25}, -\tfrac{7}{25})^\top$, we have $\sigma_1(\widehat{M}) = \tfrac{527}{625} < 1 - \varepsilon_1^{\text{lit}}$ (where $\varepsilon_1^{\text{lit}} = \tfrac{35427}{390625}$), contradicting part 1 of literal Theorem `theorem:main`.
  - `Papers.arxiv_2410_19125.thm_subspace_est_literal_refuted_plus`: the same witness satisfies the separation hypothesis $\varepsilon_1^{\text{lit}} < 1 - \tau_{\max} - \varepsilon_2^{\text{lit}}$ ($\tau_{\max} = 0$), yet yields estimated joint rank $0 \neq 1 = \dim(\mathcal{J})$, giving a counterexample to literal Theorem `thm:subspace_est`.
- **Formalization**: Replacing $+ \Delta_1 \Delta_2$ with $- \Delta_1 \Delta_2$ in `Papers.arxiv_2410_19125.epsOne`, `epsTwo`, and `jointResidual` restores `epsOne ≤ epsTwo` and all conclusions of `theorem:main` (`spectrum_product_projections`) and `thm:subspace_est` (`joint_subspace_est_error`, `subspace_est_joint_and_indiv`).

### 2. Strict inequality `> 1 - ε₁` in the joint rank estimator `rhat_𝒥`

- **Source location**: `paper_arxiv_R1.tex:240, 244` (`arXiv:2410.19125v2`).
- **Note**: Defining $\widehat{r}_{\mathcal{J}}$ as the number of singular values of $\widehat{M}$ strictly greater than $1 - \varepsilon_1$ fails at exact recovery ($\widehat{P}_k = P_k$): here $\varepsilon_1 = \varepsilon_2 = 0$, the separation condition $\varepsilon_1 < 1 - \tau_{\max} - \varepsilon_2$ holds, and all joint singular values equal $1$, so none are strictly greater than $1 - 0 = 1$.
- **Formal counterexample**: `Papers.arxiv_2410_19125.estJointRank_strict_gt_refuted`.
- **Formalization**: Using the non-strict threshold `1 - ε₁ ≤ Mhat.singularValue i` in `Papers.arxiv_2410_19125.estJointRank` recovers `estJointRank Mhat ε₁ = Module.finrank ℝ J` across the entire separation regime (`estJointRank_eq_finrank_joint`).

### 3. Variance vs. standard deviation scaling in `a:noise`, `lemma:gaussian_concentration`, and `p^{1/2}` subscript typo in `thm:probabilistic`

- **Source location**: `paper_arxiv_R1.tex:267, 285` and `supplement1_technical_details_v0_arxiv_R1.tex:147` (`arXiv:2410.19125v2`).
- **Note**: Assumption `a:noise` and Lemma `lemma:gaussian_concentration` state that entries are i.i.d. zero-mean Gaussian with **variance** $\delta_k$ (resp. $\tau$), whereas the operator-norm bound $\|L\|_2 \le C \tau (d_1^{1/2} + d_2^{1/2})$ scales linearly in $\tau$ (matching standard deviation $\tau$, i.e. variance $\tau^2$, as also used in the simulation section at `paper_arxiv_R1.tex:367`). Under variance $\tau$, $\|L\|_2$ scales as $\sqrt{\tau}$, so for any fixed $C$ the probability of $\{\|L\|_2 \le C\tau(d_1^{1/2} + d_2^{1/2})\}$ tends to $0$ as $\tau \to 0^+$. In addition, `paper_arxiv_R1.tex:285` writes $p^{1/2} + r_{\max}^{1/2}$ instead of $p_{\max}^{1/2} + r_{\max}^{1/2}$ (consistent with lines 277 and 280).
- **Formal counterexample**: `Papers.arxiv_2410_19125.lemma_gaussian_concentration_var_refuted` (for every $C \in \mathbb{R}$, constructs $\tau > 0$ and a $1 \times 1$ Gaussian matrix of variance $\tau$ whose event probability is $\le 1 - 2e^{-1}$).
- **Formalization**: Parameterizing Gaussian noise by standard deviation $\delta$ (variance $\delta^2$) in `Papers.arxiv_2410_19125.HasIIDGaussianEntries` and using $p_{\max}^{1/2}$ in `probabilisticRate` recovers `lemma_gaussian_concentration`, `lemma_linear_algebra`, `lemma_probab_*`, and `thm_probabilistic*`.

### 4. Tail probability exponent `exp(-max{n, p})` when `n < p` in `lemma:probab` and `thm:probabilistic`

- **Source location**: `supplement1_technical_details_v0_arxiv_R1.tex:159, 163, 211-218` and `paper_arxiv_R1.tex:276, 278, 281` (`arXiv:2410.19125v2`).
- **Note**: In the proof of Lemma `lemma:probab`, concentration is applied to $Z V \in \mathbb{R}^{n \times r}$ and $Z^\top U \in \mathbb{R}^{p \times r}$, whose failure probabilities are $2\exp(-\max\{n,r\}) = 2\exp(-n)$ and $2\exp(-\max\{p,r\}) = 2\exp(-p)$, respectively. When $n < p$ is fixed and $p \to \infty$, the first term $\delta(n^{1/2} + r^{1/2}) / \sigma_r(X)$ fluctuates at scale $O(1/\sigma_r)$ driven by the $n \times r$ Gaussian projection $Z V$, so the failure probability remains bounded below by a positive constant independent of $p$ and cannot be $O(\exp(-\max\{n, p\})) = O(e^{-p})$.
- **Formal counterexample**: `Papers.arxiv_2410_19125.lemma_probab_exp_max_refuted` (for every $C > 0$ and $K_0 \in \mathbb{R}$, constructs $n = 2$, $p \ge 1$, rank-$1$ $X = p^2 E_{00}$ satisfying `SignalToNoiseCondition X 1 48`, and standard Gaussian $Z$ with failure probability strictly greater than $K_0 \exp(-\max\{2, p\})$).
- **Formalization**: For general $(n, p_1, p_2)$, we prove the exact union-bound tail `1 - (2 exp(-max n p) + 2 exp(-n) + 2 exp(-p))` (`≥ 1 - 6 exp(-min n p)` for `lemma:probab` and `≥ 1 - 12 exp(-min n p_min)` for `thm:probabilistic`) in `lemma_probab_exact_general`, `lemma_probab_overest_general`, and `thm_probabilistic_general`; when $p_k \le n$, we additionally recover the literal `1 - O(exp(-max{n, p_min}))` tail (`1 - 4 exp(-max n p)` and `1 - 8 exp(-max n p_min)`) in `lemma_probab_exact_of_le`, `lemma_probab_overest_of_le`, and `thm_probabilistic`.

### 5. Multi-view residual formulas in `thm:subspace_est_multiview`

- **Source location**: `supplement1_technical_details_v0_arxiv_R1.tex:387-391, 415` (`arXiv:2410.19125v2`).
- **Note**:
  1. The individual residual $R_{\mathcal{I}_k}$ is written as $P_{\mathcal{J}} \Delta_k - \Delta_{\mathcal{J}} P_{\operatorname{col}(X_k)} + \Delta_{\mathcal{J}} \Delta_k$ with $P_{\mathcal{J}}$ instead of $P_{\mathcal{J}^\perp} = I - P_{\mathcal{J}}$ (as in `paper_arxiv_R1.tex:257`). When $\Delta_{\mathcal{J}} = 0$ and $\Delta_k$ is supported in $\mathcal{J}^\perp$, the literal expression vanishes identically even when $\mathcal{I}_k \perp \widehat{\mathcal{I}}_k$.
  2. In the joint estimation error bound, the numerator omits the outer sum over permutations $\pi \in \mathcal{P}$ (leaving free indices $i_j$ while dividing by $|\mathcal{P}|$), omits the proper-subset restriction $\mathcal{S} \subsetneq \{1,\dots,K\}$ (the $\mathcal{S} = \{1,\dots,K\}$ term cancels with $S$), and omits the alternating sign $(-1)^{K - 1 - |\mathcal{S}|}$.
- **Formal counterexamples**:
  - `Papers.arxiv_2410_19125.thm_subspace_est_multiview_indiv_literal_refuted` ($n = 3, K = 3$ diagonal witness where literal $R_{\mathcal{I}_0} = 0$ while $\|P_{\mathcal{I}_0} - P_{\widehat{\mathcal{I}}_0}\|_2 = 1$).
  - `Papers.arxiv_2410_19125.thm_subspace_est_multiview_joint_literal_refuted` ($n = 2, K = 3$ rational witness with $u = (\tfrac{3}{5}, \tfrac{4}{5})^\top$ refuting the proper-subset $\mathcal{S} \subsetneq \{1,\dots,K\}$ reading of the missing-permutation literal formula, where $\mathcal{S} = \{1,\dots,K\}$ cancels with population $S$: $\|P_{\mathcal{J}} - P_{\widehat{\mathcal{J}}}\|_2 > \tfrac{1}{3} > \tfrac{4}{15} =$ literal single-permutation RHS).
- **Formalization**: Using `indivResidual` (with $I - P_{\mathcal{J}}$) and `multiViewJointResidual` (averaging over all $\pi \in \operatorname{Perm}(\operatorname{Fin} K)$ and proper subsets $\mathcal{S} \neq \operatorname{Finset.univ}$ with sign $(-1)^{K - 1 - |\mathcal{S}|}$) proves `multiViewSymmProdProj_sub_eq_jointResidual`, `thm_subspace_est_multiview_joint`, `thm_subspace_est_multiview_indiv`, and `thm_subspace_est_multiview`.

### Note on the proof of the individual bound in `thm:subspace_est`

- **Source location**: `supplement1_technical_details_v0_arxiv_R1.tex:115` (`arXiv:2410.19125v2`).
- The informal proof applies the symmetric Davis–Kahan lemma (`lemma_kahan`) to $\widehat{\Sigma} = P_{\widehat{\mathcal{J}}^\perp} P_{\operatorname{col}(\widehat{X}_k)}$, which is in general non-symmetric when $P_{\widehat{\mathcal{J}}}$ and $P_{\operatorname{col}(\widehat{X}_k)}$ do not commute. The statement $\|P_{\mathcal{I}_k} - P_{\widehat{\mathcal{I}}_k}\|_2 \le 2 \|R_{\mathcal{I}_k}\|_2$ itself holds unconditionally without symmetry and is proved directly in `Papers.arxiv_2410_19125.indiv_subspace_est_error_general` via the singular-subspace Wedin perturbation bound `Matrix.spectralNorm_proj_sub_le_two_mul_div`.

## Source & Attribution

- **Title**: *A spectral method for multi-view subspace learning using the product of projections*
- **Author(s)**: Renat Sergazinov, Armeen Taeb, Irina Gaynanova
- **Copyright**: Copyright © 2025 Renat Sergazinov, Armeen Taeb, Irina Gaynanova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19125 (`arXiv:2410.19125v2`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, lemmas, theorems, corollaries, and proofs of `arXiv:2410.19125v2` (`paper_arxiv_R1.tex` and `supplement1_technical_details_v0_arxiv_R1.tex`) inside `namespace Papers.arxiv_2410_19125`.

- **Axioms**: Every theorem and counterexample depends strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized pillars.
- **Carriers**: Built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Submodule ℝ (EuclideanSpace ℝ (Fin n))`, `Submodule.starProjection`, `Submodule.projectionGap`, `Submodule.maxPrincipalAngle`, `Matrix.spectralNorm`, `Matrix.singularValue`, `Matrix.IsTopLeftSingularBasis`, `Matrix.truncatedSVD`, `TauCeti.Probability.stdGaussianMatrix`, `TauCeti.Probability.scaledGaussianMatrix`, and `ProbabilityTheory.gaussianReal`).
- **Formalization notes & repairs**: Five repairable discrepancies in the literal compiled statements of `arXiv:2410.19125v2` (`+ Δ₁ Δ₂` sign in `ε₁, ε₂, R_𝒥`; strict `> 1 - ε₁` threshold at `ε₁ = 0`; Gaussian variance vs. standard deviation parameterization and `p^{1/2}` subscript typo; `exp(-max{n, p})` vs. `exp(-min{n, p})` failure tail when `n < p`; and multi-view `P_𝒥` / missing permutation sum in `thm:subspace_est_multiview`) are formally refuted under standard Lean axioms in `Errata.lean` and repaired cleanly across the main modules. Full details appear in `## Formalization Notes`.
- **Empirical / algorithmic sections**: Section 4 (algorithmic heuristics / rotational bootstrap diagnostics `algo:main`), Sections 5–6 (synthetic simulations, COAD colorectal cancer and nutrigenomic mice data analyses), and Appendix B (`supplement2_experimental_details_v0_arxiv_R1.tex`) consist of algorithmic procedures, empirical studies, plots, and numerical tables rather than mathematical theorems; the analytical quantities introduced there (`eqn:noise_bound` product Marchenko–Pastur edges/density in Section 4 and `eqn:fdr` subspace TPP/FDP/F-score in Section 5) are formalized in `Defs.lean` and `Identifiability.lean`.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv-2410.19125.lean` | Root export module re-exporting all seven submodules |
| `Papers/arxiv-2410.19125/Defs.lean` | Orthogonal projection matrix bridge (`orthProj`, `colSubspace`, `colProj`), decomposition predicates (`IsTwoViewDecomp`, `IsMultiViewDecomp`), perturbation operators and residuals (repaired and literal), subspace estimator predicates, product-MP edges/density (`eqn:noise_bound`), F-score (`eqn:fdr`), and Gaussian / SNR predicates |
| `Papers/arxiv-2410.19125/Identifiability.lean` | Two-view existence & uniqueness (`lemma:identifiability`), noiseless product-of-projections decomposition and exact recovery (Section 3.1), multi-view identifiability (`lemma:identifiability-multiview`), AJIVE algebraic and eigengap comparison (Appendix A.6), and range/positivity bounds for `eqn:noise_bound` and `eqn:fdr` |
| `Papers/arxiv-2410.19125/SpectrumPerturbation.lean` | Orthogonal-sum singular value bounds (`lemma:singularbounds`), perturbation identities and `epsOne ≤ epsTwo`, deterministic spectrum clustering (`theorem:main`) and joint rank recovery, symmetric Davis–Kahan (`lemma_kahan`), and joint/individual subspace estimation error bounds (`thm:subspace_est`) |
| `Papers/arxiv-2410.19125/GaussianMatrixBounds.lean` | Sub-Gaussian MGF bridge, Gaussian matrix operator-norm concentration (`lemma:gaussian_concentration`), orthonormal invariance (`lemma:linear_algebra`), truncated-SVD basis characterization and deterministic perturbation core, and single-view probabilistic bounds (`lemma:probab`) |
| `Papers/arxiv-2410.19125/ProbabilisticBounds.lean` | Two-view probabilistic bounds for `ε₁`, `ε₂`, and joint/individual subspace estimation errors (`thm:probabilistic`), both for general `(n, p₁, p₂)` and under `max p₁ p₂ ≤ n` |
| `Papers/arxiv-2410.19125/MultiView.lean` | Multi-view symmetrized product-of-projections residual identity, population eigengap `< 1`, and joint/individual subspace estimation error bounds (`thm:subspace_est_multiview`) |
| `Papers/arxiv-2410.19125/Errata.lean` | Formal counterexamples under standard Lean axioms refuting each literal compiled-TeX discrepancy documented in `## Formalization Notes` |

## Statement Correspondence

| Paper Item (`arXiv:2410.19125v2`) | Lean Declaration(s) (`Papers.arxiv_2410_19125.*`) |
|---|---|
| Lemma `lemma:identifiability` (`paper_arxiv_R1.tex:164`) | `identifiability_existence`, `identifiability_uniqueness`, `identifiability_existsUnique` |
| Section 3.1 Noiseless PPD (`paper_arxiv_R1.tex:191`) | `prodProj_noiseless_decomp`, `symmProdProj_noiseless_decomp`, `spectralNorm_orthProj_nonOrthIndiv_lt_one`, `noiseless_prodProj_singularValues`, `noiseless_joint_recovery`, `noiseless_indiv_recovery` |
| Lemma `lemma:singularbounds` (`supplement1:6`) | `max_singularValue_le_add`, `singularValue_zero_add_sq_le` |
| Theorem `theorem:main` (`paper_arxiv_R1.tex:230`, sign-repaired) | `spectrum_product_projections`, `spectrum_product_projections_colSubspace`, `estJointRank_separation`, `estJointRank_eq_finrank_joint` |
| Lemma `lemma_kahan` (`supplement1:82`) | `davis_kahan_top_eigenspace`, `davis_kahan_top_eigenspace_bases` |
| Theorem `thm:subspace_est` (`paper_arxiv_R1.tex:255`, sign-repaired) | `joint_subspace_est_error`, `indiv_subspace_est_error_general`, `indiv_subspace_est_error`, `indiv_subspace_est_error_right`, `subspace_est_joint_and_indiv` |
| Lemma `lemma:gaussian_concentration` (`supplement1:147`, std-dev repair) | `gaussian_matrix_tail_bound`, `lemma_gaussian_concentration` |
| Lemma `lemma:linear_algebra` (`supplement1:151`) | `hasIIDGaussianEntries_mul_right`, `hasIIDGaussianEntries_transpose_mul`, `lemma_linear_algebra` |
| Lemma `lemma:probab` (`supplement1:158`, std-dev & tail repair) | `deterministic_truncatedSVD_proj_bound`, `lemma_probab_exact_general`, `lemma_probab_exact_min`, `lemma_probab_overest_general`, `lemma_probab_overest_min`, `lemma_probab_exact_of_le`, `lemma_probab_overest_of_le` |
| Theorem `thm:probabilistic` (`paper_arxiv_R1.tex:276`, std-dev, `p_max`, & tail repair) | `thm_probabilistic_epsOne_general`, `thm_probabilistic_epsOne_of_le`, `thm_probabilistic_epsTwo_general`, `thm_probabilistic_epsTwo_of_le`, `thm_probabilistic_subspace_general`, `thm_probabilistic_subspace_of_le`, `thm_probabilistic_general`, `thm_probabilistic` |
| Eq. `eqn:noise_bound` (`paper_arxiv_R1.tex:342`) | `productMpLowerEdge_nonneg`, `productMpLowerEdge_le_upperEdge`, `productMpUpperEdge_le_one`, `productMpUpperEdge_lt_one_of_sum_lt_one`, `productMpDensity_nonneg` |
| Eq. `eqn:fdr` (`paper_arxiv_R1.tex:375`) | `subspaceTPP_nonneg`, `subspaceTPP_le_one`, `subspaceFDP_nonneg`, `subspaceFDP_le_one`, `subspaceFScore_nonneg`, `subspaceFScore_le_one` |
| Lemma `lemma:identifiability-multiview` (`supplement1:371`) | `multiview_identifiability_existence`, `multiview_identifiability_uniqueness` |
| Theorem `thm:subspace_est_multiview` (`supplement1:385`, repaired) | `multiViewSymmProdProj_sub_eq_jointResidual`, `multiViewSymmProdProj_population_spectrum`, `thm_subspace_est_multiview_joint`, `thm_subspace_est_multiview_indiv`, `thm_subspace_est_multiview`, `thm_subspace_est_multiview_canonical` |
| Appendix A.6 AJIVE comparison (`supplement1:426`) | `two_mul_sumAvgProj_sq_sub_eq_symmProdProj`, `sumAvgProj_threePart_decomp`, `sumAvgProj_mul_orthIndiv`, `sumAvgProj_eigengap_half` |
| Compiled-TeX formalization notes counterexamples | `theorem_main_literal_refuted`, `thm_subspace_est_literal_refuted_plus`, `estJointRank_strict_gt_refuted`, `lemma_gaussian_concentration_var_refuted`, `lemma_probab_exp_max_refuted`, `thm_subspace_est_multiview_indiv_literal_refuted`, `thm_subspace_est_multiview_joint_literal_refuted` |
