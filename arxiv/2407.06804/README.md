# The sharp constants in the real anisotropic Littlewood’s $4/3$ inequality and applications

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Nicolás Caro-Montoya, Daniel Núñez-Alarcón, Diana Serrano-Rodríguez
- **Venue**: *Proceedings of the American Mathematical Society* (2025)
- **arXiv**: [arXiv:2407.06804v3](https://arxiv.org/abs/2407.06804) (unpinned latest version submitted/updated `2025-10-06`)
- **DOI**: https://doi.org/10.1090/proc/17367
- **Axiom Scope**: Verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

- **Candidate constant domain $[1, \infty)$ vs. $[0, \infty]$ for $\mathsf{C}_{\infty, s}(X)$**: In Section 4 (`arXivDDN2025.tex`, line 1004), the authors restrict candidate $(q, s)$-cotype constants to $\mathsf{C} \in [1, \infty)$, under which $\mathsf{C}_{\infty, s}(X) = 1$ holds for every real seminormed space $X$ (`iInf_ge_one_hasQSCotype_top_one`). Over the unconstrained $[0, \infty]$ infimum `BanachLocalTheory.qsCotypeConst`, $\mathsf{C}_{\infty, s}(X) = 1$ holds for every nontrivial normed space `[Nontrivial X]` (`qsCotypeConst_top_one_eq_one`, `qsCotypeConst_top_eq_one_paper`).
- **Exponent-region figures and open complex problem**: All geometric regions illustrated in `Figure1.pdf`–`Figure3.pdf` (`\textsf{N}`, `\textsf{RI}`–`\textsf{RIV}`, `\textsf{CI}`) are defined explicitly by algebraic inequalities in `arXivDDN2025.tex` and formalized directly in [`RealAnisotropic.lean`](Papers/arxiv_2407_06804/RealAnisotropic.lean) and [`ComplexAnisotropic.lean`](Papers/arxiv_2407_06804/ComplexAnisotropic.lean). Problem `\ref{Problem1}` (real sharp constants) is completely solved by Theorem `\ref{main-Lab^R}`, while Problem `\ref{Problem2}` (exact values of $\mathsf{L}_{a, b}^{\mathbb{C}}$ in the interior region $1 < 1/a + 1/b \le 3/2$ outside $(1, 2)$ and $(2, 1)$) remains open in the paper.
- **Formalization notes**: None (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *The sharp constants in the real anisotropic Littlewood’s $4/3$ inequality and applications*
- **Author(s)**: Nicolás Caro-Montoya, Daniel Núñez-Alarcón, Diana Serrano-Rodríguez
- **Copyright**: Copyright © 2025 Nicolás Caro-Montoya, Daniel Núñez-Alarcón, Diana Serrano-Rodríguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06804 (`arXiv:2407.06804`, unpinned latest version submitted/updated `2025-10-06`); DOI: https://doi.org/10.1090/proc/17367; *Proceedings of the American Mathematical Society*.
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated Lean 4 formalization adapted from the source paper, translating and formalizing its mathematical definitions, intermediate lemmas, propositions, theorems, corollaries, remarks, and proofs across `Papers/arxiv_2407_06804/` (with reusable Banach local theory foundations in `PaperLib/Analysis/BanachLocalTheory/`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

- [`Papers/arxiv_2407_06804.lean`](Papers/arxiv_2407_06804/): Top-level entry point re-exporting all seven paper modules in `namespace Papers.arxiv_2407_06804`.
- [`BilinearNorms.lean`](Papers/arxiv_2407_06804/BilinearNorms.lean): Canonical coordinate vectors `basisVec`, operator norms of continuous bilinear forms `A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)`, anisotropic mixed norms `bilinAnisoENorm a b A` ($\|A\|_{a, b}$), finite-matrix truncation `mkBilinFinset`, and supremum approximations.
- [`AnisotropicInterpolation.lean`](Papers/arxiv_2407_06804/AnisotropicInterpolation.lean): Admissibility predicate `IsAdmissibleAniso`, optimal constants `anisoLittlewoodConst` ($\mathsf{L}_{a, b}^{\mathbb{K}}$), mixed-norm Minkowski inequality (Remark `\ref{minkowski}`), transpose duality, and Hölder/Riesz–Thorin log-convexity interpolation (Proposition `\ref{interpol}`).
- [`BilinearTestForms.lean`](Papers/arxiv_2407_06804/BilinearTestForms.lean): Extremal test forms establishing sharp lower bounds and necessity conditions: unit coordinate form ($1 \le \mathsf{L}_{a, b}^{\mathbb{K}}$), Hadamard form $A_0$ ($\mathsf{L}_{a, b}^{\mathbb{R}} \ge 2^{\max\{0, 1/a + 1/b - 1\}}$), Zalduendo's $c_0^* = \ell_1$ functional (Remark `\ref{0<s<1;(s,infty)and(infty,s)nonadmissible}`), and $2^n \times 2^n$ Walsh matrices ($1/a + 1/b \le 3/2$).
- [`RealAnisotropic.lean`](Papers/arxiv_2407_06804/RealAnisotropic.lean): Rademacher sine functions `rademacherSin`, Pełczyński–Szarek $2^{1/a}$ inequality (Proposition `\ref{radem-cota-2^1/a}`), boundary/conjugate bounds over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (Lemma `\ref{La1^K<=2^1/a}`, Remark `\ref{L1infty=Linfty1=1}`, Remark `\ref{Lab^K=1;ab>=2}`, Lemma `\ref{Laa^*^K=1}`), and the complete four-region proof of the real sharp constants $\mathsf{L}_{a, b}^{\mathbb{R}} = 2^{\max\{0, 1/a + 1/b - 1\}}$ (Theorem `\ref{main-Lab^R}`, completely resolving Problem `\ref{Problem1}`).
- [`ComplexAnisotropic.lean`](Papers/arxiv_2407_06804/ComplexAnisotropic.lean): Complex upper bounds via Sawa's sharp $L^1$–$L^2$ Steinhaus Khintchine constant $2 / \sqrt{\pi}$ (Lemma `\ref{cota-La1^C}`, Theorem `\ref{main-Lab^C}`) and the complete admissibility equivalence (Proposition `\ref{Lab-weak}`).
- [`SteinhausVariants.lean`](Papers/arxiv_2407_06804/SteinhausVariants.lean): Optimal Steinhaus Khintchine constants `steinhausKhintchineConst` ($\mathsf{S}_r$), discrete roots-of-unity bilinear norms `rootsOfUnityBilinNorm` ($\|A\|_M$) and Proposition `\ref{cota-||A||_M}`, phase invariance (Lemma `\ref{E_M(a)=E_M(aw)}`), Blei–Khinchin inequality (Theorem `\ref{blei-khinchin}`, Remark `\ref{EM(a),M=2}`), Corollary `\ref{S_r<=L1r}`, Lemma `\ref{L_r1<=S_r}`, and Theorem `\ref{Sr=L1r^C=Lr1^C}` ($\mathsf{S}_r = \mathsf{L}_{1, r}^{\mathbb{C}} = \mathsf{L}_{r, 1}^{\mathbb{C}}$) together with $\mathsf{L}_{1, 2}^{\mathbb{C}} = \mathsf{L}_{2, 1}^{\mathbb{C}} = 2 / \sqrt{\pi}$ (`\eqref{L_12^C;L_21^C}`).
- [`CotypeL1.lean`](Papers/arxiv_2407_06804/CotypeL1.lean): $[0, 1]$ Rademacher-sine $(q, s)$-cotype characterization (`\eqref{eq-cotype-(q,s)}`), Propositions `\ref{max-xj<=rademacher}`, `\ref{Kahane}`, and `\ref{Kahane-specific}`, and the Section 4 Main Theorem establishing $2^{1/q} \le \mathsf{C}_{q, s}(\ell_1(\mathbb{K})) \le 2^{1/q + \max\{1/s - 1, 0\}}$ and $\mathsf{C}_{q, s}(\ell_1(\mathbb{K})) = 2^{1/q}$ for all $q \in [2, \infty]$ and $s \in [1, \infty)$.

## Source-to-Lean Correspondence

| Paper Reference (`arXivDDN2025.tex`) | Lean Declaration (`Papers.arxiv_2407_06804.*`) |
| --- | --- |
| Eq. `\eqref{normaAab}` (`\tag{\maltese}`, `‖A‖_{a,b}`) | `bilinAnisoENorm`, `IsAdmissibleAniso`, `anisoLittlewoodConst` |
| Prop. `\ref{Lab-weak}` | `exists_isAdmissibleAniso_iff`, `exists_isAdmissibleAniso_iff_of_lt_top` |
| Remark `\ref{0<s<1;(s,infty)and(infty,s)nonadmissible}` | `zalduendoBilinFormLeft`, `zalduendoBilinFormRight`, `not_isAdmissibleAniso_of_lt_one_left`, `not_isAdmissibleAniso_of_lt_one_right` |
| Remark `\ref{Lab^K=1;ab>=2}` | `bilinAnisoENorm_two_two_le`, `anisoLittlewoodConst_eq_one_of_two_le` |
| Remark `\ref{minkowski}` | `tsum_rpow_tsum_rpow_le_mixed`, `bilinAnisoENorm_le_bilinFlip` |
| Theorem `\ref{main-Lab^R}` | `bilinAnisoENorm_le_two_rpow_max_mul_enorm`, `anisoLittlewoodConst_real_eq_two_rpow_max` |
| Eq. `\eqref{rademacher}` & Prop. `\ref{radem-cota-2^1/a}` | `rademacherSin`, `norm_toLp_le_two_rpow_mul_integral_rademacherSin`, `not_forall_norm_toLp_le_integral_rademacherSin_of_lt` |
| Lemma `\ref{La1^K<=2^1/a}` | `bilinAnisoENorm_le_two_rpow_mul_enorm_of_two_le`, `anisoLittlewoodConst_one_right_le` |
| Remark `\ref{L1infty=Linfty1=1}` | `bilinAnisoENorm_one_top_le`, `anisoLittlewoodConst_top_one`, `anisoLittlewoodConst_one_top` |
| Prop. `\ref{interpol}` | `bilinAnisoENorm_le_rpow_mul_rpow`, `bilinAnisoENorm_le_rpow_mul_rpow_of_one_le` |
| Lemma `\ref{Laa^*^K=1}` | `holderConjENNReal`, `bilinAnisoENorm_holderConj_le`, `anisoLittlewoodConst_holderConj_eq_one` |
| Eq. `\eqref{Lab^R-incomplete}` | `anisoLittlewoodConst_real_eq_of_le_two` |
| Lemma `\ref{cota-La1^C}` | `bilinAnisoENorm_complex_one_right_le`, `anisoLittlewoodConst_complex_one_right_le` |
| Theorem `\ref{main-Lab^C}` | `bilinAnisoENorm_complex_le_four_div_pi_rpow_max`, `anisoLittlewoodConst_complex_le_four_div_pi_rpow_max`, `anisoLittlewoodConst_complex_eq_one_of_inv_add_inv_le_one` |
| Eqs. `\eqref{eq-E_2(a)}`, `\eqref{int-E_2(a)}`, `\eqref{def-Sr}` | `norm_toLp_le_two_rpow_mul_expect_signs`, `steinhausMoment_one_eq_iteratedTwoPiIntegral`, `steinhausKhintchineConst`, `steinhausKhintchineConst_two_eq_sawaConst` |
| Prop. `\ref{cota-||A||_M}` | `finBilinPolydiscNorm`, `rootsOfUnityBilinNorm`, `rootsOfUnityBilinNorm_le_finBilinPolydiscNorm_and_le_sec` |
| Eqs. `\eqref{def-E_M(a)}`, `\eqref{E_M-tends-to-E}` & Lemma `\ref{E_M(a)=E_M(aw)}` | `discreteRootsAvg`, `tendsto_discreteRootsAvg_steinhausMoment_one`, `discreteRootsAvg_mul_rootOfUnity` |
| Theorem `\ref{blei-khinchin}` & Remark `\ref{EM(a),M=2}` | `blei_khintchine_inequality`, `norm_toLp_le_anisoLittlewoodConst_real_mul_discreteRootsAvg_two` |
| Corollary `\ref{S_r<=L1r}` & Lemma `\ref{L_r1<=S_r}` | `steinhausKhintchineConst_le_anisoLittlewoodConst_one_left`, `anisoLittlewoodConst_one_right_le_steinhausKhintchineConst` |
| Theorem `\ref{Sr=L1r^C=Lr1^C}` & Eq. `\eqref{L_12^C;L_21^C}` | `steinhausKhintchineConst_eq_anisoLittlewoodConst_complex`, `anisoLittlewoodConst_complex_one_two_eq`, `anisoLittlewoodConst_complex_two_one_eq` |
| Eq. `\eqref{eq-cotype-(q,s)}` & Prop. `\ref{max-xj<=rademacher}` | `hasQSCotype_iff_intervalIntegral_rademacherSin`, `norm_toLp_top_le_intervalIntegral_rademacherSin`, `qsCotypeConst_top_one_eq_one`, `iInf_ge_one_hasQSCotype_top_one` |
| Prop. `\ref{Kahane}` & Prop. `\ref{Kahane-specific}` | `intervalIntegral_rademacherSin_le_kahaneConst_mul`, `hasQSCotype_iff_of_pos`, `qsCotypeConst_le_mul_kahaneConst`, `kahaneConst_eq_two_rpow_of_le_one_le_two`, `kahaneConst_one_eq_two_rpow_max_paper` |
| Section 4 Main Theorem (`\eqref{auxiliary1}`, `\eqref{2^1/q<=C_q,s}`) | `norm_toLp_lp_one_le_tsum_norm_toLp`, `qsCotypeConst_lp_one_one_le`, `qsCotypeConst_lp_one_le`, `two_rpow_inv_le_qsCotypeConst_lp_one`, `qsCotypeConst_lp_one_bounds`, `qsCotypeConst_lp_one_eq_of_one_le` |
