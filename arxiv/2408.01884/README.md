# Optimal Power-Weighted Birman–Hardy–Rellich-Type Inequalities on Finite Intervals and Annuli (`arXiv:2408.01884`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fritz Gesztesy and Michael M. H. Pang, *Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and annuli* (`arXiv:2408.01884`, *Bulletin of the London Mathematical Society*, 2025).

## Scope

All compiled mathematical results in Sections 1–4 of `main.tex` — items `(I)`–`(III)`, equations `(1.1)`–`(1.13)`, Lemma 2.1, Lemma 2.2, Theorem 2.3, Theorem 2.4, Remark 2.5, Theorem 3.1, Remark 3.2(i)–(iii), Theorem 3.3, Theorem 4.1, Lemmas 4.2–4.4, Theorem 4.5, Remark 4.6, Theorems 4.7–4.8, Corollary 4.9, and Remark 4.10 — are formalized in `namespace Papers.arxiv_2408_01884` with zero `sorry`s.

In Section 1 `(I)` and Section 2, the trigonometric transcendental root equation `[2 / (1 - α)] β + tan(β ln(b / a)) = 0` in `(0, π / ln(b / a)) \ {π / [2 ln(b / a)]}` requires the sharp subcritical threshold `(α - 1) ln(b / a) < 2` (see `## Formalization Notes` below). Every trigonometric theorem from Section 2 is proved under this sharp threshold, and unified `_allAlpha` counterparts establish the sharp integral Hardy and Birman–Hardy inequalities unconditionally for all `α ∈ ℝ` across the trigonometric, critical logarithmic, and supercritical hyperbolic regimes.

## Source & Attribution

- **Title**: *Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and annuli*
- **Author(s)**: Fritz Gesztesy, Michael M. H. Pang
- **Copyright**: Copyright © 2025 Fritz Gesztesy, Michael M. H. Pang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01884 (`arXiv:2408.01884v4`, submitted August 2024); DOI: https://doi.org/10.1112/blms.70063; *Bulletin of the London Mathematical Society* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Subcritical Parameter Threshold for the Trigonometric Root Equation in Section 1 `(I)` and Section 2

- **Compiled source locations** (`main.tex`, `arXiv:2408.01884`):
  - Section 1, item `(I)`, eq. `(1.1)` (`main.tex:381`–`385`)
  - Section 2, Lemma 2.1 `(ii)`–`(iii)`, eq. `(2.4)` (`main.tex:517`–`546`)
  - Section 2, Lemma 2.2 (`main.tex:569`–`583`)
  - Section 2, Theorem 2.3, eq. `(2.21)` (`main.tex:630`–`650`)
  - Section 2, eq. `(2.26)`, Theorem 2.4, and Remark 2.5 (`main.tex:670`–`733`)

- **Statement discrepancy**:
  For $0 < a < b < \infty$ and $\alpha \in \mathbb{R} \setminus \{1\}$, eqs. `(1.1)` and `(2.21)` (and eq. `(2.4)` at $a = 1$) refer to $\beta$ as the unique solution of
  $$[2 / (1 - \alpha)] \beta + \tan(\beta \ln(b / a)) = 0 \quad \text{in } (0, \pi / \ln(b / a)) \setminus \{\pi / [2 \ln(b / a)]\}.$$
  Setting $t = \beta \ln(b / a) \in (0, \pi) \setminus \{\pi / 2\}$ rewrites this equation as
  $$\frac{\tan t}{t} = \frac{2}{(\alpha - 1) \ln(b / a)}.$$
  Because $t \mapsto (\tan t) / t$ is strictly increasing on $(0, \pi / 2)$ with image $(1, \infty)$ and strictly increasing on $(\pi / 2, \pi)$ with image $(-\infty, 0)$, a solution $\beta$ exists in $(0, \pi / \ln(b / a)) \setminus \{\pi / [2 \ln(b / a)]\}$ if and only if
  $$(\alpha - 1) \ln(b / a) < 2$$
  (which holds automatically for $\alpha < 1$, and requires $\ln(b / a) < 2 / (\alpha - 1)$ when $\alpha > 1$, where the slope of $t \mapsto \tan t$ at $t = 0$ must be strictly smaller than $2 / [(\alpha - 1) \ln(b / a)]$). Analogously, for the $j$-th iterated factor in eq. `(2.26)`, Theorem 2.4, and Remark 2.5 ($1 \le j \le m$), the trigonometric root equation admits a solution in $(0, \pi / \ln(b / a)) \setminus \{\pi / [2 \ln(b / a)]\}$ if and only if $(\alpha - (2j - 1)) \ln(b / a) < 2$.

- **Verified counterexample under all standing and local hypotheses**:
  Taking $\alpha = 3 \in \mathbb{R} \setminus \{1\}$, $a = 1 > 0$, and $b = e^2 \in (1, \infty)$ gives $(\alpha - 1) \ln(b / a) = 4 \ge 2$, so no root $\beta \in (0, \pi / 2) \cup (\pi / 2, \pi)$ exists:
  - General nonexistence for $(\alpha - 1) \ln(b / a) \ge 2$: `Papers.arxiv_2408_01884.not_exists_isTanHardyRoot_of_ge` (`Papers/arxiv-2408.01884/TranscendentalRoot.lean`).
  - Concrete parameter specialization $(\alpha, a, b) = (3, 1, e^2)$: `Papers.arxiv_2408_01884.not_exists_isTanHardyRoot_three_exp_two` (`Papers/arxiv-2408.01884/TranscendentalRoot.lean`).

- **Sharp characterization and unified all-$\alpha$ formalization**:
  1. **Exact trigonometric regime**: `Papers.arxiv_2408_01884.existsUnique_isTanHardyRoot_iff` proves that for $0 < a < b$ and $\alpha \ne 1$, a unique root exists if and only if $(\alpha - 1) \ln(b / a) < 2$. Under this sharp threshold (or equivalently given a root $\beta$ satisfying `IsTanHardyRoot α a b β`), Lemma 2.1 `(ii)`–`(iii)`, Lemma 2.2, Theorem 2.3, Theorem 2.4, and Remark 2.5 hold with the exact trigonometric formulas of the paper (`tanHardyExtremal_ode`, `tanHardyExtremal_ne_zero`, `tanHardyExtremal_double_integral`, `integralHardy_ineq_unit`, `integralHardy_ineq`, `birmanHardy_integral_ineq`, `birmanHardy_integral_upper_ineq`).
  2. **Unified extension to all $\alpha \in \mathbb{R}$**: Across all four parameter regimes of the underlying Sturm–Liouville boundary value problem — $\alpha = 1$ (constant $[\pi / (2 \ln(b / a))]^2$), subcritical $(\alpha - 1) \ln(b / a) < 2$ with $\alpha \ne 1$ (constant $(1 - \alpha)^2 / 4 + \beta^2$), critical $(\alpha - 1) \ln(b / a) = 2$ (constant $(1 - \alpha)^2 / 4$ with logarithmic extremal), and supercritical $(\alpha - 1) \ln(b / a) > 2$ (constant $(1 - \alpha)^2 / 4 - \gamma^2$ where $\gamma \in (0, (\alpha - 1) / 2)$ is the unique root of $[2 / (\alpha - 1)] \gamma - \tanh(\gamma \ln(b / a)) = 0$, proved in `existsUnique_isTanhHardyRoot`) — `optimalIntegralHardyConst` and `optimalIntegralHardyExtremal` establish the sharp integral Hardy inequality, attainment of equality, optimality of the constant, and higher-order / reflected Birman–Hardy inequalities unconditionally for every $\alpha \in \mathbb{R}$ (`integralHardy_ineq_allAlpha`, `integralHardy_equality_extremal_allAlpha`, `integralHardyConst_optimal_allAlpha`, `birmanHardy_integral_ineq_allAlpha`, `birmanHardy_integral_upper_ineq_allAlpha`).

### Joint Limit `(a, b) → (0⁺, ∞)` of the Extremal Function in Remark 3.2 `(i)`

- **Compiled source location** (`main.tex`, `arXiv:2408.01884`):
  - Section 3, Remark 3.2 `(i)` (`main.tex:823`–`824`).
- **Statement discrepancy and verified counterexample**:
  Remark 3.2 `(i)` states that both the differential Hardy constant and the extremal function `f_{α,a,b}(x)` in `(3.2)` satisfy `f_{α,a,b}(x) → 0` when *"either $a \downarrow 0$ or $b \uparrow \infty$, or both $a \downarrow 0$ and $b \uparrow \infty$"*. While `diffHardyConst α a b → (1 - α)^2 / 4` holds both one-sidedly (`tendsto_diffHardyConst_atTop_right`, `tendsto_diffHardyConst_nhdsGT_left`) and jointly (`tendsto_diffHardyConst_nhdsGT_atTop`), the extremal `diffHardyExtremal α a b x` converges to `0` only in the one-sided limits `b → ∞` and `a → 0⁺` (`tendsto_diffHardyExtremal_atTop_right`, `tendsto_diffHardyExtremal_nhdsGT_left`). In the unrestricted joint limit `(a, b) → (0⁺, ∞)`, taking `a = x / t` and `b = x * t` as `t → ∞` (with `0 < a < x < b`) gives `ln(x / a) / ln(b / a) = 1 / 2` and hence `diffHardyExtremal α (x / t) (x * t) x = x ^ ((1 - α) / 2) > 0`, refuting the joint limit to `0` for every `α : ℝ` and `0 < x` (`Papers.arxiv_2408_01884.not_tendsto_diffHardyExtremal_nhdsGT_atTop` in `Papers/arxiv-2408.01884/BirmanDiffHardy.lean`).

## Module Overview

All modules declare their public API inside `namespace Papers.arxiv_2408_01884` and are re-exported by [`Papers/arxiv-2408.01884.lean`](Papers/arxiv_2408_01884/).

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`TranscendentalRoot.lean`](Papers/arxiv_2408_01884/TranscendentalRoot.lean) | §1 `(I)`, eqs. `(1.1)`, `(2.4)`, `(2.21)`, `(2.26)` | `IsTanHardyRoot`, `tanHardyRoot`, `existsUnique_isTanHardyRoot_iff`, `not_exists_isTanHardyRoot_of_ge`, `not_exists_isTanHardyRoot_three_exp_two`, `IsTanhHardyRoot`, `existsUnique_isTanhHardyRoot`, `optimalIntegralHardyConst` |
| [`SturmLiouvilleExtremal.lean`](Papers/arxiv_2408_01884/SturmLiouvilleExtremal.lean) | §2 Lemma 2.1, eqs. `(2.1)`–`(2.10)` | `sturmLiouvilleSolCos`, `sturmLiouvilleSolSin`, `linearIndependent_sturmLiouvilleSol`, `tanHardyExtremal`, `tanHardyExtremal_ode`, `tanHardyExtremal_bc_left`, `tanHardyExtremal_bc_right`, `tanHardyExtremal_double_integral`, `optimalIntegralHardyExtremal_abs_double_integral` |
| [`IntegralHardy.lean`](Papers/arxiv_2408_01884/IntegralHardy.lean) | §1 `(I)`, §2 Lemma 2.2, Theorem 2.3, eqs. `(1.2)`–`(1.3)`, `(2.12)`–`(2.23)` | `integralHardy_ineq_unit`, `integralHardy_equality_extremal_unit`, `integralHardyConst_unit_optimal`, `integralHardy_ineq`, `integralHardy_equality_extremal`, `integralHardyConst_optimal`, and `*_allAlpha` |
| [`BirmanIntegralHardy.lean`](Papers/arxiv_2408_01884/BirmanIntegralHardy.lean) | §2 Theorem 2.4, Remark 2.5, eqs. `(1.9)`, `(2.24)`–`(2.33)` | `iteratedIntegralAbs`, `birmanHardy_integral_ineq`, `iteratedIntegralUpperAbs`, `integralHardy_upper_ineq`, `birmanHardy_integral_upper_ineq`, and `*_allAlpha` |
| [`DiffHardy.lean`](Papers/arxiv_2408_01884/DiffHardy.lean) | §1 `(II)`, §3 Theorem 3.1, eqs. `(1.4)`–`(1.5)`, `(3.1)`–`(3.12)` | `intervalOpen`, `diffHardyConst`, `diffHardyExtremal`, `diffHardy_ineq_smooth`, `diffHardy_ineq_w1p0`, `diffHardy_ineq_w12ZeroComplex`, `exists_w1p0_diffHardyExtremal`, `diffHardy_equality_extremal`, `diffHardyConst_optimal` |
| [`BirmanDiffHardy.lean`](Papers/arxiv_2408_01884/BirmanDiffHardy.lean) | §3 Remark 3.2 `(i)`–`(iii)`, Theorem 3.3, eqs. `(1.10)`, `(3.17)`–`(3.20)` | `tendsto_diffHardyConst_*`, `tendsto_diffHardyExtremal_*`, `not_tendsto_diffHardyExtremal_nhdsGT_atTop`, `optimalIntegralHardyConst_lt_diffHardyConst`, `not_dense_deriv_testFunction_in_L2`, `not_exists_pos_continuousOn_improvement_diffHardy`, `birmanHardy_diff_ineq_smooth`, `birmanHardy_diff_ineq_wkp0` |
| [`AnnulusHardy.lean`](Papers/arxiv_2408_01884/AnnulusHardy.lean) | §1 `(III)`, §4 Theorem 4.1, eqs. `(1.6)`–`(1.8)`, `(4.1)`–`(4.5)` | `annulusSet`, `annulusOpen`, `norm_gradient_sq_polar_decomp`, `annulusHardyConst`, `annulusHardyExtremal`, `annulusHardy_ineq_smooth[_rclike]`, `annulusHardy_ineq_w1p0`, `annulusHardy_ineq_w12ZeroComplex`, `exists_w1p0_annulusHardyExtremal`, `annulusHardy_equality_extremal`, `annulusHardyConst_optimal` |
| [`RadialBesselRellich.lean`](Papers/arxiv_2408_01884/RadialBesselRellich.lean) | §4 Lemmas 4.3–4.4, eqs. `(4.11)`, `(4.13)` | `radialBesselOp`, `radialBesselOp_weighted_sq_eq`, `rellichGamma`, `radialBesselOp_weighted_sq_ge` |
| [`SphericalHarmonics.lean`](Papers/arxiv_2408_01884/SphericalHarmonics.lean) | §4 eq. `(4.9)`, Lemma 4.2 `(i)` | `sphereLaplacePosEig`, `sphericalHarmonicMultiplicity_mul_eq`, `sphericalHarmonicBasisFun`, `sphericalMode`, `sphericalHarmonicModeFun`, `contDiff_sphericalMode`, `tsupport_sphericalMode_subset_Ioo`, `hasCompactSupport_sphericalMode_of_annulus` |
| [`SphericalLaplacian.lean`](Papers/arxiv_2408_01884/SphericalLaplacian.lean) | §4 radial mode PDE for Lemma 4.2 `(ii)` | `sphericalMode_neg_laplacian_eq_radialBesselOp`, `radialBesselOpScalar`, `sphericalMode_neg_laplacian_eq_radialBesselOpScalar` |
| [`SphericalParseval.lean`](Papers/arxiv_2408_01884/SphericalParseval.lean) | §4 Lemma 4.2 `(ii)`, eq. `(4.10)` | `hasSum_setIntegral_annulus_rpow_mul_norm_sq`, `setIntegral_annulus_rpow_mul_norm_sq_eq_tsum`, `hasSum_neg_laplacian_sphericalHarmonicMode[_real]` |
| [`AnnulusRellich.lean`](Papers/arxiv_2408_01884/AnnulusRellich.lean) | §4 Theorem 4.5, Remark 4.6, eqs. `(4.15)`–`(4.16)`, `(4.19)` | `rellichBetaTilde`, `exists_eq_rellichBetaTilde`, `annulusRellichConst`, `annulusRellich_ineq_smooth[_rclike]`, `tendsto_annulusRellichConst_*`, `puncturedBallRellich_ineq_smooth`, `spaceRellich_ineq_smooth[_rclike]` |
| [`HigherAnnulusRellich.lean`](Papers/arxiv_2408_01884/HigherAnnulusRellich.lean) | §4 Theorems 4.7–4.8, Corollary 4.9, Remark 4.10, eqs. `(1.11)`–`(1.13)`, `(4.18)`–`(4.36)` | `neg_laplacian_iterate_eq_iteratedLaplacian`, `higherAnnulusRellich_ineq_smooth[_rclike]`, `higherSpaceRellich_ineq_smooth[_rclike]`, `higherAnnulusHardyRellich_ineq_smooth[_rclike]`, `higherSpaceHardyRellich_ineq_smooth[_rclike]`, `rellichGamma_nonneg_iff`, `rellichBetaTilde_eq_rellichGamma_sq`, `higherSpace*_ineq_explicit[_rclike]`, `higherSpace*_ineq_{daviesHinz,barbatis}` |

## Verification

Run the scoped Lean build, linter, module-system check, and axiom audit from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2408_01884'
lake exe axioms --module 'Papers.arxiv_2408_01884'
```
