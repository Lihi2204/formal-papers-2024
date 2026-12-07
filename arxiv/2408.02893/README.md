# Lean 4 Formalization of `arXiv:2408.02893v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Wenguo Liang and Zhengce Zhang, *"A priori estimates and Liouville-type theorems for the semilinear parabolic equations involving the nonlinear gradient source"* (`arXiv:2408.02893v1`), under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Wenguo Liang and Zhengce Zhang, *"A priori estimates and Liouville-type theorems for the semilinear parabolic equations involving the nonlinear gradient source"*, `arXiv:2408.02893v1` (DOI: `10.1007/s00526-024-02907-1`, `main.tex`).

Both items below are localized discrepancies in the literal statements in `main.tex` that admit adjusted formulations proven alongside explicit counterexamples under standard Lean axioms. All upstream and downstream results of the paper remain intact and are proved in full.

### 1. Maximum-Principle Bound for $u_t$ (Remark 1.6 after Theorem 1.5, `main.tex:331-345`)

- **Literal source claim**: For a uniformly bounded nonnegative solution of the homogeneous Dirichlet problem on $\Omega \times (0, T)$ with $u_0 \in C^1(\overline{\Omega})$ and $\Delta u_0 \in L^\infty(\Omega)$, the remark claims
  $$u_t \le \big|\Delta u_0 + u_0^p + M|\nabla u_0|^q\big| \quad \text{in } \Omega \times (0, T).$$
- **Mathematical cause**: Differentiating $u_t - \Delta u = u^p + M|\nabla u|^q$ in time yields the linear parabolic equation
  $$(u_t)_t - \Delta (u_t) = p u^{p-1} u_t + M q |\nabla u|^{q-2} \nabla u \cdot \nabla u_t$$
  for $w = u_t$. Because $p > 1$ and $u \ge 0$, the zero-order reaction coefficient $p u^{p-1}$ is nonnegative rather than nonpositive, so the parabolic maximum principle yields exponential growth at rate at most $p \|u\|_{L^\infty}^{p-1}$ rather than uniform time-independence.
- **Counterexample (`Papers.arxiv_2408_02893.remark_eq_u0_counterexample`)**: In `Papers/arxiv_2408_02893/Bernstein.lean`, for every $N \ge 0$, taking $p = 2$, $q = 3$, $M = 1$, $T = 1/2$, $u_0 \equiv 1$, and the spatially homogeneous ODE solution $u(x, t) = (1 - t)^{-1}$ on $\mathbb{R}^N \times (0, 1/2)$ satisfies $0 \le u \le 2$, $u_0 \in C^1(\mathbb{R}^N)$, and $|\Delta u_0 + u_0^p + M|\nabla u_0|^q| = 1$, yet $u_t(0, 1/4) = 16/9 > 1$.
- **Adjusted formulation (`Papers.arxiv_2408_02893.remark_eq_u0_repaired`)**: Under homogeneous Dirichlet boundary data $u = 0$ on $\partial\Omega \times (0, T)$, uniform bound $0 \le u \le m$, and $|\Delta u_0 + u_0^p + M|\nabla u_0|^q| \le K_0$, applying the parabolic maximum principle to $e^{-p m^{p-1} t} u_t$ yields the sharp estimate
  $$u_t(x, t) \le K_0 \exp(p m^{p-1} t) \quad \text{on } \overline{\Omega} \times [0, T].$$

### 2. Sign of Perturbation Terms in Integral Estimate (Lemma 3.2, (3.2), `main.tex:827-853`)

- **Literal source claim**: With $v = u + \theta$, $f_\theta = u^p - v^p$, and $F_\theta = \iint \varphi [f_\theta^2 - 2(v_t - v^p - M|\nabla v|^q) f_\theta]$, inequality (3.2) (`main.tex:841`) writes
  $$C \iint \left(\varphi v^{-1}|\nabla v|^2 + \varphi v^p + |\nabla \varphi||\nabla v|\right) f_\theta + C F_\theta$$
  without absolute values around $f_\theta$ and $F_\theta$.
- **Mathematical cause**: Since $\theta > 0$, $u \ge 0$, and $p > 1$, one has $f_\theta = u^p - (u + \theta)^p < 0$ everywhere. For $u \equiv 0$, $v \equiv \theta$ makes $F_\theta = -\theta^{2p} \iint \varphi < 0$ as well, so the right-hand side turns strictly negative for large $\theta$ while the left-hand side $\delta L$ is strictly positive (when $\delta > 0$). In the proof (`main.tex:870-896`) and the subsequent remark (`main.tex:899-901`) and Lemma 3.4, the authors treat these perturbation terms in absolute value.
- **Counterexample (`Papers.arxiv_2408_02893.est_u2p_counterexample`)**: In `Papers/arxiv_2408_02893/IntegralBernstein.lean`, for $N = 1$, $p = 2$, $q = 4/3$, $M = 1$, $k = -1/2$ (so $\alpha = 1/2$, $\delta = 3/4 > 0$), $\Omega = B(0, 1)$, $T = 1$, $u \equiv 0$, and a nontrivial nonnegative test function $\varphi \in C_c^\infty(\Omega \times (-T, T))$, for every $C > 0$ choosing $\theta = \Phi_t/\Phi + 1$ makes the literal right-hand side of (3.2) strictly negative while $\alpha I + \delta L - \beta G = \frac{3}{4} \theta^4 \Phi > 0$.
- **Adjusted formulation (`Papers.arxiv_2408_02893.est_u2p_repaired`)**: Replacing $f_\theta$ and $F_\theta$ by $|f_\theta|$ and $|F_\theta|$ in the last two terms yields the stated inequality for all $k \in \mathbb{R}$, $p > 1$, $q > 0$, $M \ge 0$, $T > 0$, $\theta > 0$, and all nonnegative classical solutions $u$, with constant $C = C(N, k) > 0$. All downstream estimates in Lemma 3.4 and Theorem 1.8 hold with this corrected form.

## Source & Attribution

- **Title**: *A priori estimates and Liouville-type theorems for the semilinear parabolic equations involving the nonlinear gradient source*
- **Author(s)**: Wenguo Liang, Zhengce Zhang
- **Copyright**: Copyright © 2025 Wenguo Liang, Zhengce Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02893 (`arXiv:2408.02893v1`); DOI: https://doi.org/10.1007/s00526-024-02907-1; Calculus of Variations and Partial Differential Equations (published 2025-01-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

All definitions, intermediate lemmas, and main theorems of `main.tex` (`arXiv:2408.02893v1`) are formally verified under **standard Lean axioms** on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Section 2 (Bernstein method & Liouville theorems for time-decreasing solutions)**: Lemma 2.1, Theorems 1.1, 1.2, 1.3, 1.4, 1.5 (parts (i) and (ii)), and 1.7. Two literal claims identified during formalization (Remark 1.6 at `main.tex:331-345` and Lemma 3.2 at `main.tex:827-853`) are accompanied by verified counterexamples and sharp amended theorems; see [Formalization Notes](#formalization-notes).
- **Section 3 (Integral Bernstein method & critical Liouville theorem)**: Reusable Quittner–Souplet spatial integral inequality (`PaperLib.Analysis.PDE.SemilinearHeat.QuittnerSouplet`), Lemma 3.1, amended Lemma 3.2 ((3.2)), Lemma 3.4, Remark 3.5 ((3.13)), Theorem 1.8 (for small `M > 0`), and its `M = 0` companion (`them_int_q_zero`).
- **Section 4 (Doubling lemma & universal estimates)**: Lemma 4.1, parabolic space-time completeness and boundary distance comparison, Theorem 1.9 ((1.15), (1.11)), and Theorem 1.10 ((1.16), (1.14)).

## Module Map

- Shared reusable library module:
  - `PaperLib/Analysis/PDE/SemilinearHeat/QuittnerSouplet.lean`: Quittner–Souplet Hessian-trace integral identity and weighted gradient bound (`quittnerSouplet_integral_le`, `quittnerSouplet_setIntegral_le`).
- Root export:
  - `Papers/arxiv_2408_02893.lean`: re-exports all 17 paper modules below.
- Paper modules (`Papers/arxiv_2408_02893/`):
  - `Defs.lean`: critical exponent `p_B` (`BidautVeronLt`), `criticalGradExponent`, `criticalCouplingM0`, parabolic cylinders `parabolicCyl` (`Q_{T,R}`) and `symParabolicCyl` (`Q_R`), `IsClassicalC21On`, `IsClassicalSemilinearGradientSolOn`, `IsClassicalGeneralGradientSolOn`, cutoff (2.1), scaling/translation lemmas, and positive non-vacuity witnesses (`isClassicalSemilinearGradientSolOn_ode`, `isClassicalGeneralGradientSolOn_spatial_witness`).
  - `BernsteinSchauder.lean`: local parabolic $C^{3,1}$ regularity bootstrap near points where $\nabla u \neq 0$ (`c31_near_grad_ne_zero`).
  - `BernsteinRegularity.lean`: pointwise gradient identity and differential inequality Lemma 2.1 ((2.2)).
  - `BernsteinBarrier.lean`: parabolic Bernstein barrier comparison (`parabolic_bernstein_barrier_le`), explicit test transformation `bernsteinF` / `bernsteinV`, and `lz_diff_ineq_subcritical_critical`.
  - `BernsteinSubcritical.lean`: Theorems 1.1, 1.2, 1.3, and 1.4 (`them_liou_eq`, `them_liou_eq_bounded`).
  - `Bernstein.lean`: Theorem 1.5 (`them_q_gt_i`, `them_q_gt_ii`), Theorem 1.7, and Case-1 counterexample and sharp exponential repair for Remark 1.6 (`remark_eq_u0_counterexample`, `remark_eq_u0_repaired`).
  - `IntegralBernsteinIdentities.lean`: time-mollified integration by parts and Lemma 3.1 (`lem_souplet`, `lem_souplet_zero`).
  - `IntegralBernstein.lean`: counterexample and adjusted formulation for Lemma 3.2 (`est_u2p_counterexample`, `est_u2p_repaired`) and parabolic Bernstein cutoff (3.4) (`exists_parabolic_bernstein_cutoff`).
  - `IntegralVtBounds.lean`: pointwise and space-time weighted absorption inequalities for time-derivative and mixed terms (`bound_vt_integral`).
  - `IntegralLiouvilleBounds.lean`: parameter optimization and absorption for Lemma 3.4 (`lem_u2p_nabu_theta`).
  - `IntegralLiouville.lean`: Lemma 3.4 (`lem_u2p_nabu`), Remark 3.5 (`int_bound_unit`, `int_bound_of_rescale`), and Theorem 1.8 (`them_int_q_eq`).
  - `IntegralLiouvilleZero.lean`: `M = 0` critical integral bound (`int_bound_unit_zero`) and Liouville theorem (`them_int_q_zero`).
  - `ParabolicCompactness.lean`: compact-support Duhamel representation (`duhamel_representation_of_compactSupport`) and uniform $C^{1/2, 1/4}$ Cauchy/Duhamel estimates (`exists_cauchy_holder_bounds`, `exists_duhamel_holder_bounds`).
  - `ParabolicBlowupLimit.lean`: diagonal Arzelà–Ascoli subsequence extraction (`exists_blowup_limit_subseq`) and classical $C^{2,1}$ limit upgrade (`isClassicalC21On_of_duhamel_limit`).
  - `ParabolicDoubling.lean`: Lemma 4.1 (`lem_doub`), completeness of `TauCeti.ParabolicSpaceTime`, parabolic boundary-distance comparison (`parabolic_infDist_rpow_le`), blow-up rescaling (`blowup_rescale_of_doubling`), and limit helpers.
  - `UniversalEstimates.lean`: parabolic-distance estimate (1.15) (`them_unifor_esti_parabolic`) and Theorem 1.9 ((1.11), `them_unifor_esti`).
  - `UniversalGeneralEstimates.lean`: parabolic-distance estimate (1.16) (`them_f_g_parabolic`) and Theorem 1.10 ((1.14), `them_f_g`).

## Summary of Formalized Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2408_02893.*`) | Notes |
|:--- |:--- |:--- |
| (2.1) (`main.tex:409-416`) | `exists_bernstein_cutoff` | Smooth radial cutoff `η` |
| Lemma 2.1 (`main.tex:419-437`) | `lem_Lz` | Pointwise gradient PDE inequality |
| Theorem 1.1 (`main.tex:238-248`) | `them_q_lt` | Subcritical gradient estimate |
| Theorem 1.2 (`main.tex:271-278`) | `them_liou_lt` | Subcritical Liouville theorem |
| Theorem 1.3 (`main.tex:283-296`) | `them_q_eq` | Critical gradient estimate (`M ≥ M₀`) |
| Theorem 1.4 (`main.tex:301-307`) | `them_liou_eq`, `them_liou_eq_bounded` | Critical ancient Liouville (`M ≥ M₀`) |
| Theorem 1.5 (`main.tex:312-329`) | `them_q_gt_i`, `them_q_gt_ii` | Supercritical gradient estimates |
| Remark 1.6 (`main.tex:331-345`) | `remark_eq_u0_counterexample`, `remark_eq_u0_repaired` | Formalization note counterexample + exponential repair |
| Theorem 1.7 (`main.tex:348-353`) | `them_liou_gt` | Supercritical lower-bound Liouville |
| Lemma 3.1 (`main.tex:810-823`) | `lem_souplet`, `lem_souplet_zero` | Spatial integral inequality |
| Lemma 3.2 (`main.tex:827-901`) | `est_u2p_counterexample`, `est_u2p_repaired` | Formalization note counterexample + `\|f_θ\|, \|F_θ\|` repair |
| Lemma 3.4 (`main.tex:905-910`) | `lem_u2p_nabu` | Space-time `L^{2p}` integral bound |
| Remark 3.5 (`main.tex:1071-1086`) | `int_bound_unit`, `int_bound_of_rescale` | Rescaled integral bound |
| Theorem 1.8 (`main.tex:356-358`) | `them_int_q_eq` | Critical entire Liouville (`M ∈ (0, ε₀)`) |
| Lemma 4.1 (`main.tex:1092-1105`) | `lem_doub` | Poláčik–Quittner–Souplet doubling lemma |
| Theorem 1.9 (`main.tex:364-369, 394-396`) | `them_unifor_esti_parabolic`, `them_unifor_esti` | Universal estimates for (1.1) |
| Theorem 1.10 (`main.tex:377-387, 398-400`) | `them_f_g_parabolic`, `them_f_g` | Universal estimates for (1.12) |
