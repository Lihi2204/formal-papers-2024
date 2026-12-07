# Explicit Bounds for a Gaussian Decomposition Lemma of Sellke (`arXiv:2402.15007`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tobias Schmidt's paper *"Explicit bounds for a Gaussian decomposition Lemma of Sellke"* (`arXiv:2402.15007`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Explicit bounds for a Gaussian decomposition Lemma of Sellke*
- **Author(s)**: Tobias Schmidt
- **Copyright**: Copyright © 2024 Tobias Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15007 (`arXiv:2402.15007v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Main Results

Let $\mu$ be a centered Gaussian measure on a finite-dimensional real normed space $\Omega$, and let $K \subseteq \Omega$ be a centrally symmetric, closed, convex Borel set with $\mu(K^c) \le \delta < 0.5$ and
$$\pi \left(2 \log(\delta^{-1}) + 8\right) \le \delta^{-1}.$$
For any $n > 1$ and $C := 32 \frac{n^2}{n^2 - 1}$, Schmidt proves that $\mu$ decomposes as a convex mixture
$$\mu = (1 - \delta') \nu_{\mathrm{good}} + \delta' \nu_{\mathrm{bad}}$$
of two probability measures $\nu_{\mathrm{good}}, \nu_{\mathrm{bad}}$ with $\delta' \in (0, 1)$ satisfying:
1. **(R.1)** $\delta' \le 2\delta$,
2. **(R.2)** $\mathrm{supp}(\nu_{\mathrm{good}}) \subseteq C K$,
3. **(R.3)** $\nu_{\mathrm{good}} \preceq \mu$ (meaning $\frac{\mathrm{d}\nu_{\mathrm{good}}}{\mathrm{d}\mu}$ is a finite product of non-negative, symmetric quasi-concave functions or a uniformly bounded limit thereof),
4. **(R.4)** $\nu_{\mathrm{bad}} \preceq \mu^{\times n}$, where $\mu^{\times n}(B) := \mu(B / n)$.

When the small-$\delta$ inequality $\pi(2\log(\delta^{-1}) + 8) \le \delta^{-1}$ is omitted and only $0 < \delta < 0.5$ is assumed, scaling $K$ by a sufficiently large constant yields the same decomposition for a larger dilation factor $C > 0$.

### Statement Correspondence

| Source Reference (`main.tex`) | Lean 4 Declaration (`Papers.arxiv_2402_15007`) | Description |
|:--- |:--- |:--- |
| Gaussian domination $\nu \preceq \mu$ (L53–L55) | `GaussianDominated`, `IsSymmetricQuasiconcaveNonneg` | Density `dν/dμ` as bounded limit of finite products of non-negative symmetric quasi-concave functions |
| Dilated measure $\mu^{\times n}$ (L57–L58) | `measureDilate` | Pushforward `μ.map (fun x ↦ n • x)` satisfying `measureDilate μ n B = μ (B / n)` |
| Standard normal density ratio (L59–L60) | `stdGaussian_eq_withDensity_measureDilate` | Exact density `n^d exp(-(n^2 - 1)/(2 n^2) ‖x‖^2)` of `stdGaussian E` w.r.t. `measureDilate (stdGaussian E) n` |
| Lemma 1, general $\Omega$ (`\label{31_thm}`, L62–L76) | `sellke_gaussian_decomposition` | Full quantitative mixture decomposition with `C = 32 n^2 / (n^2 - 1)` and properties (R.1)–(R.4) |
| Lemma 1, $\mathbb{R}^d$ reduction (L86) | `sellke_gaussian_decomposition_stdGaussian` | Quantitative decomposition for `stdGaussian (EuclideanSpace ℝ (Fin d))` |
| Qualitative remark for $\delta < 0.5$ (L79–L81) | `sellke_gaussian_decomposition_of_lt_half` | Existence of `C > 0` for arbitrary `0 < δ < 0.5` without the `π (2 log(δ⁻¹) + 8) ≤ δ⁻¹` condition |
| A&S 7.1.13 `erfc` bound (L95–L106) | `half_erfc_gt_lower_bound`, `half_erfc_sqrt_half_log_inv_gt` | Strict lower bound on `erfc(z) / 2` and tail lower bound `> δ` at `z = √(log(δ⁻¹) / 2)` |
| Inner ball containment (`\label{ball_contained}`, L87–L109) | `closedBall_subset_of_stdGaussian_compl_le` | Containment `Metric.closedBall 0 (√(log(δ⁻¹))) ⊆ K` via hyperplane separation |
| Smooth cutoff $\sigma$ (L125–L132) | `IsSmoothCutoff`, `exists_smooth_cutoff` | Explicit `C^2` cutoff function `σ` satisfying all five derivative and support conditions |
| Exterior distance bound (L146) | `le_infDist_of_notMem_smul` | Lower bound `(C̃ - 1) R ≤ Metric.infDist x K` for `x ∉ C̃ • K` |
| Convexity of penalized cutoff (`\label{log_convave_goal}`, L151–L212) | `convexOn_sigma_infDist_add_sq` | Convexity of `x ↦ σ(infDist x K) + (n^2 - 1)/(2 n^2) ‖x‖^2` via radial second-derivative bounds |

## Module Layout

- `Papers/arxiv_2402_15007.lean`: root umbrella importing all four submodules.
- `Papers/arxiv_2402_15007/Defs.lean`: definitions of `measureDilate`, `IsSymmetricQuasiconcaveNonneg`, `IsFiniteProdSymmetricQuasiconcave`, `IsBoundedLimFiniteProdSymmetricQuasiconcave`, `GaussianDominated`, and `IsSmoothCutoff`.
- `Papers/arxiv_2402_15007/AnalyticBounds.lean`: `erfc` lower bounds, inner ball containment, exterior distance bound, and construction of the `C^2` cutoff `σ`.
- `Papers/arxiv_2402_15007/Convexity.lean`: convexity of `infDist · K`, radial second-derivative estimates, and convexity of `σ(infDist x K) + (n^2 - 1)/(2 n^2) ‖x‖^2`.
- `Papers/arxiv_2402_15007/Decomposition.lean`: standard Gaussian dilation density, quantitative decomposition on `EuclideanSpace ℝ (Fin d)`, pushforward reduction to arbitrary finite-dimensional normed spaces `Ω`, and the qualitative `δ < 0.5` extension.

## Scope

All results are proved completely with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For degenerate centered Gaussian measures $\mu$ supported on a proper subspace $V \subsetneq \Omega$, the reduction to standard Gaussian measure on $\mathbb{R}^{\dim V}$ uses a linear projection onto $V$ along a complementary subspace, requiring no non-degeneracy assumption on $\mu$.
