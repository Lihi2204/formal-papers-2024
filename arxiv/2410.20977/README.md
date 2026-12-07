# Primal-Dual Algorithm for Weakly Convex Functions Under Sharpness Conditions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2410.20977v1` (submitted 2024-10-28), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following notes record four statement or numerical discrepancies observed when formalizing `arXiv:2410.20977v1` (`main.tex`, compiled lines 1–2216), together with the verified Lean 4 counterexamples in [`Errata.lean`](Papers/arxiv_2410_20977/Errata.lean) and the amended formulations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Routine formalization hypotheses left implicit in prose (such as parameter non-negativity/bounds $\theta \in [0, 1]$, non-degeneracy of $(\rho, L, \sigma, \tau)$, and non-emptiness of subdifferentials $\partial g(L x_{n+1})$) are made explicit directly in the corresponding module signatures without being listed here.

---

### 1. Sign of the Fenchel Conjugate Term in the Duality Gap Formula (`main.tex:544`)

- **Source location**: `main.tex:541-545` (`arXiv:2410.20977v1`, unlabelled second line under `\label{eq: def sharpness Lagrangian inseparable}`).
- **Note**: The source writes
  $$\mathcal{G}_{\mathcal{L}}(x, y) = f(x) + g^*(y) + g^{**}(Lx) - f^*(-L^*y),$$
  with a minus sign before $f^*(-L^*y)$. Taking the supremum over $(\hat{x}, \hat{y}) \in X \times Y$ of
  $$\big(f(x) + \langle Lx, \hat{y}\rangle - g^*(\hat{y})\big) - \big(f(\hat{x}) + \langle L\hat{x}, y\rangle - g^*(y)\big)$$
  yields $+ \sup_{\hat{x} \in X} \big(\langle -L^* y, \hat{x}\rangle - f(\hat{x})\big) = + f^*(-L^*y)$, so the sign of $f^*(-L^*y)$ should be positive.
- **Counterexample**: [`erratum_544_gap_sign`](Papers/arxiv_2410_20977/Errata.lean) takes $X = Y = \mathbb{R}$, $f(x) = x^2/2$, $g(y) = y^2/2$, $L = \mathrm{id}$, and $z = (0, 1)$. All standing assumptions hold (`(0, 0)` is a saddle point), $\mathcal{G}_{\mathcal{L}}(0, 1) = 1$, while $f(0) + g^*(1) + g^{**}(0) - f^*(0 - 1) = 0 \neq 1$.
- **Formalized statement**: [`gapFun_lagrangian_eq_conjugate`](Papers/arxiv_2410_20977/GapFunction.lean) and [`gapFun_lagrangian_eq`](Papers/arxiv_2410_20977/GapFunction.lean) prove the identity with $+ f^*(-L^*y)$.

---

### 2. Local Ball Hypothesis in Distance Monotonicity (`main.tex:988-992` and `1226-1230`)

- **Source location**: `main.tex:978-993` (Proposition 3, lines 988–992) and `main.tex:1217-1236` (Proposition 5, lines 1226–1230), in `arXiv:2410.20977v1`.
- **Note**: Both propositions state the contraction inequality $\mathrm{dist}((x_n, y_n), S) \ge \mathrm{dist}((x_{n+1}, y_{n+1}), S)$ (resp. $\mathrm{dist}^2((x_n, y_n), S) \ge \mathrm{dist}^2((x_{n+1}, y_{n+1}), S)$) as an unconditional conclusion alongside the ball-invariance implication $\mathrm{dist}((x_n, y_n), S) \le R \implies \mathrm{dist}((x_{n+1}, y_{n+1}), S) \le R$. However, the proof at `main.tex:1034-1043` (and prose at `main.tex:977`) requires the iterate to lie inside the local convergence ball $\mathrm{dist}((x_n, y_n), S) \le R$. Additionally, `main.tex:1046` writes $\min\{\frac{1}{2\sigma}, \frac{1}{2\tau}\} > A$, which becomes an equality in the degenerate case $\rho = 0$, $L = 0$, and $\sigma = \tau$.
- **Verified counterexamples**: [`erratum_988_dualFirst_nonmonotone_outside_ball`](Papers/arxiv_2410_20977/Errata.lean) (Algorithm 1) and [`erratum_1226_primalFirst_nonmonotone_outside_ball`](Papers/arxiv_2410_20977/Errata.lean) (Algorithm 2) take $X = Y = \mathbb{R}$, $f(x) = \max(3|x| - x^2, |x|)$, $g = \iota_{[-1, 1]}$, $L = 0$, $\rho = 2$, $\mu = 1$, $\sigma = \tau = 2/5$, $\theta = 0$, and $(x_0, y_0) = (17/10, 0)$. All standing, step-size, and global inf-sharpness assumptions hold with $S = \{(0, 0)\}$ and local radius $R = 1$, yet both algorithms step to $z_1 = (2, 0)$ with $\mathrm{dist}(z_1, S) = 2 > 17/10 = \mathrm{dist}(z_0, S)$.
- **Amended statements**: [`dualFirst_infDist_succ_le`](Papers/arxiv_2410_20977/DualFirstAlgorithm.lean) and [`primalFirst_infDist_sq_antitone_of_le`](Papers/arxiv_2410_20977/PrimalFirstAlgorithm.lean) / [`primalFirst_infDist_antitone_of_le`](Papers/arxiv_2410_20977/PrimalFirstAlgorithm.lean) assume `Metric.infDist (z n) S ≤ R` and the non-degeneracy guard `0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ)`.

---

### 3. Step-Size Coefficient in the Primal Update of Algorithm 2 (`main.tex:1161`)

- **Source location**: `main.tex:1161` (`arXiv:2410.20977v1`, Algorithm 2).
- **Note**: Line 4 of Algorithm 2 writes the primal subproblem as
  $$x_{n+1} = \arg\min_{x \in X} f(x) + \frac{1}{2\sigma}\|x - x_n + \tau L^* y_n\|^2,$$
  using the dual step size $\tau$ instead of the primal step size $\sigma$ inside the quadratic penalty. For Proposition 4 (`main.tex:1173-1182`) to hold via the optimality condition $\frac{x_n - x_{n+1}}{\sigma} - L^* y_n \in \partial_\rho f(x_{n+1})$, the shift must be $\sigma L^* y_n$ (matching Algorithm 1 at `main.tex:890` and the rest of Section 5).
- **Counterexample**: [`erratum_1161_primalFirst_literal`](Papers/arxiv_2410_20977/Errata.lean) uses the literal update `primalFirstLiteralIterates` with $X = Y = \mathbb{R}$, $f = 0$, $g(y) = y^2/2$, $L = \mathrm{id}$, $\rho = 0$, $\sigma = 1/4$, $\tau = 1$, $\theta = 0$, $(x_0, y_0) = (0, 1)$, and test point $(x, y) = (0, 0)$. All standing and step-size hypotheses hold, yet $z_1 = (-1, 0)$ and $\mathcal{L}(0, y_1) - \mathcal{L}(x_1, 0) = 0 < 11/4$, violating Proposition 4.
- **Formalized statement**: [`primalFirstStep`](Papers/arxiv_2410_20977/PrimalFirstAlgorithm.lean) and [`primalFirst_lagrangian_bound`](Papers/arxiv_2410_20977/PrimalFirstAlgorithm.lean) use $\sigma L^* y_n$.

---

### 4. Saddle-Point Claim and Tube-Radius Evaluation in Example 7 (`main.tex:2004-2015`)

- **Source location**: `main.tex:2001-2040` (`arXiv:2410.20977v1`, Example 7, lines 2004–2015).
- **Discrepancy (a) — Saddle-point set**: Lines 2004–2007 state that
  $$\mathcal{L}(x, y) = |x| + |x^2 - 2| + xy - |y| - |y^2 - 2|$$
  has a saddle point at $(0, 0)$ (unlike Example 5, `main.tex:817`, which uses $|x^2 - 1|$ and $|y^2 - 1|$ and does have $(0, 0)$ as a saddle point). In fact $\mathcal{L}(3/2, 0) = -1/4 < 0 = \mathcal{L}(0, 0)$, so $(0, 0)$ is not a saddle point, and indeed the saddle-point set is empty: for any $(x^*, y^*) \in \mathbb{R}^2$, testing $(\pm 7/5, y^*)$ and $(x^*, \pm 7/5)$ yields $\mathcal{L}(x^*, y^*) \le -14/25$ and $14/25 \le \mathcal{L}(x^*, y^*)$.
  - **Verified proofs**: [`erratum_2005_example7_origin_not_saddlePoint`](Papers/arxiv_2410_20977/Errata.lean) and [`erratum_2005_example7_saddlePointSet_empty`](Papers/arxiv_2410_20977/Errata.lean).
- **Discrepancy (b) — Tube radius calculation**: Lines 2010–2015 set $\tau = 0.25$, $\sigma = 0.35$, $\theta = 1$, $\rho = 2$, $\mu = 0.9$, and $\|L\| = 1$, giving $A = \frac{1 - 0.7 - \sqrt{7/80}}{0.7} \approx 0.00599$ and $\max\{\frac{1}{2\sigma}, \frac{1}{2\tau}\} = 2$. However, line 2012 reports
  $$\frac{\mu}{\max\{\frac{1}{2\sigma}, \frac{1}{2\tau}\} - A} \approx 0.3199,$$
  whereas the exact value is $\frac{0.9}{2 - A} \approx 0.45135 > 0.44$ (e.g. $0.3199$ matches $\approx 0.9 / (1/(2 \cdot 0.178))$ rather than $0.9 / (2 - 0.00599)$).
  - **Verified proofs**: [`erratum_2012_example7_radius_ne`](Papers/arxiv_2410_20977/Errata.lean) and [`example7_params_bounds`](Papers/arxiv_2410_20977/NumericalModels.lean) establish $A \in (0.005, 0.007)$ and $R \in (0.44, 0.46)$ with $R > 9/20 > 0.44 > 0.3199$.

## Source & Attribution

- **Title**: *Primal-dual algorithm for weakly convex functions under sharpness conditions*
- **Author(s)**: Ewa Bednarczuk, The Hung Tran, Monika Syga
- **Copyright**: Copyright © 2024 Ewa Bednarczuk, The Hung Tran, Monika Syga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20977 (`arXiv:2410.20977v1`, version `arXiv:2410.20977v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All mathematical definitions, examples, lemmas, propositions, theorems, and corollaries from Sections 2–6 of `arXiv:2410.20977v1` are formalized over general real Hilbert spaces (and concrete scalar/Euclidean spaces where specialized in the source). From Section 7, all analytical identities, closed-form proximal operators, Fenchel dual representations, discrete 2D gradient/divergence operators, isotropic total variation duality, weak-convexity moduli for models `(WC-1)`–`(WC-4)`, and convergence-parameter verifications are formalized.
- **Unformalized empirical material**: The experimental Python/SciPy iterative runs, convergence plots, and BSD68 image deblurring/denoising PSNR evaluations reported in Section 7 are empirical computational experiments and are not formalized.
- **Repaired source discrepancies**: Four minor statement or numerical discrepancies in `arXiv:2410.20977v1` are documented in `## Formalization Notes`, with compiling counterexamples on `ℝ` in [`Errata.lean`](Papers/arxiv_2410_20977/Errata.lean) and amended formulations in the corresponding theorem modules.

## Section-to-Module Mapping

| Paper Section (`arXiv:2410.20977v1`) | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Root umbrella | [`../arxiv-2410.20977.lean`](Papers/arxiv_2410_20977/) | Re-exports all 11 leaf modules of `Papers.arxiv_2410_20977` |
| Section 2 (`sec:preliminaries`) | [`Preliminaries.lean`](Papers/arxiv_2410_20977/Preliminaries.lean) | $\rho$-weak convexity (`IsRhoWeaklyConvex`), Example 1, Fenchel conjugates, global proximal $\varepsilon$-subdifferential (`proximalEpsSubdiff`), Proposition 1, Theorem 1 sum rule, and Moreau–Yosida resolvent lemmas |
| Section 3 (`sec: pd-preliminary`, part 1) | [`Lagrangian.lean`](Papers/arxiv_2410_20977/Lagrangian.lean) | Composite Lagrangian (`lagrangian`), primal/dual variational identities, Lemma 1 weak-convexity reduction, and closedness of `saddlePointSet` on `WithLp 2 (X × Y)` |
| Section 3 (`sec: pd-preliminary`, part 2) | [`GapFunction.lean`](Papers/arxiv_2410_20977/GapFunction.lean) | Standard duality gap (`gapFun`), saddle-point characterization, corrected conjugate expansion, nonnegativity, and joint $\rho_f$-weak convexity |
| Subsection 3.1 (`Sharpness`, theory) | [`LagrangianSharpness.lean`](Papers/arxiv_2410_20977/LagrangianSharpness.lean) | Modified duality gap (`modGapFun`), `IsSharpLagrangian`, `IsInfSharpLagrangian`, `scaledModGapFun`, and strong-convexity zero-set characterization |
| Subsection 3.1 (`Sharpness`, examples) | [`LagrangianExamples.lean`](Papers/arxiv_2410_20977/LagrangianExamples.lean) | Scalar saddle-point examples (Examples 2–5), global/local inf-sharpness, failure of global inf-sharpness, and spurious zeros of `modGapFun` |
| Section 4 (`sec: primal dual yx`) | [`DualFirstAlgorithm.lean`](Papers/arxiv_2410_20977/DualFirstAlgorithm.lean) | Algorithm 1 (dual-first primal-dual update), subdifferential inclusions, Proposition 2, Proposition 3, Corollary 1, and Theorem 2 (strong convergence in Hilbert spaces) |
| Section 5 (`sec: primal dual xy`) | [`PrimalFirstAlgorithm.lean`](Papers/arxiv_2410_20977/PrimalFirstAlgorithm.lean) | Algorithm 2 (repaired primal-first update plus literal step), Proposition 4, Proposition 5, and Theorem 3 |
| Section 6 (`sec: primal sharp only`, part 1) | [`PrimalSharpness.lean`](Papers/arxiv_2410_20977/PrimalSharpness.lean) | Primal/dual objectives and solution sets, `IsSharpPrimal`, `IsSharpDual`, gap relations, Lemma 2, and Lagrangian-to-primal lower bounds |
| Section 6 (`sec: primal sharp only`, part 2) | [`PrimalTubeConvergence.lean`](Papers/arxiv_2410_20977/PrimalTubeConvergence.lean) | Primal distance estimate, upper/lower tube boundaries `tubeUpper`/`tubeLower`, Lemma 3 (tube invariance and monotonicity), Theorem 4 (`dist(x_n, S_P) → 0`), and intended-domain non-vacuity check |
| Section 7 (`sec: lsc-pd numerical`) | [`NumericalModels.lean`](Papers/arxiv_2410_20977/NumericalModels.lean) | Example 6 soft-thresholding and convergence parameters, Example 7 coupled model and bounds, least-squares and `|‖x‖² - c|` proximal/sharpness results, 2D discrete `discreteGrad`/`discreteDiv`, `isotropicTV` duality, and `(WC-1)`–`(WC-4)` weak-convexity moduli |
| Formalization notes | [`Errata.lean`](Papers/arxiv_2410_20977/Errata.lean) | Compiling counterexamples for the four discrepancies documented in `## Formalization Notes` |
