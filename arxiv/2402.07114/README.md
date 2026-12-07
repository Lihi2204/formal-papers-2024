# Towards Quantifying the Preconditioning Effect of Adam

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Towards Quantifying the Preconditioning Effect of Adam** by Rudrajit Das, Naman Agarwal, Sujay Sanghavi, and Inderjit S. Dhillon (`arXiv:2402.07114v1`, 2024).

## Formalization Notes

The notes below record two compiled-source statement discrepancies identified while formalizing **Towards Quantifying the Preconditioning Effect of Adam** by Rudrajit Das, Naman Agarwal, Sujay Sanghavi, and Inderjit S. Dhillon (`arXiv:2402.07114v1`, `main-adam.tex`). Each item cites the exact compiled source location in `arXiv:2402.07114v1`, provides a compiling Lean 4 counterexample on canonical positive-definite quadratic carriers satisfying the paper's standing assumptions, and records the corresponding sharp amended theorem in `namespace Papers.arxiv_2402_07114`.

(In addition, Assumption 2 at `main-adam.tex` line 498 prints a minor typographical slip `L_max := min_i L_i` instead of `max_i L_i`; all downstream statements and proofs use `max_i L_i`, and `lMax` is defined via `Finset.sup'`.)

---

### 1. Theorem 5 (label `lb-diag`, `main-adam.tex` lines 270–273) and Appendix E (label `lb-diag-pf`, lines 1177–1214)

#### Compiled source statement (`arXiv:2402.07114v1`)

Theorem 5 (label `lb-diag`, `main-adam.tex` lines 270–273) states:

> Suppose $\delta_k = 0$. For any diagonal $\bm{Q}$, achieving $f(\bm{x}_{K'}) \leq \frac{1}{2} \big(\min_{j \in [d]} |x_0^{(j)} - x_*^{(j)}|\big)^2$ requires at least $K' = \Omega(d)$ iterations of Adam with constant probability over the randomness of $\bm{x}_0$.

In Appendix E (label `lb-diag-pf`, lines 1179–1214), under the standing diagonal-quadratic setup of Theorem 2 (label `thm3-diag`, lines 153–160: $\lambda_{\min}(\bm{Q}) = 1$, $\|\bm{x}_*\|_\infty \leq B$, and $x_0^{(i)} \stackrel{\mathrm{iid}}{\sim} \mathrm{Unif}[-2B, 2B]$), the proof derives $|z_k^{(i)}| \geq |z_0^{(i)}| - k \alpha$ (label `eq:160-dec24`, line 1193), heuristically sets $\alpha = \min_{j \in [d]} |z_0^{(j)}|$ at line 1195, and at line 1209 writes $\mathbb{P}(|z_0^{(d)}| \geq 2B) = \frac{1}{2}$.

#### Discrepancies

1. **Missing step-size upper bound on $\alpha$**: Theorem 5 places no upper bound on the step size $\alpha > 0$ (nor does it forbid choosing $\alpha$ as a constant multiple of $B$, as in standard hyperparameter tuning). Because $|z_k^{(i)}| \geq |z_0^{(i)}| - k \alpha$ becomes vacuous in $O(1)$ steps whenever $\alpha = \Theta(B)$, a step size $\alpha = 2B$ with $\beta_2 = 1 - \frac{1}{10 K}$ overshoots into $[-2B, 2B]$ on step $1$ while keeping $\sqrt{v_k^{(i)}} \in [\frac{9}{5\sqrt{2}} B, 2B]$ for $1 \leq k \leq K$, contracting every coordinate geometrically by at most $3/5$ per step and reaching $f(\bm{x}_K) < \frac{1}{2} (\min_{j \in [d]} |x_0^{(j)} - x_*^{(j)}|)^2$ in $K = O(\log d)$ iterations with high probability.
2. **Single-coordinate threshold $2B$ vs. $B$ in Appendix E (`main-adam.tex` lines 1204–1212)**: For $x_0^{(d)} \sim \mathrm{Unif}[-2B, 2B]$ and $|x_*^{(d)}| \leq B$, the interval $[-2B, 2B] \setminus (x_*^{(d)} - 2B, x_*^{(d)} + 2B)$ has length $|x_*^{(d)}| \leq B$, so $\mathbb{P}(|z_0^{(d)}| \geq 2B) = \frac{|x_*^{(d)}|}{4B} \leq \frac{1}{4}$ (and equals $0$ when $x_*^{(d)} = 0$), rather than $\frac{1}{2}$. Replacing the threshold $2B$ by $B$ yields $[-2B, 2B] \setminus (x_*^{(d)} - B, x_*^{(d)} + B)$ of length $2B$, giving $\mathbb{P}(|z_0^{(d)}| \geq B) = \frac{1}{2}$ uniformly over all $\|\bm{x}_*\|_\infty \leq B$.

#### Counterexample and adjusted formulation in Lean 4

- **Counterexample (`Papers.arxiv_2402_07114.lb_diag_counterexample`, [`DiagonalLowerBound.lean`](Papers/arxiv_2402_07114/DiagonalLowerBound.lean))**: For every dimension $d \geq 1$, scale $B > 0$, positive-definite diagonal Hessian $\bm{Q} = \bm{I}_d$ ($\lambda_{\min}(\bm{Q}) = 1$), $\bm{x}_* = \bm{0}$ ($\|\bm{x}_*\|_\infty = 0 \leq B$), and any i.i.d. uniform initialization $\bm{x}_0 \sim \mathrm{Unif}[-2B, 2B]^d$, setting
  $$K = 1 + \left\lceil \frac{\log(257 d^3)}{\log(25 / 9)} \right\rceil = O(\log d), \qquad \alpha = 2B, \qquad \beta_2 = 1 - \frac{1}{10 K} \in (0, 1), \qquad \delta_k = 0, \qquad \phi = 0$$
  achieves $f(\bm{x}_K) < \frac{1}{2} (\min_{j \in [d]} |x_0^{(j)}|)^2$ with probability at least $15 / 16$.
- **Amended probability lemma (`Papers.arxiv_2402_07114.lb_diag_init_event_prob`, [`UniformInit.lean`](Papers/arxiv_2402_07114/UniformInit.lean))**: For $d \geq 2$, $B > 0$, $\|\bm{x}_*\|_\infty \leq B$, and $\bm{x}_0 \sim \mathrm{Unif}[-2B, 2B]^d$, the joint event $|z_0^{(d)}| \geq B$ and $\min_{j < d} |z_0^{(j)}| \leq B / d$ holds with probability at least $\frac{1}{2}\big(1 - \exp(-\frac{1}{2}(1 - \frac{1}{d}))\big)$.
- **Amended lower bound (`Papers.arxiv_2402_07114.lb_diag_repaired`, [`DiagonalLowerBound.lean`](Papers/arxiv_2402_07114/DiagonalLowerBound.lean))**: For $d \geq 2$, diagonal $\bm{Q} = \mathrm{diag}(\lambda)$ with $\lambda_i \geq 1$, $\|\bm{x}_*\|_\infty \leq B$, $\beta_2 \geq 0$, and $\delta_k = 0$, with probability at least $\frac{1}{2}(1 - e^{-\frac{1}{2}(1 - 1/d)}) \geq \frac{1}{2}(1 - e^{-1/4}) > 0$ over $\bm{x}_0 \sim \mathrm{Unif}[-2B, 2B]^d$:
  1. if $0 \leq \alpha \leq \frac{B}{2d}$, every $K' \in \mathbb{N}$ with $f(\bm{x}_{K'}) \leq \frac{1}{2}(\min_j |z_0^{(j)}|)^2$ satisfies $K' \geq d$; and
  2. for every $C > 0$, on that same sample event, every $0 \leq \alpha \leq C \min_j |z_0^{(j)}|$ and $K' \in \mathbb{N}$ with $f(\bm{x}_{K'}) \leq \frac{1}{2}(\min_j |z_0^{(j)}|)^2$ satisfies $K' \geq \frac{d - 1}{C}$.

---

### 2. Theorem 6 (label `thm-fixed-pt`, Bullets 1–2, `main-adam.tex` lines 434–442) and Appendix H (label `pf-thm-fixed-pt`, lines 1266–1388)

#### Compiled source statement (`arXiv:2402.07114v1`)

Definition 2 (`main-adam.tex` lines 430–432) defines $\overline{\bm{x}}$ to be a fixed point of an iterate sequence $(\bm{x}_k)$ on $f$ if $\lim_{k \to \infty} f(\bm{x}_k) = f(\overline{\bm{x}})$. Assuming $\lim_{k \to \infty} \delta_k = \delta \geq 0$ (and the standing normalization $\lambda_{\min}(\bm{Q}) = 1$), Theorem 6 (label `thm-fixed-pt`, lines 434–442) states in Bullets 1 and 2:

- **Bullet 1 (line 438)**: If $\delta = 0$, there exists a fixed point $\overline{\bm{x}} \neq \bm{x}_*$ with non-zero gradient $\overline{\bm{g}} = \bm{Q}(\overline{\bm{x}} - \bm{x}_*)$ such that $\|\overline{\bm{g}}\|_1 \geq \frac{\alpha d \sqrt{1 - \beta_2}}{2}$.
- **Bullet 2 (line 439)**: If $\delta < \frac{\alpha}{2 \overline{R}}$ where $\overline{R} = \max_{j \in [d]} \max(|g_0^{(j)}|, \phi)$, there exists a fixed point $\overline{\bm{x}} \neq \bm{x}_*$ with non-zero gradient $\overline{\bm{g}} = \bm{Q}(\overline{\bm{x}} - \bm{x}_*)$ such that $\|\overline{\bm{g}}\|_\infty \geq \sqrt{(1 - \beta_2)\big(\frac{\alpha^2}{4} - \overline{R}^2 \delta^2\big)}$.

(Bullet 3 at line 440, stating that $\overline{\bm{x}} = \bm{x}_*$ is the unique fixed point whenever $\delta > \frac{\kappa \alpha}{2 \overline{r}}$, holds unconditionally.)

#### Discrepancies

1. **Unconditional existence of a non-trivial fixed point $\overline{\bm{x}} \neq \bm{x}_*$**: For a deterministic trajectory $(\bm{x}_k)$ from a given initialization $\bm{x}_0 \neq \bm{x}_*$, non-trivial fixed points need not exist in the regimes $\delta = 0$ or $0 < \delta < \frac{\alpha}{2 \overline{R}}$: if the first step lands directly at $\bm{x}_1 = \bm{x}_*$, all subsequent gradients vanish ($g_k = 0$ for $k \geq 1$), so $\lim_{k \to \infty} f(\bm{x}_k) = 0$ and $\bm{x}_*$ is the unique fixed point. Moreover, the proof in Appendix H explicitly introduces the coordinatewise gradient-magnitude convergence assumption $\lim_{k \to \infty} |g_k^{(i)}| = \overline{g}^{(i)}$ at line 1310 when deriving lower bounds on a non-zero limit $\overline{\bm{g}} \neq \bm{0}$.
2. **Full-dimension factor $d$ vs. support cardinality in Bullet 1 (`main-adam.tex` lines 438 and 1351–1354)**: Even when $(\bm{x}_k)$ converges to a genuine non-trivial fixed point $\overline{\bm{x}} \neq \bm{x}_*$ and every coordinate gradient magnitude $|g_k^{(i)}|$ converges to a limit $\overline{g}^{(i)} \geq 0$ with $\overline{\bm{g}} \neq \bm{0}$, line 1353 reduces the asymptotic balance inequality (label `eq:87-oct6`, line 1349)
   $$\sum_{i=1}^d \frac{(\overline{g}^{(i)})^2}{\sqrt{\frac{(\overline{g}^{(i)})^2}{1 - \beta_2} + r_i^2 \delta^2}} \geq \frac{\alpha}{2} \sum_{i=1}^d \frac{(\overline{g}^{(i)})^2}{\frac{(\overline{g}^{(i)})^2}{1 - \beta_2} + r_i^2 \delta^2}$$
   at $\delta = 0$ by treating $\frac{(\overline{g}^{(i)})^2}{(\overline{g}^{(i)})^2} = 1$ across all $d$ coordinates. For any coordinate with $g_k^{(i)} = 0$ for all $k$ (hence $\overline{g}^{(i)} = 0$), the $i$-th normalized step $u_k^{(i)}$ in `eq:85-oct6` vanishes identically and contributes $0$ rather than $1 - \beta_2$ to the right-hand sum, so the factor $d$ is replaced by the support size $|\{i \in [d] : \overline{g}^{(i)} \neq 0\}|$.

#### Counterexamples and adjusted formulations in Lean 4

- **Counterexamples to unconditional existence ([`FixedPointCounterexamples.lean`](Papers/arxiv_2402_07114/FixedPointCounterexamples.lean))**:
  - `Papers.arxiv_2402_07114.thm_fixed_pt_bullet1_existence_counterexample`: For every dimension $d \geq 1$, $\bm{Q} = \bm{I}_d$ ($\lambda_{\min}(\bm{Q}) = 1$), $\bm{x}_* = \bm{0}$, $\bm{x}_0 = (1, \ldots, 1)$, $\alpha = 1$, $\beta_2 = 1/2$, $\phi = 0$, and $\delta_k \equiv 0$, one has $\bm{x}_k = \bm{0}$ for all $k \geq 1$, so $\bm{x}_* = \bm{0}$ is the unique fixed point.
  - `Papers.arxiv_2402_07114.thm_fixed_pt_bullet2_existence_counterexample`: For every dimension $d \geq 1$, $\bm{Q} = \bm{I}_d$ ($\lambda_{\min}(\bm{Q}) = 1$), $\bm{x}_* = \bm{0}$, $\bm{x}_0 = (1, \ldots, 1)$, $\alpha = 13/12$, $\beta_2 = 1/2$, $\phi = 0$, and $\delta_k \equiv 5/12$, one has $\overline{R} = 1$ and $0 < \delta = \frac{5}{12} < \frac{\alpha}{2 \overline{R}} = \frac{13}{24}$, yet $\sqrt{v_0^{(i)} + \overline{R}^2 \delta_0^2} = \sqrt{1 + (5/12)^2} = \frac{13}{12} = \alpha$ in every coordinate, so $\bm{x}_k = \bm{0}$ for all $k \geq 1$ and $\bm{x}_* = \bm{0}$ is the unique fixed point.
- **Counterexample to the full-dimension factor $d$ in Bullet 1 (`Papers.arxiv_2402_07114.thm_fixed_pt_bullet1_support_counterexample`, [`FixedPointCounterexamples.lean`](Papers/arxiv_2402_07114/FixedPointCounterexamples.lean))**: On $d = 2$, $\bm{Q} = \bm{I}_2$ ($\lambda_{\min}(\bm{Q}) = 1$), $\bm{x}_* = \bm{0}$, $\alpha = 2$, $\beta_2 = 1/9$, $\phi = 0$, $\delta_k \equiv 0$, and $\bm{x}_0 = (0, 1)$, coordinate $0$ stays identically $0$ while $|g_k^{(1)}| \to \frac{\sqrt{8}}{3}$, so $\overline{\bm{x}} = (0, \frac{\sqrt{8}}{3}) \neq \bm{0}$ is a genuine fixed point ($\lim_{k \to \infty} f(\bm{x}_k) = \frac{4}{9} = f(\overline{\bm{x}})$) with
  $$\|\overline{\bm{g}}\|_1 = \frac{\sqrt{8}}{3} < \frac{2 \sqrt{8}}{3} = \frac{\alpha d \sqrt{1 - \beta_2}}{2},$$
  and in fact every $\overline{\bm{x}}' \in \mathbb{R}^2$ satisfying $f(\overline{\bm{x}}') = \frac{4}{9}$ has $\|\bm{Q}(\overline{\bm{x}}' - \bm{x}_*)\|_1 \leq \frac{4}{3} < \frac{2 \sqrt{8}}{3}$.
- **Sharp amended theorems ([`FixedPoints.lean`](Papers/arxiv_2402_07114/FixedPoints.lean), [`FixedPointBalance.lean`](Papers/arxiv_2402_07114/FixedPointBalance.lean))**:
  - `Papers.arxiv_2402_07114.thm_fixed_pt_bullet1_repaired` ([`FixedPointBalance.lean`](Papers/arxiv_2402_07114/FixedPointBalance.lean)): Whenever $\delta_k \to 0$, $|g_k^{(i)}| \to \overline{g}^{(i)}$ for each $i$, and $(\bm{x}_k)$ admits a fixed point $\overline{\bm{x}} \neq \bm{x}_*$, there exists a fixed point $\overline{\bm{x}}' \neq \bm{x}_*$ of $(\bm{x}_k)$ with non-zero gradient $\overline{\bm{g}}' = \bm{Q}(\overline{\bm{x}}' - \bm{x}_*)$ satisfying $|\overline{g}'^{(i)}| = \overline{g}^{(i)}$ for all $i$ and
    $$\sum_{i=1}^d |\overline{g}'^{(i)}| = \sum_{i=1}^d \overline{g}^{(i)} \geq \frac{\alpha \lambda_{\min}(\bm{Q}) \, |\{i \in [d] : \overline{g}'^{(i)} \neq 0\}| \sqrt{1 - \beta_2}}{2} \geq \frac{\alpha \lambda_{\min}(\bm{Q}) \sqrt{1 - \beta_2}}{2},$$
    matching $\frac{\alpha d \sqrt{1 - \beta_2}}{2}$ under $\lambda_{\min}(\bm{Q}) = 1$ whenever all $d$ coordinate limits are non-zero.
  - `Papers.arxiv_2402_07114.thm_fixed_pt_bullet2_of_limit` ([`FixedPointBalance.lean`](Papers/arxiv_2402_07114/FixedPointBalance.lean); non-vacuity witness `thm_fixed_pt_bullet2_nonvacuity_witness` in [`FixedPointCounterexamples.lean`](Papers/arxiv_2402_07114/FixedPointCounterexamples.lean)): Whenever $\delta_k \to \delta < \frac{\alpha \lambda_{\min}(\bm{Q})}{2 \overline{R}}$, $|g_k^{(i)}| \to \overline{g}^{(i)}$ for each $i$, and $(\bm{x}_k)$ admits a fixed point $\overline{\bm{x}} \neq \bm{x}_*$, there exists a fixed point $\overline{\bm{x}}' \neq \bm{x}_*$ of $(\bm{x}_k)$ with non-zero gradient $\overline{\bm{g}}' = \bm{Q}(\overline{\bm{x}}' - \bm{x}_*)$ satisfying $|\overline{g}'^{(i)}| = \overline{g}^{(i)}$ for all $i$ and $\|\overline{\bm{g}}'\|_\infty = \max_{j \in [d]} \overline{g}^{(j)} \geq \sqrt{(1 - \beta_2)\big(\frac{(\alpha \lambda_{\min}(\bm{Q}))^2}{4} - \overline{R}^2 \delta^2\big)}$.
  - `Papers.arxiv_2402_07114.thm_fixed_pt_bullet3` ([`FixedPoints.lean`](Papers/arxiv_2402_07114/FixedPoints.lean)): Unconditionally (with no coordinatewise limit assumption), whenever $\delta_k \to \delta > \frac{\lambda_{\max}(\bm{Q}) \alpha}{2 \overline{r}}$, one has $\lim_{k \to \infty} f(\bm{x}_k) = 0$ and $\bm{x}_*$ is the unique fixed point.

## Source & Attribution

- **Title**: *Towards Quantifying the Preconditioning Effect of Adam*
- **Author(s)**: Rudrajit Das, Naman Agarwal, Sujay Sanghavi, Inderjit S. Dhillon
- **Copyright**: Copyright © 2024 Rudrajit Das, Naman Agarwal, Sujay Sanghavi, Inderjit S. Dhillon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.07114 (`arXiv:2402.07114v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2402.07114v1` (`main-adam.tex` and `headers.tex`).
- **Coverage**: All formalizable definitions, assumptions, remarks, lemmas, propositions, corollaries, and theorems across Sections 3–5 and Appendices A–J of `arXiv:2402.07114v1` are formalized inside `namespace Papers.arxiv_2402_07114`:
  - **Empirical tables and plots**: Table 2 (label `tab1`) and Figure 1 (label `fig:adam-expt`, `figs/d_50_non-diag-feb6.pdf`, `figs/d_50_diag-feb6.pdf`) report numerical experiments in dimension `d = 50` illustrating the theoretical bounds rather than mathematical theorem statements.
  - **Amended statement discrepancies**: Two statement discrepancies in `arXiv:2402.07114v1` — Theorem 5 (label `lb-diag`, missing step-size upper bound and single-coordinate threshold `2B` vs. `B` in Appendix E) and Theorem 6 (label `thm-fixed-pt`, Bullets 1–2, unconditional non-trivial fixed-point existence when iterates reach `x_*` in finitely many steps and full-dimension factor `d` vs. gradient-limit support size when some coordinates vanish) — are accompanied by compiling counterexamples on positive-definite Euclidean quadratics and sharp amended theorems; see `## Formalization Notes` for details.

## Shared Mathematical Carriers

All statements are formulated on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Euclidean spaces and spectral matrix theory**: `EuclideanSpace ℝ (Fin d)` (`WithLp 2 (Fin d → ℝ)`), `Matrix (Fin d) (Fin d) ℝ`, `Matrix.PosDef`, `Matrix.toEuclideanLin`, `Matrix.IsHermitian.eigenvalues` and `Matrix.IsHermitian.eigenvectorUnitary`, `Matrix.l2CondNumber` (`PaperLib.Analysis.Matrix.Perturbation`), Rayleigh-quotient spectral bounds (`PaperLib.Analysis.Matrix.RayleighBound`, `TauCeti.Analysis.Matrix.Eigenvalues`), and Gershgorin discs `Matrix.offDiagRowSum` / `Matrix.eigenvalue_mem_iUnion_gershgorinDisc` (`PaperLib.LinearAlgebra.Matrix.GershgorinDisc`).
- **First-order optimization**: `TauCeti.HasLipschitzGrad` (`PaperLib.Optimization.FirstOrder.Smoothness`), `TauCeti.IsPolyakLojasiewicz` (`PaperLib.Optimization.FirstOrder.ProximalGradient`), and Kingma–Ba Adam iterates `Optimization.AdamParams` / `Optimization.AdamState` / `Optimization.adamRollout` (`PaperLib.Optimization.FirstOrder.Adam`).
- **Probability and uniform box initialization**: `ProbabilityTheory.IsIIDSample` (`PaperLib.Probability.Independence.IIDSample`) and `TauCeti.Probability.uniformMeasure` / `MeasureTheory.pdf.IsUniform` (`TauCeti.Probability.Distributions.Uniform.Basic`).

## Module & Section Mapping

| Lean Module | Source Sections & Labels (`main-adam.tex`) | Key Declarations (`namespace Papers.arxiv_2402_07114`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2402_07114/Defs.lean) | Sec. 3 (`prelim`, `definitions`), App. A (`connection-app`) | `quadObj`, `quadGrad`, `hasFDerivAt_quadObj`, `kappaDiag`, `jacobiPrecond`, `kappaBar`, `qHat`, `kappaHat`, `gBar`, `gHat`, `gdIter`, `AdamPaperState`, `adamPaperIter`, `adamNoMomIter`, `connection_vanilla_adam_eq` |
| [`ScalarDecay.lean`](Papers/arxiv_2402_07114/ScalarDecay.lean) | App. C (`log-fact`), shared two-stage recursion | `log_inv_one_sub_ge`, `geom_sum_pow_le_inv_one_sub`, `max_sq_eq_of_nonneg`, `twoStageLinearDecay`, `twoStageQuadDecay` |
| [`MatrixSpectral.lean`](Papers/arxiv_2402_07114/MatrixSpectral.lean) | Sec. 3.2 (`definitions`) | `kappaDiag_le_l2CondNumber`, `kappaBar_eq_mu2_div_mu1`, `kappaHat_le_sqrt_kappaDiag_mul_kappaBar`, `kappaDiag_eq_l2CondNumber_of_diagonal`, `kappaHat_diagonal` |
| [`SpectralContraction.lean`](Papers/arxiv_2402_07114/SpectralContraction.lean) | Sec. 4 (`diag-dom`, `prop:bar-kappa`, `bad-kappa-bar`), Sec. 4.1 (`pf-sketch`), App. F–G | `IsNuDiagDominant`, `prop_bar_kappa`, `badKappaBarMat`, `bad_kappa_bar_posDef`, `bad_kappa_bar_eq`, `vHatCoord`, `wHatCoord`, `gBar_adamNoMomIter_succ`, `norm_gBar_adamNoMomIter_succ_le` |
| [`UniformInit.lean`](Papers/arxiv_2402_07114/UniformInit.lean) | Sec. 4 (`dist`), App. B (`unif-hard`), App. D (`lem5-jan3`), App. E (`lb-diag-pf` event bounds) | `unifBoxMeasure`, `isIIDSample_unifClippedVec`, `lem5_jan3`, `lb_diag_good_event_prob`, `lb_diag_init_event_prob`, `RandomInitAssumption`, `unif_satisfies_randomInit`, `abs_gHat_ge_of_isNuDiagDominant`, `approxDiag_unif_min_gHat_bound_of_le` |
| [`DiagonalQuadratic.lean`](Papers/arxiv_2402_07114/DiagonalQuadratic.lean) | Sec. 4 (`thm5`, `thm3-diag`, `cor-2`), App. D (`pf-2`, `thm3-diag-det`, `lem1-sep30-2`, `lem1-oct1-2`) | `quadObj_hasLipschitzGrad`, `quadObj_isPolyakLojasiewicz`, `thm5`, `thm5_normalized`, `lem1_oct1_2`, `lem1_sep30_2`, `thm3_diag_det`, `thm3_diag`, `thm3_diag_joint_witness`, `cor_2` |
| [`DiagonalLowerBound.lean`](Papers/arxiv_2402_07114/DiagonalLowerBound.lean) | Sec. 4 (`lb-diag`), App. E (`lb-diag-pf`) | `lb_diag_deterministic`, `lb_diag_counterexample`, `lb_diag_repaired` |
| [`GeneralQuadDecay.lean`](Papers/arxiv_2402_07114/GeneralQuadDecay.lean) | Sec. 4.1 (`lem1-sep30-mini`), App. C (`lem1-sep30`, `lem1-oct1`, `lem3-jan7`) | `norm_gBar_le_norm_gHat_div_rho1`, `norm_gHat_le_rho2_mul_norm_gBar`, `infNorm_gHat_le_of_isNuDiagDominant`, `lem3_jan7`, `lem1_oct1`, `lem1_sep30`, `lem1_sep30_mini` |
| [`GeneralQuadratic.lean`](Papers/arxiv_2402_07114/GeneralQuadratic.lean) | Sec. 4 (`thm3`, `eq:6-jan8`, `remark-2-jan8`, `rmk-diag-dom`), App. B (`unif-hard`), App. C (`pf-1`, `thm3-det`) | `kappaAdam`, `thm3_deterministic_pointwise`, `thm3_det`, `thm3`, `thm3_approxDiag_unif`, `kappaAdam_le_simple`, `remark_2_jan8`, `rmk_diag_dom`, `kappaAdam_le_of_isNuDiagDominant`, `generalQuad_nonvacuity_witness` |
| [`FixedPoints.lean`](Papers/arxiv_2402_07114/FixedPoints.lean) | Sec. 4.2 (`sec-fixed-pt`, `thm-fixed-pt`), App. H (`pf-thm-fixed-pt`) | `IsFixedPoint`, `thm_fixed_pt_trivial`, `adamNoMomDenom`, `adamNoMomStepVec`, `quadObj_adamNoMomIter_sub_succ`, `thm_fixed_pt_bullet3` |
| [`FixedPointBalance.lean`](Papers/arxiv_2402_07114/FixedPointBalance.lean) | Sec. 4.2 (`thm-fixed-pt`), App. H (`pf-thm-fixed-pt`) | `tendsto_ema_of_tendsto`, `adamNoMomIter_limit_balance_ineq`, `thm_fixed_pt_bullet1_repaired`, `thm_fixed_pt_bullet2_of_limit` |
| [`FixedPointCounterexamples.lean`](Papers/arxiv_2402_07114/FixedPointCounterexamples.lean) | Sec. 4.2 (`thm-fixed-pt`), App. H (`pf-thm-fixed-pt`) | `thm_fixed_pt_bullet1_existence_counterexample`, `thm_fixed_pt_bullet2_existence_counterexample`, `thm_fixed_pt_bullet1_support_counterexample`, `thm_fixed_pt_bullet2_nonvacuity_witness` |
| [`PerCoordinatePL.lean`](Papers/arxiv_2402_07114/PerCoordinatePL.lean) | Sec. 5 (`def-smooth`, `def-PL`, `thm-gd-plc`, `def-1-jan20`, `new-PLC`, `cor1-jan20`, `rmk8-jan20`, `lower-bound`), App. J (`lem11-jan18`, `lem12-jan18`) | `thm_gd_plc`, `IsPerCoordSmooth`, `lMin`, `lMax`, `IsSmoothDepGlobalPL`, `PerCoordPLInit`, `cor1_jan20`, `rmk8_jan20_gd_rate`, `lem11_jan18`, `lem12_jan18` |
| [`PerCoordinatePLDecay.lean`](Papers/arxiv_2402_07114/PerCoordinatePLDecay.lean) | App. I–J (`lem1-dec15`, `lem2-dec15`) | `initScale`, `lem2_dec15`, `lem1_dec15` |
| [`PerCoordinatePLConvergence.lean`](Papers/arxiv_2402_07114/PerCoordinatePLConvergence.lean) | Sec. 5 (`thm-adanorm-plc`), App. I (`thm-adanorm-plc-full`, `rmk11-jan29`) | `thm_adanorm_plc_full`, `thm_adanorm_plc`, `perCoordPL_nonvacuity_witness` |

## Summary of Main Results

1. **Optimizer equivalence and spectral preconditioning ([`Defs.lean`](Papers/arxiv_2402_07114/Defs.lean), [`MatrixSpectral.lean`](Papers/arxiv_2402_07114/MatrixSpectral.lean), [`SpectralContraction.lean`](Papers/arxiv_2402_07114/SpectralContraction.lean))**:
   - Exact algebraic correspondence between the paper's coordinate-stabilized Adam recurrence (`AdamPaperState`, initialized at `v_{-1} = 0` so `v_k = ∑_{l=0}^k β_2^{k-l} g_l^2`) and standard bias-corrected Kingma–Ba Adam (`Optimization.adamRollout`) under step-size and stabilization rescaling (`connection_vanilla_adam_eq`).
   - Spectral bounds `κ_diag ≤ κ` (`kappaDiag_le_l2CondNumber`) and `κ̂ ≤ √(κ_diag κ̄)` (`kappaHat_le_sqrt_kappaDiag_mul_kappaBar`), Gershgorin bounds `κ̄ ≤ (1 + ν) / (1 - ν)` and `κ ≤ ((1 + ν) / (1 - ν)) κ_diag` for `ν`-diagonally-dominant positive-definite Hessians (`prop_bar_kappa`, Theorem 4), and the `2 × 2` example `Q = [[b, b - 1], [b - 1, b]]` with `κ_diag = 1` and `κ̄ = κ = 2b - 1` (`bad_kappa_bar_eq`, Proposition 1).

2. **Diagonal quadratics and dimension dependence ([`DiagonalQuadratic.lean`](Papers/arxiv_2402_07114/DiagonalQuadratic.lean), [`DiagonalLowerBound.lean`](Papers/arxiv_2402_07114/DiagonalLowerBound.lean), [`UniformInit.lean`](Papers/arxiv_2402_07114/UniformInit.lean))**:
   - Folklore gradient descent iteration complexity `O(κ log(√κ ‖x_0 - x_*‖_2 / ε))` on positive-definite quadratics (`thm5`, Theorem 1).
   - High-probability convergence of Adam without momentum (`β_1 = 0`) on diagonal quadratics under `x_0^(i) ~ Unif[-2B, 2B]` with effective condition number `κ_Adam = min(d / log(1/p) + 1, κ)` (`thm3_diag` / `thm3_diag_det`, Theorems 2 and 10; separation `cor_2`, Remark 1; non-vacuity witness `thm3_diag_joint_witness`).
   - Necessary `Ω(d)` dimension dependence when `δ_k = 0` under bounded step sizes `0 ≤ α ≤ B / (2d)` or `0 ≤ α ≤ C min_j |z_0^(j)|` (`lb_diag_repaired`, repairing Theorem 5), alongside the `O(log d)` large-step counterexample (`lb_diag_counterexample`).

3. **General and diagonally dominant quadratics ([`GeneralQuadDecay.lean`](Papers/arxiv_2402_07114/GeneralQuadDecay.lean), [`GeneralQuadratic.lean`](Papers/arxiv_2402_07114/GeneralQuadratic.lean), [`SpectralContraction.lean`](Papers/arxiv_2402_07114/SpectralContraction.lean), [`UniformInit.lean`](Papers/arxiv_2402_07114/UniformInit.lean))**:
   - High-probability convergence of Adam without momentum on general positive-definite quadratics under `RandomInitAssumption` (`thm3` / `thm3_det`, Theorems 3 and 9) via pseudo-linear contraction in the `ḡ = Q^{1/2}(x - x_*)` basis (`norm_gBar_adamNoMomIter_succ_le`) and two-stage super-linear/exponential decay (`lem1_oct1`, `lem1_sep30`, `lem1_sep30_mini`, Lemmas 1–3).
   - Simplified condition-number bounds `κ_Adam = O(min(d κ̄ √(d κ̄ κ_diag), κ̄ κ_diag))` (`kappaAdam_le_simple`), comparison with `κ` (`remark_2_jan8`, Remark 3), specialization to `ν`-diagonally-dominant Hessians yielding `O(min(d √(d κ), κ))` (`rmk_diag_dom`, `kappaAdam_le_of_isNuDiagDominant`), and convergence under uniform box initialization `Unif[-2B, 2B]^d` when `ν ≤ 1 / (3d)` (`thm3_approxDiag_unif`, Appendix B).

4. **Asymptotic fixed points of Adam ([`FixedPoints.lean`](Papers/arxiv_2402_07114/FixedPoints.lean), [`FixedPointBalance.lean`](Papers/arxiv_2402_07114/FixedPointBalance.lean), [`FixedPointCounterexamples.lean`](Papers/arxiv_2402_07114/FixedPointCounterexamples.lean))**:
   - Exact one-step quadratic energy identity (`quadObj_adamNoMomIter_sub_succ`), unconditional global convergence to `x_*` when `lim_{k → ∞} δ_k > κ α / (2 r̄)` (`thm_fixed_pt_bullet3`, Theorem 6 Bullet 3), and asymptotic gradient norm lower bounds at non-trivial fixed points when coordinatewise gradient magnitudes converge (`thm_fixed_pt_bullet1_repaired`, `thm_fixed_pt_bullet2_of_limit`), paired with explicit counterexamples to unguarded Bullets 1 and 2 and a joint non-vacuity witness (`thm_fixed_pt_bullet2_nonvacuity_witness`).

5. **Beyond quadratics: per-coordinate smoothness and smoothness-dependent PL ([`PerCoordinatePL.lean`](Papers/arxiv_2402_07114/PerCoordinatePL.lean), [`PerCoordinatePLDecay.lean`](Papers/arxiv_2402_07114/PerCoordinatePLDecay.lean), [`PerCoordinatePLConvergence.lean`](Papers/arxiv_2402_07114/PerCoordinatePLConvergence.lean))**:
   - Gradient descent complexity under `L`-smoothness and `μ`-PL (`thm_gd_plc`, Theorem 7), reduction from `{L_i}`-per-coordinate smoothness and `μ̃`-smoothness-dependent global PL to `L_max`-smoothness and `√(μ̃ L_min)`-PL (`cor1_jan20`, Corollary 1), per-coordinate descent and self-bounding gradient lemmas (`lem11_jan18`, `lem12_jan18`, Lemmas 10–11), and two-stage convergence of Adam without momentum (`thm_adanorm_plc` / `thm_adanorm_plc_full`, Theorems 8 and 12; anisotropic witness `perCoordPL_nonvacuity_witness`).
