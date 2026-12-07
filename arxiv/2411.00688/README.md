# Formalization of `arxiv-2411.00688`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, discrete total-variation geometry, iterative
optimization algorithms, cited convergence theorems, structural equivalences, and verified formula
notes from Evangelos Papoutsellis, Zeljko Kereta, and Kostas Papafitsoros, *Why do we regularise
in every iteration for imaging inverse problems?* (`arXiv:2411.00688v1`).

## Formalization Notes

Source: Evangelos Papoutsellis, Zeljko Kereta, and Kostas Papafitsoros, *Why do we regularise in
every iteration for imaging inverse problems?* (`arXiv:2411.00688`, staged `2024-11-01`,
`arxiv_version.tex`).

All items below concern compiled LaTeX statements before `\end{document}` in `arxiv_version.tex`
and are accompanied by compiling Lean 4 counterexamples on genuine carriers satisfying every
standing hypothesis of the preprint in [`Errata.lean`](Papers/arxiv_2411_00688/Errata.lean).

---

### Verified Statement & Formula Discrepancies

#### 1. Algorithm 3 (FISTA) Momentum Coefficient and Extrapolation Indexing

1. **Exact source location**: `arxiv_version.tex`, Section 1,
   Algorithm 3 (`\label{alg:FISTA}`, lines 210–212):
   > Line 210: "$t_{k+1}=\frac{1+\sqrt{1+4t_k^2}}{2}$, $a_k=\frac{t_{k-1}}{t_{k+1}}$" (with $t_0=1$)
   >
   > Line 211: "$\bar{\mathbf{x}}_{k+1} = \mathbf{x}_k + a_k(\mathbf{x}_k - \mathbf{x}_{k+1})$"
   >
   > Line 212: "$\mathbf{x}_{k+1} = \mathrm{prox}_{\gamma g}(\bar{\mathbf{x}}_{k+1} - \gamma\nabla f(\bar{\mathbf{x}}_{k+1}))$"
2. **Note**:
   - Line 210 prints $t_{k-1}$ in the numerator of $a_k$ instead of $t_k - 1$: at $k = 0$ this
     references the uninitialized quantity $t_{-1}$ (and under `ℕ` truncation gives $t_0 / t_1 > 0$
     rather than $(t_0 - 1)/t_1 = 0$), while for $k = 1$ we have $t_0 / t_2 > (t_1 - 1)/t_2$,
     violating the Beck–Teboulle weight identity $a_k t_{k+1} = t_k - 1$.
   - Line 211 writes $\mathbf{x}_k - \mathbf{x}_{k+1}$ instead of $\mathbf{x}_k - \mathbf{x}_{k-1}$
     prior to computing $\mathbf{x}_{k+1}$ on line 212. Treated as an equation, this couples
     $\bar{\mathbf{x}}_{k+1}$ and $\mathbf{x}_{k+1}$ implicitly and disagrees with causal FISTA
     already at $k = 0$ and $k = 1$ on $f(x) = \frac{1}{2}(x - 1)^2$, $g = 0$, $\gamma = 1/2$,
     $x_0 = 0$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2411_00688/Errata.lean`):
   - `ImagingInverse.erratum1_literal_vs_repaired_fistaMomentum_zero`
   - `ImagingInverse.erratum1_literal_fistaMomentum_one_violates_weight_eq`
   - `ImagingInverse.erratum1_fista_circular_step_counterexample`
4. **Amended formalization**: [`InverseProblem.lean`](Papers/arxiv_2411_00688/InverseProblem.lean) formalizes the causal
   Beck–Teboulle momentum `ImagingInverse.repairedFistaMomentum` ($(t_k - 1)/t_{k+1}$) and
   `ImagingInverse.fistaIterState` (backed by `TauCeti.fistaState`), proving the $O(1/k^2)$ rate
   `ImagingInverse.fistaIter_sub_le_div_sq`.

---

#### 2. ProxSkip Expected Proximal-Evaluation Complexity Exponent

1. **Exact source location**: `arxiv_version.tex`, Section 1,
   Subsection "The ProxSkip algorithm" (line 255, referencing `\label{eq:optimal_prob}`):
   > "In the case of equality in \eqref{eq:optimal_prob}, the algorithm converges (in expectation) at
   > a linear rate with $\gamma=\frac{1}{L}$ and the iteration complexity is
   > $\mathcal{O}(\frac{L}{\mu}\log(\frac{1}{\varepsilon}))$. In addition, the total number of
   > proximal evaluations (in expectation) are only $\mathcal{O}(\frac{1}{\sqrt{p}}\log(\frac{1}{\varepsilon}))$."
2. **Note**: When $p = \sqrt{\mu / L}$ and the algorithm runs for
   $K = \Theta(\frac{L}{\mu}\log(1/\varepsilon))$ iterations with independent proximal evaluation
   probability $p$ per step, the expected number of proximal evaluations is
   $$p \cdot K = \sqrt{\frac{\mu}{L}} \cdot \Theta\!\left(\frac{L}{\mu}\log\frac{1}{\varepsilon}\right) = \Theta\!\left(\sqrt{\frac{L}{\mu}}\log\frac{1}{\varepsilon}\right) = \Theta\!\left(\frac{1}{p}\log\frac{1}{\varepsilon}\right),$$
   not $\mathcal{O}(\frac{1}{\sqrt{p}}\log(1/\varepsilon))$. Since $(1/p) / (1/\sqrt{p}) =
   1/\sqrt{p} \to \infty$ as $\mu / L \to 0^+$, no uniform constant $C > 0$ bounds
   $p \cdot (L/\mu)\log(1/\varepsilon)$ by $C \cdot (1/\sqrt{p})\log(1/\varepsilon)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2411_00688/Errata.lean`):
   - `ImagingInverse.erratum2_proxSkip_expected_prox_complexity_gap`
4. **Amended formalization**: [`ProxSkip.lean`](Papers/arxiv_2411_00688/ProxSkip.lean) proves the exact expected proximal
   call count `ImagingInverse.ProxSkipTrajectory.expected_proxCalls_eq` ($K p$) and optimal
   complexity identity `ImagingInverse.expected_proxCalls_optimal_prob`:
   $p \cdot \frac{L}{\mu}\log(\Psi_0 / \varepsilon) = \frac{1}{p}\log(\Psi_0/\varepsilon) =
   \sqrt{\frac{L}{\mu}}\log(\Psi_0/\varepsilon)$.

---

#### 3. Dual-ROF Projection Formula Normalization and Pixelwise Action

1. **Exact source location**: `arxiv_version.tex`, Section 2.1,
   Eq. (7) (`\label{eq:projection_c}`, line 286):
   > "$\mathcal{P}_{C}(\mathbf{x}) = \frac{\mathbf{x}}{\max\{\alpha, \|\mathbf{x}\|_2\}}, \quad C = \{\|\mathbf{q}\|_{2,\infty} \le \alpha : \mathbf{q} \in \mathbb{R}^{2\times d}\}$"
2. **Note**:
   - The numerator omits $\alpha$ (equivalently, the denominator should normalize $\|\mathbf{x}_i\|_2$
     by $\alpha$: $\frac{\alpha \mathbf{x}_i}{\max\{\alpha, \|\mathbf{x}_i\|_2\}} =
     \frac{\mathbf{x}_i}{\max\{1, \|\mathbf{x}_i\|_2/\alpha\}}$). Whenever $\alpha \neq 1$ (such as
     $\alpha = 0.5$ in Section 2.1, line 319), even on a single pixel ($d = 1$), vectors with
     $\|\mathbf{x}\|_2 > \alpha$ are mapped outside $C$ (e.g. norm $1 > 0.5$), and feasible vectors
     with $0 < \|\mathbf{x}\|_2 < \alpha$ are rescaled rather than fixed.
   - For multi-pixel images ($d \ge 2$), orthogonal projection onto $C = \{\|\mathbf{q}\|_{2,\infty}
     \le \alpha\}$ acts pixelwise on each 2D vector $\mathbf{q}_i$, whereas dividing globally by
     $\max\{\alpha, \|\mathbf{x}\|_2\}$ alters already-feasible pixels even when $\alpha = 1$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2411_00688/Errata.lean`):
   - `ImagingInverse.erratum3_literalProjC_escapes_dualBall`
   - `ImagingInverse.erratum3_literalProjC_not_idempotent_on_dualBall`
   - `ImagingInverse.erratum3_literalProjC_global_vs_pixelwise_two_pixel`
4. **Amended formalization**: [`DiscreteTotalVariation.lean`](Papers/arxiv_2411_00688/DiscreteTotalVariation.lean) defines
   the pixelwise projection `ImagingInverse.projL2InfBall` via `TauCeti.projClosedBall 0 α` and
   proves its exact identification with $\mathrm{prox}_{\iota_C}$ in
   `ImagingInverse.proximalMap_erealIndicator_dualBall_eq_projL2InfBall`.

---

#### 4. Algorithm 6 (`PDHGSkip-2`) Extrapolation and Intermediate Iterate Indices

1. **Exact source location**: `arxiv_version.tex`, Section 3.2,
   Algorithm 6 (`\label{alg:PDHGSkip}`, lines 540–549):
   > Line 540: "$\hat{\mathbf{x}}_k = \mathbf{x}_k - \sigma(\mathcal{K}^T\mathbf{y}_k - \mathbf{h}_k)$"
   >
   > Line 547: "$\bar{\mathbf{x}}_{k+1} = 2\mathbf{x}_{k+1} - \mathbf{x}_k$"
   >
   > Line 548: "$\mathbf{y}_{k+1} = \mathrm{prox}_{\tau f^*}(\mathbf{y}_k + \tau\mathcal{K}\bar{\mathbf{x}}_k)$"
   >
   > Line 549: "$\mathbf{h}_{k+1} = \mathbf{h}_k + \frac{p}{\sigma}(\mathbf{x}_{k+1} - \hat{\mathbf{x}}_{k+1})$"
2. **Note**:
   - Line 548 evaluates the dual update at $\bar{\mathbf{x}}_k$ (uninitialized at $k = 0$) instead of
     the extrapolated iterate $\bar{\mathbf{x}}_{k+1}$ computed on line 547. Even taking
     $\bar{\mathbf{x}}_0 = \mathbf{x}_0$ at $p = 1$, this deviates from PDHG at $k = 0$, contrary
     to line 574.
   - Line 549 writes $\hat{\mathbf{x}}_{k+1}$ instead of $\hat{\mathbf{x}}_k$ from line 540.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2411_00688/Errata.lean`):
   - `ImagingInverse.erratum4_literal_pdhgSkip2_diverges_from_pdhg`
   - `ImagingInverse.erratum4_literal_pdhgSkip2_h_update_mismatch`
4. **Amended formalization**: [`PDHGSkip.lean`](Papers/arxiv_2411_00688/PDHGSkip.lean) formalizes the causal indices
   $\bar{\mathbf{x}}_{k+1}$ and $\hat{\mathbf{x}}_k$ in `ImagingInverse.PDHGSkip2Trajectory`,
   proving both the common saddle-point characterization across both coin branches
   (`ImagingInverse.pdhgSkip2_common_fixedPoint_iff`) and exact $p = 1$ reduction to classical PDHG
   for arbitrary initialization $\mathbf{h}_0$
   (`ImagingInverse.PDHGSkip2Trajectory.ae_eq_pdhgIter_of_p_eq_one`).

---

#### 5. Dual-ROF ProjGD Fixed Stepsize Endpoint ($\gamma = 2 / \|\mathbf{D}\|^2$)

1. **Exact source location**: `arxiv_version.tex`, Section 2.1
   (`\label{sec:dualTV}`, line 283):
   > "Projected Gradient Descent (ProjGD) iteration $\bm{q_{k+1}} = \mathcal{P}_{C}(\bm{q_{k}} + \gamma\dmat(\bm{\mathrm{div}\bm{q_{k}}}+\bb))$ which is globally convergent under a fixed stepsize $\gamma\le\frac{2}{\|\dmat\|^2}$ \cite{Aujol2009},"
2. **Note**:
   - The Dual-ROF objective $\mathcal{F}(\mathbf{q}) = \frac{1}{2}\|\mathbf{\mathrm{div}}\,\mathbf{q} +
     \mathbf{b}\|_2^2 + \frac{1}{2}\|\mathbf{b}\|_2^2$ has gradient $\nabla \mathcal{F}(\mathbf{q})
     = -\mathbf{D}(\mathbf{\mathrm{div}}\,\mathbf{q} + \mathbf{b})$ with sharp Lipschitz
     constant $L = \|\mathbf{D}\|^2$. While every strict fixed stepsize $0 < \gamma < 2 /
     \|\mathbf{D}\|^2$ yields global iterate convergence for both $\mathbf{q}_k$ and $\mathbf{b}
     + \mathbf{\mathrm{div}}\,\mathbf{q}_k$, including the endpoint $\gamma = 2 / \|\mathbf{D}\|^2$
     permits non-convergent 2-cycles.
   - Specifically, on the $2 \times 2$ checkerboard image $b_{i,j} = (-1)^{i+j}$ with $\alpha = 3$,
     we have $\|\mathbf{D}\|^2 = 4$ and endpoint stepsize $\gamma = 2 / \|\mathbf{D}\|^2 = 1/2$.
     Starting from $\mathbf{q}_0 = 0 \in C$, we have $\mathbf{q}_{2k} = 0$ and $\mathbf{q}_{2k+1} =
     \frac{1}{2}\mathbf{D}\mathbf{b} \neq 0$ (whose pixel Euclidean norms are at most $\sqrt{2}
     \le 3$). Neither $\mathbf{q}_k$ nor the primal reconstructions $\mathbf{b} +
     \mathbf{\mathrm{div}}\,\mathbf{q}_k$ (alternating between $\mathbf{b}$ and $-\mathbf{b}$)
     converge, and $\mathcal{F}(\mathbf{q}_k) = 4 > 2 = \min_C \mathcal{F}$ at every iteration.
   - For the specific Section 2.1 stepsize $\gamma = 1/8$ (line 327), global convergence does hold
     because $\|\mathbf{D}\|^2 < 8$ strictly on every finite $m \times n$ grid
     (`ImagingInverse.norm_gradNeumann_sq_lt_eight`).
3. **Compiling Lean counterexample** (`Papers/arxiv_2411_00688/Errata.lean`):
   - `ImagingInverse.erratum5_projGD_endpoint_two_cycle`
4. **Amended formalization**: [`DiscreteTotalVariation.lean`](Papers/arxiv_2411_00688/DiscreteTotalVariation.lean) proves
   the strict grid bound $\|\mathbf{D}\|^2 < 8$ (`ImagingInverse.norm_gradNeumann_sq_lt_eight`), and
   [`DualROF.lean`](Papers/arxiv_2411_00688/DualROF.lean) proves global convergence of both the dual ProjGD iterates and
   primal reconstructions under the strict stepsize condition $0 < \gamma < 2 / \|\mathbf{D}\|^2$
   (`ImagingInverse.tendsto_projGD_dualROF_of_lt_two_div`,
   `ImagingInverse.tendsto_projGD_dualROF_of_mul_lt_two`), as well as for all $0 < \gamma \le 1/4$
   (`ImagingInverse.tendsto_projGD_dualROF_of_le_one_div_four`) and $\gamma = 1/8$
   (`ImagingInverse.tendsto_projGD_dualROF_one_div_eight`).

---

### Minor Typographical & Numerical Notes

- **Figure 1 caption $\varepsilon$ typo (`arxiv_version.tex:314, 321, 399`)**: The caption on line
  321 prints "$\alpha = 0.55, \varepsilon = 0.1$", whereas the image filename on line 314
  (`epsilon_0.01`) and Section 2.2 (line 399, $p = 0.04767$) correspond to $\varepsilon = 0.01$:
  for $\mu = \varepsilon / \alpha$ and $L = 8 + \varepsilon / \alpha$, $\varepsilon = 0.01$ gives
  $\sqrt{\mu / L} = 1/21 \approx 0.04762 \le 0.04767$, while $\varepsilon = 0.1$ gives
  $\sqrt{\mu'/L'} > 0.14 > 0.04767$ (verified in
  `ImagingInverse.section22_epsilon_caption_vs_optimal_prob` in [`Errata.lean`](Papers/arxiv_2411_00688/Errata.lean)).
- **Algorithm 5 syntax (`arxiv_version.tex:527`)**: Line 527 omits the closing parenthesis of
  `\mathrm{prox}_{\tau f^*}(\mathbf{y}_k + \tau\mathcal{K}(\mathbf{x}_{k+1} + \hat{\mathbf{x}}_k))`.
- **Table 1 relative speed-up entry (`arxiv_version.tex:494`)**: Row 2 (`ProxSkip -100`, CPU time
  `39.43` s vs `FISTA - 100` at `83.205` s) lists speed-up `21.0%`, whereas
  $(83.205 - 39.43)/83.205 \approx 52.61\%$ (rows 1 and 3 match $(83.205 - 36.375)/83.205 \approx
  56.30\%$ and $(83.205 - 52.295)/83.205 \approx 37.15\%$).
- **Dual-ROF constant shift (`arxiv_version.tex:277`)**: Eq. (6) includes $+\frac{1}{2}\|\mathbf{b}\|^2$
  rather than maximizing $-\frac{1}{2}\|\mathrm{div}\,\mathbf{q} + \mathbf{b}\|^2 +
  \frac{1}{2}\|\mathbf{b}\|^2$; since $+\frac{1}{2}\|\mathbf{b}\|^2$ is constant in $\mathbf{q}$,
  the minimizers $\mathbf{q}^*$ and primal–dual link $\mathbf{u}^* = \mathbf{b} +
  \mathrm{div}\,\mathbf{q}^*$ are unaffected (`ImagingInverse.dualROF_strong_duality`).
- **Control-variate cancellation at $p = 1$ (`arxiv_version.tex:360, 574`)**: In both `ProxSkip`
  and `PDHGSkip-2` at $p = 1$, $\mathbf{h}_k$ is generally nonzero after step $0$ whenever a
  non-trivial proximal step occurs, but it cancels identically out of the proximal argument so the
  primal (and dual) iterates match PGD/PDHG identically (`ae_eq_proxGradIter_of_p_eq_one`,
  `ae_eq_pdhgIter_of_p_eq_one`).

## Source & Attribution

- **Title**: Why do we regularise in every iteration for imaging inverse problems?
- **Authors**: Evangelos Papoutsellis, Zeljko Kereta, Kostas Papafitsoros
- **Copyright**: Copyright © 2024 the author(s), retained under the source license (no separate
  copyright line is printed in `arxiv_version.tex`).
- **Source**: [https://arxiv.org/abs/2411.00688](https://arxiv.org/abs/2411.00688)
  (`arXiv:2411.00688`, `math.NA`, staged `2024-11-01`; no DOI supplied).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind under
  Section 5 of CC BY 4.0 (see the legal code link above).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2411_00688.lean` and
  `Papers/arxiv_2411_00688/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint (and distributed under Apache-2.0).
  Mathematical formulations, definitions, algorithms, and proofs have been translated and
  formalized in Lean 4, with documented repairs noted in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Scope boundary**: The source preprint (`arXiv:2411.00688`, staged `2024-11-01` in
  `arxiv_version.tex`) is an empirical and algorithmic imaging paper
  without formal `theorem`/`proof` environments. Its CPU timing measurements, SSIM values, and
  numerical experiments on shapes and synchrotron/catalyst tomography data are computational studies
  outside formal proof scope, and Section 5 explicitly leaves convergence analysis of the newly
  proposed `PDHGSkip-2` method (as well as non-smooth Kullback–Leibler divergence fidelity
  extensions) for future work. Accordingly, this formalization proves:
  1. Well-posedness, proximal characterization, and convergence guarantees for deterministic first-
     order methods (`GD`, `PGD`/`ISTA`, `FISTA`, `AProjGD`), stochastic `ProxSkip`, and `PDHG`.
  2. Exact 2D Neumann finite-difference TV geometry ($\|\mathbf{D}\|^2 < 8$, checkerboard
     sharpness, $\mathrm{div} = -\mathbf{D}^T$, $\ell_{2,1}$–$\ell_{2,\infty}$ duality, and
     pixelwise dual-ball projection $\mathcal{P}_C = \mathrm{prox}_{\iota_C}$).
  3. Primal–dual strong duality, non-strong-convexity of Dual-ROF, and algorithmic instantiations
     for Dual-ROF and Dual-Huber-ROF.
  4. Coercivity, attainment, inexact inner TV-proximal duality-gap bounds, and unified FBS/PDHG
     equivalence for 2D discrete convolution deblurring and nonnegative discrete Radon tomography.
  5. Exact stochastic trajectory models, fixed-point saddle characterizations, and $p = 1$ reduction
     to classical PDHG for `PDHGSkip-1` and `PDHGSkip-2`, alongside implicit/explicit $\ell^2$-TV
     saddle equivalence.
  6. Compiling Lean counterexamples and adjusted formulations for five statement/formula discrepancies
     (`## Formalization Notes`).

## Module Structure

| Module | LOC | Mathematical Scope | Source Correspondence |
|---|---:|---|---|
| [`InverseProblem.lean`](Papers/arxiv_2411_00688/InverseProblem.lean) | 1,144 | Variational inverse problems, `IsProxMinimizer`, closed-form `weightedL1`/`closedBall`/quadratic proximal maps, `gdIter`, `pgdIter` ($O(1/k)$ & linear rates), `fistaIterState` ($O(1/k^2)$), `apgLinearIter` ($(1 - \sqrt{\mu/L})^k$), and `Fin 2` witnesses | Sec. 1 Eqs. (1)–(3), Algs. 1–3, Sec. 2.2 AProjGD (L140–242, L399) |
| [`DiscreteTotalVariation.lean`](Papers/arxiv_2411_00688/DiscreteTotalVariation.lean) | 1,118 | `ImageSpace`, `DualFieldSpace`, 2D Neumann `gradNeumann` ($\|\mathbf{D}\|^2 < 8$ + checkerboard $8 - 4/m - 4/n \to 8$), kernel iff constant, `divNeumann`, `isoTV`, `dualBall`, `projL2InfBall` $= \mathrm{prox}_{\iota_C}$, and `benchmarkImage2x2` | Sec. 1 `\label{mainTV}` (L262–270), Sec. 2.1 `\label{eq:projection_c}` (L275–290, L327) |
| [`ProxSkip.lean`](Papers/arxiv_2411_00688/ProxSkip.lean) | 1,000 | `IsBernoulliLaw`, `ProxSkipTrajectory`, canonical `Measure.infinitePi` construction, finite-state adaptedness, $p = 1$ PGD reduction, linear convergence, optimal probability $p \ge \sqrt{\mu/L}$, expected prox count $K p$, and a.s. convergence | Sec. 1 Alg. 4 `\label{alg:ProxSkip}` & `\label{eq:optimal_prob}` (L221–256), Sec. 2.1 (L360) |
| [`DualROF.lean`](Papers/arxiv_2411_00688/DualROF.lean) | 1,497 | Primal–dual ROF & Huber-ROF strong duality ($\mathbf{u}^* = \mathbf{b} + \mathrm{div}\,\mathbf{q}^*$), `not_strongConvexOn_dualROFObj`, duality-gap bounds, `projGDStepDualROF` global convergence ($0 < \gamma < 2/\|\mathbf{D}\|^2$, $\gamma \le 1/4$, $\gamma = 1/8$), $p = 1$ ProxSkip reduction, Dual-Huber-ROF ProxSkip/AProjGD convergence, and Sec. 2.2 parameters ($\alpha=0.55, \varepsilon=0.01, p=0.04767$) | Sec. 2.1 `\label{sec:dualTV}`, `\label{eq:dual_TV}` (L273–372), Sec. 2.2 `\label{sec:huber}`, `\label{eq:dual_huber_rof}` (L373–400) |
| [`PDHGSkip.lean`](Papers/arxiv_2411_00688/PDHGSkip.lean) | 1,484 | Linear-composite saddle points `IsLinearPrimalDualSaddle`, classical `pdhgIter` convergence ($\sigma\tau\|\mathcal{K}\|^2 < 1$), `bernoulliOp`, `PDHGSkip1Trajectory`, `PDHGSkip2Trajectory` (common fixed-point & $p = 1$ PDHG recovery), implicit/explicit $\ell^2$-TV, `nonnegOrthant` prox, and $3 \times 3$ joint witness | Sec. 3.2 `\label{eq:pd_objective}`, Algs. 5–6 (`\label{alg:PDHGSkip_Condat}`, L505–577), Sec. 3.3 (L601) |
| [`TVDeblurringAndTomography.lean`](Papers/arxiv_2411_00688/TVDeblurringAndTomography.lean) | 1,277 | Coercivity and global/nonnegative attainment of `tvInverseObj`, clamped 2D `conv2DOp`, nonnegative `raySumOp`, inexact TV-proximal duality-gap bounds, unified FBS/PDHG equivalence, and $3 \times 3$ deblurring & tomography benchmarks | Sec. 1 `\label{mainTV}`, Sec. 3.1 `\label{sec:ProxSkip_TV_deblurring}` (L403–502), Sec. 3.3 `\label{sec:ProxSkip_TV_tomography}` (L578–670) |
| [`Errata.lean`](Papers/arxiv_2411_00688/Errata.lean) | 952 | Compiling counterexamples on genuine carriers for the five discrepancies (`\label{alg:FISTA}`, expected prox complexity, ProjGD $\gamma = 2/\|\mathbf{D}\|^2$) and Sec. 2.2 caption parameter verification | `arxiv_version.tex:210-211, 255, 283, 286, 314, 321, 399, 548-549` |
| [`../arxiv-2411.00688.lean`](Papers/arxiv_2411_00688/) | — | Umbrella module re-exporting all seven submodules | Full preprint |

## Source Correspondence

- **Section 1 (Eqs. (1)–(3), Algorithms 1–4, Eq. (4)–(5), `arxiv_version.tex:140–271`)**:
  `InverseProblem.lean`, `ProxSkip.lean`, `DiscreteTotalVariation.lean`, `TVDeblurringAndTomography.lean`.
- **Section 2.1 (Dual TV Denoising, Eqs. (6)–(7), `arxiv_version.tex:272–372`)**:
  `DiscreteTotalVariation.lean`, `DualROF.lean`, `Errata.lean`.
- **Section 2.2 (Dual Huber-ROF, Eq. (8), AProjGD, `arxiv_version.tex:373–400`)**:
  `DualROF.lean`, `InverseProblem.lean`, `Errata.lean`.
- **Section 3.1 (TV Deblurring, Inexact Inner Solver, `arxiv_version.tex:403–502`)**:
  `TVDeblurringAndTomography.lean`.
- **Section 3.2 (PDHG, PDHGSkip-1, PDHGSkip-2, Eq. (9), Algorithms 5–6, Implicit/Explicit $\ell^2$-TV, `arxiv_version.tex:505–577`)**:
  `PDHGSkip.lean`, `Errata.lean`.
- **Section 3.3 (Nonnegative TV Tomography, $\sigma\tau\|\mathcal{K}\|^2 \le 1$, Unified FBS/PDHG, `arxiv_version.tex:578–670`)**:
  `TVDeblurringAndTomography.lean`, `PDHGSkip.lean`.
