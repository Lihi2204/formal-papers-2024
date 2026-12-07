# Taming the Interacting Particle Langevin Algorithm: The Superlinear Case

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) of Tim Johnston, Nikolaos Makras, and Sotirios Sabanis, *Taming the Interacting
Particle Langevin Algorithm: The Superlinear case* (`arXiv:2403.19587`), placed entirely inside
namespace `Papers.arxiv_2403_19587`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified in Tim Johnston, Nikolaos
Makras, and Sotirios Sabanis, *Taming the Interacting Particle Langevin Algorithm: The Superlinear
case* (`arXiv:2403.19587`, `tIPLA_arxiv.tex`), together with
machine-checked Lean 4 counterexamples under all standing assumptions and the amended statements
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Statement Discrepancies with Lean Counterexamples

#### 1. Strong Convexity Failure in the Logistic Regression Example (`Remark 4` / `\eqref{regU}`)

* **Source location**: `tIPLA_arxiv.tex`, Section 4.1 (`\eqref{regU}`, ll. 397–400) and
  Section 5.1 (`\label{remark4}`, ll. 1440–1457).
* **Note**: In `Remark 4`, the negative log-posterior `\eqref{regU}`:
  $$U_y(\theta, x) = C_2 + \frac{1}{\sigma^4}\sum_{j=1}^{d} |x_j - \theta_j|^4 + \frac{1}{\sigma^2}\sum_{j=1}^{d} |x_j - \theta_j|^2 - \sum_{j=1}^{d^y}\bigl(y_j \ln s(u_j^\top x) + (1 - y_j)\ln s(-u_j^\top x)\bigr)$$
  is claimed to satisfy Assumption `A2` (`\mu`-strong convexity) with `\mu = 2/\sigma^2`. However,
  every prior term depends only on `x - \theta`, so the prior Hessian block `[[A, -A], [-A, A]]`
  has `(w, w)` in its kernel. Along diagonal rays `(x, x)` where `x = t e_0`, the logistic sigmoid
  contribution `s(u_j^\top x)(1 - s(u_j^\top x))` decays while `|\nabla U(x, x) - \nabla U(0, 0)|`
  remains bounded by `\sum_j |u_j|`, contradicting `\langle v, \nabla U(v) - \nabla U(0) \rangle \ge \mu |v|^2`
  for every `\mu > 0` whenever `d > 0`.
* **Lean counterexample**: `Papers.arxiv_2403_19587.not_hasStrongConvexGrad_logisticThinTailPot`
  (`Papers/arxiv_2403_19587/ExamplesLogistic.lean`), proving `¬ HasStrongConvexGrad μ (logisticThinTailPot C₂ σ u y)`
  for all `d > 0`, `C₂, σ, μ : ℝ`, `u`, and `y`.
* **Formalized statement**: `regularizedLogisticThinTailPot α C₂ σ u y` adds a thin-tailed or
  Gaussian parameter prior `(\alpha / 2)\|\theta\|^2` (`\alpha > 0`), restoring global strong
  convexity with sharp modulus `\mu = 2\alpha / (4 + \alpha\sigma^2)`
  (`hasStrongConvexGrad_regularizedLogisticThinTailPot`) while preserving `A1` (`\ell = 2`,
  `hasPolyLipGrad_regularizedLogisticThinTailPot`), yielding the end-to-end convergence guarantee
  `regularizedLogisticThinTailPot_tIPLAu_convergence` (`ModelApplications.lean`).

#### 2. Dimensional Scaling of the Stationary Variance Term (`Proposition 3`, `Proof 3`, `Theorem 1`)

* **Source location**: `tIPLA_arxiv.tex`, Section 3.2 (`Proposition 3`, `\hypertarget{Prop3}{}`,
  l. 255), Appendix A.2 (`\label{Proof3}`, ll. 1144–1156), and Section 3.4 (`Theorem 1`, l. 301). (Tracked as `Erratum 3` in module docstrings.)
* **Note**: In `Proof 3`, the continuous-time ODE for the rescaled `N^{-p}`-time-scaled
  IPS `\mathcal{Z}_t^{u,N}` around `z^*` (l. 1148) writes `d/dt E[|\mathcal{Z}_t^{u,N} - z^*|^2] \le -2\mu E[|\mathcal{Z}_t^{u,N} - z^*|^2] + 2(d^x N + d^\theta)/N^{p+1}`,
  omitting the `N^{-p}` time-scaling factor on the `-2\mu` drift term (compare l. 1130, which
  correctly has `-2\mu / N^p`). This produces the stationary second-moment denominator
  `\mu N^{p+1}` instead of `\mu N` (where `p = 2\ell + 1`), yielding `(d^x N + d^\theta)/(\mu N^{p+1})`
  in `Proposition 3` (l. 255) and `(d^x N + d^\theta)/(\mu N^{2(\ell+1)})` in `Theorem 1`
  (l. 301). Because `\pi^N_{z,*}` is the same stationary distribution as in the unscaled system,
  the true stationary variance around `z^*` scales as `(d^x N + d^\theta)/(\mu N)`.
* **Lean counterexamples**:
  * `Papers.arxiv_2403_19587.erratum3_prop3_unrepaired_false` (`Papers/arxiv_2403_19587/Ergodicity.lean`):
    on `d^\theta = d^x = 1`, `N = 2`, `z_0 = 0`, `t = 0`, with `erratum3QuarticPot` (`\ell = 2`,
    `p = 5`, `\mu = 1`, `L = 4`), `W_2(\mathcal{L}(\vartheta_0^{u,N}), \pi_\Theta^N) = \sqrt{1/2}`
    strictly exceeds the unamended `Proposition 3` bound `\sqrt{3/64}`.
  * `Papers.arxiv_2403_19587.erratum3_thm1_unrepaired_false` (`Papers/arxiv_2403_19587/MainTheorems.lean`):
    for `asymQuarticPot` (`L = 14`, `\ell = 2`, `\mu = 1`, where `z^* = 0` but marginal skewness
    shifts `\theta^* \neq 0`), taking `z_0 = 0`, large `N`, and small `\lambda > 0` makes the
    unamended `Theorem 1` right-hand side at `n = 0` strictly smaller than `\|\theta^*\| = \sqrt{E[\|\theta^* - \theta_0^{\lambda,u}\|^2]}`.
* **Formalized statement**: Both `prop3_uCont_ergodicity` (`Ergodicity.lean`) and
  `thm1_tIPLAu_global_error*` (`MainTheorems.lean`) use the true variance residual
  `\sqrt{(d^x N + d^\theta)/(\mu N)}`.

#### 3. Initial Condition `A4` vs Uniform-in-`N` Per-Particle Moments (`Lemma 5` & `Lemma 6`)

* **Source location**: `tIPLA_arxiv.tex`, Section 3 (`\hypertarget{Assum4}{}`, l. 217) and
  Appendix A.3 (`Lemma 5`, ll. 1222–1260; `Lemma 6`,
  l. 1272). (Tracked as `Erratum 5` in module docstrings.)
* **Note**: Standing assumption `A4` requires only `E[|z_0^N|^{4(\ell+1)}] < \infty` for the
  *rescaled* state `z_0^N = (\theta_0, N^{-1/2} x_0^1, \dots, N^{-1/2} x_0^N)`, whose norm
  satisfies `|z_0^N|^2 = N^{-1}\sum_{i=1}^N |V_0^i|^2`. In the proof of `Lemma 5` (l. 1259), the
  individual particle norm `|V_0^{i,\lambda,c}|^2` is treated as bounded uniformly in `N` by
  `|z_0|`-dependent constants. However, concentrating all mass on particle `i = 1` via
  `x_0^1 = \sqrt{N} e_1` and `x_0^j = 0` (`j > 1`), `\theta_0 = 0` satisfies `|z_0^N| = 1`
  (hence `A4` with bound `1` independent of `N`), while `E[|V_0^{1,\lambda,c}|^2] = N \to \infty`.
* **Lean counterexample**: `Papers.arxiv_2403_19587.erratum5_A4_insufficient_uniform_particle_l2`
  (`Papers/arxiv_2403_19587/CoordMoments.lean`), using the quadratic potential `(1/2)\|v\|^2`
  satisfying `A1`, `A2`, `A3-i` (`\mu = 1`), and `A4` with `E[\|z_0^N\|^{4(\ell+1)}] = 1` for
  all `N > 0`, giving a counterexample to any `(N, \Omega)`-uniform bound on `E[\|V_0^{1,\lambda,c}\|^2]` already
  at `n = 0`.
* **Formalized statement**: The formalization introduces `HasUniformParticleInitialMoment ℓ M₀ P z₀`
  (`Assumptions.lean`), requiring `\sup_i E[\|V_0^{i,N}\|^{4(\ell+1)}] \le M_0` uniformly in `N`
  (strengthening `A4`, which is automatically satisfied by exchangeable/i.i.d. particle
  initializations), proving `lemma5_tIPLAc_*`, `lemma6_tIPLAc_*`, `prop6_tIPLAc_*`,
  `thm2_tIPLAc_*`, and `cor2_tIPLAc_*`. Simultaneously, `a4_rescaled_cIter_sq_moment` and
  `a4_rescaled_cIter_coupledCoordDissip_sq_moment` (`CoordMoments.lean`) prove that the averaged
  rescaled bound `E[\|Z_n^{\lambda,c}\|^2] \le C(1 + d^\theta/N + d^x)` holds under `A4` alone.

#### 4. Quantifier Scope, `C_0` Power, Target Notation, and Dimensional Scaling (`Corollaries 1 & 2`)

* **Source location**: `tIPLA_arxiv.tex`, Section 3.4 (`Corollary 1`, ll. 322–326;
  `Corollary 2`, ll. 330–334). (Tracked as `Erratum 6` in module docstrings.)
* **Discrepancies**:
  1. Both corollaries write the target measure as `\pi_\beta` (ll. 324, 332), which is not defined
     in the paper; the intended target matching Theorems 1 and 2 is the Dirac mass `\delta_{\theta^*}`.
  2. The stepsize upper bounds print `\lambda \le \min\{\lambda_0, \epsilon^2/(9 C_0 (1 + \dots)^{2\ell+2})\}`
     with `C_0` instead of `C_0^2` (needed since `Theorem 1`/`Theorem 2` contain `\lambda^{1/2} C_0 (1+\dots)^{\ell+1}`).
  3. `Corollary 1` (l. 323) propagates Item 2's spurious `N^{p+1}` denominator into the
     logarithm argument (along with a factor `9` instead of `1/9` in the second term).
  4. Both corollaries quantify `\forall \lambda \le \min\{\lambda_0, \dots\}` ahead of an
     iteration lower bound `n \ge \dots` that depends only on `\epsilon` (evaluated at the stepsize
     equality `\lambda = \epsilon^2/(9 C_0^2 \dots)`). For any fixed `n_0`, choosing `\lambda > 0`
     sufficiently small leaves `(\theta_{n_0}^{\lambda,c})` near its initial value `\theta_0`,
     violating `W_2(\delta_{\theta^*}, \mathcal{L}(\theta_{n_0}^{\lambda,c})) \le \epsilon`.
  5. In `Corollary 1` (l. 325), the printed `(d^\theta, d^x)` complexity claim
     `N = \mathcal{O}(d^\theta)`, `\lambda = \mathcal{O}((d^x)^{-2(\ell+1)})`,
     `n = \mathcal{O}((d^\theta d^x)^{2\ell+1}\log((d^x)^{1/2}/(d^\theta)^{\ell+1/2}))` is false
     for three reasons: (a) whenever `(d^x)^{1/2} \le (d^\theta)^{\ell+1/2}` (e.g., `d^\theta = 2`,
     `d^x = 1`, `\ell = 2`), the logarithm is negative, forcing `n = 0`; (b) because
     `N^{2\ell+1} / (\mu\lambda)` scales as `(d^\theta)^{2\ell+1} (1 + d^x)^{2\ell+2}`, the
     printed `(d^\theta d^x)^{2\ell+1}` factor misses one power of `d^x` as `d^x \to \infty`, even
     after replacing the logarithm by `\log(2 + d^x)`; and (c) the prefactor `C_n` depends on
     initial moments `(R_0, M_0)` and requires `(1 + d^x)` regularization and `d^\theta > 0`.
  6. In `Corollary 2` (l. 333), the printed `(d^\theta, d^x)` complexity claim
     `N = \mathcal{O}(d^\theta)`, `\lambda = \mathcal{O}((d^x + d^\theta)^{-2(\ell+1)})`,
     `n = \mathcal{O}((d^x + d^\theta)^{2\ell+2}\log(d^x))` fails both because `\log(d^x) = 0` at
     `d^x = 1` (and is negative/undefined for `d^x = 0`), forcing `n = 0`, and because it omits
     dependence of the prefactor on the initial distance `R_0` (already at `d^\theta = 1`,
     `d^x = 2`, where `\log 2 > 0`).
* **Lean counterexamples**:
  * `Papers.arxiv_2403_19587.erratum6_cor2_arbitrary_small_lam_false`
    (`Papers/arxiv_2403_19587/CorollaryTwo.lean`): on `higherOrderToyPot 1` (`d^\theta = d^x = 1`,
    `N = 5 \ge 9/2`, `\mu = 2`, `\epsilon = 1`, deterministic `\theta_0 = 4`), for every
    `\lambda_{\max} > 0` and `n_0 \in \mathbb{N}`, some `\lambda \in (0, \lambda_{\max})` yields
    `W_2(\delta_{\theta^*}, \mathcal{L}(\theta_{n_0}^{\lambda,c})) > 1`.
  * `Papers.arxiv_2403_19587.erratum_cor1_dim_log_negative_false`
    (`Papers/arxiv_2403_19587/CorollaryOne.lean`): on `higherOrderToyPot (dθ := 2) (dx := 1) 1`
    with `\theta_0 = (1, 1)` and `\epsilon = 1/2`, `\log(1 / 2^{5/2}) < 0` forces `n = 0` and
    `W_2(\delta_{\theta^*}, \mathcal{L}(\theta_n^{\lambda,u})) = \sqrt{2} > 1/2`.
  * `Papers.arxiv_2403_19587.erratum_cor1_dim_missing_dx_false`
    (`Papers/arxiv_2403_19587/CorollaryOne.lean`): on `quadHalfPot 1 dx` (`\mu = L = 1`,
    `\ell = 2`, `\theta_0 = 4`, `\epsilon = 1`), any `(d^\theta, d^x)`-uniform `(C_\lambda, C_n)`
    with `n \le C_n (d^\theta d^x)^{2\ell+1}\log(2 + d^x)` violates `W_2 \le 1` for large `d^x`.
  * `Papers.arxiv_2403_19587.erratum6_cor2_dim_log_dx_false`
    (`Papers/arxiv_2403_19587/CorollaryTwo.lean`): on `higherOrderToyPot (dθ := 1) (dx := 1) 1`
    with `\theta_0 = 4` and `\epsilon = 1`, `\log 1 = 0` forces `n = 0` and `W_2 = 4 > 1`.
  * `Papers.arxiv_2403_19587.erratum6_cor2_dim_omitted_r0_false`
    (`Papers/arxiv_2403_19587/CorollaryTwo.lean`): on `quadHalfPot 1 2` (`d^\theta = 1`,
    `d^x = 2`, `N = 9`, `\epsilon = 1`), for any `C_n > 0`, choosing deterministic radius `R_0`
    above `2 (4/3)^{\lceil C_n 3^6 \log 2 \rceil}` satisfies all `tIPLAc` assumptions yet yields
    `W_2 > 1` for every `\lambda \in (0, 1/4)` and `n \le C_n (1 + 2)^6 \log 2`.
* **Formalized statement**: `CorollaryOne.lean` and `CorollaryTwo.lean` prove four complementary
  amended statements for each algorithm: (a) general `(\lambda, n)` complexity with explicit
  `(N^p / (\mu\lambda))` or `(1 / (\mu\lambda))` factor and `C_0^2`; (b) pinned-stepsize
  complexity at `\lambda = \min\{\lambda_0, \epsilon^2/(9 C_0^2 \dots)\}` (assuming `d^\theta > 0`
  and `N = \Theta(d^\theta / (\mu \epsilon^2))`); (c) full asymptotic `\mathcal{O}`-complexity in
  `\epsilon \in (0, 1/2]`; and (d) explicit `(d^\theta, d^x)`-uniform dimensional complexity
  (`cor1_tIPLAu_dimension_complexity`, `cor2_tIPLAc_coordDissip_dimension_complexity`, and
  `cor2_tIPLAc_coupledCoordDissip_dimension_complexity`) achieving `N = \Theta(d^\theta)`,
  `\lambda = \Theta((1 + d^x)^{-(2\ell+2)})` (resp. `\Theta((1 + d^\theta + d^x)^{-(2\ell+2)})`),
  and `n = \mathcal{O}((d^\theta)^{2\ell+1}(1 + d^x)^{2\ell+2}\log(2 + \sqrt{d^x}))` (resp.
  `\mathcal{O}((1 + d^\theta + d^x)^{2\ell+2}\log(2 + \sqrt{d^x}))`), uniformly across all
  `d^\theta > 0`, `d^x \ge 0` under bounded `tIplaDissipConst \le b_0` and initial moment `M_0`.

---

### Proof-Scope Extensions and Display-Typography Notes

The following two discrepancies noted in the module docstrings do not affect the stated
conclusions of `Lemma 3`, `Lemma 6`, or `Remark 6`, and are documented here for traceability with
the docstring cross-references (`Erratum 2` and `Erratum 4`):

* **Moment exponent range in `Proof 5` and `Proof 6` (tracked as `Erratum 4`)**:
  `Lemma 3` (`\label{lemma2}`, l. 932) and `Lemma 6` (`\label{lemma6}`, l. 1272) state `2q`-th
  moment bounds only for `q \in [2, 2\ell + 1) \cap \mathbb{N}`, whereas `Proof 5` (l. 1186) and
  `Proof 6` (l. 1414) invoke `2q = 4(\ell + 1)`, i.e., `q = 2(\ell + 1) > 2\ell + 1` (which is
  also non-integral whenever `2\ell \notin \mathbb{N}`). Because `A4` already assumes finite
  `4(\ell + 1)`-th initial moments, `UniformMoments.lean` (`lemma3_tIPLAu_rpow_moment`) and
  `CoordMoments.lean` (`lemma6_tIPLAc_*_rpow_moment`) prove the bounds for all real
  `1 \le q \le 2(\ell + 1)`.
* **Display typo in `Remark 6` (tracked as `Erratum 2`)**:
  In `tIPLA_arxiv.tex`, Section 5.2 (`\label{remark6}`, l. 1506), the partial derivative
  `\partial^2 U / \partial x_i \partial x_j` prints `+ 8 x_i \theta_j` (and l. 1508 similarly prints
  `+ 8 x_i \theta_j` inside `\partial^2 U / \partial \theta_i \partial \theta_j`) where
  `+ 8 x_i x_j` (respectively `+ 8 \theta_i \theta_j`) is intended. The matrix decomposition
  immediately following (ll. 1512–1533) uses the correct diagonal blocks, and the `2`-strong
  convexity claim of `Remark 6` holds unconditionally (`hasStrongConvexGrad_higherOrderToyPot`).

## Source & Attribution

- **Title**: *Taming the Interacting Particle Langevin Algorithm: The Superlinear case*
- **Author(s)**: Tim Johnston, Nikolaos Makras, Sotirios Sabanis
- **Copyright**: Copyright © 2025 Tim Johnston, Nikolaos Makras, Sotirios Sabanis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19587 (`arXiv:2403.19587v4`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Coverage**: All compiled mathematical definitions, algorithms (`tIPLAu`, `tIPLAc`), standing
  assumptions (`A1`, `A2`, `A3-i`, `A3-ii`, `A4`), remarks (`Remarks 1–7`), properties
  (`Properties 1–3`), lemmas (`Lemmas 1–6` and the `tIPLAu` increment lemma), propositions
  (`Propositions 1–6`), main theorems (`Theorems 1–2`), complexity corollaries (`Corollaries 1–2`),
  and model examples (`Sections 4–5`) from `tIPLA_arxiv.tex` (up to
  `\end{document}` at line 1568) are formalized faithfully, including amended formulations and
  machine-checked counterexamples for the statement discrepancies documented in
  `## Formalization Notes`.
* **Empirical simulations**: The synthetic Monte Carlo plots and runtime figures in Section 4
  (`Figs. 1–7`, ll. 400–696) are empirical simulations rather than theorem statements; the exact
  mathematical models and end-to-end convergence guarantees behind all three examples are
  formalized in [`ExamplesLogistic.lean`](Papers/arxiv_2403_19587/ExamplesLogistic.lean), [`ExamplesToy.lean`](Papers/arxiv_2403_19587/ExamplesToy.lean),
  and [`ModelApplications.lean`](Papers/arxiv_2403_19587/ModelApplications.lean).

## Module Map (25 Leaf Modules + Umbrella)

| Module | Mathematical Role |
|:--- |:--- |
| [`../arxiv-2403.19587.lean`](Papers/arxiv_2403_19587/) | Root umbrella importing all 25 leaf modules |
| [`Spaces.lean`](Papers/arxiv_2403_19587/Spaces.lean) | Pair/particle spaces, rescaling maps, block gradients, `Fin D` isometries |
| [`MarginalLikelihood.lean`](Papers/arxiv_2403_19587/MarginalLikelihood.lean) | Marginal likelihood `k(θ)`, Prékopa–Leindler log-concavity, `θ*` and `z*`, `tIplaPhi` |
| [`Assumptions.lean`](Papers/arxiv_2403_19587/Assumptions.lean) | Standing assumptions `A1–A4`, `HasUniformParticleInitialMoment`, `Remarks 1–2`, witnesses |
| [`ExamplesLogistic.lean`](Papers/arxiv_2403_19587/ExamplesLogistic.lean) | Sec. 4.1/5.1 Bayesian logistic regression (`Remarks 3–4`), `A2` disproof & regularization |
| [`ExamplesToy.lean`](Papers/arxiv_2403_19587/ExamplesToy.lean) | Sec. 4.2–4.3/5.2–5.3 higher-order (`Remarks 5–6`) & mixed-term (`Remark 7`) models |
| [`Taming.lean`](Papers/arxiv_2403_19587/Taming.lean) | Maps `h_{λ,u}`, `h_{λ,c}`, `Properties 1–3`, `A2`-only non-dissipativity counterexample |
| [`Algorithms.lean`](Papers/arxiv_2403_19587/Algorithms.lean) | Scaled Brownian increments, `tIPLAu`, `tIPLAc`, rescaled iterates, continuous interpolations |
| [`MonotoneSDE.lean`](Papers/arxiv_2403_19587/MonotoneSDE.lean) | Radial ball truncation, `SolvesAdditiveSDE`, contraction & pathwise uniqueness |
| [`MonotoneSDEDiscrete.lean`](Papers/arxiv_2403_19587/MonotoneSDEDiscrete.lean) | Discrete randomized Euler scheme & measurability for additive-noise flows |
| [`MonotoneSDEExit.lean`](Papers/arxiv_2403_19587/MonotoneSDEExit.lean) | Discrete Kolmogorov maximal inequality & `R`-uniform Euler exit-probability bounds |
| [`MonotoneSDEExistence.lean`](Papers/arxiv_2403_19587/MonotoneSDEExistence.lean) | Global strong existence & sharp `L²` moment bounds via radial truncation and Fatou |
| [`ContinuousIPS.lean`](Papers/arxiv_2403_19587/ContinuousIPS.lean) | Well-posedness, time-changes, contractions & `Lemma 1` for continuous IPS SDEs |
| [`GibbsConcentration.lean`](Papers/arxiv_2403_19587/GibbsConcentration.lean) | Canonical Gibbs measures `π_*^N`, `π_{z,*}^N`, `π_Θ^N`, and `Proposition 2` |
| [`InvariantMeasure.lean`](Papers/arxiv_2403_19587/InvariantMeasure.lean) | Gibbs stationarity and uniqueness via Kolmogorov PDE & smooth mollification |
| [`Ergodicity.lean`](Papers/arxiv_2403_19587/Ergodicity.lean) | `Propositions 1, 3, 4` and `erratum3_prop3_unrepaired_false` counterexample |
| [`UniformMoments.lean`](Papers/arxiv_2403_19587/UniformMoments.lean) | `Lemmas 2–4` (`tIPLAu` `L²`, real-exponent `L^{2q}` up to `4(ℓ+1)`, `L⁴` increments) |
| [`UniformDiscretization.lean`](Papers/arxiv_2403_19587/UniformDiscretization.lean) | `Proposition 5` (`tIPLAu` `L²` and `W₂` discretization error bounds) |
| [`CoordDrift.lean`](Papers/arxiv_2403_19587/CoordDrift.lean) | Coordinate-wise & coupled drift bounds for `tIPLAc` under `A3-i` and `A3-ii` |
| [`CoordMoments.lean`](Papers/arxiv_2403_19587/CoordMoments.lean) | `Lemmas 5–6`, `erratum5_A4_insufficient_uniform_particle_l2`, `A4`-only & real-`q` bounds |
| [`CoordIncrements.lean`](Papers/arxiv_2403_19587/CoordIncrements.lean) | `L⁴` increment and `4ℓ` interpolated moment bounds for `tIPLAc` |
| [`CoordDiscretization.lean`](Papers/arxiv_2403_19587/CoordDiscretization.lean) | `Proposition 6` (`tIPLAc` `L²` and `W₂` discretization error under `A3-i` and `A3-ii`) |
| [`MainTheorems.lean`](Papers/arxiv_2403_19587/MainTheorems.lean) | `\eqref{eq:31}`, `Theorems 1–2`, and `erratum3_thm1_unrepaired_false` counterexample |
| [`CorollaryOne.lean`](Papers/arxiv_2403_19587/CorollaryOne.lean) | `Corollary 1` (`tIPLAu` general, pinned-stepsize, asymptotic & dimensional complexity + counterexamples) |
| [`CorollaryTwo.lean`](Papers/arxiv_2403_19587/CorollaryTwo.lean) | `Corollary 2` (`tIPLAc` complexity under `A3-i`/`A3-ii`) and `erratum6` counterexamples |
| [`ModelApplications.lean`](Papers/arxiv_2403_19587/ModelApplications.lean) | End-to-end convergence theorems & joint Brownian witness on all Section 4 potentials |

## Statement-to-Declaration Correspondence

All declarations live in `namespace Papers.arxiv_2403_19587`.

| Compiled Source Item (`tIPLA_arxiv.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Marginal likelihood `k(θ)` & optimizers `θ*, z*` (ll. 130, 248) | `marginalLikelihood`, `marginalMaximizer`, `jointMinimizer`, `rescaledJointMinimizer` |
| Continuous IPS `\eqref{eq:00}–\eqref{eq:03}` (ll. 131–143, 241) | `tIplaCContDrift`, `tIplaUContDrift`, `exists_solvesCContIPS`, `exists_solvesUContIPS` |
| Rescaling `\eqref{eq:001}` & energy identity (l. 198) | `tIplaRescale`, `tIplaUnrescale`, `norm_sq_tIplaRescale_eq_mean_pair` |
| Taming functions `\eqref{eq:05}–\eqref{eq:06}` (ll. 156–160) | `tameUniformGrad`, `tameCoordGrad` |
| `Algorithm 1` (`\label{algo1}`, `tIPLAu`, ll. 162–183) | `tIplaUDrift`, `tIplaUIter`, `tIplaURescaleIter`, `tIplaUInterp` |
| `Algorithm 2` (`\label{algo2}`, `tIPLAc`, ll. 167–196) | `tIplaCDrift`, `tIplaCIter`, `tIplaCRescaleIter`, `tIplaCInterp` |
| Assumptions `A1`, `A2`, `A3-i`, `A3-ii`, `A4` (ll. 206–217) | `HasPolyLipGrad`, `HasStrongConvexGrad`, `HasCoordDissipativity`, `HasCoupledCoordDissipativity`, `HasFiniteInitialMoment`, `HasUniformParticleInitialMoment` |
| `Remark 1` (`\label{eqR1}`, l. 218) | `tIplaGrowthConst`, `norm_gradient_le_of_hasPolyLipGrad` |
| `Remark 2` (`\label{eqR2}`, l. 219) | `tIplaDissipConst`, `inner_gradient_ge_of_hasStrongConvexGrad` |
| `Property 1` (`\hypertarget{Property1}{}`, ll. 222–226) | `norm_tameUniformGrad_le`, `norm_tameCoordGrad_le` |
| `Property 2` (`\hypertarget{Property2}{}`, ll. 229–234) | `tameApproxConst`, `norm_tameUniformGrad_sub_gradient_le`, `norm_tameCoordGrad_sub_gradient_le` |
| `Property 3` (`\hypertarget{Property3}{}`, ll. 237–238) | `inner_tameUniformGrad_ge`, `inner_tameCoordGrad_ge_of_hasCoordDissipativity`, `inner_tameCoordGrad_ge_of_hasCoupledCoordDissipativity`, `not_inner_tameCoordGrad_ge_of_strongConvex_only` |
| `Proposition 1` (`\hypertarget{Prop1}{}`, ll. 243–246) | `tIplaInvariantMeasure`, `prop1_invariantMeasure_*`, `prop1_invariantMeasure_unique_*` |
| `Proposition 2` (`\hypertarget{Prop2}{}`, ll. 248–252) | `tIplaThetaMarginal`, `prop2_thetaMarginal_wasserstein`, `prop2_dirac_thetaMarginal_wasserstein` |
| `Proposition 3` (`\hypertarget{Prop3}{}`, ll. 254–258, 1120–1158) | `prop3_uCont_ergodicity`, `prop3_uCont_ergodicity_unrescaled`, `erratum3_prop3_unrepaired_false` |
| `Proposition 4` (`\hypertarget{Prop7}{}`, ll. 259–263) | `prop4_cCont_ergodicity`, `prop4_cCont_ergodicity_unrescaled` |
| Time-changed SDEs `\eqref{eq:004}–\eqref{eq:005}, \eqref{eq:008}–\eqref{eq:009}` | `solvesAdditiveSDE_timeChange_uContRescale`, `solvesAdditiveSDE_timeChange_cContRescale` |
| `Proposition 5` (`\label{Proposition5}`, ll. 276–281, 1159–1215) | `prop5_tIPLAu_discretization*`, `tIplaUDiscretizationConst` |
| `Proposition 6` (`\label{Proposition6}`, ll. 292–297, 1380–1424) | `prop6_tIPLAc_coordDissip_discretization*`, `prop6_tIPLAc_coupledCoordDissip_discretization*` |
| Error decomposition `\eqref{eq:31}` (ll. 307–309) | `w2_global_error_decomposition`, `w2_global_error_decomposition_real` |
| `Theorem 1` (`\label{theorem:1}`, ll. 299–311) | `thm1_tIPLAu_global_error*`, `erratum3_thm1_unrepaired_false` |
| `Theorem 2` (`\label{theorem:2}`, ll. 312–320) | `thm2_tIPLAc_coordDissip_global_error*`, `thm2_tIPLAc_coupledCoordDissip_global_error*` |
| `Corollary 1` (`tIPLAu` complexity, ll. 322–326) | `cor1_tIPLAu_general_complexity`, `cor1_tIPLAu_pinned_step_complexity`, `cor1_tIPLAu_asymptotic_complexity`, `cor1_tIPLAu_dimension_complexity`, `erratum_cor1_dim_log_negative_false`, `erratum_cor1_dim_missing_dx_false` |
| `Corollary 2` (`tIPLAc` complexity, ll. 330–334) | `cor2_tIPLAc_coordDissip_*`, `cor2_tIPLAc_coupledCoordDissip_*`, `erratum6_cor2_arbitrary_small_lam_false`, `erratum6_cor2_dim_log_dx_false`, `erratum6_cor2_dim_omitted_r0_false` |
| `Lemma 1` (`\label{lemma0}`, ll. 862–886) | `lemma1_cContRescale_l2_bound`, `lemma1_uContRescale_l2_bound` |
| `Lemma 2` (`\label{lemma1}`, ll. 893–931) | `lemma2_tIPLAu_sq_moment_add`, `lemma2_tIPLAu_sq_moment` |
| `Lemma 3` (`\label{lemma2}`, ll. 932–1068) | `lemma3_tIPLAu_rpow_moment`, `lemma3_tIPLAu_four_add_moment`, `lemma3_tIPLAu_four_ell_moment` |
| `Lemma 4` (unlabeled increment bound, ll. 1069–1119) | `lemma4_tIPLAu_increment_l4` |
| `Lemma 5` (`\label{lemma4}`, ll. 1222–1271) | `lemma5_tIPLAc_*_sq_moment`, `a4_rescaled_cIter_*_sq_moment`, `erratum5_A4_insufficient_uniform_particle_l2` |
| `Lemma 6` (`\label{lemma6}`, ll. 1272–1379) | `lemma6_tIPLAc_*_rpow_moment`, `lemma6_tIPLAc_*_four_add_moment`, `lemma6_tIPLAc_*_increment_l4` |
| Sec. 4.1 & `Remarks 3–4` (`\eqref{regU}`, ll. 393–400, 1427–1457) | `logisticThinTailPot`, `not_hasStrongConvexGrad_logisticThinTailPot`, `regularizedLogisticThinTailPot`, `hasStrongConvexGrad_regularizedLogisticThinTailPot`, `regularizedLogisticThinTailPot_tIPLAu_convergence` |
| Sec. 4.2 & `Remarks 5–6` (`\eqref{toyU}`, ll. 488–509, 1459–1542) | `higherOrderToyPot`, `hasPolyLipGrad_higherOrderToyPot`, `hasStrongConvexGrad_higherOrderToyPot`, `hasCoordDissipativity_*_higherOrderToyPot`, `higherOrderToyPot_tIPLAu_and_tIPLAc_convergence` |
| Sec. 4.3 & `Remark 7` (ll. 630–693, 1544–1567) | `mixedTermToyPot`, `hasPolyLipGrad_mixedTermToyPot`, `hasStrongConvexGrad_mixedTermToyPot`, `not_hasCoordDissipativity_mixedTermToyPot`, `hasCoupledCoordDissipativity_*mixedTermToyPot`, `mixedTermToyPot_tIPLAc_convergence` |
| Joint Brownian & model witness | `model_examples_end_to_end_witness` |
