# Formalization of `arxiv-2409.05598`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *When resampling/reweighting improves
feature learning in imbalanced classification?: A toy-model study* by Tomoyuki Obuchi and
Toshiyuki Tanaka (Transactions on Machine Learning Research, 2025; `arXiv:2409.05598v2`).

All declarations live in `namespace Papers.arxiv_2409_05598` and are proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *When resampling/reweighting improves feature learning in imbalanced classification?: A
  toy-model study*
- **Author(s) / Attribution Parties**: Tomoyuki Obuchi, Toshiyuki Tanaka
- **Copyright**: Copyright © 2025 Tomoyuki Obuchi, Toshiyuki Tanaka (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2409.05598> (`arXiv:2409.05598v2`); Transactions on Machine
  Learning Research (2025), <https://openreview.net/forum?id=spqbyeGyLR>
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties (CC BY 4.0 §5)**: The Licensed Material is offered as-is and
  as-available without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: Adapted (AI-generated Lean 4 formalization and
  documentation) from the `arXiv:2409.05598v2` LaTeX preprint. Mathematical definitions, theorems,
  and proofs were translated into Lean 4, with repairs to minor printed discrepancies documented in
  [Formalization Notes](#formalization-notes).
- **Non-Endorsement**: No endorsement by the original authors is implied.

## Module Map

- [`Defs.lean`](Papers/arxiv_2409_05598/Defs.lean) — Gaussian-cluster classification model (GCCM), classifiers
  (`perceptronClassifier`, `logisticClassifier`), symmetric losses, unnormalized Dirac-shell
  spherical trace measure (`sphereShellVolume`, `sphereTrace`), Boltzmann/partition/free-energy
  functionals, replica-symmetric (RS) functionals, and Equations of State (Eqs. (1)–(36)).
- [`BayesianAndFiniteN.lean`](Papers/arxiv_2409_05598/BayesianAndFiniteN.lean) — Bayes-optimal classifier, joint and
  marginal Bayesian posterior independence under independent priors `π ⊗ ν` (§2.2, Eq. (9) and
  line 333), finite-`n` replicated Gaussian reduction (§3.2), Appendix A Gaussian volume
  calculation, `n → 0` analytic-continuation limit, and `Λ*` gauge shift (Eqs. (54)–(56)), and
  Appendix B Hubbard–Stratonovich / Gaussian-channel posterior moments and zero-temperature scaling
  (Eqs. (57)–(65), including line 1485 counterexample and repair).
- [`ZeroTempAndEOS.lean`](Papers/arxiv_2409_05598/ZeroTempAndEOS.lean) — Rigorous `β → ∞` limit of the finite-size free
  energy on the sphere (§2.3, with exact Dirac-shell mass `sphereShellVolume`), RS zero-temperature
  scaling limit and saddle-point stationarity deriving the Equations of State (Eqs. (28)–(35)),
  disproof of literal printed Eq. (34e), and the `γ → ∞` limit of the smoothed zero-one loss
  (Eq. (36)).
- [`EqualVarianceSymmetry.lean`](Papers/arxiv_2409_05598/EqualVarianceSymmetry.lean) — Equal-variance implicit-function
  and derivative system (§3.4 & Appendix C, Eqs. (37) and (66)–(82)), vanishing derivative
  `dm / ds_+ |_{s_+=1/2} = 0`, disproofs of five typographical slips in Appendix C intermediates,
  and a concrete quadratic-loss non-vacuity branch (`quadratic_witness_exists`).
- [`MulticlassModel.lean`](Papers/arxiv_2409_05598/MulticlassModel.lean) — Simplified 1D multiclass feature-learning model
  (§3.6, Eqs. (39)–(48)): matrix symmetry (`IsSymm`) and covariance decomposition of `A`, exact
  expectation and MSE for diagonal and off-diagonal entries of `\hat{Σ}` and cross-covariance `R`,
  vanishing MSE as `∑ μ, s_μ^2 → 0`, `L²` integrability, and sharp `M ≥ 4` uniform-weight
  minimization theorem with explicit `M = 2, 3` counterexamples.
- [`MulticlassOverlap.lean`](Papers/arxiv_2409_05598/MulticlassOverlap.lean) — Spectral characterization of spherical loss
  minimizers as eigenvectors of the largest eigenvalue of `A` (line 1151, including measurable
  `canonicalMulticlassEstimator`), idealized rank-1 signal matrix, Eq. (47) Frobenius stability
  bound for `1 - m^2`, and end-to-end stochastic convergence (`E[‖A_M(ξ) - M_0‖_F^2] → 0`,
  `E[m^2] → 1`, and `P[ε ≤ 1 - m^2] → 0` for `K`-valued labels as `∑ μ, s_μ^2 → 0`, with
  concrete non-vacuity witness `multiclass_overlap_convergence_witness`).
- [Formalization Notes](#formalization-notes) — Eight repairable printed discrepancies across four sections between
  literal printed formulas in `arXiv:2409.05598v2` and the proved mathematical repairs.

## Formalization Scope

- Every mathematical derivation in Sections 2, 3, and Appendices A–C of `arXiv:2409.05598v2` is
  formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with literal
  printed discrepancies in Eq. (34e), Appendix B (line 1485), Appendix C intermediates (Eqs. (69c),
  (69d), (74), (76f), (76h)), and §3.6 (Eq. (48) `M ≥ 4` threshold) documented and repaired in
  [Formalization Notes](#formalization-notes).
- The spherical trace measure `sphereTrace N` implements the unnormalized Dirac-shell coarea
  measure $\mathrm{Tr}_{\bm{w}} = \int d\bm{w}\,\delta(N - \|\bm{w}\|^2)$ (Eqs. (11)–(12))
  of total mass `sphereShellVolume N` $= \pi^{N/2} N^{N/2 - 1} / \Gamma(N/2)$, preserving both
  the finite-$\beta$ partition function $Z$ and free energy $\phi = -(\beta N)^{-1}\log Z$
  (matching the $+\frac{1}{2}\log(2\pi)$ entropy term of `rsFreeEnergyFunctional`) as well as
  the Boltzmann distribution and $\beta \to \infty$ limit.
- As noted by the authors in Section 2.3 (lines 372–380), Section 3.2 (lines 603–669), and Appendix A
  (lines 1411–1449), the passage from the finite-`N`, integer-`n` replicated free energy to the
  `N → ∞`, `n → 0` replica-symmetric saddle-point expression uses the non-rigorous physics replica
  ansatz (order exchange of `N → ∞` and `n → 0` analytic continuation, plus RS saddle-point
  dominance). Accordingly, this formalization establishes the finite-`N`/`n` identities, the
  analytic continuation `n → 0` of the Gaussian log-moment (Eq. (55)), the `β → ∞` limits
  (finite-`N` free energy and RS functional), and all subsequent deterministic/probabilistic
  theorems without introducing any replica-ansatz axiom.
- All 14 figure blocks (52 `.eps` plots) in Sections 3.3 and 4 of the source paper (`./figs/*.eps`)
  are numerical order-parameter curve plots and Monte Carlo simulation plots (`N = 400`, 100
  realizations) and do not enter any mathematical definition or theorem statement.

## Formalization Notes

Source: Tomoyuki Obuchi and Toshiyuki Tanaka, *When resampling/reweighting improves feature learning in imbalanced classification?: A toy-model study*, `arXiv:2409.05598v2` (TMLR 2025), `paper_ver1_submitarXiv_finalver_20250423.tex`.

All items below are minor repairable discrepancies where intermediate or auxiliary printed expressions in `arXiv:2409.05598v2` fail as written, while the repaired derivations recover the paper's main symmetry and asymptotic conclusions. Each item is accompanied in Lean 4 by both a formal counterexample to the literal printed form and a formal proof of the repaired statement.

### 1. Eq. (34e) (`paper_ver1_submitarXiv_finalver_20250423.tex:757–764`)

- **Printed formula**:
  $$\tilde{\chi} = \alpha \sum_{y=\pm 1} r_y \sigma_y^2 \int Dz\, v_y^2.$$
- **Discrepancy**: Differentiating the zero-temperature replica-symmetric functional $u_{\mathrm{RS}}$ (Eq. (30), `rsZeroTempFunctional`) with respect to $\chi$ gives $\partial_\chi u_{\mathrm{RS}} = \frac{\tilde{\chi}}{2} - \frac{\alpha}{2\chi}\sum_{y=\pm 1} r_y \int Dz\, v_y^2 = 0$, so the $\sigma_y^2$ factor inside the sum should be $\chi^{-1}$:
  $$\tilde{\chi} = \frac{\alpha}{\chi} \sum_{y=\pm 1} r_y \int Dz\, v_y^2 = \alpha \sum_{y=\pm 1} r_y \sigma_y^2 s_y^2 \int Dz\, g(h_y)^2.$$
- **Formal verification** (`Papers/arxiv_2409_05598/Defs.lean`, `Papers/arxiv_2409_05598/ZeroTempAndEOS.lean`):
  - Repaired EOS field, stationarity derivation & derivative-squared form: `Papers.arxiv_2409_05598.IsEOSSolution.chitilde_eq`, `Papers.arxiv_2409_05598.hasDerivAt_rsZeroTempFunctional_chi`, `Papers.arxiv_2409_05598.eos_of_zeroTemp_stationary`, `Papers.arxiv_2409_05598.chitilde_eq_deriv_form_of_eos`.
  - Literal printed form (`Papers.arxiv_2409_05598.IsPrintedEq34e`) refutations: closed-form quadratic-loss counterexample `Papers.arxiv_2409_05598.printed_eq34e_disproof`, general EOS refutation `Papers.arxiv_2409_05598.not_isPrintedEq34e_of_isEOSSolution`, and logistic cross-entropy refutation `Papers.arxiv_2409_05598.not_isPrintedEq34e_logistic_of_isEOSSolution`.

### 2. Appendix B Intermediate Gaussian Exponent (`paper_ver1_submitarXiv_finalver_20250423.tex:1482–1488`)

- **Printed formula**: The unnumbered intermediate integral on lines 1482–1488 writes `+\hat{m}\bm{w}_0^\top \bm{z}` in the exponent.
- **Discrepancy**: Substituting $c = 1/\hat{q}$ and $\bm{a} = [(\hat{m}/\sqrt{\hat{q}})\bm{w}_0 + \sqrt{\hat{q}}\sum_{a=1}^n \bm{w}_a]/\sqrt{c}$ into $c\,\bm{a}^\top\bm{z}$ yields `+(\hat{m}/\hat{q})\bm{w}_0^\top\bm{z}` (which is what actually completes the square to $-\frac{1}{2\hat{q}}\|\bm{z}-\hat{m}\bm{w}_0\|^2$ in Eq. (59) on lines 1490–1495).
- **Formal verification** (`Papers/arxiv_2409_05598/BayesianAndFiniteN.lean`):
  - Literal line-1485 counterexample (`N = 1`, `n = 1`, `w_0 = ![1]`, `w = fun _ ↦ w_0`, `Qhat = 1`, `qhat = 2`, `mhat = 1`): `Papers.arxiv_2409_05598.appendixB_line1485_printed_counterexample`.
  - Repaired intermediate and factorized identities: `Papers.arxiv_2409_05598.replicaExponent_eq_repaired_intermediate`, `Papers.arxiv_2409_05598.replicaExponent_eq_gaussianChannelIntegral`.

### 3. Appendix C Intermediate Derivative-System Formulas (`paper_ver1_submitarXiv_finalver_20250423.tex:1615–1688`)

Five typographical slips occur in the intermediate definitions and equations leading from the EOS differentiation to Eqs. (77)–(82), while Eqs. (70)–(73), Eqs. (77)–(82), and the symmetry conclusion `dm / ds_+ |_{s_+=1/2} = 0` (Eq. (37)) hold as intended:

1. **Eq. (69c) (`line 1615`)**: Printed $D_y \coloneqq 1 - \sigma \chi s_y g'_y$ misses a square on $\sigma$; repaired $D_y \coloneqq 1 - \sigma^2 \chi s_y g'_y$ (consistent with lines 1644 and 1648–1657). Disproof: `Papers.arxiv_2409_05598.printed_D_eq_counterexample`.
2. **Eq. (69d) (`lines 1617–1624`)**: The second entry $c_2$ is missing the prefactor $2\sigma^2$ present in the symmetric form Eq. (76d) (`line 1678`). Repaired $c_2 = 2\sigma^2\alpha \sum_{y=\pm 1} y r_y s_y \int Dz\, g_y^2 / D_y$. Disproof: `Papers.arxiv_2409_05598.printed_c2_counterexample`.
3. **Eq. (74) (`lines 1660–1662`)**: Printed $\dot{\bm{\Omega}} = \tilde{T} T \bm{c} + \tilde{T} T \dot{\bm{\Omega}}$ erroneously repeats $T$ in the inhomogeneous vector $\bm{b}$; substituting $\dot{\tilde{\bm{\Omega}}} = \bm{c} + T\dot{\bm{\Omega}}$ into $\dot{\bm{\Omega}} = \tilde{T}\dot{\tilde{\bm{\Omega}}}$ gives $\bm{b} = \tilde{T}\bm{c}$ (matching Eqs. (77)–(78) on lines 1692 and 1700). Disproof: `Papers.arxiv_2409_05598.printed_b_eq_counterexample`.
4. **Eqs. (76f) and (76h) (`lines 1682, 1686`)**: In the symmetric-point simplifications of $T_{12}$ and $T_{22}$, the integrands print $g'$ and $(g')^2$ instead of $g$ and $g^2$ and drop the factors $s$ and $s^2$ (cf. lines 1650, 1654–1657). Repaired $T_{12} \to \frac{\alpha s}{\chi}(-\int Dz\, g + \int Dz\, g/D)$ and $T_{22} \to \frac{2\sigma^2\alpha s^2}{\chi}(-\int Dz\, g^2 + \int Dz\, g^2/D)$. Disproofs: `Papers.arxiv_2409_05598.printed_T12_sym_counterexample`, `Papers.arxiv_2409_05598.printed_T22_sym_counterexample`.

### 4. Section 3.6 Eq. (48) Uniform-Weight Minimization Threshold (`paper_ver1_submitarXiv_finalver_20250423.tex:1188–1198`)

- **Printed claim**: Minimizing $\mathbb{E}_{\bm{\xi}}[(\hat{\Sigma}_{ii} - \sigma^2)^2] = \sigma^4 \big[ 3(\sum_{\mu=1}^M s_\mu^2)^2 - 4\sum_{\mu=1}^M s_\mu^3 + 2\sum_{\mu=1}^M s_\mu^2 \big]$ subject to $\sum_{\mu=1}^M s_\mu = 1$ yields the uniform weights $s_\mu = 1/M$.
- **Discrepancy and sharp repair**: While uniform weights $s_\mu = 1/M$ are stationary, global minimization on the probability simplex ($s_\mu \ge 0$, $\sum_{\mu=1}^M s_\mu = 1$) **fails** for $M = 2$ and $M = 3$, and holds globally (with $s_\mu = 1/M$ as the unique minimizer on the full affine hyperplane $\sum_{\mu=1}^M s_\mu = 1$, without needing $s_\mu \ge 0$) if and only if $M \ge 4$:
  - $M = 2$: $s = (3/4, 1/4)$ gives polynomial value $43/64 < 3/4$ (uniform).
  - $M = 3$: $s = (2/3, 1/6, 1/6)$ gives polynomial value $19/36 < 5/9$ (uniform).
  - $M \ge 4$: strictly and uniquely minimized at $s_\mu = 1/M$.
- **Formal verification** (`Papers/arxiv_2409_05598/MulticlassModel.lean`):
  - Counterexamples for $M = 2, 3$: `Papers.arxiv_2409_05598.mseWeightPoly_fin_two_witness`, `Papers.arxiv_2409_05598.uniformWeights_not_min_fin_two`, `Papers.arxiv_2409_05598.mseWeightPoly_fin_three_witness`, `Papers.arxiv_2409_05598.uniformWeights_not_min_fin_three`.
  - Sharp theorem for $M \ge 4$: `Papers.arxiv_2409_05598.uniformWeights_minimize_mseWeightPoly_of_four_le`.
