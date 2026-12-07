# Formalization of `arXiv:2410.11022v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Harley Wiltzer, Marc G. Bellemare, David Meger, Patrick Shafto, and Yash
Jhaveri, *Action Gaps and Advantages in Continuous-Time Distributional Reinforcement Learning*
(`arXiv:2410.11022v1`).

## Scope and Verification

* **Formalization scope**: All definitions, structural assumptions, lemmas, propositions, theorems,
  analytical benchmark dynamics/return laws/limits (Section 5.1), exploration kernels and loss
  objectives (Appendix C), and option-trading payoff/hyperparameter specifications (Appendix D /
  Table 1) from `arXiv:2410.11022` are formalized in `namespace Papers.arxiv_2410_11022`.
  Empirical reinforcement learning training runs and Monte Carlo plot renderings (Figures 2–6) are
  experimental rather than deductive claims and are not simulated in Lean; Section 5.1's exact
  Gaussian laws, small-`h` limits, and rescaled advantages are proved analytically.
* **Axiom hygiene**: Every declaration is proved cleanly with zero `sorry` under **standard Lean
  axioms** (`propext`, `Classical.choice`, `Quot.sound`) only.
* **Errata and non-vacuity**: Discrepancies identified during formalization (with both standard
  counterexamples and repaired theorems) are documented in [Formalization Notes](#formalization-notes). Joint
  non-vacuity of the main hypotheses is verified on a `2`-dimensional uniformly elliptic two-action
  MDP in `Papers.arxiv_2410_11022.dim2_theorems_nonvacuous` (`BellmanAsymptotics.lean`).

## Module Guide

* [../arxiv-2410.11022.lean](Papers/arxiv_2410_11022/) — root module exporting all 14 modules below.
* [Setting.lean](Papers/arxiv_2410_11022/Setting.lean) — Section 2 and Appendix A: `ContinuousTimeMDP`,
  `IsFiniteHorizonMDP`, `IsPolicy`, `persistentMod`, `IsActionItoRegular`, `IsAveragedItoRegular`,
  `HasBoundedCoefficients`, `IsUniformlyElliptic`, `HasTVLipschitzPolicy`,
  `isAveragedItoRegular_of_elliptic` (Proposition A.4), action-reward and Chapman–Kolmogorov
  counterexamples (Appendix A.3), `trajectoryReturn`, `returnDist`, `actionReturnDist`,
  `actionGap`, and `rescaledAdvantage`.
* [DistributionalSuperiority.lean](Papers/arxiv_2410_11022/DistributionalSuperiority.lean) — Sections 3.1 and 4 and
  Appendix B.3: `distActionGap`, `scalarActionGap`, `tvMetric`, TV unsuitability, `wassersteinDist`,
  `wpActionGap`, `scalarActionGap_le_wpActionGap` (Proposition 3.4), `coupledDiffReps`,
  `indepCDR`, `variance_indepCDR_self` (Example 4.2 / Lemma B.4), unique `W_p`-optimal self-coupling
  and `diff_# κ = δ_0` (Lemma B.5 / Theorem 4.3), `superiorityDist`, `rescaledSuperiorityDist`,
  `distortionRisk`, `cvarDistortion`, sharp/risk-neutral Theorem 4.8 + CVaR counterexample, and
  `advantageShiftedSuperiorityDist` / DSUP quantile operators (Section 4.2).
* [ItoSDESolution.lean](Papers/arxiv_2410_11022/ItoSDESolution.lean) — Section 2.1 and Appendix B.1: strong Itô SDE
  solutions `IsStrongItoSDESolution` via `PaperLib` multidimensional local Itô integrals,
  simultaneous pathwise SDE satisfaction, multidimensional BDG `L^p` inequality on raw filtrations
  (`lintegral_enorm_indepMultiIto_rpow_le`), canonical Wiener-space Brownian motion, and
  piecewise-constant / constant-coefficient strong SDE solutions.
* [GaussianReturnLaw.lean](Papers/arxiv_2410_11022/GaussianReturnLaw.lean) — Gaussian Wasserstein identities, quantile
  formulas, and Riemann-sum `MeasureTheory.charFun` Gaussian return-law machinery on canonical
  Wiener space.
* [ItoSDEMomentBounds.lean](Papers/arxiv_2410_11022/ItoSDEMomentBounds.lean) — Appendix B.1 (Lemma B.1):
  stopped linear-growth `2q`-moment Grönwall bounds (`actionGronwallConst`,
  `integral_norm_actionSDE_sub_init_rpow_le`, `integral_norm_policySDE_sub_init_rpow_le`) and
  Wiener-space counterexamples (`not_literal_four_pow_actionGronwall_dim5`,
  `not_literal_four_pow_actionGronwall_dim1`) to the literal `4^(2q - 1)` constant.
* [ItoSDEUniqueness.lean](Papers/arxiv_2410_11022/ItoSDEUniqueness.lean) — Appendix B.1: tail Itô localization, two-SDE
  `2q`-moment difference Grönwall inequality (`diffGronwallConst`), pathwise uniqueness, and
  `PosSemidef` coincidence (`ae_eq_on_Icc_persistentMod_of_posSemidef`).
* [ItoSDEPerturbation.lean](Papers/arxiv_2410_11022/ItoSDEPerturbation.lean) — Appendix B.1 (Lemmas B.2–B.3, Eq. `(B.5)`):
  Lemmas B.2 and B.3,
  Eq. `(B.5)`, unbounded-`h` counterexample `not_literal_longtimeGronwall_unbounded_h`, and `h ↓ 0`
  `L^p` state convergence `tendsto_integral_norm_persistentMod_sub_policy_rpow_zero`.
* [WitnessActionGap.lean](Papers/arxiv_2410_11022/WitnessActionGap.lean) — Sections 3.1 and 4.1 (Theorems 3.6 and 4.5):
  `brownianTwoActionMDP`, `alwaysZeroPolicy`, `a = 0`
  degeneracy (`wassersteinDist_brownianTwoActionMDP_zero_eq_zero`), and `h^{1/2}` / `h^{1/2 - q}`
  lower bounds (Theorems 3.6 and 4.5 across finite/infinite horizon and `q < 1/2, q = 1/2, q > 1/2`).
* [ErrataExamples.lean](Papers/arxiv_2410_11022/ErrataExamples.lean) — `deterministicDiscontinuousMDP` /
  `not_vanishing_wpActionGap_without_continuity` (Erratum 2), `ellipticTwoActionMDP` /
  `cvar_half_argmax_ellipticTwoActionMDP_ne` (Erratum 5), and `dim2EllipticMDP` /
  `dim2SoftmaxPolicy` / `dim2HalfPolicy` joint witness data.
* [SimulationsAndAlgorithms.lean](Papers/arxiv_2410_11022/SimulationsAndAlgorithms.lean) — Section 5.1 analytical benchmark
  (`sec51MDP`, exact Gaussian return/superiority laws, `q ∈ {0, 1, 1/2}` limits, and exact
  rescaled advantage `100 - 5 * h`), Appendix C exploration policies and quantile Huber / DSUP /
  DAU+DSUP losses, and Appendix D option-trading payoff and Table 1 hyperparameters
  (`OptionTradingHyperparams`).
* [ReturnMoments.lean](Papers/arxiv_2410_11022/ReturnMoments.lean) — return measurability, `MemLp` / `HasFiniteMoment` for
  bounded and Lipschitz finite/infinite-horizon returns, `discountMass`, and weighted Hölder
  inequality (`integral_mul_abs_rpow_le`).
* [ReturnCollapse.lean](Papers/arxiv_2410_11022/ReturnCollapse.lean) — Appendix B.1 Eq. `(B.1)` (`wassersteinDist_rpow_eq_sInf_randVar`),
  Eq. `(B.4)` (`integral_rpow_trajectoryReturn_sub_le`), Theorem 3.5 (`tendsto_wpActionGap_zero`,
  `tendsto_wpActionGap_inf_zero`), and bounded Proposition 3.4 corollaries.
* [SuperiorityAsymptotics.lean](Papers/arxiv_2410_11022/SuperiorityAsymptotics.lean) — Theorem 3.7 (`returnDecayConst`,
  `wpActionGap_actionReturnDist_le_mul_sqrt`), unconditional Theorem 4.6
  (`wpActionGap_rescaledSuperiorityDist_actionReturnDist_le_mul_rpow`,
  `tendsto_wpActionGap_rescaledSuperiorityDist_zero_of_lt_half`), and Remark B.6 second-moment
  bound, Prokhorov tightness (`isTightMeasureSet_rescaledSuperiorityDist_half`), and subsequential
  weak convergence (`exists_subseq_tendsto_rescaledSuperiorityDist_half`).
* [BellmanAsymptotics.lean](Papers/arxiv_2410_11022/BellmanAsymptotics.lean) — Section 4.2 pathwise Bellman split
  (`trajectoryReturn_split`), `o(h)` local remainder (`bellmanRemainder`,
  `tendsto_integral_rpow_bellmanRemainder_div_zero`, `isLittleO_integral_rpow_bellmanRemainder`),
  Lipschitz Proposition 3.4 (`scalarActionGap_le_wpActionGap_of_lipschitz`), and joint `n = 2`
  non-vacuity (`dim2_theorems_nonvacuous`).

## Source & Attribution

- **Title**: *Action Gaps and Advantages in Continuous-Time Distributional Reinforcement Learning*
- **Author(s)**: Harley Wiltzer, Marc G. Bellemare, David Meger, Patrick Shafto, Yash Jhaveri
- **Copyright**: Copyright © 2024 Harley Wiltzer, Marc G. Bellemare, David Meger, Patrick Shafto, Yash Jhaveri (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2410.11022> (`arXiv:2410.11022v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. Modifications include translating all mathematical definitions, theorem statements, and proofs into Lean 4, supplying repaired hypotheses/constants and formal counterexamples for source discrepancies documented in [Formalization Notes](#formalization-notes), and analytically formalizing the Section 5.1 benchmark and Appendices C–D specifications. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records verified mathematical discrepancies found during the Lean 4 formalization of
Harley Wiltzer, Marc G. Bellemare, David Meger, Patrick Shafto, and Yash Jhaveri, *Action Gaps and
Advantages in Continuous-Time Distributional Reinforcement Learning* (`arXiv:2410.11022v1`),
together with standard-Lean-axioms counterexample theorems and repaired statements in
`namespace Papers.arxiv_2410_11022`.

### 1. Action-SDE Grönwall Constant and Lemma B.2 Algebra (`sections/appendix/proofs.tex:28-55, 83`)

* **Source statement**: Lemma B.1 (`sections/appendix/proofs.tex:28-55`, `arXiv:2410.11022v1`)
  writes the explicit literal constant
  `C_q = 4^{2q - 1}` in the `2q`-moment Grönwall bound for strong Itô SDE solutions. In addition,
  the proof of Lemma B.2 (`sections/appendix/proofs.tex:83`) has a minor algebraic/index typo in the
  `t + h` exponent/constant step.
* **Discrepancy**: The literal `4^{2q - 1}` omits both the Euclidean state-space dimension factor
  `n` (arising from summing `L^2` coordinates in Itô diffusion bounds) and the
  Burkholder–Davis–Gundy `2q`-moment factor (which grows super-exponentially like `(2q - 1)!!` in
  `q`).
* **Formalized counterexamples (standard Lean axioms)**:
  * `Papers.arxiv_2410_11022.not_literal_four_pow_actionGronwall_dim5` (`n = 5`, `q = 1`,
    `s = 1 / 100` on canonical `5`-dimensional Wiener space).
  * `Papers.arxiv_2410_11022.not_literal_four_pow_actionGronwall_dim1` (`n = 1`, `q = 21`,
    `s = 1 / 100` on canonical `1`-dimensional Wiener space).
* **Repaired formulation**: `Papers.arxiv_2410_11022.actionGronwallConst` carries the explicit
  dimensional and BDG factor, yielding the verified bounds
  `Papers.arxiv_2410_11022.integral_norm_sub_init_rpow_le_of_linear_growth`,
  `Papers.arxiv_2410_11022.integral_norm_actionSDE_sub_init_rpow_le`, and
  `Papers.arxiv_2410_11022.integral_norm_policySDE_sub_init_rpow_le` (in
  `ItoSDEMomentBounds.lean`), and `Papers.arxiv_2410_11022.shorttimeGronwallConst` repairs the
  Lemma B.2 algebra in `Papers.arxiv_2410_11022.integral_norm_persistentMod_sub_policy_rpow_le_short`
  (`ItoSDEPerturbation.lean`).

### 2. Vanishing `W_p` Action Gap Requires State Continuity, Measure Convergence, and Safe `γ = 1` Normalization (`sections/distributional-action-gap.tex:51-54`, `sections/appendix/proofs.tex:120-179`)

* **Source statement**: Theorem 3.5 (`sections/distributional-action-gap.tex:51-54`,
  `arXiv:2410.11022v1`) asserts
  `lim_{h ↓ 0} W_p(ζ_h^π(t, x, a), η^π(t, x)) = 0` assuming only that `r` and `f` are bounded. In
  Appendix B.1 (`sections/appendix/proofs.tex:125-135`), the proof infers uncountable `P`-a.e.
  convergence from `L^p` convergence as `h ↓ 0`, and at `sections/appendix/proofs.tex:141` defines
  `C_{T, t, γ} := (γ^{T - t} - 1) / log γ`.
* **Discrepancy**:
  1. Boundedness of `r` and `f` without state-continuity does not imply vanishing Wasserstein
     distance or vanishing `W_p` action gaps.
  2. `L^p` convergence `E[‖X_h(s) - X(s)‖^p] → 0` over uncountably many `h ↓ 0` yields convergence
     in probability / measure rather than simultaneous `P`-a.e. convergence.
  3. `(γ^{T - t} - 1) / log γ` evaluates to `0 / 0` when `γ = 1` (the undiscounted finite-horizon
     case).
* **Formalized counterexample (standard Lean axioms)**:
  * `Papers.arxiv_2410_11022.not_vanishing_wpActionGap_without_continuity` on the bounded
    deterministic two-action MDP `Papers.arxiv_2410_11022.deterministicDiscontinuousMDP` (with
    discontinuous terminal reward `1_{(0, ∞)}(y_0)`), proving both
    `wassersteinDist p (detDiscActionReturnDist h 0 0 1) (detDiscReturnDist 0 0) = 1` and
    `wpActionGap p (detDiscActionReturnDist h) 0 0 = 1` for all `h ∈ (0, 2]` and `1 ≤ p`
    (`ErrataExamples.lean`).
* **Repaired formulation**: `Papers.arxiv_2410_11022.discountMass` defines
  `∫ s in t..T, γ ^ (s - t)` uniformly for all `γ > 0` (evaluating to `T - t` at `γ = 1` via
  `Papers.arxiv_2410_11022.discountMass_one`), and Theorem 3.5 is proved cleanly via convergence
  in measure on compact balls plus Heine–Cantor uniform continuity under boundedness and
  state-continuity of `r` and `f` in `Papers.arxiv_2410_11022.tendsto_wpActionGap_zero` (finite
  horizon) and `Papers.arxiv_2410_11022.tendsto_wpActionGap_inf_zero` (infinite horizon,
  `ReturnCollapse.lean`).

### 3. Long-Time Perturbation Bound (Lemma B.3) for Unbounded `h` (`sections/appendix/proofs.tex:93-118`)

* **Source statement**: Lemma B.3 (`sections/appendix/proofs.tex:93-101`, `arXiv:2410.11022v1`)
  bounds
  `E[‖X_{h, s}^{π, a} - X_s^π‖^{2q}]` for `s > t + h` by `C(T, q) h^q` with no `h`-dependent
  exponential factor and no upper bound on `h`.
* **Discrepancy**: Because the bound at `s = t + h` from Lemma B.2 carries an exponential factor
  `exp(C * (h^q + 1) * h^q)`, this factor cannot be absorbed into a constant independent of `h` when
  `T = ∞` and `h > 0` is unbounded.
* **Formalized counterexample (standard Lean axioms)**:
  * `Papers.arxiv_2410_11022.not_literal_longtimeGronwall_unbounded_h` exhibits a deterministic
    `1`-dimensional linear ODE (`db = y + e_0` vs `0`) where the left-hand side grows as
    `(e^h - 1)^2` while the literal right-hand side is quadratic in `h` (`ItoSDEPerturbation.lean`).
* **Repaired formulation**: Retained with the explicit `h`-exponential factor in
  `Papers.arxiv_2410_11022.longtimeGronwallConst` and
  `Papers.arxiv_2410_11022.integral_norm_persistentMod_sub_policy_rpow_le_long`, and proved
  literally with an `h`-independent constant `Papers.arxiv_2410_11022.longtimeGronwallUniformConst`
  whenever `h ≤ H` (including `h ∈ (0, 1]` used in Eq. `(B.5)`, Theorem 3.7, Theorem 4.6, and
  Remark B.6) in `Papers.arxiv_2410_11022.integral_norm_persistentMod_sub_policy_rpow_le_long_of_le`
  (`ItoSDEPerturbation.lean`).

### 4. Action `a = 0` Degeneracy in Witness Lower Bounds (Theorems 3.6 and 4.5, `sections/distributional-action-gap.tex:59-63`, `sections/distributional-superiority.tex:90-93`, `sections/appendix/proofs.tex:212-256, 340-357`)

* **Source statement**: Theorem 3.6 (`sections/distributional-action-gap.tex:59-63`,
  `arXiv:2410.11022v1`) states that there exist an MDP and policy for which
  `W_p(ζ_h^π(t, x, a), η^π(t, x)) ≳ h^{1/2}` for all `(t, x, a)`, and Theorem 4.5
  (`sections/distributional-superiority.tex:90-93`) carries the analogous witness phrasing across
  actions.
* **Discrepancy**: In the Appendix B.2 witness construction `brownianTwoActionMDP` under the
  always-zero policy `alwaysZeroPolicy` (`π(· | s, y) = δ_0`), action `a = 0` coincides with `π` on
  `[t, t + h)`, giving `ζ_h^π(t, x, 0) = η^π(t, x)` and hence
  `W_p(ζ_h^π(t, x, 0), η^π(t, x)) = 0` rather than `≳ h^{1/2}`.
* **Formalized verification and sharp statements (standard Lean axioms)**:
  * `Papers.arxiv_2410_11022.wassersteinDist_brownianTwoActionMDP_zero_eq_zero` proves exact
    vanishing at `a = 0` (`WitnessActionGap.lean`).
  * `Papers.arxiv_2410_11022.wpActionGap_witness_one_ge`,
    `Papers.arxiv_2410_11022.wpActionGap_witness_finite_lt_one_ge`,
    `Papers.arxiv_2410_11022.wpActionGap_witness_infHorizon_ge`,
    `Papers.arxiv_2410_11022.exists_mdp_witness_wpActionGap_ge`, and
    `Papers.arxiv_2410_11022.exists_finiteHorizon_mdp_witness_wpActionGap_ge` (and the rescaled
    superiority theorems `Papers.arxiv_2410_11022.exists_mdp_witness_rescaledSuperiorityDist_wpActionGap_ge`
    and `Papers.arxiv_2410_11022.exists_finiteHorizon_mdp_witness_rescaledSuperiorityDist_wpActionGap_ge`)
    prove the sharp lower bounds for `a = 1` and for `wpActionGap` across all three horizon/discount
    regimes (`WitnessActionGap.lean`).

### 5. Missing Dispersive Monotonicity Hypothesis in Theorem 4.8 and Eq. `(4.1)` (`sections/distributional-superiority.tex:72-76, 118-122`, `sections/appendix/proofs.tex:342, 369-383`)

* **Source statement**: Equation `(4.1)` (`sections/distributional-superiority.tex:135`) and
  Theorem 4.8 (`sections/distributional-superiority.tex:118-122`, `arXiv:2410.11022v1`) rely in
  Appendix B.3 (`sections/appendix/proofs.tex:342, 376`) on writing
  `F_{ψ_h^π(t, x, a)}^{-1}(τ) = F_{ζ_h^π(t, x, a)}^{-1}(τ) - F_{η^π(t, x)}^{-1}(τ)` and concluding
  that optimizing a distortion risk measure `ρ_β` over `ψ_{h, q}^π(t, x, ·)` yields the same greedy
  action set as optimizing `ρ_β` over `ζ_h^π(t, x, ·)`.
* **Discrepancy**: Because `ψ_h^π(t, x, a)` is defined as the pushforward
  `(F_{ζ_h^π(t, x, a)}^{-1} - F_{η^π(t, x)}^{-1})_# U(0, 1)`, its quantile function equals the
  monotone rearrangement of `F_{ζ_h^π(t, x, a)}^{-1} - F_{η^π(t, x)}^{-1}`, which agrees a.e. on
  `(0, 1)` with that difference when `τ ↦ F_{ζ_h^π(t, x, a)}^{-1}(τ) - F_{η^π(t, x)}^{-1}(τ)` is
  nondecreasing on `(0, 1)` (dispersive ordering), but can reverse action rankings otherwise (even
  for `α = 1 / 2` CVaR on uniformly elliptic Itô MDPs).
* **Formalized counterexamples (standard Lean axioms)**:
  * `Papers.arxiv_2410_11022.cvar_half_argmax_rescaledSuperiorityDist_ne`
    (`DistributionalSuperiority.lean`).
  * `Papers.arxiv_2410_11022.cvar_half_argmax_ellipticTwoActionMDP_ne` on the uniformly elliptic
    two-action MDP `Papers.arxiv_2410_11022.ellipticTwoActionMDP` satisfying all regularity,
    boundedness, ellipticity, TV-Lipschitz, and reward-Lipschitz assumptions (`ErrataExamples.lean`).
* **Repaired formulation**:
  * Sharp Theorem 4.8 under dispersive monotonicity:
    `Papers.arxiv_2410_11022.argmax_distortionRisk_rescaledSuperiorityDist`
    (`DistributionalSuperiority.lean`).
  * Unconditional risk-neutral case (`β = U(0, 1)`):
    `Papers.arxiv_2410_11022.argmax_distortionRisk_unitUniform_rescaledSuperiorityDist`.
  * Unconditional Theorems 4.5 and 4.6 hold without dispersive monotonicity via
    `Papers.arxiv_2410_11022.wassersteinDist_rescaledSuperiorityDist_dirac_zero` and
    `Papers.arxiv_2410_11022.wassersteinDist_rescaledSuperiorityDist_le_add`.

### 6. Section 5.1 Analytical Benchmark Rescaled Advantage (`sections/experiments.tex:34`)

* **Source statement**: In `sections/experiments.tex:34` (`arXiv:2410.11022v1`), the discussion of
  the Section 5.1 benchmark notes that `DAU+DSUP(1/2)` mean estimates oscillate rather than uniformly
  equaling `100`.
* **Discrepancy**: Under the exact benchmark dynamics (`horizon = 10`, `γ = 1`, drift `10` and
  diffusion `1` under action `1` for time `h ∈ (0, 10]`, zero drift/diffusion under action `0` and
  for `s ≥ h`, running reward `r(t, x) = x_0`, terminal reward `0`), the exact expected return is
  `Q_h^π(0, 0, 1) = 100 * h - 5 * h ^ 2` while `V^π(0, 0) = 0`. Thus the exact rescaled advantage
  and the exact mean of `advantageShiftedSuperiorityDist` equal `100 - 5 * h`, not `100`, for every
  `h ∈ (0, 10]`.
* **Formalized verification (standard Lean axioms)**:
  * `Papers.arxiv_2410_11022.sec51_rescaledAdvantage_one` (`= 100 - 5 * h`),
    `Papers.arxiv_2410_11022.sec51_rescaledAdvantage_ne_hundred` (`≠ 100` for `h ∈ (0, 10]`),
    `Papers.arxiv_2410_11022.sec51_integral_advantageShiftedSuperiorityDist` (mean `= 100 - 5 * h`),
    and `Papers.arxiv_2410_11022.tendsto_sec51_rescaledAdvantage_one` (`→ 100` as `h ↓ 0`) in
    `SimulationsAndAlgorithms.lean`.
