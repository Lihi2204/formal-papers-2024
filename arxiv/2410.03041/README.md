# Lean 4 Formalization of `arXiv:2410.03041v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Sabyasachi Chatterjee, *Minmax Trend Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula*, `arXiv:2410.03041v4` (`2026-02-16`).

## Source & Attribution

- **Title**: *Minmax Trend Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula*
- **Author(s)**: Sabyasachi Chatterjee
- **Copyright**: Copyright © 2026 Sabyasachi Chatterjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03041 (`arXiv:2410.03041v4`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- The formalization covers every compiled mathematical definition, construction, lemma, proposition, and theorem across Sections 1–9 (`intro.tex`, `tvd.tex`, `wellposed_new.tex`, `mtf.tex`, `mainresults.tex`, `localrates_new.tex`, `slowfast.tex`, `simu.tex`, `discuss.tex`) and Appendices (`tvd_newproof.tex`, `mainthmproof.tex`, `standalone.tex`, `standalone_approx.tex`, `locrateproofs.tex`, `tightbias.tex`, `slowfastproofs.tex`) of `main.tex` (`arXiv:2410.03041v4`, `2026-02-16`). Empirical simulation plots and tables without mathematical theorems (`fig:curve_twohalves`, `fig:curve_compare`, `fig:comp_blocks`, `fig:comp_bumps`, `fig:comp_heavisine`, `fig:comp_doppler`, `fig:snr`) and commented TeX drafts are outside mathematical theorem scope.
- In `LocalBiasLowerBound.lean`, in addition to formalizing `lem:biastight` (`tightbias.tex:1–18`), the nonvanishing conjecture for the limiting local polynomial bias constant `κ_r = e₁ᵀ M⁻¹ d ≠ 0` (`Conjecture`, `tightbias.tex:195–199`) is proved unconditionally for all integer degrees `r : ℕ` (`tightBias_moment_nonvanishing`).
- Three compiled claims in `slowfast.tex` and `standalone_approx.tex` exhibit quantifier, domain-guard, or boundary-case discrepancies in their literal wording; each is refuted by an explicit standard-Lean-axioms counterexample/negation theorem and proved in its sharp repaired form (see [Formalization Notes](#formalization-notes)).
- Canonical shared carriers reused throughout: `EuclideanSpace ℝ (Fin n)`, `Fin n`, `Finset.Icc`, `Submodule.starProjection`, `InnerProductSpace.gramSchmidt`, `EuclideanSpace.single`, `fwdDiff`, `Lagrange.interpolate`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasSubgaussianMGF`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.stdGaussian`, `gaussianQ` (`PaperLib.Probability.GaussianTail.MillsRatio`), and `BSpline.HasHolderSmoothDerivOn` / `BSpline.taylorWithinPoly` (`PaperLib.NumericalAnalysis.Approximation.BSplineHolder`).

## Module Map

- **`Papers/arxiv-2410.03041.lean`**: Root umbrella exporting all 14 modules below.
- **`Defs.lean`**: Discrete intervals (`discreteIntervals`), boundary distance (`distBoundary`), boundary-aware penalty coefficient `C_{I,J}` (`intervalCoeff`), symmetric dyadic intervals (`symmInterval`, `dsmtfIntervals`), closed interval families (`IsClosedIntervalAt`, `IsClosedIntervalFamily`), polynomial subspaces (`polySubspace`, `polyOnInterval`, `localPolyProj`), TVD objectives, `totalVariation`, Minmax Trend Filtering (`minmaxLower`, `minmaxUpper`, `IsMinmaxTrendFilter`, `familyLower`, `familyUpper`, `IsFamilyMinmaxTrendFilter`), biases, and local standard errors/deviations (`localEffNoise`, `effNoise`, `localSE`, `localSD`).
- **`FusedLasso.lean`**: Existence/uniqueness of univariate TVD minimizers (`existsUnique_isTvdMinimizer`, `tvdMinimizer`), interval averaging identity (`lem:interval-identity`: `exists_interval_identity`), and the exact pointwise TVD minmax/maxmin formula (`thm:ptwiseformula` / `eq:fldefn`: `thm_ptwiseformula`, `isMinmaxTrendFilter_zero_tvdMinimizer`).
- **`WellPosednessAndDeterm.lean`**: General well-posedness (`prop:welldefn`: `prop_welldefn`), boundary-aware coefficient subadditivity (`lem:cij_condition`: `lem_cij_condition`), general-family and full MTF well-posedness (`minmaxLower_le_minmaxUpper`, `exists_isMinmaxTrendFilter`), intermediate deterministic bound (`lem:determ`), quadratic optimization (`lem:opt`), local SE bound (`lem:sd`), and `prop:determ` (`prop_determ_family`, `prop_determ`).
- **`DiscretePolyProjection.lean`**: Monic Gram-Schmidt polynomial basis (`orthoPolyVec`), norm lower bound (`lem:poly1`), sup-norm bound (`lem:poly2`), projection diagonal estimate (`prop:poly`), shift-invariance bridge, `ℓ^∞` operator bound, polynomial approximation (`lem:approxpoly`), and subset monotonicity of `intervalTotalVariation`.
- **`NoiseAndMainBounds.lean`**: Subgaussian linear-combination, maximal (`lem:subgmax`), and $L^p$ moment bounds, local polynomial projection sub-Gaussianity, Proposition `prop:noise` (`1 - n^(-c)` effective noise bound: `prop_noise`), and simultaneous Theorem `thm:maingeneral` (`thm_maingeneral_family`, `thm_maingeneral`, `thm_maingeneral_minmax`) across all signals, tuning parameters `lam > 0`, valid estimators, and locations.
- **`DSMTF.lean`**: Dyadic Symmetric Minmax Trend Filtering (`mtf.tex`, `mainthmproof.tex`, `simu.tex`): closedness under intersection (`isClosedIntervalFamily_dsmtfIntervals`), well-posedness and deterministic error bound (`prop_determ_dsmtf`), $O(\log n)$ cardinality bound (`card_dsmtfIntervals_le`), DSMTF effective noise bound (`prop:noise`: `prop_noise_dsmtf` at `1 - (log n)^(-c)` for `n ≥ 3`), pointwise `log log n` and simultaneous `log n` error bounds (`rem:mtfvsdsmtf`: `thm_maingeneral_dsmtf_pointwise`, `thm_maingeneral_dsmtf`), Gram normal equations, constructive $O(d^3)$ SPD solver (`spdSolve`, `spdSolve_correct`), $O(n(\log n)^2)$ prefix-sum algorithm (`computeDSMTF`, `isDSMTF_computeDSMTF`), and exact operation count bound (`simu_dsmtfCompOps_bound`).
- **`LocalBiasLowerBound.lean`**: Continuous and discrete moment matrices (`momentMatrix`, `absMomentVec`), full proof of the limiting local polynomial bias nonvanishing conjecture for all `r : ℕ` (`tightBias_moment_nonvanishing`), smoothness of `|x - x₀|^{r + 1}` (`hasHolderSmoothDerivOn_abs_sub_pow`), and uniform local bias lower bound (`lem:biastight`: `lem_biastight`).
- **`LocalRates.lean`**: Local Hölder classes (`def:holder`: `HasZeroHolderOn`, `IsLocallyHolderOn`), local Taylor polynomial approximation (`abs_sub_poly_le_of_isLocallyHolderOn`), local bias control (`lem:bias`: `lem_bias_family`, `lem_bias`), simultaneous local adaptive risk bound (`thm:mainada`: `thm_mainada_of_symm`, `thm_mainada_mtf`, `thm_mainada_dsmtf`), proxy risk curves (`proxyRiskMTF`, `proxyRiskLP`, `proxyOptLam`), and oversmoothing comparison (`lem:oversmooth_compare`: `lem_oversmooth_compare_lt`, `lem_oversmooth_compare_eq`, `lem_oversmooth_compare_gt`, `lem_oversmooth_compare`).
- **`PiecewisePolyPartition.lean`**: Interval partitions (`IsIntervalPartition`), unnormalized TV superadditivity, recursive dyadic partitioning (`rdpPartition`), `prop:piecewise` parts (a)–(d), the $r = 1$ dyadic counterexample (`rdpPartition_one_card_unbounded`), and the $\delta > 1$ counterexample (`prop_piecewise_delta_gt_one_counterexample`).
- **`PiecewisePolyApprox.lean`**: Boundary harmonic sums, $r \ge 2$ shell sums, greedy $r = 1$ bounded-variation partition (`greedyVariationPartition`, `exists_slow_rate_partition_one`), and full sharp `prop:piecewise` across all $r \ge 1$ and $0 < \delta \le 1$ (`prop_piecewise`).
- **`FastMinimaxRate.lean`**: Piecewise polynomial partition characterization (`IsPiecewisePolyPartition`), zero-bias lemmas, partition harmonic/square-root sums, sharp fast MSE ($\log(2n/k)$) and $\ell_1$ rates with probability $1 - n^{-c}$ (`thm_fast_repaired`), and an unconditional non-degenerate joint-hypothesis witness (`thm_fast_repaired_nondegenerate_witness`).
- **`FastMinimaxCounterexamples.lean`**: Gaussian tail, box, and hyperplane helpers (`gaussianQ_gt_exp_div`, `exists_stdGaussian_box_compl_lt`, `stdGaussian_hyperplane_measureReal_eq_zero`, etc.) and counterexamples/negations for `thm:fast`'s literal `log(n/k)` factor at $k = n$ (`thm_fast_log_n_div_k_counterexample`, `not_thm_fast_log_n_div_k_rpow`).
- **`SlowMinimaxRate.lean`**: Sharp slow MSE rate for bounded variation signals across all $r \ge 1$ under both floored variation (`thm_slow_floored`) and explicit variation lower floor (`thm_slow_repaired`), with probability $1 - n^{-c}$.
- **`SlowMinimaxCounterexamples.lean`**: Single-spike total variation formula (`totalVariation_single_last`), boundary-aware coefficient lower bound on proper subintervals (`half_le_intervalCoeff_univ`), and standard Gaussian tiny-$V$ counterexamples/negations (`thm_slow_tiny_V_counterexample`, `not_thm_slow_tiny_V`).

## Formalization Notes

All references below are to the compiled sections of `main.tex` (`arXiv:2410.03041v4`, `2026-02-16`, Sabyasachi Chatterjee). All counterexample, negation, and repaired theorem declarations are formalized inside `namespace Papers.arxiv_2410_03041` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Fast Rate for Minmax Trend Filtering (`thm:fast`, `slowfast.tex:32–64`, `slowfastproofs.tex:50,146,161`)

- **Compiled claim**: Under the minimum length condition $\min_{j \in [k]} |I_j| \ge c_1 n / k$, with $\lambda = C_r (n \sigma^2 \log n / k)^{1/2}$ and probability at least $1 - n^{-c}$ (for some $c > 1$),
  $$\frac{1}{n}\|\hat\theta^{(r,\lambda)} - \theta^*\|^2 \le C_r \sigma^2 \frac{k}{n} \log n \log \frac{n}{k},$$
  and without the minimum length condition, the $\ell_1$ bound holds on the same high-probability event.
- **Discrepancy (vanishing $\log(n/k)$ at $k = n$)**: The singleton partition $\pi^* = \{\{i\}\}_{i \in [n]}$ has $k = n$ pieces, satisfies the minimum length condition with $c_1 = 1$, and makes every signal $\theta^* \in \mathbb{R}^n$ piecewise polynomial of degree $r$. Yet at $k = n$, $\log(n / k) = \log 1 = 0$ forces the MSE upper bound to $0$ (hence $\hat\theta = \theta^*$), whereas under $\theta^* = 0$ and i.i.d. standard Gaussian noise ($\sigma = 1$), the bound holds with probability strictly less than $1 - n^{-(C_\lambda^2 + 1)}$ (indeed with probability $0$ whenever $\lambda > 0$, since at $i = 0$ where $C_{\{0\},\{0\}} = -1/2$, any noise realization $x_0 > \lambda$ forces $\hat\theta_0 \ge x_0 - \lambda > 0$). In the proof (`slowfastproofs.tex:50,146,161`), the harmonic sum over piece sizes omits the $+1$ boundary term ($\log |I_j| + 1 \le \log(2n/k)$) and drops $+\,\sigma^2 k \log n$ when passing to `slowfast.tex:52`; keeping $+1$ yields the sharp factor $\log(2n/k)$.
- **Counterexamples & negations (`FastMinimaxCounterexamples.lean`)**:
  - `thm_fast_log_n_div_k_counterexample`: exhibits $k = n$, $\pi^* = \{\{i\}\}_{i \in [n]}$, $\theta^* = 0$, $\sigma = 1$ with probability strictly less than $1 - n^{-(C_\lambda^2 + 1)}$.
  - `not_thm_fast_log_n_div_k_rpow`: formal negation of the literal $\log(n / k)$ MSE bound at probability $1 - n^{-c}$.
- **Repaired theorem (`FastMinimaxRate.lean`)**:
  - `thm_fast_repaired`: establishes both the unconditional $\ell_1$ bound and the sharp MSE bound with $\log(2n / k)$ under the minimum length condition, holding simultaneously with probability at least $1 - n^{-c}$ for all $n \ge 2$ and $c > 0$.

---

### 2. Piecewise Polynomial Partitioning & Approximation (`prop:piecewise`, `standalone_approx.tex:4–25`, `124–168`)

- **Compiled claim**: For any $r \ge 1$, $\theta \in \mathbb{R}^n$, and $\delta > 0$, there exists an interval partition $\pi$ satisfying parts (a)–(d), including (c) $|\pi| \le C_r \delta^{-1/r}$, constructed in the proof via recursive dyadic partitioning.
- **Discrepancies**:
  1. **Range of $\delta$ ($\delta > 1$)**: For any $C_r > 0$, taking $\delta > \max(1, C_r^r)$ yields $C_r \delta^{-1/r} < 1 \le |\pi|$ for every interval partition $\pi$ of $[n]$ ($n \ge 1$). Thus part (c) requires $0 < \delta \le 1$.
  2. **Proof construction at $r = 1$**: At $r = 1$, recursive dyadic splitting (`rdpPartition`) fails part (c) uniformly in $n$: for $\theta = e_0$ on $n = 2^k$ and $\delta = 1/2$, recursive dyadic partitioning yields $k + 1 = \log_2 n + 1$ pieces rather than $O(\delta^{-1})$ (because the normalizing factor $n^{r-1} = 1$ does not shrink under halving). For $r = 1$, a greedy left-to-right variation scan (`greedyVariationPartition`) satisfies parts (a)–(c) and the exact inverse-length and harmonic bounds needed by `thm:slow`, while recursive dyadic partitioning (`rdpPartition`) handles all $r \ge 2$.
- **Counterexamples & repaired theorems (`PiecewisePolyPartition.lean`, `PiecewisePolyApprox.lean`)**:
  - `prop_piecewise_delta_gt_one_counterexample`, `rdpPartition_one_card_unbounded`.
  - `prop_piecewise` (proved for all $r \ge 1$ and $0 < \delta \le 1$) and `exists_slow_rate_partition_one`.

---

### 3. Slow Rate for Bounded Variation Signals (`thm:slow`, `slowfast.tex:123–145`, `slowfastproofs.tex:92`)

- **Compiled claim**: For any integer $r \ge 1$ and $\theta^* \in \mathbb{R}^n$ with $V = \mathrm{TV}^{(r)}(\theta^*)$, setting $\lambda = C_r n^{r/(2r+1)} V^{-1/(2r+1)} \sigma^{1 + 1/(2r+1)} (\log n)^{1/2 + 1/(2r+1)}$ yields the slow MSE rate with probability at least $1 - n^{-c}$ without any lower floor on $V / \sigma$.
- **Discrepancy (missing variation lower floor $V \ll \sigma \log n / \sqrt{n}$)**: In the proof (`slowfastproofs.tex:92`), $\delta^* \asymp (\sigma^2 (\log n)^2 / (n V^2))^{r/(2r+1)}$ exceeds $1$ unless $V \gtrsim \sigma \log n / \sqrt{n}$. On $n = r + 1$ with standard Gaussian noise ($\sigma = 1$), the boundary-aware penalty coefficient satisfies $C_{[n],[n]} = 0$ (`intervalCoeff Finset.univ Finset.univ = 0`) while $C_{I,[n]} \ge 1/2$ for every proper subinterval $I \subsetneq [n]$ (`half_le_intervalCoeff_univ`). Choosing a bounded high-probability Gaussian box $\|x\|_\infty \le R$ avoiding a thin slab around the null hyperplane of $(P^{([n], r-1)} x)_{i_0}$, taking a sufficiently small spike $\theta^* = a e_{n-1}$ makes $V = n^{r-1} a = (r + 1)^{r-1} a \to 0$ (`totalVariation_single_last`) and $\lambda \asymp V^{-1/(2r+1)} \to \infty$, forcing every admissible MTF estimator $\hat\theta^{(r-1,\lambda)}$ on that high-probability event to collapse to the global polynomial projection $(P^{([n], r-1)}(\theta^* + x))_{i_0}$, whose gap from $\theta^*_{i_0} = 0$ stays bounded below by $\eta / 2 > 0$ while the claimed slow-rate MSE upper bound tends to $0$.
- **Counterexamples & negations (`SlowMinimaxCounterexamples.lean`)**:
  - `half_le_intervalCoeff_univ`, `thm_slow_tiny_V_counterexample`, `not_thm_slow_tiny_V`.
- **Repaired theorems (`SlowMinimaxRate.lean`)**:
  - `thm_slow_floored` (replacing $V$ in $\lambda$ and the MSE bound by $V_{\mathrm{eff}} = \max(V, \sigma \log n / \sqrt{n})$) and `thm_slow_repaired` (holding under $c_{\mathrm{floor}} \sigma \log n / \sqrt{n} \le V$ for any $c_{\mathrm{floor}} > 0$ with probability at least $1 - n^{-c}$ for $n \ge 2$).

---

### 4. Resolution of the Limiting Bias Nonvanishing Conjecture (`tightbias.tex:1–18`, `195–199`)

- **Compiled statement**: Lemma `lem:biastight` (`tightbias.tex:1–18`) proves a local bias lower bound $\max\{|\mathrm{Bias}^{(r)}_+|, |\mathrm{Bias}^{(r)}_-|\} \ge C_r (|J|/n)^{r+1}$ for $0 \le r \le 10$ by checking symbolic values of $\kappa_r = \mathbf{e}_1^\top M^{-1} d$, and the subsequent `Conjecture` (`tightbias.tex:195–199`) asks whether $\kappa_r \neq 0$ holds for every $r \ge 0$.
- **Formalization (`LocalBiasLowerBound.lean`)**: Proves `tightBias_moment_nonvanishing` unconditionally for all $r : \mathbb{N}$ via even-odd symmetry reduction (`tightBiasCoeff_odd_eq_zero`), explicit evaluation of the even-moment Cauchy linear system (`tightBiasCoeff_cauchy_eq`), and polynomial root-counting / factorization, and consequently establishes `lem_biastight` uniformly for every integer degree $r \ge 0$.
