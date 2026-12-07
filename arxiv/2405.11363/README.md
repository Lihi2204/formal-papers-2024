# Formalization of `arxiv-2405.11363`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Yu. Osipenko, *Optimal recovery of linear operators from information of random functions* (`main.tex`, *Journal of Complexity* 2025, `arXiv:2405.11363v1`).

## Formalization Notes

All mathematical discrepancies found in `main.tex` (K. Yu. Osipenko, *Optimal recovery of linear operators from information of random functions*) are documented below. Every formalization note that renders a literal source statement or formula false has a compiling Lean disproof in [`Papers/arxiv-2405.11363/ErrataCounterexamples.lean`](Papers/arxiv_2405_11363/ErrataCounterexamples.lean) and a sharp repaired formalization in the corresponding module.

---

### Note 1: Pointwise Variance Bound $\mathbb{D} y_\xi(\cdot) \le \delta$ vs $\mathbb{D} y_\xi(\cdot) \le \delta^2$

1. **Source location**: `main.tex`, Section 2 line 72, Section 3 line 423, and Section 4 line 471 (defining $Y_\delta(x)$).
2. **Counterexample**: The definitions write $\mathbb{D} y_\xi(\cdot) \le \delta$, whereas the discrete erasure variance computation (`main.tex` line 154: $\mathbb{D}(\eta(x))(t) = \delta^2$), the upper bound (`main.tex` lines 338, 355–357), and the closed-form formulas for $t_\delta$ and $E$ all use $\mathbb{D} y_\xi(\cdot) \le \delta^2$. With the literal linear variance bound $\mathbb{D} y_\xi(\cdot) \le \delta$, the admissible set for $\delta = 4$ coincides with the $\delta^2$-admissible set for $\delta' = 2$, so the optimal error at $k = 0, r = 1, \delta = 4$ equals $E(D^0, W_2^1, 2) < E(D^0, W_2^1, 4)$, giving a counterexample to Theorem 1's optimal error formula and the Section 3/4 formulas at $\delta = 4$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2405_11363.erratum1_linear_variance_bound_disproof` in [`ErrataCounterexamples.lean`](Papers/arxiv_2405_11363/ErrataCounterexamples.lean) (using `Papers.arxiv_2405_11363.admissibleRandomL2FunsLinearVar` and `Papers.arxiv_2405_11363.sobolevOptimalRecoveryErrorLinearVar`).
4. **Sharp repaired formalization**: `Papers.arxiv_2405_11363.admissibleRandomL2Funs` in [`Defs.lean`](Papers/arxiv_2405_11363/Defs.lean) uses `ENNReal.ofReal (δ ^ 2)`, under which `Papers.arxiv_2405_11363.optimalRecovery_theorem`, `Papers.arxiv_2405_11363.derivative_optimalRecovery_theorem`, and `Papers.arxiv_2405_11363.heatEquation_optimalRecovery_theorem` hold unconditionally for all $\delta > 0$.

---

### Note 2a: Domain of Ratio Monotonicity at $t = 0$

1. **Source location**: `main.tex`, Section 2, line 92.
2. **Counterexample**: Line 92 assumes $|\mu(\cdot)|/\sqrt{\nu(\cdot)}$ is monotonically decreasing on $\mathbb{R}_+ = [0, +\infty)$, whereas Sections 3 and 4 instantiate $\nu(t) = (2\pi)^{-1} t^{2r}$ ($r \ge 1$), which vanishes at $t = 0$. At $t = 0$, the ratio is undefined ($|\mu(0)|/0$), unbounded above on $(0, +\infty)$ as $t \to 0^+$ (specifically $|t|^{-r} \to +\infty$), and under totalized division equals $0 < 1 = |\mu(1)|/\sqrt{\nu(1)}$, violating antitonicity on $[0, +\infty)$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2405_11363.erratum2a_ratio_not_antitoneOn_Ici` and `Papers.arxiv_2405_11363.erratum2a_ratio_unbounded_near_zero` in [`ErrataCounterexamples.lean`](Papers/arxiv_2405_11363/ErrataCounterexamples.lean).
4. **Sharp repaired formalization**: [`Defs.lean`](Papers/arxiv_2405_11363/Defs.lean), [`LowerBound.lean`](Papers/arxiv_2405_11363/LowerBound.lean), [`UpperBound.lean`](Papers/arxiv_2405_11363/UpperBound.lean), and `Papers.arxiv_2405_11363.optimalRecovery_theorem` in [`GeneralTheorem.lean`](Papers/arxiv_2405_11363/GeneralTheorem.lean) restrict the hypothesis to `AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0)` on $(0, +\infty)$, handling the singleton `{0}` via Lebesgue nullity and bounded truncations in `Papers.arxiv_2405_11363.lowerBound_continuousOn_Ioi_le_one`.

---

### Note 2b: Existence vs Uniqueness of Threshold $t_\delta$

1. **Source location**: `main.tex`, Section 2, line 97.
2. **Counterexample**: Line 97 claims that $f(s) = \delta^{-2}$ has a *unique* solution $t_\delta$ solely from (non-strict) monotonicity of $f$ and $f(s) \to +\infty$ as $s \to +\infty$. Whenever $|\mu(\cdot)|/\sqrt{\nu(\cdot)}$ has a flat plateau on an interval $[a, b] \subset (0, +\infty)$ (specifically $\nu(t) = 1$, $\mu(t) = 2 - |t|$ for $|t| \le 1$, $\mu(t) = 1$ for $1 \le |t| \le 2$, and $\mu(t) = 2/|t|$ for $|t| \ge 2$), all Section 2 regularity, positivity, symmetry, ratio-monotonicity, and divergence hypotheses hold, yet $f(s) = 1$ on the entire interval $s \in [1, 2]$, so $t_\delta$ is not unique for $\delta = 1$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2405_11363.erratum2b_nonunique_threshold` in [`ErrataCounterexamples.lean`](Papers/arxiv_2405_11363/ErrataCounterexamples.lean).
4. **Sharp repaired formalization**: `Papers.arxiv_2405_11363.exists_cutoffObjective_eq_inv_sq` ([`Defs.lean`](Papers/arxiv_2405_11363/Defs.lean)) and `Papers.arxiv_2405_11363.optimalRecovery_theorem` ([`GeneralTheorem.lean`](Papers/arxiv_2405_11363/GeneralTheorem.lean)) assert existence `∃ t_δ > 0, cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹` (noting that any such $t_\delta$ yields the same optimal error and optimal method; in Sections 3 and 4, strict antitonicity of the ratio restores uniqueness `∃! t_δ`).

---

### Note 3: Missing Parseval Factor $(2\pi)^{-1}$, Wrong Error Exponent, and $t^{r-k}$ Sign in Section 3

1. **Source location**: `main.tex`, Section 3, lines 435, 438, 441, 443, 448–449, and 453.
2. **Counterexamples**:
   - **Dropped $(2\pi)^{-1}$ (lines 438, 441, 443, 449, 453)**: Under the paper's non-unitary Fourier transform $Fx(t) = \int_{\mathbb{R}} e^{-ist} x(s)\,ds$, Parseval gives $\|x^{(r)}\|_{L_2}^2 = (2\pi)^{-1}\int t^{2r}|Fx(t)|^2\,dt$ and $\|x^{(k)} - \varphi(y_\xi)\|_{L_2}^2 = (2\pi)^{-1}\int |(it)^k Fx(t) - F\varphi(y_\xi)(t)|^2\,dt$. Line 438 drops $(2\pi)^{-1}$ from both $\nu$ and $|\mu|^2$, writing $\nu(t) = t^{2r}$ and $\mu(t) = (it)^k$ instead of $\nu(t) = (2\pi)^{-1} t^{2r}$ and $\mu(t) = (2\pi)^{-1/2} (it)^k$. Consequently, line 441 prints $2s^{2r+1}\frac{r-k}{(2r+1)(r+k+1)}$ instead of $\pi^{-1} \frac{r-k}{(2r+1)(r+k+1)} s^{2r+1}$ (at $k = 0, r = 1, s = 1$, $1/3 \ne (6\pi)^{-1}$), and line 443 prints $t_\delta = \left(\frac{(2r+1)(r+k+1)}{2\delta^2(r-k)}\right)^{1/(2r+1)}$ instead of $\left(\frac{\pi(2r+1)(r+k+1)}{\delta^2(r-k)}\right)^{1/(2r+1)}$ (at $k = 0, r = 1, \delta = 1$, evaluating $f(3^{1/3})$ gives $(2\pi)^{-1} \ne 1$). (Also line 435 prints $F(t)$ instead of $Fx(t)$.)
   - **Exponent in optimal error (lines 448–449)**: Even aside from $2\delta^2$ vs $\delta^2/\pi$, taking the square root of $E^2 \propto (\delta^2)^{\frac{2(r-k)}{2r+1}}$ yields exponent $\frac{r-k}{2r+1}$ rather than $\frac{r-k}{2(2r+1)}$. At $k = 0, r = 1$, the scaling ratio $E(\delta = 2)/E(\delta = 1)$ is $2^{2/3}$, whereas the printed formula gives $2^{1/3}$; at $\delta = 1$ the exact error is $3^{1/6} (2\pi)^{-1/3} < 3^{1/6}$.
   - **Missing absolute value in $\alpha(t)$ (line 453)**: Line 453 prints $t^{r-k}$ instead of $|t|^{r-k}$ (and $2\delta^2$ instead of $\delta^2/\pi$). For odd $r - k$ and negative $t$ (e.g. $k = 0, r = 1, \delta = 1, t = -3$), $t^{r-k} < 0$ makes the printed $\alpha(t) > 1$ and unbounded as $t \to -\infty$, rather than vanishing for $|t| \ge t_\delta$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2405_11363.erratum3_cutoffObjective_formula_disproof`, `Papers.arxiv_2405_11363.erratum3_cutoff_threshold_disproof`, `Papers.arxiv_2405_11363.erratum3_optimal_error_formula_disproof`, and `Papers.arxiv_2405_11363.erratum3_optimal_weight_sign_disproof` in [`ErrataCounterexamples.lean`](Papers/arxiv_2405_11363/ErrataCounterexamples.lean).
4. **Sharp repaired formalization**: `Papers.arxiv_2405_11363.sobolevWeightNu`, `Papers.arxiv_2405_11363.derivMultiplierMu`, `Papers.arxiv_2405_11363.derivCutoffObjective`, `Papers.arxiv_2405_11363.derivCutoff`, `Papers.arxiv_2405_11363.derivMultiplierWeight`, `Papers.arxiv_2405_11363.derivOptimalErrorFormula`, and `Papers.arxiv_2405_11363.derivative_optimalRecovery_theorem` in [`FourierSobolev.lean`](Papers/arxiv_2405_11363/FourierSobolev.lean).

---

### Note 4: Typo $\partial^2 u/\partial t^2$, Missing $(2\pi)^{-1}$, Missing Factor $2$, and $t^r$ Sign in Section 4

1. **Source location**: `main.tex`, Section 4, lines 465–466, 485, 487–488, 495, and 497.
2. **Counterexamples**:
   - **PDE typo (lines 465–466)**: Line 465 prints $\frac{\partial u}{\partial t} = \frac{\partial^2 u}{\partial t^2}$ instead of $\frac{\partial u}{\partial t} = \frac{\partial^2 u}{\partial x^2}$ (and line 466 has a stray parenthesis in $[0, \infty) \times \mathbb{R})$).
   - **Dropped $(2\pi)^{-1}$ and dropped factor $2$ in $f(s)$ (lines 485, 487–488)**: Line 485 drops $(2\pi)^{-1}$ from $\nu(t) = (2\pi)^{-1} t^{2r}$ and $\mu(t) = (2\pi)^{-1/2} e^{-t^2 T}$, and line 488 additionally omits the factor $2$ in $\int_{-s}^s t^{2r}\,dt = \frac{2s^{2r+1}}{2r+1}$, printing $2 s^r e^{s^2 T}\int_0^s t^r e^{-t^2 T}\,dt - \frac{s^{2r+1}}{2r+1}$ instead of $\pi^{-1}\left(s^r e^{s^2 T}\int_0^s t^r e^{-t^2 T}\,dt - \frac{s^{2r+1}}{2r+1}\right)$ (and line 487 writes $t^r$ instead of $|t|^r$ in the denominator). At $r = 1, T = 1, s = 1$, the true cutoff objective is $< 1$, while the printed formula equals $e - 4/3 > 1$.
   - **Missing absolute value in $\alpha(t)$ (line 495)**: Line 495 prints $t^r$ instead of $|t|^r$ in $\alpha(t) = \left(1 - \frac{t^r e^{t^2 T}}{t_\delta^r e^{t_\delta^2 T}}\right)_+$. For odd $r$ (e.g. $r = 1, T = 1$), $\alpha(t) > 1$ for every $t \le -1$ and diverges as $t \to -\infty$, instead of vanishing outside $[-t_\delta, t_\delta]$.
   - **Missing $(2\pi)^{-1}$ in $E(T, W_2^r(\mathbb{R}), \delta)$ (line 497)**: Line 497 omits $(2\pi)^{-1}$ inside the square root (and uses the inaccurate $t_\delta$ and $\alpha$; it also prints a doubled comma $E(T, W_2^r(\mathbb{R}),,\delta)$). At $r = 1, T = 1, \delta = 1$, the true optimal error is $< 1/2$, while the printed formula for any positive root $t_p \in (4/5, 1)$ of the printed cutoff equation is $\ge 1/2$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2405_11363.erratum4_cutoffObjective_formula_disproof`, `Papers.arxiv_2405_11363.erratum4_optimal_weight_sign_disproof`, and `Papers.arxiv_2405_11363.erratum4_optimal_error_formula_disproof` in [`ErrataCounterexamples.lean`](Papers/arxiv_2405_11363/ErrataCounterexamples.lean).
4. **Sharp repaired formalization**: `Papers.arxiv_2405_11363.exists_classical_heat_solution`, `Papers.arxiv_2405_11363.heatWeightNu`, `Papers.arxiv_2405_11363.heatMultiplierMu`, `Papers.arxiv_2405_11363.heatCutoffObjective`, `Papers.arxiv_2405_11363.heatOptimalWeight`, `Papers.arxiv_2405_11363.heatOptimalErrorFormula`, and `Papers.arxiv_2405_11363.heatEquation_optimalRecovery_theorem` in [`HeatEquation.lean`](Papers/arxiv_2405_11363/HeatEquation.lean).

## Source & Attribution

- **Title**: *Optimal recovery of linear operators from information of random functions*
- **Author(s)**: K. Yu. Osipenko
- **Copyright**: Copyright © 2024 K. Yu. Osipenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11363v1 (`arXiv:2405.11363v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

Root umbrella: [`Papers/arxiv-2405.11363.lean`](Papers/arxiv_2405_11363/) (`Papers.arxiv_2405_11363`).

* [`Defs.lean`](Papers/arxiv_2405_11363/Defs.lean): angular-frequency $L_2(\mathbb{R})$ Fourier transform `Papers.arxiv_2405_11363.fourierL2` built on `PaperLib.Analysis.Fourier.BochnerPlancherel`, weighted subspace/ellipsoid, multiplier operator `mulOp`, `RandomL2Fun`, admissible random functions `admissibleRandomL2Funs` (Fubini exchange conditions (1)–(2)), recovery errors `methodError` / `optimalRecoveryError`, cutoff objective `cutoffObjective` ($f(s)$), IVT existence of `t_δ`, `optimalMultiplierMethod`, and Section 2 joint non-vacuity witness (`Papers.arxiv_2405_11363.exists_section2_joint_witness`).
* [`StepErasure.lean`](Papers/arxiv_2405_11363/StepErasure.lean): symmetric $2N$-block partition of $[-A, A)$, symmetric step functions `symStepLp`, and discrete erasure random observations `erasureRandomL2Fun`.
* [`LowerBound.lean`](Papers/arxiv_2405_11363/LowerBound.lean): finite discrete erasure lower bounds (positive and non-negative step bounds) and Riemann-sum continuous even antitone lower bounds (`Papers.arxiv_2405_11363.lowerBound_continuousOn_Ioi_le_one`).
* [`UpperBound.lean`](Papers/arxiv_2405_11363/UpperBound.lean): bias-variance orthogonality (first Fubini condition), Tonelli variance bound (second Fubini condition), essential-supremum estimate, and optimal cutoff multiplier upper bound.
* [`Sobolev.lean`](Papers/arxiv_2405_11363/Sobolev.lean): genuine whole-line Sobolev spaces `Papers.arxiv_2405_11363.MemSobolevW2` / `sobolevBallW2` built on `TauCeti.HasWeakLineDerivOn`, classical $C^{r-1}$ locally absolutely continuous equivalence (`Papers.arxiv_2405_11363.memSobolevW2_iff_exists_locallyAC`), Parseval norm identities, and Fourier bijection `Papers.arxiv_2405_11363.image_fourierL2_sobolevBallW2`.
* [`GeneralTheorem.lean`](Papers/arxiv_2405_11363/GeneralTheorem.lean): truncated extremizer pinch proving Section 2 general optimal recovery Theorem 1 (`Papers.arxiv_2405_11363.optimalRecovery_theorem`) and joint witness `Papers.arxiv_2405_11363.optimalRecovery_section2_joint_witness`.
* [`FourierSobolev.lean`](Papers/arxiv_2405_11363/FourierSobolev.lean): Section 3 optimal recovery of Sobolev derivatives from noisy Fourier transforms (`Papers.arxiv_2405_11363.derivative_optimalRecovery_theorem`) with scaled Gaussian joint witness `Papers.arxiv_2405_11363.derivative_optimalRecovery_joint_witness`.
* [`HeatEquation.lean`](Papers/arxiv_2405_11363/HeatEquation.lean): heat Cauchy solution `Papers.arxiv_2405_11363.heatSol` via `TauCeti.heatSemigroup` and `TauCeti.heatKernel`, classical PDE regularity (`Papers.arxiv_2405_11363.exists_classical_heat_solution`), Fourier representation (`Papers.arxiv_2405_11363.fourierL2_heatSol`), Section 4 optimal recovery theorem (`Papers.arxiv_2405_11363.heatEquation_optimalRecovery_theorem`), and Gaussian PDE joint witness `Papers.arxiv_2405_11363.heatEquation_joint_witness`.
* [`ErrataCounterexamples.lean`](Papers/arxiv_2405_11363/ErrataCounterexamples.lean): compiling Lean disproofs for all formalization notes.
