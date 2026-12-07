# Formalization of `arXiv:2412.12457v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sultan Aitzhan and David M. Ambrose, *"Local well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data"*.

## Source & Attribution

- **Title**: *Local well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data*
- **Author(s)**: Sultan Aitzhan, David M. Ambrose
- **Copyright**: Copyright © 2024 Sultan Aitzhan, David M. Ambrose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.12457 (`arXiv:2412.12457v1`, 2024-12-16); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Carriers

- **Modules**: [`Papers/arxiv_2412_12457/`](Papers/arxiv_2412_12457/) (namespace `Papers.arxiv_2412_12457`).
- **Canonical carriers**:
  - `QPSobolev N s` ($H^s_{qp}$, real-valued quasiperiodic Sobolev Hilbert space of functions $\sum_{k \in \mathbb{Z}^N} \hat{u}(k) e^{i(\alpha \cdot k)x}$ with $\hat{u}(-k) = \overline{\hat{u}(k)}$), equipped with `InnerProductSpace ℝ` and `CompleteSpace` via isometric embedding `QPSobolev.toLp` into Mathlib's `lp (fun _ : Fin N → ℤ ↦ ℂ) 2`.
  - Mathlib's `SchwartzMap` ($\mathcal{S}(\mathbb{R}, \mathbb{C})$), `TemperedDistribution` ($\mathcal{S}'(\mathbb{R}, \mathbb{C})$), and `TestFunction` ($\mathcal{D}(\mathbb{R}, \mathbb{C})$) for tempered-distribution convergence/divergence.
  - Mathlib's `intervalIntegral` and `Filter.Tendsto` (`HasAveragedIntegral`, `averagedIntegral`) for spatial mean values and conservation laws.
  - Mathlib's `IsPicardLindelof`, `ODE_solution_unique_of_mem_Icc`, and Grönwall comparison (`Mathlib.Analysis.ODE.Gronwall`) for regularized ODE local existence and a priori continuation.
- **Formalization notes & repairs**: Minor gaps, typos, and two false formulas ((15)/(17) and the printed `-3/2 u_x^2` coefficient in (28)) in `arxiv-copy-BO-QP.tex` are logged in [Formalization Notes](#formalization-notes), together with explicit counterexample theorems and verified sharp repairs used consistently throughout Section 4 and Section 5.

## Headline Results

- **Main Local Well-Posedness Theorem** (`WellPosedness.lean`, Theorem 2):
  - `local_wellposedness_benjaminOno` and `local_wellposedness_benjaminOno_with_pde`: for $N \ge 2$, $s > N/2 + 1$, and initial datum $u_0 \in H^s_{qp}$, gives an explicit positive time $T(N, s, \alpha, \|u_0\|_{H^s_{qp}}) > 0$ on which a unique solution $u \in C([0, T]; H^s_{qp})$ exists, solves the integral and distributional Benjamin–Ono PDE (when $\alpha$ is non-resonant), and depends continuously on $u_0$ in $C([0, T]; H^s_{qp})$.
- **Axis-Periodic Decomposition vs. Algebra Failure** (`AxisFunctions.lean`):
  - `exists_axisSum_mul_not_axisSum` and `exists_axisSum_eval_sq_not_axisSum_eval` formalize the Introduction observation around (1) that sums of single-axis periodic functions are not closed under multiplication.
- **Tempered Distribution Threshold** (`Distributions.lean`, `DistributionDivergence.lean`, Propositions 3–4):
  - `QPSobolev.toTemperedDistribution`: continuous embedding $H^s_{qp} \hookrightarrow \mathcal{S}'(\mathbb{R}, \mathbb{C})$ for $N \ge 1$, $s > (N - 1)/2$, and non-resonant $\alpha$.
  - `exists_divergent_qpSobolev_seq`: bounded sequence $\{f_n\} \subset H^s_{qp}$ diverging in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ for $N \ge 2$, $s \le (N - 1)/2$, and non-resonant $\alpha$.
- **Quasiperiodic Harmonic Analysis & Bona–Smith Approximation** (`SobolevCalculus.lean`, `FractionalLeibniz.lean`, `RegularizedData.lean`, `RegularizedExistence.lean`, `UniformBounds.lean`, `RefinedBounds.lean`, `CauchyEstimates.lean`, `HsCauchyEstimates.lean`, `CauchyLikeBounds.lean`, `LocalExistence.lean`, `LocalWellPosedness.lean`):
  - Sobolev inequality (Proposition 5), algebra property ($s > N/2$, Proposition 6), fractional Leibniz commutator estimate ($s > 1$, $s_0 > N/2$, Proposition 7), sharp Sobolev interpolation ($0 \le p \le l$, Lemma 8), Cotlar identity (Lemma 36), Picard local existence for the regularized problem (`isRegBOSolution_unique`, `exists_unique_isRegBOSolution`, Theorems 13–14), infinite sub-cutoff modes (`infinite_freqDot_abs_lt`), uniform Riccati bounds (`norm_fracDerivL2_isRegBOSolution_le_riccati_div`, `exists_unique_isRegBOSolution_uniform`, Propositions 16–17 and Corollary 18), higher-regularity Bona–Smith lifting (`exists_isRegBOSolution_lift_of_bound`, Proposition 19), $L^2_{qp}$ and $H^s_{qp}$ Cauchy estimates (`norm_toL2_sub_regBOSolution_dataReg_le`, `norm_sub_regBOSolution_dataReg_le`, Propositions 21–22), weak continuity (`weaklyContinuousOn_boSol`, Proposition 26), and $L^2$-stability uniqueness (`eqOn_of_isBOSolution`, Proposition 27).
- **Conservation Laws & Remark 31** (`ConservationLaws.lean`, `ConservationProofs.lean`, `ConservationExtensions.lean`):
  - Failure of the quasiperiodic Gagliardo–Nirenberg inequality (`not_quasiperiodic_gagliardo_nirenberg`, `exists_gagliardo_nirenberg_scaling_counterexample`).
  - Conservation of mass (`cqMass_conserved`, (25)), momentum (`cqMomentum_conserved`, (26)), energy (`cqEnergy_conserved`, (27)), and the repaired $H^1$ invariant (`cqH1Repaired_conserved`, $+\,2 u_x^2$) at the full local well-posedness threshold $N \ge 2$, $s > N/2 + 1$.
  - Full-range counterexample `exists_isBOSolution_cqH1Stated_not_conserved` refuting the printed $-\frac{3}{2} u_x^2$ formula in (28) for every $s > 2$.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2412_12457/Defs.lean) | Frequency weights, lattice summability, `QPSobolev N s`, `toLp`, `ofMultiplier` |
| [`AveragedIntegrals.lean`](Papers/arxiv_2412_12457/AveragedIntegrals.lean) | Averaged integrals on $\mathbb{R}$, uniform limit (Proposition 9), repaired derivative exchange (Proposition 10) & counterexample |
| [`Operators.lean`](Papers/arxiv_2412_12457/Operators.lean) | `castLE`, `toL2`, `chiTrunc`, `dataReg`, `hilbertTransform`, `derivOp`, `eval`, `dualPairing` |
| [`AxisFunctions.lean`](Papers/arxiv_2412_12457/AxisFunctions.lean) | Single-axis embeddings and non-closure of axis sums under multiplication ((1)) |
| [`Distributions.lean`](Papers/arxiv_2412_12457/Distributions.lean) | Section 2, Proposition 3: embedding $H^s_{qp} \hookrightarrow \mathcal{S}'(\mathbb{R}, \mathbb{C})$ for $s > (N - 1)/2$ |
| [`DistributionDivergence.lean`](Papers/arxiv_2412_12457/DistributionDivergence.lean) | Section 2, Proposition 4: distributional divergence in $H^s_{qp}$ for $N \ge 2$, $s \le (N - 1)/2$ |
| [`RegularizedData.lean`](Papers/arxiv_2412_12457/RegularizedData.lean) | Section 3.1 Proposition 12 ((4)–(6)), compact uniform decay, Lemma 20 + $|\alpha|^l$ counterexample |
| [`SobolevCalculus.lean`](Papers/arxiv_2412_12457/SobolevCalculus.lean) | Proposition 5, Young's lattice convolution, `l1L2Mul`, Banach algebra ($s > N/2$, Proposition 6) |
| [`FractionalLeibniz.lean`](Papers/arxiv_2412_12457/FractionalLeibniz.lean) | Proposition 7, Lemma 8 + counterexample, Appendix A (Lemmas 32–35) & Cotlar's identity (Lemma 36) |
| [`Equations.lean`](Papers/arxiv_2412_12457/Equations.lean) | Regularized & full Benjamin–Ono equations, symmetries, operator commutations, Grönwall lemmas |
| [`RegularizedExistence.lean`](Papers/arxiv_2412_12457/RegularizedExistence.lean) | Section 3.2 Picard theorem (Theorem 13), regularized local existence (Theorem 14), infinite-mode remark |
| [`UniformBounds.lean`](Papers/arxiv_2412_12457/UniformBounds.lean) | Section 3.3 $L^2_{qp}$ conservation (Proposition 16), Riccati a priori bounds (Proposition 17), uniform existence time (Corollary 18) |
| [`RefinedBounds.lean`](Papers/arxiv_2412_12457/RefinedBounds.lean) | Section 3.3 Proposition 19 ($H^{s+l}_{qp}$ Bona–Smith growth bound) |
| [`CauchyEstimates.lean`](Papers/arxiv_2412_12457/CauchyEstimates.lean) | Section 3.4 decompositions ((8)–(9)), $L^2_{qp}$ Cauchy estimate (Proposition 21, (10)), $H^{s-1}_{qp}$ interpolation bound ((11)) |
| [`HsCauchyEstimates.lean`](Papers/arxiv_2412_12457/HsCauchyEstimates.lean) | Section 3.4 $H^s_{qp}$ Cauchy estimate (Proposition 22) and compact uniform convergence |
| [`CauchyLikeBounds.lean`](Papers/arxiv_2412_12457/CauchyLikeBounds.lean) | Corollary 23, Section 4 approximation bounds, (15)/(17) refutations |
| [`LocalExistence.lean`](Papers/arxiv_2412_12457/LocalExistence.lean) | Section 4 Bona–Smith convergence (Proposition 25), `boSol`, $H^{s-2}_{qp}$ integral equation, pointwise PDE ($s > N/2 + 2$) |
| [`LocalWellPosedness.lean`](Papers/arxiv_2412_12457/LocalWellPosedness.lean) | Distributional PDE in $\mathcal{S}'$ ($s > N/2 + 1$), weak continuity (Proposition 26), $L^2$-stability uniqueness (Proposition 27) |
| [`WellPosedness.lean`](Papers/arxiv_2412_12457/WellPosedness.lean) | Regularized stability (Proposition 24), strong & norm continuity (Proposition 28), continuous dependence (Proposition 30), Main Theorem (Theorem 2) |
| [`ConservationLaws.lean`](Papers/arxiv_2412_12457/ConservationLaws.lean) | Remark 31 Gagliardo–Nirenberg failure, `cqMass`, `cqMomentum`, `cqEnergy`, `cqH1Repaired`, `cqH1Stated` |
| [`ConservationProofs.lean`](Papers/arxiv_2412_12457/ConservationProofs.lean) | Mass/momentum conservation, smooth energy/$H^1$ conservation ($s > N/2 + 3$), (28) refutation ($s > 4$) |
| [`ConservationExtensions.lean`](Papers/arxiv_2412_12457/ConservationExtensions.lean) | Section 5 energy & repaired $H^1$ conservation and (28) refutation across all $s > N/2 + 1$ |

## Formalization Notes

This note logs every compiled statement or proof in `arxiv-copy-BO-QP.tex` (`arXiv:2412.12457v1`, 2024-12-16) that fails under its literal standing hypotheses, together with the verified counterexample (proved under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) and sharp repair formalized in `Papers.arxiv_2412_12457`.

1. **Sobolev interpolation lower bound (Lemma 8, `arxiv-copy-BO-QP.tex:448–456`)**
   - *Source text*: States $\|u\|_{H^p_{qp}} \le \|u\|_{H^l_{qp}}^{p/l} \|u\|_{L^2_{qp}}^{1 - p/l}$ for $l > N/2$ and any $p \le l$, omitting the hypothesis $0 \le p$.
   - *Counterexample*: For $p < 0$, the inequality fails. `Papers.arxiv_2412_12457.QPSobolev.exists_counterexample_interpolation_neg_p` (`FractionalLeibniz.lean`) proves this for $N = 2$, $l = 2$, $p = -2$, and $u(x) = 1 + \cos x$.
   - *Resolution*: `Papers.arxiv_2412_12457.QPSobolev.norm_castLE_interpolation` establishes the sharp interpolation inequality under $0 \le p \le l$ and $l > 0$, which covers every downstream application in the paper.

2. **Differentiation under the averaged integral (Proposition 10, `arxiv-copy-BO-QP.tex:494–541`)**
   - *Source text*: Assumes only pointwise-in-$x$ continuity of $\varphi_t(x, \cdot)$ in $t$ and concludes on line 515 that difference quotients converge uniformly in $x \in \mathbb{R}$.
   - *Counterexample*: `Papers.arxiv_2412_12457.exists_counterexample_exchangeDerivandInt` (`AveragedIntegrals.lean`) constructs the smooth function $\varphi(x, t) = (t - 1/2)^3 x^2 / (1 + x^2 (t - 1/2)^2)$ on $(0, 1)$, satisfying all stated hypotheses while $F'(1/2) = 1 \ne 0 = \lim_{R \to \infty} \frac{1}{2R} \int_{-R}^R \varphi_t(x, 1/2)\,dx$.
   - *Resolution*: `Papers.arxiv_2412_12457.hasDerivAt_averagedIntegral_of_uniformly_continuous_deriv` proves differentiation under the averaged integral assuming equicontinuity of $\varphi_t(x, s)$ as $s \to t$ uniformly in $x \in \mathbb{R}$.

3. **Frequency-truncation difference constant (Lemma 20, `arxiv-copy-BO-QP.tex:1021–1041`)**
   - *Source text*: Proves $\|(\chi_n - \chi_m) v\|_{L^2_{qp}} \le \max(1/n, 1/m)^l \|D^l_x v\|_{L^2_{qp}}$ by writing $|\alpha \cdot k| \le |k|$ rather than Cauchy–Schwarz $|\alpha \cdot k| \le |\alpha|\,|k|$.
   - *Counterexample*: When $|\alpha| > 1$ (including the paper's canonical non-resonant vector $\alpha = (1, \sqrt{2})$ with $|\alpha| = \sqrt{3}$), constant $1$ fails. `Papers.arxiv_2412_12457.QPSobolev.exists_counterexample_differenceEst_without_freqNorm` (`RegularizedData.lean`) exhibits the explicit counterexample $v(x) = \cos((1 + \sqrt{2})x) \in H^2_{qp}$ with $n = 2$, $m = 3$, $l = 2$.
   - *Resolution*: `Papers.arxiv_2412_12457.QPSobolev.norm_chiTrunc_sub_le` and `norm_chiTrunc_sub_toL2_le` carry the sharp factor $|\alpha|^l$ (`freqNorm α ^ l`).

4. **Typo in Term IV of Proposition 22 (`arxiv-copy-BO-QP.tex:1355`)**
   - *Source text*: In the Term IV estimate inside the proof of Proposition 22, the printed bound writes $\delta_2$ instead of $\delta_1$; the estimate arises from $u = u_{n, \delta_1}$ and depends on $\delta_1$.
   - *Resolution*: `HsCauchyEstimates.lean` tracks the exact $\delta_1$-dependent estimate in `norm_sub_regBOSolution_dataReg_left_le` and `norm_sub_regBOSolution_dataReg_le`.

5. **Sobolev index in linear Cauchy-like and Section 4 linear difference bounds ((15) and (17), `arxiv-copy-BO-QP.tex:1435, 1475, 1639`)**
   - *Source text*: Corollary 23 (`arxiv-copy-BO-QP.tex:1435`, proof `:1475`) and Section 4 (`arxiv-copy-BO-QP.tex:1639`) state the linear dispersive differences $\chi_n H u_{xx} - \chi_m H v_{xx}$ and $\chi_n H u_{xx} - H u_{xx}$ in $H^{s - 2\gamma_2}_{qp}$ (respectively $H^{s - 2\gamma}_{qp}$) instead of $H^{s - 2 - \gamma_2}_{qp}$ (respectively $H^{s - 2 - \gamma}_{qp}$).
   - *Counterexample*: Since $H u_{xx}$ maps $H^s_{qp} \to H^{s - 2}_{qp}$ and $s - 2\gamma_2 > s - 2$ for $\gamma_2 \in (0, 1/2]$, the $H^{s - 2\gamma_2}_{qp}$ norm blows up at $t = 0$ as $\delta \to \infty$ even along the saturation scaling $\delta = n^{(s-2)/s - \varepsilon}$. `Papers.arxiv_2412_12457.exists_counterexample_linearCauchyBound`, `exists_counterexample_linearCauchyBound_half`, and `exists_counterexample_linearSolBound` (`CauchyLikeBounds.lean`) refute the printed norms for every $\gamma_2 \in (0, 1/2]$ on $N = 2$, $s = 3$, $\alpha = (1, \sqrt{2})$ with $\hat{u}_0(\pm(j, 0)) = j^{-4}$.
   - *Resolution*: `CauchyLikeBounds.lean` establishes the sharp estimates in $H^{s - 2 - \gamma_2}_{qp}$ for $\gamma_2 \ge 0$ (`norm_chiHilbertDeriv2Op_sub_castLE_le`, `uniform_chiHilbertDeriv2Op_sub_cauchyLike`, `norm_chiHilbertDeriv2Op_sub_boLinear_le`), which suffice for the Section 4 integral-equation passage in `LocalExistence.lean`.

6. **Distributional equation regularity index (Proposition 25, `arxiv-copy-BO-QP.tex:1667`)**
   - *Source text*: Prints the threshold $N/2 \ge s > N/2 - 1$ (a typo for $s - 2 > N/2 - 1$); furthermore, since $(N - 1)/2 > N/2 - 1$ when $N \ge 2$, $H^{s - 2}_{qp}$ fails to embed into $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ by Proposition 4 (`exists_divergent_qpSobolev_seq` in `DistributionDivergence.lean`) whenever $N/2 + 1 < s \le (N + 3)/2$.
   - *Resolution*: `LocalWellPosedness.lean` resolves this cleanly across the entire local well-posedness range $s > N/2 + 1$ by defining `boVectorFieldDist` in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ using `TemperedDistribution.derivCLM ℂ` on $H u_x \in H^{s - 1}_{qp} \subset \mathcal{S}'(\mathbb{R}, \mathbb{C})$ (since $s - 1 > N/2 > (N - 1)/2$), matching `boVectorField.toTemperedDistribution` whenever $s - 2 > (N - 1)/2$ (`boVectorFieldDist_eq_toTemperedDistribution`) and satisfying `isBOSolution_dist_hasDerivWithinAt`.

7. **Kinetic coefficient in the fourth conservation law ((24) and (28), `arxiv-copy-BO-QP.tex:1831, 1877–1880` vs. `2006–2058`)**
   - *Source text*: Equations (24) (`arxiv-copy-BO-QP.tex:1831`) and (28) (`arxiv-copy-BO-QP.tex:1877–1880`) print $-\frac{3}{2} u_x^2$ (`cqH1Stated`), whereas the differentiation argument in `arxiv-copy-BO-QP.tex:2006–2058` uses $+\,2 u_x^2$ (`cqH1Repaired`), differing by $-\frac{7}{2} \|u_x\|_{L^2_{qp}}^2$ (`cqH1Stated_eq_sub`).
   - *Counterexample*: Along any smooth solution starting from `sinThreeModeWitness s` ($u_0(x) = \sin x + \sin(\sqrt{2}\,x) + \sin((1 + \sqrt{2})\,x)$) with $\alpha = (1, \sqrt{2})$, `hasDerivWithinAt_cqH1Stated_sinThreeModeWitness_neg` (`ConservationProofs.lean`) proves that the initial right-hand derivative of `cqH1Stated` equals $-\frac{21}{4}(2 + \sqrt{2}) < 0$. Hence `cqH1Stated` fails to be conserved on $[0, T]$ for every $s > 4$ (`cqH1Stated_not_conserved` in `ConservationProofs.lean`) and every $s > 2$ (`Papers.arxiv_2412_12457.exists_isBOSolution_cqH1Stated_not_conserved` in `ConservationExtensions.lean`).
   - *Resolution*: `cqH1Repaired_conserved_smooth` (`ConservationProofs.lean`, $s > N/2 + 3$) and `cqH1Repaired_conserved` / `averagedIntegral_cqH1Repaired_conserved` (`ConservationExtensions.lean`, full range $N \ge 2$, $s > N/2 + 1$, non-resonant $\alpha$) prove conservation of the $+\,2 u_x^2$ functional.

8. **Mean-zero hypothesis in Cotlar's identity (Lemma 36, `arxiv-copy-BO-QP.tex:2124–2164`)**
   - *Source text*: States $(Hf)^2 - f^2 = 2 H(f Hf)$ for $f \in H^s_{qp}$ without assuming $\hat{f}(0) = 0$ (nor $s > N/2$ and non-resonance of $\alpha$).
   - *Counterexample*: `Papers.arxiv_2412_12457.QPSobolev.exists_counterexample_cotlar_nonzero_mean` (`FractionalLeibniz.lean`) proves failure for $N = 2$, $s = 2$, non-resonant $\alpha = (1, \sqrt{2})$, and constant function $f = 1$.
   - *Resolution*: `Papers.arxiv_2412_12457.QPSobolev.cotlar_identity_general` establishes $(Hf)^2 - f^2 = 2 H(f Hf) - \hat{f}(0)^2$ under $s > N/2$ and non-resonant $\alpha$, yielding `cotlar_identity_of_coeff_zero` and `eval_cotlar_identity_of_coeff_zero` whenever $\hat{f}(0) = 0$.
