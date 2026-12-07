# Movable Antennas-Assisted Secure Transmission Without Eavesdroppers' Instantaneous CSI

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of `arXiv:2404.03395v1` (*Movable Antennas-Assisted Secure Transmission Without Eavesdroppers' Instantaneous CSI*), verified in namespace `Papers.arxiv_2404_03395` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and exported via [Papers/arxiv_2404_03395.lean](Papers/arxiv_2404_03395/).

## Formalization Notes

The notes below record mathematical statement and formula discrepancies observed in the compiled LaTeX source of `arXiv:2404.03395v1` (`sourcefile_two_column_revised_v1.tex`, *Movable Antennas-Assisted Secure Transmission Without Eavesdroppers' Instantaneous CSI* by Guojie Hu, Qingqing Wu, Donghui Xu, Kui Xu, Jiangbo Si, Yunlong Cai, and Naofal Al-Dhahir). Each discrepancy is shown not to hold as stated by a compiled counterexample on the paper's genuine channel and antenna-region carriers in [ErrataCounterexamples.lean](Papers/arxiv_2404_03395/ErrataCounterexamples.lean), satisfying all standing assumptions of the paper, alongside the amended formulation used in the formalization.

---

### 1. Sign Reversal in the PGD Quadratic Model and Acceptance Test

- **Source location (`arXiv:2404.03395v1`)**: `sourcefile_two_column_revised_v1.tex`, Section V, Algorithm 3 (lines 779 and 785) and Eq. (40) (lines 847–853), in tension with the convergence argument on line 948.
- **Note**: For minimizing $\Theta(\mathbf{x})$ in problem `(P4)`, Eq. (40) writes
  $$Q_\delta(\mathbf{x}^{(t+1)}; \mathbf{x}^{(t)}) = \Theta(\mathbf{x}^{(t)}) + \langle \nabla_{\mathbf{x}}\Theta(\mathbf{x}^{(t)}), \mathbf{x}^{(t+1)} - \mathbf{x}^{(t)} \rangle - \frac{1}{\delta}\|\mathbf{x}^{(t+1)} - \mathbf{x}^{(t)}\|^2$$
  with a minus sign on the quadratic term (matching the maximization minorant in Eq. (33)), and Algorithm 3 shrinks $\delta$ when $\Theta(\mathbf{x}^{(t+1)}) < Q_\delta$ and terminates the line search when $\Theta(\mathbf{x}^{(t+1)}) \ge Q_\delta$. However, line 948 asserts that backtracking ensures "the objective is not larger than the quadratic model" so that $\Theta(\mathbf{x}^{(t)})$ decreases monotonically.
- **Counterexample (`ErrataCounterexamples.lean`: `litPGDModel`, `erratum1_pgd_counterexample`)**: With $N = 3$, $M = 2$, $\lambda = 1$, $L = 13/4$, $d_{\min} = 1/2$, $\beta_0 = 1$, $\theta_0 = \pi/6$, $\theta = (\pi/2, 0)$, $\mathbf{x} = (1/4, 5/4, 11/4) \in \mathcal{C}$, and step size $\delta = 1/(2\pi)$, all standing hypotheses hold, both Gram matrices $\mathbf{H}(\mathbf{x})^H\mathbf{H}(\mathbf{x})$ and $\mathbf{H}(\mathbf{x}')^H\mathbf{H}(\mathbf{x}')$ are invertible ($\det = 8$ and $\det = 4$), and one projected gradient step produces $\mathbf{x}' = (0, 2, 11/4) \in \mathcal{C}$. On this step, the loss strictly *increases* from $\Theta(\mathbf{x}) = 1$ to $\Theta(\mathbf{x}') = 3$, while `litPGDModel` evaluates to $1 - \frac{13\pi}{4} \le 3 = \Theta(\mathbf{x}')$ and accepts the step.
- **Formalized statement**:
  - In [ZeroForcingBenchmark.lean](Papers/arxiv_2404_03395/ZeroForcingBenchmark.lean) (`pgdQuadModel`, `pgdQuadModel_le_of_proj`) and [APGAConvergence.lean](Papers/arxiv_2404_03395/APGAConvergence.lean) (`pgdQuadModel_zfLoss_boxProj_le`, `exists_backtrack_pgd`, `pgdBacktrackStep`, `pgdBacktrackSeq`, `pgdBacktrackSeq_isUnit_det`, `antitone_zfLoss_pgdBacktrackSeq`, `tendsto_zfLoss_pgdBacktrackSeq`, `pgdBacktrackStep_fixed_stationary`), the quadratic majorant uses $+\frac{1}{\delta}\|\mathbf{y} - \mathbf{x}\|^2$, accepts $\Theta(\mathbf{x}^{(t+1)}) \le Q_\delta^{\mathrm{PGD}}(\mathbf{x}^{(t+1)}; \mathbf{x}^{(t)})$, and preserves Gram invertibility along backtracking iterates.
  - On the counterexample step, $Q_\delta^{\mathrm{PGD}}(\mathbf{x}'; \mathbf{x}) = 1 - \frac{3\pi}{4} < 3 = \Theta(\mathbf{x}')$, so the repaired test rejects the oversized step; from any feasible nonsingular starting point, backtracking terminates finitely (`exists_backtrack_pgd`) and yields monotone descent to the infimum.

---

### 2. Inner-Product Pairing in Eq. (33) vs. Corollary 1 Gradients in Algorithm 2

- **Source location (`arXiv:2404.03395v1`)**: `sourcefile_two_column_revised_v1.tex`, Section IV-B, Eq. (33) (lines 659–665) and Algorithm 2 (lines 588–616).
- **Note**: Eq. (33) writes the linear pairing in the APGA quadratic minorant $Q_\delta$ as $\langle \mathbf{x}, \mathbf{y} \rangle = 2\,\mathrm{Re}(\mathbf{x}^T \mathbf{y})$ (unconjugated transpose, scaled by $2$), and line 665 omits the explicit formula for the $\mathbf{x}$-update minorant "for brevity". In Corollary 1, Eq. (35) defines $\nabla_{\mathbf{w}} f_3(\mathbf{w}, \mathbf{x})$ via Hermitian conjugates ($\overline{\mathbf{h}}_i^H \overline{\mathbf{h}}_i \mathbf{w}$ and $\mathbf{h}_0^H \mathbf{h}_0 \mathbf{w}$), whose real directional derivative is $2\,\mathrm{Re}(\mathbf{g}^H \mathbf{v})$ (with complex conjugation), whereas Eq. (36) defines the standard real Euclidean gradient $\nabla_{\mathbf{x}} f_3(\mathbf{w}, \mathbf{x}) \in \mathbb{R}^N$, whose directional derivative is the unscaled real inner product $\mathbf{g}^T \mathbf{v}$ (factor $1$, not $2$).
- **Counterexample (`ErrataCounterexamples.lean`: `litTransposeInner`, `litDoubleRealInner`, `erratum2_apga_inner_counterexample`)**: For $N = 2$, $M = 2$, $L = 2$, $d_{\min} = 1/2$, $\lambda = 1$, $P_a = \sigma^2 = R_s = \beta_0 = 1$, $\theta_0 = \pi/2$, $\kappa = 1$, $K = (1, 1)$, $\beta = (1, 1)$, $\theta = (0, \pi/2)$, $\mathbf{w} = (3/5, (4/5)i)$ ($\|\mathbf{w}\| = 1$), and $\mathbf{x} = (0, 3/2) \in \mathcal{C}$:
  1. Along $\mathbf{v}_w = (i, 0)$, the literal transpose pairing gives `litTransposeInner` $= 8/5$, whereas the true directional derivative `fderiv ℝ` equals `apgaInner` $= -8/5$.
  2. Along $\mathbf{v}_x = (1, 0)$, the literal doubled real pairing gives `litDoubleRealInner` $= 144\pi/25$, whereas `fderiv ℝ` equals `inner ℝ` $= 72\pi/25$.
  3. For every $\delta \in (0, 25/(288\pi)]$, the projected update $\mathbf{x}' = \mathcal{B}(\mathbf{x} + \delta \nabla_{\mathbf{x}} f_3, \mathcal{C})$ strictly violates the APGA acceptance test $f_3(\mathbf{w}, \mathbf{x}') \ge f_3(\mathbf{w}, \mathbf{x}) + 2\langle \mathbf{g}_x, \mathbf{x}' - \mathbf{x}\rangle - \frac{1}{\delta}\|\mathbf{x}' - \mathbf{x}\|^2$ under `litDoubleRealInner` (preventing finite backtracking termination), while satisfying the acceptance test with unscaled `inner ℝ`.
- **Formalized statement**:
  - [APGAGradients.lean](Papers/arxiv_2404_03395/APGAGradients.lean) defines `apgaInner u v = 2 * (inner ℂ u v).re` (matching Hermitian conjugation $\mathbf{u}^H\mathbf{v}$) and proves exact derivative certificates `hasFDerivAt_feasibilityObj_w` (paired via `apgaInnerLM`) and `hasGradientAt_feasibilityObj_x` (paired via standard `inner ℝ`).
  - [APGAQuadraticModel.lean](Papers/arxiv_2404_03395/APGAQuadraticModel.lean) and [APGAConvergence.lean](Papers/arxiv_2404_03395/APGAConvergence.lean) use `apgaQuadModelW` (with `apgaInner`) for the $\mathbf{w}$-step and `apgaQuadModelX` (with `inner ℝ`) for the $\mathbf{x}$-step, yielding finite backtracking termination (`exists_backtrack_w`, `exists_backtrack_x`) and monotone ascent.

---

### 3. Zero-Optimum Boundary Between (P3.4)/(P3.5) and Feasibility of (P3.3)

- **Source location (`arXiv:2404.03395v1`)**: `sourcefile_two_column_revised_v1.tex`, Section IV-A (line 498) and Section IV-B (line 572), in tension with Algorithm 1 (line 514).
- **Note**: Line 498 writes: *"Given $\varepsilon$, if the optimal output of (P3.4) is not larger than zero, (P3.3) is infeasible. Otherwise, (P3.3) is feasible."* Line 572 states the same "not larger than zero" ($\le 0$) criterion for (P3.5). Because constraint (27b) in (P3.3) is the non-strict inequality $f_2(\mathbf{w}, \mathbf{x}) \ge \kappa(\varepsilon) f_1(\mathbf{w}, \mathbf{x}) + \rho(\varepsilon)$, and the feasible set $\{(\mathbf{w}, \mathbf{x}) : \|\mathbf{w}\| = 1, \mathbf{x} \in \mathcal{C}\}$ is compact and nonempty with continuous objectives, an optimal value equal to $0$ is attained and witnesses feasibility of (P3.3). Algorithm 1 line 514 already uses the strict condition ("smaller than zero").
- **Counterexample (`ErrataCounterexamples.lean`: `erratum3_zero_optimum_counterexample`)**: With $N = 2$, $M = 2$, $L = 2$, $d_{\min} = 1/2$, $\lambda = 1$, $\kappa = 1$, $K = (1, 1)$, $\beta = (1, 1)$, $\theta = (0, \pi/2)$, and $\rho_0$ set to the maximum of $f_2(\mathbf{w}, \mathbf{x}) - f_1(\mathbf{w}, \mathbf{x})$ over the compact feasible domain, the optimal values of both (P3.4) and (P3.5) equal $0 \le 0$, yet `IsFeasibleP33` holds.
- **Formalized statement**: [OptimizationFramework.lean](Papers/arxiv_2404_03395/OptimizationFramework.lean) proves `isFeasibleP33_iff_sSup_approxFeasibilityGap_nonneg`, `isFeasibleP33_iff_sSup_feasibilityObj_nonneg`, `isFeasibleP33_of_sSup_approxFeasibilityGap_eq_zero`, and `not_isFeasibleP33_iff_sSup_approxFeasibilityGap_lt_zero`, establishing that `(P3.3)` is feasible iff the optimum of `(P3.4)`/`(P3.5)` is $\ge 0$ (and infeasible iff strictly $< 0$, matching Algorithm 1 line 514).

---

### 4. Strict Inequality Steps in Remark 2 (Eq. (26))

- **Source location (`arXiv:2404.03395v1`)**: `sourcefile_two_column_revised_v1.tex`, Section IV-A, Remark 2, Eq. (26) (lines 461–467).
- **Note**: Eq. (26) writes two strict inequalities in series:
  $$f_1(\mathbf{w}, \mathbf{x}) > \frac{\sum_{i=1}^M \left(\frac{\beta_i}{K_i+1}\right)^2 \left(K_i |\overline{\mathbf{h}}_i(\mathbf{x})\mathbf{w}|^2 + 1\right)^2}{\sum_{i=1}^M \left(\frac{\beta_i}{K_i+1}\right)^2 \left(2K_i |\overline{\mathbf{h}}_i(\mathbf{x})\mathbf{w}|^2 + 1\right)} > \frac{\sum_{i=1}^M \left(\frac{\beta_i}{K_i+1}\right)^2 \left(2K_i |\overline{\mathbf{h}}_i(\mathbf{x})\mathbf{w}|^2 + 1\right)}{\sum_{i=1}^M \left(\frac{\beta_i}{K_i+1}\right)^2 \left(2K_i |\overline{\mathbf{h}}_i(\mathbf{x})\mathbf{w}|^2 + 1\right)} > 1.$$
  Even with all $K_i > 0$, when the beamformer nulls the eavesdroppers' LoS components ($\overline{\mathbf{h}}_i(\mathbf{x})\mathbf{w} = 0$ for all $i$), $(K_i \cdot 0 + 1)^2 = 1 = 2K_i \cdot 0 + 1$, so the middle expression equals the self-ratio $D/D$, and the self-ratio identically equals $1$, falsifying both of the last two strict `>` signs.
- **Counterexample (`ErrataCounterexamples.lean`: `erratum4_remark2_ineq_counterexample`)**: Using the $N = 3, M = 2$ zero-forcing Rician setup from `insight3_nonvacuity_witness` ($K = (1, 1) > 0$, $\beta = (1, 1) > 0$, $\theta = (\pi/2, \pi/6)$, $\lambda = 2$, $\mathbf{x} = (0, 1, 2) \in \mathcal{C}$, $\|\mathbf{w}\| = 1$ with $\overline{\mathbf{h}}_i(\mathbf{x})\mathbf{w} = 0$), both `mid` and `selfRatio` equal $1$, giving a counterexample to `selfRatio < mid` and `1 < selfRatio`, while the final conclusion `1 < gammaShape` still holds.
- **Formalized statement**: `one_lt_gammaShape` in [SystemModel.lean](Papers/arxiv_2404_03395/SystemModel.lean) proves $1 < f_1(\mathbf{w}, \mathbf{x})$ for all $M \ge 2$, $K_i \ge 0$, and $\beta_i > 0$ using the strict Cauchy-Schwarz step $\left(\sum_{i=1}^M a_i\right)^2 > \sum_{i=1}^M a_i^2$ (valid because $a_i > 0$ and $M \ge 2$) followed by the non-strict bound $(K_i g_i + 1)^2 \ge 2K_i g_i + 1$.

## Source & Attribution

- **Title**: *Movable Antennas-Assisted Secure Transmission Without Eavesdroppers' Instantaneous CSI*
- **Author(s)**: Guojie Hu, Qingqing Wu, Donghui Xu, Kui Xu, Jiangbo Si, Yunlong Cai, Naofal Al-Dhahir
- **Copyright**: Copyright © 2024 Guojie Hu, Qingqing Wu, Donghui Xu, Kui Xu, Jiangbo Si, Yunlong Cai, Naofal Al-Dhahir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03395 (`arXiv:2404.03395v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, derivations, insights, optimization reformulations, exact gradients, convergence guarantees, and benchmark results in `sourcefile_two_column_revised_v1.tex` (`arXiv:2404.03395v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Exact channel, secrecy rate, and spatial region model (Section II)**: Far-field line-of-sight steering vectors `steeringVec`, legitimate channel `mainChannel`, Rician wiretap channel `ricianChannel`, beamforming gains, SNRs, secrecy rate $C_s = (C_m - C_e)^+$, exact secrecy outage event equivalence (Eq. (9)), and movable-antenna region `movingRegion` ($\mathcal{C}$) with minimum spacing, convexity, compactness, and nonemptiness (Eqs. (10c)–(11)).
- **Statistical distribution and Laguerre-Gamma moment matching (Section III-A)**: Under i.i.d. $\mathcal{CN}(0, \mathbf{I}_N)$ NLoS wiretap matrices (`wiretapNoiseMeasure`), the formalization proves the exact complex Gaussian and Rician laws of $\mathbf{h}_i(\mathbf{x})\mathbf{w}$ and $|\mathbf{h}_i(\mathbf{x})\mathbf{w}|$, the exact expectations and variances of individual and summed wiretap gains (Eqs. (13), (17)), the Nakagami-to-Gamma squared-modulus correspondence (Eq. (14)), and that `laguerreGammaApproxMeasure` matches the exact first and second moments of $\sum_{i=1}^M |\mathbf{h}_i(\mathbf{x})\mathbf{w}|^2$ while recovering Eq. (18) and `approxOutageProb` (Eq. (19)). As in the source paper, the Nakagami and Laguerre steps are treated as an analytical moment-matched Gamma approximation rather than claiming pointwise equality to the true Rician-sum CDF; Section III-B and Section IV operate on `approxOutageProb` (while Insight 3 and Section V also analyze the exact LoS zero-outage / ZF channel behavior).
- **Insights 1–3 and problem (P2) (Section III-B)**: Power monotonicity, $P_a \to \infty$ asymptotics, and full-budget optimality $P = P_a$ (Insight 1); Rayleigh simplification ($K_i = 0$) and global optimality of MRT beamforming on $\mathcal{C}$ for (P2) (Insight 2); ZF beamforming existence for $N \ge M + 1$, LoS zero outage, high-$K$ limit $\mathrm{P}_{\mathrm{out}} \to 0$, and an explicit $N = 3, M = 2$ non-vacuity witness (Insight 3).
- **Optimization framework, bisection, and APGA (Section IV)**: Reformulations `(P3)`–`(P3.5)` using `TauCeti.inverseRegularizedGamma` (including `(P3) ↔ (P3.1)` equivalence, `(P3.2)` bracketing/attainment, and Algorithm 1 convergence to `optValP32`), compactness attainment, concavity of Examples 1–2, coordinatewise box projection instantiated on `BoxProjection.extendedEuclideanBoxProj` (Eq. (34)), Corollary 1 gradients (Eqs. (35)–(36)), uniform norm and Lipschitz estimates for $\nabla_{\mathbf{w}} f_3$ and $\nabla_{\mathbf{x}} f_3$, finite backtracking termination, monotone ascent, convergence, and fixed-point stationarity of Algorithm 2 (APGA). In `(P3.2)`–`(P3.5)`, the regression coefficients $\kappa(\varepsilon)$ and $\rho(\varepsilon)$ (computed numerically via MATLAB `nlinfit` in the paper) are parameterized explicitly.
- **Zero-forcing benchmark and PGD (Section V)**: ZF matrix $\mathbf{H}(\mathbf{x})$, Gram invertibility equivalences, exact LoS nulling, equivalence between minimizing `approxOutageProb` for $\mathbf{w}_{\mathrm{ZF}}(\mathbf{x})$ and minimizing `zfLoss` ($\Theta(\mathbf{x})$, Eq. (38)), joint $N = 3, M = 2$ non-vacuity witness, Corollary 2 derivatives and gradient $\nabla_{\mathbf{x}}\Theta(\mathbf{x})$ (Eqs. (41)–(47)), openness and local $C^1$ regularity on the nonsingular locus `{x | IsUnit (zfGramMat lam theta x).det}`, finite backtracking termination (`exists_backtrack_pgd`), nonsingularity invariance, monotone descent, convergence, and stationarity of the repaired `boxProj` PGD sequence `pgdBacktrackSeq` (Algorithm 3).
- **Non-theorem content outside scope**: Empirical Monte Carlo comparisons, MATLAB `nlinfit` regression tables, numerical plots (Figs. 2–5), Section VI simulation plots (Figs. 6–13), and asymptotic Big-$O$ floating-point operation counts are non-theorem numerical/complexity discussions in the source paper and are not formalized as Lean theorems.
- **Statement discrepancies resolved**: Four mathematical discrepancies in `arXiv:2404.03395v1` are documented in `## Formalization Notes`, repaired in the corresponding modules, and disproved by concrete witnesses in [ErrataCounterexamples.lean](Papers/arxiv_2404_03395/ErrataCounterexamples.lean).

## Module Map

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2404_03395.lean](Papers/arxiv_2404_03395/) | Umbrella export | Re-exports all 11 modules in `Papers.arxiv_2404_03395` |
| [SystemModel.lean](Papers/arxiv_2404_03395/SystemModel.lean) | Sec. II, III, IV-A Remark 2 | `steeringVec`, `mainChannel`, `ricianChannel`, `secrecyRate`, `movingRegion`, `approxOutageProb`, `one_lt_gammaShape` |
| [ProbabilityAnalysis.lean](Papers/arxiv_2404_03395/ProbabilityAnalysis.lean) | Sec. III-A, Eq. (19) | `wiretapNoiseMeasure`, `hasLaw_norm_wiretapChannel_dotProduct`, `integral_sum_wiretapPower_eq`, `variance_sum_wiretapPower_eq`, `laguerreGammaApproxMeasure`, `one_sub_cdf_laguerreGammaApproxMeasure_eq_approxOutageProb` |
| [SecrecyInsights.lean](Papers/arxiv_2404_03395/SecrecyInsights.lean) | Sec. III-B (Insights 1–3, P2) | `strictMonoOn_gammaArg_power`, `antitoneOn_approxOutageProb_power`, `mrtBeamformer_solves_P2`, `exists_unit_orthogonal_steeringVec`, `tendsto_approxOutageProb_atTop_uniformK`, `insight3_nonvacuity_witness` |
| [OptimizationFramework.lean](Papers/arxiv_2404_03395/OptimizationFramework.lean) | Sec. IV-A (P3–P3.5, Alg. 1, Ex. 1–2) | `IsFeasibleP31`, `isMaxOn_P31_iff`, `IsFeasibleP32`, `optValP32`, `approxFeasibilityGap`, `feasibilityObj`, `IsFeasibleP33`, `bisectState`, `tendsto_bisectState_optValP32`, `exists_isMaxOn_P32`, `bisect_p32_nonvacuity_witness`, `concaveOn_example1Obj`, `concaveOn_example2Obj` |
| [APGAGradients.lean](Papers/arxiv_2404_03395/APGAGradients.lean) | Sec. IV-B (Eqs. 33–36, Cor. 1) | `boxProj`, `boxProj_eq_hilbertProjection`, `lipschitzWith_one_boxProj`, `apgaInner`, `gradWFeasibility`, `hasFDerivAt_feasibilityObj_w`, `gradXFeasibility`, `hasGradientAt_feasibilityObj_x` |
| [APGAQuadraticModel.lean](Papers/arxiv_2404_03395/APGAQuadraticModel.lean) | Sec. IV-B (Eq. 33, Alg. 2 support) | `apgaQuadModelW`, `apgaQuadModelX`, `sphereNormalize`, `apgaQuadModelW_ge_self`, `apgaQuadModelX_ge_self`, `boxProj_fixed_iff`, `sphereNormalize_fixed_iff_orthogonal` |
| [APGAWLipschitz.lean](Papers/arxiv_2404_03395/APGAWLipschitz.lean) | Sec. IV-B (`w`-smoothness) | `gradWFeasibilityBound`, `norm_gradWFeasibility_le`, `gradWFeasibilityLip`, `lipschitzOnWith_apgaInnerLM_gradWFeasibility` |
| [APGAXLipschitz.lean](Papers/arxiv_2404_03395/APGAXLipschitz.lean) | Sec. IV-B (`x`-smoothness) | `gradXFeasibilityLip`, `lipschitzOnWith_gradXFeasibility` |
| [ZeroForcingBenchmark.lean](Papers/arxiv_2404_03395/ZeroForcingBenchmark.lean) | Sec. V (Eqs. 37–47, Cor. 2, Alg. 3) | `eavesMat`, `zfGramMat`, `zfLoss`, `zfBeamformer`, `approxOutageProb_zfBeamformer_le_iff_zfLoss_le`, `zfBenchmark_joint_nonvacuity_witness`, `hasGradientAt_zfLoss`, `isOpen_isUnit_det_zfGramMat`, `contDiffAt_gradXZfLoss`, `pgdQuadModel`, `pgdQuadModel_le_of_proj` |
| [APGAConvergence.lean](Papers/arxiv_2404_03395/APGAConvergence.lean) | Sec. IV-B (Alg. 2), Sec. V (`boxProj` PGD) | `exists_backtrack_w`, `exists_backtrack_x`, `apgaSeq`, `monotone_feasibilityObj_apgaSeq`, `tendsto_feasibilityObj_apgaSeq`, `apgaStep_fixed_stationary`, `exists_backtrack_pgd`, `pgdBacktrackSeq`, `pgdBacktrackSeq_isUnit_det`, `antitone_zfLoss_pgdBacktrackSeq`, `tendsto_zfLoss_pgdBacktrackSeq`, `pgdBacktrackStep_fixed_stationary` |
| [ErrataCounterexamples.lean](Papers/arxiv_2404_03395/ErrataCounterexamples.lean) | Formalization notes 1–4 disproofs | `erratum1_pgd_counterexample`, `erratum2_apga_inner_counterexample`, `erratum3_zero_optimum_counterexample`, `erratum4_remark2_ineq_counterexample` |

## Upstream Canonical Carriers

The formalization builds directly on canonical types, box projections, and probability distributions from `Mathlib`, `TauCeti`, and `PaperLib`:

- Complex and real Euclidean spaces `EuclideanSpace ℂ (Fin N)` and `EuclideanSpace ℝ (Fin N)` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- Complex matrices `Matrix (Fin N) (Fin M) ℂ` and base-2 logarithm `Real.logb 2`
- Box constraint sets and extended box projections `Optimization.boxSet` (`PaperLib.Optimization.ProjectedFlow.WellPosedness`), `BoxProjection.extendedEuclideanBoxProj` (`PaperLib.Optimization.BoxProjection.ExtendedBox`), and `GameTheory.hilbertProjection`
- Regularized incomplete gamma function and quantile inverse `TauCeti.regularizedGamma` and `TauCeti.inverseRegularizedGamma` (`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic`, `TauCeti.Probability.Distributions.Gamma.Quantile`)
- Standard distributions `TauCeti.Probability.properComplexGaussianMeasure`, `TauCeti.Probability.nakagamiMeasure`, `TauCeti.Probability.noncentralChiMeasure`, `TauCeti.Probability.noncentralChiSquaredMeasure`, and `ProbabilityTheory.gammaMeasure`

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2404_03395
```
