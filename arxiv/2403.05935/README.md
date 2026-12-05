# Unique Reconstruction for Discretized Inverse Problems: A Random Sketching Approach via Subsampling

Formalization in Lean 4 of the mathematical definitions, lemmas, propositions, theorems, and remarks from:

- **Authors**: Ruhui Jin, Qin Li, Anjali Nair, Samuel Stechmann
- **Title**: *Unique reconstruction for discretized inverse problems: a random sketching approach via subsampling*
- **Preprint**: [`arXiv:2403.05935v1`](https://arxiv.org/abs/2403.05935)
- **Journal / DOI**: *Inverse Problems* (2025), [`10.1088/1361-6420/adc14e`](https://doi.org/10.1088/1361-6420/adc14e)

All declarations in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module Map

- [`Papers/arxiv_2403_05935.lean`](Papers/arxiv_2403_05935/): root module re-exporting all five paper modules below.
- [`Papers/arxiv_2403_05935/ProblemSetup.lean`](Papers/arxiv_2403_05935/ProblemSetup.lean):
  - Continuous mismatch functional `continuousMismatchLoss` (Eq. `(1)`), second-order polarization limit `tendsto_continuousMismatchLoss_second_diff`, and Appendix A Proposition 9 positive-definiteness (`continuousHessianBilinear_pos_of_injective`, `continuousHessianBilinear_pos_of_dense_span`, `continuousHessian_posDef_nhds_of_coercive`, plus `appendix_A_counterexample_without_coercivity`).
  - Discrete mismatch loss `discreteMismatchLoss` (Eq. `(2)`), sensitivity Jacobian `discreteSensitivityMatrix` ($\Phi^N$), Gauss–Newton Hessian `discreteGaussNewtonHessian` ($\mathbf{H}^N = \Phi^N \Phi^{N\top}$, Eqs. `(8)`–`(9)`), and rank deficiency for $r < N$ (`discreteGaussNewtonHessian_not_isUnit_of_lt`).
  - Subsampled Hessian `subsampledHessian` ($\mathbf{H}^N_s$, Eqs. `(10)`–`(11)`), off-diagonal Gram matrices `offDiagGramMatrix` ($\mathbf{M}^N$) and `subsampledOffDiagGram` ($\mathbf{M}^N_s$, Eq. `(18)`), condition number formula `subsampledHessian_conditionNumber_eq` (Eq. `(6)`), and collision probability bound `measureReal_not_injective_uniformCoordSample_le`.
- [`Papers/arxiv_2403_05935/Conditioning.lean`](Papers/arxiv_2403_05935/Conditioning.lean):
  - Frobenius norm `frobeniusNorm`, diagonal variation parameters `diagLowerParam` ($\ell$) and `diagUpperParam` ($L$) (Eq. `(12)`), off-diagonal coherence parameter `coherenceParam` ($\mu$) (Eq. `(13)`), and positive-scaling invariance (`diagLowerParam_smul_pos`, `diagUpperParam_smul_pos`, `coherenceParam_smul_pos`).
  - Distortion parameter `distortion` ($\tau(m)$, Eq. `(16)`), sample-size admissibility `isAdmissibleSampleSize` (Eq. `(14)`), threshold ratio bound `distortion_lt_diagLowerParam_and_ratio_le` (Eq. `(17)`), and Cauchy–Schwarz rank bounds (`trace_div_opNorm_le_rank`, `trace_sq_div_frobeniusNorm_sq_le_rank`).
  - Lemma 3 (Eq. `(19)`): deterministic Weyl perturbation `subsampledHessian_isUnit_and_cond_le_of_offDiag_le` and probability comparison `prob_conditionNumber_le_ge_prob_offDiag_le`.
- [`Papers/arxiv_2403_05935/MomentBounds.lean`](Papers/arxiv_2403_05935/MomentBounds.lean):
  - Lemma 5 (Eq. `(22)`): polynomial spectral moment bounds `subsampledOffDiagGram_opNorm_moment_le_inj_sharp` (sharp constant $6\sqrt{2}\sqrt{\max(2\log m, p/2)}$) and `subsampledOffDiagGram_opNorm_moment_le_inj` (paper constant $12\sqrt{\max(\log m, p/2)}$) under uniform sampling without replacement (`uniformInjSampleMeasure`) for even $N$.
- [`Papers/arxiv_2403_05935/TailBounds.lean`](Papers/arxiv_2403_05935/TailBounds.lean):
  - Sub-Gaussian tail concentration in Eq. `(23)`: `prob_subsampledOffDiagGram_opNorm_le_distortionSharp` (probability $\ge 1 - 1/r$ under `distortionSharp` / `isAdmissibleSampleSizeSharp`) and `prob_subsampledOffDiagGram_opNorm_le_distortion_sqrt` (probability $\ge 1 - 1/\sqrt{r}$ under the literal constant $12$).
- [`Papers/arxiv_2403_05935/MainTheoremAndErrata.lean`](Papers/arxiv_2403_05935/MainTheoremAndErrata.lean):
  - Theorem 2 (Eqs. `(14)`–`(17)`): `well_conditioned_subsampledHessian_prob_ge`, `well_conditioned_subsampledHessian_poly_bound`, and `well_conditioned_subsampledHessian_prob_ge_literal_sqrt`.
  - Remark 1 (Eq. `(24)`): `subsampledHessian_isUnit_and_cond_le_of_diag_bounds` and `well_conditioned_subsampledHessian_prob_ge_diagCutoff`.
  - Joint intended-domain witness `intended_domain_gaussNewtonHessian_witness` on a rank-deficient ($r = 20001 < N = 20002$), non-diagonal ($\mu > 0$) discrete Gauss–Newton Hessian $\mathbf{H}^N = \Phi^N \Phi^{N\top}$.
  - Compiling counterexamples and proof-step witnesses for Items 1–3 of `## Formalization Notes` (Item 4's counterexample is in [`ProblemSetup.lean`](Papers/arxiv_2403_05935/ProblemSetup.lean)).

### Reusable Prerequisites in `PaperLib`

The proof relies on general, paper-independent matrix-analysis and random-matrix modules in `PaperLib`:

- `PaperLib.Analysis.Matrix.InducedColumnNorm`: induced $(1,2)$-norm $\|\mathbf{A}\|_{1,2}$, submatrix bounds, and PSD condition number identity.
- `PaperLib.Analysis.Matrix.HermitianTracePowers`: orthogonal diagonalization and trace-rank inequalities for Hermitian/PSD matrices.
- `PaperLib.Probability.RandomMatrix.HollowMatrixDecoupling`: coordinate selector matrices $\mathbf{S}(\omega)$, uniform sampling measures, and hollow-matrix decoupling.
- `PaperLib.Probability.RandomMatrix.RademacherMatrixMoments`: noncommutative Khintchine / Rademacher matrix moment bounds.
- `PaperLib.Probability.RandomMatrix.SubdictionarySampling`: Tropp's column and row subsampling moment inequalities (Theorem 8 of Tropp 2008).
- `PaperLib.Probability.Concentration.HoeffdingSubsampling`: uniform sampling without replacement (`uniformInjSampleMeasure`) and Hoeffding's convex-expectation comparison between sampling without and with replacement.
- `PaperLib.Probability.RandomMatrix.SubsamplingWithoutReplacement`: column/row subsampling and hollow-matrix decoupling without replacement.
- `PaperLib.Probability.Concentration.SubgaussianMoments`: Tropp's polynomial-moment-to-tail sub-Gaussian inequality (Proposition 10 of Tropp 2008).

## Source Correspondence

| Source Reference (`arXiv:2403.05935v1`) | Lean Declaration | Module | Status |
|:--- |:--- |:--- |:--- |
| Sec. 1, Eq. `(1)` | `continuousMismatchLoss` | `ProblemSetup.lean` | Formalized |
| Sec. 1.1, polarization limit | `tendsto_continuousMismatchLoss_second_diff` | `ProblemSetup.lean` | Formalized |
| Appendix A, Prop. 9 | `continuousHessianBilinear_pos_of_injective`, `continuousHessianBilinear_pos_of_dense_span`, `continuousHessian_posDef_nhds_of_coercive`, `appendix_A_counterexample_without_coercivity` | `ProblemSetup.lean` | Formalized (with explicit uniform coercivity; see `## Formalization Notes` Item 4) |
| Sec. 1, Eq. `(2)` | `discreteMismatchLoss` | `ProblemSetup.lean` | Formalized |
| Sec. 2.1, Eqs. `(8)`–`(9)` | `discreteSensitivityMatrix`, `discreteGaussNewtonHessian`, `discreteMismatchLoss_second_partial_eq_gaussNewtonHessian`, `discreteGaussNewtonHessian_not_isUnit_of_lt` | `ProblemSetup.lean` | Formalized |
| Sec. 2.1 & 2.3, Eqs. `(10)`–`(11)`, `(18)` | `subsampledHessian`, `offDiagGramMatrix`, `subsampledOffDiagGram`, `subsampledOffDiagGram_eq_subsampled_of_injective` | `ProblemSetup.lean` | Formalized (without replacement; see `## Formalization Notes` Item 1) |
| Sec. 1.2, Eq. `(6)` | `subsampledHessian_conditionNumber_eq` | `ProblemSetup.lean` | Formalized |
| Sec. 2.2, Def. 1, Eqs. `(12)`–`(13)` | `diagLowerParam`, `diagUpperParam`, `coherenceParam`, `diagLowerParam_smul_pos`, `diagUpperParam_smul_pos`, `coherenceParam_smul_pos` | `Conditioning.lean` | Formalized |
| Sec. 2.2, Eqs. `(14)`, `(16)`, `(17)` | `distortion`, `isAdmissibleSampleSize`, `distortion_lt_diagLowerParam_and_ratio_le`, `trace_div_opNorm_le_rank`, `trace_sq_div_frobeniusNorm_sq_le_rank` | `Conditioning.lean` | Formalized (includes `Even N` and `2 ≤ r`; see `## Formalization Notes` Item 5) |
| Sec. 2.3 & 3.1, Lemma 3, Eq. `(19)` | `subsampledHessian_isUnit_and_cond_le_of_offDiag_le`, `prob_conditionNumber_le_ge_prob_offDiag_le` | `Conditioning.lean` | Formalized |
| Sec. 3.2, Lemma 6 (Decoupling, Eq. `(28)`, Tropp Thm. 9) | `Matrix.exists_submatrix_hollow_subsampling_moment_le_inj` | `SubsamplingWithoutReplacement.lean` | Formalized unconditionally (for even $N$) |
| Sec. 3.2, Lemma 8 (Sampling, Eqs. `(30)`–`(31)`, Tropp Thm. 8) | `Matrix.column_subsampling_opNorm_moment_le_inj`, `Matrix.row_subsampling_opNorm_moment_le_inj` | `SubsamplingWithoutReplacement.lean` | Formalized unconditionally |
| Sec. 2.3 & 3.2, Lemma 5, Eq. `(22)` | `subsampledOffDiagGram_opNorm_moment_le_inj_sharp`, `subsampledOffDiagGram_opNorm_moment_le_inj` | `MomentBounds.lean` | Formalized (without replacement, even $N$; see `## Formalization Notes` Items 1, 5) |
| Sec. 2.3, Prop. 4, Eqs. `(20)`–`(21)` (Tropp Prop. 10) | `ProbabilityTheory.measureReal_ge_exp_quarter_mul_le_of_rpow_integral_le` | `SubgaussianMoments.lean` | Formalized unconditionally |
| Sec. 2.3, Eq. `(23)` | `prob_subsampledOffDiagGram_opNorm_le_distortionSharp`, `prob_subsampledOffDiagGram_opNorm_le_distortion_sqrt` | `TailBounds.lean` | Formalized (see `## Formalization Notes` Item 2) |
| Sec. 2.2–2.3, Theorem 2, Eqs. `(14)`–`(17)` | `well_conditioned_subsampledHessian_prob_ge`, `well_conditioned_subsampledHessian_poly_bound`, `well_conditioned_subsampledHessian_prob_ge_literal_sqrt` | `MainTheoremAndErrata.lean` | Formalized (see `## Formalization Notes` Items 1–2, 5) |
| Sec. 2.3, Remark 1, Eq. `(24)` | `subsampledHessian_isUnit_and_cond_le_of_diag_bounds`, `well_conditioned_subsampledHessian_prob_ge_diagCutoff` | `MainTheoremAndErrata.lean` | Formalized (multiplicative cut-off; see `## Formalization Notes` Item 3) |

## Scope & Formalization Notes

- **Standard Lean axioms**: Every theorem in this development is proved from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including Tropp's decoupling, subdictionary sampling, and sub-Gaussian moment-to-tail inequalities.
- **Mathematical refinements and scope adjustments**: Five formalization adjustments relative to `arXiv:2403.05935v1`—sampling without replacement vs. with replacement, a $\sqrt{2}$ constant in $12\sqrt{p/2} = 6\sqrt{2}\sqrt{p}$, a division vs. multiplication typo in Remark 1 Eq. `(24)`, an explicit uniform coercivity hypothesis for Appendix A Proposition 9 in infinite dimensions, and the `Even N` hypothesis inherited from Lemma 6—are documented with compiling counterexamples/witnesses and proved statements in `## Formalization Notes`, [`ProblemSetup.lean`](Papers/arxiv_2403_05935/ProblemSetup.lean), and [`MainTheoremAndErrata.lean`](Papers/arxiv_2403_05935/MainTheoremAndErrata.lean).
- **Numerical simulations**: Section 4 (`sections/5-numerics.tex`) reports Monte Carlo simulation experiments on synthetic matrices and a discretized elliptic inverse problem; those empirical simulation plots and tables are outside the deductive mathematical claims formalized here.

## Formalization Notes

The notes below record the mathematical discrepancies, infinite-dimensional scope refinements, and technical hypotheses identified during formalization of Jin, Li, Nair, and Stechmann, *Unique reconstruction for discretized inverse problems: a random sketching approach via subsampling* (`arXiv:2403.05935v1`), together with their compiling counterexamples, witnesses, and amended theorems in `Papers/arxiv_2403_05935/`.

### 1. Sampling Without Replacement vs. Sampling With Replacement (`sections/3-results.tex`, Equations `(10)`, `(15)`, and `(18)`)

- **Compiled statement (`arXiv:2403.05935v1`, `sections/3-results.tex`, lines 43–45, 85–88, 121–124)**:
  Equation `(10)` defines the subsampling matrix $\mathbf{S}^N \in \mathbb{R}^{m \times N}$ with rows $\mathbf{S}^N_{i,:} = e_{\omega_i}$ where $\{\omega_i\}_{i=1}^m$ are drawn uniformly from $\{1, \dots, N\}$ (standard i.i.d. uniform sampling with replacement), and Equation `(18)` states
  $$\mathbf{M}^N_s = \mathbf{H}^N_s - \operatorname{diag}(\mathbf{H}^N_s) = \mathbf{S}^N \mathbf{M}^N \mathbf{S}^{N\top}.$$
- **Why this fails when indices collide**:
  1. If $\omega_{i_1} = \omega_{i_2}$ for $i_1 \neq i_2$, then $(\mathbf{H}^N_s)_{i_1, i_2} = \mathbf{H}^N_{\omega_{i_1}, \omega_{i_1}} > 0$ contributes to the off-diagonal $(i_1, i_2)$ entry of $\mathbf{M}^N_s = \mathbf{H}^N_s - \operatorname{diag}(\mathbf{H}^N_s)$, whereas $(\mathbf{S}^N \mathbf{M}^N \mathbf{S}^{N\top})_{i_1, i_2} = \mathbf{M}^N_{\omega_{i_1}, \omega_{i_1}} = 0$.
  2. Whenever $\omega$ is not injective, $\mathbf{H}^N_s(\omega)$ has two identical rows and is singular. For $\mathbf{H}^N = I_4$ ($N = 4, r = 4, m = 3$), all hypotheses of Theorem 2 hold with $\tau(3) = 0 < 1 = \ell$, yet under i.i.d. uniform sampling with replacement (`uniformCoordSampleMeasure 3 4`) only $24 / 64 = 3 / 8$ of draws are injective, so
     $$\mathbb{P}_{\mathrm{rep}}(\mathbf{H}^N_s \text{ invertible}) \le \frac{3}{8} < \frac{3}{4} = 1 - \frac{1}{r}.$$
- **Counterexample and formalization**:
  - Counterexamples: `erratum_withReplacement_offDiag_identity_ne` and `erratum_withReplacement_thm2_counterexample` in [`MainTheoremAndErrata.lean`](Papers/arxiv_2403_05935/MainTheoremAndErrata.lean).
  - Repair: Formulate Theorem 2, Lemma 3, and Lemma 5 under uniform sampling **without replacement** (`ProbabilityTheory.uniformInjSampleMeasure m N`, i.e., uniform injective maps $\omega : \operatorname{Fin} m \hookrightarrow \operatorname{Fin} N$), where Equation `(18)` holds identically (`subsampledOffDiagGram_eq_subsampled_of_injective` in [`ProblemSetup.lean`](Papers/arxiv_2403_05935/ProblemSetup.lean)) and Tropp's decoupling and subdictionary bounds apply via Hoeffding's comparison (`PaperLib.Probability.RandomMatrix.SubsamplingWithoutReplacement`).

### 2. Factor of $\sqrt{2}$ in the Sub-Gaussian Tail Parameter (`sections/3-results.tex`, Equations `(14)`, `(16)`, and `(23)`)

- **Compiled statement (`arXiv:2403.05935v1`, `sections/3-results.tex`, lines 80–93, 170–181)**:
  Lemma 5 (Equation `(22)`) bounds the second term of $(\mathbb{E}\|\mathbf{M}^N_s\|_2^p)^{1/p}$ by
  $$12 \sqrt{\max\!\left(\log m, \frac{p}{2}\right)} \, \mu \frac{\sqrt{m}}{N} \|\mathbf{H}^N\|_F = 6\sqrt{2}\sqrt{p} \, \mu \frac{\sqrt{m}}{N} \|\mathbf{H}^N\|_F \quad (p \ge 2\log m).$$
  In the proof of Theorem 2 (`sections/3-results.tex`, lines 171–180, Equation `(23)`), the text sets $\alpha = 6 \mu \frac{\sqrt{m}}{N}\|\mathbf{H}^N\|_F$ (omitting the $\sqrt{2}$ factor from $\sqrt{p/2} = \sqrt{p}/\sqrt{2}$) and chooses $u = 2\sqrt{\log r}$ to obtain $e^{1/4} \alpha u = 12 e^{1/4} \mu \sqrt{m \log r} \frac{\|\mathbf{H}^N\|_F}{N}$ in Equation `(16)` with tail probability $e^{-u^2/4} = 1/r$.
- **Why this proof step has a $\sqrt{2}$ gap with the literal constant $12$**:
  With the true sub-Gaussian parameter $\alpha = 6\sqrt{2}\,\mu \frac{\sqrt{m}}{N}\|\mathbf{H}^N\|_F$ from Lemma 5, matching the literal coefficient $12$ in Equation `(16)` requires $6\sqrt{2}\,u = 12\sqrt{\log r}$, i.e., $u = \sqrt{2\log r}$, which yields tail bound
  $$\exp\!\left(-\frac{u^2}{4}\right) = \exp\!\left(-\frac{\log r}{2}\right) = \frac{1}{\sqrt{r}} > \frac{1}{r} \quad \text{for all } r \ge 2.$$
- **Witness and formalization**:
  - Proof-step exponent witness: `erratum_sqrt2_factor_tail_exponent` in [`MainTheoremAndErrata.lean`](Papers/arxiv_2403_05935/MainTheoremAndErrata.lean) formally verifies this algebraic exponent gap $\exp(-u^2/4) = 1/\sqrt{r} > 1/r$ for $r \ge 2$ in the proof step of Equation `(23)` (it witnesses the gap in the proof's tail-parameter derivation rather than exhibiting a concrete matrix counterexample to Theorem 2 itself).
  - Repairs:
    1. Replacing the literal constant $12$ in Equation `(16)` by $12\sqrt{2}$ (`distortionSharp`) and the denominator constant $149$ in Equation `(14)` by $297$ (`isAdmissibleSampleSizeSharp`, since $288 / 297 \le (72/73)^2$) preserves the exact $1 - 1/r$ success probability and the linear condition-number bound $\frac{73 r(L + \ell)}{\ell}$ (`well_conditioned_subsampledHessian_prob_ge` and `well_conditioned_subsampledHessian_poly_bound` in [`MainTheoremAndErrata.lean`](Papers/arxiv_2403_05935/MainTheoremAndErrata.lean)).
    2. Retaining the literal constants $12$ and $149$ (`distortion`, `isAdmissibleSampleSize`) yields success probability at least $1 - 1/\sqrt{r}$ (`well_conditioned_subsampledHessian_prob_ge_literal_sqrt` in [`MainTheoremAndErrata.lean`](Papers/arxiv_2403_05935/MainTheoremAndErrata.lean)).

### 3. Division Instead of Multiplication in Remark 1 (`sections/3-results.tex`, Equation `(24)`)

- **Compiled statement (`arXiv:2403.05935v1`, `sections/3-results.tex`, lines 196–200, Remark 1)**:
  Equation `(24)` defines high-probability diagonal cut-off parameters $\ell_0, L_0 > 0$ via
  $$\mathbb{P}\!\left\{\min_{i=1,\dots,m} (\mathbf{H}^N_s)_{i,i} < \frac{\ell_0}{\frac{\operatorname{Tr}(\mathbf{H}^N)}{N}}\right\} \le \frac{\eta}{2}, \qquad \mathbb{P}\!\left\{\max_{i=1,\dots,m} (\mathbf{H}^N_s)_{i,i} > \frac{L_0}{\frac{\operatorname{Tr}(\mathbf{H}^N)}{N}}\right\} \le \frac{\eta}{2},$$
  and deduces $\ell_0 \ge \ell$ and $L_0 \le L$ together with $\operatorname{cond}(\mathbf{H}^N_s) \le \frac{L_0 + \tau(m)}{\ell_0 - \tau(m)}$.
- **Why this fails**:
  By Definition 1 (Equation `(12)`), diagonal entries are normalized by dividing by $\frac{\operatorname{Tr}(\mathbf{H}^N)}{N}$, so the unnormalized cut-off thresholds are $\ell_0 \frac{\operatorname{Tr}(\mathbf{H}^N)}{N}$ and $L_0 \frac{\operatorname{Tr}(\mathbf{H}^N)}{N}$ (multiplication, not division). With division, for $\mathbf{H}^N = \frac{1}{4} I_2$ ($N = 2, m = 1$, $\frac{\operatorname{Tr}(\mathbf{H}^N)}{N} = \frac{1}{4}$, $\ell = 1$) and $\ell_0 = \frac{1}{16}$, we have $\ell_0 / (\operatorname{Tr}(\mathbf{H}^N)/N) = \frac{1}{4} \le \frac{1}{4} = \min_i (\mathbf{H}^N_s)_{i,i}$ with failure probability $0 \le \eta/2$, yet $\ell_0 = \frac{1}{16} < 1 = \ell$, contradicting $\ell_0 \ge \ell$.
- **Counterexample and formalization**:
  - Counterexample: `erratum_remark1_division_counterexample` in [`MainTheoremAndErrata.lean`](Papers/arxiv_2403_05935/MainTheoremAndErrata.lean).
  - Repair: Replace division by multiplication ($\ell_0 \frac{\operatorname{Tr}(\mathbf{H}^N)}{N}$ and $L_0 \frac{\operatorname{Tr}(\mathbf{H}^N)}{N}$) in `subsampledHessian_isUnit_and_cond_le_of_diag_bounds` and `well_conditioned_subsampledHessian_prob_ge_diagCutoff` in [`MainTheoremAndErrata.lean`](Papers/arxiv_2403_05935/MainTheoremAndErrata.lean).

### 4. Uniform Coercivity in Appendix A Proposition 9 (`sections/appendix.tex`, Proposition 9)

- **Compiled statement (`arXiv:2403.05935v1`, `sections/appendix.tex`, Proposition 9)**:
  Appendix A Proposition 9 asserts that if (1) the continuous Hessian operator $\mathcal{H}\operatorname{Loss}[\cdot]$ is continuous in a neighborhood of $\sigma_*$ on $L^2(\Omega)$ and (2) the sensitivity functions $\left\{\frac{\delta \mathcal{M}[\sigma_*](x)}{\delta \sigma} : x \in \mathcal{D}\right\}$ span $L^2(\Omega)$, then $\mathcal{H}\operatorname{Loss}[\cdot]$ is strictly positive-definite both at $\sigma_*$ and in a neighborhood of $\sigma_*$.
- **Why neighborhood positivity fails in infinite dimensions without uniform coercivity**:
  Pointwise strict positivity at $\sigma_*$ itself does follow from injectivity or dense span of the sensitivity operator (`continuousHessianBilinear_pos_of_injective` and `continuousHessianBilinear_pos_of_dense_span` in [`ProblemSetup.lean`](Papers/arxiv_2403_05935/ProblemSetup.lean)). In an infinite-dimensional Hilbert space such as $L^2(\Omega)$ or $\ell^2(\mathbb{N})$, however, operator-norm continuity together with pointwise strict positivity at $\sigma_*$ does not imply strict positivity on any neighborhood of $\sigma_*$: when the spectrum of $\mathcal{H}\operatorname{Loss}[\sigma_*]$ accumulates at $0$, arbitrarily small operator-norm perturbations can introduce negative eigenvalues.
- **Counterexample and formalization**:
  - Counterexample: `appendix_A_counterexample_without_coercivity` in [`ProblemSetup.lean`](Papers/arxiv_2403_05935/ProblemSetup.lean) constructs an operator-norm continuous family of bounded symmetric bilinear forms on $\ell^2(\mathbb{N})$ that is strictly positive-definite at $0$ yet fails to be positive-definite on every neighborhood of $0$.
  - Repair: `continuousHessian_posDef_nhds_of_coercive` in [`ProblemSetup.lean`](Papers/arxiv_2403_05935/ProblemSetup.lean) proves strict positive-definiteness on a neighborhood of $\sigma_*$ under an explicit uniform coercivity hypothesis ($\exists c > 0,\ \forall v,\ c \|v\|^2 \le H(\sigma_*)(v, v)$). In infinite dimensions, this added coercivity assumption materially narrows the scope relative to the informal statement (in particular, excluding compact forward operators whose Gauss–Newton Hessian has eigenvalues accumulating at $0$).

### 5. Even Ambient Dimension `Even N` in Lemma 5 and Theorem 2 (`MomentBounds.lean`, `Conditioning.lean`, `TailBounds.lean`, `MainTheoremAndErrata.lean`)

- **Technical hypothesis inherited from Lemma 6**:
  Lemma 6 (Decoupling, Equation `(28)`, Theorem 9 of Tropp 2008) explicitly assumes that the ambient dimension $N$ is even so that $\mathbf{M}^N \in \mathbb{R}^{N \times N}$ can be partitioned into two equal blocks of size $N/2$. In this formalization, the `Even N` hypothesis is carried explicitly into Lemma 5 (`subsampledOffDiagGram_opNorm_moment_le_inj`, `subsampledOffDiagGram_opNorm_moment_le_inj_sharp`) and into the sample-size admissibility predicates `isAdmissibleSampleSize` and `isAdmissibleSampleSizeSharp` used by Theorem 2 (`well_conditioned_subsampledHessian_prob_ge`, `well_conditioned_subsampledHessian_poly_bound`, `well_conditioned_subsampledHessian_prob_ge_literal_sqrt`) and Remark 1 (`well_conditioned_subsampledHessian_prob_ge_diagCutoff`).
- **Additional technical bound `2 ≤ r`**:
  The admissibility predicates `isAdmissibleSampleSize` and `isAdmissibleSampleSizeSharp` also include `2 ≤ r` so that $\log r > 0$ in the denominator of Equation `(14)`.
- **Scope note**:
  For odd $N$, the decoupling step in Lemma 5 could be extended by zero-padding the hollow matrix $\mathbf{M}^N$ to size $(N+1) \times (N+1)$; in the current formalization, `Even N` is retained directly as an explicit hypothesis.

## Source & Attribution

- **Original Work**: *Unique reconstruction for discretized inverse problems: a random sketching approach via subsampling*, by Ruhui Jin, Qin Li, Anjali Nair, and Samuel Stechmann.
- **Source Location & Version**: [`https://arxiv.org/abs/2403.05935`](https://arxiv.org/abs/2403.05935) (`arXiv:2403.05935v1`), published in *Inverse Problems* (2025), DOI [`10.1088/1361-6420/adc14e`](https://doi.org/10.1088/1361-6420/adc14e).
- **Copyright Notice**: Copyright © 2024 the author(s).
- **License**: Licensed under the **Creative Commons Attribution 4.0 International (`CC BY 4.0`)** license ([`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/); full legal code at [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: As provided under Section 5 of `CC BY 4.0`, the original material and this adapted formalization are offered as-is and without representations or warranties of any kind.
- **Adaptation / Modification Notice**: This repository contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX manuscript by translating definitions, lemmas, propositions, theorems, and proofs into machine-checked Lean 4 code and recording mathematical clarifications in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement of this formalization or its authors/maintainers by Ruhui Jin, Qin Li, Anjali Nair, Samuel Stechmann, or any affiliated institution or publisher is implied.
