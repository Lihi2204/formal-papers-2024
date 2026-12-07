# Formalization of `arXiv:2405.07294v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Weilin Chen and Clifford Lam, *Factor Strength Estimation in Vector and
Matrix Time Series Factor Models* (`arXiv:2405.07294v1`), strictly inside namespace
`Papers.arxiv_2405_07294`.

## Scope

* **Verification status**: Verified completely with **zero `sorry`s** under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms are introduced.
* **Coverage**: All compiled mathematical definitions, decompositions, assumptions `(V1)`–`(V5)`,
  `(V4')`, `(V5')`, `(M1)`–`(M5)`, `(IC)`, causal linear factor processes, Lemma 1, Theorems 1–3,
  simulation exponent identities (Section 4.1), and NYC taxi structural properties (Section 4.3)
  in `main.tex` (`arXiv:2405.07294v1`) are formalized.
  * During formalization, four mathematical discrepancies (missing lower-tail positivity guard under
    `(V4)` in Theorem 1; omitted cross-lag autocovariance terms in the fourth-moment variance bound of
    Theorem 2; extraneous $1/T$ in `(M3)` plus minor index typos; and divergence of the stated
    rate $c_{k,j}$ when $\alpha_{k,1} < 1$ plus omitted $T_n^{-1/2}$ and
    $-\log(\hat{g}_{3-k}/g_{3-k})$ trace-ratio terms in eq. (3.10) of Theorem 3) were discovered,
    constructively refuted on canonical stochastic counterexamples, and sharply repaired; see
    [Formalization Notes](#formalization-notes).
  * Concrete non-degenerate stochastic causal factor-model witnesses (`vectorWitnessModel`,
    `matrixWitnessModel`) jointly instantiate Theorems 1, 2, and 3 on genuinely noisy, non-aligned
    loading estimators ($\hat{\mathbf{Q}} \ne \mathbf{Q}$).
  * Numerical Monte Carlo simulations and empirical plots/heatmaps (`pick_up.eps`, `drop_off.eps`)
    in Section 4 illustrate numerical results and empirical taxi estimates; the mathematical
    identities and properties from Sections 3.1, 4.1, and 4.3 are proved in
    `MatrixSharpness.lean`, while empirical dataset execution itself is out of scope.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv-2405.07294.lean](Papers/arxiv_2405_07294/) | Root entry module re-exporting all 15 leaf modules |
| [StochasticOrder.lean](Papers/arxiv_2405_07294/StochasticOrder.lean) | $O_{\mathbb{P}}$, $o_{\mathbb{P}}$ (reusing `PaperLib.Statistics.Asymptotic.StochasticOrder`), `IsBoundedAwayFromZeroInProb`, `TendstoInMeasure` equivalence, Markov/Chebyshev bridges |
| [Perturbation.lean](Papers/arxiv_2405_07294/Perturbation.lean) | Log/square-root/reciprocal $O_{\mathbb{P}}$/$o_{\mathbb{P}}$ perturbation bounds, `diagSqrt`, `realizedFactorStrength`, `l2_opNorm` bounds |
| [VectorModel.lean](Papers/arxiv_2405_07294/VectorModel.lean) | Section 2 model, `Matrix.sampleCovariance` bridge, QR reparametrization, 4-term/subterm decompositions, `(V1)`–`(V5)` |
| [MatrixModel.lean](Papers/arxiv_2405_07294/MatrixModel.lean) | Section 3.1 matrix model, transpose duality, `(IC)`, $\hat{g}_1, \hat{g}_2$, horizontal-block CS, sharp diagonal & quadratic alignment bounds |
| [LinearProcess.lean](Papers/arxiv_2405_07294/LinearProcess.lean) | `IsIidStdInnovation`, `IsCausalLinearProcess`, exact fourth-moment covariance identity, $\gamma_a(h)$ Cesàro decay |
| [LinearProcessMoments.lean](Papers/arxiv_2405_07294/LinearProcessMoments.lean) | $L^4(\mu)$ Fatou regularity, sample second-moment variance bound, unconditional $o_{\mathbb{P}}(1)$ and $O_{\mathbb{P}}(T_n^{-1/2})$ rates |
| [MatrixRates.lean](Papers/arxiv_2405_07294/MatrixRates.lean) | `matrixRateC{1,2}`, `matrixSharpRateC{1,2}`, `(M1)`–`(M5)`, $d_1,d_2,T_n \to \infty$, `MatrixFactorModelSeq` & `.swap` |
| [VectorConsistency.lean](Papers/arxiv_2405_07294/VectorConsistency.lean) | `VectorFactorModelSeq`, Theorem 1 (`thm_vector_consistency`, `_of_littleO`), Theorem 2 (`thm_vector_improved_rate_part{1,2}`) |
| [MatrixConsistency.lean](Papers/arxiv_2405_07294/MatrixConsistency.lean) | Lemma 1 (`lem_trace_ratio_consistency`, `lem_g_ratio_consistency`), Theorem 3 (`thm_matrix_consistency`, sharp repaired eq. (3.10) rates `thm_matrix_improved_rate_mode{1,2}`) |
| [BonamiInequality.lean](Papers/arxiv_2405_07294/BonamiInequality.lean) | Rademacher chaos polynomials, Bonami $L^4$–$L^2$ hypercontractivity, Paley–Zygmund inequality, Fatou $L^4$ limit |
| [RademacherProcess.lean](Papers/arxiv_2405_07294/RademacherProcess.lean) | Rademacher product spaces, $L^2(\mu)$ causal existence, Erratum 1 counterexample (`thm_vector_v4_without_lower_guard_counterexample`) |
| [LongMemoryProcess.lean](Papers/arxiv_2405_07294/LongMemoryProcess.lean) | Long-memory $\ell^2$ filters ($a_q \propto (q+1)^{-3/4}, (q+1)^{-5/8}$), diverging $\sum \gamma_a(h)^2$, Toeplitz lower bounds, $L^2(\mu)$ truncation |
| [CausalSharpness.lean](Papers/arxiv_2405_07294/CausalSharpness.lean) | Erratum 2 counterexamples (`thm_causal_fourth_moment_counterexample`, `thm_causal_sample_sq_rate_counterexample`, `thm_vector_theorem2_without_sq_rate_counterexample`, `thm_vector_theorem2_without_sq_rate_part2_counterexample`) |
| [MatrixSharpness.lean](Papers/arxiv_2405_07294/MatrixSharpness.lean) | Erratum 4 Part A (`thm_matrix_rateC_not_tendsto_zero`), Secs. 3.1/4.1/4.3 identities, joint witnesses `vectorWitnessModel` & `matrixWitnessModel` |
| [MatrixRateCounterexamples.lean](Papers/arxiv_2405_07294/MatrixRateCounterexamples.lean) | Erratum 4 Part B counterexamples to eq. (3.10) without $T_n^{-1/2}$ (`erratum4TModel`, `thm_matrix_improved_rate_without_T_sqrt_counterexample`, `thm_matrix_improved_rate_without_T_sqrt_part2_counterexample`) |

## Key Formalized Results

* **Lemma 1** (`lem_trace_ratio_consistency`, `lem_g_ratio_consistency`): under `(M1)`–`(M5)` and `(IC)`,
  $\mathrm{tr}(\hat{\mathbf{S}}_k)/(g_1 g_2) - 1 = o_{\mathbb{P}}(1)$ and
  $\hat{g}_k / g_k - 1 = o_{\mathbb{P}}(1)$ for $k = 1, 2$.
* **Theorem 1** (`thm_vector_consistency_unlogged_ratio`, `thm_vector_consistency`,
  `thm_vector_consistency_of_littleO`): $O_{\mathbb{P}}(1 / \log d_n)$ consistency of $\hat{\alpha}_j$
  with explicit lower-tail positivity under `(V1)`–`(V5)` and unconditionally under `(V4')` + `(V5')`.
* **Theorem 2** (`thm_vector_improved_rate_part1`, `thm_vector_improved_rate_part2`): improved rates
  when $C_j = 1$ under `HasVectorFactorSqRate` (fulfilled whenever $\sum_{h=0}^\infty \gamma_a(h)^2 < \infty$).
* **Theorem 3** (`thm_matrix_consistency`, `thm_matrix_improved_rate_mode{1,2}`):
  $O_{\mathbb{P}}(1 / \log d_{k,n})$ consistency for unknown $C_{k,j} > 0$, and sharp repaired
  eq. (3.10) rates via `matrixSharpRateC{1,2}`, $T_n^{-1/2}$, and quadratic mode-$(3-k)$
  trace-estimator alignment remainder $d_{3-k,n}^{2(\alpha_{3-k,r_{3-k}} - \alpha_{3-k,1})}$.
* **Counterexamples and sharp repairs**:
  * `thm_vector_v4_without_lower_guard_counterexample` (`RademacherProcess.lean`)
  * `thm_causal_fourth_moment_counterexample`, `thm_causal_sample_sq_rate_counterexample`,
    `thm_vector_theorem2_without_sq_rate_counterexample`,
    `thm_vector_theorem2_without_sq_rate_part2_counterexample` (`CausalSharpness.lean`)
  * `thm_matrix_rateC_not_tendsto_zero` (`MatrixSharpness.lean`)
  * `thm_matrix_improved_rate_without_T_sqrt_counterexample`,
    `thm_matrix_improved_rate_without_T_sqrt_part2_counterexample` (`MatrixRateCounterexamples.lean`)

## Source & Attribution

* **Title**: *Factor Strength Estimation in Vector and Matrix Time Series Factor Models*
* **Authors / Creators**: Weilin Chen, Clifford Lam
* **Copyright**: Copyright © 2024 Weilin Chen, Clifford Lam (see arXiv submission metadata)
* **Source URL & Version**: <https://arxiv.org/abs/2405.07294> (`arXiv:2405.07294v1`, submitted 2024-05-12)
* **License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**)
  * License deed: <https://creativecommons.org/licenses/by/4.0/>
  * Legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>
* **Warranty Disclaimer**: In accordance with CC BY 4.0 Section 5, the original material and this
  adapted formalization are provided "as-is" and "as-available," without warranties of any kind,
  either express or implied.
* **Adaptation Notice**: This work is an AI-generated Lean 4 formalization and accompanying
  documentation adapted from the `arXiv:2405.07294v1` LaTeX preprint. Mathematical statements and
  proofs were translated and formalized in Lean 4, with constructive counterexamples and sharp
  repairs added for the mathematical discrepancies documented in [Formalization Notes](#formalization-notes).
* **Non-Endorsement**: Neither Weilin Chen nor Clifford Lam has reviewed or endorsed this Lean 4
  adaptation.

## Formalization Notes

This document records verified mathematical discrepancies and minor typographical issues found
while formalizing Weilin Chen and Clifford Lam, *Factor Strength Estimation in Vector and Matrix
Time Series Factor Models* (`arXiv:2405.07294v1`), together with constructive counterexamples and
sharp repaired theorems proved in `Papers.arxiv_2405_07294` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 1 (`thm:vector_consistency`, `main.tex:429–434, 1108–1125`): Missing lower-tail guard under `(V4)`

* **Issue**: The proof of `thm:vector_consistency` (`main.tex:1108–1125`) bounds the perturbation
  terms from above in $O_{\mathbb{P}}(1)$ under `(V1)`–`(V5)` and concludes that the ratio inside
  the logarithm is $O_{\mathbb{P}}(1)$, then takes $\log$ to obtain
  $|\hat{\alpha}_j - \alpha_j| = O_{\mathbb{P}}(1/\log d_n)$. However, `(V4)` only requires
  $\|\hat{\mathbf{Q}}_n - \mathbf{Q}_n\| = O_{\mathbb{P}}(d_n^{\alpha_r - \alpha_1})$ (rather than
  $o_{\mathbb{P}}(d_n^{\alpha_r - \alpha_1})$), which leaves the projection matrix
  $(\hat{\mathbf{Q}}_n^\top \mathbf{Q}_n)_{jj}$ uncontrolled from below. Consequently,
  $(\hat{\mathbf{S}}_n)_{jj} / d_n^{\alpha_j}$ can vanish or shrink at rate $d_n^{-1-\alpha_j}$
  even while $(\hat{\mathbf{S}}_n)_{jj} > 0$ pointwise.
* **Verified counterexample (`Papers/arxiv-2405.07294/RademacherProcess.lean`)**:
  `erratum1Model` satisfies `(V1)`–`(V5)` (`erratum1Model_hasVectorV4`, `erratum1Model_hasVectorV5`)
  and strict positivity $0 < (\hat{\mathbf{S}}_n)_{00}$ everywhere (`erratum1Model_projS_pos`),
  with $(\hat{\mathbf{S}}_n)_{00} = d_n^{-1}$ (`erratum1Model_projS_eq`) and
  $\hat{\alpha}_{n,0} = -1 \ne 1 = \alpha_0$ (`erratum1Model_estAlpha_eq`), refuting Theorem 1
  without a lower-tail guard (`thm_vector_v4_without_lower_guard_counterexample`).
* **Sharp repairs (`Papers/arxiv-2405.07294/VectorConsistency.lean`)**:
  1. `thm_vector_consistency_unlogged_ratio`: proves unconditionally under `(V1)`–`(V5)` that
     $(\hat{\mathbf{S}}_n)_{jj} / d_n^{\alpha_j} = O_{\mathbb{P}}(1)$.
  2. `thm_vector_consistency`: proves $|\hat{\alpha}_{n,j} - \alpha_j| = O_{\mathbb{P}}(1/\log d_n)$
     under `(V1)`–`(V5)` together with the explicit stochastic lower-tail guard
     (`hS_lower : IsBoundedAwayFromZeroInProb μ (fun n ω ↦ M.projS n ω j j / (M.d n : ℝ) ^ (M.α j)) (fun _ ↦ 1)`).
  3. `thm_vector_consistency_of_littleO`: proves unconditional consistency without external lower-tail
     guards under `(V1)`–`(V3)` and the little-$o$ assumptions `(V4')` + `(V5')` (matching the
     conditions used in the matrix case).

---

### 2. Theorem 2 (`thm:vector_improved_rate`, `main.tex:456–468, 1138–1166`) & Proof of Theorem 3 (`main.tex:1252–1256`): Omitted cross-lag autocovariance term in fourth-moment variance

* **Issue**: In `main.tex:1138–1160`, the expansion of
  $\mathbb{E}[(\mathbf{f}_j^\top \mathbf{f}_j)^2]$ pairs $a_q^2 a_p^2$ with
  $(\mathbb{E}[z^2])^2 = 1$ but omits the cross-pairing $\mathbb{E}[z_{t-q} z_{s-p}]^2$ arising when
  $t - q = t - r$ and $s - q' = s - r'$, i.e., $2 \sum_{t=1}^T \sum_{s=1}^T \gamma_a(|t-s|)^2$
  where $\gamma_a(h) = \sum_{q=0}^\infty a_q a_{q+h}$. Under `(V2)` / `(M2)` alone (requiring only
  $\sum_{q=0}^\infty a_q^2 = 1$), $\sum_{h=0}^\infty \gamma_a(h)^2$ can diverge, so
  $\mathbb{E}[(\mathbf{f}_j^\top \mathbf{f}_j)^2] = T_n^2 + O(T_n)$ and
  $(\mathbf{f}_j^\top \mathbf{f}_j)/T_n - 1 = O_{\mathbb{P}}(T_n^{-1/2})$ both fail, breaking Theorem 2.
  Additionally, in `main.tex:1252–1256`, the variance expansion of
  $T^{-1} \sum_{t=1}^T \sum_{i=1}^{r_2} d_2^{\alpha_{2,i}} f_{tji}^2$ writes $d_2^{\alpha_{2,i}}$
  instead of $d_2^{2\alpha_{2,i}}$ on the diagonal coefficients, writes $\sum_{t=1}^T \mathbf{f}_{ji}^\top
  \mathbf{f}_{ji}$ for $\mathbf{f}_{ji}^\top \mathbf{f}_{ji}$, writes deterministic $O(T^{-1})$ as
  $O_{\mathbb{P}}(T^{-1})$, and invokes Theorem 2 without $\ell^2$-autocovariance summability.
* **Verified counterexamples (`Papers/arxiv-2405.07294/LongMemoryProcess.lean`, `CausalSharpness.lean`)**:
  Along `erratum2T n = 2^(n+3)`:
  1. `thm_causal_fourth_moment_counterexample`: using `longMemFilter` ($a_q \propto (q+1)^{-3/4}$,
     $\sum_q a_q^2 = 1$, $\sum_h \gamma_a(h)^2 = \infty$) and genuine Rademacher $L^2(\mu)$ causal
     process `longMemCausalProcess`, $\mathbb{E}[(\mathbf{f}_0^\top \mathbf{f}_0)^2] - T_n^2 \ge
     C_0 (n+1) T_n$ eventually (`not` $O(T_n)$).
  2. `thm_causal_sample_sq_rate_counterexample`: proves via Bonami's $L^4$–$L^2$ hypercontractivity and
     the Paley–Zygmund inequality that `longMemCausalProcess` fails
     $T_n^{-1}\mathbf{f}_0^\top \mathbf{f}_0 - 1 = O_{\mathbb{P}}(T_n^{-1/2})$.
  3. `thm_vector_theorem2_without_sq_rate_counterexample` &
     `thm_vector_theorem2_without_sq_rate_part2_counterexample`: using `slowMemFilter`
     ($a_q \propto (q+1)^{-5/8}$, $\sum_q a_q^2 = 1$, $\gamma_a(h) \gtrsim (h+1)^{-1/4}$) and
     `slowMemCausalProcess`, `erratum2Model` (with $d_n = T_n = 2^{n+3}$, $\alpha = (1, 5/8)$ so
     $\alpha_0 > \alpha_1 > \alpha_0 / 2$, and $C_j = 1$) satisfies `(V1)`–`(V3)`, `(V4')`
     (`erratum2Model_hasVectorV4Prime`), and `(V5')` (`erratum2Model_hasVectorV5Prime`), yet refutes
     both Theorem 2 Part 1 (`main.tex` eq. (2.8)) and literal `∃ U V` Theorem 2 Part 2
     (`main.tex` eq. (2.9)) without `HasVectorFactorSqRate`.
* **Sharp repairs (`Papers/arxiv-2405.07294/LinearProcess.lean`, `LinearProcessMoments.lean`, `VectorConsistency.lean`, `MatrixConsistency.lean`)**:
  1. Exact fourth-moment covariance identity (`integral_sq_mul_sq_sub_eq`) and sharp variance bound
     (`IsCausalLinearProcess.variance_sample_sq_le`) retaining $2\sum_{t,s}\gamma_a(|t-s|)^2$.
  2. Unconditional sample second-moment consistency `isLittleOInProb_causal_sample_sq_sub_one` for
     **every** $\ell^2$ causal linear process `(V2)`/`(M2)` via Cesàro decay
     (`tendsto_avg_sq_linearFilterAutocov_zero`), keeping Theorem 1 and Theorem 3 Part 1
     completely unconditional under `(V2)`/`(M2)`.
  3. Conditional $O_{\mathbb{P}}(T_n^{-1/2})$ rate (`isBigOInProb_causal_sample_sq_sub_one_of_summable_sq_autocov`)
     under $\sum_{h=0}^\infty \gamma_a(h)^2 < \infty$ (automatically implied by absolute summability
     $\sum_{q=0}^\infty |a_q| < \infty$ via `summable_sq_linearFilterAutocov_of_summable_abs`), powering
     `HasVectorFactorSqRate` and `HasMatrixFactorSqRate` in `thm_vector_improved_rate_part1`,
     `thm_vector_improved_rate_part2`, `thm_matrix_improved_rate_mode1`, and
     `thm_matrix_improved_rate_mode2`.

---

### 3. Assumption `(M3)` (`main.tex:586`) normalization and minor formula/index typos

* **Issue in `(M3)` (`main.tex:586`)**: Literal `(M3)` writes
  $\|\frac{1}{d_2 T} \sum_{t=1}^T \frac{\mathbf{E}_t \mathbf{E}_t^\top}{T}\| =
  O_{\mathbb{P}}(1 + \frac{d_1}{d_2 T})$ (and symmetrically for $\mathbf{E}_t^\top \mathbf{E}_t$),
  containing an extraneous $1/T$ inside the sum. In `main.tex:1276, 1322`, the proof uses
  $\|\frac{1}{T} \sum_{t=1}^T \mathbf{E}_t \mathbf{E}_t^\top\| = O_{\mathbb{P}}(d_2 + d_1/T)$,
  i.e., normalization by $\frac{1}{d_2 T}$ (resp. $\frac{1}{d_1 T}$) on $\sum_{t=1}^T \mathbf{E}_t \mathbf{E}_t^\top$
  (resp. $\sum_{t=1}^T \mathbf{E}_t^\top \mathbf{E}_t$).
* **Repair**: `MatrixAssumptionM3` (`MatrixRates.lean`) uses the intended scaling $\frac{1}{d_{3-k} T} \sum_{t=1}^T$.
* **Minor typographical/index corrections in `main.tex` (`arXiv:2405.07294v1`)**:
  * `main.tex:589` (`(M4)`): $d^{\alpha_{k,r_k} - \alpha_{k,1}}$ lacks subscript $k$ (intended $d_k^{\alpha_{k,r_k} - \alpha_{k,1}}$).
  * `main.tex:600–601`: writes $\alpha_{1,1} = \alpha_{2,2} = 1$ instead of $\alpha_{1,1} = \alpha_{2,1} = 1$ for the strongest factors.
  * `main.tex:625` (eq. (3.10)): $d^{\alpha_{k,r_k} - \alpha_{k,j}} / \log(d_k)$ lacks subscript $k$ on $d$.
  * `main.tex:630`: $c_{2,j}$ prints double minus $d_1^{1 - -\alpha_{1,1}}$ instead of $d_1^{1 - \alpha_{1,1}}$.
  * `main.tex:1110–1111`: the unnormalized quotient sets $(\mathbf{S}_{11,1})_{jj} = C d^{\alpha_j}$
    and drops $C$ from the denominator/perturbation terms in $\log(C) + \log(R_s)$ (the formalized proof normalizes each subterm by $C$, using $R_s = 1 + ((\hat{\mathbf{S}}_n)_{jj}/d_n^{\alpha_j} - C)/C$).
  * `main.tex:1243–1248`: inner summation writes $\sum_{i=1}^{r_1} d_2^{\alpha_{2,i}} f_{tji}^2$ instead of $\sum_{i=1}^{r_2} d_2^{\alpha_{2,i}} f_{tji}^2$.
  * `main.tex:1284, 1288`: prints $[\mathrm{tr}(\hat{\mathbf{S}}_1) + \mathrm{tr}(\hat{\mathbf{S}}_1)]/2$ instead of $[\mathrm{tr}(\hat{\mathbf{S}}_1) + \mathrm{tr}(\hat{\mathbf{S}}_2)]/2$.
  * `main.tex:1332, 1334`: writes $\alpha_{1,j} = \log((\hat{\mathbf{S}}_1)_{jj}/\hat{g}_2)/\log(d_1)$ instead of $\hat{\alpha}_{1,j} = \dots$, and omits subscript $1$ on $d^{\alpha_{1,j}}$.

---

### 4. Theorem 3 (`thm:matrix_consistency`, `main.tex:624–631, 1252, 1299, 1344, 1354–1358`): Non-vanishing $c_{k,j}$ when $\alpha_{k,1} < 1$, omitted $T_n^{-1/2}$, and dropped trace-ratio error in eq. (3.10)

* **Part A — Divergence of stated $c_{k,j}$ when $\alpha_{k,1} < 1$ (`main.tex:629–630`)**:
  In Theorem 3 (`main.tex:629–630`), eq. (3.10) asserts $c_{1,j} = o(1)$ and $c_{2,j} = o(1)$
  under `(M1)`–`(M5)` and `(IC)`, where
  $$c_{1,j} := d_1^{\alpha_{1,1}/2 - \alpha_{1,j}} d_2^{(1-\alpha_{2,1})/2}\left(1 + \frac{d_1}{d_2 T}\right)^{1/2} + d_1^{-\alpha_{1,j}} d_2^{1-\alpha_{2,1}}\left(1 + \frac{d_1}{d_2 T}\right).$$
  Because `(M5)` allows $\alpha_{k,1} \in [1/2, 1)$ (not only $\alpha_{k,1} = 1$), the first term of
  $c_{1,j}$ carries a positive power $d_1^{\alpha_{1,1}/2 - \alpha_{1,j}} d_2^{(1-\alpha_{2,1})/2}$
  even for $j = r_1$ when $\alpha_{1,r_1} = \alpha_{1,1}/2$ (or slightly larger) and $\alpha_{2,1} < 1$,
  causing $c_{1,j} \to +\infty$ while `(M1)`–`(M5)` and `(IC)` all hold.
  * **Verified counterexample (`Papers/arxiv-2405.07294/MatrixSharpness.lean`)**:
    `erratum4Model` (with $d_1 = d_2 = T_n = n + 4$, $\alpha_{k,1} = 3/4$, $\alpha_{k,2} = 7/16$,
    $C_{k,j} = 1$) satisfies `(M1)`–`(M5)` and `(IC)` (`erratum4Model_assumptions`), yet
    `matrixRateC1` diverges to $+\infty$ and both `matrixRateC1` and `matrixRateC2` fail to converge
    to $0$ (`thm_matrix_rateC_not_tendsto_zero`).
* **Part B — Omitted $T_n^{-1/2}$ variance rate and dropped $-\log(\hat{g}_{3-k}/g_{3-k})/\log d_k$ trace-ratio term in eq. (3.10) (`main.tex:624–631, 1252, 1299, 1344, 1354–1358`)**:
  1. In `main.tex:1252, 1299, 1344`, the variance expansion of
     $T^{-1}\sum_{t=1}^T \sum_{i=1}^{r_2} d_2^{\alpha_{2,i}} f_{tji}^2$ scales each summand's
     variance by $d_2^{\alpha_{2,i}}$ instead of $d_2^{2\alpha_{2,i}}$, falsely suppressing the
     diagonal factor fluctuation from $O_{\mathbb{P}}(T_n^{-1/2})$ to
     $O_{\mathbb{P}}(d_2^{-\alpha_{2,1}/2} T_n^{-1/2})$ and omitting $T_n^{-1/2}$ from eq. (3.10).
  2. In `main.tex:1354–1358`, when $C = 1$, the substitution $1 + r_s^{(1)}$ omits the
     denominator $\hat{g}_2 / g_2$ (`-\log(\hat{g}_2/g_2)/\log d_1`), dropping the mode-2 trace
     cross/noise rate $\tilde{c}_{2,1}(n)$, $T_n^{-1/2}$, and the quadratic mode-2 alignment
     remainder $d_{2,n}^{2(\alpha_{2,r_2}-\alpha_{2,1})}$ (symmetrically for mode 2).
  * **Verified counterexamples (`Papers/arxiv-2405.07294/MatrixRateCounterexamples.lean`)**:
    `erratum4TModel` (with $d_{1,n} = d_{2,n} = (n + 4)^4$, $T_n = n + 4$, $\alpha_1 = \alpha_2 =
    (1, 3/4)$, $C_{k,j} = 1$, $\mathbf{E}_t = \mathbf{0}$, $\hat{\mathbf{Q}}_k = \mathbf{Q}_k$,
    and short-memory 2-tap MA(1) causal Rademacher factors `twoTapProcess rademacherArrayProd22`)
    satisfies `(M1)`–`(M5)`, `(IC)`, `HasMatrixFactorSqRate`, strict
    $\alpha_{k,r_k} > \alpha_{k,1}/2$, $C_{k,j} = 1$, and $c_{k,j} = o(1)$
    (`erratum4TModel_assumptions`), yet refutes literal eq. (3.10) without $T_n^{-1/2}$ in both
    single-rate (`thm_matrix_improved_rate_without_T_sqrt_counterexample`) and literal `∃ U V`
    (`thm_matrix_improved_rate_without_T_sqrt_part2_counterexample`) forms under standard Lean
    axioms.
* **Sharp repairs (`Papers/arxiv-2405.07294/MatrixModel.lean`, `MatrixRates.lean`, `MatrixConsistency.lean`)**:
  1. Sharp diagonal cross-and-noise rates `matrixSharpRateC1` and `matrixSharpRateC2`
     ($\tilde{c}_{k,j}$) replace the numerator exponent $\alpha_{k,1}/2 - \alpha_{k,j}$ in the first
     term by $-\alpha_{k,j}/2$, matching the exact diagonal bound derived in
     `matrixS12_add_matrixS21_mode1_diag_sharp_le` (`MatrixModel.lean`).
  2. `matrixSharpRateC1_tendsto_zero_raw` / `MatrixFactorModelSeq.sharpRateC1_tendsto_zero` /
     `sharpRateC2_tendsto_zero` prove $\tilde{c}_{k,j}(n) \to 0$ unconditionally under `(M1)` and
     `(M5)` alone.
  3. `trace_matrixS11_align_abs_le` (`MatrixModel.lean`), `isLittleOInProb_matrix_alignment_trace`,
     and `lem_g2_ratio_decomposition` (`MatrixConsistency.lean`) power
     `thm_matrix_improved_rate_mode1` and `thm_matrix_improved_rate_mode2`, proving the sharp
     unconditional Theorem 3 Part 2 rates in terms of $\tilde{c}_{1,j}(n) + \tilde{c}_{2,1}(n) +
     T_n^{-1/2}$ (symmetrically for mode 2) and the alignment + quadratic trace-estimator remainder
     $d_{1,n}^{\alpha_{1,r_1} - \alpha_{1,j}} + d_{2,n}^{2(\alpha_{2,r_2} - \alpha_{2,1})}$
     (symmetrically for mode 2).
