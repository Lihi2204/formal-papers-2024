# Formalization of *How to measure multidimensional variation?* (`arXiv:2411.19529v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gennaro Auricchio, Paolo Giudici, and Giuseppe Toscani,
*How to measure multidimensional variation?* (`arXiv:2411.19529v1`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing compiled Sections 1–5
of Gennaro Auricchio, Paolo Giudici, and Giuseppe Toscani, *How to measure multidimensional
variation?* (`arXiv:2411.19529v1`, `arxiv_MCV.tex`, submitted `2024-11-29`). All `%`-commented
draft remarks and post-`\end{document}` material are excluded. Each entry includes a compiling
Lean 4 counterexample on canonical distributions or positive-definite matrices and a proved repair.

---

### Note 1: Univariate Gaussian Gini Factor (Section 1, `line 172`)

- **Compiled source**: `arxiv_MCV.tex`, `lines 168–173`. For
  $\mu = \mathcal{N}(m, \sigma)$ (mean $m > 0$, standard deviation $\sigma > 0$), the paper states
  $$G(\mu) = \frac{1}{2|m|}\int_{\mathbb{R}}\int_{\mathbb{R}} |x - y|\,\mu(dx)\,\mu(dy) = \frac{2}{\sqrt{\pi}}\frac{\sigma}{|m|}.$$
- **Note**: For independent $X, Y \sim \mathcal{N}(m, \sigma^2)$, the difference satisfies
  $X - Y \sim \mathcal{N}(0, 2\sigma^2)$, so $\mathbb{E}[|X - Y|] = \sqrt{2\sigma^2}\sqrt{2/\pi} = \frac{2\sigma}{\sqrt{\pi}}$. Dividing by $2|m|$ cancels the factor $2$ and gives $G(\mu) = \frac{1}{\sqrt{\pi}}\frac{\sigma}{|m|}$.
- **Lean counterexample**: `Papers.arxiv_2411_19529.erratum_gaussianReal_univGini_printed_ne` in [`Papers/arxiv_2411_19529/Basic.lean`](Papers/arxiv_2411_19529/Basic.lean) proves `univGini (gaussianReal 1 1) ≠ (2 / Real.sqrt Real.pi) * univCV (gaussianReal 1 1)`.
- **Formalized statement**: `Papers.arxiv_2411_19529.gaussianReal_univGini_eq` in [`Papers/arxiv_2411_19529/Basic.lean`](Papers/arxiv_2411_19529/Basic.lean) proves `univGini (gaussianReal m v) = (1 / Real.sqrt Real.pi) * (Real.sqrt (v : ℝ) / |m|)` for all `m ≠ 0` and `v : ℝ≥0`.

---

### Note 2: Whitening Transpose Convention & ZCA-cor Inverse Square Root (Section 2.1, `lines 325, 327, 355`)

#### 2(a). Covariance matrix and whitening condition under linear map `W`

- **Compiled source**: `arxiv_MCV.tex`, Section 2.1, eq. (5) (`lines 325–331`). The text writes that $\mathbf{Y} = W\mathbf{X}$ has covariance $W^T \Sigma W$ and defines $W$ as a whitening matrix by $W^T \Sigma W = \mathrm{Id}$, equating this with $W^T W = \Sigma^{-1}$.
- **Note**: Under left multiplication $\mathbf{Y} = W\mathbf{X}$, covariance transforms by $W \Sigma W^T$ (not $W^T \Sigma W$). Thus whitening requires $W \Sigma W^T = I$, which for invertible square matrices is equivalent to $W^T W = \Sigma^{-1}$, whereas $W^T \Sigma W$ need not equal $I$ when $W$ is non-symmetric.
- **Lean counterexample**: `Papers.arxiv_2411_19529.erratum_whitening_transpose_convention` in [`Papers/arxiv_2411_19529/Basic.lean`](Papers/arxiv_2411_19529/Basic.lean) constructs `S = Matrix.diagonal ![1, 4]` and `W = ![![0, 1/2], ![1, 0]]`, proving `S.PosDef`, `Matrix.IsWhiteningMatrix S W` (`W * S * Wᵀ = 1`), `Wᵀ * W = S⁻¹`, and `Wᵀ * S * W ≠ 1`.
- **Amended statements**: `covMatrix_map_linear` (`TauCeti.covMatrix (μ.map A.toEuclideanLin) = A * TauCeti.covMatrix μ * Aᵀ`) and `mahalanobisForm_eq_norm_sq_whitening` in [`Papers/arxiv_2411_19529/Basic.lean`](Papers/arxiv_2411_19529/Basic.lean).

#### 2(b). Missing exponent `-1/2` in the ZCA-cor spectral formula

- **Compiled source**: `arxiv_MCV.tex`, Section 2.1, eq. (6) (`lines 353–362`), printing
  $$W_\mu^{ZCA} = P^{-1/2} V^{-1/2} = G^T \Theta G V^{-1/2},$$
  where $V$ is the diagonal variance matrix and $P = G^T \Theta G$ is an orthogonal eigendecomposition of the correlation matrix $P$.
- **Note**: Because $P = G^T \Theta G$, its inverse square root is $P^{-1/2} = G^T \Theta^{-1/2} G$, not $G^T \Theta G = P$. Omitting the exponent $-1/2$ yields $P V^{-1/2} \ne P^{-1/2} V^{-1/2}$ whenever $P \ne I$.
- **Lean counterexample**: `Papers.arxiv_2411_19529.erratum_zcaCorr_formula_missing_inv_sqrt` in [`Papers/arxiv_2411_19529/Basic.lean`](Papers/arxiv_2411_19529/Basic.lean) proves that for the positive-definite matrix `S = ![![4, 2], ![2, 2]]` and *every* `G ∈ Matrix.orthogonalGroup (Fin 2) ℝ` and diagonal `Θ` satisfying `Matrix.covToCorr S = Gᵀ * Θ * G`, `Gᵀ * Θ * G * Matrix.varDiagInvSqrt S ≠ Matrix.zcaCorrWhiten S`.
- **Amended theory**: `Matrix.zcaCorrWhiten` (`PaperLib.Statistics.Whitening.Procedures`) and scale stability `covToCorr_diagonal_conj`, `zcaCorrWhiten_scale_stable` in [`Papers/arxiv_2411_19529/Basic.lean`](Papers/arxiv_2411_19529/Basic.lean).

---

### Note 3: Albert–Zhang Denominator Exponent & Section 5.3 Calculations (Section 2.2 `line 401`; Section 5.3 `lines 1183, 1185, 1191, 1238`)

#### 3(a). Missing square on `mᵀ m` in equation (10)

- **Compiled source**: `arxiv_MCV.tex`, Section 2.2, eq. (10) (`lines 399–402`), defining
  $$\gamma_{AZ}(\mu) := \sqrt{\frac{\bm^T \Sigma \bm}{\bm^T \bm}}.$$
- **Note**: As confirmed by Section 5.3 (`lines 1163, 1191, 1204, 1238, 1255`), the intended Albert–Zhang coefficient has $(\bm^T \bm)^2$ in the denominator: $\sqrt{\bm^T \Sigma \bm / (\bm^T \bm)^2}$. With only $\bm^T \bm$ in the denominator, the univariate specialization reduces to $\sigma$ rather than $\sigma/|m|$, violating coherence (`lines 446, 1161`).
- **Lean counterexample**: `Papers.arxiv_2411_19529.erratum_mcvAZPrinted_not_coherent` in [`Papers/arxiv_2411_19529/Properties.lean`](Papers/arxiv_2411_19529/Properties.lean) proves `¬ IsCoherent (fun _ μ ↦ mcvAZPrinted μ)` using `(twoPointMeasure 1 3).map fin1Equiv.symm` (`mcvAZPrinted = 1 ≠ 1/2 = univCV`).
- **Formalized statement**: `mcvAZ` and `mcvAZ_coherent` in [`Papers/arxiv_2411_19529/Properties.lean`](Papers/arxiv_2411_19529/Properties.lean) prove coherence for the canonical formula `√(⟪m, Σ m⟫ / ‖m‖ ^ 4)`.

#### 3(b). Section 5.3 numerical and display discrepancies

- **Compiled source**: `arxiv_MCV.tex`, `lines 1175–1193` and `line 1238`. For $\bm = (1, 0.1)$ and $\Sigma = \mathrm{diag}(1, 100)$, `line 1183` writes $\gamma_{AZ}(\mathbf{X}) = 2/(1.001)^2$, `line 1185` chooses shift $\mathbf{c} = (0, 0.99)$ claiming $\bm + \mathbf{c} = (1, 1)$, and `line 1191` evaluates $\gamma_{AZ}(\mathbf{X} + \mathbf{c}) = 101/4$. In addition, `line 1238` prints $\gamma_{AZ}(\mu^{(n)}) = \frac{\sigma}{\sqrt{n}|m|} = 0$ for every $n$.
- **Note**: With $\bm = (1, 0.1)$ and $\Sigma = \mathrm{diag}(1, 100)$, $\bm^T \bm = 1.01$ and $\bm^T \Sigma \bm = 2$, so $\gamma_{AZ}(\mathbf{X}) = \sqrt{2}/1.01$ (rather than $2/(1.001)^2$). Reaching $(1, 1)$ requires $\mathbf{c} = (0, 0.9)$ (whereas $(0, 0.99)$ yields $(1, 1.09)$), and at $(1, 1)$, $\gamma_{AZ} = \sqrt{101/4} = \sqrt{101}/2$ (rather than $101/4$). On `line 1238`, $\frac{\sigma}{\sqrt{n}|m|} > 0$ for each finite $n$ and tends to $0$ as $n \to \infty$.
- **Lean verification**: `Papers.arxiv_2411_19529.erratum_mcvAZ_example_values` in [`Papers/arxiv_2411_19529/Properties.lean`](Papers/arxiv_2411_19529/Properties.lean) verifies all five exact equalities and inequalities; `mcvAZ_not_isRisingTide` and `mcvAZ_not_isDimensionStable` in [`Papers/arxiv_2411_19529/ClassicalMCVs.lean`](Papers/arxiv_2411_19529/ClassicalMCVs.lean) prove the underlying properties with the corrected shift `(0, 0.9)` and exact values.

---

### Note 4: Influence Function of `G_2` (Section 4.1, `line 832`)

- **Compiled source**: `arxiv_MCV.tex`, `lines 821–837`, printing
  $$IF_{G_2}(x; \mu) := \frac{\sqrt{n}}{2(\bm^T \Sigma^{-1} \bm)^{3/2}} \Big((\bm^T \Sigma^{-1} \bm)^2 - 2\bm^T \Sigma^{-1} (\bx - \bm)\Big).$$
- **Note**: Writing $a = \bm^T \Sigma^{-1}\bm$ and $b = (\bx-\bm)^T \Sigma^{-1}\bm$, differentiating $G_2((1-\varepsilon)\mu + \varepsilon \delta_{\bx})$ at $\varepsilon = 0^+$ via Sherman–Morrison inversion of $\Sigma_\varepsilon = (1-\varepsilon)\Sigma + \varepsilon(1-\varepsilon)(\bx-\bm)(\bx-\bm)^T$ yields
  $$\frac{\sqrt{n}}{2 a^{3/2}}\,(b^2 - 2b - a).$$
  The printed formula omits the factor $b^2 = \big((\bx-\bm)^T \Sigma^{-1}\bm\big)^2$ and replaces $-a$ by $+a^2$, which gives the opposite sign even at $\bx = \bm$.
- **Lean counterexample**: `Papers.arxiv_2411_19529.erratum_influenceFunction_giniMCV_printed_ne` in [`Papers/arxiv_2411_19529/GiniInfluence.lean`](Papers/arxiv_2411_19529/GiniInfluence.lean) evaluates `derivWithin (fun ε ↦ giniMCV (contaminate μ x ε)) (Set.Ici 0) 0` on `μ = (twoPointMeasure 0 2).map fin1Equiv.symm` at `x = meanVec μ`, yielding `-(1 / 2)` whereas the printed expression evaluates to `1 / 2`.
- **Formalized statement**: `Papers.arxiv_2411_19529.giniMCV_influenceFunction_hasDerivWithinAt` in [`Papers/arxiv_2411_19529/GiniInfluence.lean`](Papers/arxiv_2411_19529/GiniInfluence.lean) establishes the exact right-hand derivative `HasDerivWithinAt` on `Set.Ici 0` for every regular `μ` and `x`.

---

### Note 5: Limit Value and Missing Divergence Hypothesis for Van Valen's `mcvVV` (Section 5.2, Theorem 5, `lines 1128–1155`)

- **Compiled source**: `arxiv_MCV.tex`, `lines 1128–1155`, asserting that for every consistent independent sequence $\mu^{(n)}$ as in Definition 6 whose marginal CVs converge to $L$, $\lim_{n\to\infty}\gamma_{VV}(\mu^{(n)}) = \sqrt{L}$ (writing $(L \mp \epsilon)(m_n^{(n)})^2 \le (\sigma_{n,n}^{(n)})^2$ in `line 1141`).
- **Note**:
  1. *Limit exponent*: Because $\sigma_{n,n}^{(n)} / |m_n^{(n)}| \to L$, the squared ratio satisfies $(\sigma_{n,n}^{(n)})^2 / (m_n^{(n)})^2 \to L^2$, so the ratio $\frac{\sum_{i=1}^n \sigma_i^2}{\sum_{i=1}^n m_i^2}$ tends to $L^2$ (when it converges) and its square root $\gamma_{VV}(\mu^{(n)})$ tends to $L$, not $\sqrt{L}$.
  2. *Missing divergence condition*: Even with target limit $L$, the Stolz–Cesàro ratio $\frac{\sum_{i=1}^n \sigma_i^2}{\sum_{i=1}^n m_i^2}$ need not converge to $L^2$ when $\sum_{i=1}^\infty m_i^2 < \infty$, because the initial coordinates retain non-vanishing weight.
- **Lean counterexamples** (both in [`Papers/arxiv_2411_19529/ClassicalMCVs.lean`](Papers/arxiv_2411_19529/ClassicalMCVs.lean)):
  1. `erratum_mcvVV_printed_limit_ne`: constant i.i.d. marginals `twoPointMeasure (-1) 3` satisfy all dimension-stability hypotheses with `L = 2` and `mcvVV (μ n) → 2 ≠ √2`.
  2. `erratum_mcvVV_not_isDimensionStable`: `ν 0 = twoPointMeasure (-1) 3` (`m₀ = 1, σ₀ = 2`) and `ν (k + 1) = twoPointMeasure 0 ((1 / 2 : ℝ) ^ k)` (`m_k = σ_k = 2^(-k)` for `k ≥ 1`) satisfy all hypotheses with marginal CVs tending to `1`, while `mcvVV (μ n) → √(13 / 4) = √13 / 2 ≠ 1`.
- **Formalized statement**: `Papers.arxiv_2411_19529.mcvVV_tendsto_of_sum_mean_sq_atTop` in [`Papers/arxiv_2411_19529/ClassicalMCVs.lean`](Papers/arxiv_2411_19529/ClassicalMCVs.lean) proves `Tendsto (fun n ↦ mcvVV (μ n)) atTop (𝓝 L)` under the added hypothesis `Tendsto (fun n ↦ ∑ i : Fin (n + 1), (meanVec (μ n) i) ^ 2) atTop atTop` (for both `L > 0` and `L = 0`).

---

### Note 6: Unconditional Dimension Stability of `\sqrt{n}\,\gamma_{AZ}` and `\sqrt{n}\,\gamma_R` (Section 5.3, Remark, `lines 1244–1279`)

- **Compiled source**: `arxiv_MCV.tex`, `lines 1244–1279`, stating that $\sqrt{n}\,\gamma_{AZ}$ and $\sqrt{n}\,\gamma_R$ are dimension stable for every sequence satisfying Definition 6.
- **Note**: In $\sqrt{n}\,\gamma_{AZ}(\mu^{(n)}) = \sqrt{\frac{n^{-1}\sum_{i=1}^n m_i^2 \sigma_i^2}{(n^{-1}\sum_{i=1}^n m_i^2)^2}}$ and $\sqrt{n}\,\gamma_R(\mu^{(n)}) = \sqrt{\frac{(\prod_{i=1}^n \sigma_i^2)^{1/n}}{n^{-1}\sum_{i=1}^n m_i^2}}$, convergence of the marginal ratios $\sigma_i/|m_i| \to L$ does not constrain the weights $m_i^2$ (for $\gamma_{AZ}$) or ensure equality between geometric and arithmetic means (for $\gamma_R$) when $m_i^2$ oscillates.
- **Lean counterexamples** (both in [`Papers/arxiv_2411_19529/ClassicalMCVs.lean`](Papers/arxiv_2411_19529/ClassicalMCVs.lean)): `erratum_sqrt_card_mcvAZ_not_isDimensionStable` and `erratum_sqrt_card_mcvR_not_isDimensionStable` build a consistent independent sequence with alternating marginals `twoPointMeasure 0 2` (even coordinates) and `twoPointMeasure 0 4` (odd coordinates). Every marginal has `CV = 1`, yet `√(n + 1) * mcvAZ (μ n) → √(34 / 25) ≠ 1` and `√(n + 1) * mcvR (μ n) → √(4 / 5) ≠ 1`.
- **Amended statements**: `sqrt_card_mcvAZ_tendsto_of_mean_sq_tendsto` and `sqrt_card_mcvR_tendsto_of_mean_sq_tendsto` in [`Papers/arxiv_2411_19529/ClassicalMCVs.lean`](Papers/arxiv_2411_19529/ClassicalMCVs.lean) prove convergence to `L` (for both `L > 0` and `L = 0`) under the additional assumption `(meanVec (μ n) (Fin.last n)) ^ 2 → M2` with `0 < M2`.

---

### Note 7: Cloning Failure and Unguarded Lower Bound for Toscani's `T` Coefficient `\mathcal{G}` (Section 5.4, `lines 1289, 1303–1312, 1345–1377`)

#### 7(a). Failure of the cloning property

- **Compiled source**: `arxiv_MCV.tex`, `line 1289`, asserting that $\mathcal{G}$ satisfies the cloning property.
- **Note**: Because $\mathcal{G}(\mu)$ integrates the $L^1$ Euclidean norm $\|(W\bx - W\by)\|_2$ (rather than the $L^2$ squared norm as in $G_2$), cloning a distribution replaces $|x_1 - y_1|$ by $\sqrt{|x_1 - y_1|^2 + |x_2 - y_2|^2}$, whose expectation divided by $\sqrt{2}$ does not agree with $\mathbb{E}|x_1 - y_1|$ in general.
- **Lean counterexample**: `Papers.arxiv_2411_19529.tCoeff_not_isCloning` in [`Papers/arxiv_2411_19529/TCoeff.lean`](Papers/arxiv_2411_19529/TCoeff.lean) uses `μ = (twoPointMeasure 1 3).map fin1Equiv.symm`: `tCoeff_twoPoint_1_3` evaluates $\mathcal{G}(\mu) = 1 / (2\sqrt{2})$, whereas `tCoeff_cloneMeasure_twoPoint_1_3` evaluates $\mathcal{G}(\text{clone}(\mu)) = (2 + \sqrt{2}) / 8 \ne 1 / (2\sqrt{2})$.

#### 7(b). Missing uniform third-moment bound in the lower comparison bound

- **Compiled source**: `arxiv_MCV.tex`, `lines 1303–1312` and `lines 1345–1377`, claiming that for every consistent independent sequence $\mu^{(n)} \in \mathcal{P}_3(\mathbb{R}^n)$ as in Definition 6, there exists a constant $c$ such that
  $$c\sqrt{n}\,\gamma_{VN}(\mu^{(n)}) \le \mathcal{G}(\mu^{(n)}) \le \sqrt{n}\,\gamma_{VN}(\mu^{(n)}).$$
- **Note**: The proof defines $c := 1/(4K_3)$ (`line 1369`) from the coordinate third central moment $K_3 = \int |x_i^* - m_i^*|^3\,\mu^*(d\mathbf{x}^*)$ of the whitened measure. Even when each $\mu^{(n)}$ belongs to $\mathcal{P}_3(\mathbb{R}^n)$ and marginal CVs converge (even identically equal to $1$), the standardized third central moments $K_{3,k}$ may diverge as $k \to \infty$, driving $\mathcal{G}(\mu^{(n)}) / (\sqrt{n}\,\gamma_{VN}(\mu^{(n)})) \to 0$. (In addition, connecting `line 1375` back to `line 1285` introduces the factor $1/\sqrt{2}$ relative to $\gamma_{VN}$, giving $1/(4\sqrt{2}\,K)$ rather than $1/(4K)$.)
- **Lean counterexamples**: `tailSpikeMeasure`, `erratum_tCoeff_per_sequence_lower_bound_false`, and `erratum_tCoeff_lower_bound_false` in [`Papers/arxiv_2411_19529/TCoeff.lean`](Papers/arxiv_2411_19529/TCoeff.lean). With marginal `tailSpikeMeasure (2 ^ (j + 1))` on coordinate `j` (`mean = 1`, `variance = 1`, `CV = 1`, finite all moments hence `MemLp id 3`), the sequence `tailSpikeSeq` satisfies every hypothesis of Definition 6 and $\mu^{(n)} \in \mathcal{P}_3(\mathbb{R}^n)$ with $\sqrt{n+1}\,\gamma_{VN}(\mu^{(n)}) = 1$, yet $\mathcal{G}(\mu^{(n)}) < \sqrt{2}/\sqrt{n+1} \to 0$, giving a counterexample to both a uniform `c > 0` across sequences and even a per-sequence `c > 0`.
- **Amended theorems**: `tCoeff_ge_of_whitenZCA_third_moment_le` and `tCoeff_sequence_sandwich_of_third_moment_le` in [`Papers/arxiv_2411_19529/TCoeff.lean`](Papers/arxiv_2411_19529/TCoeff.lean) prove
  $$\frac{1}{4\sqrt{2}\,K}\sqrt{n+1}\,\gamma_{VN}(\mu^{(n)}) \le \mathcal{G}(\mu^{(n)}) \le \sqrt{n+1}\,\gamma_{VN}(\mu^{(n)})$$
  for all $n$ whenever the standardized coordinate third central moments are uniformly bounded by $K > 0$.

## Source & Attribution

- **Title**: How to measure multidimensional variation?
- **Authors**: Gennaro Auricchio, Paolo Giudici, and Giuseppe Toscani
- **Copyright**: Copyright © 2024 Gennaro Auricchio, Paolo Giudici, and Giuseppe Toscani
  (retained under the Creative Commons Attribution 4.0 International license; no separate
  copyright line appears in the compiled LaTeX source).
- **Source**: [https://arxiv.org/abs/2411.19529v1](https://arxiv.org/abs/2411.19529v1)
  (`arXiv:2411.19529v1`, submitted `2024-11-29`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source preprint and these adapted files are provided without
  warranties of any kind, express or implied (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: `Papers/arxiv_2411_19529/*.lean` and `README.md` are an
  AI-generated Lean 4 formalization adapted from the source preprint. Mathematical definitions,
  propositions, theorems, corollaries, and proofs from Sections 1–5 are translated into Lean 4 and
  mechanized on canonical probability, Euclidean, and matrix types, with seven documented statement
  discrepancies refuted by explicit counterexamples and paired with proved repairs.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

## Scope

- **Covered mathematical content**: Every mathematical definition, lemma, proposition, theorem, and
  corollary in `arxiv_MCV.tex` (`lines 124–1382`, Sections 1–5,
  stopping strictly at `\end{document}` on `line 1526` and excluding `%`-commented draft blocks).
  Section 6 (`Simulation studies` and `Computational complexity`, `lines 1383–1496`) consists
  solely of Monte Carlo numerical simulation plots and Python runtime remarks with no formal
  mathematical claims.
- **Documented statement discrepancies (`Notes 1–7`)**: Seven discrepancies in the compiled
  source (affecting the Gaussian Gini constant, whitening transpose and $\Theta^{-1/2}$ formulas,
  the Albert–Zhang exponent and Section 5.3 arithmetic, the $G_2$ influence function, Van Valen
  and $\sqrt{n}\,\gamma_R/\sqrt{n}\,\gamma_{AZ}$ dimension stability, and cloning and the
  lower bound for Toscani's $\mathcal{G}$) are counterexampled and repaired in
  `## Formalization Notes`.

## Section-to-Module Map

| Source Section (`arxiv_MCV.tex`) | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 1 (`lines 124–286`): Univariate CV & Gini indices | [`Papers/arxiv_2411_19529/Basic.lean`](Papers/arxiv_2411_19529/Basic.lean) | `univCV`, `univGini`, `univGini2`, `univGini2_eq_univCV`, `gaussianReal_univCV_eq`, `gaussianReal_univGini_eq`, `erratum_gaussianReal_univGini_printed_ne` (`Note 1`) |
| Section 2.1 (`lines 288–370`): Whitening & ZCA-cor scale stability | [`Papers/arxiv_2411_19529/Basic.lean`](Papers/arxiv_2411_19529/Basic.lean) | `meanVec`, `covMatrix_map_linear`, `covMatrix_map_add_const`, `mahalanobisForm_eq_norm_sq_whitening`, `covToCorr_diagonal_conj`, `zcaCorrWhiten_scale_stable`, `erratum_whitening_transpose_convention`, `erratum_zcaCorr_formula_missing_inv_sqrt` (`Note 2`) |
| Section 2.2 (`lines 372–404`): Four classical MCVs | [`Papers/arxiv_2411_19529/Properties.lean`](Papers/arxiv_2411_19529/Properties.lean) | `IsRegular`, `IsRegularLp`, `mcvVN`, `mcvR`, `mcvVV`, `mcvAZ`, `mcvAZPrinted`, `giniMCV`, `giniLp`, `tCoeff`, `erratum_mcvAZPrinted_not_coherent` (`Note 3(a)`) |
| Section 3 (`lines 408–585`): Axiomatic properties | [`Papers/arxiv_2411_19529/Properties.lean`](Papers/arxiv_2411_19529/Properties.lean), [`Papers/arxiv_2411_19529/GiniMCV.lean`](Papers/arxiv_2411_19529/GiniMCV.lean) | `IsCoherent`, `IsScaleInvariant`, `IsSUF`, `IsRisingTide`, `IsCloning`, `IsDimensionStable`, `IsScaleInvariant.eq_zcaCorrWhiten`, `inner_whitening_nonneg_iff`, `mcv{VN,R,VV,AZ}_coherent` |
| Section 4.1 (`lines 587–818`): Squared Gini index $G_2$ | [`Papers/arxiv_2411_19529/GiniMCV.lean`](Papers/arxiv_2411_19529/GiniMCV.lean) | `giniMCV_eq_sqrt_card_mul_mcvVN`, all six properties for $G_2$, `inf_univCV_whitenZCA_le_giniMCV`, `giniMCV_le_sup_univCV_whitenZCA`, `giniMCV_replace_principalComponents`, `mcvVN_not_cor1`, `mcvVN_not_isCloning`, `mcvVN_not_isDimensionStable` |
| Section 4.1 (`lines 821–837`): Influence function of $G_2$ | [`Papers/arxiv_2411_19529/GiniInfluence.lean`](Papers/arxiv_2411_19529/GiniInfluence.lean) | `contaminate`, `covMatrix_contaminate_inv`, `mahalanobisForm_contaminate_meanVec`, `giniMCV_influenceFunction_hasDerivWithinAt`, `erratum_influenceFunction_giniMCV_printed_ne` (`Note 4`) |
| Section 4.2 (`lines 852–967`): Generalized $L^q$ Gini index $G_q$ | [`Papers/arxiv_2411_19529/LpGini.lean`](Papers/arxiv_2411_19529/LpGini.lean) | `principalComponent`, `giniLp_fin1_eq_univCV_iff`, failures for $q \ne 2$ (`not_isCoherent`, `not_isDimensionStable`, `not_isSUF`, `not_isScaleInvariant`), `giniLp_map_diagonal`, `giniLp_isCloning`, `tendsto_giniLp_atTop` |
| Section 5.1 (`lines 979–1081`): Reyment's $\gamma_R$ | [`Papers/arxiv_2411_19529/ClassicalMCVs.lean`](Papers/arxiv_2411_19529/ClassicalMCVs.lean) | `mcvR_not_isScaleInvariant`, `mcvR_cloneMeasure_eq`, `mcvR_not_isCloning`, `mcvR_not_isRisingTide`, `mcvR_not_isSUF`, `mcvR_not_isDimensionStable` |
| Section 5.2 (`lines 1085–1155`): Van Valen's $\gamma_{VV}$ | [`Papers/arxiv_2411_19529/ClassicalMCVs.lean`](Papers/arxiv_2411_19529/ClassicalMCVs.lean) | `mcvVV_not_isScaleInvariant`, `mcvVV_isCloning`, `mcvVV_not_isRisingTide`, `mcvVV_not_isSUF`, `erratum_mcvVV_printed_limit_ne`, `erratum_mcvVV_not_isDimensionStable`, `mcvVV_tendsto_of_sum_mean_sq_atTop` (`Note 5`) |
| Section 5.3 (`lines 1159–1279`): Albert–Zhang's $\gamma_{AZ}$ & $\sqrt{n}$-corrections | [`Papers/arxiv_2411_19529/Properties.lean`](Papers/arxiv_2411_19529/Properties.lean), [`Papers/arxiv_2411_19529/ClassicalMCVs.lean`](Papers/arxiv_2411_19529/ClassicalMCVs.lean) | `erratum_mcvAZ_example_values` (`Note 3(b)`), `mcvAZ_not_is{ScaleInvariant,RisingTide,Cloning,SUF,DimensionStable}`, `erratum_sqrt_card_mcv{AZ,R}_not_isDimensionStable`, `sqrt_card_mcv{AZ,R}_tendsto_of_mean_sq_tendsto` (`Note 6`) |
| Section 5.4 (`lines 1282–1382`): Toscani's $T$ coefficient $\mathcal{G}$ | [`Papers/arxiv_2411_19529/TCoeff.lean`](Papers/arxiv_2411_19529/TCoeff.lean) | `tCoeff_isScaleInvariant`, `tCoeff_isRisingTide`, `tCoeff_not_isCoherent`, `tCoeff_not_isCloning` (`Note 7(a)`), `tCoeff_le_sqrt_card_mul_mcvVN`, `erratum_tCoeff_lower_bound_false` (`Note 7(b)`), `tCoeff_ge_of_whitenZCA_third_moment_le`, `tCoeff_sequence_sandwich_of_third_moment_le` |

## Formalization Context

1. **Note 1 (Section 1, `line 172`)**: For $\mathcal{N}(m, \sigma^2)$ with $m \ne 0$, the univariate Gini index is $\frac{1}{\sqrt{\pi}}\frac{\sigma}{|m|}$ rather than $\frac{2}{\sqrt{\pi}}\frac{\sigma}{|m|}$.
2. **Note 2 (Section 2.1, `lines 325, 327, 355`)**: (a) $\mathrm{Cov}(W\mathbf{X}) = W \Sigma W^T$ rather than $W^T \Sigma W$; (b) ZCA-cor whitening is $G^T \Theta^{-1/2} G V^{-1/2}$ rather than $G^T \Theta G V^{-1/2}$.
3. **Note 3 (Section 2.2 eq. (10) `line 401`, Section 5.3 `lines 1183, 1185, 1191, 1238`)**: (a) eq. (10) omits the square on $\bm^T \bm$ in the denominator of $\gamma_{AZ}$; (b) the Section 5.3 rising-tide example misprints the shift $\mathbf{c} = (0, 0.99)$ (vs $(0, 0.9)$) and values $\gamma_{AZ}(\mathbf{X}) = \sqrt{2}/1.01$ and $\gamma_{AZ}(\mathbf{X}+\mathbf{c}) = \sqrt{101}/2$, and `line 1238` prints $= 0$ for every $n$ instead of $\to 0$.
4. **Note 4 (Section 4.1, `line 832`)**: $IF_{G_2}(x; \mu)$ omits $((\bx-\bm)^T \Sigma^{-1}\bm)^2$ and writes $+(\bm^T \Sigma^{-1}\bm)^2$ instead of $-\bm^T\Sigma^{-1}\bm$.
5. **Note 5 (Section 5.2, Theorem 5, `lines 1128–1155`)**: $\gamma_{VV}$ converges to $L$ (not $\sqrt{L}$) when marginal CVs tend to $L$, and requires $\sum_{i=1}^n m_i^2 \to \infty$ to prevent early terms from dominating.
6. **Note 6 (Section 5.3, Remark, `lines 1244–1279`)**: Neither $\sqrt{n}\,\gamma_{AZ}$ nor $\sqrt{n}\,\gamma_R$ is unconditionally dimension stable; convergence to $L$ requires stabilizing the marginal means (e.g., $(m_n^{(n)})^2 \to M_2 > 0$).
7. **Note 7 (Section 5.4, `lines 1289, 1303–1312, 1345–1377`)**: (a) Toscani's $\mathcal{G}$ does not satisfy the cloning property; (b) the lower bound $c\sqrt{n}\,\gamma_{VN} \le \mathcal{G}$ requires a uniform bound $K > 0$ on the standardized coordinate third central moments (giving $c = (4\sqrt{2}\,K)^{-1}$).

## Building & Checking

From the repository root:

```bash
lake build
lake exe axioms \
  --module Papers.arxiv_2411_19529.Basic \
  --module Papers.arxiv_2411_19529.Properties \
  --module Papers.arxiv_2411_19529.GiniMCV \
  --module Papers.arxiv_2411_19529.GiniInfluence \
  --module Papers.arxiv_2411_19529.LpGini \
  --module Papers.arxiv_2411_19529.ClassicalMCVs \
  --module Papers.arxiv_2411_19529.TCoeff
```
