# `arXiv:2404.00294v2` — Information Divergences and Likelihood Ratios of Poisson Processes and Point Patterns

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of Lasse Leskelä,
*Information divergences and likelihood ratios of Poisson processes and point patterns*
(`MemoWithLeftovers-v2.01-clean.tex`, `arXiv:2404.00294v2`), exported
via `Papers/arxiv-2404.00294.lean` (`'Papers.arxiv_2404_00294'`).

## Formalization Notes

Source file: `MemoWithLeftovers-v2.01-clean.tex` (`arXiv:2404.00294v2`,
Lasse Leskelä, *Information divergences and likelihood ratios of Poisson processes and point patterns*).

Each note below records the compiled TeX source location in `arXiv:2404.00294v2`, the mathematical
discrepancy, a compiling Lean 4 counterexample satisfying all remaining hypotheses of the source
statement, and the corresponding amended theorem proved under standard Lean axioms.

---

### Note 1 — Appendix C, Lemma C.2 (lines 3107–3132 of `arXiv:2404.00294v2`)

1. **Source location**: `MemoWithLeftovers-v2.01-clean.tex` (`arXiv:2404.00294v2`), Appendix C, Lemma C.2 (lines 3107–3132).
2. **Note**: For $t \ge 0$ satisfying $|t - 1| \ge c$ ($c > 0$), Lemma C.2 states $t + 1 \le C (\sqrt{t} - 1)^2$ with piecewise constant
   $$C = \begin{cases} \frac{2 - c}{(\sqrt{1 - c} - 1)^2}, & 0 < c \le 1, \\ \frac{2 + c}{(\sqrt{1 + c} - 1)^2}, & c > 1. \end{cases}$$
   At line 3128 (`0 < c ≤ 1`), from $r(t) \ge r(1 - c)$ on $[0, 1 - c]$ and $r(t) \ge r(1 + c)$ on $[1 + c, \infty)$ where $r(t) = (\sqrt{t} - 1)^2 / (t + 1)$, the proof takes the minimum $r(1 - c)^{-1} \wedge r(1 + c)^{-1}$ rather than the maximum $r(1 - c)^{-1} \vee r(1 + c)^{-1}$ and evaluates it to $r(1 - c)^{-1}$. For every $c \in (0, 1]$, $(2 - c)^2 (1 + c) - (2 + c)^2 (1 - c) = 2 c^3 > 0$ implies $r(1 + c) < r(1 - c)$, so $r(1 + c)^{-1} > r(1 - c)^{-1}$; evaluating at $t = 1 + c$ gives $t + 1 > C (\sqrt{t} - 1)^2$ for every $c \in (0, 1]$. (Lemma C.2 is not used in downstream proofs, which rely instead on Appendix C, Lemma C.3.)
3. **Lean 4 counterexample (`Papers/arxiv-2404.00294/ElementaryAnalysis.lean`)**:
   - `Papers.arxiv_2404_00294.exists_gt_squareRootForBrownConstVerbatim` (witnesses $t = 1 + c$ for every $c \in (0, 1]$)
   - `Papers.arxiv_2404_00294.not_forall_squareRootForBrown_verbatim`
4. **Amended theorem (`Papers/arxiv-2404.00294/ElementaryAnalysis.lean`)**:
   - `Papers.arxiv_2404_00294.add_one_le_div_sq_sqrt_add_one_sub_one_mul_sq_sqrt_sub_one`: the single expression $C = \frac{2 + c}{(\sqrt{1 + c} - 1)^2}$ is the sharp constant for all $c > 0$ and all $t \ge 0$ with $|t - 1| \ge c$.

---

### Note 2 — Appendix A.2, Lemma A.3 (lines 2764–2781 of `arXiv:2404.00294v2`)

1. **Source location**: `MemoWithLeftovers-v2.01-clean.tex` (`arXiv:2404.00294v2`), Appendix A.2, Lemma A.3 (lines 2764–2781).
2. **Note**: Lemma A.3 states that if $f_n \to f$, $g_n \to g$, $|f_n| \le g_n$ for all $n$, and $\sup_n \int_S g_n \, d\mu < \infty$, then $\int_S f_n \, d\mu \to \int_S f \, d\mu$ and $\int_S |f| \, d\mu \le \sup_n \int_S g_n \, d\mu$, citing Kallenberg [Theorem 1.21, *Foundations of Modern Probability*, 2002]. While the Fatou bound $\int_S |f| \, d\mu \le \sup_n \int_S g_n \, d\mu$ holds unconditionally, Kallenberg's Theorem 1.21 (Pratt's theorem) assumes $\int_S g_n \, d\mu \to \int_S g \, d\mu$ in addition to pointwise convergence. On the probability space $(S, \mu) = (\mathbb{N}, \mathrm{Poi}(1))$, setting $f_n = g_n = e \cdot n! \cdot \mathbf{1}_{\{n\}}$ and $f = g = 0$ satisfies $f_n \to 0$, $g_n \to 0$, $|f_n| \le g_n$, and $\int g_n \, d\mu = 1$ for every $n$ (so $\sup_n \int g_n \, d\mu = 1 < \infty$), whereas $\int f_n \, d\mu = 1 \not\to 0 = \int f \, d\mu$. In Section 7.4 Step (iv) of the proof of Theorem 4.4 (lines 2368–2386), Theorem 4.4 itself holds without additional hypotheses because $\sqrt{g_n}$ is Cauchy in $L^2(P_\mu)$ under $H(\lambda, \mu) < \infty$, yielding $\int \Phi \, dP_\mu = 1 = \lim_n \int g_n \, dP_\mu$ (`LikelihoodRatios.lean`).
3. **Lean 4 counterexample (`Papers/arxiv-2404.00294/DensityBijections.lean`)**:
   - `Papers.arxiv_2404_00294.exists_prob_counterexample_dominated_tendsto_bddAbove`
   - `Papers.arxiv_2404_00294.not_forall_tendsto_integral_of_dominated_tendsto_bddAbove`
4. **Amended theorems (`Papers/arxiv-2404.00294/DensityBijections.lean`)**:
   - `Papers.arxiv_2404_00294.integral_abs_le_sSup_of_dominated_tendsto_bddAbove` (unconditional Fatou bound)
   - `Papers.arxiv_2404_00294.tendsto_integral_of_dominated_tendsto_bddAbove` (Pratt / Kallenberg Theorem 1.21 under $\int g_n \, d\mu \to \int g \, d\mu$)

---

### Note 3 — Section 5.2, Theorem 5.4(ii) (lines 1008–1039 of `arXiv:2404.00294v2`)

1. **Source location**: `MemoWithLeftovers-v2.01-clean.tex` (`arXiv:2404.00294v2`), Section 5.2, Theorem 5.4 (lines 1008–1039, condition `(ii)` at line 1013 and its proof at lines 1026–1029).
2. **Note**: Theorem 5.4 states that for $\sigma$-finite intensity measures $\lambda, \mu$, `(i)` $P_\lambda \ll P_\mu$, `(ii)` $T_0(\mu \Vert \lambda) = 0$ and $T_\alpha(\mu \Vert \lambda) < \infty$ for all $\alpha \in \mathbb{R}_+$, and `(iii)` $T_0(\mu \Vert \lambda) = 0$ and $T_\alpha(\mu \Vert \lambda) < \infty$ for some $0 < \alpha < \infty$ are equivalent. In `(i) => (ii)` (lines 1026–1028), non-singularity of $P_\lambda$ and $P_\mu$ is used with [Theorem 24, Van Erven & Harremoës 2014] to conclude $R_\alpha(P_\mu \Vert P_\lambda) < \infty$ for all $\alpha \in \mathbb{R}_+$. Theorem 24 of Van Erven & Harremoës (2014) applies to subcritical orders $\alpha \in [0, 1)$; for $\alpha \ge 1$:
   - On a one-point space $S = \{*\}$, $\lambda = 0$ and $\mu = \delta_*$ satisfy $P_\lambda = \delta_0 \ll \mathrm{Poi}(1) = P_\mu$ and $T_0(\mu \Vert \lambda) = 0$, while $T_\alpha(\mu \Vert \lambda) = \infty$ for every $\alpha \ge 1$ (consistent with Lemma 7.1 line 1735).
   - For nonzero mutually absolutely continuous finite measures on $S = \mathbb{N}$ given by $\mu(\{n\}) = 2^{-(n + 1)}$ and $\lambda(\{n\}) = 2^{-(n + 1)} e^{-2^{n + 2}}$, both $P_\lambda \ll P_\mu$ and $P_\mu \ll P_\lambda$ hold with $T_0(\mu \Vert \lambda) = 0$, while $T_\alpha(\mu \Vert \lambda) = \infty$ for every $\alpha \ge 1$.
   Meanwhile, `(i) <=> (iii)` holds as stated, and `(i) <=> (ii)` holds when $\alpha$ ranges over $[0, 1)$. Downstream results (Theorems 5.5, 5.6, and 5.7) use $\alpha = 1/2 < 1$ and `(iii) => (i)` and therefore require no adjustment.
3. **Lean 4 counterexamples (`Papers/arxiv-2404.00294/PoissonDivergences.lean`)**:
   - `Papers.arxiv_2404_00294.exists_poissonPPLaw_ac_and_tsallisDiv_ge_one_eq_top`
   - `Papers.arxiv_2404_00294.exists_mutuallyAC_finite_poissonPPLaw_and_tsallisDiv_ge_one_eq_top`
   - `Papers.arxiv_2404_00294.not_forall_tsallisDiv_lt_top_of_poissonPPLaw_ac`
4. **Amended theorems (`Papers/arxiv-2404.00294/PoissonDivergences.lean`)**:
   - `Papers.arxiv_2404_00294.poissonPPLaw_absolutelyContinuous_iff_exists_tsallisDiv_lt_top` (`(i) <=> (iii)`)
   - `Papers.arxiv_2404_00294.poissonPPLaw_absolutelyContinuous_iff_forall_lt_one_tsallisDiv_lt_top` (`(i) <=> (ii)` for $\alpha < 1$)

---

### Note 4 — Section 6.1, Theorem 6.1 (lines 1333–1400 of `arXiv:2404.00294v2`)

1. **Source location**: `MemoWithLeftovers-v2.01-clean.tex` (`arXiv:2404.00294v2`), Section 6.1, Theorem 6.1 (lines 1333–1400).
2. **Note**: Theorem 6.1 omits two standing hypotheses used in analogous theorems elsewhere in `arXiv:2404.00294v2`:
   - **(4a) Local integrability of intensity functions** ($\int_0^t f_s \, ds < \infty$ and $\int_0^t g_s \, ds < \infty$ for all $t \in \mathbb{R}_+$, compare Section 6.4 line 1521). Without local integrability, $f(t) = t^{-1} \mathbf{1}_{(0, 1]}(t) + \mathbf{1}_{(1, 2]}(t)$ and $g(t) = t^{-1} \mathbf{1}_{(0, 1]}(t) + 2 \mathbf{1}_{(1, 2]}(t)$ define $\sigma$-finite measures $\lambda(dt) = f(t) \, dt$ and $\mu(dt) = g(t) \, dt$ on $\mathbb{R}_+$ satisfying $\lambda(\{0\}) = \mu(\{0\}) = 0$ and $\lambda([0, t]) = \mu([0, t]) = \infty$ for every $t > 0$. Almost surely $\eta([0, 0]) = 0$ and $\eta([0, t]) = \infty$ for all $t > 0$ under both $P_\lambda$ and $P_\mu$, so $\mathcal{L}(X) = \mathcal{L}(Y)$ under both $\mathbb{N}$-valued `poissonProcessLaw` and $[0, \infty]$-valued `extPoissonProcessLaw`, yielding $\mathrm{KL}(\mathcal{L}(X) \Vert \mathcal{L}(Y)) = R_\alpha(\mathcal{L}(X) \Vert \mathcal{L}(Y)) = \mathrm{Hel}(\mathcal{L}(X), \mathcal{L}(Y)) = 0$, whereas $0 < T_\alpha(\lambda \Vert \mu) < \infty$ for every $\alpha > 0$ and $0 < H(\lambda, \mu) < \infty$.
   - **(4b) Positivity $\alpha > 0$ in the $\alpha \ne 1$ Rényi formula** (line 1368; compare Theorem 5.1 line 942, Theorem 6.2 line 1479, Theorem 6.3 line 1549, and Lemma A.4 line 2788). At $\alpha = 0$, even for constant locally integrable intensities $f \equiv 1$ and $g \equiv 2$ on $\mathbb{R}_+$ (homogeneous Poisson processes of rates $1$ and $2$), Kakutani's dichotomy gives $\mathcal{L}(X) \perp \mathcal{L}(Y)$ so $R_0(\mathcal{L}(X) \Vert \mathcal{L}(Y)) = \infty$, whereas $T_0(\lambda \Vert \mu) = 0$ and the displayed integral at $\alpha = 0$ evaluates to $0$.
3. **Lean 4 counterexamples (`CountingProcessPaths.lean` & `PoissonApplications.lean`)**:
   - `Papers.arxiv_2404_00294.exists_nonLocallyIntegrable_poissonProcessLaw_eq_and_tsallisDiv_pos` (witness for (4a) on both `poissonProcessLaw` and `extPoissonProcessLaw`)
   - `Papers.arxiv_2404_00294.exists_locallyIntegrable_renyiDiv_zero_poissonProcessLaw_eq_top` (witness for (4b) at $\alpha = 0$ for constant locally integrable intensities)
4. **Amended theorems (`PoissonApplications.lean`)**:
   - `Papers.arxiv_2404_00294.klDiv_poissonProcessLaw`, `Papers.arxiv_2404_00294.klDiv_poissonProcessLaw_of_densities`
   - `Papers.arxiv_2404_00294.renyiDiv_poissonProcessLaw`, `Papers.arxiv_2404_00294.renyiDiv_poissonProcessLaw_of_densities` (for $0 < \alpha$, $\alpha \ne 1$), and `Papers.arxiv_2404_00294.renyiDiv_zero_poissonProcessLaw_of_tsallisDiv_lt_top` (for $\alpha = 0$ when $\exists \beta > 0, T_\beta(\lambda \Vert \mu) < \infty$)
   - `Papers.arxiv_2404_00294.ehellingerDist_poissonProcessLaw`, `Papers.arxiv_2404_00294.ehellingerDist_poissonProcessLaw_of_densities`

## Source & Attribution

- **Title**: *Information Divergences and Likelihood Ratios of Poisson Processes and Point Patterns*
- **Author(s)**: Lasse Leskelä
- **Copyright**: Copyright © 2024 Lasse Leskelä (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00294 (`arXiv:2404.00294v2`); DOI: https://doi.org/10.1109/tit.2024.3472448; *IEEE Transactions on Information Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview (`Papers/arxiv-2404.00294/`)

All declarations reside inside `namespace Papers.arxiv_2404_00294` and interoperate directly with
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

| Module | Scope & Source Correspondence (`arXiv:2404.00294v2`) |
|:--- |:--- |
| `ElementaryAnalysis.lean` | Appendix C logarithm, exponential, and square-root bounds (Lemma C.1, Lemma C.2 + Note 1 counterexample & repair, Lemma C.3, Lemma C.4). |
| `PointPatterns.lean` | Sections 2.2, 2.3, 7.3, Appendix B.1, and Appendix B.3: `PointPattern S` ($N(S)$), evaluation $\sigma$-algebra generation (`measurableSpace_pointPattern_eq_generateFrom_eval`), empirical Dirac embeddings (Lemma 7.2), Poisson point pattern distributions `poissonPPLaw` ($P_\lambda$), truncations (Proposition B.4), and countable partition measurable bijections (Lemma B.1). |
| `DensityBijections.lean` | Appendix A (Lemma A.1, Lemma A.2, Lemma A.3 + Note 2 counterexample & Pratt repair, Lemma A.4, and `MeasurableSpace.comap` divergence isometries). |
| `ProductPoissonRenyi.lean` | Sections 3.1, 7.1, and 7.5: finite and countable infinite-product Rényi additivity (`renyiDiv_pi`, `renyiDiv_infinitePi`), `tsallisIntegrand`, and scalar Poisson Rényi closed forms (Lemma 7.1). |
| `CompensatedIntegrals.lean` | Appendix B.2: Giry and evaluation-$\sigma$-algebra measurability of Bochner integrals, `CompensatedIntegralConverges`, `compensatedIntegral`, almost-sure convergence under `poissonPPLaw` (Lemma B.2), and full-measure log-likelihood events $\Omega_1, \Omega_2$ (Lemma B.3). |
| `TsallisDivergence.lean` | Sections 3.1–3.4 and Section 7.1: canonical `tsallisDiv` ($T_\alpha(\lambda \Vert \mu)$), reference-measure invariance, Poisson–Rényi integral representation, monotonicity, interval continuity (Theorem 3.1), finite- and probability-measure bridges, convex generator `tsallisGenerator`, absolutely continuous form (Proposition 3.5), skew-symmetry (Proposition 3.6), subcritical bounds (Proposition 3.7), absolute continuity and mutual singularity characterizations (Proposition 3.8, Proposition 3.9), and extended Hellinger metric (Proposition 3.10, Proposition 3.11). |
| `TsallisDisintegration.lean` | Sections 3.5 and 7.2: disintegration of Tsallis divergences over Markov kernels (Theorem 3.12) without s-finiteness restrictions on the reference kernel $M$, plus separable / countably generated corollaries via `ProbabilityTheory.Kernel.rnDeriv`. |
| `FiniteLikelihoodRatios.lean` | Sections 4.1 and 7.3 plus Lemma 7.3: support event `poissonNoZeroSet`, finite-intensity Poisson likelihood ratios (Theorem 4.1, Remark 4.3), and Hellinger mass domination (Lemma 7.3). |
| `LikelihoodRatios.lean` | Sections 4.2 and 7.4: general $\sigma$-finite compensated log-likelihood ratios (Theorem 4.4, Remark 4.3). |
| `PoissonDivergences.lean` | Sections 5 and 7.5: intensity absolute continuity (Lemma 7.4), finite and $\sigma$-finite Rényi–Tsallis identity (Lemma 7.5, Theorem 5.1), Kullback–Leibler and Hellinger formulas (Theorem 5.2, Theorem 5.3), Tsallis and Hellinger characterizations of absolute continuity (Theorem 5.4 + Note 3 counterexamples & repair, Theorem 5.5), Poisson Kakutani dichotomy (Theorem 5.6), and common dominating Poisson PPs (Theorem 5.7, Remark 5.8). |
| `CountingProcessPaths.lean` | Section 6.1 path space: half-line `countingProcess`, `CadlagCountingPath`, measurable bijection `countingProcessEquiv`, divergence preservation on locally finite intensities, and Note 4a non-locally-integrable explosion counterexample. |
| `ChernoffInformation.lean` | Section 6.2: `bayesRisk`, `chernoffInfo`, non-asymptotic Neyman–Pearson exponential risk bound, finite-alphabet `FinitePointPattern ι ≃ᵐ (ι → ℕ)`, and Chernoff–Hellinger formula for Poisson vectors and finite-set Poisson PPs. |
| `CompoundProcessPaths.lean` | Section 6.4 path space: `cumulativeProcess` on `ℝ≥0 × EuclideanSpace ℝ (Fin d)`, `simpleMarkedPointPatterns` ($N_s$), measurability and full `poissonPPLaw` mass on diffuse locally finite intensities with nonzero marks, and dyadic `MeasurableSpace.comap` reconstruction. |
| `PoissonApplications.lean` | Sections 6.1, 6.3, and 6.4 main theorems: inhomogeneous Poisson process divergences (Theorem 6.1 + Note 4b order-zero counterexample), marked Poisson PPs and location marginals (Theorem 6.2), and compound Poisson process Rényi & disintegrated divergences (Theorem 6.3). |

## Building

```bash
lake build
```
