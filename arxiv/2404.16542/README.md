# On Inhomogeneous Poissonian Pair Correlations (`arXiv:2404.16542`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All four main theorems (Theorems 1–4) of Manuel Hauke and Agamemnon Zafeiropoulos, *"On inhomogeneous Poissonian pair correlations"* (`arXiv:2404.16542v1`, `main.tex`) are true as stated and proved in Lean 4 in this formalization. The items below record intermediate calculation steps, parameter conditions, and construction details in `main.tex` that require refinement during formalization, accompanied by verified Lean 4 counterexamples in `Papers/arxiv_2404_16542/ErrataCounterexamples.lean`.

---

### 1. Finite-$N$ Variance Identity (Section 2.1, second-moment equation, lines 218–245)

### Note

In `main.tex` (lines 218–245), the expansion of $\mathbb{E}[R_2(\gamma; s, N)^2] - \mathbb{E}[R_2(\gamma; s, N)]^2$ over distinct pairs $(k, \ell) \neq (m, n) \in \mathcal{D}_N$ accounts for the diagonal $(k, \ell) = (m, n)$ and for pairs sharing one coordinate, but omits the symmetric two-coordinate overlap $(k, \ell) = (n, m)$. Consequently, lines 242–245 assert
$$\mathbb{E}\big[|R_2(\gamma; s, N) - \mathbb{E}[R_2(\gamma; s, N)]|^2\big] = \frac{1}{N}\mathbb{E}[R_2(\gamma; s, N)] - \frac{1}{N^2}\sum_{(m, n) \in \mathcal{D}_N} \left(\int \mathbf{1}_{B(\gamma, s/N)}(X_m - X_n)\,\mathrm{d}\mathbb{P}\right)^2.$$

### Counterexample

Take i.i.d. uniform random variables $(X_n)_{n \in \mathbb{N}}$ on $[0, 1]$ with $\gamma = 0$, $s = 1/4$, and $N = 2$. Then $\mathcal{D}_2 = \{(1, 2), (2, 1)\}$, and the two indicator terms $\mathbf{1}_{B(0, 1/8)}(X_1 - X_2)$ and $\mathbf{1}_{B(0, 1/8)}(X_2 - X_1)$ are identically equal (not disjoint). Hence $\mathbb{E}[R_2(0; 1/4, 2)] = 1/4$ and $\mathbb{E}[R_2(0; 1/4, 2)^2] = 1/4$, giving
$$\mathrm{Var}\big(R_2(0; 1/4, 2)\big) = \frac{1}{4} - \left(\frac{1}{4}\right)^2 = \frac{3}{16} \neq \frac{3}{32},$$
where $3/32$ is the value produced by the right-hand side of lines 242–245.

- **Lean counterexample**: `Papers.arxiv_2404_16542.section2_variance_counterexample` (`uniform_variance_eq` and `uniform_claimed_variance_eq` in `Papers/arxiv_2404_16542/ErrataCounterexamples.lean`).

---

### 2. Single-Coordinate Overlap Factorization (`Section 2.1`, lines 222–233)

### Note

In `main.tex` (lines 222–233), the triple-index sum over distinct $k, \ell, m \le N$ is rewritten as
$$\int \mathbf{1}_{B(X_k - \gamma, s/N)}(X_\ell)\,\mathbf{1}_{B(X_k \mp \gamma, s/N)}(X_m)\,\mathrm{d}\mathbb{P} = \int \mathbf{1}_{B(X_k - \gamma, s/N)}(X_\ell)\,\mathrm{d}\mathbb{P} \int \mathbf{1}_{B(X_k \mp \gamma, s/N)}(X_m)\,\mathrm{d}\mathbb{P}.$$
Conditioning on $X_k$ factors the inner expectation over $X_\ell$ and $X_m$, yielding $\mathbb{E}[f_-(X_k)\,f_+(X_k)]$ where $f_\pm(x) = \mathbb{E}[\mathbf{1}_{B(x \pm \gamma, s/N)}(X_1)]$. Because $X_k$ is still random, $\mathbb{E}[f_-(X_k)\,f_+(X_k)]$ does not in general factor as $\mathbb{E}[f_-(X_k)]\,\mathbb{E}[f_+(X_k)]$ when $g \in L^2([0, 1])$ is non-constant.

### Counterexample

Take i.i.d. random variables $(X_n)$ on $[0, 1]$ with density $g(x) = 2\,\mathbf{1}_{[0, 1/2]}(x) \in L^2([0, 1])$, $\gamma = 0$, and radius $r = s/N = 1/12$. Then $f(x) = \mathbb{P}(\|x - X_1\| \le 1/12)$ is $1/3$ on $[1/12, 5/12]$ and piecewise linear on $[0, 1/12]$ and $[5/12, 1/2]$, yielding
$$\mathbb{E}[f(X_1)^2] = \frac{124}{1296} \neq \frac{121}{1296} = (\mathbb{E}[f(X_1)])^2.$$

- **Lean counterexample**: `Papers.arxiv_2404_16542.section2_factorization_counterexample` (`stepDensity_condExp_sq_integral` and `stepDensity_condExp_integral_sq` in `Papers/arxiv_2404_16542/ErrataCounterexamples.lean`).

---

### 3. Asymptotic $O(1/N)$ Variance Bound (`Section 2.1`, lines 242–246)

### Statement discrepancy & resolution

In `main.tex` (line 244), as a consequence of the single-coordinate overlap term above, it is stated that for general $g \in L^2([0, 1])$,
$$\int \big|R_2(\gamma; s, N) - \mathbb{E}[R_2(\gamma; s, N)]\big|^2\,\mathrm{d}\mathbb{P} \ll \frac{1}{N}, \qquad N \to \infty.$$
For unbounded $g \in L^2([0, 1])$, the triple-index variance contribution scales like $\frac{1}{N}\mathbb{E}[f(X_1)^2]$, which can decay slower than $O(1/N)$.

### Counterexample

Take i.i.d. random variables $(X_n)$ on $[0, 1]$ with probability density
$$g(x) = \frac{11}{20}\,x^{-9/20}\,\mathbf{1}_{(0, 1]}(x) \in L^2([0, 1]),$$
and fix $\gamma = 0$ and $s = 1/4$. For $x \in (0, \frac{1}{4N}]$, the conditional probability $f_N(x) = \mathbb{P}(\|x - X_1\| \le \frac{1}{4N})$ exceeds $(4N)^{-11/20}$, so
$$\int_0^1 f_N(x)^2 g(x)\,\mathrm{d}x \ge \int_0^{1/(4N)} (4N)^{-11/10}\,\frac{11}{20} x^{-9/20}\,\mathrm{d}x = (4N)^{-33/20}.$$
Combined with the $O(N^{-2})$ contribution from the remaining terms, $N \cdot \mathrm{Var}(R_2(0; 1/4, N)) \gg N^{7/20} \to \infty$ as $N \to \infty$, so no constant $C$ satisfies $\mathrm{Var}(R_2(0; 1/4, N)) \le C/N$ for all $N \ge 1$.

- **Lean counterexample**: `Papers.arxiv_2404_16542.section2_asymptotic_variance_counterexample` in `Papers/arxiv_2404_16542/ErrataCounterexamples.lean`.
- **Formalization repair**: Applying Cauchy–Schwarz to the conditional slice integral $f_{\pm}(x) = \int \mathbf{1}_{B(x \pm \gamma, s/N)}(y)\,g(y)\,\mathrm{d}y \le \sqrt{2s/N}\,\|g\|_{L^2}$ (`condSlice_le_sqrt`) together with $\mathbb{E}[f_\pm(X_1)] \le (2s/N)\|g\|_{L^2}^2$ yields $\mathbb{E}[f_\pm(X_1)^2] \le (2s/N)^{3/2}\|g\|_{L^2}^3$ (`integral_densityMeasure_condSlice_sq_le` in `Papers/arxiv_2404_16542/ProbabilisticPairCorrelationDensity.lean`), hence for $N > 2s$ the bound
  $$\mathrm{Var}\big(R_2(X, \gamma, s, N)\big) \le \frac{4s\,\|g\|_{L^2}^2 + 4(2s)^{3/2}\,\|g\|_{L^2}^3}{\sqrt{N}}$$
  (`variance_pairCorrelationCount_le` in `Papers/arxiv_2404_16542/ProbabilisticPairCorrelation.lean`). Since $\sum_{k=1}^\infty ((k+1)^3)^{-1/2} < \infty$, Chebyshev's inequality and the first Borel–Cantelli lemma along $N_k = (k + 1)^3$ still establish almost-sure convergence of $R_2(X, \gamma, s, N)$ to $2s \int_0^1 g(x)\,g(\{x + \gamma\})\,\mathrm{d}x$ (`inhomPairCorrelation_ae_tendsto`), proving Theorem 2 without extra hypotheses.

---

### 4. Parameter Bound for Density Nonnegativity (`Section 2.2`, lines 253–254)

### Statement discrepancy & resolution

In `main.tex` (lines 253–260), for $0 < \gamma < 1/2$, the proof chooses $\delta > 0$ with $\delta < \gamma$ and $\delta < 1 - 2\gamma$, setting $g(x) = (1 - 2\sqrt{\delta})/(\gamma - \delta)$ on $[\delta, \gamma)$. Because $\min(\gamma, 1 - 2\gamma)$ can exceed $1/4$ (up to $1/3$), those two inequalities alone do not guarantee $1 - 2\sqrt{\delta} \ge 0$.

### Counterexample and Formalization

- **Counterexample**: At $\gamma = 1/3$ and $\delta = 3/10$, we have $0 < \delta < \min(\gamma, 1 - 2\gamma) = 1/3$, yet $1 - 2\sqrt{3/10} < 0$, so $(1 - 2\sqrt{\delta})/(\gamma - \delta) < 0$ on $[3/10, 1/3)$.
- **Lean counterexample**: `Papers.arxiv_2404_16542.section2_delta_counterexample` and `section2_delta_density_neg_on_Ico` in `Papers/arxiv_2404_16542/ErrataCounterexamples.lean`.
- **Formalization repair**: Requiring additionally $\delta \le 1/4$ (specifically $\delta = \min(\gamma, \min(1 - 2\gamma, 1/4)) / 4$) ensures $1 - 2\sqrt{\delta} > 0$, nonnegativity of `nonUnifDensityLtHalf γ δ`, and all conclusions of Theorem 1 (`exists_inhomPPC_not_equidistributed` in `Papers/arxiv_2404_16542/NonEquidistributedInhomPPC.lean`).

---

### 5. Lower Index of the $\frac{1}{3 \cdot 2^k}$ Perturbation (`Section 3`, lines 314–318)

### Statement discrepancy & resolution

In `main.tex` (line 314 for $0 < \gamma < 1/2$, paralleling line 282 for $\gamma = 1/2$), $z_n = \gamma + y_n + \frac{1}{3 \cdot 2^N}$ is defined for $2^{N-1} < n \le 2^N$ ($N \ge 1$), which leaves $n = 1$ in the $N = 0$ range $2^{-1} < 1 \le 2^0$ ($k = 0$), matching the lower index $0 \le k \le N + 1$ in $Z_N$ (line 290). For $0 < \gamma < 1/2$ (such as $\gamma = 1/3$ with $i \ge 4$ and $\varepsilon = 2^{-i}$), the $k = 0$ term at $n = 1$ gives $y_1 = \varepsilon c_1 = 0$ and $z_1 = \gamma + 0 + \frac{1}{3 \cdot 2^0} = \frac{2}{3} \in [\gamma, 1]$, so $\|y_1 - z_1 - \gamma\| = \|-1\| = 0$. Consequently, the pair-correlation count $R_2(x, 1/3, s, M)$ is strictly positive for all $M \ge 2$ and $s > 0$, giving a counterexample to the all-pairs separation bound (Section 3, lines 292–301) and the vanishing of finite-$M$ pair counts claimed in lines 309–318.

### Counterexample and Formalization

- **Counterexample**: `Papers.arxiv_2404_16542.section3_positive_pair_count_at_one_third` and `section3_positive_pair_count_witness` in `Papers/arxiv_2404_16542/ErrataCounterexamples.lean`.
- **Formalization repair**: Defining the shell index by `dyadicShell n = Nat.clog 2 n` (`dyadicShell 1 = 0`) and $z_n = \gamma + y_n + \frac{1}{3 \cdot 2^{\mathrm{dyadicShell}(n)}}$ (`auxSeqZ` in `Papers/arxiv_2404_16542/LowerPairCorrelationSeq.lean`), `Papers/arxiv_2404_16542/LowerPairCorrelationCounterexample.lean` separates all main-shell pairs (`dyadicShell k \ge K_0, K_1`) via prime-power Diophantine separation (`distInt_sub_ge_of_eq_div`) while bounding the multiplicity of small-shell close pairs (`dyadicShell k < K_0` or `K_1`) by `closePairs_card_le` ($\le 2 \cdot 2^{K_0} + 2^{K_1}$). Combined with the prefix multiplicity bound `card_filter_seqSource_eq_le` ($\le N + 1$), the normalized count of close pairs is $O\big((N + 1)^2 (2 \cdot 2^{K_0} + 2^{K_1}) / (N \cdot 2^N)\big) \to 0$ as $N \to \infty$, establishing $\lim_{M \to \infty} R_2(x, \gamma, s, M) = 0$ and $F_\gamma(s) = 0$ (`lowerPairCorrelation_counterexampleSeq_lt_half`).

## Source & Attribution

- **Title**: *On inhomogeneous Poissonian pair correlations*
- **Author(s)**: Manuel Hauke, Agamemnon Zafeiropoulos
- **Copyright**: Copyright © 2024 Manuel Hauke, Agamemnon Zafeiropoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.16542v1 (`arXiv:2404.16542v1`); DOI: https://doi.org/10.1017/s0305004125000301; Mathematical Proceedings of the Cambridge Philosophical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization (verified under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of all four main theorems in Manuel Hauke and Agamemnon Zafeiropoulos, *"On inhomogeneous Poissonian pair correlations"* (`arXiv:2404.16542v1`, `main.tex`).

All paper-specific definitions, lemmas, and theorems reside in `namespace Papers.arxiv_2404_16542`, built on top of the reusable pair-correlation, subsequence-transfer, and van der Corput infrastructure in `PaperLib/NumberTheory/Equidistribution/InhomPairCorrelation/`. Intermediate proof arguments in Sections 2–4 that required adjustment during formalization are documented with compiling Lean counterexamples and repairs in `## Formalization Notes`.

## Main Theorems & Module Mapping

| Paper Result (`main.tex`) | Statement Summary | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| **Theorem 1** (Section 1) | For all $0 < \gamma < 1$, there exists $(x_n) \subseteq [0, 1]$ with $\gamma$-PPC that is not u.d. mod $1$ | `exists_inhomPPC_not_equidistributed`, `exists_inhomPPC_not_equidistributed_of_density` | `Papers/arxiv_2404_16542/NonEquidistributedInhomPPC.lean` |
| **Theorem 2** (Section 1) | For i.i.d. $(X_n)$ with $L^2([0, 1])$ density $g$, almost surely $\lim_{N \to \infty} R_2(\gamma; s, N) = 2s \int_0^1 g(x)g(\{x+\gamma\})\,\mathrm{d}x$ for all $s > 0$ | `inhomPairCorrelation_ae_tendsto`, `inhomPairCorrelation_ae_tendsto_iidMeasure`, `variance_pairCorrelationCount_le` | `Papers/arxiv_2404_16542/ProbabilisticPairCorrelation.lean` |
| **Theorem 3** (Section 1) | For all $0 < \gamma < 1$, there exists $(x_n) \subseteq [0, 1]$ with asymptotic density $g$ and $\limsup_{s \to \infty} \frac{F_\gamma(s)}{2s} < \int_0^1 g(x)g(\{x+\gamma\})\,\mathrm{d}x$ | `exists_lowerPairCorrelation_lt_integral`, `lowerPairCorrelation_counterexampleSeq_half`, `lowerPairCorrelation_counterexampleSeq_lt_half` | `Papers/arxiv_2404_16542/LowerPairCorrelationCounterexample.lean` |
| **Theorem 4** (Section 1) | For distinct $\gamma_1, \gamma_2 \in [0, 1/2]$, there exists $(x_n) \subseteq [0, 1]$ with $\gamma_1$-PPC but not $\gamma_2$-PPC | `exists_inhomPPC_not_inhomPPC`, `hasInhomPoissonianPairCorrelations_interleaveShiftSeq`, `not_hasInhomPoissonianPairCorrelations_interleaveShiftSeq` | `Papers/arxiv_2404_16542/InhomPPCDistinctOffsets.lean` |

## File Structure

- `Papers/arxiv_2404_16542.lean` — Top-level umbrella module exporting all eight modules below.
- `Papers/arxiv_2404_16542/ProbabilisticPairCorrelationMeasure.lean` — Clamped $L^2([0, 1])$ densities (`gClamp`), induced probability measures (`densityMeasure`), i.i.d. product spaces (`iidMeasure`), and $1$-periodic $L^2$ helpers.
- `Papers/arxiv_2404_16542/ProbabilisticPairCorrelationDensity.lean` — Correlation density $d(t)$ (`corrDensity`), continuity, convergence of $\mathbb{E}[R_2(X, \gamma, s, N)]$, and conditional slice Cauchy–Schwarz bounds (`condSlice`).
- `Papers/arxiv_2404_16542/ProbabilisticPairCorrelation.lean` — Proof of the $O(N^{-1/2})$ variance bound (`variance_pairCorrelationCount_le`), Borel–Cantelli convergence along $N_k = (k + 1)^3$, rational-to-real transfer, and Theorem 2 (`inhomPairCorrelation_ae_tendsto`).
- `Papers/arxiv_2404_16542/NonEquidistributedInhomPPC.lean` — Piecewise constant densities (`nonUnifDensityLtHalf`, `nonUnifDensityHalf`), SLLN empirical CDF convergence, and Theorem 1 (`exists_inhomPPC_not_equidistributed`).
- `Papers/arxiv_2404_16542/LowerPairCorrelationSeq.lean` — Binary van der Corput dyadic block-interleaving sequence (`counterexampleSeq`), block indexing, and asymptotic density `counterexampleDensityB`.
- `Papers/arxiv_2404_16542/LowerPairCorrelationCounterexample.lean` — Diophantine separation of $Y_N \cup Z_N$, vanishing of $F_\gamma(s)$, and Theorem 3 (`exists_lowerPairCorrelation_lt_integral`).
- `Papers/arxiv_2404_16542/InhomPPCDistinctOffsets.lean` — Interleaved shifted sequence (`interleaveShiftSeq`), parity decomposition of $R_2$, and Theorem 4 (`exists_inhomPPC_not_inhomPPC`).
- `Papers/arxiv_2404_16542/ErrataCounterexamples.lean` — Compiling counterexamples to intermediate Section 2–3 inequalities and parameter conditions.
- `## Formalization Notes` — Formalization notes and verified counterexamples.

## Reusable Mathematical Foundations

General definitions and theorems developed alongside this formalization are located in `PaperLib/NumberTheory/Equidistribution/InhomPairCorrelation/`:

- `PaperLib/NumberTheory/Equidistribution/InhomPairCorrelation/Defs.lean`: `Real.inhomPairCorrelationCount`, `Real.HasInhomPoissonianPairCorrelations`, $\gamma = 0$ bridges (`Real.inhomPairCorrelationCount_zero_eq_pairCorrelationCount`, `Real.hasInhomPoissonianPairCorrelations_zero_iff`) to canonical `Real.HasPoissonianPairCorrelation`, `Real.lowerPairCorrelation`, `Real.HasAsymptoticDistribution`, `Real.HasAsymptoticDensity`, and `Real.periodicModOne`.
- `PaperLib/NumberTheory/Equidistribution/InhomPairCorrelation/Basic.lean`: subsequence transfer for pair-correlation counts (`Real.tendsto_inhomPairCorrelationCount_of_subseq`, `Real.hasInhomPoissonianPairCorrelations_of_subseq`, `Real.hasPoissonianPairCorrelation_of_subseq`), equivalence between uniform asymptotic distribution on $[0, 1]$ and equidistribution modulo $1$ (`Real.hasAsymptoticDistribution_id_iff_isEquidistributedModOne`), and the $1$-indexed binary van der Corput sequence (`Real.vanDerCorputSeq`) with explicit discrepancy bounds and equidistribution (`Real.isEquidistributedModOne_vanDerCorputSeq`).
