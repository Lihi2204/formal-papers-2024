# Formalization of `arXiv:2403.18859v1`: Local Vaccine Mandates and Counter-Intuitive Outbreak Risk

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record places where a formula, inequality, or qualitative claim in the compiled preprint (`Paper.tex`, `arXiv:2403.18859v1`) requires qualification or amendment under the paper's standing assumptions, together with the formalized statements and counterexamples in `Papers/arxiv_2403_18859/`.

### 1. Missing size-biased class-size weights in `Xbar` (`Paper.tex:328`)

- **Compiled source text (`Paper.tex:327–329`)**:
  For random class size $N_c$ with probabilities $p_k = \mathbb{P}(N_c = k)$ and conditional unvaccinated count $X \mid (N_c = k) \sim \mathrm{Bin}(k, u)$, the paper writes:
  $$\mathbb{P}(\bar{X} = \ell) = \frac{\ell \mathbb{P}(X = \ell)}{\mathbb{E}[X]} = \sum_k \mathbb{P}(\bar{X} = \ell \mid N_c = k)\,\mathbb{P}(N_c = k).$$
- **Note**:
  Since $\mathbb{P}(\bar{X} = \ell \mid N_c = k) = \frac{\ell \mathbb{P}(X = \ell \mid N_c = k)}{k u}$ has $k u$ in the denominator while $\mathbb{E}[X] = u \mathbb{E}[N_c]$, substituting $\mathbb{P}(X = \ell) = \sum_k \mathbb{P}(X = \ell \mid N_c = k) p_k$ gives
  $$\mathbb{P}(\bar{X} = \ell) = \sum_k \mathbb{P}(\bar{X} = \ell \mid N_c = k)\,\frac{k p_k}{\mathbb{E}[N_c]} = \sum_k \mathbb{P}(\bar{X} = \ell \mid N_c = k)\,\mathbb{P}(\bar{N}_c = k),$$
  using the size-biased class-size distribution $\bar{p}_k = \frac{k p_k}{\mathbb{E}[N_c]}$ introduced in `Paper.tex:315`, rather than the unweighted class-size distribution $\mathbb{P}(N_c = k) = p_k$.
- **Lean counterexample and repair (`Papers/arxiv_2403_18859/Extensions.lean`)**:
  - `Papers.arxiv_2403_18859.paper_eq_Xbar_counterexample`: takes $\mathbb{P}(N_c = 1) = 1/2$, $\mathbb{P}(N_c = 2) = 1/2$, $u = 1/2$, and $\ell = 2$ (satisfying all standing hypotheses: valid probability distribution on $\{1, 2\}$, $u \in (0, 1)$, $\mathbb{E}[N_c] = 3/2$), proving that the true size-biased probability $\mathbb{P}(\bar{X} = 2)$ equals $1/3$, whereas the unweighted mixture $\sum_k \mathbb{P}(\bar{X} = 2 \mid N_c = k)\,\mathbb{P}(N_c = k)$ equals $1/4 \neq 1/3$.
  - `Papers.arxiv_2403_18859.sizeBiased_unvacc_mixture_eq`, `sizeBiased_unvacc_mixture_tsum_eq`, `sizeBiased_unvacc_mixture_measure_eq`, and `sizeBiased_unvacc_mixture_poisson_eq`: prove the amended identity weighting each conditional size-biased probability `condSizeBiasedMass k l u` by the size-biased class-size law (`natSizeBias`, including `Poisson(m)`).

### 2. Reversed union-bound inequality ("at least" vs. "at most") in `Paper.tex:342`

- **Compiled source text (`Paper.tex:342`)**:
  For a class of size $n_c = 25$ and local infection probability $p_L = 1/2$, after noting that a fixed classmate of the index case avoids infection within two steps with probability $\frac{1}{2}(1 - \frac{1}{4})^{23}$, the text writes:
  "and the probability that at least one of the classmates avoids infection is at least $24 \times \frac{1}{2}(1 - \frac{1}{4})^{23} \approx 0$."
- **Note**:
  By Boole's union bound $\mathbb{P}(\bigcup_{j=1}^{n_c - 1} A_j) \le \sum_{j=1}^{n_c - 1} \mathbb{P}(A_j)$, the probability that at least one of the $n_c - 1 = 24$ classmates avoids infection within two generations is **at most** $24 \times \frac{1}{2}(1 - \frac{1}{4})^{23}$ (and this upper bound is the direction needed for the paper's subsequent conclusion that all classmates are infected within two generations with very high probability). With $q = \frac{1}{2}(\frac{3}{4})^{23}$, both the independent approximation $1 - (1 - q)^{24} \approx 0.01593$ and the exact two-step directed-graph probability $\approx 0.01451$ are strictly smaller than $24 q \approx 0.01605$.
- **Lean counterexample and repair (`Papers/arxiv_2403_18859/Extensions.lean`)**:
  - `Papers.arxiv_2403_18859.twoStepSomeAvoidProb_lt_twentyfive_half` and `Papers.arxiv_2403_18859.twoStepAvoidProb_union_bound_strict_lt_twentyfive_half`: prove the strict inequalities `twoStepSomeAvoidProb 25 (1 / 2) < 24 * twoStepAvoidProb 25 (1 / 2)` (for the exact two-step classroom model) and `1 - (1 - q)^24 < 24 * q` (for independent classmate events) at `n_c = 25`, `p_L = 1/2`.
  - `Papers.arxiv_2403_18859.twoStepSomeAvoidProb_le_union_bound` and `Papers.arxiv_2403_18859.union_bound_twoStepAvoidProb`: prove the general upper-bound inequalities (`≤`) for arbitrary `n_c` and `p_L ∈ [0, 1]`.

### 3. Qualified monotonicity of $p_{me}$ and $\bar{q}_{p_L}$ across $p_L$ in Appendix B (`Paper.tex:374, 412`)

- **Compiled source text (`Paper.tex:374, 412`)**:
  At `Paper.tex:374`, comparing $p_L = 1$ and $p_L = 1/2$, the text notes that $p_{me}$ decreases when $\lambda_G$ increases (from $5.8$ to $8.1$ at $R_0 = 15, n_c = 25$). At `Paper.tex:412`, comparing $p_L = 1, 1/2, 1/3, 1/5$, the text writes that "$p_{me}$ tends to decrease when $p_L$ decreases", and later summarizes that "$p_{me}$ ... decreases with $p_L$, because the global infection rate $\lambda_G$ reaches higher values."
- **Note**:
  Holding $p_L \in [0, 1]$ fixed, the least fixed point $\bar{q}_{p_L}(v, \pi)$ is non-increasing in $\lambda_G$ (`barQGeneralLocal_anti_lamG`) and $p_{me}^{(p_L)}(v, \pi) = \exp(-\lambda_G (1 - v)(1 - \bar{q}_{p_L}))$ strictly decreases in $\lambda_G$ in the supercritical regime (`pMeGeneralLocal_strictAnti_lamG`). However, decreasing $p_L$ at fixed $(R_0, n_c, v, \pi)$ simultaneously shifts the local SIR final-size weights $P^{k-1}_j(p_L)$ toward smaller local outbreaks $j$, which can increase $\bar{q}_{p_L}$ and even reverse the order of $p_{me}$ near herd immunity (making "`p_{me}` tends to decrease" accurate only away from the $p_L$-specific herd-immunity threshold).
- **Lean verification (`Papers/arxiv_2403_18859/GeneralLocal.lean`, `GeneralLocalBenchmarks.lean`)**:
  - `Papers.arxiv_2403_18859.pMeGeneralLocal_strictAnti_lamG`: linked strict decrease of $p_{me}^{(p_L)}$ in $\lambda_G$ at fixed $p_L$.
  - `Papers.arxiv_2403_18859.pMeGeneralLocal_strictAnti_pL_at_eighty` and `pL_comparison_at_eightyFive`: at $R_0 = 15, n_c = 25, \pi = 1/2$ and $v = 0.80, 0.85$, $p_{me}$ strictly decreases along $p_L = 1 \to 1/2 \to 1/5$.
  - `Papers.arxiv_2403_18859.pL_comparison_at_eightyFive`, `pL_comparison_at_ninety`, and `barQGeneralLocal_half_lt_fifth_at_ninetyThree`: at $v = 0.85, 0.90, 0.93$, $\bar{q}_{1/2} < \bar{q}_{1/5}$ strictly **increases** as $p_L$ drops from $1/2$ to $1/5$.
  - `Papers.arxiv_2403_18859.pL_reversal_at_ninetyFive`: at $v = 0.95$, both $p_L = 1$ and $p_L = 1/5$ are already subcritical ($\bar{q} = p_{me} = 1$), whereas $p_L = 1/2$ remains supercritical ($\bar{q}_{1/2} \le 9/10 < 1$, $p_{me}^{(1/2)} < 1$).

### 4. Minor notational typo (`Paper.tex:230`)

- **Note**: `Paper.tex:230` prints $\lvert \mathcal{E}_{N_u}\rvert > \log _uN$ as a subscript-order typographical variant of $\lvert \mathcal{E}_{N_u}\rvert > \log N_u$ from line 228 immediately preceding it; this is a purely notational slip in a prose remark defining "major outbreak" and does not affect any formal statement or proof.

## Source & Attribution

- **Title**: *Possible counter-intuitive impact of local vaccine mandates for vaccine-preventable infectious diseases*
- **Author(s)**: Maddalena Donà, Pieter Trapman
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.18859 (`arXiv:2403.18859v1`); arXiv physics.soc-ph (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This repository directory provides a formalization in Lean 4 of the mathematical model, analytic derivations, branching-process threshold and escape-probability analysis, converted-parent extension, and appendices of Maddalena Donà and Pieter Trapman, *Possible counter-intuitive impact of local vaccine mandates for vaccine-preventable infectious diseases* (`arXiv:2403.18859v1`, `Paper.tex`), built on `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra `axiom` or `megatheorem` declarations.

Source discrepancies and qualifications identified in `Paper.tex` (the size-biasing weights in equation `Xbar` at line 328, the union-bound wording at line 342, and the Appendix B monotonicity qualification at lines 374 and 412) are documented with compiling counterexamples, reversals, and corrected statements in `## Formalization Notes`. In addition:

- The large-population weak convergence of the finite-population SIR epidemic size $\lvert \mathcal{E}_{N_u}\rvert$ to the approximating Galton–Watson tree $\lvert \mathcal{B}\rvert$ (`Paper.tex:228`, cited from Britton–Pardoux and Andersson–Britton) is background motivation outside the closed-form fixed-point and generating-function equations analyzed in the paper; the finite-$p_G$ class-infection convergence (`beforeapprox`, `Paper.tex:215`) and the birthday-problem household non-collision bound (`distinctHouseholdsProb`, `Paper.tex:225`) are proved directly.
- Numerical figures (`Fig. 1`–`Fig. 11`) are represented via closed-form parameter equations, monotonicity/continuity theorems, exact rational critical coverages (`v_{cr}(0) = 14/15` for `R_0 = 15` and `v_{cr}(0) = 5/6` for `R_0 = 6`), tight rational brackets (`v_{cr}(1/2) ∈ (0.949, 0.950)` and `(0.878, 0.879)`), proven protective/counter-intuitive point evaluations (`v = 0.90, 0.93` and `v = 0.80, 0.83`), Appendix B `R_0 = 15` evaluations (`v = 0.80, 0.85, 0.90, 0.93, 0.95`), and Intermediate-Value-Theorem existence of the switching coverage `v_s`, rather than raster graphics plotting.
- All declarations live inside `namespace Papers.arxiv_2403_18859`.

## Module Map

| File | Mathematical scope (`Paper.tex` sections) |
|:--- |:--- |
| `Papers/arxiv_2403_18859/Model.lean` | Population consistency `\pi ≤ v` (`Sec:Model`), `2 × 2` next-generation matrices `A` and `A'(v, \pi)`, Perron–Frobenius dominant eigenvalues `R_0` and `R_{0,e}`, calibration `\lambda_G`, household reproduction number `R_{*,e}(v, \pi)`, threshold equivalences (`R*`), and closed-form critical vaccination coverage `v_{cr}(\pi)` (`Sec:Analysis`) |
| `Papers/arxiv_2403_18859/Branching.lean` | Binomial and count size-biased unvaccinated class-size distributions (`binomial`), small-`p_G` asymptotic limit (`beforeapprox`), household-level and individual-level birthday-problem non-collision bounds (`distinctHouseholdsProb`, `distinctContactsProb`), compound Poisson Galton–Watson offspring measure and PGF `G(s)` (`qbar`), least fixed-point extinction probability `\bar{q}(v, \pi)` with threshold `\bar{q} = 1 ↔ R_{*,e} ≤ 1`, and escape probabilities `p_{me}` (`xdef`) and `p_{wm}` |
| `Papers/arxiv_2403_18859/MainResults.lean` | Monotonicity of `\bar{q}` and `p_{me}` in `\pi`, counter-intuitive mandate reversal on `[v_{cr}(0), v_{cr}(\pi))` and below `v_{cr}(0)`, protective sub-fixed-point regime, continuity in `v` and existence of switching threshold `v_s`, converted-parent parameterization `v = v_i + v_c` (`Fig. 5`), and quantitative witnesses for measles (`R_0 = 15`) and `R_0 = 6` (`Appendix C`) |
| `Papers/arxiv_2403_18859/SIRFinalSize.lean` | Andersson–Britton SIR classroom final-size distribution `P^n_j(p_L)`, lower-triangular linear system and normalization (`Appendix B`, `Paper.tex:364`), finite directed random-graph reachability equivalence (`0 ≤ P^n_j ≤ 1`, multiplicative diagonal factorization), two-step union bound, and large-class limit `P^n_n → 1` (`Paper.tex:372`) |
| `Papers/arxiv_2403_18859/GeneralLocal.lean` | General-`p_L` Galton–Watson PGF `gwPGFGeneralLocal` (`Barq with pL=1/2`, `Paper.tex:365–370`), consistency at `p_L = 1`, strict convexity and monotonicity, least fixed point `barQGeneralLocal`, criticality threshold `barQGeneralLocal = 1 ↔ householdR0GeneralLocal ≤ 1`, escape probabilities `pMeGeneralLocal`/`pWmGeneralLocal`, and linked strict decrease `pMeGeneralLocal_strictAnti_lamG` in `\lambda_G` at fixed `p_L` (`Paper.tex:374`) |
| `Papers/arxiv_2403_18859/GeneralLocalBenchmarks.lean` | Collapsed weight bounds, Taylor bounds on `exp(-t)`, and certified `R_0 = 15, n_c = 25, \pi = 1/2` comparisons across `p_L = 1, 1/2, 1/5` at `v = 0.80, 0.85, 0.90, 0.93, 0.95` (`Paper.tex:374, 412`), proving both `p_{me}` monotonicity at `v = 0.80, 0.85` and the `\bar{q}`/`p_{me}` reversals at `v = 0.85, 0.90, 0.93, 0.95` |
| `Papers/arxiv_2403_18859/Extensions.lean` | Random class sizes `N_c` (`Appendix A`: general size-biased mean `𝔼[\bar{N}_c - 1] = 𝔼[N_c(N_c - 1)] / 𝔼[N_c]`, `Poisson(m)`, repaired finite, countable `tsum`, discrete measure, and `Poisson(m)` mixture formulas for `Xbar` with counterexample) and `p_L < 1` (`Appendix B`: two-step avoidance and union-bound counterexample, `3 × 3` next-generation matrices `A_{1/m}`, and calibration comparisons) |
| `## Formalization Notes` | Compiled-source statement discrepancies, qualifications, formal repairs, and compiling counterexamples |
