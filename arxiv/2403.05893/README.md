# Estimating the Weight Enumerators of Reed–Muller Codes via Sampling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, theoretical guarantees, and exact
weight-spectrum results of `arXiv:2403.05893v1`, proved inside `namespace Papers.arxiv_2403_05893`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external megatheorems.

## Formalization Notes

The notes below record minor statement discrepancies encountered while formalizing
*Estimating the Weight Enumerators of Reed-Muller Codes via Sampling* by Shreyas Jain,
V. Arvind Rameshwar, and Navin Kashyap (`arXiv:2403.05893v1`). Each item below identifies the
compiled LaTeX location in `arXiv:2403.05893v1`, explains the edge case, states the repaired
condition used in the Lean 4 formalization, and points to a machine-checked counterexample in
`Papers.arxiv_2403_05893.Errata`.

---

### 1. Zero-Temperature Limit of the Gibbs Distribution When $A(\omega) = 0$

- **Source location (`arXiv:2403.05893v1`)**: Section III, `mainresults.tex:43-46`.
- **Source statement**: For a fixed integer $0 \le \omega \le n$ and $E^{(\omega)}(\mathbf{x}) = \lvert w_H(\mathbf{x}) - \omega \rvert$, Equation `(3)` states $\lim_{\beta \to \infty} p_\beta(\mathbf{x}) = p(\mathbf{x})$, where $p(\mathbf{x}) = \frac{1}{Z} \mathbf{1}_{\mathcal{C}^{(\omega)}}(\mathbf{x})$ and $Z = A(\omega) = \lvert \mathcal{C}^{(\omega)} \rvert$.
- **Note**: Regardless of $\beta$, $p_\beta$ is a probability distribution on $\mathcal{C}$ ($\sum_{\mathbf{x} \in \mathcal{C}} p_\beta(\mathbf{x}) = 1$). When $\omega \notin S$ (so $A(\omega) = 0$ and $\mathcal{C}^{(\omega)} = \emptyset$), $p(\mathbf{x})$ is either ill-defined (division by $Z = 0$) or identically $0$ on $\{0, 1\}^n$, whereas $\lim_{\beta \to \infty} p_\beta$ concentrates uniformly on the nonempty set of codewords minimizing $\lvert w_H(\mathbf{c}) - \omega \rvert$ rather than converging to $p$. For example, in $\mathrm{RM}(1, 0) = \{(0, 0), (1, 1)\}$ at $\omega = 1$, $A(1) = 0$ while $p_\beta((0, 0)) = p_\beta((1, 1)) = 1/2$ for all $\beta \in \mathbb{R}$. Note that the partition-function limit $\lim_{\beta \to \infty} Z_\beta = A(\omega)$ (`mainresults.tex:47`) holds unconditionally for all $\omega$, including when $A(\omega) = 0$.
- **Formalization repair & counterexample**:
  - `tendsto_gibbsPartition_weightEnergy_atTop` (`GibbsAndCooling.lean`) proves $\lim_{\beta \to \infty} Z_\beta = A(\omega)$ unconditionally for all $\omega$.
  - `tendsto_gibbsDist_weightEnergy_atTop` (`GibbsAndCooling.lean`) proves $\lim_{\beta \to \infty} p_\beta(\mathbf{x}) = p(\mathbf{x})$ under the natural nonemptiness hypothesis $0 < A(\omega)$, and `tendsto_gibbsDist_minEnergy_atTop` proves unconditional convergence of $p_\beta$ to the uniform distribution on minimum-energy codewords $\{ \mathbf{c} \in \mathcal{C} \mid E(\mathbf{c}) = E_{\min} \}$.
  - `errata_gibbsDist_limit_zero_weightEnum` (`Errata.lean`) verifies the $\mathrm{RM}(1, 0)$, $\omega = 1$ counterexample.

---

### 2. Double Evenness ($4 \mid w_H(\mathbf{c})$) of Self-Dual $\mathrm{RM}(m, \lfloor (m-1)/2 \rfloor)$ at $m = 1$

- **Source location (`arXiv:2403.05893v1`)**: Section IV-A, `numerics.tex:124`.
- **Source statement**: For self-dual RM codes of the form $\mathrm{RM}(m, \lfloor \frac{m-1}{2} \rfloor)$ with odd $m$, those weight enumerators at weights not divisible by $4$ are zero (citing MacWilliams and Sloane, *The Theory of Error-Correcting Codes*, Ch. 15, Cor. 13, p. 447).
- **Note**: At $m = 1$ (which is odd), $\lfloor (m - 1) / 2 \rfloor = 0$ and $\mathrm{RM}(1, 0) = \{(0, 0), (1, 1)\}$ is indeed self-dual, but the all-ones codeword $(1, 1)$ has Hamming weight $2$, which is not divisible by $4$ (since McEliece's divisibility bound $2^{\lceil m / r \rceil - 1}$ requires $r \ge 1$, i.e., odd $m \ge 3$).
- **Formalization repair & counterexample**:
  - `isSelfDual_rmCode_odd` (`ReedMullerFoundations.lean`) proves self-duality of $\mathrm{RM}(m, (m - 1) / 2)$ for all odd $m \ge 1$.
  - `isDoublyEven_rmCode_selfDual` (`ReedMullerFoundations.lean`) proves `BinaryCode.IsDoublyEven (rmCode m ((m - 1) / 2))` for all odd $m \ge 3$.
  - `errata_not_isDoublyEven_rmCode_one_zero` (`Errata.lean`) proves that $m = 1$ is odd and $\mathrm{RM}(1, 0)$ is self-dual, yet $(1, 1) \in \mathrm{RM}(1, 0)$ has weight $2$ so $\mathrm{RM}(1, 0)$ is not doubly even.

---

### 3. Symmetric Upper-Half Weights Omitted in the $\mathrm{RM}(10, 3)$ and $\mathrm{RM}(10, 4)$ Spectrum Theorem

- **Source location (`arXiv:2403.05893v1`)**: Section IV-B, unlabelled theorem at `numerics.tex:316-318`.
- **Source statement**: With $S_{m,r} = \{ 0 \le \omega \le 2^m : A_{m,r}(\omega) > 0 \}$, $S^<_{m,r} = \{ \omega \in S_{m,r} : \omega < 2.5 \cdot 2^{m-r} \}$, and $\tilde{S}^>_{m,r} = \{ \omega : 2.5 \cdot 2^{m-r} \le \omega \le 2^{m-1} \text{ and } 2^{\lceil m/r \rceil - 1} \mid \omega \}$, the theorem states $S_{10,3} = S^<_{10,3} \cup \tilde{S}^>_{10,3}$ and $S_{10,4} = S^<_{10,4} \cup \tilde{S}^>_{10,4}$.
- **Note**: Every element of $S^<_{10,r} \cup \tilde{S}^>_{10,r}$ for $r \in \{3, 4\}$ satisfies $\omega \le 512 = 2^{10-1}$, whereas the full weight spectrum $S_{10,r}$ is symmetric about $512$ (`numerics.tex:124, 315`) and contains weights in $(512, 1024]$ — in particular $\omega = 1024$ from the all-ones codeword, as well as $1024 - \omega$ for every $\omega \in S^<_{10,r} \cup \tilde{S}^>_{10,r}$. The union $S^<_{10,r} \cup \tilde{S}^>_{10,r}$ is the exact lower half $S_{10,r} \cap [0, 512]$, which determines the full spectrum via $\omega \mapsto 1024 - \omega$.
- **Formalization repair & counterexample**:
  - `halfWeightSpectrum_10_3` and `halfWeightSpectrum_10_4` (`WeightSpectrumRM10.lean`) prove $\{ \omega \in S_{10,r} \mid \omega \le 512 \} = S^<_{10,r} \cup \tilde{S}^>_{10,r}$ for $r = 3, 4$.
  - `weightSpectrum_rm_10_3` and `weightSpectrum_rm_10_4` (`WeightSpectrumRM10.lean`) prove $S_{10,r} = (S^<_{10,r} \cup \tilde{S}^>_{10,r}) \cup \{ 1024 - \omega \mid \omega \in S^<_{10,r} \cup \tilde{S}^>_{10,r} \}$ for $r = 3, 4$.
  - `errata_weightSpectrum_rm_10_3_ne_lower_half` and `errata_weightSpectrum_rm_10_4_ne_lower_half` (`Errata.lean`) verify that $1024 \in S_{10,r} \setminus (S^<_{10,r} \cup \tilde{S}^>_{10,r})$.

---

### 4. Positivity and Nonnegativity Hypotheses in the Dyer–Frieze Product Estimator Theorem

- **Source location (`arXiv:2403.05893v1`)**: Appendix I, `app-theoretical-guarantees.tex:4-18`.
- **Source statement**: Fix $\epsilon \ge 0$. Let $U_1, \dots, U_\ell$ be independent random variables with $\mathbb{E}[U_i^2] / (\mathbb{E}[U_i])^2 \le B$ for some $B \ge 0$, and let $V_i$ be the average of $16 B \ell / \epsilon^2$ independent samples distributed as $U_i$ (implicitly also independent across $i$, as explicitly stated for $X_{i,j}$ in `mainresults.tex:84, 96`). Set $\widehat{U} = \prod_{i=1}^\ell U_i$ and $\widehat{V} = \prod_{i=1}^\ell V_i$. Then $\Pr[(1 - \epsilon) \mathbb{E}[\widehat{U}] \le \widehat{V} \le (1 + \epsilon) \mathbb{E}[\widehat{U}]] \ge 3/4$.
- **Note**: Three standing conditions from Dyer and Frieze (*Computing the volume of convex bodies: a case where randomness provably helps*, 1991) and Štefankovič, Vempala, and Vigoda (*Adaptive simulated annealing*, Theorem 2.1, 2009) — all of which hold automatically for the paper's Gibbs ratio variables $X_i = \exp(-E(\mathbf{c})/n) \in [e^{-1}, 1]$ in Corollary I.1 — are omitted in the transcribed statement of Theorem I.1:
  1. **$\epsilon > 0$**: At $\epsilon = 0$, $16 B \ell / \epsilon^2$ divides by zero, and for any non-degenerate discrete variable (e.g., $U_1 \in \{0, 2\}$ equally likely, $B = 2$), a finite sample mean can miss $\mathbb{E}[U_1] = 1$ with probability $1$ (for odd sample counts) or $> 1/4$.
  2. **$\mathbb{E}[U_i] > 0$**: If $\prod_{i=1}^\ell \mathbb{E}[U_i] < 0$ (e.g., $\ell = 1$, $U_1 = -1$ a.s., $B = 1$, $\epsilon = 4$, $t = 1 \ge 16 / 16$), then $(1 - \epsilon) \mathbb{E}[\widehat{U}] > (1 + \epsilon) \mathbb{E}[\widehat{U}]$, so the target interval $[3, -5]$ is empty and has probability $0$.
  3. **Almost-sure nonnegativity $U_i \ge 0$ (when $\epsilon \ge 3$)**: Chebyshev's inequality uses $\exp(\epsilon^2 / 16) - 1 \le \epsilon^2 / 4$, which holds only for small $\epsilon$ ($\exp(x/16) - 1 \le x/4$ fails for large $x$). For $\epsilon \ge 3$, Theorem 2.1 of Štefankovič–Vempala–Vigoda relies on $U_i \ge 0$ so that $(1 - \epsilon) \mathbb{E}[\widehat{U}] \le 0 \le \widehat{V}$ holds automatically and Markov's inequality bounds the upper tail by $1 / (1 + \epsilon) \le 1/4$. Without $U_i \ge 0$, even with $\epsilon > 0$ and $\mathbb{E}[U_i] = 1 > 0$, taking $\ell = 2$, $B = 225/2$, $\epsilon = 60$, $t = 16 B \ell / \epsilon^2 = 1$, and independent $U_1, U_2 \in \{-8, 10\}$ equally likely gives $\mathbb{E}[U_i] = 1$, $\mathbb{E}[U_i^2] = 82 \le 225/2$, yet $\widehat{V} = U_1 U_2 \in \{-80, 64, 100\}$ lies outside $[1 - \epsilon, 1 + \epsilon] = [-59, 61]$ with probability $1$.
- **Formalization repair & counterexample**:
  - `dyerFrieze_product_bound` (`DyerFriezeGuarantees.lean`) proves the theorem for all $\epsilon > 0$ and integer $t \ge 16 B \ell / \epsilon^2$ under joint independence across $(i, j)$, $0 \le^{\text{a.e.}} S_{i,j}$, and $\mathbb{E}[S_{i,j}] > 0$.
  - `annealedEstimator_guarantee` (`DyerFriezeGuarantees.lean`) discharges all of these hypotheses unconditionally for the paper's Gibbs ratio variables $X_{i,j} = \exp(-E(\mathbf{c}_{i,j}) / n) \in [e^{-1}, 1]$ with $B = e^2$ and any $\epsilon > 0$.
  - `errata_dyerFrieze_eps_zero_counterexample`, `errata_dyerFrieze_neg_mean_counterexample`, and `errata_dyerFrieze_signed_pos_mean_counterexample` (`Errata.lean`) establish all three counterexamples.

---

### Minor Editorial Notes (Non-Blocking)

- In Equation `(2)` (`mainresults.tex:40`), the summation dummy index is written $\mathbf{c} \in \mathcal{C}$ while the summand writes $e^{-\beta \cdot E(\mathbf{x})}$; `gibbsPartition` sums $\exp(-\beta E(\mathbf{c}))$ over $\mathbf{c} \in \mathcal{C}$.
- In Step 5 of Algorithm 2 (`mainresults.tex:157`), the affine shift is written $\mathbf{b} \in \{0, 1\}^n$ where $\mathbf{b} \in \mathbb{F}_2^m$ is intended so that $\mathbf{z} = \mathbf{x} \cdot A + \mathbf{b} \in \mathbb{F}_2^m$ in Step 6; `sampleAffineFlat` and `flatSampleMap` take $b : \mathrm{Fin}\, m \to \mathrm{ZMod}\, 2$.
- In Step 6 of Algorithm 4 (`numerics.tex:16-18`), $\beta$ is incremented before drawing samples, whereas Algorithm 1 (`mainresults.tex:82-84, 111`) draws $\mathbf{c}_{i,j}$ from $p_{\beta_{i-1}}$; `practicalTrajectory_terminates_le` proves termination of the adaptive loop in at most $\lceil \lvert \mathcal{C} \rvert / \delta \rceil$ iterations for any sequence of step factors $Y_k \in [0, 1]$, which applies under either indexing convention since $E(\mathbf{c}) \ge 0 \implies \exp(-E(\mathbf{c})/n) \in (0, 1]$.

## Source & Attribution

- **Title**: *Estimating the Weight Enumerators of Reed-Muller Codes via Sampling*
- **Author(s)**: Shreyas Jain, V. Arvind Rameshwar, Navin Kashyap
- **Copyright**: Copyright © 2024 Shreyas Jain, V. Arvind Rameshwar, Navin Kashyap (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05893 (`arXiv:2403.05893v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Highlights

Every mathematical definition, proposition, theorem, corollary, algorithmic invariant, and exact
weight-spectrum claim in the compiled LaTeX source (`conf-wtdist-wtspec-arxiv.tex`,
`preliminaries.tex`, `mainresults.tex`, `numerics.tex`, `app-theoretical-guarantees.tex`, and
`app-codewords.tex`) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
under standard Lean axioms:

1. **Binary Reed–Muller Foundations (`ReedMullerFoundations.lean`)**:
   - Equivalence of `rmCode m r` (`TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m`) with degree-$\le r$
     multivariate Boolean polynomial evaluations (`mem_rmCode_iff_exists_eval`), linear independence
     of square-free monomials (`linearIndependent_rmMonomials`), dimension $\binom{m}{\le r}$
     (`finrank_rmCode`), and size $2^{\binom{m}{\le r}}$ (`card_rmCode`).
   - Euclidean dual $\mathrm{RM}(m, m - r - 1)$ (`euclideanDual_rmCode`), self-duality of
     $\mathrm{RM}(m, (m - 1)/2)$ for odd $m$ (`isSelfDual_rmCode_odd`), dimension maximality among
     $r \le (m - 1)/2$ (`finrank_rmCode_le_selfDual`), weight symmetry $A_{m,r}(2^m - w) = A_{m,r}(w)$
     (`rmCode_weightDistribution_symm`), minimum distance $2^{m - r}$ (`hammingMinDist_rmCode`),
     and affine-flat minimum-weight span (`mem_rmMinWeightSet_iff_flatIndicator`,
     `rmCode_eq_span_rmMinWeightSet`).
   - Constant-fiber bijection and exact uniformity of sampling minimum-weight codewords via uniform
     full-rank $(m - r) \times m$ binary matrices and shifts (`card_fiber_flatSampleMap`,
     `pmf_map_flatSampleMap_uniform`).
   - McEliece weight divisibility by $2^{\lceil m / r \rceil - 1}$ for $1 \le r \le m$
     (`isDivisible_rmCode`) and double evenness ($4 \mid w_H(\mathbf{c})$) of self-dual
     $\mathrm{RM}(m, (m - 1)/2)$ for odd $m \ge 3$ (`isDoublyEven_rmCode_selfDual`).

2. **Recursive Generator Matrix, Information Set & Plotkin Encoding (`ReedMullerGeneratorMatrix.lean`)**:
   - MSB-first lexicographic bijection `lexIndexEquiv m : (Fin m → ZMod 2) ≃ Fin (2 ^ m)` and
     order-preservation (`lexIndexEquiv_strictMono`).
   - Recursive Plotkin block generator matrix `rmGenMatrix m r` (`rmGenMatrix_succ_succ_eq_fromBlocks`),
     row linear independence (`linearIndependent_row_rmGenMatrix`), and generator-matrix theorems
     (`rmCodeGenMatrix_isGeneratorMatrix`, `rmGenMatrix_isGeneratorMatrix`).
   - Information set $\mathcal{I}_{m,r} = \{ \mathbf{b} \in \mathbb{F}_2^m : w_H(\mathbf{b}) \le r \}$
     (`rmInfoSet`), recursive determinant $\det \overline{G}_{m,r} = 1$ (`rmInfoSubmatrix_det`,
     `rmInfoSubmatrix_isUnit`), `TauCeti.IsInformationSet` certificate (`isInformationSet_rmInfoSet`),
     systematic recovery $\mathbf{u} = \mathbf{c}(\mathcal{I}_{m,r}) \cdot \overline{G}_{m,r}^{-1}$
     (`vecMul_rmCodeGenMatrix_eq_iff`), and fast recursive Plotkin encoding (`rmEncode`,
     `vecMul_rmGenMatrix_eq_rmEncode`).

3. **Gibbs Distributions, Cooling Schedule & Annealed Importance Estimator (`GibbsAndCooling.lean`)**:
   - Constant-weight subcode `constWeightSet`, weight enumerator `weightEnum`, weight spectrum
     `weightSpectrum`, target uniform distribution `targetGroundDist`, weight energy `weightEnergy`,
     Gibbs partition function `gibbsPartition`, and Gibbs measure `gibbsDist` / `gibbsCodePMF`
     bridged to `ProbabilityTheory.normalizedDensityMeasure`
     (`gibbsCodePMF_toMeasure_eq_normalizedDensityMeasure`).
   - Zero-temperature convergence $Z_\beta \to A(\omega)$ (`tendsto_gibbsPartition_weightEnergy_atTop`),
     $p_\beta \to p$ when $A(\omega) > 0$ (`tendsto_gibbsDist_weightEnergy_atTop`), general
     minimum-energy concentration (`tendsto_gibbsDist_minEnergy_atTop`), and non-asymptotic bounds
     $0 \le Z_\beta - A(\omega) \le (\lvert \mathcal{C} \rvert - A(\omega)) e^{-\beta}$ and
     $Z_\beta = (1 + \delta) A(\omega)$ with $0 \le \delta \le 2^n e^{-\beta}$
     (`gibbsPartition_sub_weightEnum_le`, `exists_relError_gibbsPartition`).
   - Linear cooling schedule $\beta_i = i / n$ (`linearCooling`), telescoping product
     (`gibbsPartition_telescoping`), step expectation $Z_{\beta_i} / Z_{\beta_{i-1}} =
     \mathbb{E}_{p_{\beta_{i-1}}}[\exp(-E(\mathbf{c})/n)]$ (`gibbsPartition_ratio_eq_expectation`),
     and exact unbiasedness $\mathbb{E}[\widehat{Z}_{\beta^\star}] = Z_{\beta^\star}$ of Algorithm 1
     both abstractly and on the canonical product probability space `canonicalAnnealedMeasure`
     (`integral_annealedEstimator_eq`, `integral_canonicalEstimator_eq`).

4. **Nearest-Neighbor Metropolis Sampler, Ergodicity & Spectrum Check (`MetropolisSampler.lean`)**:
   - Symmetric nearest-neighbor proposal `proposalMatrix`, row-stochasticity
     (`isStochasticMatrix_proposalMatrix`), and exact pushforward equivalence with uniform
     $(m - r)$-flat sampling (`pmf_map_rmProposalStep_eq_proposalMatrix`, Algorithm 2 Steps 5–7).
   - Metropolis transition matrix `metropolisMatrix`, bridge to `ProbabilityTheory.mhKernel`
     (`metropolisMatrix_eq_toMatrix_mhKernel`), detailed balance (`isReversibleMeasure_metropolisMatrix`),
     and Gibbs stationarity (`isStationaryMeasure_metropolisMatrix`).
   - Irreducibility from spanning $\Delta$ (`isIrreducible_metropolisMatrix`,
     `isIrreducible_rmMetropolis`), aperiodicity from any strict neighbor energy drop
     (`isPrimitive_metropolisMatrix_of_strictMono`), and unconditional primitivity and
     total-variation convergence to $p_\beta$ for $\mathrm{RM}(m, r)$ across all $1 \le r \le m$,
     $\beta > 0$, and $\omega \in \mathbb{N}$ (`isPrimitive_rmMetropolis`,
     `tendsto_maxTvDist_rmMetropolis`, `exists_mixing_rmMetropolis`).
   - Soundness $\hat{S} \subseteq S$ of the weight-spectrum check Algorithm 3
     (`sampledSpectrum_subset_weightSpectrum`) and the $\lceil \lvert \mathcal{C} \rvert / \delta \rceil$
     iteration bound for adaptive cooling Algorithm 4 (`practicalTrajectory_terminates_le`).

5. **Dyer–Frieze Concentration, Median-of-Means & Complexity Comparisons (`DyerFriezeGuarantees.lean`)**:
   - Repaired Dyer–Frieze product estimator bound (`dyerFrieze_product_bound`), annealed estimator
     concentration with $B = e^2$ and $t \ge 16 e^2 \ell / \epsilon^2$ (`annealedEstimator_guarantee`),
     and combined $(1 \pm \epsilon)(1 + \delta) A(\omega)$ guarantee
     (`annealedEstimator_weightEnum_guarantee`).
   - Deterministic median count lemma (`card_bad_ge_of_centralSampleMedian_not_mem_Icc`),
     exponential amplification $(\sqrt{3}/2)^{2T+1} \le \gamma$ (`medianOfMeans_amplification`),
     and explicit $T = O(\log \gamma^{-1})$ repetition bounds (`medianOfMeansRepetitions`,
     `medianOfMeans_repetitions_bound`, `medianOfMeans_repetitions_isBigO`,
     `exists_medianOfMeans_repetitions`).
   - Polynomial sample complexity $\Theta(n^6)$ (`totalSamples_isTheta_pow_six`) and
     $2^n e^{-c' n^2} = o(1)$ (`relError_bound_isLittleO_one`) contrasted against exponential
     brute-force search $\min(2^k, 2^{n-k})$ (`bruteForce_exp_lower_bound`) and Sarwate coset count
     $\lvert \mathrm{RM}(m-1, \frac{m-1}{2}) / \mathrm{RM}(m-1, \frac{m-3}{2}) \rvert =
     2^{\binom{m-1}{(m-1)/2}}$ across all odd $m \ge 1$ (`sarwate_coset_card`,
     `sarwate_coset_card_rmCode`) with central binomial asymptotic
     $\binom{m-1}{(m-1)/2} = \Theta(2^m / \sqrt{m-1})$ (`centralBinom_isTheta`,
     `oddMiddleChoose_isTheta`).

6. **Exact Weight Spectra of $\mathrm{RM}(10, 3)$ and $\mathrm{RM}(10, 4)$ (`WeightSpectrumRM10.lean`)**:
   - Explicit degree-verified $5 + 5$ bilinear Boolean polynomial witnesses certifying all $25$
     candidate weights in $\tilde{S}^>_{10, 3} = \{320, 328, \dots, 512\}$
     (`rmCandUpperHalf_subset_weightSpectrum_10_3`) and all $89$ candidate weights in
     $\tilde{S}^>_{10, 4} = \{160, 164, \dots, 512\}$ (`rmCandUpperHalf_subset_weightSpectrum_10_4`).
   - Exact lower-half spectrum identities (`halfWeightSpectrum_10_3`, `halfWeightSpectrum_10_4`) and
     symmetrized full weight spectra (`weightSpectrum_rm_10_3`, `weightSpectrum_rm_10_4`).
   - Exact Hamming-weight verification of all $6$ generator-matrix message vectors $\mathbf{u} G_{10,r}$
     tabulated in Appendix III Tables III and IV (`hammingNorm_rmEncode_tab3_328`, `_480`, `_512`,
     `hammingNorm_rmEncode_tab4_164`, `_216`, `_512`).

Empirical numerical rate-estimate tables for $\mathrm{RM}(11, 5)$ (Table I and Table II in Appendix II)
and the empirical comparison plot Figure 1 (`plot_wtdist_94.png`) report floating-point Monte Carlo
outputs rather than mathematical theorems; the underlying estimators, cooling schedules, and error
bounds are formalized in `GibbsAndCooling.lean`, `MetropolisSampler.lean`, and
`DyerFriezeGuarantees.lean`. Four minor statement discrepancies in `arXiv:2403.05893v1` (with
machine-checked counterexamples in `Errata.lean`) are documented in `## Formalization Notes`.
