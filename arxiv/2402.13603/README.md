# Coding Theorems for Repetition and Superposition Codes over Binary-Input Output-Symmetric Channels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of **`arXiv:2402.13603v1`** in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with all paper-specific declarations placed strictly inside `namespace Papers.arxiv_2402_13603`.

## Formalization Notes

### Statement and Proof Discrepancies — `arXiv:2402.13603v1`

This document records three mathematical discrepancies identified while formalizing Yixin Wang and Xiao Ma, *Coding Theorems for Repetition and Superposition Codes over Binary-Input Output-Symmetric Channels* (`arXiv:2402.13603v1`). Each entry cites the compiled LaTeX source (`Coding_Theorems_for_Repetition_and_Superposition_Codes_over_Binary_Input_Output_Symmetric_Channels.tex`), provides a compiling counterexample on canonical channel/source models in `Papers/arxiv_2402_13603/WitnessesAndErrata.lean` under all standing assumptions, and states the adjusted formulations used in the formalization.

---

### 1. Endpoint Behavior of $I_0(p)$ and $E(p, R)$ at $p = 1$ (Lemma 1 and Theorem 3)

- **Source location**: Section IV.A, Lemma 1 (, lines 284–290); Section IV.B, Theorem 3 (, lines 366–371).
- **Compiled statement**:
  - Lemma 1 states that the partial mutual information $I_0(p)$ is continuous, differentiable, and increasing from $I_0(0) = 0$ to $I_0(1)$ on $0 \le p \le 1$.
  - Theorem 3 states on all of $p \in [0, 1]$ that $E_0(p, \gamma)$ and $E(p, R)$ are increasing in $p$, and that $E(p, R) > 0$ whenever $R < I_0(p)$.
- **Note**: For BIOS channels that do not satisfy the support-inclusion condition $\mathrm{supp}(W(\cdot \mid 0)) \subseteq \mathrm{supp}(W(\cdot \mid 1))$—such as the binary erasure channel $\mathrm{BEC}(\varepsilon)$ with $0 < \varepsilon < 1$, or the noiseless binary channel—the mixture output probability $P(y) = (1 - p) W(y \mid 0) + p W(y \mid 1)$ tends to $0$ as $p \to 1^-$ at any output $y$ with $W(y \mid 0) > 0 = W(y \mid 1)$. On $\mathrm{BEC}(1/2)$, $I_0(p) = \frac{1}{2}\log_2\frac{1}{1 - p} \to +\infty$ as $p \to 1^-$, so $I_0$ is not continuous or finitely differentiable at $p = 1$, and evaluating Eq. (3) directly at $p = 1$ encounters $W(\mathrm{some}\,0 \mid 0) / P(\mathrm{some}\,0) = (1/2)/0$. Similarly, whenever $W(\cdot \mid 0)$ and $W(\cdot \mid 1)$ have disjoint supports, the inner sum in $E_0(1, \gamma)$ (Eq. 11) vanishes for every $\gamma \in (0, 1]$, making $-\log_2(\cdot)$ singular at $p = 1$.
- **Compiling counterexample**: [`Papers.arxiv_2402_13603.errata_partialMutualInfo₀_endpoint_bec`](Papers/arxiv_2402_13603/WitnessesAndErrata.lean#L157) constructs `W := becZMod2 (1 / 2)` (a valid non-degenerate BIOS channel) and `noiselessZMod2Channel`, and proves:
  1. at `p = 1`, `(W 0 (some 0)).toReal ≠ 0` while `(1 - 1) * (W 0 (some 0)).toReal + 1 * (W 1 (some 0)).toReal = 0`;
  2. for every `p < 1`, `partialMutualInfo₀ W p = (1 / 2) * Real.logb 2 (1 / (1 - p))`, and `Filter.Tendsto (partialMutualInfo₀ W) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop`;
  3. for every `γ ∈ Set.Ioc (0 : ℝ) 1`, `partialGallagerBase noiselessZMod2Channel 1 γ = 0`.
- **Formalization**:
  - For arbitrary BIOS channels, all regularity, monotonicity, derivative, and positivity results hold cleanly on the half-open interval $p \in [0, 1)$ (`hasDerivAt_partialMutualInfo₀`, `continuousOn_partialMutualInfo₀`, `partialMutualInfo₀_monotoneOn`, `partialErrorExponent_mono_p`, `partialErrorExponent_pos_of_lt` in `Preliminary.lean` and `PartialErrorExponent.lean`), which covers all inputs $\rho(\bm w) \in [0, 1/2]$ arising in the coding theorems.
  - On the closed interval $p \in [0, 1]$, the same statements hold under the explicit support-inclusion assumption `∀ y, W 0 y ≠ 0 → W 1 y ≠ 0` (`hasDerivAt_partialMutualInfo₀_of_support`, `continuousOn_partialMutualInfo₀_of_support`, `partialMutualInfo₀_monotoneOn_of_support`, `partialMutualInfo₀_strictMonoOn_of_support` in `Preliminary.lean`).

---

### 2. Global Typical-List Suffix Projection Bound in the Proof of Theorem 2

- **Source location**: Section IV.D (, lines 610–617 and 715–722).
- **Compiled statement**: In the proof of Theorem 2, the decoder forms the global empirical-entropy list $\mathscr{L} = \{\tilde{\bm u} \in \mathbb{F}_2^K : H(P_{\tilde{\bm u}}) \le H(U) + \delta\}$ (Eq. 36, line 611), and line 614 claims that for $K' < K$ sufficiently large, the set $\mathscr{L}'$ obtained by discarding the first $K - K'$ coordinates of sequences in $\mathscr{L}$ satisfies $|\mathscr{L}'| \le \exp[K'(H(U) + \delta)]$. Line 716 later uses this bound for $K' = k(m - \tau(\bm w))$, where $\tau(\bm w)$ can be as large as $m - T$.
- **Note**: For any $K'$ small enough relative to $K$ that the remaining $K - K'$ prefix bits can adjust the total Hamming weight to match the empirical distribution of the source (for instance $K = 10 K'$ for a Bernoulli($1/10$) source, so $K' < K$ can be arbitrarily large), **every** binary vector $\tilde{\bm u}' \in \mathbb{F}_2^{K'}$ extends to some $\tilde{\bm u} \in \mathscr{L}$ (and in fact lies in `weakTypicalSet K pU δ` as well). Consequently $\mathscr{L}' = \mathbb{F}_2^{K'}$ and $|\mathscr{L}'| = 2^{K'} > \exp[K'(H(U) + \delta)]$ whenever $H(U) + \delta < 1$, for arbitrarily large $K'$.
- **Compiling counterexample**: [`Papers.arxiv_2402_13603.errata_globalList_suffix_counterexample`](Papers/arxiv_2402_13603/WitnessesAndErrata.lean#L199) takes `pU := bernoulliPMF (1 / 10)` (`H(U) < 1`), `δ = 1 / 20`, and quantifies universally over **every** `K' ≥ 1` with `K := 10 * K'`, proving for both the Eq. (36) empirical-entropy list `L_type` and `weakTypicalSet K pU δ`:
  1. `L'_type = Set.univ` and `L'_weak = Set.univ` in `Fin K' → ZMod 2`;
  2. `(2 : ℝ) ^ (K' * (pmfEntropyBase 2 pU + δ)) < Nat.card L'_type` and `(2 : ℝ) ^ (K' * (pmfEntropyBase 2 pU + δ)) < Nat.card L'_weak`.
- **Formalization**: Theorem 2 itself remains true as stated by replacing the global list $\mathscr{L}$ with `suffixTypicalList m k pU δ (T m)` (`Preliminary.lean`), the intersection over all suffix start indices $s \in [0 : m]$ with $m + 1 - s \ge T$ ($T = \lfloor \sqrt{m+1} \rfloor$) of vectors whose suffix of length $(m + 1 - s) k$ lies in `weakTypicalSet ((m + 1 - s) * k) pU δ`. Because there are at most $m + 1$ such suffix conditions and each non-typical tail decays exponentially in $(m + 1 - s) k \ge T k = \Omega(\sqrt{m})$ (`exists_exp_bound_weakTypicalSet_compl`), a union bound over $s$ still sends the non-list probability to $0$ (`tendsto_suffixTypicalList_compl_zero`), while every prefix fiber of length $(m - \tau)k$ for $\tau \le m - T$ has cardinality at most $2^{k(m-\tau)(H(U)+\delta)}$ (`card_suffixTypicalList_prefix_fiber_le`, `card_convShiftedList_prefix_fiber_le`), proving Theorem 2 faithfully.

---

### 3. Whole-Vector Error Claim on the Truncated Conv-RaS Matrix in the Proof of Theorem 2

- **Source location**: Section IV.D (, lines 596–628, 655–686, and 751–768).
- **Compiled statement**: While Theorem 2 (Section III.B, lines 253–256) asserts that the **first error event probability** $\mathrm{Pr}\{\bm u^{(0)} \neq \hat{\bm u}^{(0)}\} \le \epsilon$ on the truncated matrix `G` of Eq. (35) (line 597), the proof in lines 623–628 and 655–686 sums over all nonzero weight profiles $1 \le W_H(\bm w) \le 2T$—including profiles with $w_0 = 0$—and concludes at lines 761–768 that the **whole-vector** error probability satisfies $\mathrm{Pr}\{\mathrm{error}\} \le \epsilon$ before deducing $\mathrm{Pr}\{\bm u^{(0)} \neq \hat{\bm u}^{(0)}\} \le \epsilon$.
- **Note**: On the truncated $(m + 1)k \times (m + 1)(n - k)$ upper block-triangular matrix `G.trunc` of Eq. (35), the final message sub-block $\bm u^{(m)}$ only affects the final $(n - k)$-bit parity block $\mathbf{G}_{m,m}$. Over any noisy channel with nonzero erasure or crossover probability (e.g., $\mathrm{BEC}(1/2)$) and uniform source $P(0) = P(1) = 1/2$, the event that all $r = n - k$ parity bits of the final block are erased occurs with probability $2^{-r}$ independently of $m$, leaving the decoder with zero information about $\bm u^{(m)} \in \mathbb{F}_2^k$. Thus whole-vector decoding on `G.trunc` necessarily incurs $\mathrm{FER} \ge (1 - 2^{-k}) 2^{-(n - k)} > 0$ for every $m$ and every matrix `G`, even when the capacity condition $k H(U) < (n - k) C(W)$ holds. Furthermore, for $w_0 = 0$, the prefix weight profiles $\bm w^1 = (w_0)$ are zero, so the average exponent at line 681 does not strictly apply unless $\bm u^{(0)} \neq \bm 0$.
- **Compiling counterexample**: [`Papers.arxiv_2402_13603.errata_truncConv_wholeVector_counterexample`](Papers/arxiv_2402_13603/WitnessesAndErrata.lean#L404) constructs `W := becZMod2 (1 / 2)` and uniform binary source `pU := PMF.uniformFintype (ZMod 2)` and proves for **every** $m \in \mathbb{N}$ that:
  1. for $(k, n) = (1, 4)$, the capacity condition $1 \cdot H(U) < (4 - 1) C(W)$ holds (`1 < 3/2`), yet every `G : ConvRaSMatrix 1 3 m` and whole-vector decoder on `G.trunc` satisfies `1 / 16 ≤ fer (becZMod2 1) W pU G.trunc dec`;
  2. for $(k, n) = (2, 3)$, every `G : ConvRaSMatrix 2 1 m` and whole-vector decoder on `G.trunc` satisfies `3 / 8 ≤ fer (becZMod2 1) W pU G.trunc dec`.
- **Formalization**: Theorem 2 itself (`theorem_for_conv` in `ConvCodingTheorem.lean`) is proved by restricting the competing list in Eq. (36) and the low-weight union bound strictly to sequences with $\tilde{\bm u}^{(0)} \neq \bm u^{(0)}$ (so every shifted error vector has $u^{(0)} \neq 0$, hence $w_0 \ge 1$ and $\rho(\bm w^i) \ge \rho_1 > 0$ for every prefix $i$), yielding `firstErrorEventProb W pU G dec₀ ≤ ε` directly. For whole-frame decoding of $M = m^3$ data sub-blocks with vanishing error rate, the Remark at line 770 terminates the Conv-RaS code by padding $m$ zero sub-blocks (`terminatedConvRaSRate_eq`, `convRaSEncodeSegment_terminated_zero`, and the decision-feedback union bound `terminatedConvRaS_frameError_le`).

## Source & Attribution

- **Title**: *Coding Theorems for Repetition and Superposition Codes over Binary-Input Output-Symmetric Channels*
- **Author(s)**: Yixin Wang, Xiao Ma
- **Copyright**: Copyright © 2024 Yixin Wang, Xiao Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13603 (`arXiv:2402.13603v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**:
  - Formalizes all analytical coding theorems, preliminary lemmas, structural ensembles, and remarks from `arXiv:2402.13603v1` (Sections II–IV, Appendix, and the time-invariant delay representation of Section V, Eq. (54)) for **finite-alphabet** binary-input output-symmetric (BIOS) memoryless channels (`[Fintype V]`, `[Fintype Y]`, matching the discrete-alphabet proofs in Sections IV.A–IV.D).
  - Continuous-output BI-AWGN numerical plots (Example 1 / Fig. 4) and Monte Carlo BER/FER simulation curves (Section V, Examples 2–5 / Figs. 5–8) are outside the discrete-alphabet theorem scope and are not formalized.
  - Ratio theorems (`theorem_for_block_code_ratio`, `corollary_JSCC`, `theorem_for_conv_ratio`) explicitly carry positivity hypotheses (`0 < H(U|V)`, `0 < C(W)`, or `0 < H(U)`) matching non-degenerate division; the equivalent product forms (`theorem_for_block_code`, `theorem_for_conv`) require no denominator positivity guard.
  - Three statement/proof discrepancies discovered in `arXiv:2402.13603v1`—the endpoint $p = 1$ singularity of $I_0(p)$ and $E(p, R)$ without support inclusion (Lemma 1 / Theorem 3), the global typical-list suffix projection bound in the proof of Theorem 2, and whole-vector vs. first-error-event decoding on the truncated matrix—are amended in the theorem proofs and backed by compiling Lean counterexamples documented in [Formalization Notes](#formalization-notes).

## Module Map & Canonical Carriers

- **Root module**: [`Papers/arxiv_2402_13603.lean`](Papers/arxiv_2402_13603/)
- **Paper submodules** (`Papers/arxiv_2402_13603/`):
  - [`Defs.lean`](Papers/arxiv_2402_13603/Defs.lean) — Systematic linear coding model, block RaS ensemble, CPM superposition realization (Fig. 2), associated parity-check code, Conv-RaS and truncated Conv-RaS ensembles, time-invariant delay operator (Eq. 54), partial mutual information, and partial Gallager error exponents.
  - [`Preliminary.lean`](Papers/arxiv_2402_13603/Preliminary.lean) — Lemma 1 (`partialMutualInfo₀` continuity, differentiability, monotonicity, and `[0, 1]` support-inclusion extension), Lemma 2 & Appendix (`parityBitProb` law, lower bound, high-weight parity bound, and Conv-RaS segment distribution/independence), and Lemma 3 (conditional typicality and `suffixTypicalList` bounds).
  - [`PartialErrorExponent.lean`](Papers/arxiv_2402_13603/PartialErrorExponent.lean) — Theorem 3 (Gallager list-error bounds without pairwise independence, single-letter, uniform-upper, and Conv-RaS segmented versions, monotonicity/antitonicity, derivative at $\gamma = 0$, positivity for $R < I_0(p)$, and uniform Conv-RaS exponent positivity).
  - [`BlockCodingTheorem.lean`](Papers/arxiv_2402_13603/BlockCodingTheorem.lean) — Section IV.C two-step decoder (`twoStepListDecoder`), BIOS zero-codeword reduction, low- and high-weight profile bounds, Theorem 1 (`theorem_for_block_code` and `ber`/ratio variants), and Corollaries 1–4.
  - [`ConvCodingTheorem.lean`](Papers/arxiv_2402_13603/ConvCodingTheorem.lean) — Section IV.D suffix-typicality ML decoder (`convSuffixTypicalDecoder`), Theorem 2 (`theorem_for_conv`, `theorem_for_conv_ratio`), terminated Conv-RaS rate and sequential union bound (Section IV.D Remark), and Eq. (54) delay-operator equivalence.
  - [`WitnessesAndErrata.lean`](Papers/arxiv_2402_13603/WitnessesAndErrata.lean) — Joint non-vacuity witnesses (`nonvacuity_theorem1_and_theorem2_witness`) and the three compiling `## Formalization Notes` counterexamples.
- **Canonical upstream carriers reused**:
  - `PaperLib.InformationTheory.ChannelCapacity.OutputSymmetric` (`DiscreteChannel (ZMod 2)`, `IsOutputSymmetric`, `dmcExtend`, `channelJointPMF`, `channelMutualInfo`, `infoCapacity`, `bscZMod2`, `becZMod2`, `noiselessZMod2Channel`)
  - `PaperLib.InformationTheory.Entropy.TypicalSet` (`pmfEntropyBase`, `pmfCondEntropyBase`, `weakTypicalSet`, `jointTypicalSet`, `condTypicalSlice`, `tendsto_jointTypicalSet_compl_prob_zero`)
  - `PaperLib.InformationTheory.ChannelCoding.Basic` (`rpow_sum_le_sum_rpow`)
  - `PaperLib.InformationTheory.Coding.CoveringRate` and `SpherePacking` (`Real.qaryEntropyBase`, Hamming spheres and volume bounds)
  - `TauCeti.InformationTheory.Coding.Matrix` (`TauCeti.LinearCode`, `Matrix.checkedBy`, `Matrix.finrank_checkedBy`), `TauCeti.InformationTheory.Hamming`, and `TauCeti.Probability.ProbabilityMassFunction.Finite`

## Correspondence with `arXiv:2402.13603v1`

| Source Item | Location | Lean Declaration(s) (`Papers.arxiv_2402_13603`) |
|:--- |:--- |:--- |
| Systematic linear model, BER & FER | Section II.B, Fig. 1 | `sysGeneratorMatrix`, `condFer`, `fer`, `ber`, `ber_le_fer` |
| Block RaS ensemble & weight profile | Section II.C | `lowWeightCols`, `IsRaSBlockMatrix`, `rasEnsemblePMF`, `weightProfile`, `weightProfileHammingWeight` |
| CPM / permutation superposition | Section II.C Remark, Fig. 2 | `circulantPermMatrix`, `permRepetitionSuperposition`, `fromRaSBlocks_isRaSBlockMatrix_of_circulant` |
| Theorem 1 (Block RaS coding theorem) | Section III.A, Section IV.C | `twoStepListDecoder`, `theorem_for_block_code`, `theorem_for_block_code_ber`, `theorem_for_block_code_ratio` |
| Corollary 1 (Source coding) | Section III.A | `corollary_source_coding` |
| Corollary 2 (Channel coding) | Section III.A | `corollary_channel_coding` |
| Corollary 3 (JSCC / LMTR) | Section III.A | `corollary_JSCC` |
| Corollary 4 (Parity-check / QC-LDPC ensemble) | Section III.A | `rasParityCheckCode`, `parityCheckRate`, `finrank_rasParityCheckCode_ge`, `parityCheckRate_ge`, `corollary_parity_check_code`, `corollary_parity_check_code_achievable` |
| Conv-RaS ensemble & first error event | Section III.B, Eq. (1) | `ConvRaSMatrix`, `IsTruncConvRaSMatrix`, `truncConvRaSEnsemblePMF`, `convRaSExtension`, `firstErrorEventProb` |
| Theorem 2 (Conv-RaS coding theorem) | Section III.B, Section IV.D | `convSuffixTypicalDecoder`, `theorem_for_conv`, `theorem_for_conv_ratio` |
| Partial mutual information & Lemma 1 | Section IV.A | `partialMutualInfo₀`, `partialMutualInfo₁`, `IsOutputSymmetric.infoCapacity_eq_partialMutualInfo₀_half`, `hasDerivAt_partialMutualInfo₀`, `partialMutualInfo₀_monotoneOn`, `partialMutualInfo₀_pos_of_mem_Ioo` |
| Lemma 2 & Appendix (Parity-bit law) | Section IV.A, Appendix | `parityBitProb`, `vecMul_rasEnsemblePMF_map`, `parityBitProb_ge_of_ne_zero`, `abs_parityBitProb_sub_half_le`, `rasEnsemble_parityProb_le`, `vecMul_truncConvRaSEnsemblePMF_map` |
| Lemma 3 (Typical list bounds) | Section IV.A, Section IV.D | `condTypicalSlice_card_le`, `jointTypical_compl_tendsto_zero`, `suffixTypicalList`, `tendsto_suffixTypicalList_compl_zero`, `card_suffixTypicalList_prefix_fiber_le` |
| Theorem 3 (Partial error exponent) | Section IV.B | `partialGallagerE₀`, `partialErrorExponent`, `convPartialErrorExponent`, `gallager_list_error_bernoulli_le`, `partialGallagerE₀_mono_p`, `partialErrorExponent_mono_p`, `partialErrorExponent_anti_R`, `hasDerivAt_partialGallagerE₀_gamma_zero`, `partialErrorExponent_pos_of_lt`, `convPartialErrorExponent_pos_uniform` |
| Terminated Conv-RaS rate & union bound | Section IV.D Remark | `terminatedConvRaSRate_eq`, `terminatedConvRaSRate_tendsto`, `convRaSEncodeSegment_terminated_zero`, `terminatedConvRaS_frameError_le` |
| Time-invariant Conv-RaS delay form | Section V, Eq. (54), Fig. 3 | `delayShift`, `toeplitzConvRaSMatrix`, `timeInvariantConvRaSEncode`, `timeInvariantConvRaSEncode_eq_convRaSMatrix`, `timeInvariantConvRaSEncode_eq_sum_delayShift` |
| Joint non-vacuity witness | Theorems 1 & 2, Corollaries 1–4 | `nonvacuity_theorem1_and_theorem2_witness` |
| Compiled-source discrepancy counterexamples | Lemma 1, Theorem 2 proof, Theorem 3 | `errata_partialMutualInfo₀_endpoint_bec`, `errata_globalList_suffix_counterexample`, `errata_truncConv_wholeVector_counterexample` |

## Verification

From the repository root, the full formalization builds and passes all checks under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2402_13603'
```
