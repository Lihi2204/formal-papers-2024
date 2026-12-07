# Polynomial Freiman–Ruzsa, Reed–Muller Codes and Shannon Capacity

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Emmanuel Abbe, Colin Sandon, Vladyslav Shashkov, and Maryna Viazovska, *Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon capacity* (`arXiv:2411.13493v2`), proving that binary Reed–Muller codes achieve Shannon capacity in the weak sense on binary symmetric channels via entropic Polynomial Freiman–Ruzsa polarization.

## Overview & Proof Architecture

All theorems are proved from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the full proof of the Gowers–Green–Manners–Tao entropic Polynomial Freiman–Ruzsa theorem over finite elementary abelian $2$-groups in `PaperLib`.

### Shared `PaperLib` Prerequisites

- `PaperLib/Combinatorics/Additive/EntropicRuzsa.lean`: base-$2$ Shannon entropy, conditional entropy, mutual information, conditional mutual information, difference and sum convolutions, and unconditional and conditional entropic Ruzsa distances on finite commutative groups (metric axioms, data processing, Kaimanovich–Vershik sum perturbation, and common-function submodularity).
- `PaperLib/Combinatorics/Additive/EntropicPFR.lean`: complete proof of the entropic Balog–Szemerédi–Gowers theorem, existence of $\tau$-functional minimizers by simplex compactness, the two $4$-copy conditional mutual information estimates, the $6$-permutation fiber averaging bound, and the entropic Polynomial Freiman–Ruzsa theorem over finite elementary abelian $2$-groups ($d(\mu_1, U_H) + d(\mu_2, U_H) \le 11\, d(\mu_1, \mu_2)$ and $d(\mu_1, U_H) \le 6\, d(\mu_1, \mu_2)$).
- `PaperLib/Combinatorics/Additive/EntropicDirectionalPFR.lean`: the coset-quotient entropy identity $H_2(U_H + X) - H_2(U_H) = H_2(X \bmod H)$, the orthogonal-complement identity $H_2(U_{\mathcal{G}} + X) - H_2(U_{\mathcal{G}}) = H_2(\mathrm{Proj}_{\mathcal{G}^\perp}(X))$ on $\mathbb{F}_2^\iota$, the unconditional $c_1 \ge 11$ bound from entropic PFR, and the open directional entropic PFR conjecture (`Additive.EntropicDirectionalPFRConjecture`).

### Paper Modules (`Papers/arxiv_2411_13493/`)

- `Papers/arxiv_2411_13493.lean`: root umbrella module exporting all paper modules.
- `Papers/arxiv_2411_13493/Defs.lean`: degree-layer projections, linear isomorphisms with `TauCeti.reedMullerCode` and `TauCeti.reedMullerQuotient`, BSC noise and conditional entropy on `Additive.pmfCondEnt` and `Additive.uniformSubgroupPMF`, maximum-likelihood error bounds (`errProb_le_pmfEntropyBase_two`, `condErrProb_le_pmfCondEnt`), compact layer-entropy identities (`rmLayerEntropy_eq_fullJoint`, `rmLayerCumEntropy_eq_fullJoint`), and $\mathrm{GL}_m(\mathbb{F}_2)$ symmetries.
- `Papers/arxiv_2411_13493/OrbitLocalization.lean`: Wasserstein-1 coupling distance over `SubspaceCode.subspaceDist`, small orbit localization lemma (`nearSymSubspace`), irreducibility of the $\mathrm{GL}_m(\mathbb{F}_2)$ action on homogeneous degree-$r$ Boolean polynomials (`gCoefR_irreducible`, `gl_reedMullerQuotient_irreducible`), and orbital subspace distance bounds (`cor_dist_bound`, `cor_dist_bound_quotient`).
- `Papers/arxiv_2411_13493/BinomialAsymptotics.lean`: Berry–Esseen / De Moivre–Laplace binomial tail asymptotics, layer thresholds $r_{\mathrm{th}}$ and $r^*$ (`claim_binomFracLE_rThreshold_ge`, `corollary_rStar`), Hoeffding's inequality (`hoeffding_upper`, `hoeffding_lower`), and Doob's maximal inequality (`doob_maximal_ineq`).
- `Papers/arxiv_2411_13493/MartingalePolarization.lean`: submartingale drift analysis (`rmdef_bound`, `rmdef_const_bias_corollary`), lower-bound walk obstruction (`remark_symmetric_walk_doob_bound`, `remark_walk_lower_bound`), and sub-exponential entropy decay (`polarizing_seq_entropy_bound`).
- `Papers/arxiv_2411_13493/LayerMonotonicity.lean`: Shearer's inequality (`pmf_shearer_base2`, `pmfCondEnt_shearer`) and layer entropy monotonicity (`layer_monotonicity`).
- `Papers/arxiv_2411_13493/LayerPolarization.lean`: conditional entropic PFR over $\mathbb{F}_2^n$ (`cond_entropic_pfr_zmod_two`), Plotkin decomposition (`rmLayerCumEntropy_succ_eq`), and the layer polarization inequality (`layer_polarization_ineq`).
- `Papers/arxiv_2411_13493/ListDecoding.lean`: sub-exponential list decoding (`lemma_listdec`) and degraded BSC output monotonicity (`bitErrorProbAt_mono_delta`) on Mathlib's `hammingNorm`.
- `Papers/arxiv_2411_13493/BitDecodingAlgorithm.lean`: list-to-bit decoding algorithm (`bitErrorProb_le_const_mul_rpow_one_third`, `theorem_listDecoding_bitErr_bound`).
- `Papers/arxiv_2411_13493/MainTheorems.lean`: Theorem 3.1(1)–(3) (`theorem_main_part1`, `theorem_main_part2`, `theorem_main_part3`), Reed–Muller list decoding (`corollary_rm_list_decoding_nonasymp`, `corollary_rm_list_decoding`), Corollary 6.29 (`corollary_rm_weak_capacity`), weak Shannon capacity of Reed–Muller codes (`corollary_rm_achievesWeakCapacity`), and the Section 7 directional entropic PFR connections.
- `Papers/arxiv_2411_13493/ErrataCounterexamples.lean`: formal counterexamples on genuine carriers for the four formalization notes documented in `## Formalization Notes`.

## Scope & Mathematical Notes

- Every compiled definition, lemma, proposition, theorem, and corollary from `main-2.tex` (`arXiv:2411.13493v2`) is formalized under standard Lean axioms, with four formalization notes repaired and paired with formal counterexamples in `## Formalization Notes` and `ErrataCounterexamples.lean`.
- Section 7 discusses the open directional entropic PFR conjecture (`Additive.EntropicDirectionalPFRConjecture`); the unconditional $c_1 \ge 11$ case and orthogonal-complement entropy identity are proved unconditionally, while the open conjecture for general $c_1 > 0$ is defined as a `Prop` in `PaperLib/Combinatorics/Additive/EntropicDirectionalPFR.lean`.

## Formalization Notes

This note records formalization notes identified in the compiled LaTeX source (`main-2.tex`, `arXiv:2411.13493v2`) of Emmanuel Abbe, Colin Sandon, Vladyslav Shashkov, and Maryna Viazovska, *Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon capacity*, together with formal counterexamples in `Papers/arxiv_2411_13493/ErrataCounterexamples.lean` and the amended theorems in the formalization.

### 1. Binomial Index in Theorem 3.1(1) (`main-2.tex:323`)

- **Compiled statement**: Theorem 3.1(1) (`main-2.tex:323`), under the standing assumption $\delta \in [0, 1/2)$, states
  \[
    a_{m+1, r+1} \le a_{m, r+1} + a_{m, r} - \frac{1}{140}\min\Bigl(f_{m, r+1},\, \binom{m}{r} - f_{m, r+1}\Bigr),
  \]
  writing $\binom{m}{r} - f_{m, r+1}$ in the second argument of the minimum instead of $\binom{m}{r+1} - f_{m, r+1}$.
- **Counterexample**: Set $m = 2$, $r = 1$, and $\delta = 3/8 \in [0, 1/2)$. Then $a_{2, 2} = 4 H_2(3/8)$, $a_{2, 1} = 4 H_2(3/8) - f_{2, 2}$, and $a_{3, 2} = 8 H_2(3/8) - f_{3, 3} \ge 8 H_2(3/8) - 1$, so $a_{2, 2} + a_{2, 1} - a_{3, 2} \le 1 - f_{2, 2}$. The top degree-$2$ coefficient is the parity of $4$ i.i.d. $\mathrm{Ber}(3/8)$ bits, which is $\mathrm{Ber}(255/512)$, giving $f_{2, 2} = H_2(255/512) \ge 32767/32768$. Hence $1 - f_{2, 2} \le 1/32768 < \frac{1}{140}\cdot\frac{32767}{32768} \le \frac{1}{140}\min(f_{2, 2}, \binom{2}{1} - f_{2, 2})$, giving a counterexample to the printed inequality (`Papers.arxiv_2411_13493.erratum_thm31_part1_counterexample`).
- **Formalization**: Replacing $\binom{m}{r}$ by $\binom{m}{r+1}$ matches Theorem 6.12 (`main-2.tex:971`, evaluated at $(m, r+1)$) and holds for all $m, r \in \mathbb{N}$ and $\delta \in [0, 1]$ (`Papers.arxiv_2411_13493.theorem_main_part1`).

### 2. Omitted Upper Bound $\varepsilon < 1 - H(\delta)$ in Claim 6.14 and Corollary 6.15 (`main-2.tex:1044-1057`)

- **Compiled statement**: Claim 6.14 and Corollary 6.15 (`main-2.tex:1044-1057`) assert that for any $\delta \in (0, 1/2)$ and any $\varepsilon \in (0, 1)$, the threshold degree $r(m, \varepsilon) = \max\{r \le m : f^{\mathrm{avg}}_{m, r} < 1 - \varepsilon\}$ is well-defined and satisfies $r^*(m, \varepsilon) \le r(m, \varepsilon)$, where $r^*(m, \varepsilon) = \min\{r \in \{0\} \cup [m] : \binom{m}{\le r} / 2^m \ge 1 - \frac{H(\delta)}{1 - \varepsilon}\}$, with $\binom{m}{\le r^*(m, \varepsilon)} / 2^m \to 1 - \frac{H(\delta)}{1 - \varepsilon}$ and $r^*(m, \varepsilon) = \frac{m}{2} + C(\varepsilon)\sqrt{m} + o_m(\sqrt{m})$ for $C(\varepsilon) = \frac{1}{2}\Phi^{-1}\bigl(1 - \frac{H(\delta)}{1 - \varepsilon}\bigr)$.
- **Counterexample**: Take $\delta = 1/4 \in (0, 1/2)$ and $\varepsilon = 1/2 \in (0, 1)$, which violates $\varepsilon < 1 - H(1/4)$. Since $H(1/4) = \frac{1}{2} + \frac{3}{4}\log_2(4/3) > \frac{3}{4} > \frac{1}{2}$, the quantile argument $1 - \frac{H(1/4)}{1 - 1/2} = 1 - 2 H(1/4) < 0$ lies outside $(0, 1)$ (so $\Phi^{-1}$ is undefined at this point), and at $m = 1$ both layers $r \in \{0, 1\}$ satisfy $f^{\mathrm{avg}}_{1, r} > 1/2 = 1 - \varepsilon$, rendering $\{r \le 1 : f^{\mathrm{avg}}_{1, r} < 1 - \varepsilon\}$ empty (`Papers.arxiv_2411_13493.erratum_rStar_missing_eps_bound_counterexample`).
- **Formalization**: Adding the hypothesis $\varepsilon < 1 - H(\delta)$ ensures $0 < 1 - \frac{H(\delta)}{1 - \varepsilon} < 1$ and nonemptiness of $\{r \le m : f^{\mathrm{avg}}_{m, r} < 1 - \varepsilon\}$, under which Claim 6.14 and Corollary 6.15 hold (`Papers.arxiv_2411_13493.claim_binomFracLE_rThreshold_ge`, `Papers.arxiv_2411_13493.corollary_rStar`).

### 3. Sign of $\log(1 - \Delta_m(\varepsilon))$ and Regularity of Varying $\Delta_m(\varepsilon)$ in Theorem 6.20 (`main-2.tex:1142-1195`)

- **Compiled statement**: Theorem 6.20 (`main-2.tex:1142-1144`), given $\Delta : \mathbb{N} \times (0, 1) \to (0, 1)$ satisfying $a_{m+1, r} \le (1 - \Delta_m(\varepsilon)) a_{m, r} + (1 + \Delta_m(\varepsilon)) a_{m, r-1}$ for all $r \le r^*(m, \varepsilon)$ (Definition 6.16, `main-2.tex:1093`), asserts that $\tilde{r}(m, \varepsilon, \omega) = \lfloor m/2 + (C(\varepsilon) - \omega)\sqrt{m} \rfloor$ satisfies
  \[
    a_{m, \tilde{r}} = 2^{-\Omega_m(\log(1 - \Delta_m(\varepsilon))\sqrt{m})} 2^m.
  \]
- **Counterexamples**:
  1. **Sign discrepancy**: Because $\Delta_m(\varepsilon) \in (0, 1)$, $\log(1 - \Delta_m(\varepsilon)) < 0$ (and likewise $\log(q_m) < 0$ inside $\sqrt{\log(q_m)}$ at `main-2.tex:1192`), so the printed exponent $-\Omega_m(\log(1 - \Delta_m(\varepsilon))\sqrt{m})$ is strictly positive and yields a trivial bound $> 2^m$ rather than decay (`Papers.arxiv_2411_13493.erratum_rmdef_sign_typo`).
  2. **Omitted dyadic regularity on varying $\Delta_m$**: Definition 6.16 assumes the recurrence at level $n$ with $\Delta_n$, whereas Property 6.17 (`main-2.tex:1115`) applies $\Delta_m$ uniformly across levels $m - i$. Taking $\Delta_m = 1/2$ when $m = 2^k$ ($k \ge 1$) and $\Delta_m = 1/(m+2)^2$ otherwise (which satisfies $0 < \Delta_m < 1$ and $(-\log(1 - \Delta_m))/\sqrt{m} \to 0$) with $a_{m, r} = \bigl(\prod_{k < m} (1 - \Delta_k)\bigr) \binom{m}{\le r}$ satisfies all boundedness, monotonicity, weak recurrence, and strong recurrence conditions for every $m, r$, yet $a_{2^K, \tilde{r}} / 2^{2^K} \ge \Omega(2^{-K}) \gg 2^{-c (\log 2) \sqrt{2^K}}$ for every $c > 0$ (`Papers.arxiv_2411_13493.erratum_rmdef_missing_reg_counterexample`).
  3. **Omitted slow-growth condition on $-\log(1 - \Delta_m)$**: Taking $\Delta_m = 1 - 2^{-2^m} \in [1/2, 1)$ with $a_{m, r} = \bigl(\prod_{k < m} (1 - \Delta_k)\bigr) \binom{m}{\le r}$ satisfies all recurrence hypotheses for every $m, r$, yet $a_{m, \tilde{r}} / 2^m = \Theta(2^{-(2^m - 1)}) \gg 2^{-c (\log 2) 2^m \sqrt{m}}$ for every $c > 0$ (`Papers.arxiv_2411_13493.erratum_rmdef_missing_slow_counterexample`).
- **Formalization**: Using the positive quantity $-\log(1 - \Delta_m) > 0$ and adding $\varepsilon < 1 - H(\delta)$, $(-\log(1 - \Delta_m))/\sqrt{m} \to 0$, and dyadic regularity $\kappa (-\log(1 - \Delta_m)) \le -\log(1 - \Delta_n)$ for $m/2 \le n < m$, Theorem 6.20 holds (`Papers.arxiv_2411_13493.rmdef_bound`). All added conditions hold automatically for the constant bias $\Delta_m = \varepsilon / 140$ used to deduce Corollary 6.23 (`Papers.arxiv_2411_13493.rmdef_const_bias_corollary`).

### 4. Same-Parameter Condition $d(\mathcal{C}_i, \delta) = o(1)$ in Theorem 6.28 (`main-2.tex:1377-1386`)

- **Compiled statement**: Theorem 6.28 (`main-2.tex:1377-1386`) asserts that for any fixed $\delta \in [0, 1/2)$ and any sequence of binary linear codes $\{\mathcal{C}_i\}$ with coordinate-symmetric bit error $P_{\mathrm{bit}, j}(\mathcal{C}_i, \delta) = P_{\mathrm{bit}}(\mathcal{C}_i, \delta)$ and normalized conditional entropy $d(\mathcal{C}_i, \delta) = H(X^{(i)} \mid Y'^{(i)}) / n_i = o(1)$, one has $P_{\mathrm{bit}}(\mathcal{C}_i, \delta) = O(d(\mathcal{C}_i, \delta)^{1/3})$.
- **Counterexample**: Fix $\delta = 1/4 \in [0, 1/2)$. For each $k \in \mathbb{N}$, set $\delta_k = \frac{1}{4} - \frac{1}{8(k+1)}$, $\eta_k = \frac{\delta - \delta_k}{32}$, and $R_k = 1 - H_2(\delta_k) - \eta_k \in (0, 1)$, and consider the Reed–Muller family $RM(m, r_m(R_k))$ whose rate tends to $R_k$. By Theorem 3.1(2) at $\delta_k$, $d(RM(m, r_m(R_k)), \delta_k) \to 0$ as $m \to \infty$, while monotonicity of the output entropy $\frac{1}{n} H_2(Y_t)$ in $t \in (0, 1/2)$ gives $d(RM(m, r_m(R_k)), \delta) \le d(RM(m, r_m(R_k)), \delta_k) + H_2(\delta) - H_2(\delta_k)$. On the other hand, differentiating the BSC output entropy with respect to $t$ yields the pointwise GEXIT lower bound $\frac{1}{n}\sum_j P_{\mathrm{bit}, j}(\mathcal{C}, t) \ge t - \frac{t}{2(1 - 2t)^3 n} \frac{d}{dt}(H_2(Y_t)\ln 2)$, so applying the Mean Value Theorem on $[\delta_k, \delta]$ and monotonicity of $P_{\mathrm{bit}}$ in $t$ yields $P_{\mathrm{bit}}(RM(m, r_m(R_k)), 1/4) \ge 1/16$ for all sufficiently large $m$. Choosing a diagonal sequence $m_k$ produces genuine binary Reed–Muller codes $\mathcal{C}_k = RM(m_k, r_{m_k}(R_k))$ satisfying exact coordinate symmetry $P_{\mathrm{bit}, j}(\mathcal{C}_k, 1/4) = P_{\mathrm{bit}}(\mathcal{C}_k, 1/4)$ and $d(\mathcal{C}_k, 1/4) \to 0$, yet $P_{\mathrm{bit}}(\mathcal{C}_k, 1/4) \ge 1/16$ for all $k$, giving a counterexample to $P_{\mathrm{bit}}(\mathcal{C}_k, 1/4) = O(d(\mathcal{C}_k, 1/4)^{1/3})$ (`Papers.arxiv_2411_13493.erratum_thm628_same_delta_counterexample`).
- **Formalization**: Matching Step 1 of the paper's decoding algorithm (`main-2.tex:1296`), which degrades the BSC crossover probability $\delta$ to an auxiliary $\delta' \in (\delta, 1/2)$ and runs list decoding at $\delta'$, assuming $d(\mathcal{C}_i, \delta') \to 0$ yields $P_{\mathrm{bit}}(\mathcal{C}_i, \delta) = O(d(\mathcal{C}_i, \delta')^{1/3}) \to 0$ (`Papers.arxiv_2411_13493.bitErrorProb_le_const_mul_rpow_one_third`, `Papers.arxiv_2411_13493.theorem_listDecoding_bitErr_bound`). For Reed–Muller codes strictly below BSC capacity ($\limsup \binom{m}{\le r_m}/2^m < 1 - H(\delta)$), such a $\delta' \in (\delta, 1/2)$ exists by continuity of binary entropy (`Papers.arxiv_2411_13493.theorem_main_part3`, `Papers.arxiv_2411_13493.corollary_rm_weak_capacity`).

## Source & Attribution

- **Title**: Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon capacity
- **Authors**: Emmanuel Abbe, Colin Sandon, Vladyslav Shashkov, Maryna Viazovska
- **Source & Version**: `arXiv:2411.13493v2` (<https://arxiv.org/abs/2411.13493>), compiled from `main-2.tex`.
- **Copyright**: Copyright © 2026 Emmanuel Abbe, Colin Sandon, Vladyslav Shashkov, Maryna Viazovska.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: As provided under CC BY 4.0 (§5), the original work and this adapted formalization are provided "as-is" without warranties or representations of any kind.
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation constitute an AI-generated adaptation translated from `arXiv:2411.13493v2`, with formal proofs verified in Lean 4 and mathematical corrections recorded in `## Formalization Notes`.
- **Non-Endorsement**: The original authors neither endorse nor sponsor this formalization.
