# List-Decoding Capacity Implies Capacity on the $q$-ary Symmetric Channel (`arXiv:2410.20020v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *List-Decoding Capacity Implies Capacity on the q-ary Symmetric Channel*
- **Author(s)**: Francisco Pernice, Oscar Sprumont, Mary Wootters
- **Copyright**: Copyright © 2024 Francisco Pernice, Oscar Sprumont, Mary Wootters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20020 (`arXiv:2410.20020v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Scope

This directory contains a complete Lean 4 formalization of `arXiv:2410.20020v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built on canonical coding-theory
carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`InformationTheory.IsListDecodable`,
`Coding.codeRate`, `TauCeti.repetitionCode`, `Real.qaryEntropy`, and
`PaperLib.InformationTheory.Coding.ListDecodingCapacity`).

The paper establishes a black-box reduction from list-decoding capacity under worst-case
adversarial errors to Shannon capacity on the $q$-ary symmetric channel ($\mathrm{qSC}_p$): any
family of linear codes $C_n \subseteq \mathbb{F}_q^n$ with minimum distance
$d_{\min}(C_n) = \omega\!\left(\frac{q^3}{(1 - p)^2}\right)$ that achieves list-decoding capacity
also achieves capacity on the $\mathrm{qSC}_p$. The proof proceeds through:

1. **Talagrand-type $\mathbb{F}_q^n$ isoperimetric inequalities (Section 3)**: For any monotone
   decreasing Boolean function $f : \mathbb{F}_q^n \to \{0, 1\}$ and any $p \in [0, 1]$, the
   coordinate boundary sensitivity
   $h_f(z) = \bigl|\{i \in [n] : z_i = 0 \text{ and } \exists a \neq 0,\; f(z a_i) = 0\}\bigr| \cdot \mathbb{1}\{f(z) = 1\}$
   and its minimum nonzero value $\Delta_f = \min \{h_f(z) : h_f(z) \neq 0\}$ satisfy
   $$\mathbb{E}_{z \sim p}\!\left[\sqrt{h_f(z)}\right] \ge \frac{1 - p}{2} \mathbb{E}_{z \sim p}[f(z)]\bigl(1 - \mathbb{E}_{z \sim p}[f(z)]\bigr)$$
   and
   $$\mathbb{E}_{z \sim p}[h_f(z)] \ge \frac{1 - p}{2} \sqrt{\Delta_f} \cdot \mathbb{E}_{z \sim p}[f(z)]\bigl(1 - \mathbb{E}_{z \sim p}[f(z)]\bigr).$$
2. **Russo's lemma and sharp threshold for maximum-likelihood decoding (Section 4)**: Combining
   the $\mathbb{F}_q^n$ generalization of Russo's lemma
   $$\frac{d}{dp} \mathbb{E}_{z \sim p}[f(z)] \le -\frac{1}{q - 1} \mathbb{E}_{z \sim p}[h_f(z)]$$
   with a tie-breaking total order $\prec$ on $\mathbb{F}_q^n$ and the relative support lower
   bound $\Delta_\Omega \ge \frac{d_{\min}(C)}{q} - 3$ on the zero-codeword decoding region
   $\Omega = \{z \in \mathbb{F}_q^n : D^*(z) = 0\}$ yields the sharp transition inequality
   $$g(p_1)\bigl(1 - g(p_0)\bigr) \le \exp\!\left(-\frac{1 - p_1}{4} \frac{\sqrt{d_{\min}(C)}}{q^{3/2}}(p_1 - p_0)\right)$$
   for $g(p) = \Pr_{z \sim p}[z \in \Omega]$, $d_{\min}(C) \ge 4 q$, and $0 \le p_0 \le p_1 \le 1$.
3. **List-decoding to $\mathrm{qSC}_p$ capacity bridge (Section 5)**: For a $(p, L)$-list-decodable
   linear code $C \subseteq \mathbb{F}_q^n$ in the crossover regime $p - n^{-1/4} \le (q - 1)/q$,
   Hoeffding's inequality and optimality of $D^*$ boost the baseline success probability
   $g(p - n^{-1/4}) \ge \frac{1}{2L}$ to
   $$\Pr_{z \sim p - n^{-1/4} - \delta}[D^*(c + z) = c] \ge 1 - 2 L \exp\!\left(-\frac{1 - p}{4} \frac{\sqrt{d_{\min}(C)}}{q^{3/2}} \delta\right).$$
   Combined with the Hamming-ball volume converse for $p > (q - 1)/q$, this yields Theorem 1 for
   all $p \in (0, 1)$, and the Zyablov–Pinsker construction (together with repetition codes at
   $p = (q - 1)/q$) confirms non-vacuous existence of linear code families satisfying all
   hypotheses of Theorem 1 for every finite field $\mathbb{F}_q$ and $p \in (0, (q - 1)/q]$.
4. **Appendices A, B, and C**: The $q$-ary erasure channel reduction for nonlinear codes with
   $d_{\min}(C) = \omega(\log L)$ (Appendix A), the necessity of the distance condition via
   $C = \mathrm{span}\{e_1, C'\}$ for deterministic and randomized decoders together with
   unconditional existence of constant-distance counterexample families (Appendix B), and
   counterexamples to two support-monotonicity and boundary-neighborhood claims from prior
   literature using `TauCeti.repetitionCode` (Appendix C).

---

## Module Guide

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_20020/Preliminaries.lean` | Sections 2.1–2.3, Section 3, and Section 4.1: support, $q$-ary $p$-noisy distribution, Hoeffding's inequality (Lemma 4), monotone decreasing functions, boundary sensitivity $h_f$ and $\Delta_f$, Russo's lemma (Lemma 9), Fact 5, Talagrand's $\mathbb{F}_q^n$ isoperimetric inequality (Theorem 7), and the $\sqrt{\Delta_f}$ expectation bound (Theorem 8). |
| `Papers/arxiv_2410_20020/Decoding.lean` | Section 2.4 and Section 4: symmetric ML decoders (`IsSymmetricMLDecoder`, `IsLiteralSymmetricMLDecoder`) and Fact 6 with counterexamples (`exists_literalSymmetricMLDecoder_not_optimal`, `exists_decoder_gt_symmetricMLDecoder_of_gt_threshold`), tie-breaking total order $\prec$, maximum-likelihood decoder $D^*$ (Eq. (15)), decoding regions $\Omega_c$ and $\Omega$, Claim 11, monotonicity of $\mathbb{1}_\Omega$, and large support lemma (Lemma 10). |
| `Papers/arxiv_2410_20020/Capacity.lean` | Section 2.5: code rate (`codeRate`), $(p, L)$-list-decodability (`IsListDecodable`, reusing `InformationTheory.IsListDecodable`), channel reliability and capacity definitions (Definitions 1 & 2), `AchievesListDecodingCapacity`, and `achievesQSCCapacity_iff_randomized` (deterministic-vs-randomized decoder equivalence for $p \le (q - 1)/q$). |
| `Papers/arxiv_2410_20020/SharpTransition.lean` | Section 4.2: boundary sensitivity lower bound $\Delta_\Omega \ge d_{\min}(C)/q - 3$ (Lemma 12), derivative bound for $g(p) = \Pr_{z \sim p}[z \in \Omega]$ (Lemma 13), and sharp transition theorem (Theorem 14). |
| `Papers/arxiv_2410_20020/MainResults.lean` | Section 1.1 and Section 5: baseline ML bound at $p - n^{-1/4}$ (Eq. (19)), quantitative $(p, L)$-list-decoding to $\mathrm{qSC}$ theorem (Theorem 15) and literal-statement counterexample above $(q - 1)/q$, `mlDecoder` specialization at $p' = p - 7/\ln n$ and reliable-communication Theorem 2 over all $p \in (0, 1)$, capacity bridge theorem over all $p \in (0, 1)$ (Theorem 1), Zyablov–Pinsker / repetition-code intended-domain existence witness for Theorem 1, and concrete finite-$n$ witness over $\mathbb{F}_2^8$. |
| `Papers/arxiv_2410_20020/Appendices.lean` | Appendix A (erasure channel reduction, Theorem 3, Eqs. (20)–(21)), Appendix B (necessity of the distance condition via $C = \mathrm{span}\{e_1, C'\}$ for deterministic and randomized decoders, plus unconditional existence of constant-distance counterexamples), and Appendix C (counterexamples to support-monotonicity and boundary-neighbor claims on `TauCeti.repetitionCode`). |
| `Papers/arxiv_2410_20020.lean` | Top-level umbrella module re-exporting all six submodules. |

---

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2410.20020v1`) | Lean Declaration(s) in `Papers.arxiv_2410_20020` |
| :--- | :--- |
| Theorem 1 (`intro3.tex:29-32`, `main.tex:646-656`) | `achievesQSCCapacity_of_achievesListDecodingCapacity`, `not_achievesListDecodingCapacity_of_gt_threshold`, `zyablovPinskerCodeFamily_achievesListDecodingCapacity`, `repetitionCode_achievesListDecodingCapacity`, `exists_linearCode_achievesListDecodingCapacity_and_minDist` |
| Theorem 2 (`intro3.tex:37-39`, `main.tex:614`) | `listDecodable_mlDecoder_success_sub_seven_div_log`, `admitsReliableCommQSC_of_isListDecodable_ln_pow_four` |
| Theorem 3 (`intro3.tex:56-59`, `main.tex:667-694`, Eqs. (20)–(21)) | `erasureChannelWord`, `erasureDecoder`, `qaryProb_exists_ne_mem_erasureAmbiguitySet_le`, `qaryProb_erasureAmbiguitySet_sub_log_div_sqrt_le`, `tendsto_erasureAmbiguity_error_zero_of_isListDecodable`, `admitsReliableCommErasure_of_isListDecodable` |
| Lemma 4 (`main.tex:180-189`) | `hoeffding_upper`, `hoeffding_lower`, `qaryProb_hammingNorm_ge_le`, `qaryProb_hammingNorm_gt_le`, `qaryProb_hammingNorm_le_sub_pow_quarter` |
| Fact 5 (`main.tex:200-206`) | `antitoneOn_qaryExpect_of_isMonotoneDecreasing` |
| Fact 6 (`main.tex:217-222`) | `min_randomized_success_le_symmetricMLDecoder`, `min_qaryProb_le_symmetricMLDecoder`, `exists_literalSymmetricMLDecoder_not_optimal`, `exists_decoder_gt_symmetricMLDecoder_of_gt_threshold` |
| Definition 1 (`main.tex:236-241`) | `AchievesQSCCapacity`, `achievesQSCCapacity_iff_randomized` |
| Definition 2 (`main.tex:251-253`) | `AchievesListDecodingCapacity` |
| Theorem 7 (`main.tex:266-371`) | `talagrand_qary_isoperimetry` |
| Theorem 8 (`main.tex:377-395`) | `expectation_boundaryCount_ge` |
| Lemma 9 (`main.tex:399-424`) | `russo_qary` |
| Lemma 10 (`main.tex:426-467`) | `large_support` |
| Equation (15) (`main.tex:470-476`) | `wordOrderKey`, `wordLt`, `wordLe`, `mlDecoder`, `decodingRegion`, `zeroDecodingRegion` |
| Claim 11 (`main.tex:477-494`) | `qaryProb_mlDecoder_add_eq`, `qaryProb_mlDecoder_add_comm_eq` |
| Lemma 12 (`main.tex:500-556`) | `boundaryCount_zeroDecodingRegion_ge`, `minPosBoundary_zeroDecodingRegion_ge` |
| Lemma 13 (`main.tex:559-577`) | `deriv_decodingSuccessProb_le` |
| Theorem 14 (`main.tex:583-611`) | `decodingSuccessProb_sharp_transition` |
| Equation (19) (`main.tex:631-634`) | `decodingSuccessProb_sub_pow_quarter_ge` |
| Theorem 15 (`main.tex:616-639`) | `listDecodable_mlDecoder_success_ge`, `exists_counterexample_literal_thm15_of_gt_threshold` |
| Appendix B (`intro3.tex:52`, `main.tex:696-701`) | `hammingMinDist_extendWithFirstBasis_eq_one`, `isListDecodable_extendWithFirstBasis`, `achievesListDecodingCapacity_extendWithFirstBasis`, `min_qaryProb_extendWithFirstBasis_le_one_sub`, `min_randomized_success_extendWithFirstBasis_le_one_sub`, `not_achievesQSCCapacity_extendWithFirstBasis`, `exists_constMinDist_achievesListCap_not_qscCap` |
| Appendix C (`main.tex:706-712`) | `kindarji_support_monotonicity_counterexample`, `kindarji_boundary_neighbors_counterexample` |

---

## Formalization Notes

Four minor source statement discrepancies in `arXiv:2410.20020v1` were clarified and sharply repaired
under standard Lean axioms (with formalized counterexamples for items 1–3, plus the
deterministic-vs-randomized decoder equivalence `achievesQSCCapacity_iff_randomized` for
Definition 1 at $p \le (q - 1) / q$):

1. **Direction of the inequality in the definition of monotone decreasing functions (`main.tex:195-198` vs. `main.tex:413`, Fact 5, `arXiv:2410.20020v1`)**:
   - In Section 2.3 (`main.tex:195-198`), a function $f : \mathbb{F}_q^n \to \{0, 1\}$ is printed as
     *monotone decreasing* if $f(z 0_i) \le f(z a_i)$ for all $a \neq 0$, whereas the proof of
     Russo's lemma (Lemma 9, `main.tex:413`), Fact 5 (`main.tex:200-206`), and the indicator
     $\mathbb{1}_\Omega$ (`main.tex:567`) all use the intended direction $f(z a_i) \le f(z 0_i)$.
   - Counterexample to the literal `main.tex:197` inequality:
     `Papers.arxiv_2410_20020.exists_isLiteralLine197Monotone_not_antitoneOn`
     (`Papers/arxiv_2410_20020/Preliminaries.lean`), where $f(0) = 0, f(1) = 1$ on $\mathbb{F}_2^1$
     gives $\mathbb{E}_{z \sim p}[f(z)] = p$, which is strictly increasing on $[0, 1]$.
   - Repaired statement: `Papers.arxiv_2410_20020.IsMonotoneDecreasing` uses
     $f(z a_i) \le f(z 0_i)$, under which Fact 5, Theorem 7, Theorem 8, Lemma 9, and monotonicity
     of $\mathbb{1}_\Omega$ are proved without modification.

2. **Coset-equivariant vs. one-way tie-breaking symmetry in Fact 6 (`main.tex:216-222`, `arXiv:2410.20020v1`)**:
   - In Section 2.4 (`main.tex:216`), symmetric tie-breaking for a minimum-distance decoder
     $D^* : \mathbb{F}_q^n \to C$ is written literally as the one-way implication
     "$D^*(z) = 0 \implies D^*(z + c) = c$", whereas optimality (Fact 6) requires coset-equivariant
     tie-breaking "$D^*(z + c) = c \iff D^*(z) = 0$".
   - Counterexample to the literal `main.tex:216` one-way implication:
     `Papers.arxiv_2410_20020.exists_literalSymmetricMLDecoder_not_optimal`
     (`Papers/arxiv_2410_20020/Decoding.lean`), taking the binary repetition code
     `TauCeti.repetitionCode (ZMod 2) (Fin 2)` at $p = 1 / 4 \in (0, 1 / 2]$ with
     $D^*(00) = 00$ and $D^*(m) = 11$ for $m \neq 00$; this satisfies
     `IsLiteralSymmetricMLDecoder`, yet achieves minimum success probability $9 / 16 < 12 / 16$
     (which is achieved by the coset-equivariant decoder breaking $(1, 0) \mapsto 00$ and
     $(0, 1) \mapsto 11$).
   - Repaired statement: `Papers.arxiv_2410_20020.IsSymmetricMLDecoder` uses the biconditional
     $D^*(z + c) = c \iff D^*(z) = 0$, under which `mlDecoder`, Fact 6, and Claim 11 hold.

3. **Crossover probability range $p \le \frac{q - 1}{q}$ for $D^*$ in Fact 6 (`main.tex:216-222`), Eq. (19), and Theorem 15 (`main.tex:616-639`, `arXiv:2410.20020v1`) vs. full $(0, 1)$ range for Theorems 1 and 2**:
   - Under $z \sim p$, the error probability weight
     $P_p(z) = (1 - p)^{n - \mathrm{wt}(z)} (p / (q - 1))^{\mathrm{wt}(z)}$ is antitone in
     $\mathrm{wt}(z)$ if and only if $p \le \frac{q - 1}{q}$. For $p \in (\frac{q - 1}{q}, 1)$,
     minimum-Hamming-distance decoding minimizes rather than maximizes the channel likelihood.
   - Counterexamples above $\frac{q - 1}{q}$:
     - Fact 6: `Papers.arxiv_2410_20020.exists_decoder_gt_symmetricMLDecoder_of_gt_threshold`
       (`Papers/arxiv_2410_20020/Decoding.lean`) on $C = \mathbb{F}_2^1$ at $p = 3 / 4$
       ($D^* = \mathrm{id}$ succeeds with probability $1 / 4$, while $D(m) = m + 1$ succeeds with
       probability $3 / 4$).
     - Theorem 15: `Papers.arxiv_2410_20020.exists_counterexample_literal_thm15_of_gt_threshold`
       (`Papers/arxiv_2410_20020/MainResults.lean`) on the binary repetition code
       `TauCeti.repetitionCode (ZMod 2) (Fin (60 ^ 4))` with $p = 9 / 10$, $\delta = 1 / 10$,
       $L = 2$.
   - Sharp regime for $D^*$ (`mlDecoder C`): Fact 6
     (`min_randomized_success_le_symmetricMLDecoder`, `min_qaryProb_le_symmetricMLDecoder`),
     Eq. (19) (`decodingSuccessProb_sub_pow_quarter_ge`), Theorem 15
     (`listDecodable_mlDecoder_success_ge`), and the `mlDecoder`-specific bound
     `listDecodable_mlDecoder_success_sub_seven_div_log` fix the minimum-Hamming-distance decoder
     $D^*$ (`mlDecoder C`) and require the sharp crossover regime $p \le \frac{q - 1}{q}$ (resp.
     $p - n^{-1/4} \le \frac{q - 1}{q}$), backed by
     `exists_decoder_gt_symmetricMLDecoder_of_gt_threshold` and
     `exists_counterexample_literal_thm15_of_gt_threshold`.
   - Full stated interval $p \in (0, 1)$ for **Theorem 1** and **Theorem 2**:
     - Both **Theorem 1** (`achievesQSCCapacity_of_achievesListDecodingCapacity`) and **Theorem 2**
       (`admitsReliableCommQSC_of_isListDecodable_ln_pow_four`) hold over the **full stated
       interval** $p \in (0, 1)$.
     - For Theorem 1 when $p > \frac{q - 1}{q}$,
       `Papers.arxiv_2410_20020.not_achievesListDecodingCapacity_of_gt_threshold` proves via the
       Hamming-ball volume converse
       (`InformationTheory.rate_le_zero_of_isListDecodable_of_gt_threshold`) that no linear code
       family achieves list-decoding capacity.
     - For Theorem 2 when $p > \frac{q - 1}{q}$, the formalization uses the
       maximum-Hamming-distance decoder together with the list-decodability code-size bound
       $|C_n| \le 2 L_n$ and a Chernoff/Bhattacharyya pairwise error bound.

4. **Nonzero codeword hypothesis $c \neq 0$ in Lemma 10 (`main.tex:426-467`, `arXiv:2410.20020v1`)**:
   - In Section 4 (`main.tex:426-435`), Lemma 10 is stated for any $z \in \mathbb{F}_q^n$ and
     $c \in C$ with $d(z, 0) \le d(z, c)$, concluding
     $|\mathrm{supp}(c) \setminus \mathrm{supp}(z)| \ge \frac{d_{\min}(C)}{q} - d(z, c) + \min_{c' \in C} d(z, c')$.
     Its proof (`main.tex:460`) invokes $d_{\min}(C) \le \mathrm{wt}(c)$, which requires $c \neq 0$:
     at the degenerate choice $c = 0, z = 0$, the hypothesis $d(0, 0) \le d(0, 0)$ holds, while
     the literal conclusion reduces to $0 \ge \frac{d_{\min}(C)}{q}$, which fails for every
     nontrivial linear code $C$.
   - Repaired statement: `Papers.arxiv_2410_20020.large_support`
     (`Papers/arxiv_2410_20020/Decoding.lean`) adds the hypothesis `hc0 : c ≠ 0`, which is
     satisfied at every call site in the proof of Lemma 12 (`main.tex:516`).
