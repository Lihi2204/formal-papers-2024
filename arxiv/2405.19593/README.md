# On Sequences Arising from Randomizing Subtraction Games (`arXiv:2405.19593`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of *On sequences arising from randomizing subtraction games* by Nicolás Capitelli and Francisco Somma (`arXiv:2405.19593`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Notes on mathematical discrepancies identified while formalizing Nicolás Capitelli and Francisco Somma, *"On sequences arising from randomizing subtraction games"* (`main.tex`, `arXiv:2405.19593`), together with compiled Lean counterexamples and amended statements proved under standard Lean axioms.

### 1. Section 2, Lemma 2.3 Part (2) (`main.tex`, ll. 277–302)

- **Source statement**: For $0 < k < l$ with $\gcd(k, l) = 1$, $k, l$ odd, and $a_j = \frac{1 + (-1)^{\lfloor j/k \rfloor + 1}}{2}$, part (2) states:
  $$\sum_{i=l-k}^{l-1} (-1)^i a_i = \begin{cases} -k\left(\left\lfloor \frac{l}{k} \right\rfloor + 1\right) + l & \left\lfloor \frac{l}{k} \right\rfloor \equiv 0 \pmod{2}, \\ -l + k\left\lfloor \frac{l}{k} \right\rfloor & \left\lfloor \frac{l}{k} \right\rfloor \equiv 1 \pmod{2}. \end{cases}$$
- **Note**: In the proof (l. 300), the number of nonzero $\pm 1$ summands in $[l-k, l-1]$ (namely $k - r$ when $\lfloor l/k \rfloor$ is even, or $r = l - k\lfloor l/k \rfloor$ when $\lfloor l/k \rfloor$ is odd) is negated without accounting for the alternating sign $(-1)^i$. Because $k$ and $l$ are odd, $l - k$ is even and $r$ is even when $\lfloor l/k \rfloor$ is odd, so the nonzero block in $[l-k, l-1]$ always contains an even number of consecutive $\pm 1$ terms whose alternating sum cancels to $0$. The stated formula equals $0$ only when $k \mid l$ (which for coprime $k < l$ holds only at $k = 1$), and is strictly negative for all $0 < k < l$ with $k \nmid l$ (`paperLemma2RHS_lt_zero` in [ClosingRemarks.lean](Papers/arxiv_2405_19593/ClosingRemarks.lean)).
- **Counterexample**: `erratum_lemma2_counterexample` in [ClosingRemarks.lean](Papers/arxiv_2405_19593/ClosingRemarks.lean) instantiates `{k, l} = {3, 5}` (satisfying `0 < 3 < 5`, `Nat.Coprime 3 5`, `Odd 3`, `Odd 5`), where `paperLemma2RHS 3 5 = -2` whereas the actual alternating sum is `0`.
- **Formalized statement**: `sum_neg_one_pow_mul_singleton_Ico` in [TwoElement.lean](Papers/arxiv_2405_19593/TwoElement.lean) proves $\sum_{i=l-k}^{l-1} (-1)^i a_i = 0$ for all odd $k, l$ with $0 < k < l$.

### 2. Section 2, Corollary 2.4 / Eq. (9) (`main.tex`, ll. 304–315)

- **Source statement**: For odd $k, l$, Eq. (9) writes:
  $$\alpha_1 = \begin{cases} \frac{1}{l+k}\left(-\frac{1}{2}\left\lfloor \frac{l}{k} \right\rfloor - k\left(\left\lfloor \frac{l}{k} \right\rfloor + 1\right) + l - 1\right) & \left\lfloor \frac{l}{k} \right\rfloor \equiv 0 \pmod{2}, \\ \frac{1}{l+k}\left(-\frac{1}{2}\left(\left\lfloor \frac{l}{k} \right\rfloor - 1\right) - l + k\left\lfloor \frac{l}{k} \right\rfloor - 1\right) & \left\lfloor \frac{l}{k} \right\rfloor \equiv 1 \pmod{2}. \end{cases}$$
  (In addition, the proof at l. 313 omits the minus sign on the first term, writing $k(\lfloor l/k \rfloor + 1) + l \le 0$.)
- **Note**: Substituting the inaccurate part (2) formula into the preceding expression for $\alpha_1$ (l. 274) introduces spurious terms whenever $k \nmid l$. The qualitative conclusion $\alpha_1 < 0$ (and hence $\alpha_1 \neq 0$) remains valid.
- **Counterexample**: `erratum_coro2_counterexample` in [ClosingRemarks.lean](Papers/arxiv_2405_19593/ClosingRemarks.lean) shows for `{3, 5}` that `paperAlphaOne 3 5 = -(3 / 8)` whereas the actual Binet coefficient of `(-1)^n` is `alphaOnePair 3 5 = -(1 / 8)`.
- **Formalized statement**: `alphaOnePair` (`alphaOnePair_eq_nat_div`, `alphaOnePair_neg`, `existsUnique_binetCoeff_charPoly_pair`, and `binetCoeff_eq_inv_vandermonde_charPoly_pair` in [TwoElement.lean](Papers/arxiv_2405_19593/TwoElement.lean)) gives the exact coefficient $\alpha_1 = -\frac{\lfloor \lfloor l/k \rfloor / 2 \rfloor + 1}{l + k} < 0$.

### 3. Section 2, Theorem 2.5 (`main.tex`, ll. 319–321)

- **Source statement**: Under Section 2's standing assumptions ($k < l$, $\gcd(k, l) = 1$), Theorem 2.5 states that when $k, l$ are odd, $b_n = a_{2n}$ and $c_n = a_{2n-1}$ converge to $\frac{1}{2} + \alpha_1$ and $\frac{1}{2} - \alpha_1$ with $\alpha_1$ given by Eq. (9).
- **Note**: Inheriting Eq. (9) from Corollary 2.4 shifts the odd-odd subsequence limits whenever $k \ge 3$ and $\gcd(k, l) = 1$.
- **Counterexample**: `erratum_main2_counterexample` in [ClosingRemarks.lean](Papers/arxiv_2405_19593/ClosingRemarks.lean) proves for `S = {3, 5}` that `a_{2n} → 3 / 8` and `a_{2n-1} → 5 / 8`, whereas `1 / 2 + paperAlphaOne 3 5 = 1 / 8` and `1 / 2 - paperAlphaOne 3 5 = 7 / 8`.
- **Formalized statement**: `tendsto_subtractionSeq_pair_even_of_odd`, `tendsto_subtractionSeq_pair_two_mul_sub_one_of_odd`, and `tendsto_subtractionSeq_pair_half_iff_of_coprime` in [TwoElement.lean](Papers/arxiv_2405_19593/TwoElement.lean) use the corrected `alphaOnePair k l` (and `tendsto_subtractionSeq_pair_half_iff` / `tendsto_subtractionSeq_pair_even_stride_of_divGcd_odd` / `tendsto_subtractionSeq_pair_odd_stride_of_divGcd_odd` further generalize to non-coprime pairs).

### 4. Section 3, Intermediate Equality in Computing $\chi_S'(-1)$ (`main.tex`, l. 355)

- **Source statement**: In the remark following Conjecture 3.3 (ll. 354–363), the paper writes:
  $$\chi'(-1) = t d_t (-1)^{d_t - 1} + \sum_{i=1}^{t-1} (-1)^{d_i - 1} d_i = t d_t - \sum_{i=1}^{t-1} d_i = \sum_{i=1}^t d_i = \sum_{i=1}^t k_i,$$
  where $d_i = k_t - k_i$ ($1 \le i \le t - 1$) and $d_t = k_t$.
- **Note**: The outer identities $\chi'(-1) = t d_t - \sum_{i=1}^{t-1} d_i = \sum_{i=1}^t k_i$ are correct, because $t k_t - \sum_{i=1}^{t-1} (k_t - k_i) = k_t + \sum_{i=1}^{t-1} k_i$. However, the intermediate expression $\sum_{i=1}^t d_i$ does not in general equal $\sum_{i=1}^t k_i$ (nor $t d_t - \sum_{i=1}^{t-1} d_i$). (In addition, the accompanying inner summation limits $d_{t-j+1} \le i \le d_{t-j} - 1$ for $j = 1, \dots, t$ at ll. 354, 358, 363 reverse the decreasing order $d_1 > \dots > d_{t-1}$ and reference $d_0$.)
- **Counterexample**: `erratum_general_diff_sum_counterexample` in [ClosingRemarks.lean](Papers/arxiv_2405_19593/ClosingRemarks.lean) exhibits `S = {1, 5}` (with `IsSubtractionSet S`, `gcdS S = 1`, and all elements odd), where `diffSetS {1, 5} = {4, 5}`, so `∑ d ∈ diffSetS {1, 5}, d = 9 ≠ 6 = ∑ k ∈ {1, 5}, k`.
- **Formalized statement**: `derivative_charPolyS_eval_neg_one` and `quotPolyS_eval_neg_one` in [General.lean](Papers/arxiv_2405_19593/General.lean) prove $\chi_S'(-1) = \sum_{k \in S} k$ directly, and `quotPolyS` / `alphaOneGeneral` use the ascending coefficient count `(S.filter (fun k ↦ k_t - k ≤ i)).card` over $0 \le i < k_t$.

### 5. Section 4.2, Dynamic Game $S = \{1, n\}$ Characteristic Sign (`main.tex`, l. 386)

- **Source statement**: For $a_0^S = 0$ and $a_n^S = 1 - \frac{1}{2} a_{n-1}^S$ ($n \ge 1$), l. 386 writes the shifted characteristic polynomial as $\chi(x) = x - \frac{1}{2}$ and the closed form as $a_n^S = \alpha_1 \left(\frac{1}{2}\right)^n + \frac{2}{3}$.
- **Note**: Rewriting the recurrence for $b_n = a_n^S - \frac{2}{3}$ gives $b_n + \frac{1}{2} b_{n-1} = 0$, so the characteristic polynomial is $x + \frac{1}{2}$ with root $z_1 = -\frac{1}{2}$, and the exact closed form is $a_n^S = -\frac{2}{3}\left(-\frac{1}{2}\right)^n + \frac{2}{3}$. The limiting conclusion $\lim_{n\to\infty} a_n^S = \frac{2}{3}$ remains valid.
- **Counterexample**: `erratum_dynamic_sign_counterexample` in [ClosingRemarks.lean](Papers/arxiv_2405_19593/ClosingRemarks.lean) proves both that no $\alpha_1 \in \mathbb{R}$ satisfies $a_n = \alpha_1 (1/2)^n + 2/3$ for all $n \in \mathbb{N}$ and that $X - C(1/2)$ does not annihilate $n \mapsto a_n - 2/3$.
- **Formalized statement**: `isSolution_removeOneOrAllSeq_sub_two_thirds`, `removeOneOrAllSeq_eq`, and `tendsto_removeOneOrAllSeq` in [ClosingRemarks.lean](Papers/arxiv_2405_19593/ClosingRemarks.lean).

## Source & Attribution

- **Title**: *On sequences arising from randomizing subtraction games*
- **Author(s)**: Nicolas Capitelli, Francisco Somma
- **Copyright**: Copyright © 2024 Nicolas Capitelli, Francisco Somma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.19593 (`arXiv:2405.19593v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Open Problems

All definitions, propositions, lemmas, theorems, corollaries, and closing-remarks models in Sections 1–4 of the paper are formalized under standard Lean axioms (with the paper's two open problems explicitly formulated as `Prop` predicates where assumed):

- **Section 1**: The stochastic winning probability `subtractionWinProb`, the inductive recurrence `subtractionSeq`, their equality `subtractionWinProb_eq_subtractionSeq`, the characteristic polynomial `charPolyS`, convergence to `1 / 2` when all characteristic roots satisfy `‖z‖ < 1`, limit uniqueness (`L = 1 / 2`), and the GCD scaling reduction `divGcdS`.
- **Section 2**: Complete characterization of two-element subtraction sets `{k, l}` (`0 < k < l`), both under Section 2's standing coprimality assumption `gcd(k, l) = 1` and in full generality without coprimality (`Even ((k / gcd k l) * (l / gcd k l))` iff convergence to `1 / 2`; `2 * gcd k l`-strided subsequence limits when both reduced elements are odd).
- **Section 3**: General subtraction sets `S`: unit-disc root localization, convergence to `1 / 2` whenever `S` (or `divGcdS S`) contains an even element, explicit quotient polynomial `quotPolyS = χ_S / (X + 1)`, even/odd subsequence convergence to `1 / 2 ± alphaOneGeneral S` in the all-odd coprime case (proved without assuming root simplicity or non-vanishing of `α₁`), and the Binet/Vandermonde identification under separability.
- **Open problems in Section 3**: The paper's Conjecture (`AllOddCharPolySimpleRoots`) and Problem (`AllOddAlphaOneNonzero`) remain open in the literature and are represented as `Prop` predicates, together with the unconditional non-convergence equivalence `alphaOneGeneral_ne_zero_iff_not_tendsto`, the conditional Binet existence theorem `exists_binetCoeff_neg_one_eq_alphaOneGeneral` (assuming `(charPolyS S).Separable`), and the conditional convergence equivalence `tendsto_subtractionSeq_iff_exists_even_of_allOddAlphaOneNonzero` (assuming `AllOddAlphaOneNonzero`).
- **Section 4**: Dynamic subtraction sets (`S(n) = {1, n}` converging to `2 / 3`; one-pile Nim `S(n) = {1, ..., n}` equal to `1 / 2` for `n ≥ 2`), multi-pile randomized subtraction games `multiPileWinProb`, and `r`-pile Nim.
- **Statement discrepancies**: Five mathematical discrepancies in the source preprint are amended in the formalization and accompanied by verified Lean counterexamples in `## Formalization Notes`.

## Module Overview

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2405_19593/Defs.lean) | Section 1 (Eq. (1)–Remark 1.1) | `IsSubtractionSet`, `subtractionWinProb`, `subtractionSeq`, `subtractionWinProb_eq_subtractionSeq`, `charPolyS`, `subtractionRecurrence`, `tendsto_zero_of_isSolution_of_forall_norm_lt_one`, `divGcdS`, `tendsto_subtractionSeq_iff_divGcdS` |
| [TwoElement.lean](Papers/arxiv_2405_19593/TwoElement.lean) | Section 2 (Proposition 2.1–Theorem 2.5) | `norm_eq_one_iff_charPolyS_pair`, `separable_charPolyS_pair_of_odd`, `sum_neg_one_pow_mul_singleton_range`, `sum_neg_one_pow_mul_singleton_Ico`, `alphaOnePair`, `alphaOnePair_neg`, `binetCoeff_eq_inv_vandermonde_charPoly_pair`, `tendsto_subtractionSeq_pair_half_iff_of_coprime`, `tendsto_subtractionSeq_pair_half_iff` |
| [General.lean](Papers/arxiv_2405_19593/General.lean) | Section 3 (Proposition 3.1–Question 3.4) | `diffSetS`, `gcdS_diffSetS_eq_gcdS`, `norm_eq_one_of_isRoot_charPolyS_iff`, `tendsto_subtractionSeq_half_of_exists_even`, `quotPolyS`, `alphaOneGeneral`, `tendsto_subtractionSeq_even_of_forall_odd`, `binetCoeff_neg_one_eq_alphaOneGeneral`, `AllOddCharPolySimpleRoots`, `AllOddAlphaOneNonzero` |
| [ClosingRemarks.lean](Papers/arxiv_2405_19593/ClosingRemarks.lean) | Sections 1, 2/3, 4.2–4.3 & discrepancy witnesses | `eq_half_of_tendsto_subtractionSeq`, `alphaOneGeneral_pair_eq_alphaOnePair`, `dynamicWinProb`, `removeOneOrAllSeq_eq`, `tendsto_removeOneOrAllSeq`, `nimOnePileSeq_eq_half`, `multiPileWinProb`, `multiPileWinProb_nim_ge`, `erratum_*` |
