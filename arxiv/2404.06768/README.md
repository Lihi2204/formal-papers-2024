# A New Approach to Construct Minimal Linear Codes over $\mathbb{F}_3$ — Lean 4 Formalization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX source `construnction_of_codes_over_Ternary_functions.tex` (`arXiv:2404.06768v1`, Wajid M. Shaikh, Rupali S. Jain, B. Surendranath Reddy, Bhagyashri S. Patil, Sahar M. A. Maqbol, *A new approach to construct minimal linear codes over $\mathbb{F}_3$*). Compiling Lean counterexamples on genuine coding-theoretic carriers satisfying all standing assumptions of the paper are formalized in `Papers/arxiv_2404.06768/ErrataCounterexamples.lean`.

### 1. Covering-Relation Orientation in Lemma 2.5

- **Source location**: Section 2, Definition 2.2 and Lemma 2.5 of `arXiv:2404.06768v1`.
- **Note**: Definition 2.2 states that if $\mathrm{Supp}(\mathbf{w}_1) \subseteq \mathrm{Supp}(\mathbf{w}_2)$, then $\mathbf{w}_2$ covers $\mathbf{w}_1$, denoted $\mathbf{w}_2 \preceq \mathbf{w}_1$. Lemma 2.5 then states that $\mathbf{w}_1 \preceq \mathbf{w}_2$ holds if and only if
  $$\sum_{c \in \mathbb{F}_q^*} \mathrm{wt}(\mathbf{w}_2 + c\mathbf{w}_1) = (q - 1)\mathrm{wt}(\mathbf{w}_2) - \mathrm{wt}(\mathbf{w}_1).$$
  Under Definition 2.2's order convention, $\mathbf{w}_1 \preceq \mathbf{w}_2$ denotes $\mathrm{Supp}(\mathbf{w}_2) \subseteq \mathrm{Supp}(\mathbf{w}_1)$, which is the reverse support inclusion.
- **Lean counterexample**: `Papers.arxiv_2404_06768.erratum_lemma_2_5_orientation` in `Papers/arxiv_2404.06768/ErrataCounterexamples.lean` exhibits $\mathbf{w}_1 = (1, 0)$ and $\mathbf{w}_2 = (1, 1)$ in $\mathbb{F}_3^2$, for which $\mathrm{Supp}(\mathbf{w}_1) \subseteq \mathrm{Supp}(\mathbf{w}_2)$ (`TauCeti.CoversWord w₂ w₁`) and the weight-sum identity ($3 = 3$) hold, whereas $\mathrm{Supp}(\mathbf{w}_2) \subseteq \mathrm{Supp}(\mathbf{w}_1)$ (`TauCeti.CoversWord w₁ w₂`) fails.
- **Formalized statement**: `Papers.arxiv_2404_06768.coversWord_weight_sum` in `Papers/arxiv_2404.06768/Preliminaries.lean` states the equivalence using `TauCeti.CoversWord w₂ w₁` ($\mathrm{Supp}(\mathbf{w}_1) \subseteq \mathrm{Supp}(\mathbf{w}_2)$).

### 2. Omitted $f(\mathbf{0}) = 0$ Hypothesis and $\alpha = 0$ Zero-Word Weight in Theorem 2.6

- **Source location**: Section 2, Theorem 2.6 of `arXiv:2404.06768v1`.
- **Note**:
  1. Theorem 2.6 assumes only $f(\mathbf{x}) \neq \mathbf{w} \cdot \mathbf{x}$ for all $\mathbf{w} \in \mathbb{F}_3^n$, omitting the normalization hypothesis $f(\mathbf{0}) = 0$ from the cited Heng–Ding–Zhou theorem (used implicitly in Sections 3 and 4 when evaluating $\widehat{f}$). Without $f(\mathbf{0}) = 0$, the indicator function $f = \mathbf{1}_{\{\mathbf{0}\}} : \mathbb{F}_3^2 \to \mathbb{F}_3$ satisfies $f(\mathbf{x}) \neq \mathbf{w} \cdot \mathbf{x}$ for all $\mathbf{w} \in \mathbb{F}_3^2$ (since $f(\mathbf{0}) = 1 \neq 0$), yet $f$ vanishes on $\mathbb{F}_3^2 \setminus \{\mathbf{0}\}$, so $\dim_{\mathbb{F}_3} \mathscr{C}_f = 2 \neq 3 = n + 1$ and weight $1$ (predicted at $(\alpha, \mathbf{w}) = (\pm 1, \mathbf{0})$) has multiplicity $0$.
  2. Even when $f(\mathbf{0}) = 0$, the third set $\{3^n - 3^{n-1} \mid \alpha = 0,\, \mathbf{w} \in \mathbb{F}_3^n\}$ in the multiset union assigns weight $3^n - 3^{n-1}$ to $(\alpha, \mathbf{w}) = (0, \mathbf{0})$ (giving multiplicity $3^n$ and omitting weight $0$), whereas $(\alpha, \mathbf{w}) = (0, \mathbf{0})$ produces the zero codeword of Hamming weight $0$ (multiplicity $1$) and only the $3^n - 1$ nonzero vectors $\mathbf{w} \in \mathbb{F}_3^{n*}$ yield weight $3^n - 3^{n-1}$.
- **Lean counterexamples**: `Papers.arxiv_2404_06768.erratum_thm_2_6_missing_zero` and `Papers.arxiv_2404_06768.erratum_thm_2_6_alpha_zero_weight` in `Papers/arxiv_2404.06768/ErrataCounterexamples.lean`.
- **Amended statements**: `Papers.arxiv_2404_06768.genericEvalCode_finrank`, `Papers.arxiv_2404_06768.genericEvalCode_weightMultiset`, and `Papers.arxiv_2404_06768.genericEvalCode_weightDistribution` in `Papers/arxiv_2404.06768/Preliminaries.lean` include `f 0 = 0` and separate the $(\alpha, \mathbf{w}) = (0, \mathbf{0})$ codeword of weight $0$ from the $3^n - 1$ codewords of weight $3^n - 3^{n-1}$.

### 3. Omitted $f(\mathbf{0}) = 0$ Hypothesis in Theorem 2.7

- **Source location**: Section 2, Theorem 2.7 of `arXiv:2404.06768v1`.
- **Note**: Theorem 2.7 also omits $f(\mathbf{0}) = 0$, stating that if $f(\mathbf{x}) \neq \mathbf{w} \cdot \mathbf{x}$ for all $\mathbf{w} \in \mathbb{F}_3^n$, then $\mathscr{C}_f$ is a $[3^n - 1, n + 1]$ minimal code if and only if the two ternary Walsh-sum inequalities hold for all pairwise distinct $\mathbf{w}_1, \mathbf{w}_2, \mathbf{w}_3$ with $\mathbf{w}_1 + \mathbf{w}_2 + \mathbf{w}_3 = \mathbf{0}$. For $f = \mathbf{1}_{\{\mathbf{0}\}} : \mathbb{F}_3^2 \to \mathbb{F}_3$, $f(\mathbf{x}) \neq \mathbf{w} \cdot \mathbf{x}$ holds for all $\mathbf{w}$, $\dim_{\mathbb{F}_3} \mathscr{C}_f = 2 \neq 3$, and $\mathscr{C}_f$ is $1$-minimal, yet the pairwise distinct triple $\mathbf{w}_1 = (0, 0)$, $\mathbf{w}_2 = (1, 0)$, $\mathbf{w}_3 = (2, 0)$ satisfies $\mathbf{w}_1 + \mathbf{w}_2 + \mathbf{w}_3 = \mathbf{0}$ and
  $$\mathrm{Re}(\widehat{f}(\mathbf{w}_1)) + \mathrm{Re}(\widehat{f}(\mathbf{w}_2)) - 2\,\mathrm{Re}(\widehat{f}(\mathbf{w}_3)) = \frac{15}{2} - \frac{3}{2} - 2\Bigl(-\frac{3}{2}\Bigr) = 9 = 3^2.$$
- **Lean counterexample**: `Papers.arxiv_2404_06768.erratum_thm_2_7_missing_zero` in `Papers/arxiv_2404.06768/ErrataCounterexamples.lean`.
- **Formalized statement**: `Papers.arxiv_2404_06768.genericEvalCode_isMinimalCode_iff` in `Papers/arxiv_2404.06768/Preliminaries.lean` includes the hypothesis `f 0 = 0`.

### 4. Transposed Weight Multiplicities in Table 1 (Theorem 3.3) and Table 2 (Theorem 4.1)

- **Source location**: Section 3, Theorem 3.3 (Table 1) and Section 4, Theorem 4.1 (Table 2) of `arXiv:2404.06768v1`.
- **Note**:
  - In Table 1 (Section 3, Theorem 3.3), the multiplicities $4s(3^t - 1)$ and $2(3^t + 1 - 2s)(3^t - 1)$ are transposed between weights $3^n - 3^{n-1} - 2s$ and $3^n - 3^{n-1} + 3^t - 2s$: the $(3^t + 1 - 2s)(3^t - 1)$ vectors $\mathbf{w} \notin \bigcup_{i \in \mathcal{A}} W_i^\perp$ have $\mathrm{Re}(\widehat{f}(\mathbf{w})) = 3s$ and yield weight $3^n - 3^{n-1} - 2s$ with multiplicity $2(3^t + 1 - 2s)(3^t - 1)$, whereas the $2s(3^t - 1)$ vectors $\mathbf{w} \in \bigcup_{i \in \mathcal{A}} (W_i^\perp \setminus \{\mathbf{0}\})$ have $\mathrm{Re}(\widehat{f}(\mathbf{w})) = -\frac{3^{t+1}}{2} + 3s$ and yield weight $3^n - 3^{n-1} + 3^t - 2s$ with multiplicity $4s(3^t - 1)$.
  - In Table 2 (Section 4, Theorem 4.1), the multiplicities $2s(3^t - 1)$ and $2(3^t + 1 - s)(3^t - 1)$ are likewise transposed between weights $3^n - 3^{n-1} - s$ and $3^n - 3^{n-1} + 3^t - s$: weight $3^n - 3^{n-1} - s$ has multiplicity $2(3^t + 1 - s)(3^t - 1)$ and weight $3^n - 3^{n-1} + 3^t - s$ has multiplicity $2s(3^t - 1)$.
- **Lean counterexamples**: `Papers.arxiv_2404_06768.erratum_table2_multiplicities` and `Papers.arxiv_2404_06768.erratum_table1_multiplicities` in `Papers/arxiv_2404.06768/ErrataCounterexamples.lean` evaluate both constructions on the Desarguesian $2$-spread in $\mathbb{F}_3^4$ at $(n, t, s) = (4, 2, 1)$, proving that weights $52$ and $61$ have multiplicities $128$ and $32$ (rather than $32$ and $128$) in Section 3, and weights $53$ and $62$ have multiplicities $144$ and $16$ (rather than $16$ and $144$) in Section 4.
- **Amended statements**: `Papers.arxiv_2404_06768.ternarySpreadCode_weightDistribution` in `Papers/arxiv_2404.06768/TernaryFunctionCode.lean` and `Papers.arxiv_2404_06768.charSpreadCode_weightDistribution` in `Papers/arxiv_2404.06768/CharacteristicFunctionCode.lean` (stated as sum-of-indicator formulas valid for all $k \in \mathbb{N}$, including parameter choices where weights coincide).

### 5. Code Length $[2^n - 1, n + 1]$ in Place of $[3^n - 1, n + 1]$ in Theorems 3.6 and 4.4

- **Source location**: Section 3, Theorem 3.6 and Section 4, Theorem 4.4 of `arXiv:2404.06768v1`.
- **Note**: Both theorems state that $\mathscr{C}_f$ is a $[2^n - 1, n + 1]$ minimal linear code over $\mathbb{F}_3$, whereas the evaluation code is supported on $\mathbb{F}_3^{n*} = \mathbb{F}_3^n \setminus \{\mathbf{0}\}$ of cardinality $3^n - 1 \neq 2^n - 1$ for every $n \ge 1$.
- **Lean counterexample**: `Papers.arxiv_2404_06768.erratum_code_length_two_pow` in `Papers/arxiv_2404.06768/ErrataCounterexamples.lean` proves that the coordinate length is $3^n - 1 \neq 2^n - 1$ for all $n \ge 1$ ($728 \neq 63$ at $n = 6$).
- **Amended statements**: `Papers.arxiv_2404_06768.ternarySpreadCode_isMinimalCode` in `Papers/arxiv_2404.06768/TernaryFunctionCode.lean` and `Papers.arxiv_2404_06768.charSpreadCode_isMinimalCode` in `Papers/arxiv_2404.06768/CharacteristicFunctionCode.lean` establish the $[3^n - 1, n + 1]$ parameters.

## Source & Attribution

- **Title**: *A new approach to construct minimal linear codes over $\mathbb{F}_{3}$*
- **Author(s)**: Wajid M. Shaikh, Rupali S. Jain, B. Surendranath Reddy, Bhagyashri S. Patil, Sahar M. A. Maqbol
- **Copyright**: Copyright © 2024 Wajid M. Shaikh, Rupali S. Jain, B. Surendranath Reddy, Bhagyashri S. Patil, Sahar M. A. Maqbol (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06768 (`arXiv:2404.06768v1`); MJMS-2024-0154
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas, theorems, and remarks in `arXiv:2404.06768v1` (`construnction_of_codes_over_Ternary_functions.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All paper-specific definitions, lemmas, and theorems live inside `namespace Papers.arxiv_2404_06768`.

The formalization covers:
1. **Coding-theoretic preliminaries (Sections 1–2)**: the Ashikhmin–Barg weight-ratio sufficient condition for $1$-minimal linear codes over $\mathbb{F}_p$, the covering-weight sum identity over finite fields, the generic linear evaluation code $\mathscr{C}_f = \{(\alpha f(x) + w \cdot x)_{x \in \mathbb{F}_3^{n*}} : \alpha \in \mathbb{F}_3,\, w \in \mathbb{F}_3^n\}$, and the Heng–Ding–Zhou weight distribution and ternary Walsh-sum criterion for $1$-minimality.
2. **Ternary-function partial-spread codes (Section 3)**: partial $t$-spread order bound $\nu \le 3^t + 1$ in $\mathbb{F}_3^{2t}$, dot-product hyperplane fiber equipartition, Euclidean dual disjointness for complementary subspaces, ternary functions $f_{ij}$ and $f(x) = \sum_{k=1}^s f_{i_k i_{s+k}}(x)$ on $2s$ disjoint $t$-dimensional subspaces, exact ternary Walsh transform and weight distribution of $\mathscr{C}_f$, proof of $1$-minimality for $n = 2t \ge 6$ and $1 \le s < \frac{3^t + 1}{2}$, and violation of the Ashikhmin–Barg bound ($w_{\min} / w_{\max} \le 1/3 < 2/3$) when $s \le 3^{t-2}$.
3. **Characteristic-function partial-spread codes (Section 4)**: characteristic functions $f_i$ and $f(x) = \sum_{k=1}^s f_{i_k}(x)$ on $s$ disjoint $t$-dimensional subspaces, exact ternary Walsh transform and weight distribution of $\mathscr{C}_f$, proof of $1$-minimality for $n = 2t \ge 6$ and $s \notin \{1, 3^t, 3^t + 1\}$, and violation of the Ashikhmin–Barg bound ($w_{\min} / w_{\max} \le 1/3 < 2/3$) when $s \le 3^{t-2}$.
4. **Concrete Desarguesian $3$-spread instantiations ($n = 6, t = 3, s = 2$)**: explicit $[728, 7, 104]_3$ ($w_{\max} = 509$, $w_{\min}/w_{\max} = 104/509 \le 1/3$) and $[728, 7, 52]_3$ ($w_{\max} = 511$, $w_{\min}/w_{\max} = 52/511 \le 1/3$) $1$-minimal ternary linear codes constructed from the Desarguesian $3$-spread in $\mathbb{F}_3^6$.
5. **Compiled-source statement discrepancies**: several typographical and normalization discrepancies in `arXiv:2404.06768v1` (including transposed multiplicities in Tables 1 and 2, $[2^n - 1, n + 1]$ in place of $[3^n - 1, n + 1]$ in Theorems 3.6 and 4.4, and the omitted $f(0) = 0$ hypothesis in Theorems 2.6 and 2.7) are amended in the main theorem statements and accompanied by compiling counterexamples in `Papers/arxiv_2404_06768/ErrataCounterexamples.lean`; see `## Formalization Notes`.

## Module Mapping

| Source Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2404_06768.*`) |
|:--- |:--- |:--- |
| Sections 1–2 (Lemma 1.1, Eq. 1.1, Defs 2.1–2.4, Lemma 2.5, Thms 2.6–2.7) | `Papers/arxiv_2404_06768/Preliminaries.lean` | `ashikhminBarg`, `coversWord_weight_sum`, `genericEvalCode_length`, `genericEvalCode_finrank`, `genericEvalCode_weightMultiset`, `genericEvalCode_weightDistribution`, `genericEvalCode_isMinimalCode_iff` |
| Section 3 (Partial spread bound, Eq. 3.1, Thm 3.1, Rem 3.2, Thm 3.3 & Table 1, Lemmas 3.4–3.5, Thm 3.6) | `Papers/arxiv_2404_06768/TernaryFunctionCode.lean` | `partialSpread_order_le`, `pairwiseSpreadFun`, `two_mul_pairwiseSpreadFun`, `ternarySpreadFun`, `dotProduct_fiber_card`, `disjoint_euclideanDual_of_complementary`, `ternarySpreadFun_walsh_re`, `ternarySpreadCode_weightDistribution`, `ternarySpreadFun_walsh_sum_ne`, `ternarySpreadFun_walsh_diff_ne`, `ternarySpreadCode_isMinimalCode`, `ternarySpreadCode_violates_ashikhminBarg`, `desarguesianTernarySpreadCode_parameters` |
| Section 4 (Eq. 4.1, Thm 4.1 & Table 2, Lemmas 4.2–4.3, Thm 4.4) | `Papers/arxiv_2404_06768/CharacteristicFunctionCode.lean` | `charSpreadAtom`, `charSpreadFun`, `charSpreadFun_walsh_re`, `charSpreadCode_weightDistribution`, `charSpreadFun_walsh_sum_ne`, `charSpreadFun_walsh_diff_ne`, `charSpreadCode_isMinimalCode`, `charSpreadCode_violates_ashikhminBarg`, `desarguesianSpreadCharCodeSix_params` |
| Formalization notes counterexamples | `Papers/arxiv_2404_06768/ErrataCounterexamples.lean` | `erratum_lemma_2_5_orientation`, `erratum_thm_2_6_missing_zero`, `erratum_thm_2_6_alpha_zero_weight`, `erratum_thm_2_7_missing_zero`, `erratum_table2_multiplicities`, `erratum_table1_multiplicities`, `erratum_code_length_two_pow` |
| Top-level paper export | `Papers/arxiv_2404_06768.lean` | Re-exports all four modules above |
