# Formalization of `arXiv:2405.19651v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tiehong Zhao and Zhen-Hang Yang, *"Absolutely monotonic functions related to the asymptotic formula for the complete elliptic integral of the first kind"*.

## Formalization Notes

The items below document minor domain and strictness discrepancies found while formalizing `arXiv:2405.19651v1`, together with formal counterexamples and adjusted formulations proved under standard Lean axioms in `Papers/arxiv_2405_19651/FunctionalInequalities.lean`.

### 1. Proposition 1 (Eq. (3.1)) and Remarks 2–3 (Eqs. (3.3)–(3.4))

- **Compiled statement**: The double inequality
  $$\ln\left(\frac{p}{r'}+\sum_{n=0}^m c_n(p)r^{2n}\right) < \mathcal{K}(r) < \ln\left(\frac{q}{r'}+\sum_{n=0}^m c_n(q)r^{2n}\right)$$
  is stated to hold for all $r \in (0, 1)$ if and only if $p \le b_{m+1} / W_{m+1}$ and $q \ge 4$.
- **Note**: For any $p < 0$, as $r \to 1^-$ the term $p / r' = p / \sqrt{1 - r^2}$ tends to $-\infty$ while $\sum_{n=0}^m c_n(p) r^{2n}$ stays bounded, so the argument of the left-hand logarithm becomes nonpositive on $(0, 1)$ (leaving the real domain of $\ln$; moreover, for $p < -4$, even under totalized real `Real.log` the left-hand side exceeds $\mathcal{K}(r)$ near $r = 1^-$). The same $0 \le p$ lower-bound qualification applies to the if-and-only-if reading of Remark 2 (Eq. (3.3)) and Remark 3 (Eq. (3.4)), whose optimal lower parameters $b_1/W_1 = (\pi/4)e^{\pi/2}$ and $b_2/W_2 = \pi(\pi+9)e^{\pi/2}/48$ are strictly positive.
- **Counterexample and formalization**:
  - `Papers.arxiv_2405_19651.prop1_positivity_counterexample`: for every $m$ and $p < 0$, there exists $r \in (0, 1)$ where the left argument is $\le 0$.
  - `Papers.arxiv_2405_19651.prop1_log_counterexample`: for every $m$ and $p < -4$, there exists $r \in (0, 1)$ where the left argument is $< 0$ and $\mathcal{K}(r) \le \ln(\dots)$.
  - `Papers.arxiv_2405_19651.prop1_log_iff`: proves that positivity of the left argument together with the double logarithmic inequality holds for all $r \in (0, 1)$ if and only if $0 \le p \le b_{m+1}/W_{m+1}$ and $q \ge 4$ (specialized in `remark2_m0_iff` and `remark3_m1_iff`).
  - `Papers.arxiv_2405_19651.prop1_exp_iff`: proves the exponentiated inequality without `ln` holds unconditionally for all $r \in (0, 1)$ if and only if $p \le b_{m+1}/W_{m+1}$ and $q \ge 4$.

### 2. Proposition 3 and Corollary 1

- **Compiled statement**: Both Proposition 3 and Corollary 1 (and the preceding remainder inequality in Section 3) state strict inequalities on both sides for all $x, y, x + y \in (0, 1)$ when $p \le [\pi(\pi+9)e^{\pi/2}]/48$, and reversed strict inequalities when $p \ge 4$.
- **Note**: Whenever $x = y$ (with $0 < x < 1/2$), $(x + y) / 2 = x = y$, so the left-hand expression in Proposition 3 and Corollary 1 equals the middle expression $e^{\mathcal{K}(\sqrt{x})} + e^{\mathcal{K}(\sqrt{y})}$ identically for every $p \in \mathbb{R}$. Consequently, the left inequality is non-strict ($\le$ for $p \le b_2/W_2$, $\ge$ for $p \ge 4$) on the diagonal $x = y$, and holds strictly if and only if $x \ne y$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2405_19651.prop3_strict_left_counterexample` and `Papers.arxiv_2405_19651.cor1_strict_left_counterexample`: witness $x = y = 1/4$ where the left-hand side and middle expression coincide identically (for $p = 0 \le b_2/W_2$ and $p = 4 \ge 4$).
  - `Papers.arxiv_2405_19651.prop3_of_le`, `Papers.arxiv_2405_19651.prop3_of_ge`, `Papers.arxiv_2405_19651.cor1_of_le`, `Papers.arxiv_2405_19651.cor1_of_ge`: prove the repaired double inequalities (`≤` / `<` and `>` / `≥`) for all $x, y, x + y \in (0, 1)$.
  - `Papers.arxiv_2405_19651.prop3_of_le_strict`, `Papers.arxiv_2405_19651.prop3_of_ge_strict`, `Papers.arxiv_2405_19651.cor1_of_le_strict`, `Papers.arxiv_2405_19651.cor1_of_ge_strict`: prove the strict double inequalities under the sharp condition $x \ne y$.

## Source & Attribution

- **Title**: *Absolutely monotonic functions related to the asymptotic formula for the complete elliptic integral of the first kind*
- **Author(s)**: Tiehong Zhao, Zhen-Hang Yang
- **Copyright**: Copyright © 2024 Tiehong Zhao, Zhen-Hang Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.19651 (`arXiv:2405.19651v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, corollaries, and proofs of `arXiv:2405.19651v1` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Two statement-level domain/strictness clarifications in Section 3 are accompanied by formal counterexamples and adjusted formulations in `## Formalization Notes` and `Papers/arxiv_2405_19651/FunctionalInequalities.lean`:
1. In Proposition 1 (Eq. (3.1)), the logarithmic double inequality requires `0 ≤ p` in addition to `p ≤ b_{m+1} / W_{m+1}` so the logarithm argument remains positive on `(0, 1)`; the exponentiated double inequality holds without `0 ≤ p`.
2. In Proposition 3 and Corollary 1, the left inequality is an identity when `x = y`, so it holds non-strictly (`≤`, or `≥` when `p ≥ 4`) for all `x, y, x + y ∈ (0, 1)` and strictly when `x ≠ y`.

In Section 4, Remark 7's exercise asserting that `J(x) = (exp(K(√x)) - exp(π/2)) / (1 / √(1 - x) - 1)` is absolutely monotonic on `(0, 1)` is proved unconditionally (`absolutelyMonotoneOn_ratioJ`), and the three unresolved conjectures listed in Remark 8 are formalized as explicit `Prop` predicates (`tianYangConjecture1Part1`, `tianYangConjecture1Part2`, and `andersonVamanamurthyVuorinenOpenProblem`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2405_19651.lean` | Umbrella export module for `Papers.arxiv_2405_19651`. |
| `Papers/arxiv_2405_19651/Defs.lean` | Core definitions (`wallisRatio`, `expEllipticCoeff`, `gCoeff`, `funcF`, `funcG`, `auxG`, `auxLittleG`, `auxLittleG0`, `uSeq`, `vSeq`, `remG`, `symDiffRatio`, `ratioJ`) and recurrences. |
| `Papers/arxiv_2405_19651/SeriesCriteria.lean` | Remark 1, power-series absolute monotonicity criteria, Section 2.1 hypergeometric expansions (Eq. (2.7)), and boundary limits. |
| `Papers/arxiv_2405_19651/Step1.lean` | Lemma 1 (Step 1), coefficient uniqueness, power series of `G_p` and `G`, and `G'(x)` identity. |
| `Papers/arxiv_2405_19651/Step2AndStep3.lean` | Lemma 2 (Step 2: `u_n < 0` for `n ≥ 2`, `∑ u_n = 0`, `v_n > 0`, `G'` AM) and Lemma 3 (Step 3: `b_n / W_n` strictly increasing on `n ≥ 1` with limit `4`). |
| `Papers/arxiv_2405_19651/AsymptoticsAndLemma4.lean` | Refined boundary limit `(K(k) - ln(4 / √(1 - k²))) / √(1 - k²) → 0`, `(exp(K(√x)) - 4 / √(1 - x)) → 0`, Petrović's inequality (Eq. (3.9)), `F(a, 1 - a; b; 1/2)` (Eq. (3.11)), and Lemma 4. |
| `Papers/arxiv_2405_19651/MainTheorem.lean` | Theorem 1 (parts (i)–(ii)) and monotonicity/convexity API for `R_{p,m}`. |
| `Papers/arxiv_2405_19651/FunctionalInequalities.lean` | Propositions 1–3, Corollary 1, Remarks 2–5, counterexamples, adjusted formulations, and optimality theorems. |
| `Papers/arxiv_2405_19651/SymmetryAndRemarks.lean` | Gauss summation at `1`, Proposition 4 (Eq. (3.12)), Section 4 Remarks 6–8 (including unconditional proof that `J` is absolutely monotonic on `(0, 1)` and the 3 open-conjecture `Prop` definitions). |
| `## Formalization Notes` | Formalization notes and verified statement discrepancies. |
