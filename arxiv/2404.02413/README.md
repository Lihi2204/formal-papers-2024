# Generalization of Spivey's Recurrence Relation (`arXiv:2404.02413v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Taekyun Kim and Dae San Kim, *Generalization of Spivey's recurrence
relation* (`arXiv:2404.02413v1`).

## Formalization Notes

Source inspected: Taekyun Kim and Dae San Kim, *Generalization of Spivey's recurrence relation*,
`arXiv:2404.02413v1` (2024-04-02), `main.tex`.

### 1. Typographical Subscript in Theorem 2.6 (`main.tex`, line 317)

- **Compiled source location (`arXiv:2404.02413v1`)**: Section 2, Theorem 2.6 (`main.tex`, lines
  314–320, displayed formula at line 317).
- **Printed statement**: For $n, l \ge 0$, the left-hand side of Theorem 2.6 is printed as
  $$\phi_{l+y}^{Y}(y) = \sum_{k=0}^{n} \sum_{m=0}^{l} \binom{l}{m} \frac{y^{k}}{k!}
    \sum_{l_{1}+\cdots+l_{k}=n} \binom{n}{l_{1},\dots,l_{k}}
    E\!\left[S_{k}^{l-m} \prod_{i=1}^{k} Y_{i}^{l_{i}}\right] \phi_{m}^{Y}(y),$$
  where $l_{1}, \dots, l_{k}$ are positive integers.
- **Note**: In the subscript of $\phi_{l+y}^{Y}(y)$ on the left-hand side, $l + y$ is a
  typographical slip for $l + n$. Here $y$ is the polynomial variable (which need not be an
  integer), whereas the generating-function derivation immediately preceding Theorem 2.6
  (`main.tex`, equation `(34)` at line 311), the $Y = 1$ specialization immediately following
  Theorem 2.6 (`main.tex`, equation `(34-1)` at line 323), and the Section 3 summary (`main.tex`,
  line 364) all use degree $l + n$.
- **Lean counterexamples under all standing assumptions**: Even when $y$ takes a natural-number
  value so that $l + y \in \mathbb{N}$ is a well-defined degree index, setting $l = 0$, $n = 2$, and
  $y = 1$ refutes $\phi_{l+y}^{Y}(y) = \text{RHS}$ on genuine probability spaces satisfying every
  standing assumption of `arXiv:2404.02413v1` (`IsProbabilityMeasure`, moment-generating function
  defined on a neighborhood of $0$, and mutually independent copies $(Y_j)$ of $Y$):
  - On the countable product Bernoulli space `(ℕ → Bool, bernoulliProdMeasure)` with non-constant
    $\{0, 2\}$-valued i.i.d. random variables (`variance = 1 > 0`), the printed left-hand side is
    $\phi_{0+1}^{Y}(1) = 1$ while the right-hand side equals $\phi_{0+2}^{Y}(1) = 3$
    (`Papers.arxiv_2404_02413.probBellPoly_printed_sub_ne_rhs_twoBernoulli` and
    `Papers.arxiv_2404_02413.exists_theorem_2_6_subscript_counterexample` in
    `Papers/arxiv_2404_02413/ErrataAndWitnesses.lean`).
  - For constant $Y = 1$, the printed left-hand side is $\phi_{1}(1) = 1$ while the right-hand side
    equals $\phi_{2}(1) = 2$ (`Papers.arxiv_2404_02413.probBellPoly_printed_sub_ne_rhs_const_one` in
    `Papers/arxiv_2404_02413/ErrataAndWitnesses.lean`).
- **Formalized statement**: Replacing the subscript $l + y$ with $l + n$ gives the intended identity
  for $\phi_{l+n}^{Y}(y)$, proved for all $n, l \in \mathbb{N}$ and $y \in \mathbb{R}$ as
  `Papers.arxiv_2404_02413.probBellPoly_add` in `Papers/arxiv_2404_02413/SpiveyGeneralization.lean`.

### 2. Typographical Multinomial Index in the $Y = 1$ Specialization of Theorem 2.7 (`main.tex`, line 353)

- **Compiled source location (`arXiv:2404.02413v1`)**: Section 2, unnumbered $Y = 1$ display
  following Theorem 2.7 (`main.tex`, lines 352–355, intermediate line 353).
- **Note**: In the intermediate multinomial sum over $l_1 + \cdots + l_k = l$, the multinomial
  coefficient is typeset as $\binom{n}{l_1, \dots, l_k}$ instead of $\binom{l}{l_1, \dots, l_k}$.
  Theorem 2.7 immediately preceding it (`main.tex`, line 347) and the simplified Stirling expression
  $\genfrac{\{}{\}}{0pt}{}{l}{k}$ immediately following it (`main.tex`, line 354) confirm the
  intended numerator $l$, which is used in establishing
  `Papers.arxiv_2404_02413.probRBellPoly_const_one_add`.

## Source & Attribution

- **Title**: *Generalization of Spivey's recurrence relation*
- **Authors**: Taekyun Kim and Dae San Kim
- **Copyright**: Copyright © 2024 Taekyun Kim and Dae San Kim (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2404.02413v1 (`arXiv:2404.02413v1`, 2024-04-02, `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 without warranties
  of any kind, as set forth in Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2404.02413/`,
  `Papers/arxiv-2404.02413.lean`, and the companion documentation in `README.md`
  are an AI-generated formalization adapted from the `arXiv:2404.02413v1` preprint, translating its
  mathematical definitions, theorems, and proofs into machine-checked Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, background identity, theorem, and specialization in Sections 1 and 2 of
`arXiv:2404.02413v1` (Section 3 is a concluding summary without additional claims) is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No
`megatheorem`s or open-conjecture hypotheses are used, and no compiled results are omitted.

Real-valued random variables $Y : \Omega \to \mathbb{R}$ and mutually independent copy sequences
$(Y_j)$ are modeled on general probability spaces $(\Omega, \mu)$ (`[IsProbabilityMeasure μ]`) via
`ProbabilityTheory.mgf`, `ProbabilityTheory.integrableExpSet`, `ProbabilityTheory.iIndepFun`, and
`ProbabilityTheory.IdentDistrib`, under the paper's standing assumption
`0 ∈ interior (integrableExpSet Y μ)` that the moment-generating function of $Y$ exists on a
neighborhood of the origin.

One typographical subscript slip in the displayed formula of Theorem 2.6 ($\phi_{l+y}^{Y}(y)$ in
place of $\phi_{l+n}^{Y}(y)$ at `main.tex` line 317) is documented with genuine probability-space
counterexamples in `## Formalization Notes` and proved in its intended form $\phi_{l+n}^{Y}(y)$ in
`Papers.arxiv_2404_02413.probBellPoly_add`.

## Section-to-Module Mapping

| Source section (`arXiv:2404.02413v1`) | Lean modules | Key declarations |
|:--- |:--- |:--- |
| Section 1: Classical Stirling, $r$-Stirling, Bell, $r$-Bell, partial Bell polynomials, and Spivey's recurrence ((1)–(14)) | `PaperLib/Combinatorics/Enumerative/RBell.lean` (plus `Stirling.lean`, `Twelvefold.lean`, `ExponentialBell.lean`) | `X_add_pow_eq_sum_rStirlingSecond_descPochhammer`, `Nat.rStirlingSecond_add_add_eq_sum_Icc`, `Nat.bell_add_spivey`, `Nat.rBell`, `Combinatorics.rBellPoly`, `Real.hasSum_touchardBellPoly_div_factorial`, `Real.hasSum_rBellPoly_div_factorial` |
| Section 1: Moment-generating function expansion and probabilistic Stirling/Bell preliminaries ((16)–(18)) | `Papers/arxiv_2404_02413/ProbabilisticRBell.lean` | `Papers.arxiv_2404_02413.hasSum_moment_div_factorial_mgf`, `Papers.arxiv_2404_02413.probStirlingSecond`, `Papers.arxiv_2404_02413.probStirlingSecond_eq_alternating_sum`, `Papers.arxiv_2404_02413.probBellPoly`, `Papers.arxiv_2404_02413.probBellPoly_succ` |
| Section 2: Probabilistic $r$-Stirling numbers and probabilistic $r$-Bell polynomials ((19), (21), (23), (26), (30), Theorems 2.1–2.4) | `Papers/arxiv_2404_02413/ProbabilisticRBell.lean` | `Papers.arxiv_2404_02413.probRStirlingSecond`, `Papers.arxiv_2404_02413.hasSum_probRStirlingSecond_add_div_factorial_of_subset`, `Papers.arxiv_2404_02413.probRStirlingSecond_eq_alternating_sum`, `Papers.arxiv_2404_02413.probRBellPoly`, `Papers.arxiv_2404_02413.hasSum_probRBellPoly_div_factorial_of_subset`, `Papers.arxiv_2404_02413.probRBellPoly_eq_sum_incompleteBellPoly`, `Papers.arxiv_2404_02413.probRBellPoly_succ` |
| Section 2: Generalizations of Spivey's recurrence relation and specializations ((0), (34-1), Theorems 2.5–2.7, $Y = 1$ and $n = 1$ specializations) | `Papers/arxiv_2404_02413/SpiveyGeneralization.lean`, `PaperLib/Combinatorics/Enumerative/RBell.lean` | `Papers.arxiv_2404_02413.probBell_add`, `Papers.arxiv_2404_02413.probBellPoly_add`, `Papers.arxiv_2404_02413.probRBellPoly_add`, `Papers.arxiv_2404_02413.probRBellPoly_add_posCompositions`, `Papers.arxiv_2404_02413.probRBellPoly_const_one_add`, `Papers.arxiv_2404_02413.probBellPoly_const_one_add`, `Papers.arxiv_2404_02413.probBell_const_one_add`, `Papers.arxiv_2404_02413.probRBellPoly_add_one_right`, `Combinatorics.touchardBellPoly_add`, `Combinatorics.rBellPoly_add` |
| Intended-domain i.i.d. Bernoulli witness & Theorem 2.6 subscript counterexamples | `Papers/arxiv_2404_02413/ErrataAndWitnesses.lean` | `Papers.arxiv_2404_02413.bernoulliProdMeasure`, `Papers.arxiv_2404_02413.twoBernoulliRV`, `Papers.arxiv_2404_02413.variance_twoBernoulliRV_pos`, `Papers.arxiv_2404_02413.probBellPoly_printed_sub_ne_rhs_twoBernoulli`, `Papers.arxiv_2404_02413.exists_theorem_2_6_subscript_counterexample` |
