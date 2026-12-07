# New bound on small range sum polynomials of degree $\frac{p-1}{2}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms) of Ádám Markó,
*New bound on small range sum polynomials of degree $\frac{p-1}{2}$* (`arXiv:2409.03413`).

## Formalization Notes

Notes on five statement and proof-step discrepancies in Ádám Markó,
*New bound on small range sum polynomials of degree $\frac{p-1}{2}$* (`arXiv:2409.03413`,
submitted 2024-09-05, `main.tex`), together with machine-checked
counterexamples in `Papers.arxiv_2409_03413.Errata` (`Papers/arxiv_2409_03413/Errata.lean`)
and amended statements in the formalization.

### 1. Omitted non-constancy assumption in Theorem 1.1 (`main.tex:149–151`)

- **Source statement**: Theorem 1.1 states that for any prime $p > 23$ and any polynomial
  $f \in \mathbb{F}_p[x]$ with $\sum_{x \in \mathbb{F}_p} f(x) = p$, one has
  $\deg(f) \ge \frac{p-1}{2}$.
- **Note**: While the preceding prose (`main.tex:143`) notes the exclusion of constant
  polynomials, the formal theorem statement omits $f \notin \mathbb{F}_p$ (i.e. $0 < \deg f$).
  For every odd prime $p$, the constant polynomial $f(x) = 1$ has range sum
  $\sum_{x \in \mathbb{F}_p} 1 = p$ and $\deg(1) = 0 < \frac{p-1}{2}$.
- **Counterexample and formalization**: `erratum_thm1_const_counterexample` (and
  `erratum_thm1_const_counterexample_forall`) verifies $f = 1$ on `ZMod 29` (`23 < 29`).
  `half_sub_one_le_natDegree_of_polyRangeSum_eq` and `half_sub_one_le_natDegree_of_gt_23` include
  `(hfdeg : 0 < f.natDegree)`.

### 2. Identical sums and upper limit in Lemma 2.2 (`main.tex:172–177`)

- **Source statement**: Lemma 2.2 writes
  $$\sum_{i=1}^{\frac{p-1}{4}} \left(\frac{\alpha_i - \gamma}{p}\right) = \sum_{i=1}^{\frac{p-1}{4}} \left(\frac{\alpha_i - \gamma}{p}\right) + r_\gamma$$
  with $r_\gamma \in \{c, c - p\}$ (where the upper limit in `main.tex:175` is written
  `\frac{\dd}{2}`).
- **Note**: Both sums have the identical summand $(\frac{\alpha_i - \gamma}{p})$ and
  upper index $\frac{p-1}{4}$, which forces $r_\gamma = 0 \notin \{c, c - p\}$. As used later at
  `main.tex:348`, the left-hand side sums over the $\frac{p-1}{2}$ roots $\alpha \in A$ and the
  right-hand side sums over the $\frac{p-1}{2}$ elements $\beta \in B$ of the excess-value
  multiset.
- **Counterexample and formalization**: `erratum_lemma22_identical_sums_counterexample` verifies on
  `ZMod 29` with $f(x) = x^{14} + 1$ ($\deg f = 14$, range sum $29$, leading coefficient $1$) that
  identical sums have difference $0 \notin \{1, -28\}$. `sum_roots_legendreSym_sub_eq_add_or_sub`
  formalizes the intended root-versus-excess-multiset identity.

### 3. Transposed entries for $p \equiv 3 \pmod{4}$ in Table 1 (`main.tex:215–252`)

- **Source statement**: For distinct $\alpha_1 \neq \alpha_2 \in \mathbb{F}_p$ and
  $A_{e_1, e_2} = \{\gamma \in \mathbb{F}_p : (\frac{\alpha_1 - \gamma}{p}) = e_1,\; (\frac{\alpha_2 - \gamma}{p}) = e_2\}$,
  Table 1 lists in the $p \equiv 3 \pmod{4}$ column:
  - When $(\frac{\alpha_1 - \alpha_2}{p}) = 1$: $|A_{1, -1}| = \frac{p+1}{4}$ and $|A_{-1, 1}| = \frac{p-3}{4}$.
  - When $(\frac{\alpha_1 - \alpha_2}{p}) = -1$: $|A_{1, -1}| = \frac{p-3}{4}$ and $|A_{-1, 1}| = \frac{p+1}{4}$.
- **Note**: In the $p \equiv 3 \pmod{4}$ column of both subtables, the values of
  $|A_{1, -1}|$ and $|A_{-1, 1}|$ are transposed:
  - When $(\frac{\alpha_1 - \alpha_2}{p}) = 1$ and $p \equiv 3 \pmod{4}$, $|A_{1, -1}| = \frac{p-3}{4}$ and $|A_{-1, 1}| = \frac{p+1}{4}$.
  - When $(\frac{\alpha_1 - \alpha_2}{p}) = -1$ and $p \equiv 3 \pmod{4}$, $|A_{1, -1}| = \frac{p+1}{4}$ and $|A_{-1, 1}| = \frac{p-3}{4}$.
  (Their sum $|A_{1, -1}| + |A_{-1, 1}|$ is unchanged, so the correlation sum
  $|A_{1, 1}| - |A_{1, -1}| - |A_{-1, 1}| + |A_{-1, -1}| = -1$ still holds.)
- **Counterexample and formalization**: `erratum_table1_mod_four_eq_three_counterexample` checks `ZMod 31`
  ($31 \equiv 3 \pmod{4}$) at $(\alpha_1, \alpha_2) = (1, 0)$ and $(0, 1)$, obtaining counts $7$
  and $8$ in reverse order from Table 1. `four_mul_card_quadResTranslatePairs_mod_four_eq_three`
  proves the exact counts for all primes $p \equiv 3 \pmod{4}$.

### 4. Non-strict and two-sided uniqueness thresholds in Proposition 3.4 (`main.tex:352, 483–486`)

- **Source statements**:
  1. Line 352 states that for $1 < c \le \frac{p}{4}$, there is at most one $\gamma \in \mathbb{F}_p$
     such that $\sum_{\alpha \in A} (\frac{\alpha - \gamma}{p}) \le -\frac{p-1}{4}$.
  2. Lines 483–486 state that there is at most one $\gamma \in \mathbb{F}_p$ such that
     $\lvert\sum_{\alpha \in A} (\frac{\alpha - \gamma}{p})\rvert > \frac{p-1}{4}$.
- **Note**:
  1. When $p \equiv 1 \pmod{4}$, equality $\sum_{\alpha \in A} (\frac{\alpha - \gamma}{p}) = -\frac{p-1}{4}$
     can hold at two distinct shifts $\gamma_1 \neq \gamma_2$; uniqueness requires strict
     inequality $< -\frac{p-1}{4}$ (`eq_of_four_mul_sum_legendreSym_lt_neg`), while at any shift
     with sum $\ge -\frac{p-1}{4}$ one still has
     $S_A(\gamma) - S_B(\gamma) \ge -\frac{p-1}{4} - \frac{p-1}{2} = -\frac{3p-3}{4} > c - p$.
  2. When $p \equiv 3 \pmod{4}$, two distinct shifts can satisfy
     $\lvert\sum_{\alpha \in A} (\frac{\alpha - \gamma}{p})\rvert > \frac{p-1}{4}$ with opposite
     signs (for example $+\frac{p+1}{4}$ and $-\frac{p+1}{4}$); uniqueness holds for the
     one-sided positive condition $\sum_{\alpha \in A} (\frac{\alpha - \gamma}{p}) > \frac{p-1}{4}$
     (`eq_of_four_mul_sum_legendreSym_gt`), which is the direction needed at `main.tex:481–487`.
- **Counterexample and formalization**: `erratum_propLC_non_strict_threshold_counterexample` exhibits a
  $14$-element subset of `ZMod 29` with two shifts $\gamma_1 = 0 \neq 2 = \gamma_2$ attaining
  $4 \sum_{\alpha \in A} (\frac{\alpha - \gamma}{29}) = -28 = -(29 - 1)$, and
  `erratum_propLC_abs_two_point_counterexample` exhibits a $15$-element subset of `ZMod 31`
  with two shifts $\gamma_1 = 0 \neq 10 = \gamma_2$ attaining
  $4 \lvert\sum_{\alpha \in A} (\frac{\alpha - \gamma}{31})\rvert = 32 > 31 - 1$.

### 5. Sign typos in Subsection 3.2 (`main.tex:513, 520, 524`)

- **Source statements**:
  1. Line 513 writes
     $$f(x) = \prod_{\left(\frac{\alpha - \gamma}{p}\right) = -1} (x - \alpha) = (x + \gamma)^{\frac{p-1}{2}} + 1.$$
  2. Line 524 writes $g(x) = \frac{p-1}{2}(x^{\frac{p-1}{2}} + 1)$ (after line 520 writes
     $\sum_{\alpha \in A} (\frac{\beta' - \gamma}{p}) \le -\frac{p-5}{2}$).
- **Note**:
  1. The roots satisfying $(\frac{\alpha - \gamma}{p}) = -1$ are $\alpha = \gamma + r$ with
     $(\frac{r}{p}) = -1$, whose monic polynomial is $(x - \gamma)^{\frac{p-1}{2}} + 1$ rather
     than $(x + \gamma)^{\frac{p-1}{2}} + 1$ (the two expressions coincide after substituting
     $\gamma \mapsto -\gamma$).
  2. For leading coefficient $c = \frac{p-1}{2}$, the minimal-degree polynomial of range sum $p$
     centered at $\beta'$ is $\frac{p-1}{2}((x - \beta')^{\frac{p-1}{2}} - 1)$ (equivalently
     $\frac{p+1}{2}(1 - (x - \beta')^{\frac{p-1}{2}})$), whereas
     $\frac{p-1}{2}(x^{\frac{p-1}{2}} + 1)$ has range sum $\frac{p(p-1)}{2} \neq p$.
- **Counterexample and formalization**: `erratum_unicity_half_sub_one_sign_counterexample` verifies on
  `ZMod 29` that $14(x^{14} + 1)$ has range sum $406 \neq 29$ while $14(x^{14} - 1)$ has range
  sum $29$, and `erratum_unicity_shift_sign_counterexample` verifies on `ZMod 29` at $\gamma = 1$
  that $(x - 1)^{14} + 1 \neq (x + 1)^{14} + 1$. `Unicity.lean` proves the exact four-family
  classification (`classification_of_natDegree_eq_half_sub_one`).

## Source & Attribution

- **Title**: *New bound on small range sum polynomials of degree $\frac{p-1}{2}$*
- **Author(s)**: Ádám Markó
- **Copyright**: Copyright © 2024 Ádám Markó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03413 (`arXiv:2409.03413v1`, submitted 2024-09-05); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, propositions, and theorems of
`main.tex` (`arXiv:2409.03413`, Sections 1–3, including Subsection 3.1
and Subsection 3.2), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Section 1 (Theorem 1.1)**: lower bound `(p - 1) / 2 ≤ f.natDegree` for every non-constant
  polynomial $f \in \mathbb{F}_p[x]$ whose range sum over $\mathbb{F}_p$ (identifying elements with
  $\{0, 1, \dots, p-1\} \subset \mathbb{N}$) equals $p$, for all primes $p$ and in particular for
  $p > 23$.
- **Section 2 (Lemmas 2.1 and 2.2)**: complete splitting of minimal positive-degree polynomials
  ($\deg f = \frac{p-1}{2}$, range sum $p$) into $\frac{p-1}{2}$ distinct linear factors over
  $\mathbb{F}_p$, together with the shifted Legendre symbol congruence and two-value integer
  identity relating the root set $A$ and the excess-value multiset $B$.
- **Section 3 (Theorem 3.1, Table 1, Proposition 3.2, Proposition 3.3)**:
  exact second-moment identity, Cauchy–Schwarz $L^1$ and double-sum Legendre bounds, exact
  intersection cardinalities of translated quadratic residue and nonresidue classes for
  $p \equiv 1, 3 \pmod{4}$, multiset Legendre bounds in terms of squared multiplicities, and
  sharp two-point and half-sum Legendre estimates.
- **Subsection 3.1 (Proposition 3.4)**: classification of the leading coefficient of every
  polynomial $f \in \mathbb{F}_p[x]$ of degree $\frac{p-1}{2}$ with range sum $p$ for primes
  $p \ge 23$ into the four values $\{1, \frac{p-1}{2}, \frac{p+1}{2}, -1\}$.
- **Subsection 3.2 (`Unicity`)**: explicit characterization and uniqueness up to translation
  showing that for primes $p \ge 23$, every polynomial $f \in \mathbb{F}_p[x]$ of degree
  $\frac{p-1}{2}$ with range sum $p$ belongs to one of the four one-parameter families
  $(x - \gamma)^{\frac{p-1}{2}} + 1$, $-(x - \gamma)^{\frac{p-1}{2}} + 1$,
  $\frac{p-1}{2}((x - \gamma)^{\frac{p-1}{2}} - 1)$, or
  $\frac{p+1}{2}((x - \gamma)^{\frac{p-1}{2}} + 1)$.

See `## Formalization Notes` and `Papers.arxiv_2409_03413.Errata` for five minor
statement and proof-step discrepancies in `arXiv:2409.03413` resolved in the formalization and
witnessed by machine-checked counterexamples on `ZMod 29` and `ZMod 31`.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2409_03413` and are re-exported by
`Papers/arxiv_2409_03413.lean`.

| Module | Source section | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2409_03413/Basic.lean` | Sections 1–2 | `polyRangeSum`, `polyRangeSum_comp_affine`, `excessMultiset`, `card_excessMultiset_eq_card_roots`, `sum_val_mul_eq_sub_roots_add_excessMultiset`, `sum_legendreSym_sub_mul_sub` |
| `Papers/arxiv_2409_03413/CharacterBounds.lean` | Section 3 (Theorem 3.1, Table 1, Propositions 3.2–3.3) | `sum_sq_sum_legendreSym_sub`, `sum_abs_sum_legendreSym_le`, `abs_sum_sum_legendreSym_le`, `sum_abs_sum_excessMultiset_legendreSym_le`, `four_mul_card_quadResTranslatePairs`, `eq_of_four_mul_sum_legendreSym_gt`, `eq_of_four_mul_sum_legendreSym_lt_neg`, `abs_sum_filter_neg_one_legendreSym_sub_le_one` |
| `Papers/arxiv_2409_03413/DegreeBound.lean` | Section 1 (Theorem 1.1), Section 2 (Lemmas 2.1–2.2) | `half_sub_one_le_natDegree_of_polyRangeSum_eq`, `half_sub_one_le_natDegree_of_gt_23`, `splits_of_natDegree_eq_half_sub_one`, `sum_roots_legendreSym_sub_eq_add_or_sub`, `card_gamma_eq_sub_leadingCoeff_val`, `card_gamma_eq_leadingCoeff_val` |
| `Papers/arxiv_2409_03413/LeadingCoeff.lean` | Subsection 3.1 (Proposition 3.4) | `comp_C_mul_X_of_legendreSym_eq_neg_one`, `exists_excess_high_mult_of_leadingCoeff_eq_half_sub_one`, `leadingCoeff_mem_of_natDegree_eq_half_sub_one` |
| `Papers/arxiv_2409_03413/Unicity.lean` | Subsection 3.2 (`Unicity`) | `polyFamilyOne`, `polyFamilyNegOne`, `polyFamilyHalfSubOne`, `polyFamilyHalfAddOne`, `eq_polyFamilyOne_of_leadingCoeff_eq_one`, `eq_polyFamilyNegOne_of_leadingCoeff_eq_neg_one`, `eq_polyFamilyHalfSubOne_of_leadingCoeff_eq`, `eq_polyFamilyHalfAddOne_of_leadingCoeff_eq`, `classification_of_natDegree_eq_half_sub_one` |
| `Papers/arxiv_2409_03413/Errata.lean` | Sections 1–3 | `erratum_thm1_const_counterexample`, `erratum_lemma22_identical_sums_counterexample`, `erratum_table1_mod_four_eq_three_counterexample`, `erratum_propLC_non_strict_threshold_counterexample`, `erratum_propLC_abs_two_point_counterexample`, `erratum_unicity_half_sub_one_sign_counterexample`, `erratum_unicity_shift_sign_counterexample` |
