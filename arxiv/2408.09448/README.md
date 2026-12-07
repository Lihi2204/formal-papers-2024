# Zeros and $S$-Units in Sums of Terms of Recurrence Sequences in Function Fields (`arXiv:2408.09448v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Darsana N and S. S. Rout, *"Zeros and $S$-units in sums of terms of recurrence sequences in function fields"*, `arXiv:2408.09448v2`.

## Formalization Notes

All references below correspond to the compiled LaTeX source `main.tex` of `arXiv:2408.09448v2`.

### 1. Theorem 2.2 (`main.tex` lines 157–179) and Subsection 5.1 (`main.tex` line 472): Omitted One-Constant-Index Family in Necessity Direction

- **Source location**: Section 2, Theorem 2.2 (`main.tex` lines 157–179) and Section 5, Subsection 5.1 (`main.tex` lines 461–472, `arXiv:2408.09448v2`).
- **Note**: Theorem 2.2 states that if $U_n + V_m + W_\ell = 0$ (Eq. (10)) has solutions $(n, m, \ell) \in \mathbb{N}^3$ satisfying $a_i \alpha_i^n + b_j \beta_j^m + c_k \gamma_k^\ell \neq 0$ (Eq. (11)) with unbounded $\max(n, m, \ell)$, then either Eq. (13) or Eq. (14) holds with $1 \le t_1 \le d_1$, $1 \le t_2 \le d_2$, and $1 \le t_3 \le d_3$. However, when one recurrence vanishes at a fixed index (for instance $W_{\ell_0} = 0$ when $d_3 \ge 3$) and $U_n + V_m = 0$ along an infinite arithmetic progression, Eq. (10) and Eq. (11) can hold for all sufficiently large $t$ even when the characteristic roots of $W$ are multiplicatively independent from those of $U$ and $V$, so no nonempty subset of $W$ cancels against a nonempty subset of $U$ or $V$.
- **Lean counterexample**: `Papers.arxiv_2408_09448.erratum1_omitted_constant_index_family` in `Papers/arxiv-2408.09448/Counterexamples.lean`, taking over $\mathbb{C}(x)$ ($d_1 = 2, d_2 = 2, d_3 = 3$):
  $$U_n = (x - 1)^n + (x - 2)^n, \quad V_m = -(x - 1)^m - (x - 2)^m, \quad W_\ell = (x - 3)^\ell + (x - 4)^\ell - 2(x - 5)^\ell,$$
  which satisfies all hypotheses of Theorem 2.2 and admits $(n, m, \ell) = (t, t, 0)$ for every $t \ge 2$ as solutions to Eq. (10) and Eq. (11), while no nonempty block of $W$ cancels against a nonempty block of $U$ or $V$ along any positive progression.
- **Formalized statement**: `ThreeRecurrenceInfiniteFamily`, `theorem2_three_recurrence_sum_dichotomy`, and `theorem2_three_recurrence_iff` (`Papers/arxiv-2408.09448/ThreeRecurrencePartition.lean`, `Papers/arxiv-2408.09448/Theorem2.lean`), which include the three one-constant-index families ($U_{n_0} = 0$, $V_{m_0} = 0$, $W_{\ell_0} = 0$) alongside the synchronized three-recurrence block family.

### 2. Theorem 2.2 (`main.tex` lines 172–178) and Propositions 5.2–5.3 (`main.tex` lines 329–331, 376–378): Uncoupled Arithmetic Progressions in Sufficiency Direction

- **Source location**: Section 2, Theorem 2.2 (Eq. (13), Eq. (14), `main.tex` lines 172–178) and Section 5, Propositions 5.2 and 5.3 (`main.tex` lines 329–331, 376–378, `arXiv:2408.09448v2`).
- **Note**: Equations (13) and (14) index the blocks $U^{(1)}$ and $U^{(2)}$ (and likewise $V^{(1)}, V^{(2)}$ and $W^{(1)}, W^{(2)}$) by separate linear forms in $m$ and $\ell$ without requiring the index progressions for blocks of the same recurrence to agree or requiring positive step sizes. When those progressions have disjoint images in $\mathbb{N}$, Eq. (13) or Eq. (14) can hold identically for all $(m, \ell) \in \mathbb{N}^2$ even when $U_n + V_m + W_\ell = 0$ has no solutions in $\mathbb{N}^3$.
- **Lean counterexample**: `Papers.arxiv_2408_09448.erratum2_uncoupled_progression_no_solutions` in `Papers/arxiv-2408.09448/Counterexamples.lean`, taking over $\mathbb{C}(x)$ ($d_1 = d_2 = d_3 = 2$, satisfying $d_1 \ge d_2 \ge d_3$ and $d_1 < d_2 + d_3$):
  $$U_n = (x - 1)^n + (x - 2)^n, \quad V_m = -(x - 1)^{2m} + 2(x - 3)^{2m}, \quad W_\ell = -(x - 2)^{2\ell+1} - 2(x - 3)^{2\ell},$$
  which satisfies all hypotheses of Theorem 2.2 and Proposition 5.3 and solves Eq. (14) identically for all $(m, \ell) \in \mathbb{N}^2$ with positive steps, while $U_n + V_m + W_\ell = 0$ has no solutions $(n, m, \ell) \in \mathbb{N}^3$.
- **Formalized statement**: `MatchesThreeProg`, `proposition2_twoTerm_ge_add`, `proposition3_twoTerm_lt_add_of_lt`, `proposition3_twoTerm_lt_add` (`Papers/arxiv-2408.09448/ThreeRecurrencePartition.lean`), and `theorem2_three_recurrence_iff` (`Papers/arxiv-2408.09448/Theorem2.lean`), synchronizing all blocks along a common progression $(n_0 + p t, m_0 + q t, \ell_0 + r t)$ with $p, q, r > 0$.

### 3. Proposition 5.3 (`main.tex` lines 416–437): Third-Block Summation Range

- **Source location**: Section 5, proof of Proposition 5.3 (`main.tex` lines 416–437, `arXiv:2408.09448v2`).
- **Note**: Lines 416–437 index the third paired block over $d_1 + 1 \le u \le (d_2 + d_3 - d_1)/2$. Under the ordering $d_1 \ge d_2 \ge d_3$ (`main.tex` line 473) and $d_1 < d_2 + d_3$, exact integer arithmetic gives $d_2 + d_3 - d_1 \le d_1 < 2(d_1 + 1)$, so $(d_2 + d_3 - d_1)/2 < d_1 + 1$ and that summation interval is empty (the intended third-block cardinality is $(d_2 + d_3 - d_1)/2$, corresponding after root relabeling to $t + 1 \le u \le d_2$). More generally, without prior relabeling, the blocks require arbitrary subset partitions of the characteristic roots rather than fixed prefix/suffix index slices.
- **Lean counterexample**: `Papers.arxiv_2408_09448.erratum3_prop53_index_range_counterexample` in `Papers/arxiv-2408.09448/Counterexamples.lean` (proving the integer inequality for all $d_1 \ge d_2 \ge d_3$ with $d_1 < d_2 + d_3$ and instantiating concrete order-$2$ non-degenerate recurrences over $\mathbb{C}(x)$).
- **Formalized statement**: `ThreeRecurrenceMatching`, `proposition3_twoTerm_lt_add_of_lt`, and `proposition3_twoTerm_lt_add` in `Papers/arxiv-2408.09448/ThreeRecurrencePartition.lean`.

### 4. Lemma 5.1 (`main.tex` lines 318–322): Step-Sign Condition over $\mathbb{N}^2$

- **Source location**: Section 5, Lemma 5.1 (`main.tex` lines 318–322, `arXiv:2408.09448v2`).
- **Note**: Lemma 5.1 restricts solutions to $(n, m) \in \mathbb{N}^2$ and states that $\max(n, m) \le C$ unless there exist integers $n_0, m_0, r, s$ with $rs \neq 0$ matching $(a_i \alpha_i^{n_0}, \alpha_i^r)$ with $(b_i \beta_i^{m_0}, \beta_i^s)$, adding *"In this case, we have infinitely many solutions."* While $rs \neq 0$ yields infinitely many solutions in $\mathbb{Z}^2$, over $\mathbb{N}^2$ opposite-sign steps ($rs < 0$) yield only finitely many solutions in $\mathbb{N}^2$; infinitely many solutions in $\mathbb{N}^2$ require $r$ and $s$ to have the same sign (equivalently $r > 0$ and $s > 0$ with $n_0, m_0 \in \mathbb{N}$).
- **Lean counterexample**: `Papers.arxiv_2408_09448.erratum4_lemma51_negative_step_counterexample` in `Papers/arxiv-2408.09448/Counterexamples.lean`, taking $U_n = (x - 1)^n + (x - 2)^n$ and $V_m = (x - 1)^{-m} + (x - 2)^{-m}$ over $\mathbb{C}(x)$, which satisfy all hypotheses of Lemma 5.1 and the matching relation with $(n_0, m_0, r, s) = (0, 0, 1, -1)$ ($rs = -1 \neq 0$), yet $U_n = V_m$ has only the single solution $(0, 0)$ in $\mathbb{N}^2$.
- **Formalized statement**: `fuchs_petho_two_recurrence_eq` and `infinite_solutions_two_recurrence_iff` in `Papers/arxiv-2408.09448/TwoRecurrence.lean`, requiring $0 < r$ and $0 < s$.

### 5. Remark 2.3 (`main.tex` line 182): Sign Typo in $V_m$

- **Source location**: Section 2, Remark 2.3 (`main.tex` lines 182–187, `arXiv:2408.09448v2`).
- **Note**: Line 182 defines $V_m = (x - t)^m + 2(x - 2t)^m$ alongside $U_n = (x - t)^n + (x - 2t)^n$ and $W_\ell = (x - 2t)^\ell - 2(x - t)^\ell$, whereas line 186 writes $(x - 2t)^n - 2(x - 2t)^n + (x - 2t)^n = 0$. With $+2(x - 2t)^m$ on line 182, the diagonal sum is $U_n + V_n + W_n = 4(x - 2t)^n \neq 0$ for every $n \in \mathbb{N}$.
- **Lean counterexample**: `Papers.arxiv_2408_09448.erratum5_remark23_sign_typo` in `Papers/arxiv-2408.09448/Counterexamples.lean` ($t = 1$ over $\mathbb{C}(x)$).
- **Formalized statement**: `remark2_3_threeTerm_cancellation_example` in `Papers/arxiv-2408.09448/Theorem2.lean` (with $V_m = (x - t)^m - 2(x - 2t)^m$).

### 6. Remark 5.5 (`main.tex` lines 501–509): Equal-Step Progression Derivation

- **Source location**: Section 5, Remark 5.5 (`main.tex` lines 501–509, `arXiv:2408.09448v2`).
- **Note**: From pairwise multiplicative dependence $\alpha_i^{s_i} = \beta_i^{r_i}$ and $\alpha_i^{t_i} = \gamma_i^{k_i}$ with $r_i < s_i$ and $t_i < k_i$, lines 502–504 write $(\beta_i / \alpha_i)^{r_i} = (\gamma_i / \alpha_i)^{t_i} = 1$ and deduce an equal-step solution family $(n_0 + h u, m_0 + h u, \ell_0 + h u)$. In fact $\alpha_i^{s_i} = \beta_i^{r_i}$ gives $(\beta_i / \alpha_i)^{r_i} = \alpha_i^{s_i - r_i}$, which for $\alpha_i \notin k^*$ and $r_i < s_i$ is never $1$; an infinite progression requires scaled steps $(n_0 + p u, m_0 + q u, \ell_0 + w u)$ satisfying $\beta_i^q = \alpha_i^p$ and $\gamma_i^w = \alpha_i^p$ uniformly across $1 \le i \le d$.
- **Lean counterexample**: `Papers.arxiv_2408_09448.erratum6_remark55_step_derivation` in `Papers/arxiv-2408.09448/Counterexamples.lean`, taking the order-$2$ non-degenerate recurrences $U_n = (x - 1)^{2n} + (x - 2)^{2n}$, $V_m = (x - 1)^{4m} + (x - 2)^{4m}$, and $W_\ell = -2(x - 1)^\ell - 2(x - 2)^\ell$ over $\mathbb{C}(x)$, which vanish termwise at $(0, 0, 0)$ and satisfy $\alpha_i^2 = \beta_i^1$ and $\alpha_i^1 = \gamma_i^2$ ($1 < 2$), while $U_h + V_h + W_h \neq 0$ for every $h > 0$ (and $U_{2u} + V_u + W_{4u} = 0$ for every $u \in \mathbb{N}$).
- **Formalized statement**: `remark5_mulDep_equal_step_family` (when $(\beta_i / \alpha_i)^{r_i} = (\gamma_i / \alpha_i)^{t_i} = 1$) and `remark5_mulDep_scaled_step_family` (general synchronized steps $\beta_i^q = \alpha_i^p$, $\gamma_i^w = \alpha_i^p$) in `Papers/arxiv-2408.09448/Theorem2.lean`.

### 7. Lemma 3.1(b),(f) (`main.tex` lines 198, 204, 208): Zero-Sum and Zero-Evaluation Cases under $\mathcal{H}(0) = \infty$

- **Source location**: Section 3, line 198 and Lemma 3.1(b),(f) (`main.tex` lines 204, 208, `arXiv:2408.09448v2`).
- **Note**: Line 198 explicitly defines $\mathcal{H}(0) = \infty$. Under that convention, for $f, g \in L^*$, the upper bound $\mathcal{H}(f + g) \le \mathcal{H}(f) + \mathcal{H}(g)$ in Lemma 3.1(b) fails when $g = -f$ ($\mathcal{H}(0) = \infty > 2\mathcal{H}(f)$), and the identity $\mathcal{H}(P(f)) = \deg P \cdot \mathcal{H}(f)$ in Lemma 3.1(f) fails when $f \in k^*$ is a root of $P \in k[T] \setminus \{0\}$ ($\mathcal{H}(0) = \infty \neq \deg P \cdot 0$); when $f \notin k$ and $k$ is algebraically closed, $P(f) \neq 0$ holds automatically.
- **Lean counterexample**: `Papers.arxiv_2408_09448.erratum7_lemma31_zero_value_counterexample` in `Papers/arxiv-2408.09448/Counterexamples.lean` (taking $f = x - 1, g = -(x - 1) \in \mathbb{C}(x)^*$ for (b), and $f = 1 \in \mathbb{C}(x)^*, P(T) = T - 1$ for (f)).
- **Formalized statement**: `height_add_le` (assuming $f + g \neq 0$), `height_poly_aeval` (assuming $P(f) \neq 0$), and `height_poly_aeval_of_notMem_range` (proving $P(f) \neq 0$ and the height identity whenever $f \notin k$) in `Papers/arxiv-2408.09448/Preliminaries.lean`.

## Source & Attribution

- **Title**: *Zeros and $S$-units in sums of terms of recurrence sequences in function fields*
- **Author(s)**: Darsana N, S. S. Rout
- **Copyright**: Copyright © 2024 Darsana N, S. S. Rout (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09448 (`arXiv:2408.09448v2`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiomatic foundation**: All declarations in `Papers.arxiv_2408_09448` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms.
- **Canonical carriers**:
  - Function fields, places, genus, principal/pole divisors, $S$-units, and global/extended heights use `TauCeti.IsFunctionField`, `TauCeti.Place`, `TauCeti.genus`, `TauCeti.Place.sUnits`, `TauCeti.Divisor.globalHeight`, and `TauCeti.Divisor.extGlobalHeight`, with Proposition 3.2 derived from `TauCeti.Divisor.brownawell_masser_isAlgClosed` (`PaperLib.FieldTheory.FunctionField.BrownawellMasser`).
  - Simple linear recurrences and Binet expansions use `LinearRecurrence` and `LinearRecurrence.binetSeq` (`PaperLib.Algebra.LinearRecurrence.BinetOperator`).
  - Following standard function-field conventions (as in Heintze [14]), multiplicative independence of algebraic functions in $L/k$ is modeled modulo the constant subgroup $k^*$ via `TauCeti.IsMulIndepModConstants` (`PaperLib.NumberTheory.FunctionField.ShiftedUnitGcd`).
- **Amended statements**: Statement and proof-step discrepancies in Lemma 3.1, Lemma 5.1, Propositions 5.2–5.3, Theorem 2.2, Remark 2.3, and Remark 5.5 of `arXiv:2408.09448v2` are formalized in sharp amended form alongside compiling counterexamples over $\mathbb{C}(x)$ in `Papers/arxiv-2408.09448/Counterexamples.lean` (see `## Formalization Notes`).

## Module Structure

| Module | Source Sections | Contents |
| --- | --- | --- |
| `Papers.arxiv_2408_09448.Preliminaries` | Sec. 1, Sec. 3 | Projective height (`projectiveHeight`), Lemma 3.1 height calculus, Proposition 3.2 Brownawell–Masser bridge, Lemma 3.3 multiplicative-independence height bound, distinct-root Binet expansion, splitting-field function-field structure. |
| `Papers.arxiv_2408_09448.Theorem1` | Sec. 2 (Thm. 2.1), Sec. 4 | Minimal nonempty vanishing subsums and finiteness of $S$-unit values in $U_{n_1} + \cdots + U_{n_r}$ (`theorem1_sUnit_sum_bound`, `theorem1_sUnit_sum_bound_of_recurrence`). |
| `Papers.arxiv_2408_09448.TwoRecurrence` | Sec. 5 (Lem. 5.1) | Root-of-unity rigidity, minimal vanishing subsum partitions, amended Lemma 5.1 dichotomy and equivalence (`fuchs_petho_two_recurrence_eq`, `infinite_solutions_two_recurrence_iff`), and inhomogeneous bound $U_n + V_m = c$ (`two_recurrence_eq_const_bound`). |
| `Papers.arxiv_2408_09448.ThreeRecurrencePartition` | Sec. 5 (Props. 5.2–5.3) | Root-pair partitions (`ThreeRecurrenceMatching`), synchronized progression matching (`MatchesThreeProg`, `ThreeRecurrenceInfiniteFamily`), and amended Propositions 5.2 and 5.3 (`proposition2_twoTerm_ge_add`, `proposition3_twoTerm_lt_add_of_lt`, `proposition3_twoTerm_lt_add`). |
| `Papers.arxiv_2408_09448.Theorem2` | Sec. 2 (Thm. 2.2, Rem. 2.3), Subsec. 5.1, Rems. 5.4–5.5 | Amended Theorem 2.2 dichotomy and `↔` characterization (`theorem2_three_recurrence_sum_dichotomy`, `theorem2_three_recurrence_iff`), Remark 2.3, Remark 5.4, and Remark 5.5. |
| `Papers.arxiv_2408_09448.Counterexamples` | Secs. 2, 3, 5 | Joint non-vacuity witness over $\mathbb{C}(x)$ (`nonvacuous_witness_ratFunc`) and compiling counterexamples for all items in `## Formalization Notes`. |

## Source-to-Lean Correspondence

| Compiled Source (`arXiv:2408.09448v2`) | Lean Declaration(s) | Module | Notes |
| --- | --- | --- | --- |
| Sec. 1, Eqs. (1)–(3) | `IsNonDegenerate`, `existsUnique_binetCoeff_of_simpleRecurrence`, `splittingField_isFunctionField` | `Preliminaries` | Distinct-root Binet expansion and splitting field |
| Sec. 3, Eqs. (15)–(16) | `projectiveHeight`, `projectiveHeight_one_pair`, `projectiveHeight_smul` | `Preliminaries` | Projective height in `WithTop ℕ` agreeing with `extGlobalHeight` |
| Sec. 3, Lem. 3.1 | `height_inv`, `height_add_le`, `sub_height_le_add`, `height_mul_le`, `sub_height_le_mul`, `height_zpow`, `height_eq_zero_iff`, `height_poly_aeval`, `height_poly_aeval_of_notMem_range` | `Preliminaries` | With `f + g ≠ 0` and `P(f) ≠ 0` under $\mathcal{H}(0) = \infty$; see `## Formalization Notes` |
| Sec. 3, Prop. 3.2 | `brownawellMasser_sUnit_bound`, `brownawellMasser_minimal_zeroSum_bound` | `Preliminaries` | Proved over any algebraically closed field $k$ of characteristic $0$ |
| Sec. 3, Lem. 3.3 | `exists_max_le_of_height_zpow_div_le` | `Preliminaries` | Proved over any algebraically closed field $k$ |
| Sec. 2, Thm. 2.1 (Eq. (8)) & Sec. 4 (Eq. (17)) | `theorem1_sUnit_sum_bound`, `theorem1_sUnit_sum_bound_of_recurrence` | `Theorem1` | Bounds $n_j \le C$ for $U_{n_1} + \cdots + U_{n_r} \in \mathcal{O}_S^*$ |
| Sec. 5, Lem. 5.1 | `fuchs_petho_two_recurrence_eq`, `infinite_solutions_two_recurrence_iff` | `TwoRecurrence` | Positive steps $0 < r, s$ over $\mathbb{N}^2$; see `## Formalization Notes` |
| Sec. 5, Prop. 5.2 | `proposition2_twoTerm_ge_add`, `proposition2_twoTerm_eq_add_eval` | `ThreeRecurrencePartition` | Synchronized positive progressions; see `## Formalization Notes` |
| Sec. 5, Prop. 5.3 | `proposition3_twoTerm_lt_add_of_lt`, `proposition3_twoTerm_lt_add`, `proposition3_twoTerm_lt_add_eval` | `ThreeRecurrencePartition` | Subset partitions and synchronized progressions; see `## Formalization Notes` |
| Sec. 2, Thm. 2.2 (Eqs. (13)–(14)) & Subsec. 5.1 | `theorem2_three_recurrence_sum_dichotomy`, `theorem2_three_recurrence_iff` | `Theorem2` | Includes one-constant-index families and synchronized steps; see `## Formalization Notes` |
| Sec. 2, Rem. 2.3 | `remark2_3_threeTerm_cancellation_example` | `Theorem2` | Amended sign $-2(x - 2t)^m$; see `## Formalization Notes` |
| Sec. 5, Rem. 5.4 | `remark4_pairwise_mulIndep_bound`, `remark4_all_cross_mulIndep_bound` | `Theorem2` | Bounds $\max(n, m, \ell) \le C$ under multiplicative independence |
| Sec. 5, Rem. 5.5 | `remark5_mulDep_equal_step_family`, `remark5_mulDep_scaled_step_family` | `Theorem2` | Equal-step root-of-unity case and general scaled-step case; see `## Formalization Notes` |
