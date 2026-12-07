# Binary Sequences Meet the Fibonacci Sequence (`arXiv:2412.11319v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Piotr Miska, Bartosz Sobolewski, and Maciej Ulas, *"Binary sequences meet
the Fibonacci sequence"* (`arXiv:2412.11319v2`), studying binary-shifted meta-Fibonacci sequences
$$f(n) = a f(n - u_n - 1) + b f(n - u_n - 2), \qquad f(0) = f(1) = 1,\; f(2) = a + b,$$
their two-sequence and higher-order generalizations, and the finiteness, automaticity, cardinality,
and topological structure of their consecutive quotient sets $\mathcal{V}(f) = \{f(n+1)/f(n)\}$.

All theorems, propositions, counterexamples, and amended statements in `Papers/arxiv_2412_11319/`
are proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
external megatheorems and no `sorry`s, inside `namespace Papers.arxiv_2412_11319`.

## Formalization Notes

All items below refer to the compiled LaTeX source
`Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`, published as
*Advances in Applied Mathematics*, DOI `10.1016/j.aam.2025.102914`). Every counterexample and
amended theorem cited below is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2412_11319`. (In `v2`, the
Section 1 introductory count for the Prouhet–Thue–Morse ratio set on line 97 was corrected from
`9` to `7`, matching Theorem 3.1.)

### 1. Exceptional points on $C_1 : b = -a$ in the PTM specialization (Section 3, Remark 3.3, line 233)

* **Source text**: Remark 3.3 (`Binary_meet_Fibonacci.tex:233`, `arXiv:2412.11319v2`) states that
  for every integer point $(a, b)$ on $C_1$ (i.e., $b = -a$, with $a, b$ not both $0$), "the set of
  values of the sequence $(f(n))_{n\in\mathbb{N}}$ is infinite as well as the set of $n \in
  \mathbb{N}$ such that $f(n) = 0$".
* **Counterexamples**: While $\{n \in \mathbb{N} \mid f(n) = 0\}$ is indeed infinite for every
  $a \in \mathbb{Z}$ (`Papers.arxiv_2412_11319.infinite_zero_metaFib_neg_ptmSeq`), the set of
  values of $f$ is finite at the two nonzero intersection points $(1, -1) \in C_1 \cap C_4$ and
  $(2, -2) \in C_1 \cap C_5$ (both analyzed later in the same remark on lines 247 and 254):
  * At $(a, b) = (1, -1)$, `Papers.arxiv_2412_11319.range_metaFib_one_neg_one_ptmSeq` proves
    `Set.range (metaFib 1 (-1) ptmSeq) = {-1, 0, 1}`, and `Papers.arxiv_2412_11319.infinite_zero_metaFib_one_neg_one_ptmSeq`,
    `Papers.arxiv_2412_11319.infinite_one_metaFib_one_neg_one_ptmSeq`, and
    `Papers.arxiv_2412_11319.infinite_neg_one_metaFib_one_neg_one_ptmSeq` confirm that all three
    values occur infinitely often.
  * At $(a, b) = (2, -2)$, `Papers.arxiv_2412_11319.metaFib_two_neg_two_ptmSeq_eq_zero` proves
    $f(n) = 0$ for all $n \ge 10$, and
    `Papers.arxiv_2412_11319.finite_range_metaFib_two_neg_two_ptmSeq` proves that the range of
    $f$ is finite.
* **Formalized statement**: `Papers.arxiv_2412_11319.infinite_range_metaFib_neg_ptmSeq` proves that
  `Set.range (metaFib a (-a) ptmSeq)` is infinite for every integer $a \in \mathbb{Z} \setminus
  \{0, 1, 2\}$. In addition, `Papers.arxiv_2412_11319.eval_ptmAuxPoly_seven_eq_zero_iff` proves
  elementarily that $C_6(\mathbb{Z}) = \{(0, 0)\}$ (proof details omitted in Remark 3.3, line 256).

### 2. Omitted coefficient $b$ in the two-sequence recurrence (Section 4, line 267)

* **Source text**: Equation `\eqref{fdefinition2}` (`Binary_meet_Fibonacci.tex:267`,
  `arXiv:2412.11319v2`) is printed as
  $\tilde{f}(n) = a\tilde{f}(n - 1 - u_n) + \tilde{f}(n - 2 - v_n)$, omitting the factor $b$ on
  the second summand.
* **Formalization**: Immediately afterwards (lines 269, 285–292 `\label{cases}`, and 294–298), the
  paper states that $\mathbf{u} = \mathbf{v}$ recovers `\eqref{fdefinition}` and uses the
  coefficient $b$ in all ratio recurrences and reset values. The formalization defines
  `twoSeqMetaFib` with $a \tilde{f}(n - 1 - u_n) + b \tilde{f}(n - 2 - v_n)$.

### 3. Single-sequence cardinality bound at $c = 2$ and Section 5 transducer $\mathcal{T}_c$ (Section 4, Proposition 4.2 `\label{main2}`, lines 311–316; Section 5, lines 384–386)

* **Source text**: Proposition 4.2 (`Binary_meet_Fibonacci.tex:311-316`, `arXiv:2412.11319v2`)
  asserts that if $\mathcal{R}(\mathbf{u}) = \{n_0 = 0 < n_1 < \cdots\}$ satisfies
  $n_{i+1} \le n_i + c$ for some $c \in \mathbb{N}_+$, then $\#\mathcal{V}(f) \le 2^{c - 1}$;
  Section 5 (lines 384–386) states under the same assumption that the shortest-path truncation
  $\mathcal{T}_c$ satisfies $\mathcal{T}_c(\tilde{\mathbf{u}}) = (h(n))_{n\in\mathbb{N}}$.
* **Counterexamples**: At $c = 2$, when $1 \in \mathcal{R}(\mathbf{u})$, the reset block $(0, 1, 0)$
  at $n_1 = 1$ overlaps the initial terms $f(0) = f(1) = 1$, $f(2) = a + b$ (so $u_3 = 0$ produces
  the ratio $h(2) = (a^2 + ab + b)/(a + b)$ distinct from $1$ and $a + b$). Taking the $2$-periodic
  sequence `altOneZeroSeq` ($u_n = 1$ for even $n$, $u_n = 0$ for odd $n$):
  * `Papers.arxiv_2412_11319.counterexample_main2_c_eq_two` proves
    `HasBoundedGaps (resetSet altOneZeroSeq) 2`, while both `ratFuncRatioSet altOneZeroSeq` in
    $\mathbb{Q}(a, b)$ and `seqRatioSet (metaFib 1 1 altOneZeroSeq)` in $\mathbb{Q}$ have exact
    cardinality $3 > 2^{2 - 1} = 2$.
  * `Papers.arxiv_2412_11319.counterexample_truncatedRatioTransducerRun_one_mem` proves that on
    the same sequence (`altOneZeroShiftSeq`) with $c = 2$, $\mathcal{T}_2$ redirects the
    distance-$1$ state to $(1, a + b)$ and outputs $1$ at index $2$, whereas $h(2) =
    (a^2 + ab + b)/(a + b) \neq 1$.
* **Amended statements**:
  * Whenever $1 \notin \mathcal{R}(\mathbf{u})$ (for any $c \ge 1$), the exact bound $2^{c - 1}$
    holds (`Papers.arxiv_2412_11319.finite_and_ncard_ratFuncRatioSet_le_of_one_notMem`,
    `Papers.arxiv_2412_11319.finite_and_ncard_seqRatioSet_metaFib_le_of_one_notMem`), and
    $\mathcal{T}_c(\tilde{\mathbf{u}}) = h$ holds at all indices
    (`Papers.arxiv_2412_11319.truncatedRatioTransducerRun_shift_three_eq`), yielding
    constructive $k$-automaticity ($2 \le k$) via finite state reachability
    (`Papers.arxiv_2412_11319.isAutomatic_truncatedRatioTransducerRun`,
    `Papers.arxiv_2412_11319.isAutomatic_metaFibRatRatio_of_transducer`).
  * For all $c \ge 3$, the bound $2^{c - 1}$ holds unconditionally without assuming
    $1 \notin \mathcal{R}(\mathbf{u})$
    (`Papers.arxiv_2412_11319.finite_and_ncard_ratFuncRatioSet_le_of_three_le`,
    `Papers.arxiv_2412_11319.finite_and_ncard_seqRatioSet_metaFib_le_of_three_le`).
  * At $c = 2$, the sharp unconditional bound is $3$
    (`Papers.arxiv_2412_11319.finite_and_ncard_ratFuncRatioSet_le_three_of_two`,
    `Papers.arxiv_2412_11319.finite_and_ncard_seqRatioSet_metaFib_le_three_of_two`).

### 4. Choice of $(s_n)$ in the non-automaticity example (Section 4, Example 4.5, lines 348–366)

* **Source text**: Example 4.5 (`Binary_meet_Fibonacci.tex:348-366`, `arXiv:2412.11319v2`) defines
  $u_n = s_n$ for $n \equiv 2 \pmod 4$ (and $0$ or $1$ on the other residue classes mod $4$) and
  states on line 365: "if we pick a non-automatic sequence $(s_n)_{n \in \mathbb{N}}$, for example
  the characteristic sequence of squares, then $\mathbf{u}$ is non-automatic too."
* **Counterexample**: Because no integer square is congruent to $2 \pmod 4$, substituting
  $s_n = \mathbf{1}_{\{\square\}}(n)$ (`squareIndicator`) yields $u_n = 0$ for every
  $n \equiv 2 \pmod 4$. Hence `modFourExampleU squareIndicator = modFourExampleV`
  (`Papers.arxiv_2412_11319.modFourExampleU_squareIndicator_eq`) is $4$-periodic and
  $k$-automatic for every $k \ge 1$
  (`Papers.arxiv_2412_11319.isAutomatic_modFourExampleU_squareIndicator`).
* **Amended witness**: Placing `squareIndicator` along the $2 \pmod 4$ progression via
  `shiftedSquareSeq n = squareIndicator ((n - 2) / 4)` produces a sequence
  `modFourExampleU shiftedSquareSeq` that is not $k$-automatic for any radix $k \ge 2$, while its
  two-sequence ratio sequence remains $4$-periodic and $k'$-automatic for every $k' \ge 1$
  (`Papers.arxiv_2412_11319.not_isAutomatic_squareIndicator`,
  `Papers.arxiv_2412_11319.not_isAutomatic_modFourExampleU_shiftedSquareSeq`).

### 5. Missing $b \neq 0$ hypothesis in Theorem 6.2 and index offset in Example 6.3 (Section 6, lines 437–468)

* **Source text**: Theorem 6.2 (`Binary_meet_Fibonacci.tex:437-442`, `arXiv:2412.11319v2`) states
  that if for every $d \in \mathbb{N}$ there exists $n_d \ge 2$ with $u_{n_d} = 0$, $u_{n_d + 1} = 1$,
  and $u_{n_d + j} = 0$ for $2 \le j \le d$, and $f(n_d) \neq 0$ for infinitely many $d$, then
  $\mathcal{V}(g) \subset \mathcal{V}(f)$; and if additionally $a \neq 0$, $a + b \neq 1$, and
  $b \notin \{-a^2, -a^2/2, -a^2/3\}$, then $\mathcal{V}(f)$ is infinite. In `v2`, Example 6.3
  (`Binary_meet_Fibonacci.tex:463`) states that taking $n_d = 2^d - 1$ for $d \in \mathbb{N}_+$
  satisfies these assumptions.
* **Counterexample**: The proof on line 446 assumes the roots $\alpha, \beta$ of $X^2 - a X - b$
  satisfy $0 \neq \alpha \neq \beta$, which requires $b \neq 0$. When $b = 0$, $a = 2$, and
  $\mathbf{u}$ is the powers-of-two indicator (`powTwoIndicator`, Example 6.3), all stated
  hypotheses of Theorem 6.2 hold with $n_d = 2^{d + 2} - 1$ and $f(n_d) \ge 1$, yet
  $\mathcal{V}(f) = \{1, 2\}$ is finite of cardinality $2$
  (`Papers.arxiv_2412_11319.counterexample_main3_b_eq_zero`). (In Example 6.3, $n_1 = 2^1 - 1
  = 1$ violates $n_d \ge 2$ and has $u_1 = 1 \neq 0$, whereas $n_d = 2^{d + 2} - 1$ for
  $d \in \mathbb{N}$ satisfies all block assumptions via `powTwoIndicator_nseq_block`.)
* **Formalized statement**: Adding $b \neq 0$ yields the infinitude of $\mathcal{V}(g)$ and
  $\mathcal{V}(f)$ (`Papers.arxiv_2412_11319.infinite_seqRatioSet_metaFibBaseSeq`,
  `Papers.arxiv_2412_11319.infinite_seqRatioSet_metaFib_of_zero_one_zero_blocks`). The inclusion
  $\mathcal{V}(g) \subseteq \mathcal{V}(f)$ holds unconditionally without $b \neq 0$
  (`Papers.arxiv_2412_11319.seqRatioSet_metaFibBaseSeq_subset`).

### 6. Preperiod at $b = 0$, sign of $a$, and nilpotent subcase in Theorem 6.5 (Section 6, lines 495–600)

* **6(a) Preperiod in the eventually-all-one $b = 0$ subcase (lines 499–502, 515–517)**:
  * *Source text*: The first bullet of Theorem 6.5 (`Binary_meet_Fibonacci.tex:499-502`,
    `arXiv:2412.11319v2`) states that when $\mathcal{V}(f)$ is finite, $(h(n))$ is ultimately
    periodic of period $l$ and preperiod $t + l$ or of period $r l$ and preperiod $t$ with
    $r \in \{1, 2, 3, 4, 6\}$. However, in the eventually-all-one branch with $b = 0$ and $a \neq 0$,
    the proof itself (lines 515–517) obtains period $2$ starting at preperiod $t + 1$ (since $0$ is
    a root of $X^3 - a X$).
  * *Counterexample*: For $a = 2$, $b = 0$, $m = 4$, $l = 1$, and `allOneAfterFour` ($u_n = 0$ for
    $n < 4$, $u_n = 1$ for $n \ge 4$), we have $t = 1$ and $f(n) > 0$ for all $n$, while
    `projRatioSeq f` has period $2$ from $t + 1 = 2$, fails period $1$ from $t + 1 = 2$, and fails
    period $r$ from $t = 1$ for every $r \in \{1, 2, 3, 4, 6\}$
    (`Papers.arxiv_2412_11319.counterexample_period_preperiod_b_eq_zero`).
  * *Repair*: `Papers.arxiv_2412_11319.periodic_trichotomy` and
    `Papers.arxiv_2412_11319.periodic_all_one_trichotomy` explicitly include the eventually-all-one
    $b = 0, a \neq 0$ subcase (period $2$ with preperiod $t + 1$).
* **6(b) Sign of $a$ in the period-$4$ and period-$6$ cubic parameterizations (line 527)**:
  * *Source text*: In the proof of Theorem 6.5 (`Binary_meet_Fibonacci.tex:527`,
    `arXiv:2412.11319v2`), the paper states that in the $\gamma_1 = 0$, $|\alpha_2| = |\alpha_3|$
    subcase for $X^3 - a X - b$, period $4$ holds "exactly when $a = -2 c^2$ and $b = 4 c^3$ for
    some $c \in \mathbb{Z}$" and period $6$ holds "exactly when $a = -6 c^2$ and $b = 9 c^3$ for
    some $c \in \mathbb{Z}$".
  * *Counterexample*: For any depressed real cubic $X^3 - a X - b$ admitting a nonreal root $w$
    whose conjugate ratio $w / \bar{w}$ is a primitive $4$-th or $6$-th root of unity, necessarily
    $a > 0$ (`Papers.arxiv_2412_11319.cubic_pos_a_of_order_four_or_six_root_ratio`). Consequently,
    neither $a = -2 c^2, b = 4 c^3$ nor $a = -6 c^2, b = 9 c^3$ ($c \neq 0$) admits such roots
    (`Papers.arxiv_2412_11319.cubic_neg_param_no_order_four_or_six_roots`).
  * *Repair*: The exact parameterizations have positive linear coefficient $a$:
    $a = 2 c^2, b = 4 c^3$ (`Papers.arxiv_2412_11319.cubic_period_four_params`, factoring as
    $(X - 2 c)(X^2 + 2 c X + 2 c^2)$) and $a = 6 c^2, b = 9 c^3$
    (`Papers.arxiv_2412_11319.cubic_period_six_params`, factoring as
    $(X - 3 c)(X^2 + 3 c X + 3 c^2)$).
* **6(c) Nilpotent period-step matrix in the infinitely-many-zeros branch (lines 499–502, 537–600)**:
  * *Source text*: In the infinitely-many-zeros branch when the $2 \times 2$ period-step matrix $M$
    is nilpotent ($\det M = \operatorname{tr} M = 0$), $M^2 = 0$, so $f(n) = 0$ for all
    $n \ge t + 2 l$ (and the real ratio $f(n+1)/f(n)$ is undefined from $t + 2 l$ onward).
  * *Counterexample*: For $a = -2$, $b = 4$, $m = 0$, $l = 3$, and `nilpotentPeriodZeroSeq`
    ($u_n = 1$ for $n \equiv 2 \pmod 3$, $0$ otherwise; $t = 1$), `f` vanishes for $n \ge t + 2 l = 7$,
    while `projRatioSeq f` fails period $3$ from $t + 3 = 4$ and fails period $3 r$ from $t = 1$
    for every $r \in \{1, 2, 3, 4, 6\}$
    (`Papers.arxiv_2412_11319.counterexample_periodic_exists_zero_nilpotent`).
  * *Repair*: `Papers.arxiv_2412_11319.periodic_trichotomy` and
    `Papers.arxiv_2412_11319.periodic_exists_zero_trichotomy` explicitly include the degenerate
    nilpotent clause `∀ n ≥ t + 2 * l, f n = 0` alongside finite ratio sets and Kepler set bounds.

### 7. Index typo and boundary conditions in the higher-order theorem (Section 7, Theorem 7.5, lines 659–674)

* **7(a) Initial-value summation index (line 663)**:
  * *Source text*: Line 663 writes $f^{(r)}(r) = \sum_{j=0}^r a_j$, whereas the coefficients
    introduced on line 660 are $a_1, \ldots, a_r$.
  * *Repair*: `Papers.arxiv_2412_11319.higherOrderMetaFib` uses $\sum_{j=1}^r a_j$ (summed over
    `Fin r`).
* **7(b) Boundary conditions for the order-$r$ bound and `v2` $k$-automaticity (lines 666–673)**:
  * *Source text*: Theorem 7.5 (`Binary_meet_Fibonacci.tex:659-674`, `arXiv:2412.11319v2`) asserts
    that if the reset set
    $\{n \in \mathbb{N} \mid (u^{(r)}_n, \ldots, u^{(r)}_{n + r}) = (0, 1, \ldots, r - 1, 0)\}
    \cup \{0\}$ is infinite with gaps $\le c$, then
    $\#\mathcal{V}(f^{(r)}) \le 1 + (r^{c - r + 1} - 1)/(r - 1)$, and (added in `v2`, line 673) if
    $\mathbf{u}^{(r)}$ is additionally $k$-automatic, then $(f^{(r)}(n+1)/f^{(r)}(n))_{n \in
    \mathbb{N}}$ is also $k$-automatic.
  * *Counterexamples*:
    1. *Initial overlap at $c = r$ (all $r \ge 2$)*: If a reset starts at $m \in \{1, \ldots, r - 1\}$,
       it overlaps the initial values $f^{(r)}(0) = \dots = f^{(r)}(r - 1) = 1$,
       $f^{(r)}(r) = \sum_{j=1}^r a_j$. For $u^{(r)}_n = (n + r - 1) \bmod r$ (`shiftedModSeq r`)
       and $a = (1, \ldots, 1)$, all recurrence indices are nonnegative and the reset set has
       bounded gaps $\le r$, yet `#\mathcal{V}(f^{(r)}) = 3 > 1 + (r^1 - 1)/(r - 1) = 2`
       (`Papers.arxiv_2412_11319.counterexample_higherOrder_c_eq_r`).
    2. *Post-reset backward jump (for $r \ge 3$)*: Even with no resets in $\{1, \ldots, r - 1\}$,
       a post-reset shift $u^{(r)}_{m + r + t} > t$ ($1 \le t \le r - 2$) evaluates $f^{(r)}$ at
       indices strictly below $m$, breaking reset independence and allowing infinitely many ratios
       even for an automatic shift sequence. At $r = 3$, $a = (1, 1, 1)$, the ultimately periodic
       sequence `postResetJumpSeq` $= (0, 0, 0, 0, 0) \mathbin{+\!\!+} (0, 1, 2, 0, 2)^\omega$ has
       nonnegative recurrence indices, no resets in $\{1, 2\}$, and reset set $5\mathbb{N}$
       ($c = 5$), yet $\mathcal{V}(f^{(3)})$ is infinite
       (`Papers.arxiv_2412_11319.counterexample_higherOrder_postReset_jump`); moreover,
       `postResetJumpSeq` is $k$-automatic for every $k \ge 1$, while neither
       `higherOrderRatRatio 3 postResetJumpSeq` nor `projRatioSeq (higherOrderMetaFib 3 (fun _ ↦ 1)
       postResetJumpSeq)` is $k$-automatic for any $k \ge 1$
       (`Papers.arxiv_2412_11319.not_isAutomatic_higherOrderRatRatio_postResetJumpSeq`).
  * *Amended statements*: Under non-overlap on $\{1, \ldots, r - 1\}$ and the post-reset ramp
    condition $u^{(r)}_{m + r + t} \le t$ for $1 \le t \le r - 2$ (which is vacuous for $r = 2$),
    the exact bound $1 + (r^{c + 1 - r} - 1)/(r - 1)$ holds both in $\mathbb{Q}(a_1, \ldots, a_r)$
    and for every integer specialization
    (`Papers.arxiv_2412_11319.finite_and_ncard_higherOrderRatFuncRatioSet_le`,
    `Papers.arxiv_2412_11319.finite_and_ncard_higherOrderRatFuncRatioSet_le_of_ramp`,
    `Papers.arxiv_2412_11319.finite_and_ncard_seqRatioSet_higherOrderMetaFib_le`,
    `Papers.arxiv_2412_11319.finite_and_ncard_seqRatioSet_higherOrderMetaFib_le_of_ramp`).
    Under `HasBoundedGaps (higherOrderBarrierResetSet r u) c` (or `HasBoundedGaps
    (higherOrderResetSet r u) c` with the post-reset ramp condition) and $k$-automaticity of
    $\mathbf{u}^{(r)}$, both `higherOrderRatRatio r u` in $\mathbb{Q}(a_1, \ldots, a_r)$ and the
    specialized integer projective ratio sequence `projRatioSeq (higherOrderMetaFib r a u)` are
    $k$-automatic (`Papers.arxiv_2412_11319.isAutomatic_higherOrderRatRatio`,
    `Papers.arxiv_2412_11319.isAutomatic_higherOrderRatRatio_of_ramp`,
    `Papers.arxiv_2412_11319.isAutomatic_projRatioSeq_higherOrderMetaFib`,
    `Papers.arxiv_2412_11319.isAutomatic_projRatioSeq_higherOrderMetaFib_of_ramp`).

## Source & Attribution

- **Title**: *Binary sequences meet the Fibonacci sequence*
- **Author(s)**: Piotr Miska, Bartosz Sobolewski, Maciej Ulas
- **Copyright**: Copyright © 2025 Piotr Miska, Bartosz Sobolewski, Maciej Ulas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11319 (`arXiv:2412.11319v2`); DOI: https://doi.org/10.1016/j.aam.2025.102914
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2412_11319.lean`: Umbrella module re-exporting all 19 submodules.
- `Papers/arxiv_2412_11319/Defs.lean`: Meta-Fibonacci recurrences `metaFib`, `twoSeqMetaFib`, and
  `metaFibBaseSeq` (bridged to `LinearRecurrence.horadam`); universal polynomial and
  rational-function realizations in `ℚ[a, b]` and `ℚ(a, b)`; guarded ratio sets in `ℚ` and `ℝ`;
  projective ratios and accumulation sets in `OnePoint ℝ`; reset sets `resetSet` and
  `twoSeqResetSet`; `HasBoundedGaps`; and `(0, 0, 0) ↔ (0, 1, 1, 0)` block substitutions.
- `Papers/arxiv_2412_11319/ProuhetThueMorse.lean`: Section 3 and Section 5 Prouhet–Thue–Morse
  results (`ptmSeq`, `2`-automaticity, reset-gap set `{3, 5, 7, 9}`, auxiliary polynomials
  `d_{-1}, ..., d_6`, exact `7`-element ratio set, infinite fiber multiplicity, and Remark 3.3
  Diophantine zero loci of `d_2, d_3, d_4, d_5` and integer specializations).
- `Papers/arxiv_2412_11319/CurveParam.lean`: Explicit rational parametrization over `ℚ` of the
  zero-locus curves `C_i : d_i(a, b) = 0` via `b = t * a ^ 2` (Remark 3.3, line 259) and the
  elementary Diophantine classification `C_6(ℤ) = {(0, 0)}` (`eval_ptmAuxPoly_seven_eq_zero_iff`,
  line 256).
- `Papers/arxiv_2412_11319/FinitenessTwoSeq.lean`: Section 4 two-sequence finiteness bounds and
  universal `ℚ(a, b)` / fixed-integer `(a, b : ℤ)` automaticity transfer (`Theorem 4.1`).
- `Papers/arxiv_2412_11319/FinitenessAutomaticity.lean`: Section 4 single-sequence finiteness
  bounds, `c = 2` counterexample, automaticity transfer, converse automaticity (`Proposition 4.4`),
  and the `mod 4` counterexample/repair (`Example 4.5`).
- `Papers/arxiv_2412_11319/Transducer.lean`: Section 5 infinite `1`-uniform ratio transducer `𝒯`
  (`ratioUniformTransducer`) and finite shortest-path truncation `𝒯_c`
  (`truncatedRatioUniformTransducer`), instantiated via `Computability.UniformTransducer`, with
  exact agreement `𝒯_c(ũ) = h` under bounded reset gaps (`1 ∉ resetSet u`), constructive
  `k`-automaticity via finite state reachability (`2 ≤ k`), and the `c = 2` sharpness
  counterexample at `1 ∈ resetSet`.
- `Papers/arxiv_2412_11319/ZeroBlocks.lean`: Section 6 factorization along `(0, 1, 0^{d - 1})`
  blocks, infinitude of `𝒱(f)` from `(0, 1, 0^{d - 1})` blocks and pure zero blocks, the
  powers-of-two indicator example, and the `b = 0` counterexample.
- `Papers/arxiv_2412_11319/CubicCyclotomic.lean`: Cyclotomic integrality lemma
  `cubic_two_cos_int_of_rat_angle` for depressed cubics `x ^ 3 = a * x + b`.
- `Papers/arxiv_2412_11319/CubicPeriodParams.lean`: Exact cubic period-`4`/period-`6`
  parameterizations and sign obstructions for depressed cubics `X^3 - a X - b`.
- `Papers/arxiv_2412_11319/PeriodicDynamics.lean`: Shared preperiod index, Kepler set, projective
  accumulation-point calculus, irrational-rotation density on `AddCircle (2 * Real.pi)`, and the
  quadratic cyclotomic integrality lemma `quadratic_trace_sq_cases_of_rat_angle`.
- `Papers/arxiv_2412_11319/PeriodicAllOneReal.lean`: Tail third-order recurrence and non-negative
  discriminant (`D = 0`, `D > 0`) branches of the eventually-all-one case in Theorem 6.5.
- `Papers/arxiv_2412_11319/PeriodicAllOneComplex.lean`: Negative-discriminant (`D < 0`) complex
  conjugate root branch of the eventually-all-one case in Theorem 6.5.
- `Papers/arxiv_2412_11319/PeriodicAllOne.lean`: Unified eventually-all-one branch of Theorem 6.5
  (`periodic_all_one_trichotomy`) and the `b = 0` preperiod sharpness counterexample.
- `Papers/arxiv_2412_11319/PeriodicZeroMatrix.lean`: `2 × 2` integer linear forms and period-step
  transition matrices (`periodLinCoeff`, `periodPairMat`, `periodStepMat`), Cayley–Hamilton,
  elliptic power, and residue-class convergence helpers for the infinitely-many-zeros branch.
- `Papers/arxiv_2412_11319/PeriodicZeroInf.lean`: Infinitely-many-zeros branch of Theorem 6.5
  (`periodic_exists_zero_trichotomy`) and the nilpotent sharpness counterexample
  (`counterexample_periodic_exists_zero_nilpotent`).
- `Papers/arxiv_2412_11319/Periodic.lean`: Unified Theorem 6.5 trichotomy, Remark 6.6 Kepler-set
  corollary, Remark 6.7 (`010`-block periodicity and period-`6` converse counterexample), and
  attainment examples from the proof of Theorem 6.5.
- `Papers/arxiv_2412_11319/HigherOrderQuestions.lean`: Section 7 open questions (`Questions
  7.1–7.2`), asymptotic density on `ℤ²`, and the Cantor-set accumulation conjecture
  (`Conjecture 7.4`).
- `Papers/arxiv_2412_11319/HigherOrderBounds.lean`: Section 7 order-`r` meta-Fibonacci sequences
  (`higherOrderMetaFib`), universal rational-function realization in `ℚ(a_1, …, a_r)`, sharpness
  counterexamples (`shiftedModSeq`, `postResetJumpSeq`), and the amended cardinality bounds
  (`Theorem 7.5`).
- `Papers/arxiv_2412_11319/HigherOrder.lean`: Section 7 `k`-automaticity transfer and converse
  non-automaticity (`not_isAutomatic_higherOrderRatRatio_postResetJumpSeq`), plus the repaired
  `r = 3` witness (`higherOrderWitnessSeq`, `Theorem 7.5`).

## Source-to-Lean Correspondence

| Compiled Source Item (`Binary_meet_Fibonacci.tex`, `arXiv:2412.11319v2`) | Lean Declaration(s) in `Papers.arxiv_2412_11319` |
|:--- |:--- |
| Sec. 1–2, Eqs. `\eqref{binlin}`, `\eqref{fdefinition}`, `\eqref{h_relation}` (lines 67–119) | `metaFibBaseSeq`, `metaFib`, `metaFibRatRatio`, `metaFibRatRatio_of_eq_zero`, `metaFibRatRatio_of_eq_one` |
| Sec. 2, Reset set $\mathcal{R}(\mathbf{u})$ & block substitution (lines 121–137) | `resetSet`, `HasBoundedGaps`, `metaFibRatRatio_reset_zero`, `metaFibRatRatio_reset_one`, `insertBlock0110`, `deleteBlock0110`, `seqRatioSet_metaFib_insertBlock0110`, `ratFuncRatioSet_insertBlock0110`, `seqRatioSet_metaFib_deleteBlock0110`, `ratFuncRatioSet_deleteBlock0110` |
| Sec. 3, PTM sequence & auxiliary polynomials $d_{-1}, \ldots, d_6$ (lines 141–174) | `ptmSeq`, `coe_ptmSeq`, `isAutomatic_ptmSeq`, `ptmAuxPoly`, `ptmAuxPoly_eq_metaFibBaseSeq`, `ptmRatRatioVal`, `injective_ptmRatRatioVal` |
| Sec. 3, Theorem 3.1 `\label{PTMcase}` (lines 176–216) | `isAutomatic_metaFibRatRatio_ptmSeq`, `ratFuncRatioSet_ptmSeq`, `ratFuncRatioSet_ptmSeq_eq`, `ncard_ratFuncRatioSet_ptmSeq`, `finite_seqRatioSet_metaFib_ptmSeq`, `infinite_metaFibRatRatio_ptmSeq_eq`, `infinite_ptmSeq_metaFibRat_eq_mul` |
| Sec. 3, Remark 3.3 (lines 232–260) | `eval_ptmAuxPoly_{three,four,five,six,seven}_eq_zero_iff`, `metaFib_neg_two_four_ptmSeq_eq_zero`, `metaFib_two_neg_two_ptmSeq_eq_zero`, `finite_range_metaFib_two_neg_two_ptmSeq`, `infinite_zero_metaFib_one_neg_one_ptmSeq`, `infinite_ne_zero_metaFib_one_neg_one_ptmSeq`, `infinite_one_metaFib_one_neg_one_ptmSeq`, `infinite_neg_one_metaFib_one_neg_one_ptmSeq`, `isAutomatic_metaFib_one_neg_one_ptmSeq`, `range_metaFib_one_neg_one_ptmSeq`, `infinite_zero_metaFib_neg_ptmSeq`, `infinite_range_metaFib_neg_ptmSeq`, `curveParamPoly`, `metaFibBaseSeq_mul_sq`, `curveParamMap`, `curveParamMap_bijOn_and_invOn`, `ptmAuxPoly_curveParamMap_bijOn` |
| Sec. 4, Theorem 4.1 `\label{main}` (lines 265–307) | `twoSeqMetaFib`, `twoSeqResetSet`, `finite_and_ncard_twoSeqRatFuncRatioSet_le`, `finite_and_ncard_seqRatioSet_twoSeqMetaFib_le`, `isAutomatic_twoSeqMetaFibRatRatio`, `isAutomatic_projRatioSeq_twoSeqMetaFib` |
| Sec. 4, Proposition 4.2 `\label{main2}` (lines 311–316) | `counterexample_main2_c_eq_two`, `finite_and_ncard_ratFuncRatioSet_le_of_one_notMem`, `finite_and_ncard_seqRatioSet_metaFib_le_of_one_notMem`, `finite_and_ncard_ratFuncRatioSet_le_of_three_le`, `finite_and_ncard_seqRatioSet_metaFib_le_of_three_le`, `finite_and_ncard_ratFuncRatioSet_le_three_of_two`, `finite_and_ncard_seqRatioSet_metaFib_le_three_of_two`, `isAutomatic_metaFibRatRatio`, `isAutomatic_projRatioSeq_metaFib` |
| Sec. 4, Proposition 4.4 `\label{u_automatic}` (lines 335–344) | `isAutomatic_of_isAutomatic_metaFibRatRatio` |
| Sec. 4, Example 4.5 (lines 348–366) | `modFourExampleU`, `modFourExampleV`, `twoSeqMetaFibRatRatio_modFourExample_eq`, `isAutomatic_twoSeqMetaFibRatRatio_modFourExample`, `isAutomatic_modFourExampleU_squareIndicator`, `not_isAutomatic_squareIndicator`, `not_isAutomatic_modFourExampleU_shiftedSquareSeq` |
| Sec. 5, Transducers $\mathcal{T}$, $\mathcal{T}_c$ & PTM gaps (lines 369–409) | `ratioUniformTransducer`, `truncatedRatioUniformTransducer`, `ratioTransducerState_shift_three`, `ratioTransducerRun_shift_three`, `ratioTransducerStep_zero_one_zero`, `truncatedRatioTransducerState_shift_three_eq`, `truncatedRatioTransducerRun_shift_three_eq`, `isAutomatic_truncatedRatioTransducerRun`, `isAutomatic_metaFibRatRatio_of_transducer`, `counterexample_truncatedRatioTransducerRun_one_mem`, `finite_ratioTransducerDist_le`, `ncard_ratioTransducerDist_le`, `hasBoundedGaps_resetSet_ptmSeq`, `resetSet_ptmSeq_gaps` |
| Sec. 6, Proposition 6.1 `\label{01000}` (lines 425–435) | `metaFib_add_eq_mul_metaFibBaseSeq`, `metaFib_div_eq_metaFibBaseSeq_div`, `projRatioSeq_metaFib_add_eq`, `metaFibRatRatio_add_eq` |
| Sec. 6, Theorem 6.2 `\label{main3}` (lines 437–460) | `seqRatioSet_metaFibBaseSeq_subset`, `realSeqRatioSet_metaFibBaseSeq_subset`, `infinite_seqRatioSet_metaFibBaseSeq`, `infinite_seqRatioSet_metaFib_of_zero_one_zero_blocks`, `counterexample_main3_b_eq_zero` |
| Sec. 6, Example 6.3 `\label{counterex}` (lines 462–468) | `powTwoIndicator`, `powTwoIndicator_nseq_block`, `metaFibRatRatio_powTwoIndicator`, `metaFib_powTwoIndicator_div_eq`, `projRatioSeq_metaFib_powTwoIndicator_eq` |
| Sec. 6, Theorem 6.4 `\label{000}` (lines 473–488) | `infinite_seqRatioSet_metaFib_of_zero_blocks` |
| Sec. 6, Theorem 6.5 `\label{period}` (lines 495–600) | `periodic_trichotomy`, `periodic_all_one_trichotomy`, `periodic_exists_zero_trichotomy`, `counterexample_period_preperiod_b_eq_zero`, `nilpotentPeriodZeroSeq`, `counterexample_periodic_exists_zero_nilpotent`, `cubic_period_four_params`, `cubic_period_six_params`, `cubic_pos_a_of_order_four_or_six_root_ratio`, `cubic_neg_param_no_order_four_or_six_roots`, `metaFib_zeroSeq_period_{two,three,four,six}`, `metaFib_zeroSeq_minimal_period_witnesses`, `periodic01111Seq`, `periodStepMat_zero_one_periodic01111Seq` |
| Sec. 6, Remark 6.6 (lines 602–604) | `keplerSet`, `keplerSet_of_eventually_periodic` |
| Sec. 6, Remark 6.7 `\label{rem_periodic_010}` (lines 606–609) | `hasBoundedGaps_resetSet_of_periodic_contains_010`, `metaFibRatRatio_periodic_of_contains_010`, `metaFibRatRatio_periodic_of_contains_010_of_ge_two`, `projRatioSeq_periodic_of_contains_010`, `projRatioSeq_periodic_of_contains_010_of_ge_two`, `periodic011Seq`, `resetSet_periodic011Seq`, `not_hasBoundedGaps_resetSet_periodic011Seq`, `metaFib_periodic011Seq_add_six`, `metaFib_periodic011Seq_ne_zero_iff`, `projRatioSeq_periodic011Seq_add_six` |
| Sec. 7, Questions 7.1–7.2 & Conjecture 7.4 (lines 621–652) | `MetaFibBoundedGapsQuestion`, `MetaFibFiniteRatioQuestionFor`, `MetaFibFiniteRatioDensityQuestion`, `MetaFibCantorAccumulationConjecture`, `infinite_accPtSetOnePoint_of_metaFibCantorAccumulationConjecture` |
| Sec. 7, Theorem 7.5 `\label{higher_order}` (lines 659–674) | `higherOrderMetaFib`, `counterexample_higherOrder_c_eq_r`, `counterexample_higherOrder_postReset_jump`, `not_isAutomatic_higherOrderRatRatio_postResetJumpSeq`, `finite_and_ncard_higherOrderRatFuncRatioSet_le`, `finite_and_ncard_higherOrderRatFuncRatioSet_le_of_ramp`, `finite_and_ncard_seqRatioSet_higherOrderMetaFib_le`, `finite_and_ncard_seqRatioSet_higherOrderMetaFib_le_of_ramp`, `isAutomatic_higherOrderRatRatio`, `isAutomatic_higherOrderRatRatio_of_ramp`, `isAutomatic_projRatioSeq_higherOrderMetaFib`, `isAutomatic_projRatioSeq_higherOrderMetaFib_of_ramp`, `higherOrderWitnessSeq`, `higherOrder_repaired_witness_r3` |

## Formalization Context

- **Axioms**: Every declaration compiles cleanly under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- **Source discrepancies**: Compiled discrepancies discovered during formalization (such as the
  `c = 2` boundary of Proposition 4.2 and Section 5, the `squareIndicator` congruence in Example
  4.5, the missing `b ≠ 0` hypothesis in Theorem 6.2 and `v2` index offset in Example 6.3, the
  `b = 0` preperiod, cubic signs, and nilpotent subcase in Theorem 6.5, the exceptional intersection
  points on `C_1` in Remark 3.3, and the boundary conditions of Theorem 7.5) are documented with
  formal counterexamples and adjusted formulations in `## Formalization Notes`.
- **Informal and experimental remarks**: Remark 3.2 (lines 228–230, heuristic Rudin–Shapiro DFAO
  size), Remark 4.3 (lines 318–321, non-base-$k$ numeration systems), the length-$21$ initial-segment
  search observation before Proposition 4.4 (lines 331–332), the `Walnut` script syntax walkthrough
  (lines 387–407), and Example 7.3 / Figure 3 (lines 636–645, empirical plot of $f(n+1)/f(n)$)
  are informal or experimental observations rather than base-$k$ theorems; Questions 7.1–7.2 and
  Conjecture 7.4 are formalized as `Prop` definitions.
