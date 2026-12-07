# Metered Parking Functions (`arXiv:2406.12941v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Spencer Daugherty,
Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking Functions*, `arXiv:2406.12941v1`
(`main.tex`). Throughout the source paper, $\mathbb{N} = \{1, 2, 3,
\dots\}$ and $[n] = \{1, \dots, n\}$. Each item below cites the compiled source location in
`arXiv:2406.12941v1`, explains the discrepancy under the paper's standing assumptions, and lists the
corresponding Lean 4 counterexample and amended theorem(s).

---

### 1. Corollary 2.11 (after Proposition 2.10, `main.tex` lines 1039–1041)

- **Compiled source (`arXiv:2406.12941v1`, `main.tex` lines 1039–1041)**:
  States that for any $n, m, t \in \mathbb{N}$, $\mathrm{mpf}_{m,n}(t) \ge (n - t)^m$.
- **Note**:
  The sentence immediately preceding the corollary observes that every preference list in
  $[n - t]^m$ is a $t$-metered $(m, n)$-parking function. When $t \le n$, $\lvert [n - t]^m \rvert =
  (n - t)^m$; however, when $t > n$ and $m$ is even, $[n - t]$ is empty while the integer power
  $(n - t)^m$ is strictly positive and can exceed $\mathrm{mpf}_{m,n}(t)$. At $(m, n, t) =
  (2, 2, 4)$ (with $m, n, t \ge 1$ and $m \le n$), Corollary 2.12 gives $\mathrm{mpf}_{2,2}(4) =
  2^2 - 1 = 3$, whereas $(2 - 4)^2 = 4 > 3$.
- **Counterexample (`Papers/arxiv_2406_12941/ExtremeLuck.lean`)**:
  `Papers.arxiv_2406_12941.mpfCount_two_two_four_lt_int_sub_pow` proves
  `(mpfCount 2 2 4 : ℤ) < ((2 : ℤ) - 4) ^ 2`.
- **Amended statements (`Papers/arxiv_2406_12941/ExtremeLuck.lean`)**:
  `Papers.arxiv_2406_12941.int_sub_pow_le_mpfCount` proves `((n : ℤ) - t) ^ m ≤ (mpfCount m n t : ℤ)`
  under `t ≤ n`, and `Papers.arxiv_2406_12941.sub_pow_le_mpfCount` proves the unconditional
  natural-number bound `(n - t) ^ m ≤ mpfCount m n t` (interpreting $n - t$ as $\max(n - t, 0)$).

---

### 2. Lemma 3.6 (`main.tex` lines 1089–1092)

- **Compiled source (`arXiv:2406.12941v1`, `main.tex` lines 1089–1092)**:
  States that for $0 < m \le n$ and any preference list $\alpha = (a_1, \dots, a_m) \in [n]^m$ under
  the $t = 1$ metered parking scheme, car $i$ with preference $a_i$ is displaced by one if and only
  if $a_i$ is not the first entry of a lace in $\mathrm{lace}(\alpha)$.
- **Note**:
  Lemma 3.6 quantifies over arbitrary $\alpha \in [n]^m$ (and is used immediately in Theorem 3.7 to
  characterize which $\alpha \in [n]^m$ belong to $\mathrm{MPF}_{m,n}(1)$). When a non-initial entry
  of a lace equals the final spot $a_i = n$, car $i - 1$ occupies spot $n$ and spot $n + 1$ does not
  exist on an $n$-spot street, so car $i$ fails to park ($\mathcal{O}_n^1(\alpha)_i = \mathsf{X}$)
  rather than parking at spot $a_i + 1$ with displacement $1$. At $m = n = 2$ ($0 < m \le n$) and
  $\alpha = (2, 2) \in [2]^2$, $\mathrm{lace}(2, 2) = ((2, 2))$ has $a_2 = 2$ non-initial, while
  $\mathcal{O}_2^1(2, 2) = (2, \mathsf{X})$. Unconditionally for all $\alpha \in [n]^m$ and $i \in
  [m]$, car $i$ is lucky ($\mathcal{O}_n^1(\alpha)_i = a_i$) if and only if $a_i$ is the first entry
  of a lace in $\mathrm{lace}(\alpha)$, and car $i$ parks with displacement $1$ if and only if
  $a_i < n$ and $a_i$ is not the first entry of a lace (equivalently, assuming car $i$ parks or
  assuming $\alpha \in \mathrm{MPF}_{m,n}(1)$).
- **Counterexample (`Papers/arxiv_2406_12941/Lace.lean`)**:
  `Papers.arxiv_2406_12941.not_isLaceStart_and_meteredOutcome_eq_none_two_two` proves on
  `α = ![1, 1] : Fin 2 → Fin 2` ($0 < 2 \le 2$) that car index `1` does not start a lace while
  `meteredOutcome 1 (![1, 1]) 1 = none`.
- **Amended statements (`Papers/arxiv_2406_12941/Lace.lean`)**:
  `Papers.arxiv_2406_12941.isLuckyCar_one_iff_isLaceStart`,
  `Papers.arxiv_2406_12941.carDisplacement_one_eq_one_iff`,
  `Papers.arxiv_2406_12941.carDisplacement_one_eq_one_iff_not_isLaceStart` (assuming car `i`
  parks), `Papers.arxiv_2406_12941.carDisplacement_one_eq_one_iff_not_isLaceStart_of_lt` (assuming
  `(α i).1 + 1 < n`), and
  `Papers.arxiv_2406_12941.carDisplacement_one_eq_one_iff_not_isLaceStart_of_isMetered` (assuming
  `IsMeteredParkingFunction 1 α`).

---

### 3. Corollary 4.8 (`main.tex` lines 1409–1411)

- **Compiled source (`arXiv:2406.12941v1`, `main.tex` lines 1409–1411)**:
  States that for $m \le n$, the number of $\alpha \in \mathrm{PF}_{m,n}$ with $a_1 = j > n - m + 1$
  is $\sum_{i=j}^n \binom{m-1}{n-i}(n - m - 1) i^{i+m-n-2}(n - i + 1)^{n-i-1}$, and for $a_1 = j \le
  n - m + 1$ is $m^{m-2} + \sum_{i=n-m+2}^n \binom{m-1}{n-i}(n - m - 1) i^{i+m-n-2}
  (n - i + 1)^{n-i-1}$.
- **Note**:
  The proof sums $\lvert Sh_m(i - 1, n - i) \rvert$ from Lemma 4.7 (line 1390), where the factor is
  $(n - m + 1)$ rather than $(n - m - 1)$. With $(n - m - 1)$, at
  $(m, n, j) = (3, 4, 3)$ ($j = 3 > 2$, illustrated in Example 4.9 on lines 1417–1423) there are
  $12$ parking functions in $\mathrm{PF}_{3,4}$ starting with $3$ while the displayed sum vanishes,
  and at $(m, n, j) = (2, 2, 1)$ ($j = 1 \le 1$) there are $2$ parking functions in
  $\mathrm{PF}_{2,2}$ starting with $1$ while the second displayed formula evaluates to
  $2^0 + (-1) = 0$. Replacing $(n - m - 1)$ by $(n - m + 1)$ gives the exact count in both regimes.
- **Counterexamples (`Papers/arxiv_2406_12941/FirstEntryEnum.lean`)**:
  `Papers.arxiv_2406_12941.card_rectParkingFunctions_start_three_four_ne_misprinted` and
  `Papers.arxiv_2406_12941.card_rectParkingFunctions_start_two_two_ne_misprinted`.
- **Amended statements (`Papers/arxiv_2406_12941/FirstEntryEnum.lean`)**:
  `Papers.arxiv_2406_12941.card_rectParkingFunctions_filter_first_rat_of_lt` and
  `Papers.arxiv_2406_12941.card_rectParkingFunctions_filter_first_rat_of_le`.

---

### 4. Corollary 5.3 (`main.tex` lines 887–889 and 1654–1661)

- **Compiled source (`arXiv:2406.12941v1`, `main.tex` lines 887–889 and 1654–1661)**:
  For $\pi = \pi_1 \cdots \pi_n \in \mathfrak{S}_n$, defines $L_i(\pi)$ as the largest $j$ with
  $1 \le j \le i$ such that $\pi_i \ge \pi_N$ for $N \in \{i - j, i - j + 1, \dots, i - 1, i\}$, and
  states that for $k > 0$,
  $$\mathrm{mpf}_{n+k,n}(n - 1) = \sum_{\pi \in \mathfrak{S}_n} \left(\prod_{i=1}^n L_i(\pi)
  \prod_{j=1}^k \pi_{j \bmod n}\right).$$
- **Note**:
  Two indexing conventions differ between the stated definition of $L_i(\pi)$ and the cited outcome
  enumeration of Spiro (2019, Theorem 3) and Christensen et al. (2020, Proposition 3.1):
  1. *Window endpoint*: The set $\{i - j, \dots, i\}$ contains $j + 1$ indices (referencing
     undefined $\pi_0$ when $j = i$, and admitting no valid $1 \le j \le 3$ at $i = 3$ for $\pi =
     132$ in Example 5.3 on line 1669 since $\pi_3 = 2 < \pi_2 = 3$). The intended $j$-element
     contiguous window ending at $i$ is $\{i - j + 1, \dots, i\}$.
  2. *Outcome permutation vs. inverse*: In Spiro (2019) and Christensen et al. (2020), a classical
     parking outcome is indexed by spots ($\sigma_s =$ car parked in spot $s$), whereas Definition
     2.6 and Theorem 5.2 index outcomes by cars
     ($\pi_i =$ spot where car $i$ parks, so $\sigma = \pi^{-1}$), which is the convention used in
     the tail product $\prod_{j=1}^k \pi_{j \bmod n}$. For $n \le 3$ (including Example 5.3), every
     permutation in $\mathfrak{S}_3$ satisfies $\prod_{i=1}^3 L_i(\pi) = \prod_{s=1}^3
     L_s(\pi^{-1})$. At $n = 4$, however, $\pi = (1, 3, 4, 2) \in \mathfrak{S}_4$ admits $4$
     classical parking functions with outcome $\pi$ ($\prod_{s=1}^4 L_s(\pi^{-1}) = 4$) while
     $\prod_{i=1}^4 L_i(\pi) = 6$; summing over $\mathfrak{S}_4$ gives $256$ at $k = 1$ and $543$ at
     $k = 2$, whereas $\mathrm{mpf}_{5,4}(3) = 257$ and $\mathrm{mpf}_{6,4}(3) = 540$ (matching
     Table 3 on lines 1642–1644). Evaluating the left-run span on $\pi^{-1}$ restores exact equality
     for all $n \ge 1$ and $k > 0$.
- **Counterexamples (`Papers/arxiv_2406_12941/PeriodicMetered.lean` and
  `PaperLib/Combinatorics/ParkingFunction/OutcomeFiber.lean`)**:
  `Papers.arxiv_2406_12941.no_valid_j_off_by_one_window_perm132`,
  `Combinatorics.prod_spiroSpan_symm_ne_prod_spiroSpan_spiroCyclePerm4`,
  `Papers.arxiv_2406_12941.mpfCount_five_four_three_ne_uninverted_spiro_sum` ($257 \neq 256$), and
  `Papers.arxiv_2406_12941.mpfCount_six_four_three_ne_uninverted_spiro_sum` ($540 \neq 543$).
- **Amended statements (`Papers/arxiv_2406_12941/PeriodicMetered.lean`)**:
  `Papers.arxiv_2406_12941.mpfCount_add_sub_one_eq_sum_perm` and
  `Papers.arxiv_2406_12941.mpfCount_add_sub_one_eq_sum_perm_symm`.

---

### 5. Proposition 6.4 (`main.tex` lines 1705–1712)

- **Compiled source (`arXiv:2406.12941v1`, `main.tex` lines 1705–1712)**:
  For $m, n \ge 2$ and $t \leq m - 1$, states
  $$\lvert\{\alpha \in \mathrm{MPF}_{m,n}(t) : \mathrm{lucky}(\alpha) = 1\}\rvert =
    (t - 1)!(n - m + 1) t^{m - t}$$
  and
  $$\lvert\{\alpha \in \mathrm{MPF}_{m,n}(t) : \mathrm{lucky}(\alpha) = m\}\rvert =
    \frac{n!}{(n - t)!}(n - t)^{m - t}.$$
- **Note**:
  The proposition omits the standing positive-meter assumption $t \ge 1$ from Definition 1.1
  (needed in the first formula since at $t = 0$ every car is lucky so the
  set has cardinality $0$ while $0^m$ at $t = 0$ vanishes only for $m \ge 1$ and $(t - 1)!$ is
  outside the factorial domain), and does not assume $m \le n + 1$ (in the first formula) or
  $t \le n$ (in the second formula). When $m > n + 1$, no $t$-metered $(m, n)$-parking function has
  $\mathrm{lucky}(\alpha) = 1$ (because $m - 1$ unlucky cars after car $1$ force the rightmost
  parked spot to be at least $a_1 + m - 1 > n$); for instance, at $(m, n, t) = (4, 2, 1)$ ($m, n
  \ge 2$ and $1 \le t \le m - 1$), the set is empty of cardinality $0$ while
  $(t - 1)!(n - m + 1) t^{m - t} = -1$ in $\mathbb{Z}$. Likewise, when $n < t \le m - 1$ (e.g.
  $m = 4, n = 2, t = 3$), $(n - t)!$ is outside the factorial domain while the falling-factorial
  count $n^{\underline{t}} \max(n - t, 0)^{m - t}$ equals $0$.
- **Counterexample (`Papers/arxiv_2406_12941/ExtremeLuck.lean`)**:
  `Papers.arxiv_2406_12941.luckyCount_eq_one_counterexample_m4_n2_t1` proves at $(m, n, t) =
  (4, 2, 1)$ that the cardinality is $0 \neq -1$.
- **Amended statements (`Papers/arxiv_2406_12941/ExtremeLuck.lean`)**:
  `Papers.arxiv_2406_12941.card_meteredParkingFunctions_luckyCount_eq_one_int` (under $1 \le t$
  and $m \le n + 1$), `Papers.arxiv_2406_12941.card_meteredParkingFunctions_luckyCount_eq_one`
  (under $1 \le t$ in $\mathbb{N}$ with $\max(n + 1 - m, 0)$),
  `Papers.arxiv_2406_12941.card_meteredParkingFunctions_luckyCount_eq_self_div` (under $t \le n$),
  and `Papers.arxiv_2406_12941.card_meteredParkingFunctions_luckyCount_eq_self` (falling-factorial
  form `n.descFactorial t * (n - t) ^ (m - t)`).

## Source & Attribution

- **Title**: *Metered Parking Functions*
- **Author(s)**: Spencer Daugherty, Pamela E. Harris, Ian Klein, Matt McClinton
- **Copyright**: Copyright © 2024 Spencer Daugherty, Pamela E. Harris, Ian Klein, Matt McClinton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12941 (`arXiv:2406.12941v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Foundations

This directory formalizes Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking Functions*, `arXiv:2406.12941v1` (submitted 17 June 2024).

- **Axiom footprint**: Every theorem, proposition, lemma, corollary, claim, and worked example of `arXiv:2406.12941v1` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.
- **Open conjecture & future-work questions**: Conjecture 2.9 (monotonicity of $\mathrm{mpf}_{m,n}(t)$ as $t$ increases) is formalized as a `Prop` predicate (`Papers.arxiv_2406_12941.MeteredParkingMonotoneConjecture`) accompanied by unconditionally proved boundary cases ($t_1 = 0$ and $t_2 \ge m - 1$). In Section 6, Proposition 6.4 is proved in `ExtremeLuck.lean`, while the remaining numbered problems in Section 6 are open research questions rather than theorem statements.
- **Indexing convention**: Preference tuples in $[n]^m$ are represented zero-indexed on canonical finite carriers `Fin m → Fin n`, where entry `α i : Fin n` represents preferred spot `(α i).1 + 1 ∈ {1, …, n}`.
- **Statement discrepancies**: Five boundary/indexing discrepancies in `arXiv:2406.12941v1` are documented in `## Formalization Notes`, each paired with a Lean counterexample and sharp amended theorem(s).

---

## Module Overview & Source Mapping

### Reusable Classical & Rectangular Parking Prerequisites (`PaperLib/`)

- `PaperLib/Combinatorics/ParkingFunction/Rectangular.lean`: Rectangular `(m, n)`-parking functions (`Combinatorics.IsRectParkingFunction`, `Combinatorics.rectParkingFunctions`), equivalence with classical parking functions when $m = n$, permutation invariance, and Pollak's circular enumeration $(n - m + 1)(n + 1)^{m - 1}$.
- `PaperLib/Combinatorics/ParkingFunction/SequentialOutcome.lean`: Classical linear-probing sequential outcomes (`Combinatorics.firstAvailableSpot`, `Combinatorics.classicalOutcome`, `Combinatorics.parkingOutcomePerm`) and equivalence between sequential parking success and Hall/rearrangement conditions.
- `PaperLib/Combinatorics/ParkingFunction/OutcomeFiber.lean`: Spiro's contiguous left-run span `Combinatorics.spiroSpan` and exact outcome-fiber cardinality $\prod_{s} L_s(\pi^{-1})$ (`Combinatorics.card_parkingFunctions_outcome_eq`).

### Paper Modules (`Papers/arxiv_2406_12941/`, inside `namespace Papers.arxiv_2406_12941`)

| Paper Section / Result | Module | Key Declarations |
|:--- |:--- |:--- |
| **Sec. 1 & Sec. 2**: Sequential $t$-metered outcomes, $\mathrm{MPF}_{m,n}(t)$, $\mathrm{mpf}_{m,n}(t)$, introductory examples (Definition 1.1, Definition 2.6, Figure 1) | `Defs.lean` | `meteredOccupiedBefore`, `meteredOutcome`, `IsMeteredParkingFunction`, `meteredParkingFunctions`, `mpfCount`, `mpfCount_zero_left`, `mpfCount_one_left`, `introExample57` |
| **Sec. 1 & Sec. 2**: Necessary window bound (Proposition 2.1), empty regime (Proposition 2.3), unmetered collapse, $0$-meter count, permutation/cyclic non-invariance, non-nesting across meters, classical-to-metered dominance (Proposition 2.8), monotonicity conjecture (Conjecture 2.9) | `Basic.lean` | `metered_window_le_card_of_isMeteredParkingFunction`, `window_ineq_not_sufficient_witness`, `mpfCount_eq_zero_of_lt_of_le`, `meteredParkingFunctions_eq_rectParkingFunctions`, `mpfCount_zero_right`, `meteredOutcome_le_classicalOutcome`, `isMeteredParkingFunction_of_isRectParkingFunction`, `MeteredParkingMonotoneConjecture` |
| **Sec. 2 & Sec. 6**: Lucky cars, displacement bound (Proposition 2.10), $(n - t)^m$ lower bound (Corollary 2.11), $(2, n)$ count (Corollary 2.12), extreme-luck counts $\mathrm{lucky}(\alpha) \in \{1, m\}$ (Proposition 6.4) | `ExtremeLuck.lean` | `IsLuckyCar`, `luckyCount`, `carDisplacement`, `carDisplacement_le`, `sub_pow_le_mpfCount`, `int_sub_pow_le_mpfCount`, `mpfCount_two_left`, `card_meteredParkingFunctions_luckyCount_eq_one`, `card_meteredParkingFunctions_luckyCount_eq_one_int`, `card_meteredParkingFunctions_luckyCount_eq_self`, `card_meteredParkingFunctions_luckyCount_eq_self_div` |
| **Sec. 3**: Laces, maximal left-to-right lace decomposition, $t = 1$ lucky/displacement characterization (Lemma 3.6), lace characterizations of $\mathrm{MPF}_{m,n}(1)$ (Theorem 3.7) and $\mathrm{MPF}_{m,2}(1)$ (Corollary 3.8) | `Lace.lean` | `IsLace`, `laceDecomp`, `IsLaceStart`, `isLuckyCar_one_iff_isLaceStart`, `carDisplacement_one_eq_one_iff`, `isMeteredParkingFunction_one_iff_laceStart`, `isMeteredParkingFunction_one_two_iff_singleton_laces`, `mpfCount_three_three_one` |
| **Sec. 1 & Sec. 3.1**: Last-spot equidistribution (Lemma 3.9, Lemma 3.10), $t = 1$ recurrence (Lemma 3.10), Lucas/Chebyshev/continued-fraction identifications and binomial sum (Corollary 3.11), Binet formula, $(m, 2)$ and $(3, n)$ counts (Proposition 3.13, Proposition 3.14) | `OneMetered.lean` | `card_meteredParkingFunctions_one_last_spot`, `mpfCount_succ_one_int`, `mpfCount_succ_one`, `mpfCount_one_eq_lucasU`, `mpfCount_one_eq_chebyshev_U`, `oneMeteredContFract_eq_div`, `mpfCount_same_one_eq_sum_choose`, `mpfCount_one_binet`, `mpfCount_two_right_of_two_lt`, `mpfCount_three_left` |
| **Sec. 4**: Disjoint-alphabet word shuffles and $(m, n)$-parking function shuffles $Sh_m(k - 1, n - k)$ | `ParkingShuffle.lean` | `belowSubseq`, `aboveSubseq`, `belowTuple`, `aboveTuple`, `IsParkingShuffle`, `parkingShuffles`, `mem_parkingShuffles_iff_subseq` |
| **Sec. 4**: Valid prepended first entries $A^n_w$ and shuffle equivalence (Theorem 4.6, including Claims 1–4) | `ValidFirstEntries.lean` | `prependFirst`, `validFirstEntries`, `existsUnique_validFirstEntries_eq_Iic`, `validFirstEntries_eq_Iic_iff_mem_parkingShuffles`, `mem_parkingShuffles_iff_classicalOutcome`, `isRectParkingFunction_prependFirst_of_mem_parkingShuffles`, `not_isRectParkingFunction_prependFirst_succ_of_mem_parkingShuffles`, `exists_subseq_isRectParkingFunction_of_isRectParkingFunction`, `exists_aboveSubseq_parkingFunctions_of_prependFirst` |
| **Sec. 4**: Shuffle cardinality (Lemma 4.7), prescribed first-entry counts (Corollary 4.8), and shuffle examples | `FirstEntryEnum.lean` | `card_parkingShuffles`, `card_parkingShuffles_rat`, `card_rectParkingFunctions_filter_first_eq_sum`, `card_rectParkingFunctions_filter_first_rat_of_lt`, `card_rectParkingFunctions_filter_first_rat_of_le`, `exampleShuffle78` |
| **Sec. 4**: Shuffle characterization of $(m - 2)$-metered $(m, n)$-parking functions (Theorem 4.10) and $(6, 7)$ outcome comparison | `SubTwoChar.lean` | `example67`, `initCars`, `midCars`, `isMeteredParkingFunction_sub_two_iff_of_parkingShuffles`, `isMeteredParkingFunction_sub_two_iff` |
| **Sec. 1 & Sec. 4**: Middle-subword fiber cardinality, closed-form enumeration of $\mathrm{mpf}_{m,n}(m - 2)$, $(m, m - 1)$ first-entry sum specialization, and $(8, 8, 6)$ / $(4, 3, 2)$ examples | `SubTwoEnum.lean` | `card_meteredParkingFunctions_sub_two_filter_midCars`, `exampleMid68`, `mpfCount_sub_two_rat`, `mpfCount_sub_two`, `mpfCount_sub_one_sub_two_eq_sum_first`, `mpfCount_sub_one_sub_two_rat`, `mpfCount_sub_one_sub_two` |
| **Sec. 1 & Sec. 5**: Periodic outcome law and characterization of $(n - 1)$-metered $(n + k, n)$-parking functions (Theorem 5.2), Spiro outcome-fiber enumeration (Corollary 5.3), diagonal specializations, and $(11, 4, 3)$ / $(5, 3, 2)$ examples | `PeriodicMetered.lean` | `meteredOutcome_sub_one_periodic`, `isMeteredParkingFunction_add_sub_one_iff`, `mpfCount_add_sub_one_eq_sum_perm`, `mpfCount_add_sub_one_eq_sum_perm_symm`, `mpfCount_five_three_two`, `mpfCount_sub_one_sub_one`, `mpfCount_succ_sub_one_eq_sum_first` |

The root umbrella module [`Papers/arxiv_2406_12941.lean`](Papers/arxiv_2406_12941/) re-exports all eleven modules above.
