# Distribution of a Unified $(k_1, k_2, \ldots, k_m)$-run (`arXiv:2410.00571v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of all sections, definitions, lemmas,
theorems, corollaries, limit transitions, waiting-time distributions, recurrence relations, and the
DNA frequent-pattern application of `arXiv:2410.00571v1`.

## Formalization Notes

The notes below record compiled-source statement discrepancies encountered while formalizing
Savita Chaturvedi and Amit N. Kumar, *"Distribution of a Unified $(k_1,k_2,\ldots,k_m)$-run"*,
`arXiv:2410.00571v1` (2024-10-01, compiled file `DOAUKR.tex`). Each item cites the exact compiled
location in `arXiv:2410.00571v1`, explains the mathematical discrepancy under the paper's standing
assumptions ($m \ge 2$, $1 \le \ell_i \le k_i$, $p_i \ge 0$, $\sum_{i=1}^m p_i = 1$), and points to
both the compiling Lean counterexample on genuine multi-state carriers and the sharp repaired
statement proved in `Papers/arxiv-2410.00571/`.

---

### 1. Section 1 (`DOAUKR.tex` lines 90 and 108–113): Polynomial Block-Product Indicator Display

- **Compiled location**: Section 1, unnumbered displays for $\mathbb{I}_i$
  (`DOAUKR.tex` line 90) and $\mathbb{I}_{i; r_1, \ldots, r_m}$, $\mathbb{I}_i^*$,
  $X_{m; \ell_1:k_1, \ldots, \ell_m:k_m}^{(n)}$ (`DOAUKR.tex` lines 108–113) in
  `arXiv:2410.00571v1`.
- **Mathematical note**: For trials $\xi_j \in \{1, 2, \ldots, m\}$ with $m \ge 2$, the displayed
  factor $(q + 1 - \xi_j)$ for the $q$-th block equals $1$ when $\xi_j = q$ and $0$ when
  $\xi_j = q + 1$, but evaluates to an integer $\ge 2$ whenever $\xi_j < q$ (for example, at
  $q = 2$ and $\xi_j = 1$, $3 - \xi_j = 2 \neq 0$). In addition, for finite upper bounds $k_i$ (or
  starting positions inside a longer monochromatic run), a contiguous window product without
  left/right maximal-block boundary checks counts non-maximal sub-blocks that are excluded by the
  verbal definition **(R)** (`DOAUKR.tex` line 101) and by the block-interaction generating
  functions in Section 2 (and line 110 prints the upper bound of $\max$ as $r_i \le \ell_i + k_i$
  rather than $\ell_i \le r_i \le k_i$).
- **Lean counterexample**: `Papers.arxiv_2410_00571.paperLiteralBlockProd_counterexample` in
  [`Runs.lean`](Papers/arxiv_2410_00571/Runs.lean) evaluates the literal product (`paperLiteralBlockProd`, mapping 0-indexed
  `Fin 2` values to $\{1, 2\}$) at $m = 2$, $r_1 = r_2 = 1$ ($\ell_1 = k_1 = \ell_2 = k_2 = 1$) on
  the constant sequence $\xi \equiv 1$ (`[0, 0]`), obtaining `2` whereas `unifiedRunWordCount` is
  `0`.
- **Amended statements**: `Papers.arxiv_2410_00571.unifiedRunWordCount` (defined on maximal run-length
  blocks `runBlocks`) and `Papers.arxiv_2410_00571.unifiedRunWordCount_eq_sum_indicator` in
  [`Runs.lean`](Papers/arxiv_2410_00571/Runs.lean), proving exact equality between `unifiedRunWordCount` and the sum of
  boundary-guarded position indicators `unifiedRunIndicatorAt`, in exact agreement with the double
  and right-end generating functions of Section 2.

---

### 2. Section 2, Corollaries 2.6–2.8 (`DOAUKR.tex` lines 380–410): Intermediate Subset Terms in PGF, PMF, and Moment Recurrences

- **Compiled location**: Section 2, Corollary 2.6 (`DOAUKR.tex` lines 380–387), Corollary 2.7
  (`DOAUKR.tex` lines 391–398), and Corollary 2.8 (`DOAUKR.tex` lines 403–410) in
  `arXiv:2410.00571v1`.
- **Mathematical note**: Multiplying $\Phi_m(w, z)$ in Theorem 2.3 by its
  denominator requires expanding the $m$-fold product
  $$\prod_{i=1}^m \bigl((p_i z)^{\ell_i} - (p_i z)^{k_i + 1}\bigr)
    = \sum_{S \subseteq \{1, \ldots, m\}} (-1)^{|S|}
      \Bigl(\prod_{i \notin S} p_i^{\ell_i}\Bigr)
      \Bigl(\prod_{i \in S} p_i^{k_i + 1}\Bigr)
      z^{\sum_{i \notin S} \ell_i + \sum_{i \in S} (k_i + 1)},$$
  which contains $2^m$ subset terms. The displayed right-hand sides in Corollaries 2.6, 2.7, and
  2.8 keep only the two extreme subsets $S = \emptyset$ (shift $\ell = \sum_{i=1}^m \ell_i$) and
  $S = \{1, \ldots, m\}$ (shift $k + m = \sum_{i=1}^m (k_i + 1)$, written with a minus sign rather
  than $(-1)^m$), omitting all $2^m - 2$ nonempty proper subsets $S \subsetneq \{1, \ldots, m\}$.
  When $m \ge 2$ and $p_i > 0$, these intermediate shifts are non-canceling.
- **Lean counterexamples**: On the canonical fair two-state IID probability space
  `fairTwoStateMeasure` ($m = 2$, $p_1 = p_2 = 1/2$, $\ell_1 = k_1 = \ell_2 = k_2 = 1$, trial
  length $n = 3 \ge \ell = 2$, with $k + m = 4$),
  `Papers.arxiv_2410_00571.paperCor26_counterexample` ($w = 0$),
  `Papers.arxiv_2410_00571.paperCor27_counterexample` ($s = 0$), and
  `Papers.arxiv_2410_00571.paperCor28_counterexample` ($r = 1$) in
  [`Applications.lean`](Papers/arxiv_2410_00571/Applications.lean) show that the printed left-hand sides equal $0$, whereas
  the printed two-term right-hand sides equal $-1/4$, $-1/4$, and $1/4$ respectively under the
  standard zero convention for negative indices (and $-3/16$, $-3/16$, and $3/16$ under truncated
  subtraction), alongside `Papers.arxiv_2410_00571.runProdPoly_two_coeff_three_ne_zero` in
  [`BlockAlgebra.lean`](Papers/arxiv_2410_00571/BlockAlgebra.lean).
- **Amended statements**: `Papers.arxiv_2410_00571.unifiedRunPGF_recurrence`,
  `Papers.arxiv_2410_00571.unifiedRunPMF_recurrence`, and
  `Papers.arxiv_2410_00571.unifiedRunMoment_recurrence` in
  [`ExactDistribution.lean`](Papers/arxiv_2410_00571/ExactDistribution.lean) establish the exact recurrences summed over
  all $2^m$ subsets `S : Finset (Fin m)` (`subsetDeg`, `subsetWeight`), and
  `Papers.arxiv_2410_00571.atLeastRunPGF_recurrence`, `Papers.arxiv_2410_00571.atLeastRunPMF_recurrence`, and
  `Papers.arxiv_2410_00571.atLeastRunMoment_recurrence` in [`Applications.lean`](Papers/arxiv_2410_00571/Applications.lean)
  establish the one-term recurrences in the unbounded ($k_i \to \infty$) regime.

---

### 3. Section 3, Tail Identity, Lemma 3.1, Theorem 3.1, and Corollary 3.1 (`DOAUKR.tex` lines 423–471): Finite-$k_m$ Non-Monotonicity and Waiting-Time PGF

- **Compiled location**: Section 3, tail-probability display (`DOAUKR.tex` line 424), Lemma 3.1
  (`DOAUKR.tex` lines 432–437), Theorem 3.1 (Eq. (3.2), `DOAUKR.tex` lines 442–447), and
  Corollary 3.1 (`DOAUKR.tex` lines 460–471) in `arXiv:2410.00571v1`.
- **Mathematical note**: The derivation of Chadjiconstantinidis and Eryilmaz (2023) for unbounded
  at-least runs $E_{\ell_1} \prec \cdots \prec E_{\ell_m}$ relies on pathwise monotonicity of the
  run count $X^{(n)}$ in $n$. When the last block has a finite upper bound $k_m < \infty$, the
   pattern **(R)** is achieved as soon as the trailing $m$-run reaches length $\ell_m$, whereas
  observing a $(k_m + 1)$-st consecutive $m$ at a later trial disqualifies that trailing block and
  strictly decreases $X_{m; \ell_1:k_1, \ldots, \ell_m:k_m}^{(n)}$. Thus $\{T_r > n\} =
  \{\forall j \le n,\, X^{(j)} < r\}$ is a strict subset of $\{X^{(n)} < r\}$ for
  $n \ge \sum_{i=1}^{m-1} \ell_i + k_m + 1$, and the survival-difference series
  $1 - (1 - z)\Phi_m(0, z) = \sum_{s=1}^\infty (p_{m, s-1}(0) - p_{m, s}(0)) z^s$ does not equal
  the waiting-time PGF $\sum_{s=0}^\infty \mathbb{P}(T_1 = s) z^s$.
- **Lean counterexamples**: On the fair two-state IID space ($m = 2$, $p_1 = p_2 = 1/2$,
  $\ell_1 = k_1 = \ell_2 = k_2 = 1$, which simultaneously instantiates both parts $F_1 \prec F_1$
  and $G_1 \prec G_1$ of Corollary 3.1), `Papers.arxiv_2410_00571.exists_unifiedRunRV_gt_succ`,
  `Papers.arxiv_2410_00571.unifiedWaitingTime_gt_three_ne_unifiedRunRV_lt_one`, and
  `Papers.arxiv_2410_00571.unifiedWaitingPMF_three_ne_survivalDiffGFCoeff` in
  [`WaitingTime.lean`](Papers/arxiv_2410_00571/WaitingTime.lean) show that $X^{(2)}(\omega_0) = 1 > 0 = X^{(3)}(\omega_0)$
  for $\omega_0 = (1, 2, 2, \ldots)$, that $\mathbb{P}(T_1 > 3) = 5/8 \neq 3/4 =
  \mathbb{P}(X^{(3)} < 1)$, and that $\mathbb{P}(T_1 = 3) = 1/8 \neq 0 =
  [z^3](1 - (1 - z)\Phi_2(0, z))$.
- **Amended statements**: In [`WaitingTime.lean`](Papers/arxiv_2410_00571/WaitingTime.lean), we prove:
  1. The exact rational formulas for the survival-difference generating functions
     $1 - (1 - z)\Phi_m(0, z)$ and its $r$-th power (`survivalDiffGF_eq`, `survivalDiffPowGF_eq`,
     `exactSurvivalDiffPowGF_eq`, `atMostSurvivalDiffPowGF_eq`).
  2. Pathwise monotonicity (`generalRunRV_mono_of_none`), exact tail equivalence
     $\mathbb{P}(T_r > n) = \mathbb{P}(X^{(n)} < r)$ (`measureReal_lt_generalWaitingTime_of_none`),
     IID renewal convolution, and the exact $r$-th waiting-time PGF whenever the last state has no
     upper cap (`generalWaitingPGF_eq_of_none`, `unboundedLastWaitingPGF_eq`, and Remark 3.1
     `atLeastWaitingPGF_eq`).
  3. For finite-$k_m$ unified runs at $r = 1$, pathwise equality
     $T_1(E_{\ell_1, k_1} \prec \cdots \prec E_{\ell_m, k_m}) =
     T_1(E_{\ell_1, k_1} \prec \cdots \prec E_{\ell_{m-1}, k_{m-1}} \prec E_{\ell_m})$
     (`unifiedWaitingTime_one_eq_unboundedLastWaitingTime_one`) and the resulting exact PGF
     `unifiedWaitingPGF_one_eq`, in which the $m$-th numerator factor is $(p_m z)^{\ell_m}$ rather
     than $(p_m z)^{\ell_m} - (p_m z)^{k_m + 1}$.

---

### 4. Section 3, Corollary 3.2(i) and Corollary 3.2(ii) (`DOAUKR.tex` lines 478–490): Waiting-Time PMF and Raw Moment Recurrences

- **Compiled location**: Section 3, Corollary 3.2(i) (`DOAUKR.tex` lines
  478–483) and Corollary 3.2(ii) (`DOAUKR.tex` lines 484–490) in `arXiv:2410.00571v1`.
- **Mathematical note**: Even after specializing to the monotone unbounded regime $k_i \to \infty$
  ($E_{\ell_1} \prec \cdots \prec E_{\ell_m}$), both displayed recurrences differ from the power
  series identity $(1 - z) \prod_{i=2}^{m-1} (1 - p_i z) \psi_r(z) = B(z) (\psi_{r-1}(z) -
  \psi_r(z))$:
  - In Corollary 3.2(i) (`DOAUKR.tex` lines 480–481), the sum runs to $j = m - 1$ rather than
    $m - 2$ (double-counting $-\alpha_{m-2} h_r(s - m + 1)$ since $\alpha_{m-1} = 0$), and the term
    $\prod_{i=1}^m p_i^{\ell_i}(h_r(s - \ell) - h_{r-1}(s - \ell))$ is written on both the
    left-hand side (with $+$) and the right-hand side (with $-$) instead of appearing once.
  - In Corollary 3.2(ii) (`DOAUKR.tex` lines 486–487), the left-hand side mixes falling-factorial
    coefficients $\frac{n!}{(n - j)!}$ with binomial sums $\sum_{u=0}^n \binom{n}{u} \mu_{r, n-j}$
    (omitting the shift powers $j^{n-u}$ and indexing $\mu_{r, n-j}$ by $n - j$ instead of $u$),
    while the right-hand side reverses the sign between $\mu_{r-1, u}$ and $\mu_{r, u}$.
- **Lean counterexamples**: In [`WaitingRecurrences.lean`](Papers/arxiv_2410_00571/WaitingRecurrences.lean):
  - `Papers.arxiv_2410_00571.paperCor32i_counterexample` evaluates Corollary 3.2(i) on the fair two-state
    IID space ($m = 2$, $p_1 = p_2 = 1/2$, $\ell_1 = \ell_2 = 1$, $r = 1$, $s = 2$) for the
    at-least run $E_1 \prec E_1$, showing that the printed LHS equals $0$ whereas the printed RHS
    equals $1/4$ ($0 \neq 1/4$).
  - `Papers.arxiv_2410_00571.paperCor32ii_counterexample` evaluates Corollary 3.2(ii) on the uniform
    three-state IID space ($m = 3$, $p_1 = p_2 = p_3 = 1/3$, $\ell_1 = \ell_2 = \ell_3 = 1$,
    $r = 1$, $n = 2$) for $E_1 \prec E_1 \prec E_1$, computing $\mu_{1,0} = 1$, $\mu_{1,1} = 18$,
    and $\mu_{1,2} = 540$ and showing that the printed LHS equals $-1$ whereas the printed RHS
    equals $-24$ ($-1 \neq -24$).
- **Amended statements**: In [`WaitingRecurrences.lean`](Papers/arxiv_2410_00571/WaitingRecurrences.lean),
  `Papers.arxiv_2410_00571.survivalDiffPowCoeff_recurrence`,
  `Papers.arxiv_2410_00571.unboundedLastWaitingPMF_recurrence`, and
  `Papers.arxiv_2410_00571.atLeastWaitingPMF_recurrence` give the exact coefficient and waiting-time PMF
  recurrences; under $\forall i,\, 0 < p_i$ (which yields almost-sure finiteness
  `generalWaitingTime_eq_top_ae_zero` and moment summability `summable_pow_mul_generalWaitingPMF`),
  `Papers.arxiv_2410_00571.generalWaitingMoment_recurrence_of_none`,
  `Papers.arxiv_2410_00571.unboundedLastWaitingMoment_recurrence`, and
  `Papers.arxiv_2410_00571.atLeastWaitingMoment_recurrence` establish the exact raw moment recurrences.

---

### 5. Section 4 (`DOAUKR.tex` line 519): Numerical Probability for $m = 10$ Occurrences of `"ACCGT"` in $n = 50$ Trials

- **Compiled location**: Section 4, numerical table on `DOAUKR.tex` lines
  505–521, row $m = 10$ (`DOAUKR.tex` line 519) in `arXiv:2410.00571v1`.
- **Mathematical note**: For nucleotide probabilities $(p_1, p_2, p_3, p_4) = (0.1, 0.3, 0.2, 0.4)$
  and exact occurrences of the $5$-nucleotide pattern `"ACCGT"` ($(1, 2, 1, 1)$-run with
  $\ell_i = k_i$), the table lists $\mathbb{P}(X_{4; 1, 2, 1, 1}^{50} = 10) =
  6.34034 \times 10^{-27}$. Since each occurrence of `"ACCGT"` spans $4$ distinct monochromatic
  blocks of total length $5$ and distinct occurrences occupy disjoint $4$-block windows, $10$
  occurrences in $50$ trials occur on the unique sequence `"ACCGT"^{10}`, giving the exact
  probability $(0.1 \times 0.3^2 \times 0.2 \times 0.4)^{10} = (9 / 12500)^{10} \approx
  3.74810 \times 10^{-32} < 10^{-31}$ (consistent with evaluating the two-term formula of
  Corollary 2.7 rather than the $16$-subset expansion of Eq. (4.1)).
- **Lean counterexample & amended statements**: In [`Applications.lean`](Papers/arxiv_2410_00571/Applications.lean),
  `Papers.arxiv_2410_00571.unifiedRunWordCount_dnaAccgt_eq_ten_iff` proves that a $4$-state word of
  length $50$ has $10$ exact `"ACCGT"` runs if and only if it equals `tenAccgtWord`;
  `Papers.arxiv_2410_00571.dnaAccgtPMF_50_10_eq` (and `multiStateIID_dnaAccgtPMF_50_10_eq`) proves
  $\mathbb{P}(X_{4; 1:1, 2:2, 1:1, 1:1}^{(50)} = 10) = (9 / 12500)^{10}$; and
  `Papers.arxiv_2410_00571.dnaAccgtPMF_50_10_lt_and_ne_table` proves $(9 / 12500)^{10} < 10^{-31}$ and
  $(9 / 12500)^{10} \neq 6.34034 \times 10^{-27}$.

## Source & Attribution

- **Title**: *Distribution of a Unified $(k_1,k_2,\ldots,k_m)$-run*
- **Authors**: Savita Chaturvedi and Amit N. Kumar (Department of Mathematical Sciences, Indian
  Institute of Technology (BHU), Varanasi, India)
- **Copyright**: Copyright © 2024 Savita Chaturvedi and Amit N. Kumar (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2410.00571 — formalized version: `arXiv:2410.00571v1`
  (submitted 2024-10-01; compiled TeX source `DOAUKR.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: https://creativecommons.org/licenses/by/4.0/ ; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original source work is licensed "as-is" and without warranties
  of any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*)
  of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2410.00571.lean` and
  `Papers/arxiv-2410.00571/*.lean`) and companion documentation (`README.md`) are
  an AI-generated formalization adapted from `arXiv:2410.00571v1`, translating the paper's
  mathematical definitions, theorems, proofs, and statement repairs into Lean 4. No endorsement by,
  or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

- **Coverage**: Every formalizable result in Sections 1–4 of `DOAUKR.tex` (`arXiv:2410.00571v1`) is
  covered:
  - **Section 1**: maximal run-length encoding of multi-state sequences,
    unified run counts $X_{m; \ell_1:k_1, \ldots, \ell_m:k_m}^{(n)}$ and special cases ($E_{k_i}$,
    $F_{k_i}$, $G_{k_i}$, $E_{\ell_i, k_i}$), equivalence with boundary-guarded indicator sums, and
    Kong's block-interaction matrix formula $G = 1 + \mathbf{e} M^{-1} \mathbf{g}$
    (Eq. (1.1)).
  - **Section 2**: canonical infinite IID multinomial trial measure on
    `ℕ → Fin m` (`Measure.infinitePi`) as well as theorems over arbitrary probability spaces
    `(Ω, μ)` carrying independent identically distributed `Fin m`-valued trials; Theorems 2.1–2.3,
    Corollaries 2.1–2.8, analytic $k_i \to \infty$ limits, and exact $2^m$-subset PGF, PMF, and
    non-central moment recurrences.
  - **Section 3**: pathwise waiting times $T_r$ and inter-arrival times $W_i$
    in `ℕ∞` (Eq. (3.1)), survival-difference generating functions $\psi_1(z)$ and
    $\psi_r(z)$ (Lemma 3.1, Theorem 3.1, Corollary 3.1), exact waiting-time PGFs and renewal theory
    when the final block is unbounded (Remark 3.1 and $E_{\ell_1, k_1} \prec \cdots \prec
    E_{\ell_m}$) plus $T_1$ of finite-$k_m$ unified runs, almost-sure finiteness and exponential
    tail bounds under positive state probabilities, and repaired waiting-time PMF and raw moment
    recurrences (Corollary 3.2(i)–(ii)).
  - **Section 4**: exact double generating function $\Phi_4(w, z)$ for the DNA
    frequent pattern `"ACCGT"` (Eq. (4.1)), combinatorial uniqueness of $10$
    occurrences in $n = 50$ trials, and the exact closed-form probability $(9 / 12500)^{10}$.
- **Statement discrepancies**: Where a compiled formula in `arXiv:2410.00571v1` requires boundary
  guards, intermediate subset terms, an unbounded final block, or corrected binomial moment shifts,
  we formalize both a compiling counterexample on genuine probability-space carriers and the sharp
  amended theorem. See `## Formalization Notes` for full details.

## Formalization Conventions

- **State indexing**: The paper's $m$-state alphabet $\{1, 2, \ldots, m\}$ is represented by
  `Fin m` (`0, 1, ..., m - 1`), so the internal product $\prod_{i=2}^{m-1} (1 - p_i z)$ corresponds
  to filtering `i : Fin m` by `1 ≤ i.1 ∧ i.1 + 1 < m` (`internalFactorPoly m p`).
- **Upper-cap profiles**: Finite unified runs use `ℓ k : Fin m → ℕ` with `1 ≤ ℓ i` and
  `ℓ i ≤ k i`; mixed finite/unbounded patterns (such as $E_{\ell_1, k_1} \prec E_{\ell_2}$ in
  Corollary 2.2, $E_{\ell_1} \prec \cdots \prec E_{\ell_m}$ in Corollaries 2.1(i), 2.3, 2.4, and
  Remark 3.1, and $E_{\ell_1, k_1} \prec \cdots \prec E_{\ell_{m-1}, k_{m-1}} \prec E_{\ell_m}$ in
  Section 3) are unified cleanly via `kOpt : Fin m → Option ℕ` (`generalRunWordCount`,
  `generalRunDoubleGF`, `generalWaitingTime`).
- **Analytic convergence domain**: Analytic double generating functions $\Phi_m(w, z)$ are proved on
  the natural absolute-convergence domain `max 1 |w| * |z| < 1` (and single-variable generating
  functions $Y_m(z), N_m(z), \psi_r(z)$ on `|z| < 1`), with nonvanishing of all rational
  denominators established unconditionally from the probability simplex bounds $0 \le p_i$ and
  $\sum_{i=1}^m p_i = 1$.
- **Extended-natural waiting times**: Waiting times `generalWaitingTime` take values in `ℕ∞` rather
  than `ℕ`, preventing vacuous clamping on sample paths with fewer than $r$ occurrences and
  allowing almost-sure finiteness (`generalWaitingTime_eq_top_ae_zero`) to be proved as a theorem
  when $\forall i,\, 0 < p_i$.

## Section-to-Module Mapping

| Module | Lines | Paper Sections & Labels | Key Formalized Results (`namespace Papers.arxiv_2410_00571`) |
|:--- | ---: |:--- |:--- |
| [`BlockAlgebra.lean`](Papers/arxiv_2410_00571/BlockAlgebra.lean) | 1,179 | Sec. 1 (Eq. (1.1)), Sec. 2 (Eq. (2.10)), Sec. 3 (Theorem 3.1) | `kongMatrix`, `isUnit_kongMatrix`, `kongGF`, `kongGF_twoState`, `kongRightEnd_twoState`, `kongRightEnd_step`, `kongGF_multiState_step`, `internalFactorPoly`, `alphaCoeff`, `runProdPoly_eq_sum_subsets`, `doubleGFDenPoly`, `waitingDenPoly`, `tsum_coeff_eq_div_of_poly_mul` |
| [`Runs.lean`](Papers/arxiv_2410_00571/Runs.lean) | 1,483 | Sec. 1, Sec. 2 (Eq. (2.1)) | `runBlocks`, `generalRunWordCount`, `unifiedRunWordCount`, `unifiedRunWordCount_eq_sum_indicator`, `paperLiteralBlockProd_counterexample`, `multiStateIIDMeasure`, `unifiedRunRV`, `unifiedRunPMF`, `unifiedRunPGF`, `unifiedRunMoment`, `unifiedRunDoubleGF`, `rightEndUnifiedGF` |
| [`BlockGF.lean`](Papers/arxiv_2410_00571/BlockGF.lean) | 707 | Sec. 2, Theorem 2.1 | `blockGF1`, `blockGF2`, `blockGF3`, `blockGF1_add_blockGF2_add_blockGF3`, `kongGF_twoState_blockGF_eq`, `kongRightEnd_twoState_blockGF_eq`, `kongRightEnd_step_blockGF_eq`, `kongGF_multiState_step_blockGF_eq`, `generalRunProdPoly` |
| [`WordGFSeries.lean`](Papers/arxiv_2410_00571/WordGFSeries.lean) | 1,240 | Sec. 2, Theorems 2.1–2.3 | `wordRightEndGFSeries_add_comp_eq`, `wordRightEndGFSeries_eq`, `wordRightEndCompGFSeries_eq`, `wordDoubleGFSeries_mul_den_eq`, `wordDoubleGFSeries_eq` |
| [`ExactDistribution.lean`](Papers/arxiv_2410_00571/ExactDistribution.lean) | 890 | Sec. 2, Theorems 2.1–2.3, Cors. 2.1–2.8 | `twoStateUnifiedRunDoubleGF_eq`, `twoStateAtLeastRunDoubleGF_eq`, `twoStateExactRunDoubleGF_eq`, `twoStateAtMostRunDoubleGF_eq`, `twoStateBoundedUnboundedRunDoubleGF_eq`, `rightEndUnifiedGF_eq`, `rightEndUnifiedCompGF_eq`, `rightEndAtLeastGF_eq`, `unifiedRunDoubleGF_eq`, `atLeastRunDoubleGF_eq`, `exactRunDoubleGF_eq`, `atMostRunDoubleGF_eq`, `unifiedRunPGF_recurrence`, `unifiedRunPMF_recurrence`, `unifiedRunMoment_recurrence` |
| [`Applications.lean`](Papers/arxiv_2410_00571/Applications.lean) | 999 | Sec. 2 ($k_i \to \infty$, Cors. 2.6–2.8), Sec. 4 (Eq. (4.1)) | `tendsto_unifiedRunDoubleGF_atLeast`, `tendsto_rightEndUnifiedGF_atLeast`, `atLeastRunPGF_recurrence`, `atLeastRunPMF_recurrence`, `atLeastRunMoment_recurrence`, `paperCor26_counterexample`, `paperCor27_counterexample`, `paperCor28_counterexample`, `dnaAccgtDoubleGF_eq`, `unifiedRunWordCount_dnaAccgt_eq_ten_iff`, `dnaAccgtPMF_50_10_eq`, `dnaAccgtPMF_50_10_lt_and_ne_table` |
| [`WaitingTime.lean`](Papers/arxiv_2410_00571/WaitingTime.lean) | 1,488 | Sec. 3 (Eq. (3.1), Lemma 3.1, Theorem 3.1, Remark 3.1, Cor. 3.1) | `generalWaitingTime`, `interArrivalTime`, `sum_Icc_interArrivalTime`, `survivalDiffGF_eq`, `survivalDiffPowGF_eq`, `exactSurvivalDiffPowGF_eq`, `atMostSurvivalDiffPowGF_eq`, `exists_unifiedRunRV_gt_succ`, `unifiedWaitingTime_gt_three_ne_unifiedRunRV_lt_one`, `unifiedWaitingPMF_three_ne_survivalDiffGFCoeff`, `generalWaitingPGF_eq_of_none`, `unboundedLastWaitingPGF_eq`, `atLeastWaitingPGF_eq`, `unifiedWaitingPGF_one_eq` |
| [`WaitingRecurrences.lean`](Papers/arxiv_2410_00571/WaitingRecurrences.lean) | 1,491 | Sec. 3 (Cor. 3.2(i)–(ii), `DOAUKR.tex` lines 476–491) | `survivalDiffPowCoeff_recurrence`, `unboundedLastWaitingPMF_recurrence`, `atLeastWaitingPMF_recurrence`, `paperCor32i_counterexample`, `generalWaitingTime_eq_top_ae_zero`, `summable_pow_mul_generalWaitingPMF`, `generalWaitingMoment_recurrence_of_none`, `unboundedLastWaitingMoment_recurrence`, `atLeastWaitingMoment_recurrence`, `paperCor32ii_counterexample` |
