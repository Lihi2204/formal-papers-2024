# Formalization of *The Period of Ducci Cycles on $\mathbb{Z}_{2^l}$ for Tuples of Length $2^k$*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark L. Lewis and Shannon M. Tefft, *The Period of Ducci Cycles on
$\mathbb{Z}_{2^l}$ for Tuples of Length $2^k$* (`arXiv:2401.17502`).

## Formalization Notes

The notes below record the discrepancies observed while formalizing Mark L. Lewis and Shannon M.
Tefft, *The Period of Ducci Cycles on $\mathbb{Z}_{2^l}$ for Tuples of Length $2^k$*
(`main.tex`, `arXiv:2401.17502`, August 2024 source; submitted
`2024-01-30`). Each item below is verified against a compiling Lean witness on genuine Ducci
carriers satisfying all standing assumptions of the paper (`1 ≤ n`, `1 ≤ k`, `1 ≤ l`, `1 ≤ s ≤ n`),
alongside the corresponding sharp amended statement.

### 1. Index Swap in Section 2 Commentary (`main.tex`, line 200)

- **Source location**: Section 2, line 200, discussion of Figure
  `\ref{n_even_figure}` ($\mathbb{Z}_4^2$).
- **Note**: The text writes `$L_2(4) = 3$` when referring to the maximal basic Ducci length
  on $\mathbb{Z}_4^2$, reversing the modulus subscript $m = 4$ and tuple-length argument $n = 2$
  from the definition $L_m(n) = \mathrm{Len}(0, \dots, 0, 1)$ on $\mathbb{Z}_m^n$ (line 79).
- **Counterexample**: On $\mathbb{Z}_2^4$, one has $L_2(4) = 4 \ne 3$, whereas on $\mathbb{Z}_4^2$
  one has $L_4(2) = 3$ (`Ducci.ducciMaxLen_four_two_ne_three` in [Examples.lean](Papers/arxiv_2401_17502/Examples.lean);
  `Ducci.erratum_zmod4_length2_notation_swap` in [Errata.lean](Papers/arxiv_2401_17502/Errata.lean)).
- **Formalized statement**: $L_4(2) = 3$ (`Ducci.ducciMaxLen_two_four` in
  [Examples.lean](Papers/arxiv_2401_17502/Examples.lean)).

### 2. Coordinate-Index Sign in Section 3 Prose (`main.tex`, line 264)

- **Source location**: Section 3, line 264.
- **Note**: Following the expansion $D^r(x_1,\dots,x_n) = \sum_{s=1}^n x_s
  (a_{r,s}, a_{r,s-1}, \dots, a_{r,s+1})$ on line 263, line 264 defines $a_{r,s}$ as the
  coefficient on $x_{s-i+1}$ in the $i$-th coordinate of $D^r(x_1,\dots,x_n)$. In the $i$-th
  coordinate of line 263, $x_s$ carries coefficient $a_{r, s-i+1}$, so $a_{r,s}$ is the coefficient
  on $x_{s+i-1}$ (which agrees with $x_{s-i+1}$ at $i = 1$, where line 281 applies it, but differs
  for general $i$).
- **Counterexample**: For $n = 4$, $r = 1$, $i = 2$, and $s = 2$, we have $s - i + 1 = 1$, and the
  coefficient of $x_1$ in the second coordinate of $D(x_1, x_2, x_3, x_4) = (x_1+x_2, x_2+x_3,
  x_3+x_4, x_4+x_1)$ is $0 \ne 1 = a_{1,2}$, whereas the coefficient of $x_{s+i-1} = x_3$ is
  $1 = a_{1,2}$ (`Ducci.erratum_coeff_coord_index_sign` in [Errata.lean](Papers/arxiv_2401_17502/Errata.lean)).
- **Formalized statement**: `Ducci.ducciIterate_apply` in [General.lean](Papers/arxiv_2401_17502/General.lean) (and
  `Ducci.ducciIterate_apply_zero` for $i = 1$).

### 3. Left-Hand Subscript in Section 3 Corollary (`main.tex`, lines 340–346)

- **Source location**: Section 3, unlabelled Corollary immediately
  following Theorem `\label{BigCoeffThm}` (lines 340–346).
- **Note**: The displayed equation writes $a_{n,1}$ on the left-hand side while the
  right-hand side splits on $s \ne 1$ vs. $s = 1$ ($\binom{n}{s-1}$ vs. $2$). The proof (lines
  348–359) computes $a_{n,s}$, showing the intended left-hand side is $a_{n,s}$.
- **Counterexample**: Taking $n = 4$ and $s = 2$ (satisfying $n \ge 1$ and $1 \le s \le n$),
  $a_{4,1} = 2 \ne \binom{4}{2-1} = 4$ (`Ducci.erratum_corollary_self_lhs` in
  [Errata.lean](Papers/arxiv_2401_17502/Errata.lean)).
- **Formalized statement**: For $n \ge 1$ and $1 \le s \le n$, $a_{n,s} = 2$ if $s = 1$ and
  $\binom{n}{s-1}$ otherwise (`Ducci.ducciCoeff_self_eq` in [General.lean](Papers/arxiv_2401_17502/General.lean)).

### 4. Missing $k \ge 2$ Hypothesis and $l = 3$ Proof Remark in Lemma `\label{2coeffsumlemma2}` (`main.tex`, lines 498–526)

- **Source location**: Section 4, Lemma `\label{2coeffsumlemma2}` and its
  proof (lines 498–526).
- **Note**:
  1. *Statement (`lines 498–501`)*: States "Let $n = 2^k$. For $l \ge 3$,
     $a_{(l-1)2^{k-1}, l 2^{k-2}+1} + a_{(l-1)2^{k-1}, l 2^{k-2}-2^{k-1}+1} \equiv 0 \pmod{2^l}$"
     without requiring $k \ge 2$ (despite the standing focus $k, l \ge 1$ in line 84). When $k = 1$
     and $l$ is odd, $l 2^{k-2}$ is not an integer; and when $k = 1$ and $l$ is even (for instance
     $l = 4$, where $l 2^{k-2} = 2 \in \mathbb{Z}$), the congruence does not hold.
  2. *Proof (`lines 519–523`)*: Line 519 omits a `+` sign between `g(l-2,l,1)` and
     `g(l-2,l,2^{k-1}+1)`; lines 519–522 list four separated terms although the sum
     (`\ref{Equation_2nd_ars_sum}`) runs only over $1 \le i \le 2^{k-1}$ (only $i = 1$ and
     $i = 2^{k-2}+1$); and line 523 invokes Lemma `\ref{2coeffsumlemma1}` at $l - 2$ to conclude
     each separated term is $\equiv 0 \pmod{2^l}$, whereas at $l = 3$ each separated term is
     $\equiv 4 \pmod{8}$ and cancels modulo $8$ only after adding the two paired terms.
- **Counterexamples**:
  - Statement at $k = 1, l = 4$ ($n = 2$, $l 2^{k-2} = 2$): $a_{3,3} + a_{3,2} = a_{3,1} + a_{3,2}
    = 4 + 4 = 8 \not\equiv 0 \pmod{16}$ (`Ducci.erratum_lemma2_k_eq_one_counterexample` in
    [Errata.lean](Papers/arxiv_2401_17502/Errata.lean)).
  - Proof term at $k = 2, l = 3$: $(a_{2,1} + a_{2,3})(a_{2,4} + a_{2,2}) = (1 + 1)(0 + 2) = 4
    \not\equiv 0 \pmod{8}$ (`Ducci.erratum_lemma2_proof_term_l_eq_three` in
    [Errata.lean](Papers/arxiv_2401_17502/Errata.lean)).
- **Formalized statement**: For $k \ge 2$ and $l \ge 3$, the congruence holds modulo $2^l$
  (`Ducci.ducciCoeff_two_pow_pred_half_sum_modEq_zero` in [TwoPowerCycles.lean](Papers/arxiv_2401_17502/TwoPowerCycles.lean);
  witnessed at $(k, l) = (2, 3)$ in `Ducci.erratum_lemma2_repaired_two_three`).

### 5. Proof-Step Notes in Theorem `\label{MainThm}` (`main.tex`, lines 536, 560, 607)

- **Source location**: Section 4, proof of Theorem `\label{MainThm}`.
- **Note**: The statement of Theorem `\label{MainThm}` is valid as stated for all
  $k, l \ge 1$. Three local slips appear inside the proof:
  1. Line 536 states $k \ge 1$ instead of $k \ge 2$ after completing the separate $k = 1$ basis step
     (lines 555–568 subsequently use $2^{k-2}$).
  2. Line 560 defines $J = \{2 \le i \le 2^k \mid i \ne 2^{k-1}, 2^{k-2}+1\}$, omitting `+ 1` on
     $2^{k-1}$ (for $k = 2$, $2^{k-1}+1 = 3 \ne 2$).
  3. Line 607 asserts that $h(1, s) = a_{2^{k-1}-1, s}$ is odd for all $s$ by Lemma
     `\ref{alloddbinomcoeff}`, and concludes that $h(1, l 2^{k-2} - i + 2) +
     h(1, l 2^{k-2} - l 2^{k-1} + i)$ is even. In fact, Lemma `\ref{alloddbinomcoeff}` applies only
     to $1 \le s \le 2^{k-1}$; for $2^{k-1} < s \le 2^k$ one has $h(1, s) = 0$.
- **Counterexample**: At $k = 2$, $l = 3$, and $i = 1$, $h(1, 4) = a_{1,4} = 0$ is even, and the
  paired sum $h(1, 4) + h(1, 2) = 0 + 1 = 1$ is odd (`Ducci.erratum_mainThm_line607_parity` in
  [Errata.lean](Papers/arxiv_2401_17502/Errata.lean)). The sum in line 604 nevertheless vanishes modulo $2^l$ because every
  $i \in M$ satisfies $f(l, i) \equiv 0 \pmod{2^l}$ (proved via the group-ring decomposition in
  [TwoPowerCycles.lean](Papers/arxiv_2401_17502/TwoPowerCycles.lean)).

## Source & Attribution

- **Title**: *The Period of Ducci Cycles on $\mathbb{Z}_{2^l}$ for Tuples of Length $2^k$*
- **Authors**: Mark L. Lewis, Shannon M. Tefft
- **Copyright**: Copyright © 2024 Mark L. Lewis and Shannon M. Tefft (retained under the source
  license; no separate copyright notice was supplied in the source LaTeX)
- **Source**: <https://arxiv.org/abs/2401.17502> (`arXiv:2401.17502v2`, submitted `2024-01-30`;
  staged LaTeX source `main.tex` dated August 2024; `arXiv math.NT`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided without warranties per Section 5 of CC
  BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2401_17502.lean`,
  `Papers/arxiv_2401_17502/*.lean`, `Papers/arxiv_2401_17502/README.md`, and
  `## Formalization Notes`) is an AI-generated adapted work translating and formalizing
  the mathematical definitions, statements, and proofs from the source preprint into Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable compiled definitions, theorems, lemmas, corollaries, and concrete examples in
Sections 1–4 of `main.tex` are formalized unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no
external axioms or open-conjecture assumptions. Five local discrepancies in the compiled source are
documented with compiling counterexamples and amended statements in
`## Formalization Notes` and [Errata.lean](Papers/arxiv_2401_17502/Errata.lean).

## Main Results

- **Cycle subgroup (`Ducci.ducciCycleSubgroup`)**: For every $n \ge 1$ and modulus $m$, the set
  $K(\mathbb{Z}_m^n)$ of tuples lying in some Ducci cycle forms an additive subgroup of
  $\mathbb{Z}_m^n$, invariant under $\mathbb{Z}_m$-scaling and cyclic shifts.
- **Breuer's Lemma 1 (`Ducci.ducciLen_le_ducciMaxLen`, `Ducci.ducciPer_dvd_ducciMaxPer`)**: For
  every $n, m \ge 1$ and $u \in \mathbb{Z}_m^n$, $\mathrm{Len}(u) \le L_m(n)$ and
  $\mathrm{Per}(u) \mid P_m(n)$.
- **Predecessors (`Ducci.predecessors_eq_range_altShift`, `Ducci.ncard_predecessors_eq`)**: For
  even $n \ge 2$ and $m \ge 1$, every tuple in $\mathbb{Z}_m^n$ with at least one predecessor has
  exactly $m$ predecessors, parameterized by alternating shifts $(+z, -z, \dots)$.
- **Universal coefficients (`Ducci.ducciCoeff`)**: Represented via $(1 + X)^r$ in the group ring
  $\mathbb{N}[\mathbb{Z}/n\mathbb{Z}]$, yielding the Pascal recurrence, $\binom{r}{s-1}$ for
  $r < n$, convolution addition, the $r = n$ formula, and reflection symmetry $a_{r,s} = a_{r,r-s+2}$.
- **Main theorem (`Ducci.ducciMaxLen_two_pow`, `Ducci.ducciMaxPer_two_pow`)**: For $k, l \ge 1$,
  $L_{2^l}(2^k) = (l + 1) 2^{k-1}$ and $P_{2^l}(2^k) = 1$, so every Ducci sequence in
  $\mathbb{Z}_{2^l}^{2^k}$ vanishes (`Ducci.vanishes_two_pow`) and
  $K(\mathbb{Z}_{2^l}^{2^k}) = \perp$ (`Ducci.ducciCycleSubgroup_two_pow_eq_bot`).

## Section-to-Module Map

| Paper section | Source items | Lean module |
|:--- |:--- |:--- |
| Sections 1–3 | $D$, $H$, $\mathrm{Len}$, $\mathrm{Per}$, $K(\mathbb{Z}_m^n)$, $L_m(n)$, $P_m(n)$, $a_{r,s}$ | [Defs.lean](Papers/arxiv_2401_17502/Defs.lean) |
| Sections 1–3 | Cycle subgroup, Breuer Lemma 1, even-$n$ predecessors, $a_{r,s}$ identities | [General.lean](Papers/arxiv_2401_17502/General.lean) |
| Sections 1–2 (Figures `\ref{n_odd_figure}`, `\ref{n_even_figure}`) | Concrete $\mathbb{Z}_4^3$, $\mathbb{Z}_4^2$, and $\mathbb{Z}_2^4$ examples | [Examples.lean](Papers/arxiv_2401_17502/Examples.lean) |
| Section 4 (`\label{middlebinomcoeff}`–`\label{binomcoeff_3mod4}`) | Binomial congruences modulo $2$, $4$, and $8$ | [BinomialModTwoPow.lean](Papers/arxiv_2401_17502/BinomialModTwoPow.lean) |
| Sections 1 & 4 | Half-sum congruences, $L_{2^l}(2^k) = (l+1)2^{k-1}$, $P_{2^l}(2^k) = 1$, $K = \perp$ | [TwoPowerCycles.lean](Papers/arxiv_2401_17502/TwoPowerCycles.lean) |
| Sections 2–4 formalization notes | Counterexamples and repaired instantiations | [Errata.lean](Papers/arxiv_2401_17502/Errata.lean) |
| Umbrella re-export | Public module interface | [../arxiv-2401.17502.lean](Papers/arxiv_2401_17502/) |
