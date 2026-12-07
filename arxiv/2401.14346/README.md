# Formalization of *The Comma Sequence: A Simple Sequence With Bizarre Properties* (`arXiv:2401.14346`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, constructions, structural theorems, generating-function identities, asymptotics, and graph-theoretic results of Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and David W. Wilson, *The Comma Sequence: A Simple Sequence With Bizarre Properties* (`arXiv:2401.14346`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record formalization notes and statement discrepancies identified while formalizing Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and David W. Wilson, *The Comma Sequence: A Simple Sequence With Bizarre Properties* (`arXiv:2401.14346`, `CommasFQ.tex`).

### 1. Missing `b *` Factor in Constant-Leading-Digit Closed Forms (Section 6, Equations (6.3)–(6.4))

- **Source location**: `CommasFQ.tex`, Section 6, Equations (6.3) and (6.4) (lines 844–853), `arXiv:2401.14346`.
- **Note**: From the single-step recurrence
  $$k(j+1) = k(j) + (k(j) \bmod b) \cdot b + f \qquad (\text{Eq. (6.2)})$$
  with constant leading base-$b$ digit $f$ and initial last digit $x = k \bmod b$, summing the increments over $j = 0, \dots, n - 1$ multiplies each residue $(x + j \cdot f) \bmod b$ by the base $b$. In Equations (6.3) and (6.4), the factor of $b$ before the sum is omitted:
  $$k(n) = k + \sum_{j=0}^{n-1} ((x + j \cdot f) \bmod b) + n \cdot f, \qquad k(m \cdot b) = k + m \cdot \left(b \cdot f + \sum_{j=0}^{b-1} ((x + j \cdot f) \bmod b)\right).$$
- **Compiling counterexample**: Formalized in [`Papers/arxiv_2401_14346/PeriodicityAndMines.lean`](Papers/arxiv_2401_14346/PeriodicityAndMines.lean) as `counterexample_eq6_3_unscaled` and `counterexample_eq6_4_unscaled` on the authors' Section 6 benchmark $b = 10$, $k = 100058$, $f = 1$, $x = 8$, $n = 10$ ($m = 1$), which satisfies the standing regime bound $100058 \le 2 \cdot (10^5 - 10^2) = 199800$. The true comma sequence reaches $k(10) = 100058 + 460 = 100518$, whereas the unscaled expression evaluates to $100058 + 45 + 10 = 100113 \ne 100518$.
- **Amended statements**: Proved in [`Papers/arxiv_2401_14346/PeriodicityAndMines.lean`](Papers/arxiv_2401_14346/PeriodicityAndMines.lean) as `constLeadIter_eq` and `constLeadIter_mul`:
  $$k(n) = k + b \sum_{j=0}^{n-1} ((k \bmod b + j \cdot f) \bmod b) + n \cdot f,$$
  $$k(m \cdot b) = k + m \cdot \left(b \cdot f + b \sum_{j=0}^{b-1} ((k \bmod b + j \cdot f) \bmod b)\right).$$

### 2. Digit-Concatenation Shorthand `(b - 1)^{m+2}` vs. Exponentiation (Section 7)

- **Source location**: `CommasFQ.tex`, Section 7 (lines 893, 904, and Conjecture 7.1, line 925), `arXiv:2401.14346`.
- **Note**: Following the paper's Notation convention (Section 1, line 293, where $2^i 11_b$ denotes repeated base-$b$ digits), the boundary range of the final $b^2$ integers before $b^{m+2}$ is written $(b - 1)^m 00$ to $(b - 1)^{m+2}$ (with target threshold $b 0^{m+2}$). Interpreting $(b - 1)^{m+2}$ as ordinary arithmetic exponentiation $(b - 1)^{m+2}$ rather than the $(m+2)$-digit base-$b$ string $\underbrace{(b-1)\cdots(b-1)}_{m+2}_b = b^{m+2} - 1$ gives a different integer for every $b \ge 3$ and $m \ge 1$.
- **Compiling counterexample**: Formalized in [`Papers/arxiv_2401_14346/PeriodicityAndMines.lean`](Papers/arxiv_2401_14346/PeriodicityAndMines.lean) as `counterexample_range_power_notation`: at $b = 3$ and $m = 2$, $(3 - 1)^{2+2} = 16 \ne 80 = 3^{2+2} - 1$.
- **Amended statements**: In [`Papers/arxiv_2401_14346/PeriodicityAndMines.lean`](Papers/arxiv_2401_14346/PeriodicityAndMines.lean), the boundary interval is written explicitly as $[b^{m+2} - b^2, b^{m+2})$ (`Finset.Ico (b ^ (m + 2) - b ^ 2) (b ^ (m + 2))`), under which $m$-invariance (`commaBoundaryDeaths_eq_one`) and the exact triangular-difference formula (`commaBoundaryDeaths_one_eq_sum_Icc_three`) hold unconditionally for all $b \ge 2$ and $m \ge 1$.

## Source & Attribution

- **Title**: *The Comma Sequence: A Simple Sequence With Bizarre Properties*
- **Author(s)**: Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, David W. Wilson
- **Copyright**: Copyright © 2024 Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, David W. Wilson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14346 (`arXiv:2401.14346v2`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Summary

- **Axioms**: Every theorem in `Papers.arxiv_2401_14346` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Main results formalized**:
  - **Core definitions, comma transform, and digraphs (Sections 1–4)**: base-$b$ leading digits (`leadingDigit`), comma-pairs (`commaPair`) and their average value $b^2 / 2$ (`avg_possible_commaPair`), comma-children (`IsCommaChild`, `commaChildren`) with the $\le 2$ child bound (`card_commaChildren_le_two`) and unique parent formula (`commaParentInt`), comma-successors and comma-numbers (`commaSuccessor?`, `commaNumber?`), comma sequences (`commaSeq?`), the comma transform and lexicographic characterization (`commaTransform`, `IsMaximalCommaDiffSeq`), the successor and child out-forests $G_s \le G_c$ on `ℕ+` (`commaSuccessorGraph`, `commaChildGraph`), ancestor roots $R_c, R_s$, and the open finiteness conjecture for $G_s$ in bases $b \ge 3$ (`NoInfiniteCommaSuccessorPathConjecture`, Conjecture 4.1).
  - **Successor, branch-point, predecessor, root, infinite-path, and base-2 theorems (Sections 4, 5, 8)**: complete classification and $m$-digit count $b - 2$ of landmines (Theorem 5.1), complete characterization of degree-$2$ branch-points across bases (Theorem 5.2), classification of numbers without comma-successor predecessors (Theorem 5.4), upper bound $b^2 - 1$ on roots of $G_c$, the $50$ base-$10$ roots, and the bijection between weakly connected components and roots (Theorem 5.5), existence of an infinite path in $G_c$ for every base $b \ge 2$ (Theorem 5.6), and the complete classification of base-$2$ comma sequences partitioning `ℕ+` (Section 8).
  - **Constant-leading-digit periodicity and boundary landmines (Sections 6–7)**: repaired closed-form step and block-jump formulas (`constLeadIter_eq`, `constLeadIter_mul`), $m$-invariance of boundary deaths on $[b^{m+2} - b^2, b^{m+2})$ (`commaBoundaryDeaths_eq_one`), an **unconditional proof of Conjecture 7.1** expressing $D(b)$ as the sum of triangular-number difference counts (`commaBoundaryDeaths_one_eq_sum_Icc_three`), the generating-function identity in `PowerSeries ℤ` (`one_sub_X_mul_boundaryDeathsSeries`), the odd-divisor decomposition $A136107(m) = A001227(m) - A010054(m)$ (`triangularDiffCount_eq_oddDivisorsCount_sub`), and the explicit $O(\sqrt{b})$ asymptotic around $b (\log(2b)/2 + \gamma - 1/2)$ (`abs_commaBoundaryDeaths_sub_le`, `tendsto_commaBoundaryDeaths_div_leading`).
  - **Base-3 comma-numbers and universal termination in $G_s$ (Section 9)**: an **unconditional proof of Conjecture 9.2 / Table 1** (`commaNumber?_three_eq_spec`), boundary entry into $3^k + \{0, 2, 3, 6\}$ (`commaSeq?_three_boundary_entry`), all $16$ block transitions of Figure 2 (`commaSeq?_three_trans_mod0_zero`–`commaSeq?_three_trans_mod3_six`), and **Theorem 9.1** proving that every base-$3$ comma sequence terminates (`forall_exists_commaSeq?_three_eq_none`) and `commaSuccessorGraph 3` has no infinite path (`not_exists_infinitePath_commaSuccessorGraph_three`).
  - **Infinite paths in the base-3 and base-10 child graphs (Sections 10–11)**: explicit alternating construction `stairwayThree` and **Theorem 10.1** proving uniqueness of the infinite path in `commaChildGraph 3` starting at $1$ (`existsUnique_infinitePath_commaChildGraph_three_start_one`) as well as global uniqueness up to shift (`exists_shift_eq_stairwayThree_of_infinitePath`), existence of an infinite path in `commaChildGraph 10` starting at one of the $50$ roots (`exists_infinitePath_commaChildGraph_ten_from_root`), the canonical lexicographically earliest infinite child-graph path (`lexMinInfiniteChildPath`), and the unbranched $16$-term base-$10$ prefix starting at $20$ (`commaSeq?_ten_twenty_prefix`).
- **Scope notes**: Open Conjecture 4.1 (`NoInfiniteCommaSuccessorPathConjecture`) is formalized as a `Prop` predicate rather than assumed as an axiom. Section 11's computer search extending 69 branch-points in base $10$ (up to step $\approx 10^{84.8}$) is an empirical computation in the paper and is noted alongside the proved existence, lexicographic minimality, and $16$-term initial prefix results. Statement discrepancies in Equations (6.3)–(6.4) and Section 7 interval notation are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

| Source Section(s) | Lean Module | Content |
|:--- |:--- |:--- |
| Sections 1–4, Lemma 5.3, Section 5.4 | [`Basic.lean`](Papers/arxiv_2401_14346/Basic.lean) | Leading digits, comma-pairs, comma-children, unique parent formula, `commaSuccessor?`, `commaNumber?`, `commaSeq?`, `commaTransform`, `commaSuccessorGraph`, `commaChildGraph`, ancestor roots, Conjecture 4.1 |
| Sections 4, 5, 8 | [`SuccessorTheorems.lean`](Papers/arxiv_2401_14346/SuccessorTheorems.lean) | Theorems 5.1, 5.2, 5.4, 5.5, 5.6, base-$10$ graph tables, and base-$2$ partition of `ℕ+` |
| Sections 6–7 (Part I) | [`PeriodicityAndMines.lean`](Papers/arxiv_2401_14346/PeriodicityAndMines.lean) | Constant-leading-digit recurrences, repaired Equations (6.3)–(6.4), $m$-invariance of boundary deaths, and unconditional proof of Conjecture 7.1 |
| Section 7 (Part II) | [`BoundaryAsymptotics.lean`](Papers/arxiv_2401_14346/BoundaryAsymptotics.lean) | Power-series identity (7.2), odd-divisor decomposition, (7.1) verification, and $O(\sqrt{b})$ asymptotic (7.3)–(7.5) |
| Section 9 (Part I) | [`BaseThreeCommaNumbers.lean`](Papers/arxiv_2401_14346/BaseThreeCommaNumbers.lean) | Table 1 specification (`baseThreeCommaNumberSpec`) and unconditional proof of Conjecture 9.2 |
| Section 9 (Part II) | [`BaseThreeFiniteness.lean`](Papers/arxiv_2401_14346/BaseThreeFiniteness.lean) | Period-$3$ regimes, boundary entry, Figure 2 transitions, and Theorem 9.1 |
| Section 10 (Part I) | [`BaseThreeStairway.lean`](Papers/arxiv_2401_14346/BaseThreeStairway.lean) | Base-$3$ branch-points (10.1), Figure 3 transitions, and construction of `stairwayThree` (`OEIS A367621`) |
| Sections 10 (Part II)–11 | [`ChildGraphPaths.lean`](Papers/arxiv_2401_14346/ChildGraphPaths.lean) | Theorem 10.1, global uniqueness of base-$3$ infinite child paths, and base-$10$ infinite child paths (`lexMinInfiniteChildPath`, Equation (11.1)) |
| Barrel export | [`../arxiv_2401_14346.lean`](Papers/arxiv_2401_14346/) | Top-level barrel importing all modules of `Papers.arxiv_2401_14346` |
