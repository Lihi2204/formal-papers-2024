# Semirigidity and the Enumeration of Nilpotent Semigroups of Index Three

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Semirigidity and the enumeration of nilpotent semigroups of index three*
- **Author(s)**: Igor Dolinka, D. G. FitzGerald, James D. Mitchell
- **Copyright**: Copyright © 2025 Igor Dolinka, D. G. FitzGerald, James D. Mitchell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.00466 (`arXiv:2411.00466v2`); DOI: https://doi.org/10.1007/s00233-025-10608-0; Semigroup Forum Vol. 112 (2026), 24-47
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas,
propositions, theorems, corollaries, examples, and theoretical enumeration tables from Igor
Dolinka, D. G. FitzGerald, and James D. Mitchell, *Semirigidity and the enumeration of nilpotent
semigroups of index three* (`arXiv:2411.00466v2`, `Semirigid_rev1.tex`).

All declarations live strictly inside `namespace Papers.arxiv_2411_00466` and are verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional
axioms and zero external megatheorems (including full Lean proofs of Grillet's Result 1.1 and
Corollary 1.2).

## Scope Notes

- Every mathematical theorem, lemma, proposition, corollary, worked example (Examples 0–8),
  and theoretical bound/enumeration column across Tables 1–5 ($n = 3, \dots, 10$) is proved under
  standard Lean axioms.
- Where the compiled preprint contains mathematical inaccuracies in statements, examples, or
  table entries (see [Formalization Notes](#formalization-notes)), the formalization proves explicit counterexamples on
  genuine carriers and establishes the sharp repaired theorems.
- Empirical Smallsemi / GAP software comparison columns ($a_n, c_n$ in Tables 3–5 where cited
  from GAP rather than derived analytically in the paper) are external software tabulations rather
  than theorems of the paper.

## Module Map (`Papers/arxiv-2411.00466/`)

- [`Representations.lean`](Papers/arxiv_2411_00466/Representations.lean) — Section 1 preliminaries ($S \setminus S^2$,
  commutativity, universal representation `ThreeNilpExt`) and Section 2 partial-partition
  presentations (`presentationSemigroup`, `threeNilpSemigroupEquiv`, `card_threeNilpSemigroup_filter`).
- [`OrderEnumeration.lean`](Papers/arxiv_2411_00466/OrderEnumeration.lean) — Section 2: free 3-nilpotent semigroups
  (Example 0), partial partition count (Lemma 2.1), presentation and identity counts
  (Lemma 2.2), Distler–Mitchell inclusion-exclusion (Equation (1)), and Table 1 ($n = 3, \dots, 10$).
- [`CommutativityTwist.lean`](Papers/arxiv_2411_00466/CommutativityTwist.lean) — Section 3: commutative enumeration
  (Lemma 3.1), Table 2 ($n = 3, \dots, 10$), twist involution $\tau$, and Examples 1
  (all 15 order-4 presentations and class counts) and 2.
- [`ActionsSemirigidity.lean`](Papers/arxiv_2411_00466/ActionsSemirigidity.lean) — Section 4: $c$- and $p$-actions,
  isomorphism/orbit correspondence (Lemma 4.1), automorphism/self-duality corollaries
  (Corollary 4.2(i)–(iv)), rigidity and semirigidity (Lemma 4.3), and Example 1 (continued).
- [`OrbitCountingFriezes.lean`](Papers/arxiv_2411_00466/OrbitCountingFriezes.lean) — Section 5: Burnside counting and
  Corollary 5.1, frieze partitions (Lemmas 5.2, 5.3, and 5.4),
  stabilized rank bounds (Proposition 5.5(i)–(iv)), and Example 3.
- [`IsoBounds.lean`](Papers/arxiv_2411_00466/IsoBounds.lean) — Section 6: exact frieze orbit formula (Proposition 6.1),
  Cartesian-square cycle decomposition (Lemma 6.2), semirigid upper bound (Lemma 6.3,
  Proposition 6.4), Theorem 6.5, $1^{\mu_1} 2^{\mu_2}$ non-block-fixed corrections,
  Table 3 ($n = 3, \dots, 10$), and Examples 1 (redux), 3 (redux), 4, 5, and 6.
- [`CommutativeClasses.lean`](Papers/arxiv_2411_00466/CommutativeClasses.lean) — Section 7: swap involution on $c$-cycles
  (Lemma 7.1), invariants $\delta(\lambda), \gamma(\lambda)$, Theorem 7.2, and
  Example 1 and 3 (even more) (with erratum witness).
- [`SelfDualStructure.lean`](Papers/arxiv_2411_00466/SelfDualStructure.lean) — Section 8a: duality orbit counting
  (Lemma 8.1), $\pi^2$-cycles and $\pi\tau$ involution, singular/regular dichotomy
  (Proposition 8.2), repaired Theorem 8.3 (with counterexample), and Theorem
  8.4 for $\eta(\lambda), \zeta(\lambda)$.
- [`EquivalenceSelfDual.lean`](Papers/arxiv_2411_00466/EquivalenceSelfDual.lean) — Section 8b: self-dual matching-orthogonal
  partitions (Definition 8.5, Lemma 8.6, OEIS A075497), repaired Proposition 8.7
  (with counterexample), coset-Burnside proof of Theorem 8.8, equivalence-class
  Theorem 8.9, Tables 4–5 ($n = 3, \dots, 10$), and Examples 1 (a final return),
  7 (with erratum witness), and 8.
- [`Asymptotics.lean`](Papers/arxiv_2411_00466/Asymptotics.lean) — Section 1: Result 1.1 (Grillet `[PAG2]` Theorem 4.5)
  and Corollary 1.2 showing $\lim_{n \to \infty} r_n / t_n = \lim_{n \to \infty} \bar{\bar{r}}_n / \bar{\bar{t}}_n = \lim_{n \to \infty} \bar{r}_n / \bar{t}_n = 1$.

## Shared Domain Foundations (`PaperLib/`)

- `PaperLib.GroupTheory.Semigroup.NilpotentThree`: $3$-nilpotent semigroups, universal
  extension `ThreeNilpExt`, rigidity/semirigidity, and `Fin n` isomorphism/equivalence counts.
- `PaperLib.Combinatorics.Enumerative.PartialPartition`: `PartialFinpartition`, swap symmetry,
  and self-dual matching-orthogonal partitions (OEIS A075497).
- `PaperLib.Combinatorics.Enumerative.FriezePartition.Basic` & `Stabilized`: permutation cycle
  quotients, friezes, stabilized partial partitions, and partition invariants (`weight`, `beta`,
  `betaD`, `delta`, `gamma`, `eta`, `zeta`).
- `PaperLib.GroupTheory.GroupAction.CosetOrbitBound`: normalizing coset Burnside identity used
  in `EquivalenceSelfDual.lean`.
- `PaperLib.Combinatorics.Enumerative.Twelvefold` & `StirlingAsymptotics`: alternating sums and
  Stirling growth estimates.

## Formalization Notes

This note documents mathematical discrepancies found in the compiled text of Igor Dolinka,
D. G. FitzGerald, and James D. Mitchell, *Semirigidity and the enumeration of nilpotent semigroups
of index three* (`arXiv:2411.00466v2`, `Semirigid_rev1.tex`),
together with explicit Lean 4 counterexamples and repaired statements proved under standard Lean
axioms.

### 1. Exchanged and Incorrect Values in Example 1 and 3 (even more) (Section 7, line 799)

- **Source statement (`arXiv:2411.00466v2`, `Semirigid_rev1.tex`, line 799)**:
  For $n = 5$ and the list of cycle-type partitions $(1^2, 2^1, 1^3, 1^1 2^1, 3^1)$, line 799
  prints $\delta = 3, 2, 6, 4, 2$ and $\gamma = 3, 2, 3, 3, 1$.
- **Discrepancy and correction**:
  For $\lambda = (1^2, 2^1, 1^3, 1^1 2^1, 3^1)$, direct evaluation gives
  $\beta = (4, 2, 9, 5, 3)$, $\delta = (2, 2, 3, 3, 1)$, and $\gamma = (\beta + \delta)/2 = (3, 2, 6, 4, 2)$.
  The values printed in line 799 exchange $\delta$ and $\gamma$ on $r = 3$ and report $\delta(1^2) = 3$
  instead of $2$ (the subsequent evaluation of Theorem 7.2 at line 799 nevertheless uses
  the true $\gamma$ values to obtain $45/2$).
- **Lean counterexample and repair**:
  [`ex13_more_erratum_witness`](Papers/arxiv_2411_00466/CommutativeClasses.lean) and [`ex13_more_orderFour_orderFive`](Papers/arxiv_2411_00466/CommutativeClasses.lean).

### 2. Missing Self-Duality Hypothesis on `Q` in Theorem 8.3 (Section 8, lines 848–854)

- **Source statement (`arXiv:2411.00466v2`, `Semirigid_rev1.tex`, lines 848–854)**:
  Theorem 8.3 states that $\pi\tau$-fixed, $\pi^2$-block-fixed partial partitions
  correspond bijectively to triples $(S_Q, Q, R)$ where $Q$ is a total partition of the covered
  regular $\pi^2$-cycles $\mathscr{C}_Q$ such that no associate pair $\{\Gamma, \Gamma\pi\tau\}$
  lies in a single block of $Q$, without requiring $Q$ to be invariant under $\pi\tau$.
- **Discrepancy and counterexample**:
  Without requiring self-duality on $Q$ ($B \in Q \implies B\pi\tau \in Q$), the reconstructed
  partition $\mathbf{P}$ is $\pi^2$-block-fixed yet fails $\mathbf{P}\pi\tau = \mathbf{P}$. For
  example, with $r = 3$, $\pi = 1$, $S_Q = \{\{\{(0,1)\},\{(1,0)\}\}, \{\{(0,2)\},\{(2,0)\}\}\}$,
  $Q = \{\{(0,1),(0,2)\}, \{(1,0)\}, \{(2,0)\}\}$, and $R = \emptyset$, no associate pair lies
  within a single block of $Q$, yet $\#Q = 3$ is odd and the induced partition
  $\mathbf{P} = \{\{(0,1),(0,2)\}, \{(1,0)\}, \{(2,0)\}\}$ satisfies $\mathbf{P}\pi\tau \neq \mathbf{P}$.
  Adding self-duality of $Q$ makes the bijection exact (and forces $\#Q = 2t$ to be even).
- **Lean counterexample and repair**:
  [`thmC_counterexample_omitting_selfDual`](Papers/arxiv_2411_00466/SelfDualStructure.lean) and [`thmC_equiv`](Papers/arxiv_2411_00466/SelfDualStructure.lean).

### 3. Exactness Claim in Proposition 8.7 (Section 8, lines 920–928) and Example 7 (line 1033)

- **Source statement (`arXiv:2411.00466v2`, `Semirigid_rev1.tex`, lines 920–928 and line 1033)**:
  Proposition 8.7 claims that $F(\pi\tau)$ equals the number of *semirigid* fixed
  points of $\pi\tau$ on $\mathscr{P}_k(X \times X)$. Correspondingly, Example 7 (line
  1033) states that $n = 5$ has $50$ equivalence classes of self-dual *semirigid* 3-nilpotent
  semigroups (whereas Table 4 at line 952 gives $a_5 = 48 < b_5 = 50 = c_5$).
- **Discrepancy and counterexample**:
  By Theorem 8.3, $F(\pi\tau)$ counts all $\pi^2$-block-fixed, $\pi\tau$-fixed rank-$k$
  partial partitions; this provides an upper bound on semirigid $\pi\tau$-fixed partitions and a
  lower bound on all $\pi\tau$-fixed partitions, but is not equal to the semirigid count in
  general. For $n = 5$, $r = 2$, $k = 2$, and $\pi = 1$, we have $F(\pi\tau) = 7$, whereas
  precisely $5 < 7$ rank-2 partial partitions fixed by $\tau$ are semirigid: both
  `ex2Partition` ($\{\{(0,1)\},\{(1,0)\}\}$) and `diagPartition` ($\{\{(0,0)\},\{(1,1)\}\}$) are
  fixed by $\pi\tau$ for both $\pi \in \mathbb{S}_2$ yet stabilized non-semirigidly by $(0\;1)$.
  Consequently, $\bar{s}_{\mathrm{SD}}(5) \le 48 < 50$.
- **Lean counterexample and repair**:
  [`pitau_erratum_counterexample`](Papers/arxiv_2411_00466/EquivalenceSelfDual.lean),
  [`card_blockFixed_sq_piTauAct_eq`](Papers/arxiv_2411_00466/EquivalenceSelfDual.lean),
  [`card_semirigid_piTauAct_le`](Papers/arxiv_2411_00466/EquivalenceSelfDual.lean), and
  [`ex7_sBarSD_lt_fifty`](Papers/arxiv_2411_00466/EquivalenceSelfDual.lean).

### 4. Discrepancies in Table 5 (Section 8, lines 1013–1017)

- **Source statement (`arXiv:2411.00466v2`, `Semirigid_rev1.tex`, lines 1013–1017)**:
  Table 5 tabulates integer approximations $b_n$ to the Theorem 8.9 bound, printing
  $2649$ at $n = 6$, $609\,487$ at $n = 7$, and $12\,417\,282\,092\,156\,404\,233$ at $n = 10$.
- **Discrepancy and verification**:
  Exact rational evaluation of Theorem 8.9 gives:
  - at $n = 6$: $5299/2 = 2649.5$ ($\lfloor\cdot\rfloor = 2649$, matching Table 5);
  - at $n = 7$: $7313843/12 = 609486 + 11/12$, whose floor is $609\,486$ rather than the rounded
    ceiling value $609\,487$ printed in Table 5;
  - at $n = 10$: $298014770211753684521/24 = 12\,417\,282\,092\,156\,403\,521 + 17/24$, whose
    floor is $12\,417\,282\,092\,156\,403\,521$ and ceiling is $12\,417\,282\,092\,156\,403\,522$,
    both strictly smaller than the printed value $12\,417\,282\,092\,156\,404\,233$.
- **Lean verification**:
  [`table5_erratum_witness`](Papers/arxiv_2411_00466/EquivalenceSelfDual.lean) and [`table5_concrete_values`](Papers/arxiv_2411_00466/EquivalenceSelfDual.lean).
