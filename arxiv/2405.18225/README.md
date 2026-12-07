# Formalization of *On practical sets and $A$-practical numbers* (`arXiv:2405.18225v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of all compiled definitions, observations, lemmas,
theorems, corollaries, and examples from Andrzej Kukla and Piotr Miska, *"On practical sets and
$A$-practical numbers"* (`arXiv:2405.18225v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axiomatized theorems.

## Formalization Notes

During formalization of Andrzej Kukla and Piotr Miska, *"On practical sets and $A$-practical
numbers"* (`arXiv:2405.18225v1`), three minor local statement discrepancies were identified. Each
is locally repairable without affecting downstream theorems. Formal counterexamples on genuine
`Set ℕ+` carriers, proved under standard Lean axioms, are collected in
`Papers/arxiv_2405_18225/Errata.lean`.

1. **Empty practical set $A = \emptyset$ in Lemma 2.13 (Second Extension Lemma) and Remark 2.14
   (infinite-set remark)**:
   - *Literal statement*: For any practical set $A \subset \mathbb{N}$ and
     $B = \{1, b_1, \dots, b_m\}$ with $1 < b_1 < \dots < b_m$ (or analogously for infinite $B$),
     $A B$ is practical if and only if $b_r \le S_{A B_{r-1}} + 1$ for all $r$.
   - *Discrepancy*: Observation 2.2 in Section 2 explicitly defines $\emptyset$ to be practical.
     When $A = \emptyset$ and $m \ge 1$, the product $A B = \emptyset$ is practical, whereas
     $S_{A B_{r-1}} + 1 = 0 + 1 = 1 < b_r$ since $b_r \ge 2$.
   - *Counterexamples*:
     `Papers.arxiv_2405_18225.erratum_second_extension_empty_counterexample` (finite case,
     $A = \emptyset$, $B = \{1, 2\}$) and
     `Papers.arxiv_2405_18225.erratum_second_extension_infinite_empty_counterexample` (infinite
     case, $A = \emptyset$, $b_i = i + 2$).
   - *Repair*: Requiring `A.Nonempty`
     (`Papers.arxiv_2405_18225.isPracticalSet_mul_insert_one_range_fin_iff`,
     `Papers.arxiv_2405_18225.isPracticalSet_mul_insert_one_range_nat_iff`) or disjoining
     `A = ∅`
     (`Papers.arxiv_2405_18225.isPracticalSet_mul_insert_one_range_fin_iff_or_empty`,
     `Papers.arxiv_2405_18225.isPracticalSet_mul_insert_one_range_nat_iff_or_empty`) yields the
     exact equivalence, and all downstream product corollaries hold verbatim.

2. **Vacuous material implication in the first sentence of Remark 3.16 (following Theorem 3.15)**:
   - *Literal statement*: "if $b n \in \Pr(A)$ implies $b n \in \Pr(A \cup \{n\})$, then
     $a b n \in \Pr(A)$ implies $a b n \in \Pr(A \cup \{n\})$ for any $a \in \mathbb{N}$."
   - *Discrepancy*: When $b n \notin \Pr(A)$, the material implication
     $(b n \in \Pr(A) \Rightarrow b n \in \Pr(A \cup \{n\}))$ holds vacuously without imposing
     $n \le S_{D(b n) \cap A} + 1$. Taking $A = \{1, 2, 3\}$, $n = 9$, $b = 1$, and $a = 2$, we
     have $9 \notin \Pr(A)$ while $18 \in \Pr(A) \setminus \Pr(A \cup \{9\})$.
   - *Counterexample*:
     `Papers.arxiv_2405_18225.erratum_remark_3_16_vacuous_counterexample`.
   - *Repair*: Strengthening the hypothesis to the conjunction
     $b n \in \Pr(A) \wedge b n \in \Pr(A \cup \{n\})$ restores the intended multiplier propagation
     (`Papers.arxiv_2405_18225.isAPractical_mul_union_singleton_of_mem_both`), and the second
     sentence of the remark holds verbatim
     (`Papers.arxiv_2405_18225.practicalLe_union_singleton_of_mem_and_le_setSum`).

3. **Raw subset least common multiples vs. reduced-divisor least common multiples in Remark 3.17
   (following Theorem 3.15)**:
   - *Literal statement*: In Theorem 3.15, it suffices to test multipliers $a \in \mathbb{N}$ equal
     to least common multiples of subsets of $A \setminus D(n)$ (with $\mathrm{lcm}(\emptyset) = 1$).
   - *Discrepancy*: For $d \in A \setminus D(n)$, divisibility $d \mid a n$ is equivalent to
     $(d / \gcd(d, n)) \mid a$ rather than $d \mid a$. Taking $A = \{1, 2, 4, 5, 40\}$ and
     $n = 30$, we have $A \setminus D(30) = \{4, 40\}$ with subset least common multiples
     $a \in \{1, 4, 40\}$, for all of which $a n \notin \Pr(A)$, whereas $a = 2$ satisfies
     $60 \in \Pr(A) \setminus \Pr(A \cup \{30\})$ and $A \not\prec (A \cup \{30\})$.
   - *Counterexample*:
     `Papers.arxiv_2405_18225.erratum_remark_3_17_lcm_counterexample`.
   - *Repair*: Testing least common multiples of finite subsets of
     $\{d / \gcd(d, n) : d \in A \setminus D(n)\}$ gives a sharp necessary and sufficient criterion
     (`Papers.arxiv_2405_18225.practicalLe_union_singleton_iff_coprimeQuotientLcm`), which
     specializes to raw subset least common multiples whenever every element of $A \setminus D(n)$
     is coprime to $n$
     (`Papers.arxiv_2405_18225.practicalLe_union_singleton_iff_finset_lcm_of_coprime`).

## Source & Attribution

- **Title**: *On practical sets and $A$-practical numbers*
- **Author(s)**: Andrzej Kukla, Piotr Miska
- **Copyright**: Copyright © 2024 Andrzej Kukla, Piotr Miska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18225 (`arXiv:2405.18225v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Shared carriers**: Builds on `Mathlib` (`ℕ+`, `Finset`, `Polynomial`, `ZMod`, metric spaces,
  cardinals, Dirichlet's theorem on primes in arithmetic progressions), `TauCeti` (natural density
  of prime sets, polynomial discriminants), and `PaperLib`
  (`PaperLib.NumberTheory.PracticalNumbers.Basic`,
  `PaperLib.NumberTheory.PracticalNumbers.Stewart`, and
  `PaperLib.NumberTheory.Chebotarev.Polynomial.FrobeniusDensity`).
- **Open hypothesis**: Hypothesis 4.9 in Section 4.1 (asking whether $\Pr(A) = \Pr(\mathbb{N}_+)$
  forces $A = \mathbb{N}_+$) is an open problem and is recorded as the named `Prop` definition
  `Papers.arxiv_2405_18225.PracticalUnivPreimageHypothesis` rather than assumed or proved.
- **Minor statement discrepancies**: Three locally repairable statement discrepancies in the
  preprint (the empty-set case $A = \emptyset$ in Lemma 2.13 and Remark 2.14, and Remarks 3.16–3.17
  following Theorem 3.15) are documented in `## Formalization Notes` together with formal
  counterexamples in `Errata.lean` and sharp amended statements in `PracticalSets.lean` and
  `APracticalOrder.lean`.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2405_18225` and are re-exported by
`Papers/arxiv_2405_18225.lean`:

| Module | Paper Section | Key Contents |
| --- | --- | --- |
| `PracticalSets.lean` | Sections 1–2 | Stewart's criterion on `ℕ+`, `IsPracticalSet`, `setSum`, First Extension Lemma, finite & infinite Characterization Theorems, Fibonacci & practical-number examples, `IsQuasiPractical` characterization, maximum criterion, Second Extension Lemma, and product closure |
| `APracticalOrder.lean` | Section 3, Subsection 3.1 | `IsAPractical`, `practicalOf`, $D(n)$ / $\gcd$ equivalence, powers-of-$2$ sets, odd-prime criterion, partial order `PracticalLe` (`≺ₚ`), minimal/maximal elements via Zorn's lemma, expansion theorems, $3$-smooth hierarchy & maximality, and removal theorems |
| `ImagePR.lean` | Subsection 4.1 | Non-surjectivity & non-injectivity of $\mathcal{PR}$, classification of $\Pr(A) = \mathbb{N}_+$, cardinality of $\Pr(A)$ (infinite for finite $A$; finite with finite or infinite $A^c$), prime-power downward closure, polynomial image characterization via Frobenius density and Dirichlet's theorem, and `PracticalUnivPreimageHypothesis` |
| `ContinuityPR.lean` | Subsection 4.2 | Prefix independence, ultrametric `symmDiffDist` on `PowerSetSpace`, homeomorphism with `ℕ+ → Bool`, compactness & completeness, optimal $1$-Lipschitz constant, nonexistence of contractive compatible metrics, and continuity / set-theoretic limit compatibility |
| `PeriodicPoints.lean` | Subsection 4.3 | Proper-divisor characterization of $A$-practicality, period-$2$ collapse of all periodic orbits, inductive construction of $2$-periodic pairs, continuum cardinality of $2$-periodic points, and explicit initial segments up to $72$ for $I = \mathbb{N}_+ \setminus \{1\}$ |
| `Errata.lean` | Sections 2–3 (formalization notes) | Formal counterexamples refuting the three literal discrepancies logged in `## Formalization Notes` |

## Verification

Build the full formalization with:

```bash
lake build
```
