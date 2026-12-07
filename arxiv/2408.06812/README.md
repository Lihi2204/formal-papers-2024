# Formalization of *Three Applications of Coverings to Difference Patterns*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas Karam, *Three Applications of Coverings to Difference Patterns*
(`arXiv:2408.06812v1`, 2024; SIAM Journal on Discrete Mathematics, DOI `10.1137/24m1720111`).

## Scope and Verification Status

Every main theorem, proposition, conjecture definition, remark, and proof step in
`main.tex` is formalized completely and proved under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
non-standard axioms.

Five local, repairable discrepancies in the compiled source (two diagonal-entry gaps in
cylinder-lift proofs, a missing $s$-dependence in the literal wording of Theorem 1.11(i), a
Case-2 packing-bound mismatch in the proof of Proposition 3.4, and a small-$m$ family-size
threshold gap in the proof of Theorem 1.10) are formally witnessed by genuine-carrier
counterexamples in `Papers/arxiv_2408_06812/ErrataCounterexamples.lean`, repaired with complete
proofs, and documented in `README.md#formalization-notes`. Background theorems quoted in
Section 1.1 for historical context (Theorems 1.1, 1.3, 1.4: Szemerédi, Bergelson–Leibman, and
density Hales–Jewett) are not invoked in any proof of the paper.

## Source & Attribution

- **Title**: *Three Applications of Coverings to Difference Patterns*
- **Author(s)**: Thomas Karam
- **Copyright**: Copyright © 2024 Thomas Karam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.06812 (`arXiv:2408.06812v1`, 2024); DOI: https://doi.org/10.1137/24m1720111; SIAM Journal on Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

* `PaperLib/Combinatorics/Ramsey/PolynomialDifference.lean`: paper-independent open-conjecture
  `Prop` definitions for multi-degree polynomial density Hales–Jewett (Conjecture 1.2), its
  $k = 2$ specialization (Conjecture 1.5), the polynomial difference conjecture (Conjecture 1.6),
  the square difference conjecture (Conjecture 1.7, via `Combinatorics.PowerDifferenceConjectureAt 2`),
  and the clique difference conjecture on `SimpleGraph (Fin n)` (Conjecture 1.8), together with
  unconditional implications, the $s = 1, d_1 = 1$ Sperner base case, $d_1 = 0$ sharpness, and a
  concrete clique-difference witness.
* `Papers/arxiv_2408_06812/Defs.lean`: finite uniform expectation, variance, probability, and
  Chebyshev's inequality; window and ordered-subset reindexing (`h_I`, `h_{(X, <)}`, `ℱ_I`,
  `𝒞(I, U)`); symmetric tuple sets; multi-degree uniform hypergraphs on
  `TauCeti.UniformHypergraph`; and the statements of Theorem 1.11(i)–(v).
* `Papers/arxiv_2408_06812/Covering.lean`: Section 2 abstract covering identity, cyclic
  interval-difference example, non-transitivity remarks for power differences, generic
  disjoint-window variance and covering engine, Proposition 3.1 (`variance_bound`), Theorem 3.2
  (`first_two_results`, `first_two_results_two_elements`), and multi-degree hypergraph and
  simple-graph covering corollaries.
* `Papers/arxiv_2408_06812/DistanceTwo.lean`: Theorem 1.9 (`distance_two_theorem`,
  `distance_two_theorem_disjoint`, `distance_two_theorem_nested`), Theorem 1.10
  (`corollary_distance_two_general`, `corollary_distance_two_disjoint`,
  `corollary_distance_two_nested`), and the simultaneous Sperner remark
  (`polynomialDifferenceConjectureAt_const_one`).
* `Papers/arxiv_2408_06812/Equivalences.lean`: Theorem 1.11
  (`statements_equivalent_to_polynomial_difference_conjecture`, plus all five pairwise
  equivalences), the repaired deduction `Conjecture 1.7 → Conjecture 1.8`
  (`squareDifferenceConjecture_implies_cliqueDifferenceConjecture`), and the non-universality
  remark for Theorem 1.11(iii) (`no_powerDifferencePair_in_pure_powers`).
* `Papers/arxiv_2408_06812/ModPDefs.lean`: mod-`p` linear forms, supports, induced tensor forms
  `Φ`, product-block collections `𝒞(X_i, U)`, and statement `(S_{p, η})`.
* `Papers/arxiv_2408_06812/ModPPrep.lean`: Fourier proof of Proposition 3.3
  (`small_support_or_approx_uniform`), prime-modulus Erdős–Ginzburg–Ziv theorem via
  Chevalley–Warning (`exists_card_eq_prime_sum_eq_zero`), and greedy zero-sum block extraction.
* `Papers/arxiv_2408_06812/ModPForms.lean`: Proposition 3.4 (`three_properties`), Proposition 3.5
  (`density_increment`), and Theorem 1.12 (`powerDifferenceConjecture_iff_quasirandomModPStmt`,
  `no_remarkable_mod_p_forms_reduction`).
* `Papers/arxiv_2408_06812/ErrataCounterexamples.lean`: five formal counterexamples witnessing
  the compiled source discrepancies logged in `README.md#formalization-notes`.
* `Papers/arxiv_2408_06812.lean`: top-level umbrella re-exporting all paper modules.

## Paper-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration |
| --- | --- |
| Conjecture 1.2 (`L117`) | `Combinatorics.MultiDegreePolyDHJConjecture` |
| Conjecture 1.5 (`L145`) | `Combinatorics.MultiDegreePolyDHJTwoConjecture` |
| Conjecture 1.6 (`L154`) | `Combinatorics.PolynomialDifferenceConjecture` |
| Conjecture 1.7 (`L162`) | `Combinatorics.SquareDifferenceConjecture` |
| Conjecture 1.8 (`L170`) | `Combinatorics.CliqueDifferenceConjecture` |
| Conjecture 1.7 → 1.8 (`L178`) | `Papers.arxiv_2408_06812.squareDifferenceConjecture_implies_cliqueDifferenceConjecture` |
| Theorem 1.9 (`L194`) | `Papers.arxiv_2408_06812.distance_two_theorem`, `distance_two_theorem_disjoint`, `distance_two_theorem_nested` |
| Theorem 1.10 (`L199`) | `Papers.arxiv_2408_06812.corollary_distance_two_general`, `corollary_distance_two_disjoint`, `corollary_distance_two_nested` |
| Simultaneous Sperner remark (`L206`) | `Papers.arxiv_2408_06812.polynomialDifferenceConjectureAt_const_one` |
| Theorem 1.11 (`L214`) | `Papers.arxiv_2408_06812.statements_equivalent_to_polynomial_difference_conjecture` |
| Non-universality remark (`L236`) | `Papers.arxiv_2408_06812.no_powerDifferencePair_in_pure_powers` |
| Theorem 1.12 (`L269`) | `Papers.arxiv_2408_06812.no_remarkable_mod_p_forms_reduction`, `powerDifferenceConjecture_iff_quasirandomModPStmt` |
| Section 2 covering identity (`L299`) | `Papers.arxiv_2408_06812.covering_avg_density_eq` |
| Section 2 cyclic interval example (`L305`) | `Papers.arxiv_2408_06812.exists_cyclic_interval_symmDiff` |
| Section 2 non-transitivity (`L308`) | `Papers.arxiv_2408_06812.not_exists_power_symmDiff_of_pair`, `not_exists_power_sdiff_of_chain` |
| Proposition 3.1 (`L358`) | `Papers.arxiv_2408_06812.variance_bound` |
| Theorem 3.2 (`L367`) | `Papers.arxiv_2408_06812.first_two_results`, `first_two_results_two_elements` |
| Proposition 3.3 (`L445`) | `Papers.arxiv_2408_06812.small_support_or_approx_uniform` |
| Proposition 3.4 (`L455`) | `Papers.arxiv_2408_06812.three_properties` |
| Proposition 3.5 (`L487`) | `Papers.arxiv_2408_06812.density_increment` |

## Formalization Notes

Source: Thomas Karam, *Three Applications of Coverings to Difference Patterns*,
`arXiv:2408.06812v1` (2024; SIAM Journal on Discrete Mathematics, DOI `10.1137/24m1720111`).
All line citations refer to `main.tex`.

Every discrepancy below is a local, repairable discrepancy in a compiled statement or proof step:
all main theorems of the paper hold and are proved under standard Lean axioms. Formal
counterexamples witnessing each discrepancy live in
`Papers/arxiv_2408_06812/ErrataCounterexamples.lean`.

### 1. Cylinder-lift argument for Conjecture 1.7 → Conjecture 1.8 (`main.tex:178`)

* **Compiled source claim**: Section 1.1 (`main.tex:178`) argues that Conjecture 1.7 (square
  difference conjecture) implies Conjecture 1.8 (clique difference conjecture) by lifting a dense
  family $\mathcal{G}$ of simple graphs on $[n]$ to the cylinder family
  $\mathcal{A} = \{A \subseteq [n]^2 : A(x,y) = \mathbf{1}_{\{x,y\} \in E(G)} \text{ for } 1 \le x < y \le n \text{ for some } G \in \mathcal{G}\}$
  and restricting a square difference pair $(A, B) \in \mathcal{A}^2$ to the strictly upper
  triangular pairs $\{(x,y) : 1 \le x < y \le n\}$.
* **Discrepancy**: Because membership in $\mathcal{A}$ places no restriction on diagonal entries
  $(x,x)$, any singleton $S = \{v\}$ yields a square difference pair $(A, A \cup \{(v,v)\})$ in
  $\mathcal{A}$ whose restrictions to $\{(x,y) : x < y\}$ are identical ($H = G$), failing to
  produce a pair of *distinct* graphs in $\mathcal{G}$.
* **Formal counterexample**:
  `Papers.arxiv_2408_06812.cylinder_lift_square_diff_counterexample` proves that for every
  $n \ge 1$ and every nonempty family $\mathcal{G}$ of simple graphs on `Fin n`, the cylinder
  lift contains a square difference pair $(A, B)$ with `projGraph A = projGraph B`.
* **Repair**: `Papers.arxiv_2408_06812.squareDifferenceConjecture_implies_cliqueDifferenceConjecture`
  proves the implication `SquareDifferenceConjecture → CliqueDifferenceConjecture` by first
  passing to symmetric subsets (`powerDifferenceConjectureAt_implies_symmetric`), embedding
  symmetric subsets of $[m]^2$ into loopless simple graphs on $[2m]$ via $2$-vertex blow-ups
  (so diagonal entries $(x, x)$ become cross-edges between the two copies of $x$), and applying
  the simple-graph covering theorem (`covering_simpleGraph`).

### 2. Cylinder-lift argument for Conjecture 1.6 → Theorem 1.11(v) (`main.tex:430`)

* **Compiled source claim**: In the proof of Theorem 1.11 (`main.tex:430`), the forward
  implication from Conjecture 1.6 to item (v) lifts a dense family $\mathcal{G}$ of multi-degree
  uniform hypergraphs to the cylinder family $\mathcal{A}$ determined on strictly increasing
  tuples $T_j = \{(x_1, \dots, x_{d_j}) : x_1 < \dots < x_{d_j}\}$ and restricts a polynomial
  difference pair $(A, B) \in \mathcal{A}^2$ back to $T_j$.
* **Discrepancy**: When all degrees satisfy $d_j \ge 2$, the strictly increasing loci $T_j$
  contain no constant tuples $(v, \dots, v)$. Taking $S = \{v\}$ gives a polynomial difference
  pair $(A, A \cup (\{v\}^{d_1} \sqcup \dots \sqcup \{v\}^{d_s}))$ in $\mathcal{A}$ with identical
  hypergraph projections.
* **Formal counterexample**:
  `Papers.arxiv_2408_06812.cylinder_lift_hypergraph_counterexample` proves that for every
  $s \ge 1$, $n \ge 1$, degrees $d_i \ge 2$, and nonempty family $\mathcal{G}$ of multi-degree
  uniform hypergraphs on `Fin n`, the cylinder lift contains a polynomial difference pair
  $(A, B)$ with `projMultiHypergraph A = projMultiHypergraph B`.
* **Repair**: `Papers.arxiv_2408_06812.polynomialDifferenceConjecture_iff_multiHypergraph`
  proves the forward implication via componentwise-symmetric subsets, $D$-vertex blow-up
  hypergraphs ($D = \max_i d_i$), and the multi-degree uniform hypergraph covering theorem
  (`covering_multiHypergraph`).

### 3. Quantifier dependency in Theorem 1.11(i) (`main.tex:218`)

* **Compiled source claim**: Theorem 1.11(i) (`main.tex:218`) states: "Let $s, d$ be positive
  integers and let $\delta > 0$. Then, for $n$ large enough depending on $d$ and $\delta$ only,
  every subset $\mathcal{A}$ of $\mathcal{P}([n]^d \cup \dots \cup [n]^d)$ that has density at
  least $\delta$ contains a pair $(A, B)$ ... with all disjoint unions taken over $s$ copies."
* **Discrepancy**: Literally read, $N$ depends on $d$ and $\delta$ independently of $s$. This is
  false even for $d = 1$ and $\delta = 1/2$: for any $n \ge 1$, taking $s = n + 1$ and letting
  $\mathcal{A}$ be the family of subsets covering every coordinate $x \in [n]$ in at least one of
  the $s$ copies gives density $\ge 1 - n \cdot 2^{-s} \ge 1/2$, while no pair $(A, B)$ in
  $\mathcal{A}$ can satisfy $B \setminus A = S \sqcup \dots \sqcup S$ for nonempty $S$.
* **Formal counterexample**:
  `Papers.arxiv_2408_06812.not_equalDegreePolyDiffLiteralStmt` refutes the literal quantifier
  order (`EqualDegreePolyDiffLiteralStmt`).
* **Repair**: Allowing the threshold $N$ to depend on $s, d, \delta$ (`EqualDegreePolyDiffStmt`,
  matching the proof at `main.tex:416, 420`) yields the full equivalence in
  `Papers.arxiv_2408_06812.statements_equivalent_to_polynomial_difference_conjecture`.

### 4. Block-count bound in Case 2 of the proof of Proposition 3.4 (`main.tex:457, 476`)

* **Compiled source claim**: Proposition 3.4 (`main.tex:457`) asserts the existence of $t$
  disjoint $m$-tuples of equal-sized zero-sum blocks $X_{i,j} \subseteq [n]$ of common size
  $\sigma \le p$ with $t \ge n / (pm) - 2$. In Case 2 ($|Z(\phi)| \ge n/2 + 1$), the proof
  (`main.tex:476`) restricts the packing to a subset $Y \subseteq Z(\phi)$ with
  $n/4 \le |Y| \le 3n/8$, packing $t m$ disjoint blocks of size $p$ inside $Y$.
* **Discrepancy**: Any packing of $t m$ disjoint blocks of size $p$ inside a set $Y$ of size at
  most $3n/8$ satisfies $t \le \frac{3n}{8pm}$, which is strictly smaller than
  $\frac{n}{pm} - 2$ whenever $16 p m < 5 n$.
* **Formal counterexample**:
  `Papers.arxiv_2408_06812.prop_three_properties_case2_bound_counterexample` proves that
  $|Y| \le (3/8) n$ and $t m p \le |Y|$ force $t < n/(pm) - 2$ whenever $16 p m < 5 n$.
* **Repair**: Proposition 3.4 itself holds verbatim with the exact stated bound
  $t \ge n/(pm) - 2$. `Papers.arxiv_2408_06812.three_properties` proves it directly by
  extracting zero-sum blocks of size $p$ across all of $[n]$ via the prime-modulus
  Erdős–Ginzburg–Ziv theorem (`exists_card_eq_prime_sum_eq_zero`, proved from Chevalley–Warning)
  and noting that for each individual $i \in [t]$, the support outside $X_i$ still satisfies
  $|Z(\phi) \setminus X_i| \ge |Z(\phi)| - pm > n/2 - pm$, so both $t \ge n/(pm) - 2$ and the
  distribution-approximation bound hold simultaneously.

### 5. Family-size threshold in the proof of Theorem 1.10 (`main.tex:403`)

* **Compiled source claim**: The proof of Theorem 1.10 (`main.tex:403`) invokes Theorem 1.9
  directly with $\mathcal{F} = \{S^{d_1} \sqcup \dots \sqcup S^{d_s} : S \subseteq [m]\}$,
  $\mathcal{F} = \{S^{d_1} \sqcup \dots \sqcup S^{d_s} : S \subseteq [2m], |S| = m\}$, and
  $\mathcal{F} = \{[t]^{d_1} \sqcup \dots \sqcup [t]^{d_s} : t \in [m]\}$.
* **Discrepancy**: Theorem 1.9 requires $|\mathcal{F}| \ge 4 \delta^{-1}$. For fixed $m$ and
  small $\delta > 0$, all three families have cardinalities $2^m$, $\binom{2m}{m}$, and $m$,
  which can be strictly smaller than $4 \delta^{-1}$ (for example, $m = 1$, $\delta = 1/4$ gives
  $2, 2, 1 < 16$).
* **Formal counterexample**:
  `Papers.arxiv_2408_06812.thm_corollary_distance_two_proof_card_counterexample` verifies that
  for $m = 1$ and $\delta = 1/4$, all three families have cardinality strictly below
  $4 \delta^{-1} = 16$.
* **Repair**: Theorem 1.10 holds verbatim as stated. In `Papers/arxiv_2408_06812/DistanceTwo.lean`,
  we enlarge the auxiliary window size to $M = \max(m, \lceil 4 \delta^{-1} \rceil + 1)$ for the
  general and nested parts, and $M = (m - 1) + (\lceil 4 \delta^{-1} \rceil + 1)$ (using subsets
  of $[M]$ of size $m$) for the disjoint size-$m$ part, ensuring $|\mathcal{F}| \ge 4 \delta^{-1}$
  for all $m \ge 1$ and $\delta > 0$.
