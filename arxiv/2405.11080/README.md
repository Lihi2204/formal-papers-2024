# Unboundedness of Irreducible Decompositions of Numerical Semigroups (`arXiv:2405.11080v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tristram Bogart and Seyed Amin Seyed Fakhari, *Unboundedness of irreducible decompositions of numerical semigroups*, `arXiv:2405.11080v1` (*Communications in Algebra*, DOI `10.1080/00927872.2024.2409325`).

## Formalization Notes

All theorem, lemma, and corollary statements in Tristram Bogart and Seyed Amin Seyed Fakhari, *Unboundedness of irreducible decompositions of numerical semigroups* (`arXiv:2405.11080v1`), hold as stated and are formalized under standard Lean axioms without modification. Below we record one intermediate proof-step discrepancy in the proof of Theorem 2.2 together with its repair.

### 1. Proof Step in Theorem 2.2 (`thm:lowmultiplicity`, `main.tex`, line 301, `arXiv:2405.11080v1`)

- **Source location**: Section 2, Proof of Theorem 2.2 (`thm:lowmultiplicity`), `main.tex`, line 301 (`arXiv:2405.11080v1`).
- **Statement in the proof**: For $k \ge 2$ with smallest prime divisor $d$, $n \ge k^2 - 1$ with $k \nmid (n - 1)$, and $S_{k,n} = \langle k, n, n + 1, \dots, n + k - 1 \rangle$, the proof fixes $1 \le i \le d - 1$ and asserts:
  > *"Any irreducible decomposition of $S_{k,n}$ includes at least one irreducible $I_i \supset S_{k,n}$ such that $n - i$ is a gap of $I$."*
- **Explanation**: The hypotheses $n \ge k^2 - 1$ and $k \nmid (n - 1)$ exclude $k \mid (n - 1)$ ($i = 1$), but when $d \ge 3$ they allow $k$ to divide $n - i$ for a single index $i \in \{2, \dots, d - 1\}$. Whenever $k \mid (n - i)$, the integer $n - i$ is a multiple of $k$ and therefore belongs to $S_{k,n}$, hence belongs to every over-semigroup $I \supseteq S_{k,n}$ and cannot be a gap of any component in an irreducible decomposition of $S_{k,n}$. (In addition, line 295 in the proof of Lemma 2.3 writes $F(I) = n - 1 \ge k^2 - 2$ where $F(I) = n - j \ge k^2 - k + 1$ is intended; the inequality $F(I) > k^2 - 2k$ holds either way.)
- **Counterexample to the intermediate step**: At $(k, d, n, i) = (3, 3, 8, 2)$, all hypotheses of Theorem 2.2 hold ($3 \ge 2$, the smallest prime divisor of $3$ is $3$, $8 \ge 3^2 - 1$, $3 \nmid (8 - 1)$, and $2 \in \{1, 2\}$), yet $8 - 2 = 6 = 2 \cdot 3 \in S_{3,8}$. Formalized in `Papers.arxiv_2405_11080.lowMultSemigroup_three_eight_proof_step_counterexample` (`Papers/arxiv-2405.11080/LowMultiplicity.lean`).
- **Amended proof and theorem**: Extending Lemma 2.3 (`irredgap`) from $i \in \{1, \dots, d - 1\}$ to $i \in \{1, \dots, d\}$ when $k \ge 3$ (`Papers.arxiv_2405_11080.numericalFrobenius_eq_of_irred_over_lowMultSemigroup_of_le_minFac`) supplies the replacement index $i = d$: because $1 \le d - j \le d - 1 < d$ is still coprime to $k$ and $F(\langle d - j, k \rangle) \le (k - 1)k - (k - 1) - k = k^2 - 2k - 1 < k^2 - k \le n - j = F(I)$, any irreducible $I \supseteq S_{k,n}$ excluding $n - i$ ($1 \le i \le d$) satisfies $F(I) = n - i$. Among the $d$ consecutive integers $n - d, \dots, n - 1$, at most one is divisible by $k$ (since $d \le k$), so at least $d - 1$ of them are gaps of $S_{k,n}$, yielding at least $d - 1$ distinct irreducible components in every irreducible decomposition of $S_{k,n}$ (`Papers.arxiv_2405_11080.card_ge_of_isIrreducibleDecomp_lowMultSemigroup`).

## Source & Attribution

- **Title**: *Unboundedness of irreducible decompositions of numerical semigroups*
- **Author(s)**: Tristram Bogart, Seyed Amin Seyed Fakhari
- **Copyright**: Copyright © 2024 Tristram Bogart, Seyed Amin Seyed Fakhari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11080 (`arXiv:2405.11080v1`); DOI: https://doi.org/10.1080/00927872.2024.2409325; Communications in Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, and corollary in `arXiv:2405.11080v1` is formalized on additive submonoids `AddSubmonoid ℕ` inside `namespace Papers.arxiv_2405_11080` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external `megatheorem`s or open-conjecture hypotheses are used, and no sections of the paper are omitted.

The paper gives a negative answer to a question of Delgado, García-Sánchez, and Rosales asking whether there exists a uniform integer bound $N$ such that every numerical semigroup admits an irreducible decomposition into at most $N$ irreducible numerical semigroups. Two contrasting infinite families of numerical semigroups are constructed whose minimum irreducible decomposition numbers are unbounded:

1. **Low-multiplicity semigroups** $S_{k,n} = \langle k, n, n + 1, \dots, n + k - 1 \rangle$ for $k \ge 2$ and $n \ge k^2 - 1$ with $k \nmid (n - 1)$, which have multiplicity $k$, Frobenius number $n - 1$, and require at least $d - 1$ irreducible components where $d$ is the smallest prime divisor of $k$ (attaining exact minimum component count $p - 1$ when $k = p$ is prime and $n = p^2$).
2. **Maximal-multiplicity tail semigroups** $S_n = \{0\} \cup \{n + 1, n + 2, \dots\}$, which have Frobenius number $n$, multiplicity $n + 1$, and require arbitrarily many irreducible components for suitably divisible $n$ constructed from the recursion $a_1 = 1$, $a_i = a_{i - 1}! + a_{i - 1}$.

## Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`sec:intro`): numerical semigroups, minimal generating sets, multiplicity, and negative answer to Delgado–García-Sánchez–Rosales | [`Defs.lean`](Papers/arxiv_2405_11080/Defs.lean), [`TailSemigroup.lean`](Papers/arxiv_2405_11080/TailSemigroup.lean), `PaperLib/NumberTheory/NumericalSemigroup/IrreducibleDecomp.lean` | `isLeast_minimalGenerators_setOf_closure_eq`, `isLeast_minimalGenerators_numericalMultiplicity`, `numericalMultiplicity_le_numericalFrobenius_add_one`, `AddSubmonoid.exists_isIrreducibleDecomp`, `not_exists_bound_isIrreducibleDecomp_card`, `not_exists_int_bound_isIrreducibleDecomp_card` |
| Section 2 (`sec:constructions`): symmetry, pseudo-symmetry, pseudo-Frobenius numbers, and Theorem 2.1 (`bounds`) | [`Defs.lean`](Papers/arxiv_2405_11080/Defs.lean), `PaperLib/NumberTheory/NumericalSemigroup/Irreducible.lean`, `PaperLib/NumberTheory/NumericalSemigroup/IrreducibleDecomp.lean` | `isSymmetricNumerical_iff_odd_numericalFrobenius`, `isIrreducibleNumerical_iff_symmetric_or_pseudoSymmetric`, `rosalesBrancoTupleBound`, `exists_isIrreducibleDecomp_card_le_of_range_bigPseudoFrobenius`, `rosalesBrancoTupleBound_eq_rosalesBrancoLowerBound`, `rosalesBrancoTupleBound_le_card_of_isIrreducibleDecomp` |
| Section 2 (`sec:constructions`): Theorem 2.2 (`thm:lowmultiplicity`), Lemma 2.3 (`irredgap`), and Corollary 2.4 | [`Defs.lean`](Papers/arxiv_2405_11080/Defs.lean), [`LowMultiplicity.lean`](Papers/arxiv_2405_11080/LowMultiplicity.lean) | `lowMultSemigroup`, `numericalFrobenius_lowMultSemigroup`, `numericalFrobenius_eq_of_irred_over_lowMultSemigroup`, `numericalFrobenius_eq_of_irred_over_lowMultSemigroup_of_le_minFac`, `card_ge_of_isIrreducibleDecomp_lowMultSemigroup`, `pred_minFac_le_irredDecompNumber_lowMultSemigroup`, `primeSquareSemigroup`, `irredDecompNumber_primeSquareSemigroup`, `isLeast_card_isIrreducibleDecomp_primeSquareSemigroup`, `exists_primeSquareSemigroup_irredDecompNumber_gt` |
| Section 2 (`sec:constructions`): Theorem 2.5 (tail semigroups and factorial shift recursion) | [`TailSemigroup.lean`](Papers/arxiv_2405_11080/TailSemigroup.lean) | `tailNumericalSemigroup`, `pseudoFrobenius_tailNumericalSemigroup`, `bigPseudoFrobenius_tailNumericalSemigroup`, `factorialShiftSeq`, `irredFrobeniusCandidates_tailNumericalSemigroup_factorialShiftSeq`, `le_rosalesBrancoLowerBound_tailNumericalSemigroup`, `exists_tailNumericalSemigroup_card_isIrreducibleDecomp_ge`, `exists_tailNumericalSemigroup_card_isIrreducibleDecomp_ge_int`, `exists_tailNumericalSemigroup_irredDecompNumber_ge` |
| Umbrella export | [`../arxiv-2405.11080.lean`](Papers/arxiv_2405_11080/) | Re-exports `Defs`, `LowMultiplicity`, and `TailSemigroup`. |
