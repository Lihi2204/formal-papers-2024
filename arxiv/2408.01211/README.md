# Descents and Inversions in Powers of Permutations (`arXiv:2408.01211v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Descents and inversions in powers of permutations* by Stijn Cambie and Jun Yan (`arXiv:2408.01211v2`, `math.CO`, 2024).

## Formalization Notes

- **Zero-indexed permutations on `Fin n`**: The source paper indexes permutations in $\mathcal{S}_n$ by $\{1, \ldots, n\}$, whereas the formalization uses canonical `Equiv.Perm (Fin n)` with `0`-indexed elements $0, \ldots, n - 1$. Under this shift, boundary conditions $\pi(1) \neq 1$ and $\pi(n) \neq n$ translate to `π 0 ≠ 0` and `π (Fin.last m) ≠ Fin.last m` (for $n = m + 1$), cyclic shifts $i \mapsto i + s \pmod{n}$ translate to `x ↦ x + s` on `Fin n` (and powers of `Equiv.Perm.finRotate n`), and the decreasing permutation $i \mapsto n + 1 - i$ translates to `Fin.revPerm`.
- **Canonical permutation statistics & arithmetic functions**: Descents and ascents use `Equiv.Perm.descentCount` and `Equiv.Perm.ascentCount` from `PaperLib.Combinatorics.Derangements.Excedance`; the divisor count $\tau(k)$ and divisor sum $\sigma(k)$ use Mathlib's `ArithmeticFunction.sigma 0 k` and `ArithmeticFunction.sigma 1 k`; and the $2$-adic valuation $\nu_2(k)$ uses `padicValNat 2 k`.
- **Note on line 209 typo in the source proof**: In the proof of Lemma 2.5 (`main.tex`, line 209), the intermediate display prints $\tau^2(k)(n-2)+(\sigma(k)-\tau(k))(n-2)!$ with a missing factorial on the first $(n-2)$, immediately followed by the intended expression $(\tau^2(k)-\tau(k)+\sigma(k))(n-2)!$. Both the lemma statement and its proof are formalized accurately in `ExpectationLemmas.lean`.

## Source & Attribution

- **Title**: *Descents and inversions in powers of permutations*
- **Author(s)**: Stijn Cambie, Jun Yan
- **Copyright**: Copyright © 2024 Stijn Cambie, Jun Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01211 (`arXiv:2408.01211v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable theorem, proposition, lemma, claim, remark, and concrete example across Sections 1–3 of `arXiv:2408.01211v2` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero imported megatheorems, and zero `sorry`s:

- **Section 1 & Section 2 (Expected descents and inversions in $\pi^k$)**:
  - Exact pair-image counts in $\mathfrak{S}_n$ for $\pi^k(i) = x$ and $\pi^k(j) = y$ across all seven incidence types: the symmetry lemmas (Lemma 2.1, Lemma 2.2), the Type-1 formula (`line 147`), and the four exact divisor-function formulas (Lemmas 2.3–2.6).
  - Explicit rational formulas for the expected numbers of descents (Theorem 1.1) and inversions (Theorem 1.2) in $\pi^k$ over $\pi \in \mathfrak{S}_n$ for $k \ge 1$ and $n \ge 2k + 1$.
  - Extension of the descent expectation formula to the weaker lower bound $n \ge k + \ell(k)$ where $\ell(k)$ is the largest proper divisor of $k$ (`lines 286–287`), odd-prime simplifications (`line 284`), and confirmation of Archer–Geary Conjecture 6.1 for $k = 2, 3$ (`line 81`).
- **Section 1 & Section 3.1 (Grassmannian permutations whose powers remain Grassmannian)**:
  - Structural induction for Grassmannian permutations with matching boundary values (Lemma 3.1), non-fixity of endpoints for $\pi^k$ (Claim 3.2), and classification of Grassmannian permutations $\pi \in \mathfrak{S}_n$ with $\pi(1) \neq 1$, $\pi(n) \neq n$, and $\mathrm{des}(\pi^k) = 1$ ($k \ge 3$) as either cyclic shifts or $(k-1)$-th roots of the identity (Theorem 1.3).
- **Section 1 & Section 3.2 (Grassmannian $k$-th roots of the identity)**:
  - Complete proof of Gessel–Reutenauer Theorem 9.4 (Lemma 3.3) enumerating full $n$-cycles with a unique descent at position $i$, and the Möbius-inversion formula $N_n = \frac{1}{n}\sum_{d \mid n,\, d \neq n} \mu(d)(2^{n/d} - 2)$ for Grassmannian $n$-cycles (Lemma 3.4) in `PaperLib.Combinatorics.Derangements.GrassmannianCycle`.
  - Existence (Lemma 3.5) and uniqueness (Lemma 3.7) of relative-order shuffles composing Grassmannian cycles without fixed points, together with the paper's two worked examples (`lines 454–456` and `lines 470–473`).
  - Bijection between Grassmannian $k$-th roots of the identity in $\mathfrak{S}_n$ without fixed endpoints and non-negative integer solutions to $\sum_{d \in \mathcal{D}_k} d \sum_{i=1}^{N_d} x_{d,i} = n$, plus the binomial prime specialization for $k = p$ (Theorem 1.4).
- **Section 1 (Permutations whose $k$-th powers achieve maximum descent count)**:
  - Equivalence $\mathrm{des}(\sigma) = n - 1 \iff \sigma = \mathrm{rev}$ and exact enumeration of $\pi \in \mathfrak{S}_n$ with $\pi^k = \mathrm{rev}$ (Theorem 1.5, `lines 112–116`), the modular vanishing criterion $n \not\equiv 0, 1 \pmod{2^{\nu_2(k) + 1}}$ (`line 125`), and small-$n$ evaluations.

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Umbrella | [`Papers/arxiv-2408.01211.lean`](Papers/arxiv_2408_01211/) | Re-exports all paper modules below in `namespace Papers.arxiv_2408_01211` |
| Section 2 (Lemmas 2.1–2.2, divisor identities) | [`ExpectationDivisors.lean`](Papers/arxiv_2408_01211/ExpectationDivisors.lean) | `inversionCount`, `nonInversionCount`, `oddDivisorCount`, `largestProperDivisor`, `two_dvd_divisorCombination_int`, `card_pow_pair_eq_independent`, `card_often_half_descent_eq_ascent` |
| Section 2 (orbit-preserving enumeration kernels) | [`ExpectationKernels.lean`](Papers/arxiv_2408_01211/ExpectationKernels.lean) | `card_perm_minimalPeriod_and_pow_eq`, `card_perm_not_sameCycle_minimalPeriod`, `card_perm_not_sameCycle_minimalPeriod_and_pow_eq`, `card_perm_minimalPeriod_and_two_pow_eq` |
| Section 2 (Lemmas 2.3–2.6, line 147, lines 286–287) | [`ExpectationLemmas.lean`](Papers/arxiv_2408_01211/ExpectationLemmas.lean) | `card_pow_pair_eq_itoi_int`, `card_pow_pair_eq_itoj_int`, `card_pow_pair_eq_ijfixed_int`, `card_pow_pair_eq_ijexchange`, `card_pow_pair_eq_typeOne_int`, `card_pow_pair_ijfixed_sub_ijexchange_of_le_add_largestProperDivisor` |
| Section 1 & Section 2 (Theorems 1.1 & 1.2, lines 70–82, 226–288) | [`Expectation.lean`](Papers/arxiv_2408_01211/Expectation.lean) | `expected_descentCount_pow`, `expected_inversionCount_pow`, `expected_descentCount_pow_of_le_add_largestProperDivisor`, `expected_descentCount_pow_odd_prime`, `expected_inversionCount_pow_odd_prime`, `expected_descentCount_pow_two`, `expected_descentCount_pow_three` |
| Section 1 & Section 3.1 (Theorem 1.3, Lemma 3.1, Claim 3.2) | [`TwiceGrassmannian.lean`](Papers/arxiv_2408_01211/TwiceGrassmannian.lean) | `pow_sub_one_eq_one_of_grassmannian`, `pow_zero_ne_and_pow_last_ne`, `twiceGrassmannian`, `twiceGrassmannian_finRotate`, `twiceGrassmannian_of_one_le`, `twiceGrassmannian_finRotate_of_one_le` |
| Section 3.2 (Lemmas 3.3–3.4 — reusable library leaf) | [`PaperLib/Combinatorics/Derangements/GrassmannianCycle.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Derangements/GrassmannianCycle.lean) | `Equiv.Perm.card_isFullCycle_unique_descentAt`, `Equiv.Perm.grassmannianCycleCount`, `Equiv.Perm.grassmannianCycleCount_eq_rat`, `Equiv.Perm.grassmannianCycleCount_prime` |
| Section 3.2 (Lemmas 3.4–3.5, Example line 454) | [`GrassmannianRootsCompose.lean`](Papers/arxiv_2408_01211/GrassmannianRootsCompose.lean) | `grassmannianCycleCount_eq_rat`, `exists_grassmannian_shuffle`, `exists_grassmannian_partition`, `example_composition_three_five` |
| Section 3.2 (order-preserving cycle restriction & forward map) | [`GrassmannianRootsRestrict.lean`](Papers/arxiv_2408_01211/GrassmannianRootsRestrict.lean) | `grassmannianRootFinset`, `grassmannianCycleFinset`, `grassmannianRootSolFinset`, `restrictPerm`, `rootToSol` |
| Section 3.2 (iterative cycle composition & right inverse) | [`GrassmannianRootsComposeList.lean`](Papers/arxiv_2408_01211/GrassmannianRootsComposeList.lean) | `solToRoot`, `rootToSol_solToRoot` |
| Section 3.2 (Lemma 3.7, Example line 470) | [`GrassmannianRootsUnique.lean`](Papers/arxiv_2408_01211/GrassmannianRootsUnique.lean) | `determined_order_same_or_swap`, `determined_order`, `example_noncycle_block_swap` |
| Section 1 & Section 3.2 (Theorem 1.4) | [`GrassmannianRoots.lean`](Papers/arxiv_2408_01211/GrassmannianRoots.lean) | `rootToSol_injective`, `grassmannianRootEquivSol`, `card_grassmannianRoot_eq_card_solutions`, `card_grassmannianRoot_prime` |
| Section 1 (Theorem 1.5, lines 112–125) | [`MaxDescentPowers.lean`](Papers/arxiv_2408_01211/MaxDescentPowers.lean) | `sameValDivisors`, `revPowerConfigs`, `card_pow_eq_revPerm`, `card_pow_descentCount_eq_pred`, `card_pow_eq_revPerm_eq_zero_of_not_mod`, `card_pow_two_four_eq_two`, `card_pow_two_six_eq_zero` |
