# On the Diameter of a Super-Order-Commuting Graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Janko Bračič and Bojan Kuzma, *"On the diameter of a super-order-commuting
graph"*, *Discrete Mathematics* (2025), formalized from `arXiv:2401.14335v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source formalized: Janko Bračič and Bojan Kuzma, *"On the diameter of a super-order-commuting
graph"*, `arXiv:2401.14335v1` (`main.tex`).

### 1. Table 1 (`\label{Tab:1}`, `main.tex:278`): Printed Value of $S_{4, 3}(14)$

In Table 1 (`\label{Tab:1}`, `main.tex:278`), the partial sum
$S_{4, 3}(14)$ of the first $14$ primes congruent to $3$ modulo $4$ is printed as `656`. Since
$S_{4, 3}(13) = 543$ and $q_{4, 3}(14) = 103$, the true partial sum is
$S_{4, 3}(13) + q_{4, 3}(14) = 543 + 103 = 646$, as corroborated by the adjacent cell
$S_{4, 3}(15) = 646 + 107 = 753$. The value $S_{4, 3}(14)$ is unused in the paper's subsequent
proofs.

In the formalization, `s43Table` in `Papers/arxiv_2401_14335/PrimesModFour.lean` records the
corrected value `646` at $n = 14$, and `Papers.arxiv_2401_14335.primeModPartialSum_four_three_fourteen`
proves `primeModPartialSum 4 3 14 = 646 ∧ primeModPartialSum 4 3 14 ≠ 656` under standard Lean
axioms.

## Source & Attribution

- **Title**: *On the diameter of a super-order-commuting graph*
- **Author(s)**: Janko Bračič, Bojan Kuzma
- **Copyright**: Copyright © 2025 Janko Bračič, Bojan Kuzma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14335 (`arXiv:2401.14335v1`, formalized version `arXiv:2401.14335v1`); *Discrete Mathematics* (2025); DOI: https://doi.org/10.1016/j.disc.2024.114385
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every proposition, lemma, theorem, corollary, and finite prime-sum table in `arXiv:2401.14335v1` is
formalized inside `namespace Papers.arxiv_2401_14335` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms or unproved hypotheses. Both cited
external results — Dalal, Mukherjee, and Patra's characterization of connected reduced
order-super-commuting graphs of symmetric groups (*Discrete Mathematics* **347** (2024), 113728)
and the existence of primes congruent to $1$ and $3$ modulo $4$ in every doubling interval
$(x, 2x]$ for $x \ge 7$ — are proved from scratch in reusable library modules under standard Lean
axioms. One typographical entry in Table 1 (`S_{4, 3}(14) = 656` for `646`) is certified and
corrected by `primeModPartialSum_four_three_fourteen`; see `## Formalization Notes`.

## Mathematical Summary

For a group $\mathcal{G}$, the *order-super-commuting graph* $\Delta^o(\mathcal{G})$
(`Group.orderSuperCommutingGraph`) is the simple graph on $\mathcal{G}$ in which distinct elements
$x \neq y$ are adjacent whenever there exist commuting elements $u, v \in \mathcal{G}$ with
$|u| = |x|$ and $|v| = |y|$. Removing all dominant (universal) vertices yields the *reduced graph*
$\Delta^o(\mathcal{G})^\ast$ (`Group.reducedOrderSuperCommutingGraph`).

For the symmetric group $\mathcal{S}_n$ (`Equiv.Perm (Fin n)`) on $n \ge 4$ letters:

1. The identity is the unique dominant (universal) vertex of $\Delta^o(\mathcal{S}_n)$
   (`SimpleGraph.IsUniversal`), and the reduced graph $\Delta^o(\mathcal{S}_n)^\ast$ is connected
   if and only if neither $n$ nor $n - 1$ is prime, in which case
   $\mathrm{diam}\,\Delta^o(\mathcal{S}_n)^\ast \le 3$.
2. Generating polynomials $f_n(X) = \prod_{i < n} (1 + X^{q_i}) \in \mathbb{N}[X]$ together with
   Bertrand's postulate modulo $4$ on $(x, 2x]$ ($x \ge 7$) show that every integer $m \ge 122$ is
   a sum of distinct primes congruent to $1$ modulo $4$ and every integer $m \ge 56$ is a sum of
   distinct primes congruent to $3$ modulo $4$; in particular, both prime residue classes modulo
   $4$ form Erdős–Lewin $d$-complete sequences.
3. Combining Corollary 2.6 ($m \ge 122$) with the $66$ decompositions of Table 2 and the $36$
   decompositions of Table 3 shows that every positive integer outside
   $\{1, \dots, 15, 17, 21, 25, 27\}$ is representable in two ways as sums of disjoint nonempty
   sets of odd primes, which together with the six remaining composite cases
   $n \in \{9, 10, 15, 21, 25, 27\}$ establishes $\mathrm{diam}\,\Delta^o(\mathcal{S}_n)^\ast = 3$
   for every $n \ge 4$ such that neither $n$ nor $n - 1$ is prime, without assuming the strong
   Goldbach conjecture.

## Section-to-Module Mapping

| Source section / item (`main.tex`) | Module | Main Lean declarations |
|:--- |:--- |:--- |
| §1 Introduction & Proposition 1.1 (`\label{prop}`, lines 84–125) | `Papers/arxiv_2401_14335/Diameter.lean` (via `PaperLib/Combinatorics/SimpleGraph/SuperGraph.lean` & `PaperLib/GroupTheory/Order/{CommutingGraph,PermPrimeSum,SymmSuperCommuting}.lean`) | `isUniversal_orderSuperCommutingGraph_perm_iff`, `connected_reducedOrderSuperCommutingGraph_perm_iff`, `diam_reducedOrderSuperCommutingGraph_perm_le_three`, `diam_reducedOrderSuperCommutingGraph_perm_eq_three_iff` |
| §1 Erdős–Lewin $d$-completeness (lines 132–145) | `Papers/arxiv_2401_14335/GeneratingPolys.lean` | `IsDCompleteSeq`, `isDCompleteSeq_iff`, `isDCompleteSeq_iff_finset_subset_range`, `IsDCompleteSeq.isCompleteSeq`, `IsDCompleteSeq.of_isCompleteSeq_of_prime` |
| §2.1 Generating polynomials (`\label{eq01}`, Theorem 2.1 `\label{theo02}`, Lemma 2.2 `\label{lem03}`, lines 155–242) | `Papers/arxiv_2401_14335/GeneratingPolys.lean` | `partialSum`, `genPoly`, `genCoeff`, `genCoeff_succ_piecewise`, `maxGenCoeff`, `genCoeff_pos_of_ge`, `exists_finset_sum_eq_of_genCoeff_pos`, `isCompleteSeq_of_genCoeff_pos`, `two_mul_add_le_partialSum`, `partialSum_sub_ge_two_mul` |
| §2.2 Primes congruent to $1$ and $3$ mod $4$ (Lemma 2.3 `\label{lem01}`, Table 1 `\label{Tab:1}`, Lemma 2.4 `\label{lem02}`, Theorem 2.5 `\label{theo01}`, Corollary 2.6 `\label{cor01}`, lines 245–335) | `Papers/arxiv_2401_14335/PrimesModFour.lean` (via `PaperLib/NumberTheory/Analytic/PrimesModFour.lean`) | `primesMod`, `primeModSeq`, `primeModPartialSum`, `exists_prime_mod_four_in_Ioc`, `primeModSeq_four_one_eq_table`, `primeModPartialSum_four_one_eq_table`, `primeModSeq_four_three_eq_table`, `primeModPartialSum_four_three_eq_table`, `primeModPartialSum_four_three_fourteen`, `primeModPartialSum_four_one_sub_ge`, `primeModPartialSum_four_three_sub_ge`, `exists_finset_primes_mod_four_eq_one_sum`, `exists_finset_primes_mod_four_eq_three_sum`, `isDCompleteSeq_primeModSeq_four_one`, `isDCompleteSeq_primeModSeq_four_three`, `exists_primes_mod_four_one_and_three_sum` |
| §2.2 Tables 2 & 3 and Corollary 2.7 (`\label{cor02}`, lines 337–415) | `Papers/arxiv_2401_14335/Diameter.lean` | `table2Decomps`, `table2ExcludedSet`, `exists_primes_mod_four_one_and_three_sum_of_notMem_table2Excluded`, `table3Decomps`, `disjointOddPrimeSumExceptions`, `exists_disjoint_odd_prime_finsets_sum`, `exists_disjoint_prime_finsets_sum`, `diam_reducedOrderSuperCommutingGraph_perm_eq_three`, `ediam_reducedOrderSuperCommutingGraph_perm_eq_three` |

### Formalization Notes on Indexing and Typographical Conventions

- **Zero-based sequence indexing**: In Lean, infinite sequences are indexed on $\mathbb{N} = \{0, 1, 2, \dots\}$, so `q i` (`primeModSeq d r i`) denotes the $(i + 1)$-th term $q_{i+1}$ of the paper, while `partialSum q n = ∑ i ∈ Finset.range n, q i`, `genPoly q n`, and `genCoeff q n m` take the exact summand count $n$ of $S_n$, $f_n(x)$, and $\gamma_m(n)$ in the paper (e.g., $n_0 = 13$ with $S_{4,1}(13) = 725$ and $n_0 = 12$ with $S_{4,3}(12) = 460$).
- **Guarded subtraction**: Differences such as $S_n - q_{n+1} \ge 2 k_0$ are stated both in addition form (`2 * k₀ + q n ≤ partialSum q n`, avoiding truncated natural-number subtraction) and in $\mathbb{Z}$-cast subtraction form (`(2 * k₀ : ℤ) ≤ (partialSum q n : ℤ) - (q n : ℤ)`).
- **Typographical discrepancies and notes in `main.tex`**: In Table 1 (`main.tex:278`), cell $S_{4,3}(14)$ is printed as `656` for $543 + 103 = 646$ (the next cell $646 + 107 = 753$ is unaffected, and $S_{4,3}(14)$ is unused in proofs; `s43Table` records `646` and `primeModPartialSum_four_three_fourteen` certifies `646 ≠ 656` — see `## Formalization Notes`); in the proof of Lemma 2.4 (`main.tex:293, 303`), $q_{4,1}(10)$ and $q_{4,3}(8)$ are written for $q_{4,1}(11) = 97$ and $q_{4,3}(9) = 59$ with the correct numerical differences $418 - 97 = 321$ and $184 - 59 = 125$.
