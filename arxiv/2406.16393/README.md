# Type-$B$ Analogue of Bell Numbers Using Rota's Umbral Calculus Approach (`arXiv:2406.16393v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eli Bagno and David Garber, *"Type-B analogue of Bell numbers using Rota's Umbral calculus approach"*, EPTCS 403, 2024, pp. 43–48 (`arXiv:2406.16393v1`).

## Formalization Notes

**Paper**: Eli Bagno and David Garber, *"Type-B analogue of Bell numbers using Rota's Umbral calculus approach"*, EPTCS 403, 2024, pp. 43–48 (`arXiv:2406.16393v1`, DOI: `10.4204/EPTCS.403.12`).

---

### 1. Tuple Terminal Index in Definition 2.6 (`rota-gascom24.tex`, lines 217–224)

#### Source Statement
In Section 2.2, Definition 2.6 (`rota-gascom24.tex`, lines 217–224), citing Sagan and Swanson (*$q$-Stirling numbers in type $B$*, European J. Combin. 118, 2024, 103899), an ordered set partition of $[n]$ of type $B$ is written as a sequence of sets
$$(S_0, S_1, \dots, S_{2k+1})$$
forming a set partition of $[n]$ of type $B$ such that:
1. for each $1 \le i \le n$, $i \in S_0 \iff -i \in S_0$ (the zero block $S_0$ is the first entry); and
2. for each $1 \le j \le k$, $S_{2j} = -S_{2j-1}$.

Immediately afterward, Definition 2.7 (`rota-gascom24.tex`, lines 229–232) defines the ordered type-$B$ Bell numbers and polynomials by
$$B_n^{B,o} = \sum_{k=0}^n 2^k k!\, S^B(n, k), \qquad B_n^{B,o}(x) = \sum_{k=0}^n 2^k k!\, S^B(n, k) x^k.$$

#### Discrepancy & Counterexamples
Condition (2) pairs the non-zero blocks over $1 \le j \le k$ as $(S_1, S_2), (S_3, S_4), \dots, (S_{2k-1}, S_{2k})$, which terminates at index $2k$ rather than $2k + 1$ (with $k$ denoting the number of non-zero block pairs / representative non-zero blocks, and $S_0 \subseteq [\pm n]$ possibly empty when the underlying type-$B$ partition has no zero block, as in Sagan and Swanson). Retaining an extra entry $S_{2k+1}$ is incompatible with the type-$B$ partition axioms and with the enumeration $2^k k!\, S^B(n, k)$:

1. **All entries required to be distinct blocks of a `TypeBPartition n`** (`Papers.arxiv_2406_16393.no_literal_ordered_partition_all_blocks` in `Papers/arxiv_2406_16393/Defs.lean`): for every $n, k \in \mathbb{N}$ and every `P : Combinatorics.TypeBPartition n`, there is no injective block tuple $S : \mathrm{Fin}(2k + 2) \to \mathrm{Finset}\,\mathbb{Z}$ whose image is `P.partition.parts` satisfying $-S_0 = S_0$ and $S_{2j} = -S_{2j-1}$ for $1 \le j \le k$. Indeed, $-S_{2k+1}$ must also belong to `P.partition.parts`, yet cannot equal $S_0$ (by injectivity and $-S_0 = S_0$), cannot equal $S_{2j-1}$ or $S_{2j}$ (since $-S_{2j-1} = S_{2j}$), and cannot equal $S_{2k+1}$ (by uniqueness of the zero block against $S_0$).
2. **Allowing $S_0$ to be empty while $S_1, \dots, S_{2k+1}$ are distinct nonempty blocks** (`Papers.arxiv_2406_16393.no_literal_ordered_partition_optional_zero_one_one` in `Papers/arxiv_2406_16393/Defs.lean`): at $(n, k) = (1, 1)$, the signed ground set $[\pm 1] = \{-1, 1\}$ has cardinality $2$, so no partition of $[\pm 1]$ can contain $2k + 1 = 3$ pairwise disjoint nonempty blocks $S_1, S_2, S_3$, giving count $0$ whereas $2^1 \cdot 1! \cdot S^B(1, 1) = 2$.

#### Formalized Formulation
Following Sagan and Swanson, ordered set partitions of $[n]$ of type $B$ with $k$ non-zero block pairs are represented by `Combinatorics.TypeBOrderedPartition n k` (`PaperLib/Combinatorics/Enumerative/TypeBPartition/Ordered.lean`), whose block sequence `O.block : Fin (2 * k + 1) → Finset ℤ` represents $(S_0, S_1, \dots, S_{2k})$ with possibly empty negation-invariant zero block $S_0$ and $k$ pairs $S_{2j} = -S_{2j-1}$ ($1 \le j \le k$). With this indexing, `Papers.arxiv_2406_16393.card_orderedSetPartitions_typeB` and `Papers.arxiv_2406_16393.card_sigma_typeBOrderedPartition_eq_orderedBellB` establish
$$|\mathrm{TypeBOrderedPartition}(n, k)| = 2^k k!\, S^B(n, k) \qquad\text{and}\qquad \sum_{k=0}^n |\mathrm{TypeBOrderedPartition}(n, k)| = B_n^{B,o}$$
for all $n, k \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Type-B analogue of Bell numbers using Rota's Umbral calculus approach*
- **Author(s)**: Eli Bagno, David Garber
- **Copyright**: Copyright © 2024 Eli Bagno, David Garber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16393 (`arXiv:2406.16393v1`); DOI: https://doi.org/10.4204/EPTCS.403.12; EPTCS 403, 2024, pp. 43–48
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, remarks, lemmas, propositions, and theorems in `arXiv:2406.16393v1` are formalized inside `namespace Papers.arxiv_2406_16393` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conditional hypotheses:

1. **Section 1 — Classical Rota Umbral Theory (`Papers/arxiv_2406_16393/RotaTypeA.lean`)**:
   - Degree-graded polynomial basis constructors (`basisOfMonicNatDegree`, `basisOfDegreeNeZero`, `basisOfDegree`) and the falling-factorial basis `descPochhammerBasis`.
   - Rota's linear functional $L : \mathbb{R}[u] \to \mathbb{R}$ (`rotaFunctionalA`, `rotaFunctionalA_unique`) defined by $L((u)_j) = 1$, together with the umbral shift identity $L(u\, p(u - 1)) = L(p(u))$.
   - Theorem 1.1 (`theorem_of_rota`): $B_n = L(u^n)$ (`bell_eq_rotaFunctionalA_X_pow`), $B_{n+1} = \sum_{j=0}^n \binom{n}{j} B_j$ (`bell_succ_eq_sum_choose`), and Dobiński's formula $B_n = \frac{1}{e} \sum_{j \ge 0} \frac{j^n}{j!}$ together with summability (`summable_pow_div_factorial`, `dobinski_formula`).
2. **Section 2 — Type-$B$ Set Partitions, Stirling Numbers, and Bell Polynomials (`Papers/arxiv_2406_16393/Defs.lean`)**:
   - Structural characterization of the zero block as $\{\pm i \mid i \in C\}$ (`zeroBlock_eq_signedSubset`), minimal-positive-element characterization of canonical representative blocks (`isRepBlock_iff_min_pos_union`, `exampleBlockPair_rep`), and the standard-presentation example on $[6]$ (`exampleTypeBPartitionSix`, `exampleTypeBPartitionSix_standardPresentation`).
   - Boundary values $S^B(n, n) = S^B(n, 0) = 1$ (`stirlingB_boundary`), Proposition 2.3 (`recursion_second_kind_type_b`), Theorem 2.4 (`balls_to_urns`), and Remark 2.5 (`fallingFactorial_typeA_typeB_connection`).
   - Type-$B$ Bell numbers and polynomials (`bellB`, `bellBPoly`, `card_typeBPartition_eq_bellB`, `sum_pow_numNonZeroBlocks_eq_bellBPoly`).
   - Sagan–Swanson ordered set partitions of type $B$ (`card_orderedSetPartitions_typeB`, plus counterexamples to the off-by-one $(2k+2)$-tuple indexing documented in `## Formalization Notes`) and ordered type-$B$ Bell numbers and polynomials (`orderedBellB`, `orderedBellBPoly`, `card_sigma_typeBOrderedPartition_eq_orderedBellB`).
3. **Section 3 — Type-$B$ Analogue of Rota's Theorem (`Papers/arxiv_2406_16393/RotaTypeB.lean`)**:
   - Rota's type-$B$ umbral functional $L((x)^B_k) = u^k$ (`rotaFunctionalB`, `rotaFunctionalB_unique`) on `descPochhammerBBasis ℝ`.
   - Lemma 3.1 (`rotaFunctionalB_X_sub_one_mul_comp_sub_two`): $L((x - 1) p(x - 2)) = u \cdot L(p(x))$.
   - Theorem 3.2 (`theorem_rota_typeB`): (1) $B_n^B(u) = L(x^n)$ (`bellBPoly_eq_rotaFunctionalB_X_pow`), and (2) $B_{n+1}^B(u) = B_n^B(u) + u \sum_{j=0}^n 2^{n-j} \binom{n}{j} B_j^B(u)$, proved both algebraically via Rota's umbral method (`bellBPoly_succ`) and combinatorially at $u = 1$ via explicit partition bijections according to the block of $n + 1$ (`bellB_succ_combinatorial`).
4. **Section 4 — Gamma-Positivity of Ordered Type-$B$ Bell Polynomials (`Papers/arxiv_2406_16393/GammaPositivity.lean`)**:
   - Ordered type-$B$ umbral functional $L^o((x)^B_k) = 2^k k! u^k$ (`orderedRotaFunctionalB`) and moment identity $B_n^{B,o}(u) = L^o(x^n)$ (`orderedBellBPoly_eq_orderedRotaFunctionalB_X_pow`).
   - Brenti's type-$B$ Worpitzky identity (`brenti_worpitzky_typeB`) and Roman's umbral binomial identity for falling factorials (`descPochhammer_comp_add`, `descPochhammer_eval_add`).
   - Proposition 4.1 (`orderedBellBPoly_gamma_expansion`): $B_n^{B,o}(u) = \sum_{k=0}^n E^B_{n, k} u^k (1 + u)^{n - k}$, together with strict positivity of the hyperoctahedral Eulerian coefficients (`orderedBellBPoly_gamma_coeff_pos`) and specializations at $u = 1$ and $n = 2, 3$.

## Module Map

| Path | Description |
|:--- |:--- |
| `Papers/arxiv_2406_16393.lean` | Top-level umbrella module exporting the formalization |
| `Papers/arxiv_2406_16393/RotaTypeA.lean` | Section 1: polynomial bases, classical Rota functional, Bell recurrence, and Dobiński's formula |
| `Papers/arxiv_2406_16393/Defs.lean` | Section 2: type-$B$ Bell and ordered Bell definitions, `[6]` example, Stirling identities, and Definition 2.6 counterexamples |
| `Papers/arxiv_2406_16393/RotaTypeB.lean` | Section 3: type-$B$ Rota functional, shift lemma, umbral proof, and combinatorial counting proof at $u = 1$ |
| `Papers/arxiv_2406_16393/GammaPositivity.lean` | Section 4: ordered type-$B$ Rota functional, umbral Chu–Vandermonde identity, and Proposition 4.1 |
| `## Formalization Notes` | Statement discrepancy and counterexamples for the tuple index in Definition 2.6 |

### Reusable `PaperLib` Prerequisites Added

- `PaperLib/Combinatorics/Enumerative/TypeBPartition/{Basic,Extension,Stirling,Ordered}.lean`: signed set partitions `Combinatorics.TypeBPartition`, restriction/extension bijection `extendEquiv`, type-$B$ Stirling recurrence, type-$B$ falling factorials `descPochhammerB`, and Sagan–Swanson ordered partitions `Combinatorics.TypeBOrderedPartition`.
- `PaperLib/Combinatorics/SignedPermutation/{Descent,Eulerian,Worpitzky}.lean`: hyperoctahedral descents `SignedPerm.typeBDes`, type-$B$ Eulerian numbers `SignedPerm.eulerianB` and recurrence, and Brenti's type-$B$ Worpitzky identity `SignedPerm.worpitzkyB_nat` / `SignedPerm.worpitzkyB_poly`.
