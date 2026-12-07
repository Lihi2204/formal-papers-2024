# Circuit-Partition of Infinite Matroids (`arXiv:2406.12811v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Circuit-partition of infinite matroids** by Nathan Bowler and Attila Joó (`arXiv:2406.12811v2`).

## Formalization Notes

Formalization notes for Nathan Bowler and Attila Joó, *"Circuit-partition of infinite matroids"*, `arXiv:2406.12811v2` (`2025-09-16`).

### 1. Fact 2.13 (`\label{fact: oriented minor}`, `Circuit_partition.tex`, lines 507–509)

- **Source statement (`arXiv:2406.12811v2`)**: In Fact 2.13 (citing W. Hochstättler and S. Kaspar, *"Orthogonality axioms for infinite oriented matroids"*, FernUniversität in Hagen, 2015, Lemma 3.6), the third displayed identity writes
  $$\mathcal{O}^*(\vec{M} \setminus F) = \{ D \upharpoonright (E \setminus F) : D \in \mathcal{O}^*,\ \underline{D} \setminus F \in \mathcal{C}^*(M / F) \},$$
  using contraction cocircuits $\mathcal{C}^*(M / F)$ in place of deletion cocircuits $\mathcal{C}^*(M \setminus F)$.
- **Note**: By Fact 2.8 (`\label{fact: contract cocircuit}`, `Circuit_partition.tex`, lines 395–400), the cocircuits of $M \setminus F$ are the minimal nonempty sets of the form $\underline{D} \setminus F$ for $D \in \mathcal{O}^*$, whereas $\mathcal{C}^*(M / F)$ consists of the cocircuits of $M$ disjoint from $F$. On the finite (hence finitary) binary oriented matroid $\vec{M} = (U_{2,3}, \mathcal{O})$ (`unif 2 3` on `Fin 3` with `unifTwoThreeOrientation`) and $F = \{0\}$, the deletion $\vec{M} \setminus \{0\}$ is the free oriented matroid on $\{1, 2\}$ whose signed cocircuits are supported on the singletons $\{1\}$ and $\{2\}$, while filtering by $\underline{D} \setminus \{0\} \in \mathcal{C}^*(M / \{0\})$ yields the two signings supported on $\{1, 2\}$. All downstream arguments in `arXiv:2406.12811v2` (including Lemma 6.2) use the intended $\mathcal{C}^*(M \setminus F)$ characterization.
- **Lean counterexample**: `Papers.arxiv_2406_12811.delete_cocircuits_unifTwoThree_ne_contract_cocircuits` in `Papers/arxiv_2406_12811/DirectedPartition.lean`.
- **Amended Lean theorem**: `Matroid.Orientation.delete_cocircuits_eq_restrict` (and `Matroid.Orientation.delete_cocircuits`) in `PaperLib/Combinatorics/SignedMatroid/Orientation.lean`, characterizing $\mathcal{O}^*(\vec{M} \setminus F)$ with `(M ＼ F).IsCocircuit (D.supp \ F)`.

## Source & Attribution

- **Title**: *Circuit-partition of infinite matroids*
- **Authors**: Nathan Bowler and Attila Joó (Department of Mathematics, University of Hamburg; Sections 5 and 6 incorporate prior joint work of Nathan Bowler with Johannes Carmesin with permission, and Claim 5.1 records an example due to Kaspar)
- **Copyright**: Copyright © 2024–2025 Nathan Bowler and Attila Joó, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2406.12811 (`arXiv:2406.12811v2`, publication date `2025-09-16`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2406_12811.lean` and `Papers/arxiv_2406_12811/*.lean`) and companion documentation (`Papers/arxiv_2406_12811/README.md`) constitute an AI-generated formalization adapted from the source preprint by translating its mathematical definitions, preliminary facts, claims, observations, lemmas, and theorems into machine-checked Lean 4 proofs (including a typographical correction in Fact 2.13 documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable compiled definition, preliminary fact, observation, claim, lemma, and main theorem in Sections 1–6 of `arXiv:2406.12811v2` (`Circuit_partition.tex`, `2025-09-16`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and zero external axioms (with one minor typographical slip in Fact 2.13 — writing $\mathcal{C}^*(M / F)$ in place of $\mathcal{C}^*(M \setminus F)$ in the deleted-cocircuit formula — repaired in `Matroid.Orientation.delete_cocircuits_eq_restrict` and recorded with a finite binary counterexample in `## Formalization Notes`):

1. **Komjáth–Milner–Polat Theorem**: Every finitary finite-matching-extendable (f.m.e.) matroid admits a partition of its ground set into pairwise disjoint circuits (`Papers.arxiv_2406_12811.IsFiniteMatchingExtendable.isMatchable`), together with Polat's specialization to finitary binary matroids without finite odd cocircuits (`Papers.arxiv_2406_12811.isMatchable_iff_forall_isCocircuit_even_of_isBinary`).
2. **Laviolette's Theorem for Finitary Matroids**: For every infinite cardinal $\lambda$, every finitary matroid admits a $\lambda$-cocircuit faithful partition (`Papers.arxiv_2406_12811.exists_isCocircuitFaithfulPartition` and `Papers.arxiv_2406_12811.exists_isIndexedCocircuitFaithfulPartition`).
3. **Failure of Infinite Non-Binary Farkas & Binary Farkas Lemma**: Kaspar's finitary oriented matroid on $\mathbb{Z}$ with neither a positive circuit nor a positive cocircuit (`Papers.arxiv_2406_12811.exists_finitary_orientation_no_pos_circuit_no_pos_cocircuit`), and the Farkas lemma for finitary binary oriented matroids (`Papers.arxiv_2406_12811.exists_isPositive_circuit_xor_cocircuit_of_isBinary`).
4. **Directed Circuit Partition Characterization**: A finitary binary oriented matroid can be partitioned into directed (equivalently positive) circuits if and only if every signed cocircuit is balanced (`Papers.arxiv_2406_12811.admitsDirectedCircuitPartition_iff_isBalanced` and `Papers.arxiv_2406_12811.admitsPosCircuitPartition_iff_isBalanced`), together with sharpness on Kaspar's balanced non-binary orientation (`Papers.arxiv_2406_12811.exists_finitary_isBalanced_not_admitsDirectedCircuitPartition`).

Section 7 of the preprint discusses two open research questions on $\kappa$-matching extendable infinitary matroids and tame binary oriented matroids without stating proved theorems.

## Module Overview & Section Mapping

### Reusable Mathematical Infrastructure (`PaperLib/`)

- `PaperLib/SetTheory/CumulativeHierarchy/ElementarySubmodel.lean` and `PaperLib/SetTheory/CumulativeHierarchy/ElementaryChain.lean`:
  First-order elementary submodels $\mathcal{E} \prec H(\Theta)$ (`ZFSet.IsElementarySubmodel`), finite-subset closure, cardinality dichotomy, maximal disjoint countable families, continuous elementary submodel chains, and ordinal slice exhaustion (`ZFSet.existsUnique_lt_mem_succ_sdiff`).
- `PaperLib/Combinatorics/SignedMatroid/SignedSet.lean`, `PaperLib/Combinatorics/SignedMatroid/MatroidLemmas.lean`, `PaperLib/Combinatorics/SignedMatroid/Orientation.lean`, and `PaperLib/Combinatorics/SignedMatroid/Binary.lean`:
  Minor circuit and cocircuit characterizations, 2-element circuit–cocircuit intersection, Minty's tripartition lemma, Duchamp's finitary binary parity characterization, signed sets and signatures (`Matroid.SignedSet`), circuit/cocircuit orientations of finitary matroids (`Matroid.Orientation`), Minty's colored painting lemma and the finite Farkas lemma, oriented minors, and zero inner-sum orthogonality for finitary binary oriented matroids.

### Paper Modules (`Papers/arxiv_2406_12811/`, `namespace Papers.arxiv_2406_12811`)

| Paper Section | Source Labels | Lean Module | Key Declarations (`Papers.arxiv_2406_12811.*`) |
|:--- |:--- |:--- |:--- |
| §2 Preliminaries (ZFC coding into $H(\Theta)$) | `sec: prelim` | `Papers/arxiv_2406_12811/ZFCoding.lean` | `GroundZFCoding`, `regularCodingBound`, `exists_regular_hereditarilyLt_bound_matroid` |
| §3 Finite matching extendable matroids | `sec: unoriented`, `obs: down OK`, `lem: key lemma`, `thm: fme match` | `Papers/arxiv_2406_12811/FiniteMatchingExtendable.lean` | `IsMatching`, `IsPerfectMatching`, `IsMatchable`, `IsFiniteMatchingExtendable`, `IsFiniteMatchingExtendable.restrict_decodeSet_of_isElementarySubmodel`, `IsFiniteMatchingExtendable.delete_decodeSet_of_isElementarySubmodel`, `IsFiniteMatchingExtendable.isMatchable`, `isMatchable_iff_forall_isCocircuit_even_of_isBinary` |
| §4 A Laviolette theorem for finitary matroids | `sec: Lavio`, `lem: Laviolette key`, `thm: finitary matroid Lavio` | `Papers/arxiv_2406_12811/Laviolette.lean` | `IsCocircuitFaithful`, `IsCocircuitFaithfulPartition`, `laviolette_key_of_isElementarySubmodel`, `exists_isCocircuitFaithfulPartition` |
| §5 Farkas lemma in finitary oriented matroids & §6 countable/necessity lemmas | `sec: farkas`, `claim: Farkas fail`, `lem: Farkas property`, `obs: balanced e in pos circ`, `obs: remains balanced` | `Papers/arxiv_2406_12811/Farkas.lean` | `kasparMatroid`, `kasparOrientation`, `exists_finitary_orientation_no_pos_circuit_no_pos_cocircuit`, `exists_isPositive_circuit_xor_cocircuit_of_isBinary`, `IsBalanced`, `AdmitsDirectedCircuitPartition`, `exists_isPositive_circuit_mem_of_isBalanced`, `isBalanced_delete_biUnion_of_finite` |
| §6 Restriction preservation of balance | `lem: restrict balanced` | `Papers/arxiv_2406_12811/OrientedSubmodel.lean` | `GroundZFCoding.encodeOrientation`, `isBalanced_restrict_inter_decodeSet_of_isElementarySubmodel`, `isBalanced_restrict_decodeSet_of_isElementarySubmodel`, `exists_uncountable_isBinary_isBalanced_admitsDirectedCircuitPartition` |
| §6 Directed circuit partition theorem & Fact 2.13 benchmark | `sec: oriented`, `lem: remove balanced`, `thm: poscirc partition`, `fact: oriented minor` | `Papers/arxiv_2406_12811/DirectedPartition.lean` | `isBalanced_delete_decodeSet_of_isElementarySubmodel`, `admitsPosCircuitPartition_of_isBalanced`, `admitsPosCircuitPartition_iff_isBalanced`, `admitsDirectedCircuitPartition_iff_isBalanced`, `delete_cocircuits_unifTwoThree_ne_contract_cocircuits` |

## Verification

Build and lint from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2406_12811'
```
