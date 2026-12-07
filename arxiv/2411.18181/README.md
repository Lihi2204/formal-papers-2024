# Formalization of `arXiv:2411.18181`: Lattice of Relational Spaces for $(\mathbb{Z}, <)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. L. Semenov and S. F. Soprunov, *"On a lattice of relational spaces (reducts) for the order of integers"* (`arXiv:2411.18181`).

## Source & Attribution

- **Title**: *On a lattice of relational spaces (reducts) for the order of integers*
- **Author(s)**: A. L. Semenov, S. F. Soprunov
- **Copyright**: Copyright © 2024 A. L. Semenov, S. F. Soprunov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.18181 (`arXiv:2411.18181v1`); arXiv math.LO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All compiled mathematical claims in `main.tex` (and the diagram specifications `Qa.png` and `lattice2-1.png`) are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra mathematical axioms. Three Case-1 statement discrepancies in the source preprint are explicitly refuted by counterexample theorems and cleanly repaired (`Lemma 1 (sys)` items 1–2 and `Lemma 4 (ss)` items (i)–(ii)); see [Formalization Notes](#formalization-notes) for details. Section 5 of `main.tex` poses open research problems rather than claimed theorems and is accordingly left open.

## Main Results Formalized

- **Equivalence of `E` and `B` (`main.tex:120`) and Huntington inclusions**: `ofRel_equipollenceRel_eq_betweenRel`, `intSpaceE_eq_intSpaceB`, `intSpaceE_mem_sublattice`.
- **Proposition 1 (`sen`, `main.tex:141-143`)**: `proposition1_sen` establishes the anti-isomorphism between definability spaces on a countable structure and pointwise-closed automorphism groups of a countable $\aleph_0$-saturated elementary extension, proved from Stone duality and back-and-forth homogeneity without external axioms.
- **Definability lattice of `(ℚ, <)` (`main.tex:103-112, 274-280, 481-490`, `Qa.png`)**:
  - Pairwise distinctness and inclusions of `{ratSpaceEq, ratSpaceS, ratSpaceB, ratSpaceC, ratSpaceOrder}` via explicit automorphisms `negRatPerm` and `cycCutPerm`.
  - Cut characterization of `Γ(ℚ, S)` (`proposition4`, `mem_autC_rat_iff`, `mem_autS_rat_iff_autC_or_neg`).
  - Complete proof of Proposition 2 (`q-sen`, `proposition2_q_sen`) classifying all 5 pointwise-closed supergroups of `autOrder ℚ`.
- **Model-theoretic boundary and saturation of `ℚ ×ₗ ℤ` (`main.tex:152-155, 322-360`)**:
  - $m$-indistinguishability (`qzIndist`), direct quantifier-depth back-and-forth theorem (`realize_iff_of_indist`), `lemma3_m` (every $<$-definable relation has a finite boundary), elementary embedding `intToQZ : ℤ ↪ₑ (ℚ ×ₗ ℤ)`, and `qz_isLambdaSaturated_aleph0`.
- **Systemic permutations, initiation, and subgroup determination (`main.tex:243-312`)**:
  - Explicit counterexamples to literal `sys(2)` (`lemma1_sys_2_literal_counterexample`) and literal `sys(1)` meet preservation (`lemma1_sys_1_meet_counterexample`), plus repaired `lemma1_sys_1_repaired` (including Tychonoff compactness `isPointwiseClosed_initSubgroup`), `lemma1_sys_2`..`lemma1_sys_5`, `lemma2_triv`, and `proposition3_gr_sen`.
- **Block placement and Lemma 4 (`ss`) (`main.tex:361-434`)**:
  - Counterexamples `HBPlus` (`HBPlus_lt_autSuccQZ`) and `H0` (`H0_lt_autCodir1QZ`) to literal `Lemma 4 (ss)(i)-(ii)`, block placement lemmas (`placeBlocks_exists`), relational repair (`lemma4_ss_i_rel`, `lemma4_ss_ii_rel`), and `autGroupSpace` repair (`lemma4_ss_i`, `lemma4_ss_ii`).
- **Main theorem (`m-sen`, `main.tex:199-218`, `lattice2-1.png`)**:
  - Explicit characterizations `mem_autS_qz_iff`, `mem_autB_qz_iff`, `mem_autC_qz_iff`.
  - `qz_sublattice_classification` and `mainTheorem_m_sen`: exact 6-element classification `[intSpaceCodir1, intSpaceOrder] = {intSpaceCodir1, intSpaceSucc, intSpaceS, intSpaceB, intSpaceC, intSpaceOrder}`.
  - All 7 strict covering edges (`diagramEdge_imp_lt`), all 6 incomparabilities, complete order characterization `intSpace_le_iff_reflTransGen_diagramEdge`, and `main_theorem_nonvacuity`.

## Module Map

| File | Contents |
| :--- | :--- |
| [Papers/arxiv_2411_18181.lean](Papers/arxiv_2411_18181/) | Public umbrella exporting all formalized modules |
| [Defs.lean](Papers/arxiv_2411_18181/Defs.lean) | Discrete pointwise topology, `B, C, S, E`, `ℚ ×ₗ ℤ`, `+1`, `neigh`, `A_{1,n}` |
| [SystemicDefs.lean](Papers/arxiv_2411_18181/SystemicDefs.lean) | Verticals, `IsVerticalMap`, `IsSystemic`, `initHom`, positive/negative/shift subgroups |
| [SpaceDefs.lean](Papers/arxiv_2411_18181/SpaceDefs.lean) | `DefinabilitySpace`, `CompleteLattice`, `substBoundedFormula`, `autGroupSpace` |
| [StrictOrderDefs.lean](Papers/arxiv_2411_18181/StrictOrderDefs.lean) | Strict-order FO formulas, `∅`-definability, canonical spaces on `ℚ`, `ℤ`, `ℚ ×ₗ ℤ` |
| [DefinabilitySpaces.lean](Papers/arxiv_2411_18181/DefinabilitySpaces.lean) | `E ≡ B`, Huntington inclusions, elementary transfer, Proposition 1 (`sen`) |
| [BoundaryAndSaturation.lean](Papers/arxiv_2411_18181/BoundaryAndSaturation.lean) | $m$-indistinguishability, Lemma 3 (`m`), `intToQZ`, $\aleph_0$-saturation of `ℚ ×ₗ ℤ` |
| [RationalSeparation.lean](Papers/arxiv_2411_18181/RationalSeparation.lean) | `k`-homogeneity of `ℚ`, `fig:Q-fig` witnesses, Proposition 4, degree-2 base |
| [RationalDegreeFour.lean](Papers/arxiv_2411_18181/RationalDegreeFour.lean) | Intermediate `autC`/`autS` cases and degree 3–4 pattern subgroups |
| [RationalLattice.lean](Papers/arxiv_2411_18181/RationalLattice.lean) | Inductive step ($n \ge 4$) and Proposition 2 (`q-sen`) |
| [SystemicGroups.lean](Papers/arxiv_2411_18181/SystemicGroups.lean) | Lemma 1 (`sys`) repairs & Errata 1–2, Lemma 2 (`triv`), Proposition 3 (`gr-sen`) |
| [BlockPlacement.lean](Papers/arxiv_2411_18181/BlockPlacement.lean) | `HBPlus`/`H0` counterexamples (Erratum 3), block placement, repaired Lemma 4 (`ss`) |
| [MainTheorem.lean](Papers/arxiv_2411_18181/MainTheorem.lean) | `ℚ ×ₗ ℤ` automorphism characterizations, Main theorem (`m-sen`), `lattice2-1.png` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2411_18181'
lake exe axioms --module 'Papers.arxiv_2411_18181'
```

## Formalization Notes

This document records statement discrepancies identified between the compiled LaTeX source (`main.tex`, `arXiv:2411.18181`) and their exact mathematical behavior on `(ℚ ×ₗ ℤ, <)` and `Equiv.Perm (ℚ ×ₗ ℤ)`. In every case below, a counterexample theorem to the literal formulation and a repaired statement sufficient for all downstream proofs are formalized under standard Lean axioms.

### 1. Definition of Systemic Permutations and Lemma 1 (`sys`), Clause 2 (`main.tex:237, 250`)

- **Compiled source statement**: `main.tex:237` defines a permutation $g$ of $\mathbb{Q} \times \mathbb{Z}$ to be *systemic* if the image of each vertical coincides with some vertical (`IsVerticalMap`), without requiring preservation or reversal of the vertical integer order. `main.tex:250` asserts that the automorphism group of the neighborhood relation coincides with the group of systemic permutations.
- **Discrepancy**: `IsVerticalMap` alone permits non-monotone bijections within a vertical that fail to preserve the neighborhood relation. Specifically, swapping $(0, 0)$ and $(0, 1)$ maps every vertical onto itself while mapping adjacent points $(0, 1), (0, 2)$ to $(0, 0), (0, 2)$, whose integer distance is $2 \ne 1$.
- **Counterexample (`Papers.arxiv_2411_18181.lemma1_sys_2_literal_counterexample`)**: Proves in `Papers/arxiv_2411_18181/SystemicGroups.lean` that `Equiv.swap (qzMk 0 0) (qzMk 0 1)` satisfies `IsVerticalMap` and lies outside `autNeighQZ`.
- **Repair (`IsSystemic`, `Papers.arxiv_2411_18181.lemma1_sys_2`)**: Defining systemic permutations to preserve or reverse the vertical order on each vertical (matching the intended meaning indicated at `main.tex:265` and `main.tex:573`) yields the exact equality `autNeighQZ = systemicSubgroup`.

### 2. Lemma 1 (`sys`), Clause 1: Lattice Meet Failure of Initiation (`main.tex:248`)

- **Compiled source statement**: `main.tex:248` states that initiation acts as a homomorphism from the lattice of "supergroups of systemic permutations" (referring to subgroups of systemic permutations containing the shifts group, as clarified at `main.tex:270, 295`) to the lattice of closed supergroups of $\Gamma(\mathbb{Q}, <)$.
- **Discrepancy**: Even when restricted to pointwise-closed subgroups lying between `autOrder (ℚ ×ₗ ℤ)` (`= shiftSubgroup`) and `autCodir1QZ` (`≤ systemicSubgroup`), initiation does **not** preserve binary meets (`⊓`).
- **Counterexample (`Papers.arxiv_2411_18181.lemma1_sys_1_meet_counterexample`)**: Proves in `Papers/arxiv_2411_18181/SystemicGroups.lean` that
  $$\mathrm{initSubgroup}(\Gamma(+1) \sqcap \Gamma(S)) \ne \mathrm{initSubgroup}(\Gamma(+1)) \sqcap \mathrm{initSubgroup}(\Gamma(S)).$$
  Concretely, `Equiv.neg ℚ` (`q ↦ -q`) is initiated in `autSuccQZ` by the positive lift `(q, z) ↦ (-q, z)` and in `autS (ℚ ×ₗ ℤ)` by the order-reversing involution `(q, z) ↦ (-q, -z)`, yet cannot be initiated in `autSuccQZ ⊓ autS (ℚ ×ₗ ℤ)` because preserving `S` while keeping vertical order positive forces cyclic order preservation on `ℚ`, which `q ↦ -q` violates.
- **Repair (`Papers.arxiv_2411_18181.lemma1_sys_1_repaired`)**: `initHom` is a group homomorphism on `systemicSubgroup`, and `initSubgroup` maps every pointwise-closed subgroup `H` in `[shiftSubgroup, systemicSubgroup]` to a pointwise-closed supergroup of `autOrder ℚ`, preserving inclusions (`initSubgroup_mono`), binary joins (`initSubgroup_sup`), and closed joins (`initSubgroup_pointwiseClosure_sup`).

### 3. Lemma 4 (`ss`), Clauses (i)–(ii): Closure Inference Beyond `autGroupSpace 𝒟` (`main.tex:361-376, 410`)

- **Compiled source statement**: `main.tex:361-376` asserts for an arbitrary (closed, `main.tex:410`) supergroup $\Gamma^*$ of the shifts group that:
  - (i) if $\Gamma^*$ contains a positive permutation reversing four verticals, then $\Gamma^* \supset \Gamma(+1)$;
  - (ii) if $\Gamma^*$ contains a negative permutation preserving four verticals, then $\Gamma^* \supset \Gamma(A_{1,1})$.
- **Discrepancy**: The argument at `main.tex:410` deduces $\Gamma^* \supset \Gamma(+1)$ from the fact that every $\Gamma^*$-invariant $<$-definable relation is preserved by $\Gamma(+1)$. That deduction holds when $\Gamma^* = \Gamma(\mathcal{D})$ is the automorphism group of a definability space $\mathcal{D}$ (via Proposition 1 / Svenonius), which is the only setting used in Section 4 (`main.tex:455-559`), but is false for arbitrary pointwise-closed supergroups of `shiftSubgroup`.
- **Counterexamples (`Papers/arxiv_2411_18181/BlockPlacement.lean`)**:
  - Clause (i) (`HBPlus_lt_autSuccQZ`, `exists_pos_reversesFour_in_HBPlus`): `HBPlus = { g ∈ autSuccQZ | initFun g ∈ autB ℚ }` is pointwise closed (`isPointwiseClosed_HBPlus`), contains `shiftSubgroup` (`shiftSubgroup_le_HBPlus`), and contains the positive lift of `q ↦ -q` reversing `0 < 1 < 2 < 3`, yet `HBPlus < autSuccQZ`.
  - Clause (ii) (`H0_lt_autCodir1QZ`, `exists_neg_preservesFour_in_H0`): `H0 = { g ∈ autCodir1QZ | initFun g ∈ autOrder ℚ }` is pointwise closed (`isPointwiseClosed_H0`), contains `shiftSubgroup` (`shiftSubgroup_le_H0`), and contains `(q, z) ↦ (q, -z)` (negative and preserving every vertical), yet `H0 < autCodir1QZ`.
- **Repairs (`Papers/arxiv_2411_18181/BlockPlacement.lean`)**:
  - Relational invariance form (`lemma4_ss_i_rel`, `lemma4_ss_ii_rel`): Every $H$-invariant $<$-definable relation $R$ on $\mathbb{Q} \times \mathbb{Z}$ (which has finite boundary $m$ by `lemma3_m`) is preserved by `positiveSubgroup = autSuccQZ` under (i) and by `posOrNegSubgroup = autCodir1QZ` under (ii).
  - Definability-space form (`lemma4_ss_i`, `lemma4_ss_ii`): When `H = DefinabilitySpace.autGroupSpace 𝒟` for a definability space `𝒟 ≤ qzSpaceOrder`, condition (i) implies `positiveSubgroup ≤ autGroupSpace 𝒟` and condition (ii) implies `posOrNegSubgroup ≤ autGroupSpace 𝒟`.

### Minor Source Notation Notes (Non-Blocking)

- At `main.tex:487-490` (Proposition 4), the displayed items (i)–(ii) write $g$ for the permutation denoted $h$ at `main.tex:484`.
- At `main.tex:403`, the block segment $\bar b_{k+1}, \dots, \bar b_l$ is printed as $\bar b_l, \dots, \bar b_{k+1}$; as noted at `main.tex:395-400`, positive permutations preserve the internal order of each block and of each group placed on a single vertical, matching $\bar b_{k+1}, \dots, \bar b_l$ (`permuteBlocks_blockRev4_i` in `BlockPlacement.lean`), which suffices to generate all block permutations via cyclic shifts and adjacent swaps.
