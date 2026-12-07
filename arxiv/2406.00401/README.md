# Loose Hamilton paths in the 3-uniform cube hypergraph (`arXiv:2406.00401v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of *Loose Hamilton paths in the 3-uniform
cube hypergraph* by Oliver Cooley, Johannes Machata, and Matija Pasch (`arXiv:2406.00401v2`,
version `v1`, submitted `2024-06-01`), verified strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero `native_decide`.

## Formalization Notes

All notes below concern `main.tex` from `arXiv:2406.00401v2`
(`2024-06-01`). Every discrepancy has a compiling counterexample on canonical cube
configurations in [`ErrataCounterexamples.lean`](Papers/arxiv_2406_00401/ErrataCounterexamples.lean) and a repaired
formalization in [`InductionCaseTwoThree.lean`](Papers/arxiv_2406_00401/InductionCaseTwoThree.lean) or
[`InductionStep.lean`](Papers/arxiv_2406_00401/InductionStep.lean).

### 1. Missing lower bound $d \ge 4$ (specifically $d \ne 2$) in Proposition `lem d-1aufd`

- **Source location**: `main.tex:538-540`
  (`Proposition \ref{lem d-1aufd}`).
- **Source statement**: $\mathcal{C}(d - 1) \implies \mathcal{C}(d)$ with no restriction on $d$.
- **Note**:
  - At $d = 2$, $V_1$ contains only $3 < 4$ vertices, so $C_1$ is empty and $\mathcal{C}(1)$ holds
    vacuously (`condC_one`). However, the $t_3(2)$ configuration
    `erratumDim2Cfg = (![0, 0], ![0, 1], ![1, 0], ![1, 1])` has no covering loose path in
    $\mathcal{Q}_2^3$ (`not_erratumDim2Cfg_covered`), so $\mathcal{C}(2)$ fails (`not_condC_two`)
    and the unrestricted implication $\mathcal{C}(2 - 1) \implies \mathcal{C}(2)$ is false
    (`not_condC_step_two`).
  - Moreover, $\mathcal{C}(3)$ also fails (`erratumDim3Cfg`, `not_condC_three`), and the Case 1
    proof (`main.tex:567`) explicitly uses $\lvert V_{d-2} \rvert = 3^{d-2} \ge 9$, which requires
    $d \ge 4$ (while deriving $\mathcal{C}(d)$ via $\mathcal{A}(d-1)$ requires $d \ge 5$).
- **Formalization**:
  - `prop_C_step` proves $\mathcal{C}(d - 1) \implies \mathcal{C}(d)$ under $4 \le d$.
  - `prop_C_step_of_ne_two` and `condC_step_iff_ne_two` prove the sharp dimension equivalence
    `(condC (d - 1) → condC d) ↔ d ≠ 2` across all $d \in \mathbb{N}$.

### 2. Case 2 reductions for penultimate rows $r_8 = 0102$ and $r_{11} = 0112$

- **Source location**: `main.tex:598-600`.
- **Source argument**: Claims that in type $t_2(d)$ (`main.tex:389`), penultimate row $r_{11}$
  reduces to $r_8$ by swapping $(a, b)$ and permuting values, and $r_8$ reduces to type $t_1(d)$
  with penultimate row $r_5$ by swapping coordinates $d - 1$ and $d$.
- **Note**: Type $t_2(d)$ only enforces
  $a_{[d-1]} \notin \{b_{[d-1]}, x_{[d-1]}, y_{[d-1]}\}$. Because row $r_8$ has $a_{d-1} = 0$,
  $b_{d-1} = 1$, a $t_2(d)$ configuration can still satisfy $a_{[d-2]} = b_{[d-2]}$; swapping the
  last two coordinates then produces $a_d = x_d = 0$, $b_d = 1$, $y_d = 2$ with
  $a_{[d-1]} = b_{[d-1]}$, violating the prefix-distinctness condition of $t_1(d)$
  (`erratumCase2R8`, `erratumCase2R8_isType1`, `erratumCase2R8_row3`,
  `erratumCase2R8_not_isType0`). Likewise, in row $r_{11} = 0112$, a $t_2(d)$ configuration can
  satisfy $b_{[d-2]} = x_{[d-2]}$, so swapping $(a, b)$ yields a configuration outside `IsType 1`
  under every coordinate split (`erratumCase2R11`, `erratumCase2R11_isType1`,
  `erratumCase2R11_row3`, `erratumCase2R11_swapAB_not_isType1`).
- **Formalization**: [`InductionCaseTwoThree.lean`](Papers/arxiv_2406_00401/InductionCaseTwoThree.lean)
  (`covered_of_isTypeCanon_one`) replaces those reductions with direct three-layer restricted-type
  constructions via `stitch_case2` and `claim_auxiliary_coordinates_general` part `(ii)` for both
  $r_8$ and $r_{11}$.

### 3. Case 3 reductions for penultimate rows $r_5 = 0012$, $r_{11} = 0112$, and $r_{12} = 0120$

- **Source location**: `main.tex:620-624`.
- **Source argument**: Claims that in type $t_3(d)$ (`main.tex:390`), swapping the last two
  coordinates reduces $r_5$ to $t_2(d)$ ($r_7$) and reduces $r_{12}$ (after swapping $x$ and $y$)
  to $t_1(d)$ ($r_9$), while swapping $(a, b)$ and $(x, y)$ reduces $r_{11}$ to $r_{12}$.
- **Note**: Type $t_3(d)$ imposes no prefix-distinctness requirement, so a $t_3(d)$
  configuration can satisfy $a_{[d-2]} = x_{[d-2]}$ or $b_{[d-2]} = y_{[d-2]}$. In that case $r_5$
  fails `IsType 1` (`erratumCase3R5`, `erratumCase3R5_isType2`, `erratumCase3R5_row3`,
  `erratumCase3R5_not_isType1`), $r_{12}$ fails `IsType 0` (`erratumCase3R12`,
  `erratumCase3R12_isType2`, `erratumCase3R12_row3`, `erratumCase3R12_not_isType0`), and swapping
  $(a, b)$ on $r_{11}$ also fails `IsType 0` (`erratumCase3R11`, `erratumCase3R11_isType2`,
  `erratumCase3R11_row3`, `erratumCase3R11_swapAB_not_isType0`).
- **Formalization**: [`InductionCaseTwoThree.lean`](Papers/arxiv_2406_00401/InductionCaseTwoThree.lean)
  (`covered_of_isTypeCanon_two`) handles $r_5$, $r_{11}$, and $r_{12}$ directly via three-layer
  stitching (`stitch_case3`) using `claim_auxiliary_coordinates_general` part `(ii)`.

### 4. Auxiliary vertex pair `(v, y)` vs `(v, a)` in Case 2 row $r_{10}$

- **Source location**: `main.tex:770` (Case 2 table, row
  $r_{10} = 0111$, third layer).
- **Source entry**: For Layer 2 configuration $vwyx$ (written $(v, w, y, a)$ in `IsPhiCanon 2`
  notation) of type $t_3$, the `pairs` column specifies `(v, y)`, forcing $v'$ to agree with $y'$
  in one of the first $d - 2$ coordinates.
- **Note**: For a configuration $(a_L, b_L, x_L, y_L) = (v, w, y, a)$ of canonical type
  $t_3$, restricted type $\phi_3$ (`main.tex:424`) requires either $v$ to agree with $a$ (first
  vertex with fourth) or $w$ to agree with $y$ (second vertex with third) in a coordinate of
  $[d - 1]$. Forcing only $v'_i = y'_i$ can fail $\phi_3$ (`erratumCase2R10PaperL2`,
  `not_isPhi_case2R10_paper`), whereas choosing $(v, a)$ satisfies $\phi_3$
  (`erratumCase2R10RepairedL2`, `isPhi_case2R10_repaired`).
- **Formalization**: [`InductionCaseTwoThree.lean`](Papers/arxiv_2406_00401/InductionCaseTwoThree.lean)
  (`covered_of_isTypeCanon_one`, $r_{10}$ branch) applies
  `claim_auxiliary_coordinates_general` part `(ii)` so $v'$ agrees with $a'$ in a coordinate of
  $[d - 2]$, certifying `IsPhi 2` on Layer 2.

## Source & Attribution

- **Title**: *Loose Hamilton paths in the 3-uniform cube hypergraph*
- **Author(s)**: Oliver Cooley, Johannes Machata, Matija Pasch
- **Copyright**: Copyright © 2024 Oliver Cooley, Johannes Machata, Matija Pasch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00401 (`arXiv:2406.00401v2`, `arXiv:2406.00401v2`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Notes

- **Unconditional under standard Lean axioms**: All definitions, structural lemmas, propositions,
  corollaries, small-dimension classifications, matching bounds, base-case verification ($d = 4$),
  inductive step, and the main theorem (`thm_cube_lHc`, proving that $\mathcal{Q}_d^3$ is loose
  Hamilton connected for all $d \ge 4$, together with the full characterization across all
  $d \in \mathbb{N}$) are proved unconditionally under `propext`, `Classical.choice`, and
  `Quot.sound`.
- **Kernel-checked $d = 4$ base case**: Instead of external C++/Python verification or
  `native_decide`, `BaseCaseData.lean` encodes 242 packed loose-path witnesses in $\mathcal{Q}_4^3$
  and a static lookup trie, and `BaseCase.lean` lifts kernel evaluation (`witnessTree_valid`,
  `allMonotone_ok`) to genuine `LoosePath` coverings for every configuration in $A_4$ while proving
  `cfgA, cfgB, cfgC, cfgD ∈ C_4 \ A_4`.
- **Open remarks in Section 5**: Section 5 (`Question 5.1`, asking about the threshold dimension
  $d_0(k)$ for $k \ge 4$) and the references to Berge Hamilton cycles and 2-vertex-connected
  2-factors in Machata's Bachelor's thesis are open research questions/background remarks in the
  concluding section and are neither claimed as theorems nor axiomatized.
- **Formalization notes**: Four mathematical discrepancies in `main.tex`
  (the missing $4 \le d$ / $d \ne 2$ bound in Proposition 4.1, Case 2 reductions for $r_8, r_{11}$,
  Case 3 reductions for $r_5, r_{11}, r_{12}$, and the Case 2 $r_{10}$ pair entry `(v, y)` vs
  `(v, a)`) are demonstrated with compiling counterexamples in `ErrataCounterexamples.lean` and
  repaired in `InductionCaseTwoThree.lean` and `InductionStep.lean`; see
  `## Formalization Notes`.

## Shared Hypergraph Foundations

General hypergraph definitions used as canonical carriers live in
`PaperLib/Combinatorics/Hypergraph/LoosePath.lean`:

- `Hypergraph.LoosePath`, `Hypergraph.LooseCycle`: $k$-uniform loose paths and loose cycles of
  length $\ell$ (`k ≥ 2`) on an arbitrary hypergraph `Hypergraph V`.
- `Hypergraph.HasLooseHamiltonPath`, `Hypergraph.HasLooseHamiltonCycle`,
  `Hypergraph.IsLooseHamiltonConnected`: Hamiltonicity properties on hypergraphs.
- `Hypergraph.cubeHypergraphCoordPermIso`, `Hypergraph.cubeHypergraphCoordValuePermIso`:
  coordinate- and value-permutation automorphisms of `Hypergraph.cubeHypergraph k n`.
- `Hypergraph.not_hasLooseHamiltonCycle_cubeHypergraph_three`: odd-order parity obstruction for
  $3$-uniform loose Hamilton cycles in `cubeHypergraph 3 d`.
- `Hypergraph.IsMatching` (`PaperLib/Combinatorics/Hypergraph/Transversal.lean`): hypergraph
  matchings reused in `SmallDims.lean`.

## Module & Theorem Map

All paper declarations live in `namespace Papers.arxiv_2406_00401` and are exported by
[`Papers/arxiv_2406_00401.lean`](Papers/arxiv_2406_00401/):

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2406_00401/Basic.lean) | Sections 1.1, 2.1, 2.2 | `Q3`, `layerVert`, `liftEdge`, `layerLoosePath`, `Config`, `Config.Covered`, `CubeSym`, `SymEquiv`, `symEquiv_iff_covered` |
| [`Normalisation.lean`](Papers/arxiv_2406_00401/Normalisation.lean) | Section 2.2 | `firstTraversalRow`, `halfNormalize`, `normalizeConfig`, `Config.Normalized`, `symEquiv_iff_normalizeConfig_eq`, `workedExample_normalize` |
| [`Types.lean`](Papers/arxiv_2406_00401/Types.lean) | Section 3.1 | `IsTypeCanon`, `IsType`, `inC`, `condC`, `IsPhiCanon`, `IsPhi`, `inA`, `condA`, `isType_iff_exists_split`, `isPhi_iff_exists_split` |
| [`SmallDims.lean`](Papers/arxiv_2406_00401/SmallDims.lean) | Sections 1.1, 5 | `not_hasLooseHamiltonCycle_Q3`, `isLooseHamiltonConnected_Q3_{zero,one}`, `not_hasLooseHamiltonPath_Q3_{two,three}`, `cubeHypergraph_order_eq_loosePath_verts`, `isLooseHamiltonConnected_cubeHypergraph_one`, `not_hasLooseHamiltonPath_cubeHypergraph_{two,three}`, `exists_perfect_matching_Q3`, `looseHamiltonPath_matching_card_le`, `matching_bound_strict_lt` |
| [`Reductions.lean`](Papers/arxiv_2406_00401/Reductions.lean) | Sections 1.2, 4 | `observation_A_subset_C`, `cor_C_implies_A`, `prop_A_implies_lHc`, `claim_auxiliary_coordinates_general`, `claim_auxiliary_coordinates` |
| [`Stitching.lean`](Papers/arxiv_2406_00401/Stitching.lean) | Section 4 | `layerSwitch`, `stitch_case1`, `stitch_case2`, `stitch_case3`, `permutePenultAndNormalizeRow`, `row_fourteen_cases`, `liftAuxPair_distinct`, `lhp_of_condA` |
| [`BaseCaseChecker.lean`](Papers/arxiv_2406_00401/BaseCaseChecker.lean) | Section 3.2, App. A | `WTree`, `HintTrie`, `Tri`, `Trie4`, `witnessValid`, `checkMonoTuple`, `fastNormCode` |
| [`BaseCaseData.lean`](Papers/arxiv_2406_00401/BaseCaseData.lean) | Section 3.2, App. A | `witnessTree`, `witnessHintTrie`, `witnessTree_valid`, `allMonotone_ok` |
| [`BaseCase.lean`](Papers/arxiv_2406_00401/BaseCase.lean) | Section 3.2 | `cfgA`–`cfgD`, `cfgA_inC`–`cfgD_inC`, `cfgA_not_inA`–`cfgD_not_inA`, `prop_dim4` ($\mathcal{A}(4)$) |
| [`InductionCaseOne.lean`](Papers/arxiv_2406_00401/InductionCaseOne.lean) | Sections 4.1, 4.2 | `covered_of_isTypeCanon_zero_of_penult`, `covered_of_isTypeCanon_zero` |
| [`InductionCaseTwoThree.lean`](Papers/arxiv_2406_00401/InductionCaseTwoThree.lean) | Sections 4.1, 4.2 | `covered_of_isTypeCanon_one`, `covered_of_isTypeCanon_two` |
| [`InductionStep.lean`](Papers/arxiv_2406_00401/InductionStep.lean) | Sections 1.1, 1.2, 4 | `covered_of_isTypeCanon_{three,four}`, `lem_A_to_C_step`, `prop_C_step`, `condC_step_iff_ne_two`, `condA_ge_four`, `condC_ge_five`, `thm_cube_lHc`, `thm_cube_lHp`, `Q3_isLooseHamiltonConnected_iff`, `Q3_hasLooseHamiltonPath_iff` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2406_00401/ErrataCounterexamples.lean) | Section 4 | `condC_one`, `not_condC_two`, `not_condC_step_two`, `not_condC_three`, `erratumCase2R8*`, `erratumCase2R11*`, `erratumCase3R5*`, `erratumCase3R12*`, `erratumCase3R11*`, `not_isPhi_case2R10_paper`, `isPhi_case2R10_repaired` |
