# Formalization of arXiv:2401.02775 — *Every group-embeddable monoid arises as the bimorphism monoid of some graph*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Statement discrepancies found in `main.tex` (*Every
group-embeddable monoid arises as the bimorphism monoid of some graph*, Thomas D. H. Coleman and
Isaac K. Dilley, `arXiv:2401.02775v1`) are documented below with (1) exact source location,
(2) mathematical explanation of the counterexample, (3) compiling Lean 4 disproofs satisfying all
remaining original hypotheses, and (4) amended theorems.

---

### 1. Asymmetric literal top-layer adjacency relation in Coleman's half-ladder motivating example (Section 2, Example 2.2, line 272)

1. **Source location**: `main.tex` (`arXiv:2401.02775v1`), Section 2,
   Example 2.2, line 272 (`"$(a,1)\sim (b,1)$ if and only if $a\leq 0$ and $|a-b| = 1$"`),
   used in lines 324–342 (`"As $(0,1)$ is the only vertex of degree $2$..."`, `"sends the non-edge
   between $(0,1)$ and $(1,1)$ to the edge between $(-1,1)$ and $(0,1)$"`, and the Claim
   $\mathrm{Bi}(\Gamma) \cong (\mathbb{N}_0, +)$).
2. **Counterexample explanation**:
   - **Failure of symmetry as a literal relation**: Evaluating the printed condition
     $a \le 0 \land |a - b| = 1$ on the ordered pair $((0, 1), (1, 1))$ gives $0 \le 0$ and
     $|0 - 1| = 1$ (true), whereas on the reversed pair $((1, 1), (0, 1))$ it requires $1 \le 0$
     (false). Consequently, the printed relation is not symmetric and cannot be the adjacency
     relation of any undirected `SimpleGraph (ℤ × Fin 2)`.
   - **Failure of the symmetrized relation**: Symmetrizing the printed relation into an undirected
     simple graph (`SimpleGraph.fromRel`) turns $a \le 0 \land |a - b| = 1$ into
     $(a \le 0 \lor b \le 0) \land |a - b| = 1$, which makes $(0, 1)$ and $(1, 1)$ **adjacent**
     rather than a non-edge (contradicting line 326 and Figure 3) and gives $(0, 1)$
     neighborhood $\{(-1, 1), (1, 1), (0, 0)\}$ of degree $3 \ne 2$ (contradicting line 324, where
     $(0, 1)$ is asserted to have degree $2$).
   - **Formalization**: Requiring both top-layer endpoints to be non-positive,
     $a \le 0 \land b \le 0 \land |a - b| = 1$, restores symmetry, matches Figure 3,
     makes $\{(0, 1), (1, 1)\}$ a non-edge mapped by the leftward shift $(a, i) \mapsto (a - 1, i)$
     to $\{(-1, 1), (0, 1)\}$, makes $(0, 1)$ the unique vertex of degree $2$, and yields rigidity
     $\mathrm{Aut}(\Gamma) = 1$ together with $\mathrm{Bi}(\Gamma) \cong (\mathbb{N}_0, +)$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2401_02775/MotivatingExamples.lean`):
   - `Papers.arxiv_2401_02775.colemanLiteralRel_zero_one`
   - `Papers.arxiv_2401_02775.not_colemanLiteralRel_one_zero`
   - `Papers.arxiv_2401_02775.not_symmetric_colemanLiteralRel`
   - `Papers.arxiv_2401_02775.not_exists_simpleGraph_adj_iff_colemanLiteralRel`
   - `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_adj_zero_one`
   - `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_neighborSet_zero_one`
   - `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_ncard_neighborSet_zero_one_ne_two`
   - `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_degree_zero_one_ne_two`
4. **Amended theorems** (`Papers/arxiv_2401_02775/MotivatingExamples.lean`):
   - `Papers.arxiv_2401_02775.colemanLadderGraph`
   - `Papers.arxiv_2401_02775.colemanLadderGraph_degree_eq_two_iff`
   - `Papers.arxiv_2401_02775.not_colemanLadderGraph_adj_zero_one`
   - `Papers.arxiv_2401_02775.colemanLadderGraph_adj_colemanShift_zero_one`
   - `Papers.arxiv_2401_02775.isRigid_colemanLadderGraph`
   - `Papers.arxiv_2401_02775.existsUnique_colemanShift_pow_eq`
   - `Papers.arxiv_2401_02775.colemanLadderBimorphismMulEquiv`

## Source & Attribution

- **Title**: *Every group-embeddable monoid arises as the bimorphism monoid of some graph*
- **Author(s)**: Thomas D. H. Coleman, Isaac K. Dilley
- **Copyright**: Copyright © 2024 Thomas D. H. Coleman, Isaac K. Dilley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02775 (`arXiv:2401.02775v1`, submitted 2024-01-05); DOI: https://doi.org/10.5070/c64264240; Combinatorial Theory **4**(2) (2024), Paper No. 6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Status

- **Source**: `main.tex` (`arXiv:2401.02775v1`)
- **Root module**: `Papers/arxiv_2401_02775.lean` (`Papers.arxiv_2401_02775`)
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`)
- **Supporting `PaperLib` modules authored**:
  - `PaperLib.GroupTheory.Semigroup.GroupEmbeddable`
  - `PaperLib.Combinatorics.SimpleGraph.Bimorphism`
- **Reused `PaperLib` and `TauCeti` foundations**:
  - `PaperLib.GroupTheory.Semigroup.EnvelopingGroup`, `PaperLib.Combinatorics.SimpleGraph.KonigRay`, and `TauCeti.Combinatorics.SimpleGraph.Acyclic`

## Mathematical Highlights

1. **Main Universal Bimorphism Realization Theorem (`MonoidRealization.lean`)**:
   - Proves Theorem 1.1 in full universe-preserving generality with zero extra hypotheses (`Papers.arxiv_2401_02775.exists_simpleGraph_bimorphism_mulEquiv`): for every monoid `M : Type u` satisfying `Monoid.IsGroupEmbeddable M`, there exists a simple graph `Γ : SimpleGraph V` on `V : Type u` with `Nonempty (Γ.Bimorphism ≃* M)`.
   - Also establishes the left-to-right composition version (`Papers.arxiv_2401_02775.exists_simpleGraph_bimorphism_mulOpposite_mulEquiv`, matching the paper's left-to-right map composition convention via `MulOpposite`) and the complete if-and-only-if characterization (`Papers.arxiv_2401_02775.isGroupEmbeddable_iff_exists_simpleGraph_bimorphism_mulEquiv`).
   - Formalizes Construction 3.7 (`Papers.arxiv_2401_02775.modifiedCayleyBiGraph`), Lemma 3.8 (`Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_image_gadgetSet`), Corollary 3.9 (`Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_edge`, `Papers.arxiv_2401_02775.modifiedCayleyBiGroupMap_mul`), and Steps (1)–(3) of the proof of Theorem 1.1 (`Papers.arxiv_2401_02775.modifiedCayleyBiBimorphismMulEquiv` for `2 < #G` and `[Nontrivial B]`, sharpness at `B = ⊥`, and concrete realization of the non-commutative non-group monoid `FreeMonoid (Fin 2)` on `Papers.arxiv_2401_02775.freeMonoidFinTwoBiGraph`).
2. **Bottom-Layer Modified Cayley Graphs & De Groot–Sabidussi Group Realization (`ModifiedCayley.lean`)**:
   - Formalizes Construction 3.3 (`Papers.arxiv_2401_02775.modifiedCayleyGraph`), Lemma 3.4 (`Papers.arxiv_2401_02775.modifiedCayleyBimorphism_image_gadgetSet`), Corollary 3.5 (`Papers.arxiv_2401_02775.modifiedCayleyBimorphism_edge`, `Papers.arxiv_2401_02775.modifiedCayleyGroupMap_mul`), and Proposition 3.6 (`Papers.arxiv_2401_02775.modifiedCayleyAutMulEquivBimorphism`, `Papers.arxiv_2401_02775.modifiedCayleyBimorphismMulEquiv`, `Papers.arxiv_2401_02775.modifiedCayleyAutMulEquiv`) for all groups with `2 < #G` (strictly generalizing `|G| > 3` to `|G| ≥ 3`).
   - Proves sharpness of `2 < #G` via an explicit non-left-multiplication involution on `modifiedCayleyGraph (Multiplicative (ZMod 2))` (`Papers.arxiv_2401_02775.isEmpty_modifiedCayleyBimorphism_mulEquiv_zmod_two`) and deduces the full de Groot–Sabidussi theorem for all groups `G : Type u` (`Papers.arxiv_2401_02775.exists_simpleGraph_bimorphism_and_aut_mulEquiv_group`).
3. **Transfinite De Groot Rigid & Bimorphism-Rigid Tree Gadgets (`RigidGadgets.lean`)**:
   - Formalizes Construction 3.1 (`Papers.arxiv_2401_02775.deGrootGraph`, `Papers.arxiv_2401_02775.IsDeGrootBranching`), proving every gadget is a tree with unique degree-`1` leaf `p`, rigid, and bimorphism-rigid.
   - Constructs universe-preserving transfinite aleph families `Papers.arxiv_2401_02775.deGrootFamilyGraph` above any cardinal threshold `κ₀ : Cardinal.{u}`, proving Lemma 3.2 (`Papers.arxiv_2401_02775.deGrootGraph_bimorphismEquiv_iff_nonempty_iso`, `Papers.arxiv_2401_02775.bimorphismEquiv_deGrootFamilyGraph_iff`, `Papers.arxiv_2401_02775.not_exists_injective_hom_deGrootFamilyGraph_of_ne`) and de Groot's rigid family theorem (`Papers.arxiv_2401_02775.exists_family_rigid_simpleGraph`).
4. **Motivating Examples, Cancellation Remarks & Statement Discrepancy Analysis (`MotivatingExamples.lean`)**:
   - Formalizes group-embeddability of `Γ.Bimorphism` (`Papers.arxiv_2401_02775.isGroupEmbeddable_bimorphism`), two-sided and one-sided cancellation laws for `Bimorphism`, `MonoEnd`, and `EpiEnd` under both right-to-left and left-to-right composition (with counterexamples to the opposite cancellation laws), bimorphism-rigidity of the one-way ray `natRayGraph` (`Papers.arxiv_2401_02775.isEmpty_natRayGraph_bimorphism_mulEquiv_multiplicative_nat`), and Coleman's half-ladder Example 2.2 (`Papers.arxiv_2401_02775.colemanLadderBimorphismMulEquiv : colemanLadderGraph.Bimorphism ≃* Multiplicative ℕ`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Theorem 1.1 & converse/finite/group remarks (lines 167–180) | `MonoidRealization.lean`, `MotivatingExamples.lean`, `ModifiedCayley.lean`, `GroupEmbeddable.lean`, `Bimorphism.lean` | `Papers.arxiv_2401_02775.exists_simpleGraph_bimorphism_mulEquiv`, `Papers.arxiv_2401_02775.exists_simpleGraph_bimorphism_mulOpposite_mulEquiv`, `Papers.arxiv_2401_02775.isGroupEmbeddable_iff_exists_simpleGraph_bimorphism_mulEquiv`, `Papers.arxiv_2401_02775.isGroupEmbeddable_bimorphism`, `Monoid.exists_group_mulEquiv_of_finite_of_isGroupEmbeddable`, `SimpleGraph.bimorphismMulEquivAutOfFinite`, `Papers.arxiv_2401_02775.exists_simpleGraph_bimorphism_and_aut_mulEquiv_group` |
| Sec. 2, Example 2.1 (ray example, lines 189–255) | `MotivatingExamples.lean` | `Papers.arxiv_2401_02775.natRayGraph_bimorphism_eq_one`, `Papers.arxiv_2401_02775.natRayGraphBimorphismMulEquivPUnit`, `Papers.arxiv_2401_02775.isEmpty_natRayGraph_bimorphism_mulEquiv_multiplicative_nat` |
| Sec. 2, Example 2.2 & Claim $\mathrm{Bi}(\Gamma) \cong (\mathbb{N}_0, +)$ (lines 267–345) | `MotivatingExamples.lean` | `Papers.arxiv_2401_02775.not_exists_simpleGraph_adj_iff_colemanLiteralRel`, `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_degree_zero_one_ne_two`, `Papers.arxiv_2401_02775.colemanLadderGraph`, `Papers.arxiv_2401_02775.isRigid_colemanLadderGraph`, `Papers.arxiv_2401_02775.colemanShift`, `Papers.arxiv_2401_02775.existsUnique_colemanShift_pow_eq`, `Papers.arxiv_2401_02775.colemanLadderBimorphismMulEquiv` |
| Sec. 3, Construction 3.1, Lemma 3.2 & Tree remark (lines 362–533) | `RigidGadgets.lean`, `Bimorphism.lean` | `Papers.arxiv_2401_02775.deGrootGraph`, `Papers.arxiv_2401_02775.IsDeGrootBranching`, `Papers.arxiv_2401_02775.isTree_deGrootGraph`, `Papers.arxiv_2401_02775.isRigid_deGrootGraph`, `Papers.arxiv_2401_02775.deGrootGraph_bimorphismEquiv_iff_nonempty_iso`, `Papers.arxiv_2401_02775.bimorphismEquiv_deGrootFamilyGraph_iff`, `Papers.arxiv_2401_02775.isBimorphismRigid_deGrootGraph`, `SimpleGraph.not_exists_injective_hom_of_card_ne`, `SimpleGraph.IsTree.bimorphismMulEquivAut`, `Papers.arxiv_2401_02775.exists_family_rigid_simpleGraph` |
| Sec. 3, Construction 3.3, Lemma 3.4, Corollary 3.5, Proposition 3.6 (lines 537–697) | `ModifiedCayley.lean` | `Papers.arxiv_2401_02775.modifiedCayleyGraph`, `Papers.arxiv_2401_02775.modifiedCayleyGadgetSet`, `Papers.arxiv_2401_02775.modifiedCayleyGadgetIso`, `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_image_gadgetSet`, `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_edge`, `Papers.arxiv_2401_02775.modifiedCayleyGroupMap_mul`, `Papers.arxiv_2401_02775.modifiedCayleyAutMulEquivBimorphism`, `Papers.arxiv_2401_02775.modifiedCayleyBimorphismMulEquiv`, `Papers.arxiv_2401_02775.modifiedCayleyAutMulEquiv`, `Papers.arxiv_2401_02775.isEmpty_modifiedCayleyBimorphism_mulEquiv_zmod_two` |
| Sec. 3, Construction 3.7, Lemma 3.8, Corollary 3.9, Proof of Theorem 1.1 (lines 703–881) | `MonoidRealization.lean` | `Papers.arxiv_2401_02775.modifiedCayleyBiGraph`, `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_image_gadgetSet`, `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_edge`, `Papers.arxiv_2401_02775.modifiedCayleyBiGroupMap_mul`, `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_top`, `Papers.arxiv_2401_02775.modifiedCayleyBiLeftMul_preserve_adj_iff`, `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphismMulEquiv`, `Papers.arxiv_2401_02775.freeMonoidFinTwoBiGraphBimorphismMulEquiv` |
| Sec. 3, Cancellation remarks ahead of Questions 3.10–3.11 (lines 883–893) | `MotivatingExamples.lean`, `GroupEmbeddable.lean`, `Bimorphism.lean` | `Semigroup.isLeftCancelMul_iff_forall_injective`, `Papers.arxiv_2401_02775.isCancelMul_bimorphism`, `Papers.arxiv_2401_02775.instIsRightCancelMulMonoEndMulOpposite`, `Papers.arxiv_2401_02775.instIsLeftCancelMulEpiEndMulOpposite`, `Papers.arxiv_2401_02775.not_isLeftCancelMul_monoEnd_mulOpposite_bot_nat`, `Papers.arxiv_2401_02775.not_isRightCancelMul_epiEnd_mulOpposite_bot_nat` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/GroupTheory/Semigroup/GroupEmbeddable.lean` | 616 |
| `PaperLib/Combinatorics/SimpleGraph/Bimorphism.lean` | 1,288 |
| `Papers/arxiv_2401_02775/MotivatingExamples.lean` | 1,321 |
| `Papers/arxiv_2401_02775/RigidGadgets.lean` | 1,360 |
| `Papers/arxiv_2401_02775/ModifiedCayley.lean` | 1,301 |
| `Papers/arxiv_2401_02775/MonoidRealization.lean` | 1,449 |
| `Papers/arxiv_2401_02775.lean` | 159 |
| **Total (`Papers/arxiv_2401_02775*`)** | **5,590** |
| **Total including supporting `PaperLib` modules** | **7,494** |
