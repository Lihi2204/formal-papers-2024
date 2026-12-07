# On The Axioms Of $\mathcal{M},\mathcal{N}$-Adhesive Categories (`arXiv:2401.12638`)

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Below are detailed mathematical descriptions, counterexamples (all proved under standard Lean
axioms), and adjusted formulations for the five statement discrepancies in `main.tex`:

1. **Lemma 2.20 (`main.tex:509-516`)**: `not_lemma_comma_literal` (repaired in
   `isMNAdhesive_comma` and `isMNAdhesive_comma_repaired`).
2. **Proposition 3.4 item (4) (`main.tex:692`)**:
   `not_isStableUnderComposition_npreadhesiveMorphisms` (repaired in
   `npreadhesiveMorphisms_isStableUnderComposition_of_pullbacks` and
   `npreadhesiveMorphisms_isStableUnderComposition`).
3. **Proposition 3.4 item (6) (`main.tex:694`)**:
   `not_isStableUnderComposition_nadhesiveMorphisms_of_pullbacks` (repaired in
   `nadhesiveMorphisms_isStableUnderComposition_of_pullbacks` and
   `nadhesiveMorphisms_isStableUnderComposition`).
4. **Corollary 5.6 (`main.tex:1384-1386`)**: `not_cor_made_literal` (repaired in
   `exists_sup_mem_subobjectPosetM_of_isMAdhesive`).
5. **Corollary 5.8 item (2) (`main.tex:1404`)**: `not_cor_mequiv_literal` (repaired
   in `isMAdhesive_tfae`).

Formalization target: Davide Castelnovo and Marino Miculan, *On The Axioms Of
$\mathcal{M},\mathcal{N}$-Adhesive Categories*, `arXiv:2401.12638`, Logical Methods in Computer
Science, Volume 21, Issue 1 (March 6, 2025), `10.46298/lmcs-21(1:22)2025` (`main.tex`).

All five discrepancies below are repairable statement omissions: every downstream result in the
paper holds and is formalized in full under the adjusted formulations, and each literal statement is
accompanied by an explicit counterexample theorem proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Comma Category Construction (Lemma 2.20, `main.tex:509-516`)

- **Literal statement**: Assumes $\mathbf{X}$ is $(\mathcal{M},\mathcal{N})$-adhesive,
  $\mathbf{Y}$ is $(\mathcal{M}',\mathcal{N}')$-adhesive, $R \colon \mathbf{Y} \to \mathbf{Z}$
  preserves pullbacks, and "$L \colon \mathbf{X} \to \mathbf{Z}$ preserves
  $\mathcal{M},\mathcal{N}$-pushouts", concluding that $(L \downarrow R)$ is
  $(\mathcal{M}\downarrow\mathcal{M}', \mathcal{N}\downarrow\mathcal{N}')$-adhesive.
- **Note**: In the proof, pushing out along $\mathcal{M}\downarrow\mathcal{M}'$ (or along
  $\mathcal{N}\downarrow\mathcal{N}'$) in $(L \downarrow R)$ requires $L$ to preserve pushouts
  along $\mathcal{M}$ (with arbitrary second leg) and pushouts along $\mathcal{N}$ separately, not
  merely $(\mathcal{M},\mathcal{N})$-pushouts whose two span legs lie in $\mathcal{M}$ and
  $\mathcal{N}$ simultaneously. (As a minor typographical note, `main.tex:514` omits the prime
  on the second argument of $\mathcal{N}\downarrow\mathcal{N}'$, whereas `main.tex:511` and
  Example 2.23 use $\mathcal{N}\downarrow\mathcal{N}'$.)
- **Counterexample (`Papers.arxiv_2401_12638.not_lemma_comma_literal`)**:
  In `Constructions.lean`, take $\mathbf{X} = \mathbf{Y} = \mathbf{Z} = \mathrm{Type}_0$,
  $(\mathcal{M}, \mathcal{N}) = (\mathrm{Mono}, \mathrm{Iso})$,
  $(\mathcal{M}', \mathcal{N}') = (\mathrm{Mono}, \mathrm{Mor})$, $R = \mathrm{Id}$, and
  $L(A) = (\mathrm{Nonempty}\, A \to \mathrm{Bool})$. Since every $(\mathcal{M},\mathcal{N})$-pushout
  in $\mathbf{X}$ has an isomorphism leg, $L$ preserves all $(\mathcal{M},\mathcal{N})$-pushouts
  and $R$ preserves pullbacks; yet pushout stability of $\mathcal{M}\downarrow\mathcal{M}'$ fails
  in $(L \downarrow R)$ on the pushout of $(\emptyset \to 1, 1 \to \mathrm{Bool})$ along
  $(\emptyset \to 1, 1 \to 1)$.
- **Formalization**: `isMNAdhesive_comma` (assuming $L$ preserves pushouts along $\mathcal{M}$ and
  pushouts along $\mathcal{N}$) and `isMNAdhesive_comma_repaired` (assuming
  `[PreservesColimitsOfShape WalkingSpan L]`).

### 2. Composition of $\mathcal{N}$-Preadhesive Morphisms (Proposition 3.4 item (4), `main.tex:692`)

- **Literal statement**: For a matching class $\mathcal{N}$ on a category $\mathbf{X}$, asserts
  that $\mathcal{N}_{\mathsf{pa}}$ is closed under composition without assuming existence of the
  pullbacks used in the vertical-pasting proof (`main.tex:722-726`).
- **Note**: Verifying pullback stability of the composite pushout of $m_2 \circ m_1$ along
  $n \in \mathcal{N}$ requires pulling back along the cobase change $p_2 \in \mathcal{N}$ and
  along the pushout leg $q_1$ of $m_2$ along $p_2$; without these pullbacks,
  $\mathcal{N}_{\mathsf{pa}}$ need not be closed under composition.
- **Counterexample (`Papers.arxiv_2401_12638.not_isStableUnderComposition_npreadhesiveMorphisms`)**:
  In `PreadhesiveMorphisms.lean`, a 12-object finite poset category (`PropDec4Obj`) with matching
  class `propDec4N` exhibits two $\mathcal{N}$-preadhesive morphisms (`6 ⟶ 7` and `7 ⟶ 8`) whose
  composite (`6 ⟶ 8`) fails to be $\mathcal{N}$-preadhesive because a required intermediate
  pullback fails to exist.
- **Formalization**: `npreadhesiveMorphisms_isStableUnderComposition_of_pullbacks` (assuming
  pullbacks along $\mathcal{N}$ (`hpbN`) and along pushouts of $\mathcal{N}$-preadhesive morphisms
  along $\mathcal{N}$ (`hpbPush`)) and `npreadhesiveMorphisms_isStableUnderComposition` (under
  `[HasPullbacks C]`).

### 3. Composition of $\mathcal{N}$-Adhesive Morphisms (Proposition 3.4 item (6), `main.tex:694`)

- **Literal statement**: For a matching class $\mathcal{N}$ on a category $\mathbf{X}$ having
  pullbacks along $\mathcal{N}$-adhesive arrows, asserts that $\mathcal{N}_{\mathsf{a}}$ is closed
  under composition.
- **Note**: In the pasting proof (`main.tex:729-736`), decomposing the pullback of
  $m_2 \circ m_1$ requires pulling back along $\mathcal{N}$-adhesive morphisms, and verifying
  pullback stability of the resulting pasted pushout additionally requires pulling back along the
  pushout leg $s_1$ of an $\mathcal{N}$-adhesive morphism along an arrow in $\mathcal{N}$.
  Existence of pullbacks solely along $\mathcal{N}$-adhesive arrows does not guarantee existence of
  pullbacks along such pushout legs.
- **Counterexample (`Papers.arxiv_2401_12638.not_isStableUnderComposition_nadhesiveMorphisms_of_pullbacks`)**:
  In `PreadhesiveMorphisms.lean`, a 15-object finite poset category (`PropDec6Obj`) with matching
  class `propDec6N` satisfies `IsMatchingClass propDec6N` and admits pullbacks along every
  $\mathcal{N}$-adhesive morphism, yet `0 ⟶ 7` and `7 ⟶ 8` are $\mathcal{N}$-adhesive while their
  composite `0 ⟶ 8` is not $\mathcal{N}$-adhesive (pullback stability fails for the pushout of
  `0 ⟶ 2` along `0 ⟶ 8` over `4 ⟶ 11`, where `7 ⟶ 8` pushed out along `7 ⟶ 10` lacks a pullback
  along `4 ⟶ 11`).
- **Formalization**: `nadhesiveMorphisms_isStableUnderComposition_of_pullbacks` (assuming pullbacks
  along $\mathcal{N}$-adhesive morphisms (`hpbAd`) and along pushouts of $\mathcal{N}$-adhesive
  morphisms along $\mathcal{N}$ (`hpbPush`)) and `nadhesiveMorphisms_isStableUnderComposition`
  (under `[HasPullbacks C]`).

### 4. Binary Suprema in $\mathcal{M}$-Adhesive Categories (Corollary 5.6, `main.tex:1384-1386`)

- **Literal statement**: Assumes $\mathbf{X}$ has pullbacks, $\mathcal{M}$ is a stable system of
  monomorphisms, and $\mathbf{X}$ is $\mathcal{M}$-adhesive, concluding that any two elements
  $[m], [n] \in \mathsf{Sub}_{\mathcal{M}}(X)$ have a supremum in $(\mathsf{Sub}(X), \le)$ lying
  in $\mathsf{Sub}_{\mathcal{M}}(X)$.
- **Note**: Omits the standing hypothesis that $\mathcal{M}$ contains all split
  monomorphisms (which is assumed explicitly in Proposition 2.29, Corollary 2.34, and
  Corollary 5.8). Without split monomorphisms in $\mathcal{M}$, Theorem 5.5 (with
  $\mathcal{N} = \mathrm{Mor}$) does not apply, and $\mathcal{M}$ need not be closed under binary
  joins.
- **Counterexample (`Papers.arxiv_2401_12638.not_cor_made_literal`)**:
  In `AdhesivityToUnions.lean`, take $\mathbf{X} = (\mathrm{Discrete}(\mathrm{Bool}) \to \mathrm{Type}_0)$
  and let $\mathcal{M}$ consist of monomorphisms $\eta$ such that either $\eta$ is an isomorphism or
  some component of the domain of $\eta$ is empty. Then $\mathcal{M}$ is a stable system of
  monomorphisms and $\mathbf{X}$ is $\mathcal{M}$-adhesive, yet for the constant object
  $X = (\mathrm{Bool}, \mathrm{Bool})$, the subobjects $(\emptyset, 1) \rightarrowtail X$ and
  $(1, \emptyset) \rightarrowtail X$ belong to $\mathsf{Sub}_{\mathcal{M}}(X)$ while their
  supremum $(1, 1) \rightarrowtail X$ in $\mathsf{Sub}(X)$ does not belong to
  $\mathsf{Sub}_{\mathcal{M}}(X)$.
- **Formalization**: `exists_sup_mem_subobjectPosetM_of_isMAdhesive` adding
  `splitMonomorphisms C ≤ M`.

### 5. Characterization of $\mathcal{M}$-Adhesivity (Corollary 5.8 item (2), `main.tex:1404`)

- **Literal statement**: Assuming $\mathbf{X}$ has pullbacks and $\mathcal{M}$ is a stable system
  of monomorphisms containing all split monomorphisms, item (2) literally states: "every
  $\mathcal{M}$-pushout square is Van Kampen and for every object $X$, any two
  $[m], [n] \in \mathsf{Sub}_{\mathcal{M}}(X)$ have a supremum in $(\mathsf{Sub}(X), \le)$
  belonging to $\mathsf{Sub}_{\mathcal{M}}(X)$".
- **Note**: Item (2) requires existing $\mathcal{M}$-pushout squares to be Van Kampen,
  without asserting that pushouts along morphisms in $\mathcal{M}$ exist. Without existence of
  $\mathcal{M}$-pushouts, item (2) does not imply $\mathcal{M}$-adhesivity in item (1).
- **Counterexample (`Papers.arxiv_2401_12638.not_cor_mequiv_literal`)**:
  In `AdhesivityToUnions.lean`, take the two-object category `MEqObj` (objects `false, true`; two
  endomorphisms on `true` given by `Bool` under `xor`, one morphism `m : false ⟶ true` absorbed by
  the involution, no `true ⟶ false` morphisms) with $\mathcal{M} = \mathrm{Mono}$. This category
  has pullbacks, $\mathcal{M}$ is a stable system of monomorphisms containing all split
  monomorphisms, every existing $\mathcal{M}$-pushout square has an isomorphism leg and is therefore
  Van Kampen, and $\mathsf{Sub}_{\mathcal{M}}(X)$ is closed under binary suprema, yet `HasPushout m m`
  fails and hence $\mathbf{X}$ is not $\mathcal{M}$-adhesive.
- **Formalization**: `isMAdhesive_tfae` explicitly adding existence of pushouts along morphisms in
  $\mathcal{M}$ to item (2).

---

### Minor Typographical Adjustments in Diagrams and Proofs

These do not affect the validity of the statements in `main.tex` and are documented here for source traceability:

- **Proof of Theorem 5.5 (`main.tex:1257, 1296`)**: In the first diagram at
  `main.tex:1257`, the bottom-left arrow printed as $u_2$ stands for $u_1 : N \to U$, and at
  `main.tex:1253` the domain of $e_u$ printed as $Y$ stands for $U$. At `main.tex:1296`, applying
  Lemma 2.7 uses the pullback property of $(m_1, e_u \circ u_2, a \circ b, e_1)$ and
  $(m_2, e_u \circ u_2, a \circ b, e_2)$, which is deduced from the Van Kampen cube with top
  $(p_1, p_1, m_1, m_2)$ and bottom $(e_u \circ u_1, e_u \circ u_1, e_1, e_2)$.
- **Diagrams in Lemma 6.4 and Lemma 6.5 (`main.tex:1454, 1469, 1480-1481, 1501`)**:
  With $m : N \to Y$, $n : N \to Z$, $p : Z \to X$, and $q : Y \to X$, the contravariant functor $F$
  maps $q$ to $F(q) : F(X) \to F(Y)$ followed by $F(m) : F(Y) \to F(N)$, and $p$ to
  $F(p) : F(X) \to F(Z)$ followed by $F(n) : F(Z) \to F(N)$. The printed diagrams swap the labels
  $F(p)/F(q)$ (and $F(m)/F(n)$ at `main.tex:1454`); the Lean formalization uses the well-typed
  arrows matching the domain/codomain assignments at `main.tex:1452, 1478, 1508`.

## Source & Attribution

- **Title**: *On The Axioms Of $\mathcal{M},\mathcal{N}$-Adhesive Categories*
- **Author(s)**: Davide Castelnovo, Marino Miculan
- **Copyright**: Copyright © 2025 Davide Castelnovo, Marino Miculan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12638 (`arXiv:2401.12638v7`); DOI: https://doi.org/10.46298/lmcs-21(1:22)2025; Logical Methods in Computer Science, Volume 21, Issue 1 (March 6, 2025) lmcs:12930
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all compiled mathematical definitions, constructions, lemmas,
propositions, theorems, corollaries, and examples in Sections 2–6 of `main.tex`
(Section 1 is introductory and Section 7 summarizes conclusions and open directions). All proofs are
completed inside `namespace Papers.arxiv_2401_12638` and verified **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Five minor literal statement discrepancies in `main.tex` (where a required hypothesis was omitted
or slightly under-stated) are accompanied by explicit counterexamples on genuine categories and proved
under adjusted formulations; all downstream results are formalized in full (`## Formalization Notes`).

### Canonical Shared Carriers Used

Rather than re-proving background category theory or topos theory locally, statements use canonical
shared carriers from `Mathlib` and `PaperLib`:

- **Adhesivity, Van Kampen, and morphism classes** (`Mathlib`): `CategoryTheory.Adhesive`,
  `CategoryTheory.IsPushout.IsVanKampen`, `CategoryTheory.IsUniversalColimit`,
  `CategoryTheory.MorphismProperty.{monomorphisms,isomorphisms,regularMono}`,
  `CategoryTheory.Subobject`.
- **Sites and sheaf topoi** (`Mathlib`): `CategoryTheory.Coverage`,
  `CategoryTheory.GrothendieckTopology`, `CategoryTheory.GrothendieckTopology.Subcanonical`,
  `CategoryTheory.Sheaf`, `CategoryTheory.GrothendieckTopology.yoneda`,
  `CategoryTheory.GrothendieckTopology.uliftYoneda`.
- **Elementary topoi and exactness** (`PaperLib.CategoryTheory.Logic.{ElementaryTopos,ToposExactness,SliceTopos}`):
  `IsElementaryTopos`, `hasFiniteColimits_of_isElementaryTopos`,
  `isUniversalColimit_of_isElementaryTopos`,
  `isPullback_and_mono_of_isPushout_mono_of_isElementaryTopos`, `isElementaryTopos_sheaf`
  (elementary topos structure on `Sheaf J (Type (max u v))` without a smallness assumption on `D`).

---

## Module Layout

| File | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2401_12638.lean` | Umbrella | Re-exports all 11 modules below |
| `Papers/arxiv_2401_12638/Squares.lean` | §2.1 (`main.tex:274-401`) | `IsStablePushout`, `isPullback_paste_horiz_iff`, `existsUnique_cube_pullback_lift`, `isPushout_paste_horiz_iff`, `isPullback_and_mono_of_isVanKampen`, `isPullback_right_of_isStablePushout` |
| `Papers/arxiv_2401_12638/Defs.lean` | §2.2, §2.3, §3, §4, §5 | `subobjectPosetM`, `splitMonomorphisms`, `IsPreadhesiveStructure`, `IsMNAdhesive`, `IsStableSystemOfMonos`, `IsMAdhesive`, `QuasiAdhesive`, `IsMatchingClass`, `npreadhesiveMorphisms`, `nadhesiveMorphisms`, `adhesiveMorphisms`, `IsMNUnion`, `IsClosedUnderMNUnions`, `IsCodiagonal`, `codiagonal`, `isMNCodiagonal` |
| `Papers/arxiv_2401_12638/Constructions.lean` | §2.2–2.3 (`main.tex:490-656`) | `isMNAdhesive_pi`, `isMNAdhesive_functor`, `isMNAdhesive_fullSubcategory`, `isMNAdhesive_comma`, `isMNAdhesive_comma_repaired`, `not_lemma_comma_literal`, `mem_of_comp_mono`, `IsMAdhesive.isStableUnderCobaseChange`, `adhesive_iff_isMAdhesive`, `isMAdhesive_regularMono_iff`, `isMAdhesive_iff_isMNAdhesive_top`, `adhesive_iff_isMNAdhesive`, `quasiAdhesive_iff_isMNAdhesive` |
| `Papers/arxiv_2401_12638/PreadhesiveMorphisms.lean` | §3 (`main.tex:658-858`) | `IsMNAdhesive.isMatchingClass_right`, `IsMNAdhesive.le_nadhesiveMorphisms`, `nadhesiveMorphisms_isStableUnderComposition`, `not_isStableUnderComposition_npreadhesiveMorphisms`, `not_isStableUnderComposition_nadhesiveMorphisms_of_pullbacks`, `adhesiveMorphisms_le_regularMono`, `isPreadhesiveStructure_adhesiveMorphisms`, `mono_and_isLUB_of_isPullback_isPushout`, `exists_isMNUnion_pushout` |
| `Papers/arxiv_2401_12638/DirectedGraphs.lean` | §2.2 (`main.tex:519-524`) | `DirectedGraph`, `adhesive_directedGraph`, `SimpleDirectedGraph`, `regularMono_sgraph_iff_inducedSubgraph`, `isMNAdhesive_sgraph_reg_mono`, `isMNAdhesive_sgraph_mono_reg` |
| `Papers/arxiv_2401_12638/DirectedAcyclicGraphs.lean` | §2.2 (`main.tex:519-524`) | `DirectedAcyclicGraph`, `downwardClosedDAG`, `isMNAdhesive_dag`, `dagVertexForget`, `dagEdgeForget` |
| `Papers/arxiv_2401_12638/TreeOrders.lean` | §2.2 (Example 2.22, `main.tex:526-530`) | `TreeOrder`, `treeForget`, `adhesive_treeOrder`, `HGraph`, `adhesive_hGraph` |
| `Papers/arxiv_2401_12638/HierarchicalGraphs.lean` | §2.2 (Example 2.23, `main.tex:533-554`) | `SGraphGraphs`, `isMNAdhesive_sgraphGraphs`, `DAGGraphs`, `isMNAdhesive_dagGraphs`, `isMNAdhesive_comma_dagEdgeForget`, `not_isMNAdhesive_comma_sgraphEdgeForget`, `HGraphHyp`, `SGraphHyp`, `DAGHyp`, `adhesive_hGraphHyp`, `isMNAdhesive_sgraphHyp`, `isMNAdhesive_dagHyp` |
| `Papers/arxiv_2401_12638/UnionsToAdhesivity.lean` | §4 (`main.tex:860-1091`) | `isPushout_and_isPullback_kernelPairDiag` (Lemma 4.2), `isPullback_right_of_stablePushout_cube` (Lemma 4.3), `isPullback_right_of_nadhesive_cube` (Corollary 4.4), `isMNAdhesive_of_isClosedUnderMNUnions` (Theorem 4.5), `adhesive_of_monomorphisms_le_adhesiveMorphisms`, `quasiAdhesive_of_regularMono_le_adhesiveMorphisms` (Corollary 4.6), `isMAdhesive_of_closedUnderUnions` (Corollary 4.7), `isStablePushout_of_isElementaryTopos` (Proposition 4.10), `isPullback_and_mono_of_isPushout_mono_of_topos` (Lemma 4.11), `monomorphisms_le_adhesiveMorphisms_of_isElementaryTopos`, `adhesive_of_isElementaryTopos_via_unions` (Corollary 4.13) |
| `Papers/arxiv_2401_12638/AdhesivityToUnions.lean` | §5 (`main.tex:1092-1413`) | `isColimitCodiagonalCofork`, `isEqualizer_of_isPullback_codiagonal` (Lemma 5.2), `hasPushout_self_of_isMNUnion`, `exists_epi_mem_factorization_of_isMNUnion` (Lemma 5.3), `isClosedUnderMNUnions_of_isMNAdhesive` (Theorem 5.5), `exists_sup_mem_subobjectPosetM_of_isMAdhesive`, `not_cor_made_literal`, `isMNAdhesive_iff_le_nadhesive_and_isClosedUnderMNUnions` (Corollary 5.7), `exists_sup_subobject_of_le_adhesiveMorphisms` (Remark 5.9), `isMAdhesive_tfae` (Corollary 5.8), `not_cor_mequiv_literal` |
| `Papers/arxiv_2401_12638/ToposEmbedding.lean` | §6 (`main.tex:1414-1545`) | `mnCoverage`, `mnGrothendieckTopology`, `isSheaf_mnGrothendieckTopology_iff` (Lemma 6.4), `isSheaf_mnGrothendieckTopology_iff_map_isPullback` (Lemma 6.5), `subcanonical_mnGrothendieckTopology`, `mnYoneda`, `mnUliftYoneda`, `isPushout_map_mnYoneda`, `isPushout_map_mnUliftYoneda`, `isElementaryTopos_mnSheaf`, `exists_elementaryTopos_embedding_of_isMNAdhesive`, `nonvacuity_mnEmbedding_type`, `nonvacuity_proper_mnAdhesive_sgraph` |

---
