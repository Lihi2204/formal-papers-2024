module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Graff, "Homotopy braid groups are
   torsion-free", arXiv:2405.04422 (v1), https://arxiv.org/abs/2405.04422 (DOI:
   https://doi.org/10.1093/imrn/rnaf275). Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04422.TailHeadExchange

import Mathlib.Tactic.Abel

/-!
# Preliminaries on Homotopy Welded Braids, Arrow Calculus, and Artin Representation

This module formalizes Section 1 ("Preliminaries") of Graff's paper on torsion in homotopy braid
groups (`Homotopybraidtorsion.tex`):

1. **Classical embedding**: the homotopy braid group $hB_n$ injects into the homotopy welded
   braid group $hWB_n$ via `ofHomotopyBraid n`.
2. **Homotopy arrow calculus**:
   - Immersed $w$-trees (`ImmersedWTree n`), welded braid diagrams with an immersed $w$-tree
     (`WeldedWTreeDiagram n`), and strand-ordered unions of immersed $w$-trees (`WTreeUnion n`)
     formalize Section 1.2 (Definitions 1.4–1.7 and Lemmas 1.6, 1.8, 1.9) up to welded isotopy in
     `WeldedBraidGroup n` ($WB_n$) and welded link-homotopy in `HomotopyWeldedBraidGroup n`
     ($hWB_n$), with single-tail reversal `flipTailAt`, explicit commutator/grafted trees
     (`mergedTree`, `mergedTreeMid`, `graftTreeAt`), and no global strand-disjointness limits.
   - Algebraic `WTree n` surgery equivalences in `HomotopyWeldedBraidGroup n` used in Section 2
     are also re-exported verbatim.
3. **Homotopy welded Artin representation**: explicit action on the pure generators $\chi_{i,j}$,
   injectivity of `artinRep n : HomotopyWeldedBraidGroup n →* MulAut (ReducedFreeGroup n)`, and
   triviality of the action of a $w$-tree surgery on any generator off its head strand.
4. **Non-vacuity witnesses on `3` strands**: nontriviality of the classical generator
   `ofHomotopyBraid 3 (HomotopyBraidGroup.sigma 0)`, `WTree.nontrivialDegTwoThree.surgery`,
   `degTwoTreeThree_sondage_witness`, and `interleavedUnionThree_witness`.

## Main declarations

- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.homotopyBraid_injects_into_homotopyWeldedBraid`:
  injectivity of `ofHomotopyBraid n : HomotopyBraidGroup n →* HomotopyWeldedBraidGroup n`.
- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.immersedWTree_arrowIso_preserves_weldedSurgery`,
  `weldedWTreeDiagram_arrowIso_preserves_weldedSurgery`,
  `weldedWTreeDiagram_arrowIso_preserves_homotopySurgery`,
  `wTreeUnion_arrowIso_preserves_surgery`, `wTree_arrowIso_preserves_surgery`:
  arrow-isotopy invariance up to welded isotopy in `WeldedBraidGroup n` ($WB_n$) and welded
  link-homotopy in `HomotopyWeldedBraidGroup n` ($hWB_n$).
- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.weldedWTreeDiagram_repeated_surgery`,
  `wTreeUnion_repeated_remove`, `wTree_repeated_surgery_eq_self`:
  vanishing of repeated $w$-trees on welded diagrams and unions in `HomotopyWeldedBraidGroup n`.
- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.immersedWTree_head_reversal_welded`,
  `immersedWTree_tail_reversal_at_welded`, `weldedBraid_head_reversal`,
  `weldedBraid_tail_reversal_at`, `immersedWTree_tails_exchange_welded`,
  `immersedWTree_heads_exchange_welded`:
  welded-isotopy endpoint moves in `WeldedBraidGroup n` ($WB_n$) (single chosen tail reversal and
  explicit `mergedTree`).
- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.wTreeUnion_head_reversal`,
  `wTreeUnion_tail_reversal_at`, `wTreeUnion_tails_exchange`, `wTreeUnion_heads_exchange`,
  `wTreeUnion_head_tail_exchange`, `wTreeUnion_tail_head_exchange`:
  local endpoint moves on arbitrary valid `WTreeUnion n` diagrams in `HomotopyWeldedBraidGroup n`
  with explicit `mergedTreeMid` and `graftTreeAt` trees and no global strand-disjointness
  restrictions.
- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.wTree_head_reversal`,
  `wTree_tail_reversal`, `wTree_tails_exchange`, `wTree_heads_exchange`,
  `wTree_head_tail_exchange`:
  algebraic `WTree n` surgery-product formulations used in Section 2.
- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.pure_generator_chi_artinRep`:
  Artin action of the pure homotopy welded braid generator `chi i j hij`.
- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.homotopyWelded_artinRep_injective`:
  injectivity of `artinRep n`.
- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.wTree_artinRep_fixes_nonHead`:
  `artinRep n T.surgery` fixes `ReducedFreeGroup.of k` whenever `k ≠ T.head`.
- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.ofHomotopyBraid_sigma_zero_ne_one_three`,
  `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.wTree_nontrivialDegTwoThree_surgery_ne_one`,
  `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.degTwoTreeThree`,
  `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.degTwoTreeThree_sondage_witness`,
  `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.interleavedUnionThree_witness`:
  concrete non-vacuity witnesses on `3` strands.

## Source correspondence

- `Homotopybraidtorsion.tex`:
  - Proposition 1.3:
    `HomotopyWeldedBraidGroup.homotopyBraid_injects_into_homotopyWeldedBraid`.
  - Definition 1.5, Lemma 1.6:
    `immersedWTree_arrowIso_preserves_weldedSurgery`,
    `weldedWTreeDiagram_arrowIso_preserves_weldedSurgery`,
    `weldedWTreeDiagram_arrowIso_preserves_homotopySurgery`,
    `wTreeUnion_arrowIso_preserves_surgery`, `wTree_arrowIso_preserves_surgery`.
  - Lemma 1.8:
    `weldedWTreeDiagram_repeated_surgery`, `wTreeUnion_repeated_remove`,
    `wTree_repeated_surgery_eq_self`.
  - Lemma 1.9:
    `immersedWTree_head_reversal_welded`, `immersedWTree_tail_reversal_at_welded`,
    `weldedBraid_head_reversal`, `weldedBraid_tail_reversal_at`,
    `immersedWTree_tails_exchange_welded`, `immersedWTree_heads_exchange_welded`,
    `wTreeUnion_head_reversal`, `wTreeUnion_tail_reversal_at`, `wTreeUnion_tails_exchange`,
    `wTreeUnion_heads_exchange`, `wTreeUnion_head_tail_exchange`,
    `wTreeUnion_tail_head_exchange`, together with `wTree_head_reversal`, `wTree_tail_reversal`,
    `wTree_tails_exchange`, `wTree_heads_exchange`, `wTree_head_tail_exchange`.
  - Example 1.11:
    `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.pure_generator_chi_artinRep`.
  - Proposition 1.12:
    `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.homotopyWelded_artinRep_injective`.
  - Lemma 1.13:
    `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.wTree_artinRep_fixes_nonHead`.
-/

public section

namespace Papers.arxiv_2405_04422

namespace HomotopyWeldedBraidGroup

open _root_.HomotopyWeldedBraidGroup

/-! ### 1. Classical-to-Welded Embedding -/

section WeldedBraids

/-- The classical homotopy braid group `HomotopyBraidGroup n` injects into the homotopy welded
braid group `HomotopyWeldedBraidGroup n` via `ofHomotopyBraid n`. -/
theorem homotopyBraid_injects_into_homotopyWeldedBraid (n : ℕ) :
    Function.Injective (ofHomotopyBraid n) :=
  ofHomotopyBraid_injective n

end WeldedBraids

/-! ### 2. Homotopy Arrow Calculus -/

section ArrowCalculus

/-- Lemma 1.6 (`WB_n`): arrow-isotopic immersed $w$-trees produce welded isotopic surgeries in
`_root_.WeldedBraidGroup n`. -/
theorem immersedWTree_arrowIso_preserves_weldedSurgery {n : ℕ} {T₁ T₂ : ImmersedWTree n}
    (h : T₁.ArrowIso T₂) : T₁.weldedSurgery = T₂.weldedSurgery :=
  ImmersedWTree.weldedSurgery_eq_of_arrowIso h

/-- Lemma 1.6 (`WB_n`): arrow-isotopic welded $w$-tree diagrams have welded isotopic surgery
results in `_root_.WeldedBraidGroup n`. -/
theorem weldedWTreeDiagram_arrowIso_preserves_weldedSurgery {n : ℕ}
    {D₁ D₂ : WeldedWTreeDiagram n} (h : D₁.ArrowIso D₂) :
    D₁.weldedSurgery = D₂.weldedSurgery :=
  WeldedWTreeDiagram.weldedSurgery_eq_of_arrowIso h

/-- Lemma 1.6 (`hWB_n`): arrow-isotopic welded $w$-tree diagrams have welded link-homotopic
surgery results in `HomotopyWeldedBraidGroup n`. -/
theorem weldedWTreeDiagram_arrowIso_preserves_homotopySurgery {n : ℕ}
    {D₁ D₂ : WeldedWTreeDiagram n} (h : D₁.ArrowIso D₂) :
    D₁.homotopySurgery = D₂.homotopySurgery :=
  WeldedWTreeDiagram.homotopySurgery_eq_of_arrowIso h

/-- Lemma 1.6 (`WTreeUnion n`): replacing tree `k` in `U` by an arrow-isotopic immersed $w$-tree
preserves `homotopySurgery` in `HomotopyWeldedBraidGroup n`. -/
theorem wTreeUnion_arrowIso_preserves_surgery {n : ℕ} {U : WTreeUnion n} {k : ℕ}
    (hk : k < U.trees.length) {T' : ImmersedWTree n} (h : U.trees[k].ArrowIso T') :
    (U.replaceTreeAt k T').homotopySurgery = U.homotopySurgery :=
  WTreeUnion.homotopySurgery_arrowIsoAt hk h

/-- Two arrow-isotopic $w$-trees produce identical surgery results on any homotopy welded braid
`β`. -/
theorem wTree_arrowIso_preserves_surgery {n : ℕ} (β : HomotopyWeldedBraidGroup n)
    {T₁ T₂ : WTree n} (h : T₁.ArrowIso T₂) :
    WTree.surgeryOn β T₁ = WTree.surgeryOn β T₂ :=
  WTree.surgeryOn_eq_of_arrowIso β h

/-- Lemma 1.8 (`WeldedWTreeDiagram n`): surgery along a repeated immersed $w$-tree does not
change the welded link-homotopy class of the underlying welded braid diagram `D.above * D.below`.
-/
theorem weldedWTreeDiagram_repeated_surgery {n : ℕ} (D : WeldedWTreeDiagram n)
    (h : D.tree.IsRepeated) :
    D.homotopySurgery = _root_.HomotopyWeldedBraidGroup.mk n (D.above * D.below) :=
  WeldedWTreeDiagram.homotopySurgery_eq_of_isRepeated D h

/-- Lemma 1.8 (`WTreeUnion n`): removing a repeated immersed $w$-tree from a valid union
preserves `homotopySurgery` in `HomotopyWeldedBraidGroup n`. -/
theorem wTreeUnion_repeated_remove {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) {k : ℕ}
    (hk : k < U.trees.length) (hrep : U.trees[k].IsRepeated) :
    (U.removeTree k).homotopySurgery = U.homotopySurgery :=
  WTreeUnion.homotopySurgery_removeTree_of_isRepeated hU hk hrep

/-- Surgery along a repeated $w$-tree does not change the welded link-homotopy class of `β`. -/
theorem wTree_repeated_surgery_eq_self {n : ℕ} (β : HomotopyWeldedBraidGroup n) {T : WTree n}
    (h : T.IsRepeated) : WTree.surgeryOn β T = β :=
  WTree.surgeryOn_eq_self_of_isRepeated β h

/-- Lemma 1.9 (`WB_n`): head reversal preserves welded surgery in `_root_.WeldedBraidGroup n`. -/
theorem immersedWTree_head_reversal_welded {n : ℕ} (T : ImmersedWTree n) :
    T.reverseHead.weldedSurgery = T.weldedSurgery :=
  ImmersedWTree.weldedSurgery_reverseHead T

/-- Lemma 1.9 (`WB_n`): flipping a single chosen tail `idx` preserves welded surgery in
`_root_.WeldedBraidGroup n`. -/
theorem immersedWTree_tail_reversal_at_welded {n : ℕ} (idx : ℕ) (T : ImmersedWTree n) :
    (T.flipTailAt idx).weldedSurgery = T.weldedSurgery :=
  ImmersedWTree.weldedSurgery_flipTailAt idx T

/-- Lemma 1.9 (`WB_n`, diagram context): head reversal preserves welded surgery between `β₁`
and `β₂` in `_root_.WeldedBraidGroup n`. -/
theorem weldedBraid_head_reversal {n : ℕ} (β₁ β₂ : _root_.WeldedBraidGroup n)
    (T : ImmersedWTree n) :
    β₁ * T.reverseHead.weldedSurgery * β₂ = β₁ * T.weldedSurgery * β₂ := by
  rw [ImmersedWTree.weldedSurgery_reverseHead T]

/-- Lemma 1.9 (`WB_n`, diagram context): reversing a single chosen tail `idx` preserves welded
surgery between `β₁` and `β₂` in `_root_.WeldedBraidGroup n`. -/
theorem weldedBraid_tail_reversal_at {n : ℕ} (β₁ β₂ : _root_.WeldedBraidGroup n) (idx : ℕ)
    (T : ImmersedWTree n) :
    β₁ * (T.flipTailAt idx).weldedSurgery * β₂ = β₁ * T.weldedSurgery * β₂ := by
  rw [ImmersedWTree.weldedSurgery_flipTailAt idx T]

/-- Lemma 1.9 (`WB_n`): tails exchange up to welded isotopy in `_root_.WeldedBraidGroup n`. -/
theorem immersedWTree_tails_exchange_welded {n : ℕ} {T S : ImmersedWTree n}
    (hhead : T.head ≠ S.head) (hTS : T.head ∉ S.tails) (hST : S.head ∉ T.tails) :
    T.weldedSurgery * S.weldedSurgery = S.weldedSurgery * T.weldedSurgery :=
  ImmersedWTree.welded_tails_exchange hhead hTS hST

/-- Lemma 1.9 (`WB_n`): heads exchange up to welded isotopy in `_root_.WeldedBraidGroup n` with
the explicit commutator tree `ImmersedWTree.mergedTree T S`. -/
theorem immersedWTree_heads_exchange_welded {n : ℕ} {T S : ImmersedWTree n}
    (h : T.head = S.head) :
    T.weldedSurgery * S.weldedSurgery =
      S.weldedSurgery * T.weldedSurgery * (ImmersedWTree.mergedTree T S).weldedSurgery :=
  ImmersedWTree.welded_heads_exchange h

/-- Lemma 1.9 (`WTreeUnion n`): head reversal of tree `k` preserves `homotopySurgery`. -/
theorem wTreeUnion_head_reversal {n : ℕ} {U : WTreeUnion n} {k : ℕ} (hk : k < U.trees.length) :
    (U.reverseHeadAt k).homotopySurgery = U.homotopySurgery :=
  WTreeUnion.homotopySurgery_reverseHeadAt hk

/-- Lemma 1.9 (`WTreeUnion n`): flipping a single chosen tail `idx` of tree `k` preserves
`homotopySurgery`. -/
theorem wTreeUnion_tail_reversal_at {n : ℕ} {U : WTreeUnion n} {k : ℕ}
    (hk : k < U.trees.length) (idx : ℕ) :
    (U.flipTailAt k idx).homotopySurgery = U.homotopySurgery :=
  WTreeUnion.homotopySurgery_flipTailAt hk idx

/-- Lemma 1.9 (`WTreeUnion n`): swapping two adjacent tails on strand `s` preserves
`homotopySurgery`. -/
theorem wTreeUnion_tails_exchange {n : ℕ} {U : WTreeUnion n} {s : Fin n}
    {pre : List WTreeEndpoint} {k₁ idx₁ k₂ idx₂ : ℕ} {post : List WTreeEndpoint}
    (hstr : U.strands s = pre ++ .tail k₁ idx₁ :: .tail k₂ idx₂ :: post) :
    (U.tailsExchange s pre k₁ idx₁ k₂ idx₂ post).homotopySurgery = U.homotopySurgery :=
  WTreeUnion.homotopySurgery_tailsExchange hstr

/-- Lemma 1.9 (`WTreeUnion n`): swapping two adjacent heads on strand `s` inserts the explicit
commutator tree `mergedTreeMid` and preserves `homotopySurgery`. -/
theorem wTreeUnion_heads_exchange {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) {k₁ k₂ : ℕ}
    {s : Fin n} {pre post : List WTreeEndpoint}
    (hstr : U.strands s = pre ++ .head k₁ :: .head k₂ :: post) :
    (U.headsExchange k₁ k₂ s pre post).homotopySurgery = U.homotopySurgery :=
  WTreeUnion.homotopySurgery_headsExchange hU hstr

/-- Lemma 1.9 (`WTreeUnion n`): commuting an adjacent head `.head k₁` past `.tail k₂ idx` on
strand `s` inserts the explicit grafted tree `ImmersedWTree.graftTreeAt` and preserves
`homotopySurgery`. -/
theorem wTreeUnion_head_tail_exchange {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) {k₁ k₂ idx : ℕ}
    {s : Fin n} {pre post : List WTreeEndpoint}
    (hstr : U.strands s = pre ++ .head k₁ :: .tail k₂ idx :: post) :
    (U.headTailExchange k₁ k₂ idx s pre post).homotopySurgery = U.homotopySurgery :=
  WTreeUnion.homotopySurgery_headTailExchange hU hstr

/-- Lemma 1.9 (`WTreeUnion n`): commuting an adjacent tail `.tail k₂ idx` past `.head k₁` on
strand `s` inserts `(ImmersedWTree.graftTreeAt idx T₁ T₂).twistRoot` and preserves
`homotopySurgery`. -/
theorem wTreeUnion_tail_head_exchange {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) {k₂ idx k₁ : ℕ}
    {s : Fin n} {pre post : List WTreeEndpoint}
    (hstr : U.strands s = pre ++ .tail k₂ idx :: .head k₁ :: post) :
    (U.tailHeadExchange k₂ idx k₁ s pre post).homotopySurgery = U.homotopySurgery :=
  WTreeUnion.homotopySurgery_tailHeadExchange hU hstr

/-- Head reversal: flipping the head attachment side of `T` with a compensating root twist
preserves surgery on `β` in `HomotopyWeldedBraidGroup n`. -/
theorem wTree_head_reversal {n : ℕ} (β : HomotopyWeldedBraidGroup n) (T : WTree n) :
    WTree.surgeryOn β T.reverseHead = WTree.surgeryOn β T := by
  rw [WTree.surgeryOn_def, WTree.surgeryOn_def, WTree.surgery_reverseHead]

/-- Tail reversal: flipping the attachment sides of all tails of `T` preserves surgery on `β` in
`HomotopyWeldedBraidGroup n`. -/
theorem wTree_tail_reversal {n : ℕ} (β : HomotopyWeldedBraidGroup n) (T : WTree n) :
    WTree.surgeryOn β T.reverseTailSides = WTree.surgeryOn β T := by
  rw [WTree.surgeryOn_def, WTree.surgeryOn_def, WTree.surgery_reverseTailSides]

/-- Tails exchange: two $w$-trees with distinct heads, neither lying among the other's tails,
commute in surgery products on any `β : HomotopyWeldedBraidGroup n`. -/
theorem wTree_tails_exchange {n : ℕ} (β : HomotopyWeldedBraidGroup n) {T S : WTree n}
    (hhead : T.head ≠ S.head) (hTS : T.head ∉ S.tails) (hST : S.head ∉ T.tails) :
    WTree.surgeryProdOn β [T, S] = WTree.surgeryProdOn β [S, T] := by
  simp only [WTree.surgeryProdOn_def, WTree.surgeryProd_cons, WTree.surgeryProd_nil, mul_one]
  rw [WTree.tails_exchange hhead hTS hST]

/-- Heads exchange: commuting two $w$-trees with equal head introduces a higher-degree $w$-tree
`T'` with the same head and degree `T.degree + S.degree`. -/
theorem wTree_heads_exchange {n : ℕ} (β : HomotopyWeldedBraidGroup n) {T S : WTree n}
    (h : T.head = S.head) :
    ∃ T' : WTree n, T'.head = T.head ∧ T'.degree = T.degree + S.degree ∧
      WTree.surgeryProdOn β [T, S] = WTree.surgeryProdOn β [S, T, T'] := by
  obtain ⟨T', hhead, hdeg, hsurg⟩ := WTree.heads_exchange h
  refine ⟨T', hhead, hdeg, ?_⟩
  simp only [WTree.surgeryProdOn_def, WTree.surgeryProd_cons, WTree.surgeryProd_nil, mul_one]
  rw [hsurg, mul_assoc]

/-- Head/tail exchange: commuting `T` past `S` when `T.head ≠ S.head` and `S.head ∉ T.tails`
introduces a $w$-tree `T'` with head `S.head` and degree `T.degree + S.degree`. -/
theorem wTree_head_tail_exchange {n : ℕ} (β : HomotopyWeldedBraidGroup n) {T S : WTree n}
    (hhead : T.head ≠ S.head) (hnot : S.head ∉ T.tails) :
    ∃ T' : WTree n, T'.head = S.head ∧ T'.degree = T.degree + S.degree ∧
      WTree.surgeryProdOn β [T, S] = WTree.surgeryProdOn β [S, T, T'] := by
  obtain ⟨T', hhead', hdeg, hsurg⟩ := WTree.head_tail_exchange hhead hnot
  refine ⟨T', hhead', hdeg, ?_⟩
  simp only [WTree.surgeryProdOn_def, WTree.surgeryProd_cons, WTree.surgeryProd_nil, mul_one]
  rw [hsurg, mul_assoc]

end ArrowCalculus

/-! ### 3. Homotopy Welded Artin Representation -/

section ArtinRepresentation

/-- Under the homotopy welded Artin representation `artinRep n`, the pure generator `chi i j hij`
conjugates `ReducedFreeGroup.of i` by `ReducedFreeGroup.of j` and fixes `ReducedFreeGroup.of k`
for `k ≠ i`. -/
theorem pure_generator_chi_artinRep {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : Fin n) :
    artinRep n (chi i j hij) (ReducedFreeGroup.of k) =
      if k = i then (ReducedFreeGroup.of j)⁻¹ * ReducedFreeGroup.of i * ReducedFreeGroup.of j
      else ReducedFreeGroup.of k :=
  artinRep_chi i j hij k

/-- The homotopy welded Artin representation `artinRep n` is injective for every `n`. -/
theorem homotopyWelded_artinRep_injective (n : ℕ) : Function.Injective (artinRep n) :=
  artinRep_injective n

/-- If the head of a $w$-tree `T` does not lie on strand `k`, then `artinRep n T.surgery` fixes
`ReducedFreeGroup.of k`. -/
theorem wTree_artinRep_fixes_nonHead {n : ℕ} {T : WTree n} {k : Fin n} (hk : k ≠ T.head) :
    artinRep n T.surgery (ReducedFreeGroup.of k) = ReducedFreeGroup.of k :=
  WTree.artinRep_surgery_of_ne_head hk

end ArtinRepresentation

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

open ReducedFreeGroup ReducedMagnusAlg

private lemma val_permHom_ofHomotopyBraid_sigma_zero :
    (permHom 3 (ofHomotopyBraid 3 (HomotopyBraidGroup.sigma 0)) 0 : ℕ) = 1 := by
  simp [TauCeti.BraidGroup.val_transposition_apply]

/-- Non-vacuity witness on `3` strands: the image of the classical generator `sigma 0` in
`HomotopyWeldedBraidGroup 3` is nontrivial. -/
theorem ofHomotopyBraid_sigma_zero_ne_one_three :
    ofHomotopyBraid 3 (HomotopyBraidGroup.sigma 0) ≠ 1 := by
  intro h
  have hp := congrArg (fun g : HomotopyWeldedBraidGroup 3 ↦ (permHom 3 g 0 : ℕ)) h
  rw [val_permHom_ofHomotopyBraid_sigma_zero, map_one] at hp
  simp at hp

/-- Non-vacuity witness on `3` strands: `WTree.nontrivialDegTwoThree.surgery` is nontrivial in
`HomotopyWeldedBraidGroup 3`. -/
theorem wTree_nontrivialDegTwoThree_surgery_ne_one :
    WTree.nontrivialDegTwoThree.surgery ≠ 1 :=
  WTree.surgery_nontrivialDegTwoThree_ne_one

/-- Explicit degree-`2` $w$-tree on `3` strands with head `0` and tails `1`, `2`, used to jointly
witness the head-support property of `WTree.surgery`. -/
def degTwoTreeThree : WTree 3 :=
  ⟨(0 : Fin 3), .left, .branch (.leaf (1 : Fin 3) .left 0) (.leaf (2 : Fin 3) .left 0) 0⟩

private lemma artinRep_chi_inv_of {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : Fin n) :
    (artinRep n (chi i j hij))⁻¹ (of k) =
      if k = i then of j * of i * (of j)⁻¹ else of k := by
  apply (artinRep n (chi i j hij)).injective
  rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte, map_mul, map_inv, artinRep_chi, hij.symm]
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  · simp [hki, artinRep_chi]

private lemma degTwoTreeThree_surgery_ne_one : degTwoTreeThree.surgery ≠ 1 := by
  intro h1
  set c01 : HomotopyWeldedBraidGroup 3 := chi (0 : Fin 3) (1 : Fin 3) (by decide)
  set c02 : HomotopyWeldedBraidGroup 3 := chi (0 : Fin 3) (2 : Fin 3) (by decide)
  set x0 : ReducedFreeGroup 3 := of (0 : Fin 3)
  set x1 : ReducedFreeGroup 3 := of (1 : Fin 3)
  set x2 : ReducedFreeGroup 3 := of (2 : Fin 3)
  have hsurg : degTwoTreeThree.surgery = c01 * c02⁻¹ * c01⁻¹ * c02 := by
    simp [degTwoTreeThree, c01, c02]
  have hc01_1 : artinRep 3 c01 x1 = x1 := by simp [c01, x1, artinRep_chi]
  have hc01_2 : artinRep 3 c01 x2 = x2 := by simp [c01, x2, artinRep_chi]
  have hc01_0 : artinRep 3 c01 x0 = x1⁻¹ * x0 * x1 := by simp [c01, x0, x1, artinRep_chi]
  have hc02_0 : artinRep 3 c02 x0 = x2⁻¹ * x0 * x2 := by simp [c02, x0, x2, artinRep_chi]
  have hc01i_2 : (artinRep 3 c01)⁻¹ x2 = x2 := by rw [artinRep_chi_inv_of]; simp [x2]
  have hc01i_0 : (artinRep 3 c01)⁻¹ x0 = x1 * x0 * x1⁻¹ := by rw [artinRep_chi_inv_of]; rfl
  have hc02i_1 : (artinRep 3 c02)⁻¹ x1 = x1 := by rw [artinRep_chi_inv_of]; simp [x1]
  have hc02i_2 : (artinRep 3 c02)⁻¹ x2 = x2 := by rw [artinRep_chi_inv_of]; simp [x2]
  have hc02i_0 : (artinRep 3 c02)⁻¹ x0 = x2 * x0 * x2⁻¹ := by rw [artinRep_chi_inv_of]; rfl
  set u : ReducedFreeGroup 3 := x1 * x2⁻¹ * x1⁻¹ * x2
  have hact : artinRep 3 degTwoTreeThree.surgery x0 = u⁻¹ * x0 * u := by
    have hstep1 : (artinRep 3 c01)⁻¹ (x2⁻¹ * x0 * x2) = x2⁻¹ * (x1 * x0 * x1⁻¹) * x2 := by
      simp only [map_mul, map_inv, hc01i_2, hc01i_0]
    have hstep2 : (artinRep 3 c02)⁻¹ (x2⁻¹ * (x1 * x0 * x1⁻¹) * x2) =
        x2⁻¹ * (x1 * (x2 * x0 * x2⁻¹) * x1⁻¹) * x2 := by
      simp only [map_mul, map_inv, hc02i_1, hc02i_2, hc02i_0]
    have hstep3 : artinRep 3 c01 (x2⁻¹ * (x1 * (x2 * x0 * x2⁻¹) * x1⁻¹) * x2) =
        x2⁻¹ * (x1 * (x2 * (x1⁻¹ * x0 * x1) * x2⁻¹) * x1⁻¹) * x2 := by
      simp only [map_mul, map_inv, hc01_1, hc01_2, hc01_0]
    have hm1 : artinRep 3 degTwoTreeThree.surgery x0 =
        artinRep 3 c01 ((artinRep 3 c02)⁻¹ ((artinRep 3 c01)⁻¹ (artinRep 3 c02 x0))) := by
      rw [hsurg, map_mul, map_mul, map_mul, map_inv, map_inv]; rfl
    rw [hm1, hc02_0, hstep1, hstep2, hstep3]
    simp only [u, mul_inv_rev, inv_inv, mul_assoc]
  have hfix : u⁻¹ * x0 * u = x0 := by rw [← hact, h1, map_one, MulAut.one_apply]
  have hu_mem : u ∈ Subgroup.closure { g : ReducedFreeGroup 3 | ∃ j ≠ (0 : Fin 3), g = of j } :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.subset_closure ⟨(1 : Fin 3), by decide, rfl⟩)
      (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨(2 : Fin 3), by decide, rfl⟩)))
      (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨(1 : Fin 3), by decide, rfl⟩)))
      (Subgroup.subset_closure ⟨(2 : Fin 3), by decide, rfl⟩)
  have hu1 : u = 1 := ReducedFreeGroup.conj_of_eq_self_of_mem_closure_ne (0 : Fin 3) hu_mem hfix
  have hcoeff := congrArg (fun g : ReducedFreeGroup 3 ↦
    (magnusHom 3 g).1.coeff ⟨[(2 : Fin 3), (1 : Fin 3)], by decide⟩) hu1
  have h121 : var (1 : Fin 3) * var (2 : Fin 3) * var (1 : Fin 3) = 0 :=
    mul_eq_zero_of_hasLetter (hasLetter_mul_left (hasLetter_var (1 : Fin 3))) (hasLetter_var _)
  have h212 : var (2 : Fin 3) * var (1 : Fin 3) * var (2 : Fin 3) = 0 :=
    mul_eq_zero_of_hasLetter (hasLetter_mul_left (hasLetter_var (2 : Fin 3))) (hasLetter_var _)
  have h122 : var (1 : Fin 3) * var (2 : Fin 3) * var (2 : Fin 3) = 0 := by
    rw [mul_assoc, var_mul_var_self, mul_zero]
  have hmag : (magnusHom 3 u).1 =
      1 - var (1 : Fin 3) * var (2 : Fin 3) + var (2 : Fin 3) * var (1 : Fin 3) := by
    simp only [u, x1, x2, map_mul, map_inv, magnusHom_of, Units.val_mul, val_genUnit, inv_genUnit]
    have hfirst : (1 + var (1 : Fin 3)) * (1 - var (2 : Fin 3)) * (1 - var (1 : Fin 3)) =
        1 - var (2 : Fin 3) - var (1 : Fin 3) * var (2 : Fin 3) +
          var (2 : Fin 3) * var (1 : Fin 3) := by
      simp only [sub_mul, add_mul, mul_sub, one_mul, mul_one, var_mul_var_self, h121]
      abel
    rw [hfirst]
    simp only [sub_mul, add_mul, mul_add, one_mul, mul_one, var_mul_var_self, h122, h212]
    abel
  have h12 : var (1 : Fin 3) * var (2 : Fin 3) = basis ⟨[(1 : Fin 3), (2 : Fin 3)], by decide⟩ :=
    (basis_cons (1 : Fin 3) ⟨[(2 : Fin 3)], List.nodup_singleton _⟩ (by decide)).symm
  have h21 : var (2 : Fin 3) * var (1 : Fin 3) = basis ⟨[(2 : Fin 3), (1 : Fin 3)], by decide⟩ :=
    (basis_cons (2 : Fin 3) ⟨[(1 : Fin 3)], List.nodup_singleton _⟩ (by decide)).symm
  rw [hmag, h12, h21, map_one, Units.val_one] at hcoeff
  simp [Subtype.ext_iff] at hcoeff

/-- Non-vacuity witness on `3` strands: there exists a degree-`2` $w$-tree `T : WTree 3` with
nontrivial surgery in `HomotopyWeldedBraidGroup 3` whose Artin action fixes
`ReducedFreeGroup.of 1`. -/
theorem degTwoTreeThree_sondage_witness :
    degTwoTreeThree.degree = 2 ∧
      degTwoTreeThree.surgery ≠ 1 ∧
      artinRep 3 degTwoTreeThree.surgery (ReducedFreeGroup.of 1) = ReducedFreeGroup.of 1 :=
  ⟨by simp [degTwoTreeThree, WTree.degree_def],
    degTwoTreeThree_surgery_ne_one, wTree_artinRep_fixes_nonHead (by decide)⟩

end Witnesses

end HomotopyWeldedBraidGroup

end Papers.arxiv_2405_04422
