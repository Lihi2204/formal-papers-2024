# Formalization of `arxiv-2405.04422`: Homotopy Braid Groups Are Torsion-Free

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional, **Standard Lean axioms** Lean 4 formalization of Emmanuel Graff's paper:

> **Emmanuel Graff**, *Homotopy braid groups are torsion-free*, International Mathematics Research Notices (2025), [`arXiv:2405.04422v1`](https://arxiv.org/abs/2405.04422v1).
> Informal source staged at `Homotopybraidtorsion.tex`.

## Formalization Notes

### 1. Missing hypothesis $2 \le n$ in Lemma 2.8 (and Section 2.2 intro)

1. **Source location**: `Homotopybraidtorsion.tex`, lines 437 and 447–462 (Lemma 2.8):
   > "For any $\beta \in hWB_n$, $\phi(\lambda) \circ \phi(\beta)(x_1 x_2 \cdots x_n) \neq \phi(\beta)(x_1 x_2 \cdots x_n)$."
   (and line 437: "showing that for any integer $n$, the braid $\lambda$ has no classical braid as conjugate.")

2. **Mathematical counterexample**:
   For $n = 1$ (and similarly for $n = 0$), the homotopy welded braid group $hWB_n$ is the trivial group (`Subsingleton`), so $\lambda_n = 1$ and $\phi(\lambda_n) = \mathrm{id}_{\mathcal{R}F_n}$. Consequently, for every $\beta \in hWB_1$ (in particular $\beta = 1$),
   $$\phi(\lambda_1)\bigl(\phi(\beta)(x_1)\bigr) = \phi(\beta)(x_1),$$
   and $\lambda_1 = 1$ is trivially conjugate to the classical braid $1 \in hB_1$. In the paper's proof (line 460), the final contradiction compares $F(M(\omega)) = 1$ against $F(M(\omega)) \equiv 0 \pmod n$, which fails to be a contradiction when $n = 1$ (since $1 \equiv 0 \pmod 1$) and when $n = 0$ (where the cyclic permutation is trivial). Note that Theorem 2.9 only applies Lemma 2.8 to a prime number $p \le n$, which automatically satisfies $p \ge 2$, so the main theorem and its corollary remain completely unaffected and hold for all $n \in \mathbb{N}$.

3. **Compiling Lean disproofs** (`Papers/arxiv_2405_04422/AlgebraicObstruction.lean`):
   - `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.lambda_artinRep_fixes_orderedGenProd_one`: proves `artinRep 1 (lambda 1) (artinRep 1 β (ReducedFreeGroup.orderedGenProd 1)) = artinRep 1 β (ReducedFreeGroup.orderedGenProd 1)` for all `β : HomotopyWeldedBraidGroup 1`.
   - `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.not_forall_ne_lambda_artinRep_one`: proves the literal negation of the unguarded statement at `n = 1`.
   - `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.lambda_artinRep_fixes_orderedGenProd_zero` and `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.not_forall_ne_lambda_artinRep_zero`: corresponding disproofs at `n = 0`.
   - `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.isConj_lambda_classical_one`: proves `∃ b : HomotopyBraidGroup 1, IsConj (lambda 1) (ofHomotopyBraid 1 b)`.

4. **Sharp amended theorems** (`Papers/arxiv_2405_04422/AlgebraicObstruction.lean`):
   - `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.lambda_artinRep_ne_self_on_orderedGenProd`: proves the inequality under the exact sharp hypothesis `hn : 2 ≤ n`.
   - `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.not_isConj_lambda_ofHomotopyBraid`: proves `¬ IsConj (lambda n) (ofHomotopyBraid n b)` under the exact sharp hypothesis `hn : 2 ≤ n`.

### 2. The left-orderability question (Introduction and end of Section 2.2) is answered

1. **Source location**: `Homotopybraidtorsion.tex`, line 99 (Introduction) and line 489 (closing remark of Section 2.2):
   > "The property of left-orderability for the homotopy braid group is not known to this day and constitutes an interesting open question"

   > "One may wonder again if a similar proof applies for $hB_n$, but the question of orderability in this group is still open."

2. **Answer**: $hB_n$ is left-orderable if and only if $n \le 2$. This is an addition to the formalization, not a discrepancy: no statement of the paper is affected, and the question is the author's. For $n \ge 3$ the groups $hB_n$ are therefore torsion-free (Theorem 2.9) but not left-orderable, so a Dehornoy-style ordering argument cannot give an alternative proof of Theorem 2.9.

3. **Mathematical argument**:
   - In any group, if $a, b$ satisfy the braid relation $aba = bab$ and $b^2$ commutes with $a^2 b^2 a^{-2}$, then $p = ba^{-1}$ and $q = aba^{-2}$ satisfy $(p^{-1}q)^3 = p^3$ and $p^3 q^3 = 1$.
   - Hence $x = p^{-1}$, $y = q$, $w = q^{-1}p$ satisfy $x^3 = y^3 = w^3$ and $xyw = 1$. In a left-ordered group this forces $x = 1$: if the common cube is $> 1$ then $x, y, w > 1$, so $xyw > 1$; symmetrically if it is $< 1$; and if it is $1$ then $x = 1$.
   - In $hB_3$, $a = \sigma_1$ and $b = \sigma_2$ satisfy both hypotheses (the second is one of Goldsmith's link-homotopy relations, obtained here from `ReducedFreeGroup.commute_conj_of` through `HomotopyBraidGroup.pureLastHom`), and $\sigma_2\sigma_1^{-1} \ne 1$ because its permutation is a $3$-cycle. So $hB_3$ is not left-orderable.
   - $hB_3$ embeds in $hB_n$ for $n \ge 3$ (`HomotopyBraidGroup.castSuccHom_injective`), and left-orderability passes to subgroups.
   - $hB_0$ and $hB_1$ are trivial, and $hB_2$ is generated by $\sigma_1$ and torsion-free (Theorem 2.9), hence infinite cyclic.

4. **Lean declarations** (`Papers/arxiv_2405_04422/LeftOrderability.lean`, against the existing `HomotopyBraidGroup` and the existing `Group.IsLeftOrderable` / `Group.IsLocallyIndicable` of `PaperLib.Algebra.Order.LeftOrderable`):
   - `Papers.arxiv_2405_04422.HomotopyBraidGroup.isLeftOrderable_iff`: `Group.IsLeftOrderable (HomotopyBraidGroup n) ↔ n ≤ 2`.
   - `Papers.arxiv_2405_04422.HomotopyBraidGroup.not_isLeftOrderable` and `Papers.arxiv_2405_04422.HomotopyBraidGroup.isLeftOrderable_of_le_two`: the two directions.
   - `Papers.arxiv_2405_04422.HomotopyBraidGroup.not_isLocallyIndicable`: `HomotopyBraidGroup n` is not locally indicable for `3 ≤ n`.
   - `Papers.arxiv_2405_04422.rel_of_braid_link` and `Papers.arxiv_2405_04422.not_isLeftOrderable_of_pair`: the two group-theoretic steps above, for an arbitrary group.

   This answer and its proof were found and formalized with AI assistance (Claude) and are not part of the paper.

## Source & Attribution

- **Title**: *Homotopy braid groups are torsion-free*
- **Author(s)**: Emmanuel Graff
- **Source**: [https://arxiv.org/abs/2405.04422](https://arxiv.org/abs/2405.04422) (latest arXiv record: [`arXiv:2405.04422v1`](https://arxiv.org/abs/2405.04422v1), 2024-05-07); DOI: [10.1093/imrn/rnaf275](https://doi.org/10.1093/imrn/rnaf275); Journal reference: International Mathematics Research Notices, 2025, Issue 18, rnaf275
- **Copyright**: Copyright © 2024 Emmanuel Graff (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2405_04422/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Architecture

### Shared Foundations (`PaperLib/GroupTheory/HomotopyBraid/`)

Imported directly via leaf modules under `PaperLib.GroupTheory.HomotopyBraid.*`:

- `ReducedFreeGroup.lean`: Milnor's reduced free group $\mathcal{R}F_n$, universal property, kill-last projection and abelian kernel, ordered generator product `orderedGenProd`.
- `ReducedMagnus.lean`: finite-rank multilinear reduced Magnus algebra $\mathcal{A}_n$ on `NodupeWord n`, reduced Magnus expansion `magnusHom`, Milnor's injectivity theorem, torsion-freeness of $\mathcal{R}F_n$, generator centralizers, and top-degree coefficient-sum invariance `topDegSum`.
- `StrandDeletion.lean`: pure braid torsion-freeness (`TauCeti.BraidGroup.isMulTorsionFree_pureSubgroup`), mirror involution and Graff–Artin representation, and subset-preserving strand deletion `forgetStrand`.
- `HomotopyBraidGroup.lean`: Goldsmith's link-homotopy presentation of $hB_n$, pure subgroup $hPB_n$, faithful homotopy Artin representation, Habegger–Lin combing isomorphism, torsion-freeness of $hPB_n$, and homotopy strand deletion.
- `WeldedBraid.lean`: welded braid group $WB_n$, pure McCool generators $\chi_{i,j}$, cyclic virtual braid $\lambda_n$, welded Artin representation, and intertwined Magnus automorphisms.
- `HomotopyWeldedBraid.lean`: homotopy welded braid group $hWB_n$, head subgroups and head-sorting factorization, faithfulness (under standard Lean axioms) of `HomotopyWeldedBraidGroup.artinRep`, injective classical embedding `ofHomotopyBraid : hB_n →* hWB_n`, and top-degree Magnus fixed-point obstruction.
- `ArrowCalculus.lean`: combinatorial uni-trivalent $w$-trees (`WTree n`), expanding-rule surgery (`WTree.surgery`, `WTree.surgeryProd`, `WTree.surgeryOn`), arrow isotopy invariance, vanishing of repeated $w$-trees, head/tail moves, non-head Artin invariance, virtual permutation conjugation, and head-sorting decompositions.

### Paper Modules (`Papers/arxiv_2405_04422/`)

- `ImmersedArrowCalculus.lean`: immersed $w$-trees (`ImmersedWTreeBranch`, `ImmersedWTree`), welded braid diagrams with $w$-trees (`WeldedWTreeDiagram`), welded-isotopy invariance (`WB_n`) for arrow isotopy (Definition 1.5, Lemma 1.6), single-tail reversal `flipTailAt`, head reversal, tails/heads exchange with `mergedTree` (Lemma 1.9), repeated vanishing under `HomotopyWeldedBraidGroup.mk n` (Lemma 1.8), and surjectivity of `artinRep n` onto basis-conjugating automorphisms (`exists_pure_artinRep_eq_conj`).
- `WTreeUnion.lean`: strand-ordered unions of immersed $w$-trees (`WTreeUnion n`), well-formedness (`Valid`), Wirtinger fixed-point evaluation (`fixedEnv`, `homotopySurgery`), and `WTreeUnion` arrow isotopy, head reversal, and single-tail reversal (`homotopySurgery_arrowIsoAt`, `homotopySurgery_reverseHeadAt`, `homotopySurgery_flipTailAt`).
- `RepeatedVanishing.lean`: removal of repeated trees (`WTreeUnion.removeTree`, `homotopySurgery_removeTree_of_isRepeated`, Lemma 1.8) and single-tree compatibility (`ofTree_homotopySurgery`).
- `LocalArrowMoves.lean`: local adjacent tails exchange (`tailsExchange`, `homotopySurgery_tailsExchange`) and heads exchange with explicit commutator tree `mergedTreeMid` (`headsExchange`, `homotopySurgery_headsExchange`) on valid `WTreeUnion n` diagrams (Lemma 1.9).
- `Grafting.lean`: explicit tree grafting (`ImmersedWTreeBranch.graftBranchAt`, `ImmersedWTree.graftTreeAt`) and conjugate-closure lemmas in $\mathcal{R}F_n$.
- `HeadTailExchange.lean`: root-twisted tree (`ImmersedWTree.twistRoot`), adjacent head/tail exchange (`headTailExchange`, `homotopySurgery_headTailExchange`), and validity of tail/head exchange (`valid_tailHeadExchange`).
- `TailHeadExchange.lean`: adjacent tail/head exchange invariance (`homotopySurgery_tailHeadExchange`) and the `3`-strand interleaved non-vacuity witness (`interleavedUnionThree_witness`).
- `Preliminaries.lean` (Section 1):
  - Proposition 1.3 → `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.homotopyBraid_injects_into_homotopyWeldedBraid`
  - Definition 1.5, Lemma 1.6 → `immersedWTree_arrowIso_preserves_weldedSurgery`, `weldedWTreeDiagram_arrowIso_preserves_weldedSurgery`, `weldedWTreeDiagram_arrowIso_preserves_homotopySurgery`, `wTreeUnion_arrowIso_preserves_surgery`, `wTree_arrowIso_preserves_surgery`
  - Lemma 1.8 → `weldedWTreeDiagram_repeated_surgery`, `wTreeUnion_repeated_remove`, `wTree_repeated_surgery_eq_self`
  - Lemma 1.9 → `immersedWTree_head_reversal_welded`, `immersedWTree_tail_reversal_at_welded`, `weldedBraid_head_reversal`, `weldedBraid_tail_reversal_at`, `immersedWTree_tails_exchange_welded`, `immersedWTree_heads_exchange_welded`, `wTreeUnion_head_reversal`, `wTreeUnion_tail_reversal_at`, `wTreeUnion_tails_exchange`, `wTreeUnion_heads_exchange`, `wTreeUnion_head_tail_exchange`, `wTreeUnion_tail_head_exchange`, `wTree_head_reversal`, `wTree_tail_reversal`, `wTree_tails_exchange`, `wTree_heads_exchange`, `wTree_head_tail_exchange`
  - Example 1.11 → `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.pure_generator_chi_artinRep`
  - Proposition 1.12 → `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.homotopyWelded_artinRep_injective`
  - Lemma 1.13 → `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.wTree_artinRep_fixes_nonHead`
- `TorsionCharacterization.lean` (Section 2.1):
  - Lemma 2.1 → `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.lambda_conj_wTreeProd`
  - Claim 2.3 → `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.wTreeProd_head_decomp`
  - Lemma 2.2 → `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.isConj_wTreeProd_mul_lambda_of_isNCycle`
  - Proposition 2.4 → `Papers.arxiv_2405_04422.HomotopyBraidGroup.pureHomotopyBraid_isMulTorsionFree`
  - Lemma 2.5 → `Papers.arxiv_2405_04422.HomotopyBraidGroup.exists_prime_orderOf_eq_of_not_isMulTorsionFree`
  - Lemma 2.6 → `Papers.arxiv_2405_04422.HomotopyBraidGroup.not_isMulTorsionFree_iff_exists_prime_isConj_lambda`
- `AlgebraicObstruction.lean` (Section 2.2, first half):
  - Lemma 2.7 → `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.classical_fixes_orderedGenProd`
  - Lemma 2.8 → `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.lambda_artinRep_ne_self_on_orderedGenProd` (adjusted formulation for `2 ≤ n`; compiling counterexamples at `n = 0, 1` documented in `## Formalization Notes`) and `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.not_isConj_lambda_ofHomotopyBraid`
- `MainTheorem.lean` (Section 2.2, finale):
  - Theorem 2.9 → `Papers.arxiv_2405_04422.HomotopyBraidGroup.homotopyBraidGroup_isMulTorsionFree` (and `homotopyBraid_eq_one_of_pow_eq_one`)
  - Proposition 2.10 → `Papers.arxiv_2405_04422.TauCeti.BraidGroup.pureBraidGroup_isMulTorsionFree`
  - Corollary 2.11 → `Papers.arxiv_2405_04422.TauCeti.BraidGroup.braidGroup_isMulTorsionFree`
  - Explicit solution to Lin's question for all `3 ≤ n` → `Papers.arxiv_2405_04422.HomotopyBraidGroup.homotopyBraidGroup_lin_quotient`
- `LeftOrderability.lean` (open question of the Introduction and of the end of Section 2.2; not a result of the paper, see `## Formalization Notes`):
  - Left-orderability of $hB_n$ → `Papers.arxiv_2405_04422.HomotopyBraidGroup.isLeftOrderable_iff`

## Verification

```bash
lake build --no-ansi -q \
  Papers.arxiv_2405_04422.ImmersedArrowCalculus \
  Papers.arxiv_2405_04422.WTreeUnion \
  Papers.arxiv_2405_04422.RepeatedVanishing \
  Papers.arxiv_2405_04422.LocalArrowMoves \
  Papers.arxiv_2405_04422.Grafting \
  Papers.arxiv_2405_04422.HeadTailExchange \
  Papers.arxiv_2405_04422.TailHeadExchange \
  Papers.arxiv_2405_04422.Preliminaries \
  Papers.arxiv_2405_04422.TorsionCharacterization \
  Papers.arxiv_2405_04422.AlgebraicObstruction \
  Papers.arxiv_2405_04422.MainTheorem \
  Papers.arxiv_2405_04422.LeftOrderability
lake exe module-system Papers
python3 .lake/packages/PaperLib/scripts/pre_commit.py --repo-root .
```
