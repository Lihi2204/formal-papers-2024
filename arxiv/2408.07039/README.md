# Barr-coexactness for metric compact Hausdorff spaces (`arxiv-2408.07039`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Marco Abbadini and Dirk Hofmann, *Barr-coexactness for metric
compact Hausdorff spaces* (`arXiv:2408.07039`, DOI `10.70930/tac/9suljz7r`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Results

- **Coregularity of `MetCHSep`** (`Theorem 4.8`, `t:regular`):
  `Papers.arxiv_2408_07039.regular_metCHSep_op : CategoryTheory.Regular MetCHSep.{u}ᵒᵖ`.
- **Barr-coexactness of `MetCHSep`** (`Theorem 5.16`, `d:thm:3`):
  `Papers.arxiv_2408_07039.isBarrExact_metCHSep_op : CategoryTheory.IsBarrExact MetCHSep.{u}ᵒᵖ`.
- **Barr-coexactness of `SymMetCHSep`** (`Theorem 6.1`):
  `Papers.arxiv_2408_07039.isBarrExact_symMetCHSep_op : CategoryTheory.IsBarrExact SymMetCHSep.{u}ᵒᵖ`.
- **Barr-coexactness of `PosComp`** (`Theorem 6.4`):
  `Papers.arxiv_2408_07039.isBarrExact_posComp_op : CategoryTheory.IsBarrExact PosComp.{u}ᵒᵖ`.

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2408_07039/Defs.lean` | §1–§2 (`d:def:1`, separation-reflection) | `MetCH`, `MetCHSep`, `SymMetCHSep`, `PosComp`, `MetCHSep.IsEmbedding`, `MetCHSep.IsSurjective`, `MetCH.sepQuot` |
| `Papers/arxiv_2408_07039/CategoryStructure.lean` | §2 (`d:thm:1`, `d:thm:2`, `d:rem:2`, `d:rem:1`, Ex. 2.2, `d:prop:1`) | `MetCH.toCompHausFunctor_isTopologicalFunctor`, `MetCHSep.reflective`, `MetCHSep.limitConeIsLimit`, `MetCHSep.binaryCofanIsColimit`, `MetCHSep.isOrthogonalFactorization_surjective_embedding`, `symmInducedTopology_eq_iff_continuous_withLower`, `symmInducedTopology_eq_iff_continuous_toReal`, `ennrealLawvereSpace`, `PosComp.adjunction`, `SymMetCHSep.adjunction` |
| `Papers/arxiv_2408_07039/QuotientSubmetric.lean` | §3 (`d:rem:3`, `n:quotequiv`, `n:les-f`, `r:sym`, `d:prop:2`) | `QuotObj`, `QuotEquiv`, `quotObjCoreflectionAdjunction`, `ContinuousSubmetric`, `kernelMetric`, `quotEquivOrderIso` |
| `Papers/arxiv_2408_07039/Pushouts.lean` | §4 (`p:itisametric`, `c:pushout-of-emb-is-emb`, `l:pushout-mono`, `l:pushout-of-emb-is-pullback`) | `isPushout_pushoutObj`, `isEmbedding_of_isPushout`, `isPushout_emb_dist`, `isPullback_of_isPushout_embeddings` |
| `Papers/arxiv_2408_07039/Coregularity.lean` | §4 (`p:rmono=emb`, `p:epi=surj`, `c:pushout-reg-mono-is-reg-mono`, `t:regular`) | `isRegularMono_iff_isEmbedding`, `epi_iff_surjective`, `isRegularMono_of_isPushout`, `regular_metCHSep_op` |
| `Papers/arxiv_2408_07039/IdempotentRelation.lean` | §5 (`l:idempotents-are-reflexive-up-to-iso`, `r:enough-reflexive`) | `idempotent_continuous_eq_iInf_zero_diag`, `exists_refl_between_of_isClosed_idempotent_rel` |
| `Papers/arxiv_2408_07039/BarrCoexactness.lean` | §5 (`l:refl`, `r:reflexive-is-emb`, `l:symm`, `l:transitive`, `t:equivalence`, Rem. 5.9, `l:cokernel-inclusion`, `l:effective-char`, `t:effective-equiv`, `d:thm:3`) | `BinarySubmetric.isReflexive_iff`, `BinarySubmetric.isSymmetric_iff`, `BinarySubmetric.isTransitive_iff_of_isReflexive`, `BinarySubmetric.isEquivalence_iff`, `exists_reflexive_not_symmetric_binarySubmetric`, `kernelMetric_pushout_closedSubspaceIncl_eq`, `BinarySubmetric.isEffective_iff`, `BinaryCorelation.isEffective_of_isEquivalence`, `isBarrExact_metCHSep_op` |
| `Papers/arxiv_2408_07039/BarrExactTransfer.lean` | §2 (`d:rem:2`, `d:rem:1`), §5 (Ex. 5.17), §6 transfer | `isBarrExact_of_fullyFaithful_left_right_adjoint`, `isBarrExact_op_of_fullyFaithful_left_right_adjoint`, `SymMetCHSep.leftAdjunction`, `PosComp.leftAdjunction`, `not_isBarrExact_preord_op` |
| `Papers/arxiv_2408_07039/SymmetricAndOrdered.lean` | §6 (Thm. 6.1, Rem. 6.2, Rem. 6.3, Thm. 6.4) & Rem. 2.11 | `isBarrExact_symMetCHSep_op`, `symQuotEquivOrderIso`, `exists_reflexive_not_symm_not_trans_symMetCHSep_op`, `isBarrExact_posComp_op`, `isClosed_le_and_topology_eq_generateFrom_Ici_Iic` |

## Scope & Notes

- Every compiled definition, lemma, proposition, theorem, corollary, example, and mathematical remark
  in `main.tex` is formalized in `namespace Papers.arxiv_2408_07039`
  using canonical upstream carriers (`CompHaus`, `Topology.WithUpper`, `Topology.WithLower`,
  `LowerSemicontinuous`, `OrderClosedTopology`, `Preord`, `CategoryTheory.Regular`,
  `CategoryTheory.IsBarrExact`, `CategoryTheory.IsTopologicalFunctor`, and
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization`).
- Minor discrepancies in the literal distance formula of Remark 6.3 and the Section 5 transitivity
  diagram label orientation are documented with formal counterexamples and a sharp repair in
  [Formalization Notes](#formalization-notes).
- All declarations depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Barr-coexactness for metric compact Hausdorff spaces*
- **Author(s)**: Marco Abbadini, Dirk Hofmann
- **Copyright**: Copyright © 2025 Marco Abbadini, Dirk Hofmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07039 (`arXiv:2408.07039v3`); DOI: https://doi.org/10.70930/tac/9suljz7r; Theory and Applications of Categories (Rank #203)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Marco Abbadini, Dirk Hofmann, *Barr-coexactness for metric compact Hausdorff spaces*,
`arXiv:2408.07039` (`main.tex`, DOI `10.70930/tac/9suljz7r`).

### 1. Remark 6.3 (`main.tex:1444-1446`): Literal distance formula for the non-Mal'tsev witness in `SymMetCHSepᵒᵖ`

In Remark 6.3 (`main.tex:1444-1446`), to exhibit a reflexive internal relation in
$\mathsf{MetCH}_{\mathsf{sep,sym}}^{\mathsf{op}}$ that is neither symmetric nor transitive on the
two-element discrete metric space $X = \{a, b\}$ with $d(a, b) = d(b, a) = 1$, the paper writes:

> Consider the following binary continuous submetric $\gamma$ on $X$ (i.e. a continuous metric
> below $d_{X + X}$): self-distances are $0$, and all other distances are $\infty$, except for the
> distances from $(a,0)$ to $(b,1)$ and from $(b,1)$ to $(a,0)$ which are $1$.

Two minor issues occur in this literal specification:

1. **Failure of the submetric inequality $\gamma \le d_{X + X}$**: the literal function assigns
   $\gamma((a, 0), (b, 0)) = \infty$, whereas $d_{X + X}((a, 0), (b, 0)) = d_X(a, b) = 1 < \infty$.
   This is formally verified in
   `Papers.arxiv_2408_07039.remark63_literal_not_le_coprodDist`.
2. **Failure of the triangle inequality under a naive same-copy patch**: even if the same-copy
   distances are kept equal to $d_X$ (so $\gamma((a, i), (b, i)) = 1$) while all remaining
   cross-distances other than $(a, 0) \leftrightarrow (b, 1)$ are set to $\infty$, the triangle
   inequality fails because
   $\gamma((b, 0), (b, 1)) = \infty > 2 = 1 + 1 = \gamma((b, 0), (a, 0)) + \gamma((a, 0), (b, 1))$.
   This is formally verified in
   `Papers.arxiv_2408_07039.remark63_sameCopy_not_triangle`.

### Sharp repair

Taking the greatest symmetric metric below $d_{X + X}$ with distance $1$ between $(a, 0)$ and
$(b, 1)$ yields the shortest-path metric on the 4-vertex path
$(b, 0) \stackrel{1}{—} (a, 0) \stackrel{1}{—} (b, 1) \stackrel{1}{—} (a, 1)$:

- same-copy distances equal $d_X$: $\gamma((a, i), (b, i)) = \gamma((b, i), (a, i)) = 1$;
- cross-distances: $\gamma((a, 0), (b, 1)) = 1$, $\gamma((a, 0), (a, 1)) = \gamma((b, 0), (b, 1)) = 2$,
  and $\gamma((b, 0), (a, 1)) = 3$ (symmetrically).

This repaired distance (`Papers.arxiv_2408_07039.remark63RepairedBinarySubmetric`) is a valid
symmetric continuous submetric on $X + X$ that is reflexive
(`Papers.arxiv_2408_07039.remark63Repaired_isReflexive`), not symmetric as a binary corelation
(`Papers.arxiv_2408_07039.remark63Repaired_not_isSymmetric`), and not transitive
(`Papers.arxiv_2408_07039.remark63Repaired_not_isTransitive`). It thereby yields the exact
non-Mal'tsev witness claimed in Remark 6.3 for `SymMetCHSepᵒᵖ`
(`Papers.arxiv_2408_07039.exists_reflexive_not_symm_not_trans_symMetCHSep_op`).

### 2. Section 5 transitivity diagram (`main.tex:997-1000`): Label orientation typo

In the introductory transitivity diagram (`main.tex:997-1000`), the pushout legs $q_0$ and $q_1$
are drawn swapped ($q_0$ on the left with $\lambda_0$ on the bottom and $q_1$ on the top with
$\lambda_1$ on the right, making $\lambda_0 \circ q_0 = \lambda_1 \circ q_1$), whereas the proof of
Lemma 5.7 (`l:transitive`, `main.tex:1089-1092`) uses the correct dual of fiber-product transitivity
with $q_1$ on the left and $q_0$ on the top ($\lambda_0 \circ q_1 = \lambda_1 \circ q_0$).

With the literal swapped orientation $\lambda_0 \circ q_0 = \lambda_1 \circ q_1$, the diagram holds
vacuously for **every** reflexive binary corelation $q$ (via the trivial factorization
$t = \lambda_0 \circ q_0 \circ d$, where $d \colon S \to X$ is the reflexivity witness), as formally
verified in `Papers.arxiv_2408_07039.BinaryCorelation.swappedTransitivity_of_isReflexive`. In
particular, on the non-transitive reflexive Remark 6.3 witness, the literal swapped condition holds
for every pushout while genuine transitivity fails, as verified in
`Papers.arxiv_2408_07039.remark63Repaired_swappedTransitivity_and_not_isTransitive` (using
`remark63Repaired_isReflexive` and `remark63Repaired_not_isTransitive`).

The formalization uses the standard orientation from Lemma 5.7 (`l:transitive`,
`main.tex:1089-1092`), which matches the categorical dual of `CategoryTheory.IsInternalEqRel.trans`.
