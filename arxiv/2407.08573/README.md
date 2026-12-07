# Effective Descent Morphisms of Ordered Families (`arXiv:2407.08573`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Maria Manuel Clementino and Rui Prezado, *Effective descent morphisms
of ordered families* (`arXiv:2407.08573`, 2025).

## Overview & Scope

All definitions, lemmas, propositions, theorems, corollaries, remarks, and examples of the
compiled paper (`main.tex`) are formalized in
`namespace Papers.arxiv_2407_08573` and proved entirely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms. Three mathematical
discrepancies in the compiled preprint—concerning surjectivity in `Fam(X)`, the distinction between
slice-level descent and global regular epimorphisms without global binary meets, and the join index
set in Section 4 / Appendix A—are documented with machine-checked counterexamples and sharp
repaired statements in `README.md#formalization-notes`.

## Module Map

### Supporting Library Module (`PaperLib/`)

- `PaperLib/CategoryTheory/RegularCategory/DescentMorphism.lean`: general categorical API for
  `CategoryTheory.IsDescent`, `CategoryTheory.IsStableRegularEpi`, kernel-pair characterization of
  regular epimorphisms, equivalence invariance (`isRegularEpi_map_iff_of_equivalence`,
  `isStableRegularEpi_map_iff_of_equivalence`, `isDescent_map_iff_of_equivalence`,
  `isEffectiveDescent_map_iff_of_equivalence`), and componentwise characterizations in indexed
  product categories (`Pi.hasPullbacksOfComponentwise`, `Pi.isRegularEpi_iff`,
  `Pi.isStableRegularEpi_iff`, `Pi.isDescent_iff`, `Pi.isEffectiveDescent_iff`).

### Paper Modules (`Papers/arxiv_2407_08573/`)

- `Papers/arxiv_2407_08573.lean`: top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2407_08573/Defs.lean`: order-theoretic classes (`HasLocalBinaryMeets`,
  `HasBinaryMeets`, `IsCompletePreorder`, `IsLocallyComplete`, `IsCartesianClosedPreorder`,
  `IsLocallyCartesianClosed`, `IsLocallyFrame`), local meets/joins (`localMeet`, `IsLocalLUB`,
  `localSup`, `localBot`), the lax comma categories `LaxCommaPreord X` ($\mathsf{Ord} // X$) and
  `LaxCommaPartOrd X` ($\mathsf{Pos} // X$), the intermediate fiber product `PreordProdFam X`
  ($\mathsf{Ord} \times_{\mathsf{Set}} \mathsf{Fam}(X)$), pullback constructions, and forgetful /
  embedding functors.
- `Papers/arxiv_2407_08573/PreorderDescent.lean`: Section 1 Theorem `th:obstruction`
  (`isEffectiveDescent_iff_of_fullyFaithful_pullback`), reflection of descent along fully faithful
  pullback-preserving functors (`isDescent_of_map_of_fullyFaithful`), and Theorem `[JS]`
  (`preord_isRegularEpi_iff`, `preord_isStableRegularEpi_iff`, `preord_isDescent_iff`,
  `preord_isDescent_iff_isStableRegularEpi`, `preord_isEffectiveDescent_iff`).
- `Papers/arxiv_2407_08573/PartOrdDescent.lean`: Appendix A Lemma `lem:ap`
  (`isEffectiveDescent_partOrd_iff_preord`) and characterizations in `PartOrd`
  (`partOrd_isRegularEpi_iff`, `partOrd_isStableRegularEpi_iff`, `partOrd_isDescent_iff`,
  `partOrd_isDescent_iff_isStableRegularEpi`, `partOrd_isEffectiveDescent_iff`).
- `Papers/arxiv_2407_08573/FamilialDescent.lean`: slice-coequalizer characterization of descent
  (`isDescent_iff_slice_coequalizer`, `isDescent_of_isStableRegularEpi`) and Section 2 Lemma 2.1
  (`lem:fam.desc`: `formalCoproduct_isDescent_iff`, `formalCoproduct_isStableRegularEpi_iff`,
  `formalCoproduct_isStableRegularEpi_iff_of_hasBinaryMeets`,
  `formalCoproduct_isDescent_iff_isStableRegularEpi`, `formalCoproduct_isEffectiveDescent_iff`,
  `formalCoproduct_isEffectiveDescent_iff_isDescent`, plus Erratum 1 counterexample
  `not_isDescent_pempty_to_zero_icc`).
- `Papers/arxiv_2407_08573/LaxCommaRegularEpi.lean`: Section 2 Proposition 2.2 (`lem:stabregepi`)
  and Remark 2.3 (`rem:stabregepi.to.edm`) for regular epimorphisms, pullback-stable regular
  epimorphisms, and descent morphisms in `LaxCommaPreord X`
  (`laxComma_isRegularEpi_iff_of_hasBinaryMeets`, `laxComma_isStableRegularEpi_iff`,
  `laxComma_isStableRegularEpi_iff_of_hasBinaryMeets`,
  `laxComma_isStableRegularEpi_iff_preord_and_fam`, `laxComma_isDescent_iff`,
  `laxComma_isDescent_iff_preord_and_fam`, `laxCommaToPreord_preserves_isDescent`,
  `laxCommaToFam_preserves_isDescent`), plus Erratum 2 counterexamples on finite locally-frame
  posets with bottom (`not_isRegularEpi_erratumTwoFive`, `not_isRegularEpi_partOrd_erratumTwoFive`,
  `not_isRegularEpi_formalCoproduct_erratumTwoFive`, `isRegularEpi_erratumTwoSix_no_global_lub`).
- `Papers/arxiv_2407_08573/Characterization.lean`: Remark 2.3 preservation of effective descent
  (`laxCommaToPreord_preserves_isEffectiveDescent`, `laxCommaToFam_preserves_isEffectiveDescent`),
  Section 3 Lemma `lem:inbetween` (`prodFam_isEffectiveDescent_iff`), Theorem `th:char`
  (`laxComma_isEffectiveDescent_iff`), Corollary `cor:char`
  (`laxComma_isEffectiveDescent_iff_of_locallyCartesianClosed`), and Section 1 Theorems `th:CLN`
  and `th:CJ` (`cln_one_imp_two`, `cln_two_imp_three`, `cj_one_imp_two`,
  `cj_iff_of_nonempty_iic_has_greatest`).
- `Papers/arxiv_2407_08573/Examples.lean`: Section 3 Examples `ex:int` (I) and (II) on
  `Set.Icc (0 : ℝ) 1` (`exampleIMor_isEffectiveDescent`,
  `exampleIMor_not_all_upperFiber_surjective`, `exampleIIMor_isEffectiveDescent_preord`,
  `exampleIIMor_isStableRegularEpi`, `exampleIIMor_not_isEffectiveDescent`).
- `Papers/arxiv_2407_08573/ComponentEquiv.lean`: Section 4 connected components of a preorder,
  Lemma `lem:gj` (`localBot_antisymmRel_of_le`, `componentFiber_exists_bot`,
  `instIsLocallyCompleteComponentFiber`, `instIsLocallyCartesianClosedComponentFiber`,
  `instIsLocallyFrameComponentFiber`), and the product equivalences `laxCommaEquivPi` and
  `laxCommaPartOrdEquivPi` with their componentwise descent-transfer equivalences.
- `Papers/arxiv_2407_08573/ConnectedComponents.lean`: Section 4 Theorems `thm:stabregepi.2` and
  `thm:char.2` (`thm_stabregepi2_part1_of_hasBinaryMeets`, `thm_stabregepi2_part2_descent`,
  `thm_stabregepi2_part2_global`, `thm_stabregepi2_part2_of_hasBinaryMeets`, `thm_char2`),
  Section 4 Corollary (`sec4_cor_isEffectiveDescent_iff`), and the Erratum 3 counterexample
  (`not_printed_thm_char2_part3`).
- `Papers/arxiv_2407_08573/Antisymmetry.lean`: Appendix A preservation and reflection of effective
  descent along `Pos // X ↪ Ord // X` (`laxCommaPartOrd_isEffectiveDescent_iff_preord`), Appendix A
  Theorem (1)–(3) (`laxCommaPartOrd_isRegularEpi_iff_of_hasBinaryMeets`,
  `laxCommaPartOrd_isStableRegularEpi_iff`, `laxCommaPartOrd_isDescent_iff`,
  `laxCommaPartOrd_isEffectiveDescent_iff`), Erratum 3 counterexample in `Pos // X`
  (`not_printed_appendix_thm_part3`), and the Appendix A locally-frame Corollary
  (`laxCommaPartOrd_isEffectiveDescent_iff_of_locallyFrame`).

## Source & Attribution

- **Title**: *Effective descent morphisms of ordered families*
- **Author(s)**: Maria Manuel Clementino, Rui Prezado
- **Copyright**: Copyright © 2025 Maria Manuel Clementino, Rui Prezado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.08573 (`arXiv:2407.08573v2`); arXiv math.CT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records mathematical discrepancies found in the compiled LaTeX source
`main.tex` of Maria Manuel Clementino and Rui Prezado,
*Effective descent morphisms of ordered families* (`arXiv:2407.08573`, 2025), together with
machine-checked counterexamples and sharp repaired characterizations.

### 1. Missing surjectivity hypothesis in Lemma 2.1(1) (`\label{lem:fam.desc}`, lines 427–439)

- **Printed statement**: For a morphism $f \colon (\alpha_j)_{j \in J} \to (\beta_k)_{k \in K}$
  in $\mathsf{Fam}(X)$ (where $X$ locally has binary meets), Lemma 2.1(1) states that $f$ is a
  descent morphism if and only if
  $$\forall k \in K, \quad \forall w \le \beta_k, \qquad w \cong \bigvee_{f(j) = k} w \wedge \alpha_j.$$
- **Counterexample**: Take $X = [0, 1]$ (a complete linear order and frame), $J = \emptyset$,
  $K = \{\ast\}$, and $\beta_\ast = 0$. For every $w \le 0$, we have $w = 0 = \bigvee \emptyset$,
  so the printed join condition holds. However, $f \colon \emptyset \to (0)$ is not surjective on
  index sets and is neither a descent morphism nor a pullback-stable regular epimorphism in
  $\mathsf{Fam}([0, 1])$ (pullback along $f$ collapses distinct parallel morphisms over $(0)$ to
  the unique map $\emptyset \to \emptyset$).
  Formalized in `Papers.arxiv_2407_08573.not_isDescent_pempty_to_zero_icc`
  (`Papers/arxiv_2407_08573/FamilialDescent.lean`).
- **Sharp repair**: Require `Function.Surjective f.f` alongside the local join condition.
  Formalized in `Papers.arxiv_2407_08573.formalCoproduct_isDescent_iff`
  (`Papers/arxiv_2407_08573/FamilialDescent.lean`). Note that for morphisms in $\mathsf{Ord} // X$
  and $\mathsf{Pos} // X$, surjectivity of the underlying map is already implied by the condition in
  $\mathsf{Ord}$ or $\mathsf{Pos}$, so Theorem `th:char` and Corollary `cor:char` are unaffected.

### 2. Regular and pullback-stable regular epimorphisms without global binary meets (Proposition 2.2 `\label{lem:stabregepi}` lines 496–519, Theorem `\label{thm:stabregepi.2}` lines 936–958, Appendix A Theorem (1)–(2) lines 1052–1072)

- **Printed statements**: Assuming only that $X$ is a locally complete ordered set (with or without
  a bottom element; or a locally complete poset in Appendix A), these results assert that for
  $f \colon (A, \alpha) \to (B, \beta)$ in $\mathsf{Ord} // X$ (or $\mathsf{Pos} // X$):
  1. $f$ is a regular epimorphism iff $f$ is a regular epimorphism in $\mathsf{Ord}$ (resp.
     $\mathsf{Pos}$) and $\forall b \in B,\ \beta(b) \cong \bigvee_{f(a) \le b} \alpha(a)$;
  2. $f$ is a pullback-stable regular epimorphism iff $f$ is a pullback-stable regular epimorphism
     in $\mathsf{Ord}$ (resp. $\mathsf{Pos}$) and
     $\forall b \in B,\ \forall w \le \beta(b),\ w \cong \bigvee_{f(a) = b} w \wedge \alpha(a)$.
- **Why both local-join and global-join interpretations fail without global binary meets**:
  Without global binary meets in $X$, $\mathsf{Ord} // X$, $\mathsf{Pos} // X$, and
  $\mathsf{Fam}(X)$ lack binary products and a terminal object, so regular epimorphisms in the
  slice category over $(B, \beta)$ (i.e., descent morphisms) strictly diverge from global regular
  epimorphisms in the ambient category, and local joins inside $\downarrow \beta(b)$ strictly
  diverge from global joins in $X$.
  - **Under local joins in $\downarrow \beta(b)$**: Let `ErratumTwoFivePoset` be the 5-element
    poset $\{\bot, a, b, x, v\}$ with $\bot < a, b < x$ and $\bot < a, b < v$ ($a, b$ incomparable;
    $x, v$ incomparable). Every principal downset is a finite Boolean algebra, so $X$ is locally a
    frame with a bottom element. The morphism $f \colon (\{0, 1\}_{\mathrm{disc}}, (a, b)) \to
    (\{\ast\}, x)$ is a descent morphism (and satisfies both printed local-join right-hand sides),
    yet fails to be a regular epimorphism (and hence fails to be a pullback-stable regular
    epimorphism) in $\mathsf{Ord} // X$, $\mathsf{Pos} // X$, and $\mathsf{Fam}(X)$: the map
    $(\{0, 1\}_{\mathrm{disc}}, (a, b)) \to (\{\ast\}, v)$ coequalizes the kernel pair of $f$ but
    does not factor through $(\{\ast\}, x)$ because $x \not\le v$.
    Formalized in `Papers.arxiv_2407_08573.not_isRegularEpi_erratumTwoFive`,
    `Papers.arxiv_2407_08573.not_isRegularEpi_partOrd_erratumTwoFive`, and
    `Papers.arxiv_2407_08573.not_isRegularEpi_formalCoproduct_erratumTwoFive`
    (`Papers/arxiv_2407_08573/LaxCommaRegularEpi.lean`).
  - **Under global joins in $X$**: Part (1) fails in the forward direction on the 6-element
    locally-frame poset with bottom `ErratumTwoSixPoset` $= \{\bot, a, b, x, v, w\}$ with
    $\bot < a, b < x < w$ and $\bot < a, b < v$. The morphism
    $f \colon (\{a_0, b_0 < c_1\}, (a, b, w)) \to (\{0 < 1\}, (x, w))$ sending $a_0, b_0 \mapsto 0$
    and $c_1 \mapsto 1$ is a regular epimorphism in both $\mathsf{Pos} // X$ and
    $\mathsf{Ord} // X$, yet $x$ is not a global least upper bound of $\{a, b\}$ in $X$ because
    $v$ is an upper bound of $\{a, b\}$ with $x \not\le v$.
    Formalized in `Papers.arxiv_2407_08573.isRegularEpi_erratumTwoSix_no_global_lub`
    (`Papers/arxiv_2407_08573/LaxCommaRegularEpi.lean`).
- **Sharp repairs**:
  1. **Descent (slice) characterization for all locally complete $X$ (no global meets needed)**:
     `IsDescent f` holds in $\mathsf{Ord} // X$ (resp. $\mathsf{Pos} // X$) if and only if
     `IsDescent f.hom` holds in $\mathsf{Ord}$ (resp. $\mathsf{Pos}$) and the local join condition
     in $\downarrow \beta(b)$ holds (`laxComma_isDescent_iff`, `thm_stabregepi2_part2_descent`,
     `laxCommaPartOrd_isDescent_iff`).
  2. **Global-join characterization of pullback-stable regular epimorphisms for all locally
     complete $X$**: `IsStableRegularEpi f` holds if and only if `IsStableRegularEpi f.hom` holds
     and every $w \le \beta(b)$ is a global `IsLUB` in $X$ of $\{w \wedge \alpha(a) \mid f(a) = b\}$
     (`laxComma_isStableRegularEpi_iff`, `thm_stabregepi2_part2_global`,
     `laxCommaPartOrd_isStableRegularEpi_iff`, and `formalCoproduct_isStableRegularEpi_iff`).
  3. **Global binary meets characterization**: Assuming `[HasBinaryMeets X]`, local joins coincide
     with global joins, `IsDescent f ↔ IsStableRegularEpi f`, and both (1) and (2) hold verbatim
     (`laxComma_isRegularEpi_iff_of_hasBinaryMeets`,
     `laxComma_isStableRegularEpi_iff_of_hasBinaryMeets`,
     `thm_stabregepi2_part1_of_hasBinaryMeets`, `thm_stabregepi2_part2_of_hasBinaryMeets`,
     `laxCommaPartOrd_isRegularEpi_iff_of_hasBinaryMeets`,
     `laxCommaPartOrd_isStableRegularEpi_iff_of_hasBinaryMeets`).

### 3. Incorrect join index set in Theorem `\label{thm:char.2}` (3) (line 988) and Appendix A Theorem (3) (line 1097)

- **Printed statements**: Both Theorem `thm:char.2` (3) (line 988) and Appendix A Theorem (3)
  (line 1097) print the effectiveness conclusion for a descent datum $(\sigma(a))_{a \in A}$ as
  $$\forall b \in B, \quad \forall a' \in f^{-1}(b), \qquad
    \alpha(a') \wedge \bigvee_{a \in A} \sigma(a) \cong \sigma(a'),$$
  taking the join over all $a \in A$ rather than over the fiber $a \in f^{-1}(b)$ (as printed
  correctly in Theorem `th:char` (3), line 626).
- **Counterexample**: Take $X = \mathrm{Fin}\ 2 = \{0 < 1\}$ (a finite Boolean algebra and complete
  linear order), $A = B = \mathrm{Bool}$ with the discrete order, $\alpha = \beta = \mathrm{const}\ 1$,
  and $f = \mathrm{id}_A$. Then $f$ is an isomorphism (hence an effective descent morphism in both
  $\mathsf{Ord} // X$ and $\mathsf{Pos} // X$). The family $\sigma(\mathrm{false}) = 0$,
  $\sigma(\mathrm{true}) = 1$ satisfies $\sigma \le \alpha$ and the fiberwise cocycle condition
  trivially, yet at $b = \mathrm{false}$, $a' = \mathrm{false}$,
  $$\alpha(\mathrm{false}) \wedge \bigvee_{a \in A} \sigma(a) = 1 \wedge (0 \vee 1) = 1 \neq 0 =
    \sigma(\mathrm{false}).$$
  Formalized in `Papers.arxiv_2407_08573.not_printed_thm_char2_part3`
  (`Papers/arxiv_2407_08573/ConnectedComponents.lean`) and
  `Papers.arxiv_2407_08573.not_printed_appendix_thm_part3`
  (`Papers/arxiv_2407_08573/Antisymmetry.lean`).
- **Sharp repair**: Restrict the join to the fiber $a \in f^{-1}(b)$, matching Theorem `th:char`
  (3) (line 626). Formalized in `Papers.arxiv_2407_08573.thm_char2`
  (`Papers/arxiv_2407_08573/ConnectedComponents.lean`) and
  `Papers.arxiv_2407_08573.laxCommaPartOrd_isEffectiveDescent_iff`
  (`Papers/arxiv_2407_08573/Antisymmetry.lean`).
