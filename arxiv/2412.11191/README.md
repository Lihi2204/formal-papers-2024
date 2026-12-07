# Products of $C^*$-Algebras That Do Not Embed into the Calkin Algebra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Damian Głodkowski and Piotr Koszmider, *Products of C*-algebras that do not
embed into the Calkin algebra* (`arXiv:2412.11191v1`, `main.tex`).

## Source & Attribution

- **Title**: *Products of C*-algebras that do not embed into the Calkin algebra*
- **Author(s)**: Damian Głodkowski, Piotr Koszmider
- **Copyright**: Copyright © 2025 Damian Głodkowski, Piotr Koszmider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11191 (`arXiv:2412.11191v1`); DOI: https://doi.org/10.4064/fm250516-22-9; *Fundamenta Mathematicae* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the published source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Conditional Hypotheses

- **Cohen-model hypothesis**: Because the non-embeddability theorems in Sections 1, 3, and 4 hold in
  the Cohen model rather than unconditionally under standard Lean axioms alone, they take the
  explicit set-theoretic model hypothesis `ZFClass.IsCohenModel`
  (`PaperLib/SetTheory/Forcing/CohenModel.lean`), stating that the ambient universe
  `Set.univ : ZFClass` is a generic extension $M[G]$ over a transitive model
  $M \models \mathrm{ZFC} + \mathsf{CH}$ by the Cohen forcing poset
  $\mathrm{Fn}^M(\omega_2^M, 2)$. Proposition 26
  (`exists_disjoint_noncompact_prod`) is stated explicitly for any generic extension $M[G] = V$
  satisfying `M.IsCohenExtensionAt M.modelOmegaTwo G` and `M.genericExtension G = Set.univ`, and
  generalizes the paper statement by omitting the redundant non-compactness assumption on $B_\gamma$
  (which follows from $E_{n,\gamma(n)} \notin \mathcal{K}(\ell_2)$ and
  $E_{n,\gamma(n)} \le^{\mathcal{K}} B_\gamma$).
- **Scope**: Sections 1–4 of `main.tex` (all formalizable definitions,
  lemmas, propositions, corollaries, and theorems) are formalized faithfully under standard Lean
  axioms; Section 5 consists of historical remarks and two open questions. Minor source statement
  discrepancies are documented with formal counterexamples in
  [Formalization Notes](#formalization-notes).

## Source-to-Lean Correspondence

| Compiled TeX Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1 | `no_emb_products_and_coronas_calkin_main` | `ReducedProductObstruction.lean` |
| Definitions 2–3 (multiplier algebra, corona, double centralizer) | `coronaIdeal`, `CoronaAlgebra`, `DoubleCentralizer` | `CStarProducts.lean` |
| Lemma 4 | `exists_almostDisjoint_continuum`, `exists_emb_c0Continuum_linftyModC0`, `exists_emb_c0Continuum_calkin` | `CStarProducts.lean` |
| Definition 5 (repaired; see [Formalization Notes](#formalization-notes)) | `FinOneSqrtRat`, `FinOneSqrtRatCode`, `countable_finOneSqrtRat`, `not_countable_literalFinOneSqrtRat` | `CalkinOperators.lean`, `HilbertEstimateAndReductions.lean`, `BooleanQuotientAndProjections.lean` |
| Lemma 6 | `dense_finOneSqrtRat_inter_tailSphere` | `CalkinOperators.lean` |
| Definition 7 | `IsVeryOrthonormal` | `CalkinOperators.lean` |
| Lemma 8 | `tendsto_norm_compact_orthonormal` | `CalkinOperators.lean` |
| Lemma 9 | `exists_modulus_compact_veryOrthonormal` | `CalkinOperators.lean` |
| Lemma 10 | `exists_veryOrthonormal_of_noncompact_proj` | `CalkinOperators.lean` |
| Lemma 11 | `norm_proj_sub_lt_of_gt`, `norm_inner_proj_gt_of_gt`, `norm_inner_proj_le_nineteen_hundredths`, `false_of_proj_compact_estimates` | `CalkinOperators.lean`, `HilbertEstimateAndReductions.lean` |
| Definition 12 | `IsDeltaSystem` | `DeltaSystems.lean` |
| Lemma 13 | `exists_deltaSystem_alephTwo_of_ch`, `exists_deltaSystem_omegaTwo_in_model` | `DeltaSystems.lean`, `InternalSetCombinatorics.lean` |
| Lemma 14 | `exists_disjoint_cross_of_ch`, `exists_disjoint_cross_in_model` | `DeltaSystems.lean`, `InternalSetCombinatorics.lean` |
| Lemma 15 | `exists_disjoint_omegaTwo_seqs`, `exists_disjoint_omegaTwo_seqs_in_model` | `DeltaSystems.lean`, `InternalSetCombinatorics.lean` |
| Definitions 16–17 (Cohen forcing poset, lifts & symmetry) | `ZFClass.cohenForcingPoset`, `ZFClass.IsCohenExtensionAt`, `ZFClass.IsCohenModel`, `CohenCond`, `CohenCond.permLiftCond`, `permLiftName`, `CohenCond.IsSymmetricCond` | `PaperLib/SetTheory/Forcing/CohenModel.lean`, `CohenPoset.lean`, `CohenForcingModel.lean` |
| Lemma 18 | `CohenCond.IsSymmetricCond.symm` | `CohenPoset.lean` |
| Lemma 19 | `CohenCond.exists_symmetric_extension`, `CohenCond.compat_permLiftCond_restrict`, `CohenCond.isSymmetricCond_union_permLiftCond_restrict` | `CohenPoset.lean`, `CohenBitFlips.lean` |
| Definition 20 (nice names & supports) | `HasSupport`, `hasSupport_niceSubName`, `exists_countable_support_niceSubName` | `CohenDecision.lean`, `InternalDeltaSystems.lean` |
| Lemma 21 | `exists_decide_ground_small_dom`, `exists_decide_groundMem_small_dom` | `CohenDecision.lean`, `CohenBitFlips.lean` |
| Lemma 22 | `exists_decide_natFun_small_dom`, `exists_decide_forcedNatFun_small_dom`, `exists_decide_funcFormula_natFun_small_dom` | `CohenDecision.lean`, `CohenBitFlips.lean` |
| Lemma 23 (`[Jech, Lemma 14.37]`) | `pfaForces_forcingAutLiftName_iff`, `pfaForces_permLiftName_iff` | `ForcingAutomorphisms.lean`, `CohenForcingModel.lean` |
| Lemma 24 | `forces_iff_of_isSymmetricCond`, `pfaForces_restrict_of_hasSupport'`, `forces_iff_of_isSymmetricCond'` | `CohenDecision.lean`, `CohenBitFlips.lean` |
| Lemma 25 | `exists_involution_family_of_ch` | `InvolutionFamily.lean` |
| `[Farah, Lemma 3.1.13]` | `exists_isStarProjection_calkinMk_eq` | `CalkinOperators.lean` |
| Proposition 26 | `exists_disjoint_noncompact_prod` | `NonCompactProduct.lean` |
| Theorem 27 | `no_emb_c0ContinuumProd_calkin` | `NonCompactProduct.lean` |
| Theorem 28 | `no_emb_reducedProduct_calkin` | `ReducedProductObstruction.lean` |
| Corollary 29 | `no_emb_product_calkin`, `no_emb_calkinProd_calkin` | `ReducedProductObstruction.lean` |
| Lemma 30 | `diagMultiplier`, `exists_emb_seqModFin_coronaStabilization` | `CStarProducts.lean` |
| Corollary 31 | `no_emb_coronaStabilization_calkin`, `no_emb_coronaStabilization_calkin_self` | `ReducedProductObstruction.lean` |

## Intended-Domain Witnesses & Key Reusable Infrastructure

- `Papers.arxiv_2412_11191.joint_main_hypotheses_inhabited_on_calkin` and
  `joint_main_hypotheses_inhabited_on_c0Continuum` verify joint satisfiability of the $C^*$-algebra
  and infinite Boolean quotient hypotheses on $\mathcal{Q}(\ell_2)$ with $\mathrm{Fin}$ and
  $c_0(2^{\aleph_0})$ with $\{\emptyset\}$ (`ReducedProductObstruction.lean`).
- `Papers.arxiv_2412_11191.operator_hypotheses_inhabited_noncompact_prod` verifies joint
  consistency of the operator hypotheses of Proposition 26 on non-compact
  Hilbert-space projections.
- `PaperLib/SetTheory/Forcing/CohenModel.lean` provides `ZFClass.cohenForcingPoset`,
  `ZFClass.IsCohenExtensionAt`, `ZFClass.IsCohenModel`, countable-model relative consistency via
  Rasiowa–Sikorski (`ZFClass.exists_countable_cohenExtension`), and base/sharpness checks.

## Formalization Notes

Source: Damian Głodkowski and Piotr Koszmider, *Products of C*-algebras that do not embed into the
Calkin algebra* (`arXiv:2412.11191v1`, DOI `10.4064/fm250516-22-9`, *Fundamenta Mathematicae*, 2025;
`main.tex`).

### 1. Countability Condition in Definition 5 (`main.tex:391-398`)

In Definition 5 (`main.tex:391-398`), the countable dense subset
$Fin_1(\sqrt{\mathbb{Q}}) \subseteq \ell_2$ over $\mathbb{C}$ is literally defined by the three
conditions:
1. $\|v\| = 1$,
2. $|v(n)|^2 \in \mathbb{Q}$ for each $n \in \mathbb{N}$,
3. $\{n \in \mathbb{N} : v(n) \neq 0\}$ is finite.

For complex sequences $\ell_2(\mathbb{N}, \mathbb{C})$, condition (2) only constrains the modulus
squared $|v(n)|^2$ and leaves complex phases arbitrary. Every vector $v$ supported at coordinate $0$
with $v(0) = t + i\sqrt{1 - t^2}$ ($t \in [-1, 1]$) has $\|v\| = 1$, $|v(0)|^2 = 1 \in \mathbb{Q}$,
and finite support $\{0\}$, so the literal set has cardinality at least $2^{\aleph_0}$ and is
uncountable rather than countable (whereas the Section 3 forcing name argument requires a
countable set of codes for $v \in Fin_1(\sqrt{\mathbb{Q}})$).

- **Formal counterexample**: `Papers.arxiv_2412_11191.literalFinOneSqrtRat`,
  `Papers.arxiv_2412_11191.cardinal_continuum_le_literalFinOneSqrtRat`, and
  `Papers.arxiv_2412_11191.not_countable_literalFinOneSqrtRat` in
  `Papers/arxiv_2412_11191/BooleanQuotientAndProjections.lean`.
- **Repaired formulation**: `Papers.arxiv_2412_11191.FinOneSqrtRat` in
  `Papers/arxiv_2412_11191/CalkinOperators.lean` uses the coordinatewise condition
  $(\mathrm{Re}\,v(n))^2, (\mathrm{Im}\,v(n))^2 \in \mathbb{Q}$ (equivalently
  $\mathrm{Re}\,v(n), \mathrm{Im}\,v(n) \in \pm\sqrt{\mathbb{Q}_{\ge 0}}$, matching the $\mathbb{R}$
  formulation applied separately to real and imaginary parts). This yields countability
  (`countable_finOneSqrtRat`), density in every tail sphere $X_n$
  (`dense_finOneSqrtRat_inter_tailSphere`), and bijection with $\mathbb{N}$
  (`equivFinOneSqrtRatNat`).

### 2. Specialization Ideal Preceding Corollary 29 (`main.tex:1075`)

In `main.tex:1075`, immediately before Corollary 29, the specialization of
Theorem 28 is written as *"Taking $\mathcal{I} = \{\{0\}\}$"*. Literally,
`{({0} : Set ℕ)}` omits `∅` and is not downward-closed, so it is not an ideal of subsets of
$\mathbb{N}$. Moreover, taking the smallest ideal containing $\{0\}$ (namely
$\{\emptyset, \{0\}\} = \mathrm{principal}(\{0\})$) produces a nonzero closed ideal
$\bigoplus_{\{\emptyset, \{0\}\}} \mathcal{A}_n$ containing coordinate-$0$ sequences, so the
resulting quotient annihilates $\mathcal{A}_0$ rather than recovering $\prod_{n \in \mathbb{N}}
\mathcal{A}_n$.

- **Formal counterexamples**: `Papers.arxiv_2412_11191.notMem_empty_singleton_singleton_zero`
  and `Papers.arxiv_2412_11191.single_mem_reducedIdeal_principal_singleton_zero` in
  `Papers/arxiv_2412_11191/ReducedProductObstruction.lean`.
- **Repaired specialization**: Using the trivial bottom ideal $\mathcal{I} = \{\emptyset\}$ (`⊥ :
  Order.Ideal (Set ℕ)`), $\wp(\mathbb{N}) / \{\emptyset\} \cong \wp(\mathbb{N})$ is infinite
  (`infinite_booleanQuotient_bot`), $\bigoplus_{\{\emptyset\}} \mathcal{A}_n = \{0\}$
  (`mem_reducedIdeal_bot_iff`), and the quotient is canonically $*$-isomorphic to the full product
  $\prod_{n \in \mathbb{N}} \mathcal{A}_n$ (`reducedProductBotStarAlgEquiv`,
  `no_emb_product_calkin`).
