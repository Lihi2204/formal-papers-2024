# Formalization of *On limited and almost limited operators between Banach lattices*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to `Limited_aLimited_13feb2025_arX.tex` (`arXiv:2402.09123`, v2, 12 Feb 2025).

### 1. Definition 1.10(e) (lines 319–321)

- **Source statement**: The parenthetical equivalence states that $T : X \to F$ is limitedly L-weakly compact iff $T^\ast f_n \stackrel{w}{\to} 0$ (weakly null in $X^\ast$) for every disjoint bounded sequence $(f_n)$ in $F^\ast$.
- **Note**: For bounded disjoint $(f_n)$ in $F^\ast$, limitedly L-weakly compact operators are characterized by weak$^\ast$-nullity $T^\ast f_n \stackrel{w^\ast}{\to} 0$ in $X^\ast$, not weak nullity $T^\ast f_n \stackrel{w}{\to} 0$.
- **Counterexample**: [`exists_counterexample_def_1_10_e`](Papers/arxiv_2402_09123/Preliminaries.lean) takes $X = F = c_0 = C_0(\mathbb{N}, \mathbb{R})$ and $T = \mathrm{Id}_{c_0}$. Since $c_0$ has order-continuous norm, every limited subset is L-weakly compact, so $\mathrm{Id}_{c_0}$ is limitedly L-weakly compact (`id_c0_isLimitedlyLWeaklyCompact`). However, the coordinate evaluation functionals `c0CoordDual n` form a disjoint norm-$1$ sequence in $c_0^\ast \cong \ell^1$ whose images under $\mathrm{Id}_{c_0}^\ast$ fail to be weakly null (`not_isWeakNullSeq_c0CoordDual` via the Schur property of $\ell^1$).
- **Formalization**: Replace $T^\ast f_n \stackrel{w}{\to} 0$ with weak$^\ast$-nullity $T^\ast f_n \stackrel{w^\ast}{\to} 0$, proved in [`isLimitedlyLWeaklyCompactOperator_iff_dualMap_weakStarNull`](Papers/arxiv_2402_09123/Preliminaries.lean).

### 2. Theorem 3.2(ii) (line 1006)

- **Source statement**: For $F \in (d)$, the paper states $l\text{-}\mathrm{Lwc}(E, F) \cap \mathrm{Mwc}(E, F) \subseteq \mathrm{aLim}(E, F)$ for every Banach lattice $E$.
- **Note**: The proof invokes the disjoint criterion ([EMM13, Theorem 2.7]) to obtain $\lVert T^\ast f_n \rVert \to 0$ from $T^\ast f_n \stackrel{w^\ast}{\to} 0$ and $(T^\ast f_n)(x_n) \to 0$, which requires $|T^\ast f_n| \stackrel{w^\ast}{\to} 0$; without order-boundedness of $T$ or weak$^\ast$-sequential continuity of lattice operations in $E^\ast$, $|T^\ast f_n|$ need not be weak$^\ast$-null.
- **Counterexample**: [`exists_counterexample_prop_3_2_ii`](Papers/arxiv_2402_09123/FourierCounterexamples.lean) and [`not_forall_isAlmostLimited_of_isLimitedlyLWeaklyCompact_and_isMWeaklyCompact`](Papers/arxiv_2402_09123/AlmostLimitedOperators.lean) construct the trigonometric Fourier coefficient operator `trigFourierOp : C([0, 1], ℝ) →L[ℝ] L²(ℕ, count)`, which maps into a reflexive KB-space (hence $F \in (d)$), is both M-weakly compact (`trigFourierOp_isMWeaklyCompactOperator`) and limitedly L-weakly compact (`trigFourierOp_isLimitedlyLWeaklyCompactOperator`, since $C([0, 1], \mathbb{R})$ has the Dunford–Pettis and Grothendieck / weak$^\ast$-to-weak limited properties on disjoint dual functionals), yet is not almost limited (`not_isAlmostLimitedOperator_trigFourierOp`).
- **Formalization**: Assume `T.IsOrderBoundedOperator ∨ HasWeakStarSeqContinuousLatticeOps E`, proved in [`isAlmostLimitedOperator_of_isMWeaklyCompact_of_orderBounded_or_weakStarSeqContinuous`](Papers/arxiv_2402_09123/AlmostLimitedOperators.lean) (under which `T.IsMWeaklyCompactOperator` alone suffices).

### 3. Lemma 3.6 (lines 1124–1128)

- **Source statement**: The lemma asserts without extra hypotheses that $T : E \to F$ is positively limited iff $(T^\ast y_n^\ast)(x_n) \to 0$ for every weak$^\ast$-null $(y_n^\ast)$ in $F_+^\ast$ and every disjoint bounded $(x_n)$ in $E_+$.
- **Note**: As in Theorem 3.2(ii), deducing $\lVert T^\ast y_n^\ast \rVert \to 0$ from $(T^\ast y_n^\ast)(x_n) \to 0$ requires $|T^\ast y_n^\ast| \stackrel{w^\ast}{\to} 0$, which holds when $T$ is order-bounded or $E^\ast$ has weak$^\ast$-sequentially continuous lattice operations, but fails in general.
- **Counterexample**: [`exists_counterexample_lemma_3_6`](Papers/arxiv_2402_09123/FourierCounterexamples.lean) and [`not_forall_isPositivelyLimited_iff_disjoint_apply_tendsto_zero`](Papers/arxiv_2402_09123/AlmostLimitedOperators.lean) verify that `trigFourierOp : C([0, 1], ℝ) →L[ℝ] L²(ℕ, count)` satisfies $(T^\ast f_n)(x_n) \to 0$ on all disjoint bounded nonnegative $(x_n)$ and nonnegative weak$^\ast$-null $(f_n)$, yet fails to be positively limited (`not_isPositivelyLimitedOperator_trigFourierOp`).
- **Formalization**: Add `T.IsOrderBoundedOperator ∨ HasWeakStarSeqContinuousLatticeOps E`, proved in [`isPositivelyLimitedOperator_iff_disjoint_apply_tendsto_zero_paper`](Papers/arxiv_2402_09123/AlmostLimitedOperators.lean).

### 4. Proposition 4.3(vi) (lines 1356–1373)

- **Source statement**: Let $\mathcal{T} \subseteq \mathrm{L}(X, F)$ be norm bounded and $S \in \mathrm{L}(F, G)$. Item (vi) states that if $\mathcal{T} \in \mathbf{semi}\text{-}\mathbf{K}(E, F)$ and $S \in \mathrm{Lwc}(F, G)$, then $\mathcal{T} \circ S \in \mathbf{K}(E, G)$ (written in reversed order $\mathcal{T} \circ S$ for the post-composition $S \circ \mathcal{T} = \{S \circ T : T \in \mathcal{T}\}$, and changing domain letter $X$ in line 1356 to $E$ in lines 1359–1371).
- **Note**: Even under the intended post-composition $S \circ \mathcal{T}$ on a single space $E = F$, an L-weakly compact operator $S \in \mathrm{Lwc}(F, G)$ need not map order intervals $[-u, u]$ into relatively compact sets, so $S \circ \mathcal{T}$ need not be collectively compact when $\mathcal{T}$ is collectively semi-compact.
- **Counterexample**: [`exists_counterexample_prop_4_3_vi`](Papers/arxiv_2402_09123/FourierCounterexamples.lean) and [`not_forall_isCollectivelyCompact_of_isCollectivelySemiCompact_comp_isLWeaklyCompact`](Papers/arxiv_2402_09123/CollectiveFamilies.lean) take $E = F = C([0, 1], \mathbb{R})$, $G = L^2([0, 1])$, $\mathcal{F} = \{\mathrm{Id}_{C[0, 1]}\}$, and $S = \mathtt{unitIntervalToL2}$ (canonical inclusion into $L^2([0, 1])$). Here $\mathcal{F}$ is norm-bounded and collectively semi-compact (`B_{C[0, 1]} = [-1, 1]`), $S$ is L-weakly compact (`unitIntervalToL2_isLWeaklyCompactOperator`), yet $\{S \circ T : T \in \mathcal{F}\} = \{S\}$ is not collectively compact (`not_isCompactOperator_unitIntervalToL2`).
- **Formalization**: Replace $S \in \mathrm{Lwc}(F, G)$ with AM-compactness $S \in \mathrm{AMc}(F, G)$ (assuming completeness of $G$), proved in [`isCollectivelyCompact_comp_of_isCollectivelySemiCompact_of_isAMCompactOperator`](Papers/arxiv_2402_09123/CollectiveFamilies.lean).

### Formalization Notes (Standard Tacit Conventions)

- **Nondegeneracy**: Theorem 3.5 tacitly assumes $F \neq \{0\}$ (`[Nontrivial F]`) and Theorem 3.12 tacitly assumes $X \neq \{0\}$ (`[Nontrivial X]`).
- **Cross-reference typo**: The proof of Proposition 4.4(iv) at line 1416 labels the item `(vi)` instead of `(iv)`.

## Source & Attribution

- **Title**: *On limited and almost limited operators between Banach lattices*
- **Author(s)**: Safak Alpay, Svetlana Gorokhova
- **Copyright**: Copyright © 2024 Safak Alpay, Svetlana Gorokhova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.09123 (`arXiv:2402.09123v3`, v2, 12 Feb 2025); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 of all compiled definitions, lemmas, propositions, theorems, corollaries, assertions, examples, and counterexamples in `Limited_aLimited_13feb2025_arX.tex` (`arXiv:2402.09123`, v2). All results are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All paper-specific declarations reside inside `namespace Papers.arxiv_2402_09123` and are built on reusable Banach-space and Banach-lattice infrastructure from `Mathlib`, `TauCeti`, and `PaperLib` (including `PaperLib.Analysis.Normed.BanachLattice.Operators.*`, `PaperLib.Analysis.Normed.BanachLattice.*`, and `PaperLib.Analysis.Spectral.CollectivelyCompact`). Four statements requiring explicit Banach-lattice hypotheses are paired with compiling counterexamples and sharp amended theorems documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2402_09123.lean`](Papers/arxiv_2402_09123/) | Root export umbrella |
| [`ContinuousUnitInterval.lean`](Papers/arxiv_2402_09123/ContinuousUnitInterval.lean) | Scoped Banach-lattice structure on `C(X, ℝ)`, `(DPSP)` and `(PGP)` on `C([0, 1], ℝ)`, dyadic Rademacher dual sequence |
| [`DyadicRademacher.lean`](Papers/arxiv_2402_09123/DyadicRademacher.lean) | Norm-`1` computation, non-weak-nullity, and failure of `(DDSP)`, `(d)`, `(DGP)` on `C([0, 1], ℝ)` |
| [`FourierCounterexamples.lean`](Papers/arxiv_2402_09123/FourierCounterexamples.lean) | `trigFourierOp : C([0, 1], ℝ) →L[ℝ] ℓ²(ℕ)` and `unitIntervalToL2 : C([0, 1], ℝ) →L[ℝ] L²([0, 1])` counterexamples |
| [`Preliminaries.lean`](Papers/arxiv_2402_09123/Preliminaries.lean) | Section 1: Lemma 1.1 through Definition 1.10, remarks, Example 1.8, and Definition 1.10(e) counterexample |
| [`DualLatticeContinuity.lean`](Papers/arxiv_2402_09123/DualLatticeContinuity.lean) | Section 2 (Part A): Lemma 2.1 through Example 2.10 (`w*`-continuous lattice operations, `AMc`, `aDP`, `PSP`) |
| [`WeaklyCompactLimited.lean`](Papers/arxiv_2402_09123/WeaklyCompactLimited.lean) | Section 2 (Part B): Theorem 2.11 through Proposition 2.17 (dual KB, Dunford–Pettis, operator squares, `l-Lwc`, `l-Mwc`) |
| [`AlmostLimitedOperators.lean`](Papers/arxiv_2402_09123/AlmostLimitedOperators.lean) | Section 3: Theorem 3.1 through Corollary 3.16 (almost/positively limited operators, ideal center, enveloping norm) |
| [`CollectiveFamilies.lean`](Papers/arxiv_2402_09123/CollectiveFamilies.lean) | Section 4: Definition 4.1 through Proposition 4.8 (collectively limited, semi-compact, `Mwc`, `aDP` families) |

## Source-to-Lean Summary

- **Section 1 (`Preliminaries.lean`, `ContinuousUnitInterval.lean`, `DyadicRademacher.lean`)**:
  - Lemma 1.1 (`dual_orderContinuous_tfae`), Definition 1.2 & remarks (`isLimitedSet_iff_paper`, `closedBall_c0_isLimitedSet_linfty`, `isLWeaklyCompactSet_subset_orderContinuousPart`, `isLimitedSet_closedBall_of_finiteDimensional`), Lemma 1.3 (`isCompact_closure_of_approx`, `isCompact_closure_toWeakSpace_of_approx`, `isLimitedSet_of_approx`, `isAlmostLimitedSet_of_approx`).
  - Definitions 1.4–1.5 & remarks (`HasDunfordPettisProperty`, `HasGelfandPhillipsProperty`, separable/reflexive GPP, `(DDw*P)`, `(PSP)`, `(DDSP)`, `(d)`, `(PGP)`, `(DGP)`), Assertions 1.6–1.7 & remarks (`bidual_isKBSpace_of_dgp_of_ddws`, `ddws_of_bidual_isKBSpace`, `sigmaDedekindComplete_hasPropertyD`, `lp_hasPropertyD`, `linfty_measure_hasPropertyD`, `linfty_seq_hasPropertyD`, `ddsp_implies_dpsp`, `ddsp_and_propertyD_iff_dpsp_and_propertyD`, `pgp_and_propertyD_implies_dgp`).
  - Example 1.8 (`example_1_8_continuous_unitInterval`), Definition 1.9 & remarks (`id_c0_isAlmostMWeaklyCompact`, `c0ToLinfty_isLimited_not_isCompact`, `not_isLimitedSet_symmIcc_c`), Definition 1.10 (`isLimitedlyLWeaklyCompactOperator_iff_dualMap_weakStarNull`, `isSemiCompactOperator_iff_isLWeaklyCompactOperator`, and counterexample `exists_counterexample_def_1_10_e`).
- **Section 2 (`DualLatticeContinuity.lean`, `WeaklyCompactLimited.lean`)**:
  - Lemma 2.1 (`hasWeakStarSeqContinuousLatticeOps_iff_almostOrderBounded_limited`), Proposition 2.2, Corollary 2.3 & Remark `id_linfty_isSemiCompact_not_compact_etc`, Corollary 2.4 & Remarks (`isCompactOperator_comp_of_isAMCompact_of_isOrderBounded_isAlmostDunfordPettis`, `id_L2_unitInterval_isWeaklyCompact_not_amc`).
  - Theorem 2.5, Corollary 2.6, Corollary 2.7, Definition 2.8 & Remark `id_L1_unitInterval_aDP_not_DP`, Theorem 2.9, Example 2.10 (`exists_nonneg_compact_limited_not_mwc_of_not_isKBSpace_dual`).
  - Theorem 2.11, Theorem 2.12 & Remarks (`l1_to_real_limited_not_mwc`, `id_l2_weaklyCompact_not_limited`), Theorem 2.13 (`isKBSpace_orderedDual_or_hasDunfordPettisProperty_of_weaklyCompact_subset_limited`), Proposition 2.14 & Remarks (`isCompactOperator_comp_of_regular_aDP`, `id_c_isSemiCompact_sq_not_compact`), Theorem 2.15, Proposition 2.16, Proposition 2.17 & bi-bounded / b-weakly compact remark (`IsBWeaklyCompactOperator`).
- **Section 3 (`AlmostLimitedOperators.lean`, `FourierCounterexamples.lean`)**:
  - Theorems 3.1–3.5 (with tacit `[Nontrivial F]` in Theorem 3.5), Lemma 3.6, Theorems 3.7–3.8 (`IsInIdealCenter`), Proposition 3.9, Assertion 3.10, Corollary 3.11 (`RegularEnveloping`), Theorem 3.12 (with tacit `[Nontrivial X]`), Proposition 3.13, Theorem 3.14, Proposition 3.15, Corollary 3.16, plus counterexamples `exists_counterexample_prop_3_2_ii` and `exists_counterexample_lemma_3_6`.
- **Section 4 (`CollectiveFamilies.lean`, `FourierCounterexamples.lean`)**:
  - Definition 4.1 (all 8 collective classes & automatic norm-boundedness), Example 4.2 (`l2ToLinftyDiagOp`), Proposition 4.3 (i)–(vii) + `exists_counterexample_prop_4_3_vi`, Proposition 4.4, Theorem 4.5, Corollary 4.6, Example 4.7, Proposition 4.8.
