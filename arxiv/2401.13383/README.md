# Partial Representations of Orderings (`arXiv:2401.13383`)

Lean 4 (`v4.36.0`, `module` system) formalization of Gianni Bosi, Asier Estevan, and Magali Zuanon, *Partial representations of orderings* (`arXiv:2401.13383`, submitted 2024-01-24), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `PaperLib` carriers.

## Formalization Notes

The following discrepancies were identified while formalizing compiled results in `main.tex` (`arXiv:2401.13383`, up to `\end{document}`). All counterexamples and amended theorems compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2401_13383`.

1. **Diagonal pairs and one-way implication in Definition 12 (`main.tex` L316–319) and Remark 13(ii) (`main.tex` L327)**
   - *Source statement*: A preorder `R` is said to be partial multi-utility representable if for every `x ≾ y` there exists `u ∈ U` with `u(x) ≤ u(y)` and `v(x) ≤ v(y)` for all `v ∈ U` defined at both `x` and `y`; Remark 13(ii) (`main.tex` L327) states `x ~ y` iff there exists `u ∈ U` with `u(x) = u(y)` and `v(x) = v(y)` for all `v ∈ U` defined on both `x` and `y`.
   - *Discrepancy*: Stated literally, the definition is only a one-way implication (missing the converse direction characterizing `x ≾ y`, contrary to Remark 16(1) and Proposition 17). Moreover, making the equivalence two-way over all pairs `(x, y)` fails at diagonal pairs `(x, x)` (in both Definition 12 and Remark 13(ii)) whenever `x` is an isolated point outside `⋃ u ∈ U, u.Dom` (so `x ≾ x` and `x ~ x` by reflexivity even though no `u ∈ U` is defined at `x`).
   - *Counterexample*: `Papers.arxiv_2401_13383.not_forall_diag_partialMultiUtility_examplePoset3` (`FinitePosetScott.lean`) proves that for the singleton partial representation `{examplePoset3PartialU}` of `ExamplePoset3`, the all-pairs biconditional fails at `(x₃, x₃)` because the isolated point `x₃` lies outside `examplePoset3PartialU.Dom` (forcing the diagonal indifference equivalence in Remark 13(ii) to fail at `(x₃, x₃)` for the same reason).
   - *Formalized repair*: `IsPartialMultiUtilityRep` (`Defs.lean`) requires reflexivity (`Std.Refl R`) together with the two-way equivalence on all distinct pairs `x ≠ y`, and `IsPartialMultiUtilityRep.antisymmRel_iff_of_ne` (`Defs.lean`) proves the indifference characterization on distinct pairs `x ≠ y`, matching Remark 16(3), Example 27, and Remark 35; when `⋃ u ∈ U, u.Dom = X`, `isPartialMultiUtilityRep_iff_forall_of_cover` (`Defs.lean`) proves equivalence with the uniform all-pairs biconditional.

2. **Missing third linear-extension labeling in Figure 3 (`main.tex` L580–637, Example 27)**
   - *Source statement*: Figure 3 depicts the 3-element poset `{x₁ ⊑ x₂}` with isolated point `x₃` and draws two labelings, `(x₁, x₂, x₃) ↦ (2, 3, 1)` and `(1, 2, 3)`, for its random structure.
   - *Discrepancy*: The poset admits a third valid bijective linear-extension labeling `(x₁, x₂, x₃) ↦ (1, 3, 2)` (`examplePoset3Labeling₃`, corresponding to `(0, 2, 1)` in 0-based `Fin 3`), so the full random structure has cardinality `3` rather than `2`.
   - *Verification & repair*: `randomStructure_examplePoset3` (`FinitePosetScott.lean`) proves `randomStructure ExamplePoset3 = {examplePoset3Labeling₁, examplePoset3Labeling₂, examplePoset3Labeling₃}` with `encard = 3`; `isRichterPelegMultiUtilityRep_examplePoset3_two` confirms that the two drawn labelings already form a 2-element total Richter–Peleg multi-utility representation, and `two_le_encard_of_isMultiUtilityRep_examplePoset3` confirms no single total function suffices.

3. **Missing bijectivity / separation hypothesis in the converse of Corollary 25 (`main.tex` L565–567)**
   - *Source statement*: A function `u : X → {1, ..., n}` on a finite poset `(X, ⊑)` (`|X| = n`) is a labeling iff it is continuous with respect to the Scott topologies.
   - *Discrepancy*: Under Definition 18 (`main.tex` L416–418), a labeling satisfies `x ⊏ y → u(x) < u(y)`, without requiring bijectivity or injectivity. Because finite Scott continuity characterizes `Monotone u` (`continuous_scott_iff_monotone_poset`), any constant map is Scott-continuous without strictly preserving `x < y`.
   - *Counterexample*: `exists_continuous_scott_not_isPosetLabeling_fin2` (`FinitePosetScott.lean`) exhibits the constant zero map on `Fin 2`.
   - *Formalized repair*: `isPosetLabeling_iff_continuous_scott_and_ne_of_lt` (`FinitePosetScott.lean`) adds separation on strict comparisons (`x < y → u x ≠ u y`), and `isBijectiveLabeling_iff_bijective_and_continuous_scott` proves the full equivalence for bijective labelings.

4. **Nonexistence claim for Richter–Peleg utility on `ℚ × {0, 1}` in Example 29 (`main.tex` L664–699)**
   - *Source statement*: The lexicographic total order on `ℚ × {0, 1}` is claimed to have no Richter–Peleg utility function because it has infinitely many jumps `((q, 0), (q, 1))`, citing Bridges and Mehta.
   - *Discrepancy*: Because `ℚ ×ₗ Bool` is countable, summing `2⁻ⁿ` over an enumeration `ℕ → ℚ ×ₗ Bool` yields a strictly monotone real-valued Richter–Peleg utility function (and hence a singleton total Richter–Peleg multi-utility representation). An uncountable set of jumps is required for the obstruction.
   - *Counterexample*: `exists_isRichterPelegUtility_lex_rat_bool` (`LexicographicAndSchmeidler.lean`).
   - *Formalized repair*: Replacing `ℚ` by `ℝ` gives `ℝ ×ₗ Bool`, for which `exists_partialRichterPeleg_not_richterPelegMultiUtility_lex_real_bool` (`LexicographicAndSchmeidler.lean`) proves that `lexRealBoolFamily` is a continuous partial Richter–Peleg multi-utility representation while no total Richter–Peleg multi-utility representation exists (`Order.not_exists_isRichterPelegMultiUtility_lex_real_bool` in `PaperLib/Order/Extension/SchmeidlerCompleteness.lean`).

5. **Missing clopen-domain and nontriviality hypotheses in Proposition 34 (`main.tex` L932–947) and Lemma 48 (`main.tex` L1578–1590)**
   - *Source statement*: Lemma 48 (Appendix) claims that a preorder without isolated points admitting a finite continuous partial multi-utility representation `U = {u₁, ..., uₙ}` has closed contours `d(x)` and `i(x)`. Proposition 34 deduces totality on any connected topological space without isolated points admitting a finite continuous partial Richter–Peleg multi-utility representation.
   - *Discrepancy*: Two hypotheses are omitted:
     1. In Lemma 48 and Proposition 34, the representation's domains `uᵢ.Dom` need not be closed or open. If `uᵢ.Dom` is not clopen, a convergent net in `d(x)` (or `l(x)`/`r(x)`) can fail to intersect `uᵢ.Dom` at its limit, or fail to make `d(x)` closed and `l(x)` open.
     2. Even when all domains are clopen (`Set.univ`), Schmeidler's Lemma (Lemma 33, `main.tex` L927–929) requires a nontrivial preorder (`StrictPart R` nonempty); a symmetric preorder on connected `ℝ` is vacuously represented by continuous Richter–Peleg functions yet is not total.
   - *Counterexamples*: `not_forall_isClosed_contour_of_finite_continuous_partialMultiUtility` (`LexicographicAndSchmeidler.lean`, on `twoRayRel` over `ℝ`) satisfies `IsPreorder`, no isolated points, nonempty strict part, connected `ℝ`, and a 2-element continuous partial Richter–Peleg representation, yet `downContourSet twoRayRel 1` is not closed and `twoRayRel` is not total. `not_stdTotal_of_connected_symmetric_preorder_real` (`LexicographicAndSchmeidler.lean`, on `wTentRel` over `ℝ`) satisfies all assumptions including clopen domains `Set.univ`, yet fails totality because `StrictPart wTentRel` is empty.
   - *Formalized repairs*: `isRegularPreorder_of_clopen_continuous_partialMultiUtility`, `isOpen_strictContour_of_clopen_continuous_partialRichterPeleg`, and `stdTotal_of_connected_clopen_partialRichterPeleg` (`LexicographicAndSchmeidler.lean`) establish Lemma 48, open strict contours, and Proposition 34 under the hypotheses `∀ u ∈ U, IsClopen u.Dom` and `∃ a b, StrictPart R a b`.

6. **Discontinuity of unshifted `u₃` (and `u₄`) in Example 36 (`main.tex` L1086–1098)**
   - *Source statement*: On `ℝ × {0, 1}` with coupled neighborhoods at `(0, i)` containing `(1, 1 + ε) × {1 - i}`, `u₃` is defined as `u₃(x, i) = x` on `(-∞, 0] × {0} ∪ (1, +∞) × {1}` (and symmetrically `u₄`).
   - *Discrepancy*: The sequence `(1 + 1/(n+1), 1)` converges to `(0, 0)` in this topology, while `u₃(1 + 1/(n+1), 1) = 1 + 1/(n+1) → 1 ≠ 0 = u₃(0, 0)`, so `u₃` (and symmetrically `u₄`) is discontinuous at `(0, 0)` (resp. `(0, 1)`).
   - *Counterexample*: `not_isContinuousPFun_exCounterU3Raw` (`TwoLineCounterexample.lean`).
   - *Formalized repair*: Subtracting `1` on the upper branch `(1, +∞) × {!i}` (`exCounterU3`, `exCounterU4`) restores continuity while preserving all weak and strict comparisons (`isContinuousPartialRichterPelegRep_exCounter`, `TwoLineCounterexample.lean`).

7. **Uncovered odd-integer shifts in the 2-periodic family of Example 38 (`main.tex` L1269–1285, Figure 8 L1380)**
   - *Source statement*: For the unit-threshold semiorder `x ≾ y ↔ x ≤ y + 1` on `ℝ`, the family `{u_r}_{r ∈ [0, 2)}` defined by `u_r(x) = 4n` on `[4n + r, 4n + r + 1)` and `u_r(x) = 4n + 2` on `[4n + r + 2, 4n + r + 3)` (undefined elsewhere) is claimed to be a partial Richter–Peleg multi-utility representation. (In addition, Figure 8 at `main.tex` L1380 prints the label `0` instead of `-2` over `[-1, 0)` in the `u₁(x)` plot, whereas the `n = -1` case of the text formula at `main.tex` L1279 evaluates to `4(-1) + 2 = -2`, matching `rawRealSemiPFun_spec`.)
   - *Discrepancy*: Every `u_r` is defined only on intervals of length `1` spaced by gaps of length `1`, so no `u_r` is simultaneously defined at `x` and `x + (2m + 1)` for any `x ∈ ℝ`, `m ∈ ℤ`. Thus pairs such as `(1, 0)` (where `1 ≾ 0`) and `(0, 3)` (where `0 ≺ 3`) have no witnessing `u_r` defined at both points.
   - *Counterexample*: `not_both_mem_dom_rawRealSemiPFun_add_odd` and `not_isPartialMultiUtilityRep_rawRealSemiPFun` (`SemiorderPartialRep.lean`).
   - *Formalized repair*: `realUnitRepFamily` (`SemiorderPartialRep.lean`), consisting of constant `0` utilities on closed unit intervals `[a, a + 1]` together with two-point `{0, 1}` step utilities across strict-gap pairs `{p, q}` (`p + 1 < q`), is proved to be a partial Richter–Peleg multi-utility representation (`isPartialRichterPelegRep_realUnitSemiorder`).

## Source & Attribution

- **Title**: *Partial representations of orderings*
- **Author(s)**: Gianni Bosi, Asier Estevan, Magali Zuanon
- **Copyright**: Copyright © 2024 Gianni Bosi, Asier Estevan, Magali Zuanon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13383 (`arXiv:2401.13383`); DOI: https://doi.org/10.1142/S0218488518500228; arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, construction, lemma, proposition, remark, example, and proof in `main.tex` (Sections 2–4 and the Appendix, up to `\end{document}`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external theorem assumptions. Seven statement discrepancies found during formalization—along with compiling counterexamples and amended statements—are documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2401_13383.lean`](Papers/arxiv_2401_13383/) | Top-level export module for `Papers.arxiv_2401_13383` |
| [`Defs.lean`](Papers/arxiv_2401_13383/Defs.lean) | Binary relation operations, contours, width, partial-function calculus (`PFun`), partial / continuous / semicontinuous / Richter–Peleg multi-utility, finite poset labelings & random structures, and partial (RP) Scott–Suppes representations |
| [`FinitePosetRandom.lean`](Papers/arxiv_2401_13383/FinitePosetRandom.lean) | Subset Richter–Peleg perturbation (`partialRichterPelegFamily`, including continuous and semicontinuous variants), random-structure / linear-extension equivalence, `Order.IsBijectiveRichterPelegMultiUtility` bridge, and 4-element poset example (`ExamplePoset4`) |
| [`FinitePosetScott.lean`](Papers/arxiv_2401_13383/FinitePosetScott.lean) | Finite Scott-topology continuity characterizations, cardinality comparison and `ExamplePoset3`, and connected coarser topologies on `ExamplePoset4` |
| [`LexicographicAndSchmeidler.lean`](Papers/arxiv_2401_13383/LexicographicAndSchmeidler.lean) | Lexicographic jump examples (`ℚ ×ₗ Bool`, `ℝ ×ₗ Bool`), Schmeidler completeness, connected-totality repairs, and the isolated-point remark (`remarkExampleTop`) |
| [`TwoLineCounterexample.lean`](Papers/arxiv_2401_13383/TwoLineCounterexample.lean) | Two-line topological preorder counterexample (`exCounterRel`, `exCounterTop`), width 2, second countability, contour failures, unshifted `u₃` discontinuity, and nonexistence of continuous total representations |
| [`SemiorderPartialRep.lean`](Papers/arxiv_2401_13383/SemiorderPartialRep.lean) | Integer and real unit-threshold semiorders (`intUnitSemiorder`, `realUnitSemiorder`) and partial Richter–Peleg representations |
| [`SemiorderScottSuppes.lean`](Papers/arxiv_2401_13383/SemiorderScottSuppes.lean) | Non-regular `{1/n} ∪ {0}` separation (`eseqRel`), infinite cardinality of partial RPSS representations of non-regular semiorders, and `ℝ \ (0, 1/2]` (`escRel`) |
| [`PaperLib/Order/Interval/Semiorder.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Interval/Semiorder.lean) | Reusable interval-order, semiorder, isolated-point, threshold-relation, sequential-regularity, and Scott–Suppes API |
| [`PaperLib/Order/UpperLower/FiniteScottTopology.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/UpperLower/FiniteScottTopology.lean) | Coincidence of `Topology.scott` and `Topology.upperSet` on finite preorders and monotonicity equivalence |
| [`PaperLib/Order/Extension/SchmeidlerCompleteness.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Extension/SchmeidlerCompleteness.lean) | Schmeidler's 1971 completeness theorem (with sharpness witnesses) and the `ℝ ×ₗ Bool` Richter–Peleg obstruction |
