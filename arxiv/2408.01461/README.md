# Characterizations of $\mathbb{N}$-Compactness and Realcompactness via Ultrafilters in the Absence of the Axiom of Choice

- **Authors**: AliReza Olfati and Eliza Wajch
- **Source**: `arXiv:2408.01461v1` (`math.GN`, August 2024), `main.tex`
- **Axioms**: Proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope and Mathematical Content

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of Sections 1–6 of Olfati and Wajch (`arXiv:2408.01461v1`), analyzing $\mathbb{N}$-compactness and realcompactness in $\mathbf{ZF}$ and $\mathbf{ZF + CMC}$ (Countable Multiple Choice) without using the Boolean Prime Ideal Theorem ($\mathbf{BPI}$) or the full Axiom of Choice:

- **Choice-free Herrlich–Chew theorem (Section 3, Theorem 3.2 / Theorem 1.7(i))**: Proves in $\mathbf{ZF}$ that a zero-dimensional $T_1$ space $\mathbf{X}$ is $\mathbb{N}$-compact if and only if every clopen ultrafilter with the countable intersection property in $\mathbf{X}$ is fixed, bypassing Banaschewski's zero-dimensional compactification (whose compactness is equivalent to $\mathbf{BPI}$, Proposition 3.1) via the Hewitt $\mathbb{N}(\infty)$-compact extension $v_{\mathbb{N}(\infty)}\mathbf{X}$.
- **$c_\delta$-ultrafilter characterization (Section 4, Lemma 4.1 & Theorem 4.2 / Theorem 1.7(iv))**: Proves in $\mathbf{ZF}$ that every $\mathbb{N}$-compact space has every $c_\delta$-ultrafilter with c.i.p. fixed, and proves the converse in $\mathbf{ZF + CMC}$ via idempotence $\mathcal{A}_{\delta\delta} = \mathcal{A}_\delta$ under $\mathbf{CMC}$.
- **Modifications of Hewitt's theorem (Section 5, Lemmas 5.1–5.2, Theorem 5.3 / Theorem 1.7(ii), Corollary 5.4 / Theorem 1.7(iii))**: Proves in $\mathbf{ZF}$ that a Tychonoff space is realcompact if and only if every $z$-ultrafilter with the *weak* countable intersection property is fixed (constructed inside $v_{\mathbb{R}(\infty)}\mathbf{X}$ without choice), and deduces Hewitt's classical c.i.p. characterization unconditionally in $\mathbf{ZF}$ for metrizable spaces and in $\mathbf{ZF + CMC}$ for arbitrary Tychonoff spaces.
- **Applications and finer topologies (Section 6, Theorems 6.1–6.22)**: Proves in $\mathbf{ZF}$ and $\mathbf{ZF + CMC}$ results on Lindelöf spaces, strongly zero-dimensional realcompact spaces, countable unions of $z$-, $c_\delta$-, and $\mathbf{2}$-embedded subspaces, unions with compact subspaces, characterizations of hereditary realcompactness and hereditary $\mathbb{N}$-compactness, $z$-perfect and $c_\delta$-perfect mappings, Baire and $c_\delta$-topologies, singleton $G_\delta$/zero-set criteria, and the countable clopen base, strong zero-dimensionality, and $\mathbb{N}$-compactness of zero-dimensional $F_\sigma$-subspaces of $\mathbb{R}$.

*(Section 7 lists eight open independence problems, which are remarks/questions rather than theorems.)*

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_01461/SetFamilies.lean` | Sections 1–2 (Defs 2.1–2.4) | `deltaFamily`, `clopenSets`, `cDeltaSets`, `IsFunctionallyAccessible`, `HasWeakCountableIntersectionProperty`, `IsECompletelyRegular`, `IsECompact`, `IsNCompactSpace`, `IsStronglyZeroDimensionalSpace` |
| `Papers/arxiv_2408_01461/WeakChoice.lean` | Section 1 (Defs 1.1–1.5) | `BooleanPrimeIdealTheorem`, `TychonoffHausdorffProductPrinciple`, `CantorCubeCompactnessPrinciple`, `CountableMultipleChoice`, `DeltaDeltaPrinciple` |
| `Papers/arxiv_2408_01461/Extensions.lean` | Section 2 (Defs 2.5–2.17) | `SpaceExtension`, `SpaceExtension.IsHewittECompactExtension`, `hewittECompactExtension`, `isECompact_tfae`, `isECompact_iff_isClosedMap_evalMap`, `IsECompact.iInter`, `IsECompact.preimage`, `isNCompactSpace_iff_forall_notMem_range_exists_eq_infty`, `isRealcompactSpace_iff_forall_notMem_range_exists_eq_infty` |
| `Papers/arxiv_2408_01461/HerrlichChew.lean` | Section 3 (Prop 3.1, Thm 3.2, Thm 1.7(i)) | `booleanPrimeIdealTheorem_iff_infinite_pi_onePoint_nat_compact`, `booleanPrimeIdealTheorem_iff_hewittECompactExtension_onePoint_nat_compact`, `isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_clopenSets` |
| `Papers/arxiv_2408_01461/CDeltaUltrafilters.lean` | Section 4 (Lemma 4.1, Thm 4.2, Thm 1.7(iv)) | `CountableMultipleChoice.deltaFamily_deltaFamily_eq`, `IsNCompactSpace.hasNoFreeCIPSetUltrafilter_cDeltaSets`, `CountableMultipleChoice.isNCompactSpace_of_hasNoFreeCIPSetUltrafilter_cDeltaSets` |
| `Papers/arxiv_2408_01461/HewittTheorem.lean` | Section 5 (Lemmas 5.1–5.2, Thm 5.3, Cor 5.4, Thm 1.7(ii)–(iii)) | `CountableMultipleChoice.isFunctionallyAccessible_of_countable_subset_zeroSets`, `closure_emb_image_inter_zeroSets`, `isRealcompactSpace_iff_hasNoFreeWeakCIPZUltrafilter`, `isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets_of_pseudoMetricSpace`, `CountableMultipleChoice.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets` |
| `Papers/arxiv_2408_01461/Applications.lean` | Section 6 (Thm 6.1–Thm 6.10) | `isNCompactSpace_of_zeroDimensionalSpace_lindelofSpace_t1`, `CountableMultipleChoice.isRealcompactSpace_of_t35Space_lindelofSpace`, `CountableMultipleChoice.isNCompactSpace_of_isStronglyZeroDimensionalSpace_isRealcompactSpace`, `IsZEmbedded`, `CountableMultipleChoice.isRealcompactSpace_of_countable_union_isZEmbedded`, `IsTwoEmbedded`, `IsCDeltaEmbedded`, `CountableMultipleChoice.isNCompactSpace_of_countable_union_isCDeltaEmbedded`, `isRealcompactSpace_of_union_isCompact`, `isNCompactSpace_of_union_isCompact` |
| `Papers/arxiv_2408_01461/HereditaryCompactness.lean` | Section 6 (Def 6.11–Cor 6.13) | `IsHereditarilyRealcompactSpace`, `IsHereditarilyNCompactSpace`, `isHereditarilyRealcompactSpace_tfae`, `isHereditarilyNCompactSpace_tfae`, `isHereditarilyRealcompactSpace_iff_forall_le`, `isHereditarilyNCompactSpace_iff_forall_le` |
| `Papers/arxiv_2408_01461/BaireTopologies.lean` | Section 6 (Def 6.15–Thm 6.22) | `IsZPerfect`, `IsCDeltaPerfect`, `baireTopology`, `cDeltaTopology`, `mem_cDeltaSets_iff_exists_continuous_onePoint_nat`, `continuousExtension_maps_remainder_of_isZPerfect`, `continuousExtension_maps_remainder_of_isCDeltaPerfect`, `isRealcompactSpace_of_le_baireTopology`, `isNCompactSpace_of_le_cDeltaTopology`, `isHereditarilyRealcompactSpace_of_singleton_mem_zeroSets`, `isHereditarilyNCompactSpace_of_singleton_mem_cDeltaSets`, `CountableMultipleChoice.isHereditarilyRealcompactSpace_of_singleton_gDelta`, `CountableMultipleChoice.isHereditarilyNCompactSpace_of_singleton_gDelta`, `zeroDimensional_fSigma_real_properties` |
| `Papers/arxiv_2408_01461/Umbrella.lean` | Root export & formalization note witness | `main_theorem_s1_t7`, `not_isECompact_iInter_of_nonT2` |

## Formalization Notes

The notes below record discrepancies noted while formalizing AliReza Olfati and Eliza Wajch, *"Characterizations of $\mathbb{N}$-compactness and realcompactness via ultrafilters in the absence of the axiom of choice"* (`arXiv:2408.01461v1`), in Lean 4 (`Papers/arxiv_2408_01461/`).

### 1. Ambient Hausdorff Hypothesis in Proposition 2.14

- **Source location**: `main.tex`, Section 2, Proposition 2.14 (line 284).
- **Statement in source**: *"Let $\mathbf{E}$ be a Hausdorff space and let $\mathbf{X}$ be a topological space. If $\{A_j : j \in J\}$ is a non-empty family of $\mathbf{E}$-compact subspaces of $\mathbf{X}$, then $\bigcap_{j \in J} A_j$ is $\mathbf{E}$-compact."*
- **Note**: As stated without any separation hypothesis on the ambient space $\mathbf{X}$, the conclusion does not hold. In the standard product-diagonal proof (embedding $\bigcap_{j \in J} A_j$ as the diagonal in $\prod_{j \in J} A_j$), closedness of the diagonal requires $\mathbf{X}$ to be Hausdorff ($T_2$).
- **Counterexample (`not_isECompact_iInter_of_nonT2` in `Papers/arxiv_2408_01461/Umbrella.lean`)**: Let $\mathbf{E} = \mathbb{R}$ and let $\mathbf{X} = \omega_1 \oplus \mathrm{Bool}$ be the one-point compactification of the first uncountable ordinal $\omega_1$ with a doubled point at infinity ($\infty_{\mathrm{false}}, \infty_{\mathrm{true}}$). Then $\mathbf{X}$ is $T_1$ and locally compact Hausdorff (though not $T_2$), and the two subspaces $A_{\mathrm{false}} = \omega_1 \cup \{\infty_{\mathrm{false}}\}$ and $A_{\mathrm{true}} = \omega_1 \cup \{\infty_{\mathrm{true}}\}$ are each homeomorphic to the compact Hausdorff space $\omega_1 + 1$, hence realcompact ($\mathbb{R}$-compact). However, their intersection $A_{\mathrm{false}} \cap A_{\mathrm{true}} = \omega_1$ is not realcompact (`TopologicalSpace.not_isRealcompactSpace_firstUncountableOrdinal`).
- **Amended formalization (`IsECompact.iInter` in `Papers/arxiv_2408_01461/Extensions.lean`)**: Assuming `[T2Space X]` on the ambient space $\mathbf{X}$ (in addition to `[T2Space E]` and `[Nonempty E]`), $\bigcap_{j \in J} A_j$ is $\mathbf{E}$-compact for every nonempty family $\{A_j : j \in J\}$ of $\mathbf{E}$-compact subspaces of $\mathbf{X}$.

### 2. Minor Typographical Slips in Proofs (Statements Unaffected)

1. **Proof of Proposition 3.1 (line 371)**: The text writes *"take $\mathbf{X} = \mathbb{N}(\infty)$"* where $\mathbf{X} = \mathbb{N}(\infty)^J$ is intended (for any index set $J$, $\mathbb{N}(\infty)^J$ is $\mathbb{N}$-compact and zero-dimensional $T_1$, so $v_{\mathbb{N}(\infty)}(\mathbb{N}(\infty)^J) \approx \mathbb{N}(\infty)^J$). The statement and proof of `booleanPrimeIdealTheorem_iff_hewittECompactExtension_onePoint_nat_compact` in `Papers/arxiv_2408_01461/HerrlichChew.lean` formalize the intended argument.
2. **Proof of Theorem 6.22 (line 762)**: The text writes *"Let $Y = \mathbb{R} \setminus Y$"* where $Y = \mathbb{R} \setminus X$ is intended. The statement and proof of `zeroDimensional_fSigma_real_properties` in `Papers/arxiv_2408_01461/BaireTopologies.lean` use $Y = \mathbb{R} \setminus X$.

## Source & Attribution

- **Original work**: AliReza Olfati and Eliza Wajch, *"Characterizations of $\mathbb{N}$-compactness and realcompactness via ultrafilters in the absence of the axiom of choice"*, `arXiv:2408.01461v1` (<https://arxiv.org/abs/2408.01461>).
- **Copyright & License**: Copyright (c) 2024 AliReza Olfati and Eliza Wajch, licensed under Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>, legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (see Section 5 of the legal code).
- **Modifications**: Mathematical definitions, theorem statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
