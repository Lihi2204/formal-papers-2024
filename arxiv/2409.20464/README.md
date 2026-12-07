# Formalization of *Finite combinatorics implicit in the basic definitions of topology*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Finite combinatorics implicit in the basic definitions of topology*
- **Author(s)**: Misha Gavrilovich
- **Copyright**: Copyright © 2024 Misha Gavrilovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.20464 (`arXiv:2409.20464v1`, dated 2024-09-30); arXiv math.CT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of all proved theorems, propositions, lemmas, and corollaries in `YetAnotherNotAgain.tex` (`arXiv:2409.20464v1`, compiled lines 1–9811; `YetAnotherNotAgainAux.tex` is an uncompiled auxiliary file). Every declaration lives inside `namespace Papers.arxiv_2409_20464` across the standalone leaf modules under `Papers/arxiv_2409_20464/`.

- **Axioms**: Every theorem is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or conjecture axioms.
- **Open conjectures and problems**: Sections 3.2.5–3.2.6, 4.3.2, 5 (Conjecture 5.2), 7, and Appendix 8.2 of the paper state open conjectures and research problems rather than proved results; they are not claimed as theorems here.
- **Formalization notes**: See `## Formalization Notes` below.

## Module Map

| Module | Paper Sections | Core Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2409_20464/Defs.lean` | §1.1, §2.2, §6, §8.3.2 | `TopCat` lifting characterizations, Quillen orthogonals (`llpOf`/`rlpOf`) and Galois identities, finite specialization-preorder spaces (`Disc2`, `Indisc2`, `Indisc3`, `Sierp`, `Lambda3`, `Vee3`, `M5`, `Compact4`), canonical finite morphisms, `m5ToLambda3Prop`, `contractibleGenProp`, surjectivity / injectivity / $T_0$ lifting characterizations. |
| `Papers/arxiv_2409_20464/Connectedness.lean` | §1.1.3, §2.1, §2.3 | Quotient and surjective-inducing characterizations (`DefQuo`, `DefCoQuo`), connectedness (`DefCon`), total disconnectedness (`propDefDisCon`, including empty-space counterexample and sharp nonempty-`Q` / nonempty-`X` characterizations), and all 5 parts of `propConnDisconn` (including Cantor-space retraction for compact metrizable totally disconnected spaces and `(P^l, P^{lr})` factorization). |
| `Papers/arxiv_2409_20464/ConnectedComponents.lean` | §2.4 | Quotient-map lifting (`PropQuotientl`), $T_1$ spaces and closed equivalence classes (`propTone` & Corollary), connected-fibre lifting (`ConnTOfibresl`), equivalence of the 3-morphism class $P_1$ and 1-morphism class $P_2$, `lem:totDisc`, and Bourbaki's connected-components factorization (`prop9`) with uniqueness up to homeomorphism. |
| `Papers/arxiv_2409_20464/Compactness.lean` | §4, §8.3.1 | Dense-embedding lifting characterizations, disjoint-closures criterion via $\Lambda$, direct proof of the Smirnov–Vulikh–Taimanov theorem (`thm:Engel`), Bourbaki filter/ultrafilter adjunction space `FilterSpace`, `coro:KtoOlr` (4-morphism and single-morphism `Compact4 → Sierp`), proper maps and compactness via ultrafilters (`propo_Theorem1d`), finite closed maps of cardinality $< 5$ (`coro:proper`), and single "complicated enough" finite closed map (`coro:KtoOlrSimplifiedFurther`). |
| `Papers/arxiv_2409_20464/NormalityFibrations.lean` | §3.1, §3.2.2–3.2.4 | Normality and Urysohn closure refinement via $M \to \Lambda$ (`thmOne`, `T4Ov`/`T4Odv`/`T4Oddv`), closed-embedding characterization in completely normal $T_1$ and metrizable spaces (`lem:rttMtoL`), finite-codomain clopen pullback lemma, and trivial Serre fibrations (`IsTrivialSerreFibration`, `TauCeti.TopCat.serreFibrations`). |
| `Papers/arxiv_2409_20464/TietzeContractibility.lean` | §3.3, §8.1 | Dyadic subdivision spaces `SubdivSpace n`, bonding maps as iterated pullbacks of $M \to \Lambda$, inverse limit `LambdaOmega`, retraction $[-1,1] \to \Lambda_\omega \to [-1,1]$, Urysohn/Tietze lifting theorem for $[-1,1]$ (`thm:Thm2`, `thm:Thm2:diagrams`), and extension to $\mathbb{R}$ via $(-1,1)$ (`cor:Thm2`). |
| `Papers/arxiv_2409_20464/ANRCofibrations.lean` | §3.2.4 | Closed Hurewicz cofibrations between metrizable ANRs (via Borsuk's closed gluing theorem, tube lemma, and Urysohn's lemma), `coro:ANR-C`, Strøm's lifting theorem for closed Hurewicz cofibrations against trivial Hurewicz fibrations (via open-box lifting and NDR pairs), and the $\mathrm{Top}_{\mathrm{ANR}}$ lifting corollary. |
| `Papers/arxiv_2409_20464/ContractibilityANR.lean` | §3.4 | Closed embedding of separable completely metrizable spaces into $\mathbb{R}^\mathbb{N}$, equivalence of separable-metrizable and metrizable ANR/AR/AE predicates, contractibility of weakly contractible metrizable ANRs (via paracompact nerve homotopy domination and Whitehead's theorem), and Theorem `coro:contrCW` (retract characterization and 6-way TFAE). |
| `Papers/arxiv_2409_20464/BrouwerFixedPoint.lean` | §5 | Brouwer fixed point theorem for the Hilbert cube $[0,1]^\mathbb{N}$ (from finite-dimensional closed-ball Brouwer fixed point and sequential compactness), inheritance by retracts, and Theorem 5.1 (`thm:BrowerFP`). |

## Claim-to-Declaration Correspondence

| Paper Claim (`YetAnotherNotAgain.tex`) | Lean Declaration (`Papers.arxiv_2409_20464.*`) |
|:--- |:--- |
| §1.1.2 `DefInjR`, §2.2.1 remarks | `hasLiftingProperty_emptyToPt_iff_surjective`, `hasLiftingProperty_disc2ToPt_iff_injective`, `hasLiftingProperty_self_iff_isIso`, `le_rlpOf_llpOf`, `le_llpOf_rlpOf`, `llpOf_rlpOf_llpOf_eq`, `rlpOf_llpOf_rlpOf_eq` |
| §1.1.3 `DefQuo`, `DefCoQuo` | `mem_rlp_llp_disc2ToPt_iff_isQuotientMap`, `mem_rlp_rlp_disc2ToPt_iff_surjective_and_isInducing` |
| §2.1.1 Prop. `DefCon` | `preconnectedSpace_iff_no_surjective_disc2`, `preconnectedSpace_iff_hasLiftingProperty_disc2ToPt`, `connectedSpace_iff_hasLiftingProperty_disc2ToPt` |
| §2.1.2 Prop. `propDefDisCon` | `totallyDisconnectedSpace_iff_forall_connected_lifts`, `propDefDisCon_counterexample_empty`, `totallyDisconnectedSpace_iff_forall_nonempty_connected_lifts` |
| §2.3 (§2.3.1) Prop. `propConnDisconn` (1)–(5) | `propConnDisconn_one`, `propConnDisconn_two`, `propConnDisconn_two_of_preconnected`, `propConnDisconn_two_of_quotient_connected_fibres`, `propConnDisconn_two_iff_injective_pi0`, `propConnDisconn_three`, `propConnDisconn_three_properties`, `propConnDisconn_four`, `propConnDisconn_four_counterexample_empty`, `propConnDisconn_five` |
| §2.4 Prop. `PropQuotientl` (1)–(3) | `hasLiftingProperty_ptToIndisc2_iff_surjective`, `hasLiftingProperty_sierpToIndisc2_iff_isOpen_preimage`, `mem_llp_quotientGenProp_iff_isQuotientMap` |
| §2.4 Prop. `propTone` & Corollary | `hasLiftingProperty_sierpToPt_iff_t1Space`, `t1Space_quotient_iff_closed_classes` |
| §2.4 Prop. `ConnTOfibresl` | `hasLiftingProperty_lambda3ToSierp_iff_connected_fibres` |
| §2.4 Prop. `prop9` & Lemma `lem:totDisc` | `llp_prop9ClassP1_eq_llp_prop9ClassP2`, `totallyDisconnectedSpace_iff_mem_rlp_llp_prop9ClassP1`, `totallyDisconnectedSpace_iff_mem_rlp_llp_prop9ClassP2`, `exists_prop9_factorization`, `prop9_factorization_unique_homeomorph` |
| §3.2.2 Thm. `thmOne`, Urysohn Thm. | `normalSpace_iff_hasLiftingProperty_m5ToLambda3`, `normalSpace_iff_closure_refinement`, `hasLiftingProperty_m5ToLambda3_iff_closure_refinement` |
| §3.2.3 Lemma `lem:rttMtoL` | `hasLiftingProperty_m5ToLambda3_iff_isClosedEmbedding`, `hasLiftingProperty_lambda3ToPt_of_isClosedEmbedding`, `hasLiftingProperty_m5ToLambda3_iff_isClosedEmbedding_of_metrizable` |
| §3.2.3–3.2.4 Trivial Serre Fibration Cor. | `isTrivialSerreFibration_m5ToLambda3`, `isTrivialSerreFibration_lambda3ToPt`, `isTrivialSerreFibration_of_mem_rlp_llp_contractibleGenProp`, `mem_serreFibrations_of_mem_rlp_llp_contractibleGenProp` |
| §3.2.4 Cor. `coro:ANR-C` & `Top_ANR` Cor. | `isClosedHurewiczCofibration_of_anr`, `coro_ANR_C`, `hasLiftingProperty_of_isClosedHurewiczCofibration_of_isTrivialHurewiczFibration`, `isTrivialSerreFibration_of_mem_lr_ANR`, `mem_lr_ANR_of_isTrivialHurewiczFibration`, `isClosedHurewiczCofibration_diskBoundaryInclusion_one`, `isTrivialHurewiczFibration_fst_unitInterval` |
| §3.3 Thm. `thm:Thm2`, Cor. `cor:Thm2`, §8.1 `thm:Thm2:diagrams` | `Icc_neg_one_one_mem_rlp_llp_contractibleGenProp`, `Icc_neg_one_one_mem_rlp_llp`, `thm_Thm2_diagrams`, `real_mem_rlp_llp_contractibleGenProp`, `real_mem_rlp_llp` |
| §3.4 Thm. `coro:contrCW` | `coro_contrCW_retract`, `coro_contrCW_tfae`, `isAbsoluteNeighborhoodRetractForSeparableMetrizable_unitInterval` |
| §4.1 Prop. `thm:Engel` & Cor. `coro:KtoOlr` | `smirnov_vulikh_taimanov`, `thm_engel`, `llp_compactGenProp_eq_llp_compactGenSingleProp`, `compactSpace_iff_mem_rlp_llp_compactGenProp`, `compactSpace_iff_mem_rlp_llp_compactGenSingleProp` |
| §4.2 Prop. `propo_Theorem1d` | `mem_rlp_ultrafilterInclusions_iff_isProperMap`, `compactSpace_iff_mem_rlp_ultrafilterInclusions` |
| §4.3 Cor. `coro:proper` & `coro:KtoOlrSimplifiedFurther` | `hasLiftingProperty_openPtToSierp_iff_isClosedMap`, `rlp_llp_finiteClosedLt5Prop_le_isProperMap`, `compactSpace_iff_mem_rlp_llp_finiteClosedLt5Prop`, `compactSpace_iff_mem_rlp_llp_singleton_of_complicated` |
| §5 Thm. 5.1 (`thm:BrowerFP`) | `brouwerFixedPoint_hilbertCube`, `thm_brouwer_fixed_point`, `thm_brouwer_fixed_point_hom`, `thm_brouwer_fixed_point_Icc_witness` |
| §6, §8.3.1–8.3.2 | `isClosed_iff_specialization_of_finite`, `continuous_iff_specialization_of_finite`, `hasLiftingProperty_indisc2ToPt_iff_t0Space`, `hasLiftingProperty_closedPtToSierp_left_iff_denseRange` |

## Formalization Notes

- **Nonemptiness hypothesis `[Nonempty Q]` in `propDefDisCon` (§2.1.2, `YetAnotherNotAgain.tex:2622-2640`) and `propConnDisconn` (4) (§2.3.1, `YetAnotherNotAgain.tex:2834-2837`)**: When the empty topological space $\emptyset$ is included in $\mathrm{Top}$, $Q = \emptyset$ (`PEmpty`) is a counterexample to the forward implication in both unguarded statements, proved under standard Lean axioms in `propDefDisCon_counterexample_empty` and `propConnDisconn_four_counterexample_empty`:
  - In `propDefDisCon` (`YetAnotherNotAgain.tex:2622-2640`), $Q = \emptyset$ is vacuously totally disconnected, and $X = \emptyset$ satisfies $(\emptyset \to \{\bullet\}) \mathbin{\rightthreetimes} (\{a, b\} \to \{\bullet\})$ (any map $\emptyset \to \{a, b\}$ lifts along $\{\bullet\} \to \{a, b\}$ by choosing a point of $\{a, b\}$), yet $(\emptyset \to \{\bullet\})$ does not lift on the left against $(\emptyset \to \{\bullet\})$ since there is no map $\{\bullet\} \to \emptyset$. Adding `[Nonempty Q]` (`totallyDisconnectedSpace_iff_forall_connected_lifts`) gives the sharp repair for arbitrary spaces $X$; alternatively, restricting $X$ to nonempty connected spaces (`totallyDisconnectedSpace_iff_forall_nonempty_connected_lifts`) yields an unconditional equivalence valid for all spaces $Q$ including $Q = \emptyset$.
  - In `propConnDisconn` (4) (`YetAnotherNotAgain.tex:2834-2837`), $Q = \emptyset$ is metrizable, compact, Hausdorff, and totally disconnected, yet $(\emptyset \to \{\bullet\}) \notin (\{a, b\} \to \{\bullet\})^{lr}$ because it fails to lift on the right against $(\emptyset \to \{\bullet\}) \in (\{a, b\} \to \{\bullet\})^l$ (equivalently, $\emptyset$ cannot be a retract of any nonempty Cantor cube $2^\kappa$). Adding `[Nonempty Q]` (`propConnDisconn_four`) resolves this empty-space edge case cleanly while leaving all nonempty spaces unaffected.
- **`PreconnectedSpace` vs. `ConnectedSpace` convention (`DefCon`, §2.1.1, `YetAnotherNotAgain.tex:2559-2583`, and `propConnDisconn` (1), §2.3.1, `YetAnotherNotAgain.tex:2815`)**: In Mathlib, `ConnectedSpace X` bundles `[Nonempty X]` with `PreconnectedSpace X`, whereas the lifting property $(X \to \{\bullet\}) \mathbin{\rightthreetimes} (\{a, b\} \to \{\bullet\})$ holds for $X = \emptyset$ as well. Accordingly, `preconnectedSpace_iff_no_surjective_disc2`, `preconnectedSpace_iff_hasLiftingProperty_disc2ToPt`, and `propConnDisconn_one` are stated unconditionally for `PreconnectedSpace X`, and `connectedSpace_iff_hasLiftingProperty_disc2ToPt` additionally provides the equivalence for `ConnectedSpace X` under `[Nonempty X]`.
