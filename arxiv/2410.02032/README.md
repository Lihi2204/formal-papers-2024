# On the Factor Complexity Associated with a Family of Multidimensional Continued Fraction Algorithms (`arXiv:2410.02032`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Factor Complexity Associated with a Family of Multidimensional Continued Fraction Algorithms*
- **Author(s)**: Thomas Garrity, Otto Vaughn Osterman
- **Copyright**: Copyright © 2024 Thomas Garrity, Otto Vaughn Osterman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.02032 (`arXiv:2410.02032v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `ConjE23E` (`Papers/arxiv_2410_02032/LargeComplexity.lean`) — Conjecture `conj:e-23-e` (`Final_Revision-Garrity-Osterman.tex:2149`) formalized as a `Prop` definition (`p_L(n) ≤ 3n` for `(e, 23, e)`-adic languages).
  - `ConjE13EFullMeasure` (`Papers/arxiv_2410_02032/TripE13EDynamics.lean`) — Conjecture `conj:e-13-e-full-measure` (`Final_Revision-Garrity-Osterman.tex:2290`) formalized as a `Prop` definition (full Lebesgue measure set on `△` satisfying `(I')` or `(II')`).
  - `ConjHiddenList` (`Papers/arxiv_2410_02032/TripE13EDynamics.lean`) — Conjecture `conj:hidden-list` (`Final_Revision-Garrity-Osterman.tex:2407`) formalized as a `Prop` definition (exact classification of hidden `ℝ²` TRIP maps).

## Overview & Module Structure

This Lean 4 formalization covers the definitions, propositions, lemmas, theorems, corollaries, and open-conjecture formulations in Thomas Garrity and Otto Vaughn Osterman, *On the Factor Complexity Associated with a Family of Multidimensional Continued Fraction Algorithms* (`arXiv:2410.02032`, `Final_Revision-Garrity-Osterman.tex`, 3,262 compiled lines). All declarations reside in `namespace Papers.arxiv_2410_02032` and build atop canonical `Mathlib` and `PaperLib.Combinatorics.Words.{Bifix, BlockSubstitution, InfiniteWord}` / `PaperLib.Dynamics.SymbolicDynamics.{Subshift, UniqueErgodicity}` abstractions, re-exported through [`Papers/arxiv_2410_02032.lean`](Papers/arxiv_2410_02032/).

| Module | Paper Section | Key Declarations |
|---|---|---|
| `Defs.lean` | §§2, 4 | `fareyMatrix0`/`1`, `tripMatrix`, `tripMap`, `IsFareySeq`, `gaussSeq`, `tripGaussMap`, `tripSubst`, `codingLanguage`, `tendsto_freq_of_iInter_tripCylinderTriangle_eq_singleton`, `wordLanguage_eq_codingLanguage_of_primitive` |
| `ComplexityTech.lean` | §§3, 5 | `Language`, `factorComplexity`, `wordLanguage`, `wordComplexity`, `leftExtensions`, `rightExtensions`, `biExtensions`, `multiplicity`, `factorComplexity_succ_sub_eq_left`, `factorComplexity_second_diff_eq`, `factorComplexity_succ_sub_eq_sum_multiplicity`, `factorComplexity_succ_sub_eq_bispecial_of_extendable` |
| `TriangleBasics.lean` | §6.1–6.2 | `gaussSubstEEE`, `gaussLang`, `isFareySeq_fareySeq_eee_of_linearIndependent`, `hasInfinitelyManyZeros_fareySeq_eee_of_linearIndependent`, `isPrimitiveCodingSeq_gaussSubstEEE`, `wordLanguage_eq_codingLanguage_eee_of_linearIndependent`, `gaussLang_two_words` |
| `TriangleExtensions.lean` | §6.3 | `existsUnique_ante_gaussLang`, `prop_eee_ante`, `prop_bispecial_a_b`, `biExtensions_ante_gaussLang`, `cor_extension_descendent`, `cor_possible_ext_image` |
| `TriangleAgeZeroOne.lean` | §6.4–6.5 | `bispecialAgeEEE`, `bispecialAge_exists`, `biExtensions_rep0_k`, `biExtensions_rep0_lt`, `biExtensions_rep1_lt`, `biExtensions_rep1_k1`, `eee_age_one_factors` |
| `TriangleExtendedImages.lean` | §6.6 | `prop_ext_img_left`, `prop_ext_img_list`, `lem_eee_left_ext`, `prop_eee_unique_ext_img`, `cor_eee_originate`, `prop_eee_3_right`, `prop_eee_non_unique` |
| `TrianglePairSeq.lean` | §6.7–6.8 | `seqWPlusEEE`, `seqWMinusEEE`, `eeeseqsbounding`, `seqWPlusEEE_isBispecial`, `multiplicity_seqWPlusEEE_eq_neg_seqWMinusEEE`, `exists_eq_seqWPlusEEE_or_seqWMinusEEE` |
| `TriangleComplexity.lean` | §6, §6.8 | `sum_multiplicity_bispecialFinsetBelow_mem`, `factorComplexity_gaussLang_bounds`, `factorComplexity_tripEEE_of_isFareySeq`, `factorComplexity_tripEEE_bounds`, `th_main_eee` |
| `EquivalenceClasses.lean` | §7, Appendix | `permLanguage`, `revLanguage`, `permLanguage_inv_codingLanguage_trip`, `revLanguage_codingLanguage_trip`, `TripEquiv`, `tripRep21`, `card_tripEquiv_class`, `sum_card_tripEquiv_classes`, `appendixTable21_eq_conjTwin` |
| `CassaigneTree.lean` | §8 | `cassaigneSubst`, `cassaigneLang`, `factorComplexity_cassaigneLangSeq`, `factorComplexity_cassaigneLang` |
| `SturmianTwoLetter.lean` | §8 | `DegenOp`, `DegenSeqPrimitive`, `degenLangSeq`, `degenLangSeq_uniformRecurrent`, `factorComplexity_degenLangSeq`, `exists_sturmian_of_extendable_ur` |
| `CassaigneDegenerate.lean` | §8 | `eeeEquivTriples`, `factorComplexity_eeeClass_bounds`, `cassaigneEquivTriples`, `factorComplexity_cassaigneClass_eq`, `degenerateEquivTriples`, `degenerate_eq_singleton_union_sturmian`, `factorComplexity_degenerate_eq` |
| `LargeComplexity.lean` | §8 | `th_large_complexity_sharp`, `th_large_complexity`, `ConjE23E`, `tripSubstAlt`, `th_13_vs_31` |
| `TripE13EDynamics.lean` | §9.1 | `gaussMapE13E`, `regionA_E13E`, `regionB_E13E`, `regionC_E13E`, `ConjE13EFullMeasure`, `fMap`, `piA`, `piB`, `prop_e13e_R2_B`, `prop_e13e_R2_A`, `fareySeq_eq_of_piB_eq`, `fareySeq_eq_of_piA_eq`, `IsHiddenR2TripMap`, `ConjHiddenList` |
| `TripE13EFactors.lean` | §9.2 | `gaussSubstE13E`, `gaussLangE13E`, `mem_gaussLangSeqE13E_length_two_iff`, `IsType1E13E`, `IsType2E13E`, `rightExtensions_gaussLangSeqE13E_eq_of_isRightSpecial` |
| `TripE13ESequences.lean` | §9.3 | `prop_e13e_ante`, `prop_e13e_extimg`, `seqVE13E`, `seqWE13E`, `lem_e13e_ordered`, `example_seqVW_e13e_L2572` |
| `TripE13EComplexity.lean` | §8–9 | `lem_e13e_complete`, `lem_e13e_cases`, `th_e13e_complexity`, `th_e13e_complexity_trichotomy`, `conj_e13e_of_gauss`, `conj_e13e_of_tripEquiv` |
| `TripE23E.lean` | §10 | `doubleGaussSubstE23E`, `doubleGaussLang0E23E`, `existsUnique_ante_doubleGaussLang0E23E`, `prop_e23e_bispecial_a_b`, `biExtensions_ante_doubleGaussLang0E23E` |
| `NonVacuityWitnesses.lean` | All | Unconditional non-degenerate joint-hypothesis witnesses (`witness_th_main_eee`, `witness_factorComplexity_eeeClass_bounds`, `witness_factorComplexity_cassaigneClass_eq`, `witness_factorComplexity_degenerate_eq`, `witness_th_large_complexity_and_th_13_vs_31`, `witness_prop_e13e_R2_B`, `witness_prop_e13e_R2_A`, `witness_fareySeq_eq_of_piB_eq`, `witness_fareySeq_eq_of_piA_eq`, `witness_conj_e13e_of_gauss_and_tripEquiv`, `witness_biExtensions_ante_doubleGaussLang0E23E`) |

## Formalization Notes

Several minor mathematical clarifications and typographical repairs between the preprint `arXiv:2410.02032` (`Final_Revision-Garrity-Osterman.tex`) and the sharp Lean statements are documented alongside verified counterexamples:

1. **Second Farey matrix parameter (`Final_Revision-Garrity-Osterman.tex:233, 408`)**: Sections 2.1–2.2 print $F_1(\sigma, \tau_0, \tau_1) = \sigma F_1 \tau_0$ with $\tau_0$ in place of $\tau_1$; `tripMatrix1` and `tripMatrixR2` use $\tau_1$ (`Defs.lean`), matching the substitution $S_1(\sigma, \tau_0, \tau_1)$ and the equivalence class classification.
2. **Complexity difference formulas (`Final_Revision-Garrity-Osterman.tex:753–763`, Corollary `cor:bi-complex`)**: The unconditional multiplicity sum identity requires non-emptiness (`[] ∈ L`, disproved for `∅` in `counterexample_biComplex_empty`), and the bispecial upper bound requires extendability of factors up to length `n - 1` (`counterexample_biComplex_bispecial`); `ComplexityTech.lean` proves both sharp repaired versions (`factorComplexity_succ_sub_eq_sum_multiplicity`, `factorComplexity_succ_sub_le_bispecial`, `factorComplexity_succ_sub_eq_bispecial_of_extendable`).
3. **`(e, e, e)` extension maps (`Final_Revision-Garrity-Osterman.tex:1071–1076, 1572–1574, 1610–1660, 1677–1732`)**:
   - In Proposition `prop:extension`, non-canonical empty-prefix decompositions when `v` starts with `1^{k_0} 3` (e.g., `w = [2]` from `v = [1]`) violate the extension-map formula unless `a` is chosen canonical (`counterexample_prop_extension_noncanonical` in `TriangleExtensions.lean`).
   - In Lemma `lem:eee-left-ext` (`1572–1574`), the age-1 factor `w = [1]` (when `k₁ ≥ 1`) has left extensions `{1, 2}` rather than `{0, 2}` (`counterexample_lem_eee_left_ext_rep1`; `lem_eee_left_ext` proves `{0, 2} ∨ {1, 2}`).
   - In Proposition `prop:eee-3-right` (`1610–1642`), the source extension table swaps rows `1` and `2` in the third column (`counterexample_prop_eee_3_right_row_swap`; `prop_eee_3_right` uses `threeRightDiagEEE`).
   - In Proposition `prop:eee-non-unique` (`1654–1660`), when `k₀ ≥ 1`, `G_{k₀}(v) 1^{k₀}` need not be bispecial (`counterexample_prop_eee_non_unique_k0_pos`; `prop_eee_non_unique` states the sharp `k₀ = 0` result).
   - In Section 6.7 (`1677–1732`), `w_m^+` and `w_m^-` can coincide for `m = 1` when `k₀ ≥ 1` (`counterexample_w_eq_ncard_two`), handled cleanly in `TrianglePairSeq.lean`.
4. **Equivalence classes & Appendix (`Final_Revision-Garrity-Osterman.tex:1945–1976, 2837–3262`)**:
   - The conjugacy proposition (`1945–1947`) requires inverting the outer permutation (`permLanguage_inv_codingLanguage_trip` vs `counterexample_conjugacy_uninverted` in `EquivalenceClasses.lean`).
   - Proposition `prop:twin` (`1974–1976`) swaps `τ₀` and `τ₁` (`revLanguage_codingLanguage_trip` uses `(σ(13), (12)τ₁, (12)τ₀)`; `counterexample_twin_rev_swap_L1971`).
   - In the Appendix equivalence table, class 6 row 2 column 5 prints `(23, 123, 132)`, which is not equivalent to `(e, 132, e)`, whereas `(23, 13, 23)` is (`counterexample_appendix_item6_row2_col5` vs `appendixTable21_eq_conjTwin`).
5. **Large-complexity classification & `S_1(3) = 31` (`Final_Revision-Garrity-Osterman.tex:2103–2196`)**:
   - Theorem `th:large-complexity` (`2103–2105`) lists 7 excluded equivalence classes and omits `(e, 13, 13)` (`tripRep21 18`), whereas `T(e, e, 123)` belongs to the `(e, 13, 13)` class and achieves `p_L(2) = 7 > 6` (`counterexample_large_complexity_e_e_123` in `LargeComplexity.lean`). Both the sharp 7-class exclusion (`th_large_complexity_sharp`) and the 8-class exclusion (`th_large_complexity`) are proved.
   - Theorem `th:13-vs-31` (`2161–2168`): with `S₁(3) = 31` (`tripSubstAlt`), reversal pairs the map with `tripSubstAltTwin` rather than `tripSubstAlt` (`counterexample_13_vs_31_twinning_fails`); `th_13_vs_31` proves the complexity threshold directly for all classes outside `{1, 5, 12}`.
6. **`T(e, 13, e)` dynamics, Gauss condition, and antecedents (`Final_Revision-Garrity-Osterman.tex:2138–2145, 2251–2319, 2540–2546`)**:
   - Theorem `conj:e-13-e` (`2138–2145`) requires infinitely many `0`s (or `1`s in the twin branch) so a Gauss coding sequence exists (`counterexample_conj_e13e_finite_zeros` in `TripE13EComplexity.lean`, repaired in `conj_e13e_of_gauss` and `conj_e13e_of_tripEquiv`).
   - Proposition `prop:e-13-e-R2` (`2301–2319`) and the `A/B/C` partition (`2251–2258`) require strict positivity along the orbit to avoid boundary degenerate points where `gaussIdxE13E` jumps (`counterexample_prop_e13e_ABC_boundary_A`, `counterexample_prop_e13e_ABC_vertex_A`, `counterexample_prop_e13e_R2_boundary`, `counterexample_prop_e13e_R2_typo_Fk` in `TripE13EDynamics.lean`, cleanly captured by `prop_e13e_R2_B` and `prop_e13e_R2_A`).
   - Proposition `prop:e-13-e-ante` (`2540–2546`) requires non-empty `v` when `w = [0]` arises from the empty antecedent (`counterexample_prop_e13e_ante_nil` in `TripE13ESequences.lean`, captured sharply in `prop_e13e_ante`).
