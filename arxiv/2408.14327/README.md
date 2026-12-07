# Formalization of *Learning Topic Hierarchies by Tree-Directed Latent Variable Models* (`arXiv:2408.14327`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

- **Title:** *Learning topic hierarchies by tree-directed latent variable models*
- **Authors:** Sunrit Chakraborty, Rayleigh Lei, XuanLong Nguyen
- **Source:** [`arXiv:2408.14327v1`](https://arxiv.org/abs/2408.14327v1) (Bernoulli DOI `10.3150/25-bej1953`)
- **Namespace:** `Papers.arxiv_2408_14327`
- **Entrypoint:** [`Papers/arxiv-2408.14327.lean`](Papers/arxiv_2408_14327/)

## Source & Attribution

- **Title:** Learning topic hierarchies by tree-directed latent variable models
- **Authors:** Sunrit Chakraborty, Rayleigh Lei, XuanLong Nguyen
- **Copyright:** Original paper copyright (c) 2024 the author(s).
- **Source Identifier & URL:** `arXiv:2408.14327v1` (<https://arxiv.org/abs/2408.14327v1>), DOI `10.3150/25-bej1953`
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties (CC BY 4.0 §5):** The original work and this adaptation are offered as-is and as-available, without representations or warranties of any kind (express, implied, statutory, or other).
- **Adaptation Notice:** This directory contains an AI-generated Lean 4 formalization adapting and translating the mathematical definitions, theorem statements, and proofs of the source paper into Lean 4.
- **Non-Endorsement:** The original authors have not been contacted and no endorsement by the original authors is implied.

## Modules & Main Results

All declarations live in `namespace Papers.arxiv_2408_14327` across 13 modules (re-exported by [`Papers/arxiv-2408.14327.lean`](Papers/arxiv_2408_14327/)):

- `Defs.lean` — Directed rooted trees (`IsDRT`, `DRT`, `HasGeTwoChildren`, `DRT.HasUniformDepth`), topic maps (`IsTopicMap`, `TopicMap`), model parameters (`FixedTreeParam`, `ModelParam`), component polytopes and mixing measures (`componentPolytope`, `unionTopicPolytopes`, `componentMixingMeasure`, `mixingMeasure`), document/corpus distributions (`modelDocPMF`, `modelDocMeasure`, `corpusMeasure`), topic hierarchies and metrics (`inducedTopicTree`, `IdenticalTopicHierarchy`, `ApproxTopicHierarchy`, `augTreeHausdorff`, `treeHausdorff`, `unionHausdorff`, `matchedL2Dist`, `statTV`, `statHellinger`), and regularity conditions (`AssumpA1`–`AssumpC2`, `HasNonObtuseCorner`, `MinTopicSep`).
- `Trees.lean` — §2.2 & Appendix A: path walk invariants, undirected-tree equivalence (`isDRT_iff_isTree_isOriented_existsUnique_source`), leaf-count `membership` function, concrete non-DRT / non-realizable witnesses, and Lemma 2.1 (`drt_iso_of_pathVertexSetCollection_eq`, `drt_eq_of_pathVertexSetCollection_eq_of_hasGeTwoChildren`, `exists_drt_iso_pathVertexSetCollection_ne`, `drt_iso_iff_exists_perm_pathVertexSetCollection`).
- `ModelMoments.lean` — §3 & Appendix B: Eqs. (1)–(2), `msdMeasure` moments (`integral_prod_pow_msdMeasure`, `integral_wordIndicator_modelDocMeasure`, `integral_wordIndicator_mul_modelDocMeasure`), and Example 1 (`binarySevenDRT`, `asymmetricSevenDRT`, `not_isomorphic_binarySeven_asymmetricSeven`).
- `CollapsedGibbs.lean` — §6: Eq. (8), repaired Eq. (9) (`integral_gibbsLatentLikelihood_eq_repaired`) with counterexample for the printed formula (`exists_gibbsLatentMarginalPrinted_ne_integral`), Eqs. (10)–(11) (`gibbsConditionalL_eq`, `gibbsConditionalC_eq`), and posterior mean estimators (`gibbsPiHat_eq_posteriorMean`, `gibbsBetaHat_eq_posteriorMean`, `gibbsThetaHat_eq_posteriorMean`).
- `TopicHierarchies.lean` & `TopicHierarchyCounterexamples.lean` — §4.1–4.2 & Appendix B.1–B.2: metric properties of `augTreeHausdorff` and `treeHausdorff` (Lemma 4.1 `augTreeHausdorff_triangle`), non-obtuse corners (`hasNonObtuseCorner_of_isPolytope`), and sharp repairs of Proposition 1 (`prop1_part1_approxTopicHierarchy`, `prop1_part1_same_K`, `prop1_part1_iso_of_hasGeTwoChildren`, `augTreeHausdorff_eq_zero_iff_identicalTopicHierarchy`) alongside explicit counterexamples.
- `Identifiability.lean` & `IdentifiabilityCounterexamples.lean` — §4.3 & Appendix B.3–B.5: Lemma 4.2, OT empirical-mean convergence (`mixingMeasure_eq_of_tendsto_statTV`), finite-mixture peeling (`peeling_b1_b2`), Theorems 1–2 (`thm1_repaired_tfae`, `thm2_repaired_tfae`, `identicalTopicHierarchy_of_tendsto_statTV`), `α` identifiability (`identifiability_with_alpha_of_tendsto_statTV`), `(c) ⇒ (a)/(b)` counterexamples, and Remark 6 (`remark6_exampleA`, `remark6_exampleB`).
- `DensityContraction.lean` — §5.1 & Appendix B.3: Wasserstein couplings of mixing measures, Lemma 5.1 (`klDiv_modelDocMeasure_le_wasserstein`), and Corollary 1 (`klDiv_modelDocMeasure_le_augTreeHausdorff` plus `exists_cor1_fixed_delta_only_false` and `exists_cor1_missing_assumpA1_false`).
- `DensityContractionRates.lean` — §5.1 & Appendix C.2: Proposition 2 (`klBall_prior_mass_ge`), Proposition 3 (`exists_isHellingerCover_priorSupport`), and Theorem 3(a)–(b) (`density_contraction_fixed_n`, `density_contraction_increasing_n`).
- `InverseBound.lean` — §5.2 & Appendix C.3, D: Lemma 5.2 (`componentMixingMeasure_ball_inter_ge`, `componentMixingMeasure_ball_inter_uniform_ge`), Theorem 4 (`statTV_modelDocMeasure_ge_inverse_bound`, `statTV_modelDocMeasure_ge_min_unionHausdorff`, `exists_inverseBound_consts`), and Appendix D (`unionHausdorff_le_matchedL2Dist`).
- `ParameterContraction.lean` — §5.2 & Appendix C.1, C.2.3: Lemma C.1 (`unionHausdorff_eq_zero_imp_polytopes_eq`, `treeHausdorff_eq_zero_of_unionHausdorff_eq_zero`), Lemma C.2 (`tendsto_treeHausdorff_iff_tendsto_unionHausdorff`), and Theorem 5 (`parameter_contraction_rate`).
- `Witnesses.lean` — Unconditional non-degenerate joint-hypothesis witness (`fork3DRT`, `witnessParam`, `witnessPrior`, `witness_joint_hypotheses`) showing all regularity, separation, uniform-depth, and continuous prior conditions of Theorems 1–5 and Lemma C.1–C.2 hold simultaneously.

## Formalization Notes

During formalization of `arXiv:2408.14327`, four minor statements in the source text required sharp repairs, each accompanied by an explicit standard-Lean-axioms counterexample and a proved corrected theorem:

1. **Lemma 2.1 (`body.tex:114`)**: The bidirectional claim between equality of path vertex-set collections and DRT isomorphism on a fixed vertex type `V` fails in the `←` direction whenever an isomorphism relabels vertices (`exists_drt_iso_pathVertexSetCollection_ne` on `Fin 3`). The sharp equivalence holds up to `Equiv.Perm V` (`drt_iso_iff_exists_perm_pathVertexSetCollection`), and exact equality holds under `HasGeTwoChildren` (`drt_eq_of_pathVertexSetCollection_eq_of_hasGeTwoChildren`).
2. **Lemma 4.1 & Proposition 1 (`body.tex:280`, `297–298`, `appendix.tex:136`)**: Lemma 4.1 (`body.tex:280`) prints `d_{ℍ+}(ω₁, ω₂) + d_{ℍ+}(ω₂, ω₂)` on the right-hand side instead of `ω₂, ω₃` (`exists_augTreeHausdorff_printed_typo_false`; proved as `augTreeHausdorff_triangle`). In Proposition 1 Part 1 (`body.tex:297`), both conclusions require `NoExternalTopicInPolytope` on `ω₀`, `prop1_part1_approxTopicHierarchy` additionally requires `(A1)` and uniform `HasNonObtuseCorner` on `ω'`, and the topic displacement bound in `appendix.tex:136` is `< C₀ * ε` rather than `< ε` (`exists_prop1_same_K_not_iso`, `exists_prop1_approx_hierarchy_false`, `exists_prop1_assumpA1_same_K_not_iso_and_not_approx`, `exists_prop1_proof_eps_displacement_false`; sharp repairs `prop1_part1_approxTopicHierarchy`, `prop1_part1_same_K`, `prop1_part1_iso_of_hasGeTwoChildren`). Neither `prop1_part1_approxTopicHierarchy` nor `prop1_part1_same_K` requires `HasGeTwoChildren`; only `prop1_part1_iso_of_hasGeTwoChildren` and Part 2 (`body.tex:298`, `augTreeHausdorff_eq_zero_iff_identicalTopicHierarchy`, cf. `exists_prop1_part2_no_hasGeTwoChildren_false`) require `HasGeTwoChildren` along unary chains.
3. **Theorems 1–2 & Corollary 1 (`body.tex:341–353`, `369–381`, `431–437`)**: The `(c) ⇒ (a)` directions of Theorems 1 and 2 require matching Dirichlet hyperparameters `α = α'` and `(A1)` (`thm1_c_imp_a_false`, `thm1_c_imp_b_false`, `thm1_equal_alpha_missing_A1_false`; sharp repairs `thm1_repaired_tfae`, `thm2_repaired_tfae`). Corollary 1 (`body.tex:431–437`) requires `(A1)`, uniform path depth `J`, and dependence of `C` on minimum topic separation `r₁ > 0` (`exists_cor1_missing_assumpA1_false`, `exists_cor1_fixed_delta_only_false`; sharp repair `klDiv_modelDocMeasure_le_augTreeHausdorff`).
4. **Collapsed Gibbs Equation (9) (`body.tex:596`)**: The printed formula omits the exponent `^ J` on `Γ(α)` in `(Γ(Jα) / Γ(α)^J)^m` (`exists_gibbsLatentMarginalPrinted_ne_integral`); the corrected integral identity is proved in `integral_gibbsLatentLikelihood_eq_repaired` and carried through Eqs. (10)–(11) and the posterior mean formulas.
