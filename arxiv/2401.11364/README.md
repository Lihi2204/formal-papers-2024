# Folding Custom Gates with Verifier Input (`arXiv:2401.11364`)

Lean 4 formalization of Aard Vark and Yan X Zhang, *Folding Custom Gates with Verifier Input* (`arXiv:2401.11364`), covering polynomial homogenization and cross-term expansion, AIR / relaxed AIR folding, Custom Gates with Verifier Input (CGVI), the Origami Halo2 lookup folding scheme, Nova R1CS specialization, and the Algebraic Group Model / KZG state-restoration witness-extended emulation (sr-wee) knowledge soundness proof.

## Source & Attribution

- **Title**: *Folding Custom Gates with Verifier Input*
- **Author(s)**: Aard Vark, Yan X Zhang
- **Copyright**: Copyright © 2024 Aard Vark, Yan X Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.11364 (`arXiv:2401.11364`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Main Results

All declarations live in `namespace Papers.arxiv_2401_11364` and are re-exported by `Papers/arxiv_2401_11364.lean`.

| Paper item (`main.tex`) | Module | Formalized declarations |
| :--- | :--- | :--- |
| Section 2.4, Proposition 2.1 (`\label{prop:delta}`, `main.tex:146-175`) | `Homogenization.lean` | `homogenize`, `crossTerm`, `isHomogeneous_homogenize`, `eval_homogenize_one`, `eval_homogenize_zero`, `isHomogeneous_crossTerm`, `totalDegree_crossTerm_le`, `aeval_add_X_mul_eq_crossTerm_sum`, `eval_add_smul_eq_crossTerm_sum`, `exists_crossTerms_of_isHomogeneous`, `eval_add_smul_eq_range_sum`, `crossTerm_one_mul_X`, `crossTerm_two_mul_three_X` |
| Sections 2.1–2.2, 3.1–3.3, Protocols 3.1–3.2 (`\label{protocol:single-fold}`, `main.tex:79-145, 177-283`) | `Folding.lean` | `AdditiveHomCommitment`, `AIRStructure`, `RelaxedAIRPair`, `CommittedRelaxedAIR`, `AIRStructure.satisfiesRelaxed_promoteAIR_iff`, `AIRStructure.satisfiesRelaxed_zero`, `singleFold_satisfiesRelaxed`, `singleFold_committed_complete`, `fullFold_satisfiesRelaxed`, `fullFold_committed_complete` |
| Section 3.4, Protocol 3.3 (`\label{protocol:full-cgvi}`, `main.tex:286-337`) | `Folding.lean` | `CGVISystem`, `CGVIRelaxedPair`, `CGVICommittedInstance`, `CGVISystem.CommittedState`, `CGVISystem.singleFold_satisfiesRelaxed`, `CGVISystem.singleFold_committed_complete`, `CGVISystem.fullFold_satisfiesRelaxed`, `CGVISystem.fullFold_committed_complete` |
| Section 5.1, Nova R1CS specialization (`main.tex:533-537`) | `Folding.lean` | `R1CSSystem`, `R1CSSystem.SatisfiesRelaxed`, `R1CSSystem.crossTerm`, `R1CSSystem.singleFold_complete` |
| Section 4, Origami lookup folding (`\label{sec:lookups}`, `main.tex:339-530`) | `Origami.lean` | `IsLookup`, `IsHalo2LookupWitness`, `isLookup_of_isHalo2LookupWitness`, `exists_isHalo2LookupWitness_of_isLookup`, `OrigamiSelectors`, `OrigamiTrace`, `OrigamiRelaxedPair`, `origamiF1`–`origamiF8`, `origamiB1`–`origamiB5`, `origamiF1_fold`–`origamiF8_fold`, `origami_singleFold_complete`, `origami_fullFold_complete`, `origamiCGVISystem`, `origamiCGVISystem_isValid_iff`, `origami_worked_example` (Tables 2–4) |
| Appendix A, KZG / AGM & algebraic bad-challenge bounds (`\label{app:soundness}`, `main.tex:581-619, 710-736, 746-754`) | `AGM.lean` | `KZGSetup`, `kzgCommit`, `kzgAdditiveHomCommitment`, `kzgCommit_eq_eval_smul`, `AGMRepr`, `evalAGM`, `kzgRepr`, `IsKZGRepr`, `IsNontrivialLinearRelation`, `nontrivialLinearRelation_of_kzg_mismatch`, `kzg_dlog_root_bound`, `foldRepr`, `card_badCh_kzg_linear_le`, `card_badCh_kzg_poly_le`, `foldLhsPoly`, `foldRhsPoly`, `eqA1_iff_satisfied_and_crossTerms`, `card_badCh_eqA1_le` |
| Appendix A, `[gt, Theorem 1]` & probabilistic counterexamples (`main.tex:647-661, 695`) | `StateRestoration.lean` | `srHandler`, `srStep`, `NoBadOnLog`, `gt_theorem1_sr_soundness`, `sr_rewinding_exceeds_paper_eps_bound_counterexample`, `multi_instance_pfail_exceeds_single_counterexample` |
| Appendix A, reverse induction & sr-wee knowledge soundness (`main.tex:663-772`) | `KnowledgeSoundness.lean` | `GateCGVISystem`, `FoldingTranscript`, `IPAccepts`, `FinalReprMatches`, `exists_nontrivialLinearRelation_of_not_finalReprMatches`, `badChFold`, `card_badChFold_le`, `reverse_step_of_not_mem_badChFold`, `reverse_induction_extract_valid`, `badChIP`, `foldExtractor`, `appendixA_sr_wee_knowledge_soundness`, `appendixA_sr_wee_knowledge_soundness_paper_bound`, `appendixA_sr_wee_knowledge_soundness_asymptotic`, `knowledgeSoundness_nonvacuous_witness` |

## Upstream Library Reuse

- **Mathlib**: `MvPolynomial.IsHomogeneous`, `MvPolynomial.homogeneousComponent`, `MvPolynomial.rename`, `Polynomial.card_roots'`, `Matrix.mulVec`, `ZMod`, `Finsupp`, `MeasureTheory.OuterMeasure`.
- **Cslib**: `Cslib.Probability.PMF` (`PMF.uniformOfFintype`), `Cslib.Crypto.Negligible`.
- **CslibFrontier**: `CslibFrontier.Languages.Probabilistic.Oracle.QueryCount` (`ProbOracleComp.IsQueryBounded`), `CslibFrontier.Languages.Probabilistic.UntilBad.Flag` (`withBadFlag`, `ProbOracleComp.toOuterMeasure_bad_le`, `ProbOracleComp.runWith_withBadFlag_map_fst`), `CslibFrontier.Languages.Probabilistic.Semantics`, and `CslibFrontier.Probability.PMF.{Event,Support,Uniform}`.

## Formalization Notes

During formalization of `arXiv:2401.11364` (`main.tex`), four minor mathematical discrepancies in the preprint were identified, verified with formal counterexamples under standard Lean axioms, and paired with sharp repaired statements:

1. **Positive-degree side condition in Proposition 2.1 (`\label{prop:delta}`, `main.tex:150-154`)**:
   The separated-endpoint identity `p(x + r y) = p(x) + r^d p(y) + ∑_{k=1}^{d-1} r^k Δ^k p(x, y)` fails at degree `d = 0` for nonzero constant polynomials (e.g., `p = 1` gives `1 = 1 + 1 = 2`, formalized in `Papers.arxiv_2401_11364.prop_delta_zero_degree_counterexample`). The formalization states `eval_add_smul_eq_crossTerm_sum` with `1 ≤ d` (matching the positive constraint degrees in AIR/CGVI folding) and also proves the unrestricted all-degrees identity `eval_add_smul_eq_range_sum`. As an additional minor typographical note, `main.tex:164` displays `Δ^1(x_1^3) = 3 x_1 y_1^2`, whose right-hand side is actually `Δ^2(x_1^3)`.

2. **Challenge variable typo in Origami cross term `B_2` (`main.tex:493-495`)**:
   The printed expression for `B_2` substitutes `β^{(1)}, β^{(2)}` where the corresponding constraint `f_2` (`main.tex:474`) uses `γ^{(1)}, γ^{(2)}`. As formalized in `Papers.arxiv_2401_11364.origamiB2Literal_not_folding_identity`, the literal expression fails the quadratic folding identity for `f_2` whenever `β ≠ γ` on an active row. Replacing `β` with `γ` gives `origamiB2`, for which `origamiF2_fold`, `origami_singleFold_complete`, and `origami_fullFold_complete` hold unconditionally.

3. **Degree-`d_j` bound in Appendix A Case 1 (`main.tex:730-732`)**:
   In the KZG-form bad-challenge analysis for slack commitments `E_j`, the text writes the linear combination `[Ē^{cml}] + r [Ē^{(i)}]` and states `|BadCh(τ)| ≤ 1`. Under Protocol 3.1 step 5 (`main.tex:249`), slack commitments fold as a degree-`d_j` polynomial `foldRepr` in `r`, which can land in the KZG subspace for up to `d_j` distinct challenges (witnessed at `d = 2` over `ZMod 5` by `Papers.arxiv_2401_11364.badCh_kzg_poly_exceeds_one_counterexample`). The main argument still goes through unchanged because `card_badCh_kzg_poly_le` bounds the bad-challenge count by `d_j`, and hypothesis 2 (`main.tex:691`) ensures `d_j ≤ ε |F|` (proved in `card_badChFold_le`).

4. **Query-count and union-bound terms in the Appendix A Theorem (`main.tex:695`)**:
   The theorem statement writes `(2N + 1) ε + p_{fail} + Negl(λ)`, whereas applying `[gt, Theorem 1]` (`main.tex:660`) to a `q`-query state-restoration rewinding prover yields `q · ε` (a `5`-query rewinding prover over `ZMod 5` with `N = 1`, `ε = 1/5` exceeds `3/5` with probability `2101/3125`, formalized in `Papers.arxiv_2401_11364.sr_rewinding_exceeds_paper_eps_bound_counterexample`), and a per-instance failure bound `p_{fail}` across `N` folded `IP_0` instances union-bounds to `N · p_{fail}` (`Papers.arxiv_2401_11364.multi_instance_pfail_exceeds_single_counterexample` gives `5/9 > 1/3` for `N = 2`, `p_{fail} = 1/3`). We formalize both the general `q`-query bound `q · ε + N · p_{fail} + p_{dlog}` (`appendixA_sr_wee_knowledge_soundness`, plus its asymptotic `Cslib.Crypto.Negligible` form `appendixA_sr_wee_knowledge_soundness_asymptotic`) and the exact `(2N + 1) · ε + p_{fail} + p_{dlog}` bound when `q ≤ 2N + 1` and `p_{fail}` bounds the joint failure event (`appendixA_sr_wee_knowledge_soundness_paper_bound`).
