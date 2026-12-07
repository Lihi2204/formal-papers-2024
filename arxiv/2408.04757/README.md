# Strong standard completeness theorems for S5-modal Łukasiewicz logics (`arXiv:2408.04757v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Strong standard completeness theorems for S5-modal Lukasiewicz logics*
- **Author(s)**: Diego Castaño, José Patricio Díaz Varela, Gabriel Savoy
- **Copyright**: Copyright © 2024 Diego Castaño, José Patricio Díaz Varela, Gabriel Savoy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04757 (`arXiv:2408.04757v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Diego Castaño, José Patricio Díaz Varela, and Gabriel Savoy, *Strong standard completeness theorems for S5-modal Łukasiewicz logics* (`arXiv:2408.04757v1`, `main.tex`). Every formalizable compiled definition, example, remark, lemma, theorem, and corollary in Sections 1, 2.1–2.4, and 3 is formalized inside `namespace Papers.arxiv_2408_04757` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms and no unproved gaps. All statements are formulated on canonical MV-algebra, universal-algebra, and Basic Logic types (`MVAlgebra`, `MVHom`, `MVAlgebra.Ideal`, `MVAlgebra.Filter`, `LukasiewiczChain`, `FirstOrder.Language.Variety`, `QuasiIdentity`, `BLFormula`) together with shared textbook results on finite embeddability and amalgamation of MV-chains.

One statement discrepancy in Lemma 3.9, where the consistency hypothesis `Γ ⊬ ⊥` is omitted in the preprint, is documented with an explicit counterexample and repaired formalization under `## Formalization Notes` below. Over countable sets of propositional variables (generalizing countably infinite `Prop`), the infinitary calculi `S5(ℒ)_∞`, `S5(ℒ)_∞'`, and `S5_k(ℒ)_∞` are proved strongly complete with respect to `[0, 1]_Ł`-valued safe Kripke models (`Theorem 3.11`, `Theorem 3.12`, and `Theorem 3.15`). For the bounded-width logics `S5_k(ℒ)` and `S5_k(ℒ)_∞`, the main theorems hold for all `k : ℕ`, with both the degenerate `k = 0` case and strict separation witnesses for `k ≥ 1` explicitly established.

## Formalization Notes

- **Missing consistency hypothesis in Lemma 3.9 (`main.tex`, lines 550–556, , `arXiv:2408.04757v1`)**:
  - **Statement discrepancy**: Lemma 3.9 states that if $\Gamma$ is $\square$-prelinear, then its infinitary Lindenbaum–Tarski algebra $\mathbf{L}_\Gamma$ is a simple monadic MV-algebra. Its proof appeals to Lemma 3.8, which applies to MV-chains (nontrivial linearly ordered MV-algebras). When $\Gamma$ is inconsistent ($\Gamma \vdash \bot$), for example $\Gamma = Fm$, $\Gamma$ is still a $\square$-prelinear theory (both $\square\alpha \to \square\beta$ and $\square\beta \to \square\alpha$ belong to $Fm$), whereas $\mathbf{L}_\Gamma$ is the trivial one-element algebra and therefore fails to be nontrivial and simple.
  - **Counterexample**: Formalized in [`InfinitaryCompleteness.lean`](Papers/arxiv_2408_04757/InfinitaryCompleteness.lean) as `Papers.arxiv_2408_04757.unguarded_boxPrelinear_lindenbaum_not_simple`, taking `Γ := Set.univ : Set (S5Formula PUnit)` and proving simultaneously `IsInfTheory Γ`, `IsBoxPrelinear Γ`, `Subsingleton (S5InfLindenbaum Γ)`, `¬ IsSimpleMonadicMV (S5InfLindenbaum Γ)`, and `IsEmpty (MaxMVFilter (S5InfLindenbaum Γ))`.
  - **Repaired formalization**: Adding the consistency hypothesis `¬ S5AxInfProvable Ax Γ .bot` (`¬ S5InfProvable Γ .bot`) restores validity, proved in [`InfinitaryCompleteness.lean`](Papers/arxiv_2408_04757/InfinitaryCompleteness.lean) as `Papers.arxiv_2408_04757.S5AxInfLindenbaum.isSimpleMonadicMV_of_isBoxPrelinear` and `Papers.arxiv_2408_04757.S5InfLindenbaum.isSimpleMonadicMV_of_isBoxPrelinear`. Downstream completeness proofs (Theorems 3.11 and 3.15) apply Lemma 3.9 to an extended theory $\Gamma^*$ constructed in Theorem 3.7 with $\Gamma^* \nvdash \varphi$, so consistency ($\Gamma^* \nvdash \bot$) automatically holds there.

## Main Theorems & Source Mapping

| Paper Item (`main.tex` / `arXiv:2408.04757v1`) | Module | Principal Lean Declaration(s) |
| :--- | :--- | :--- |
| `(M1)–(M5)` (–) | `MonadicMVAlgebra.lean` | `MonadicMVAlgebra`, `MonadicMVHom`, `MonadicMVEquiv`, `MonadicMVSubalgebra` |
| Example 2.1 | `MonadicMVAlgebra.lean`, `FunctionalRepresentation.lean`, `FunctionalQuasivariety.lean` | `FunctionalMMV`, `StandardFunctionalMMV`, `FiniteFunctionalMMV`, `FunctionalMMV.congrLeft`, `FunctionalMMV.embedOfEmbedding`, `FunctionalMMV.embedToUnitIntervalHom`, `mmv_generated_by_infinite_standard`, `mmv_variety_generated_by_infinite_standard` |
| Lemma 2.2 (, `(1)–(7)`) | `MonadicMVAlgebra.lean` | `range_mExists_eq_range_mForall`, `existsSubalgebra`, `mExists_isLeast_existsSubalgebra`, `mForall_isGreatest_existsSubalgebra`, `monadicCongruenceOrderIso`, `isMonadicFSI_iff_isMVChain_existsSubalgebra`, `isMonadicSI_iff_existsSubalgebra`, `isSimpleMonadicMV_iff_isSimple_existsSubalgebra` |
| Lemma 2.3 (`(1)–(14)`) | `MonadicMVAlgebra.lean` | `mForall_mExists_mvOne_mvZero` – `mExists_mvNeg_le` |
| Lemma 2.4 (, `(1)–(4)`) | `MonadicMVAlgebra.lean` | `mExists_eq_mvNeg_mForall_mvNeg`, `mForall_eq_mvNeg_mExists_mvNeg`, `mExists_mvImp_mExists_self`, `mExists_mvPow`, `mExists_mvNSMul`, `mForall_mvPow`, `mForall_mvNSMul` |
| Theorem 2.5 | `FunctionalRepresentation.lean` | `LFunctionalAlgebra`, `LFunctionalAlgebra.isMonadicFSI`, `fsi_iso_lFunctionalWithWitnesses`, `isMonadicFSI_iff_isLFunctionalWithWitnesses` |
| Corollary 2.6 | `FunctionalQuasivariety.lean` | `mmvVariety`, `exists_fsi_quotient_separating`, `lFunctionalWithWitnesses_generates_quasivariety` |
| Lemma 2.7 | `FunctionalQuasivariety.lean` | `IsPartialMMVEmbedding`, `exists_finiteFunctionalMMV_partial_embedding`, `fep_lFunctionalWithWitnesses` |
| Theorem 2.8 (FEP for `𝕄𝕄𝕍_FSI` and `𝕄𝕄𝕍`) | `FunctionalQuasivariety.lean` | `HasMMVFiniteEmbeddabilityProperty`, `mmvFSI_hasFiniteEmbeddabilityProperty`, `mmv_hasFiniteEmbeddabilityProperty` |
| Theorem 2.9 | `FunctionalQuasivariety.lean` | `mmv_generated_by_finite_lukasiewicz` |
| Corollary 2.10 (, `(1)–(3)`) | `FunctionalQuasivariety.lean` | `mmv_generated_by_countable_lukasiewicz`, `mmv_generated_by_finite_standard`, `mmv_generated_by_countable_standard` |
| `S5` syntax, safe semantics, `S5(ℒ)`, `S5_k(ℒ)` | `S5SyntaxSemantics.lean`, `S5HilbertSoundness.lean`, `S5LindenbaumSemantics.lean` | `S5Formula`, `S5Model`, `S5Model.IsSafe`, `S5Provable`, `S5WidthProvable`, `S5AxLindenbaum`, `S5EntailsMVTo`, `S5EntailsStd`, `S5WidthEntailsStd` |
| Theorem 2.11 `(1)–(2)` | `FinitaryCompleteness.lean`, `S5LindenbaumSemantics.lean` | `S5Provable.iff_s5EntailsMVTo`, `S5Provable.iff_forall_evalMMV_eq_one`, `S5Provable.equational_consequence_iff` |
| Theorem 2.12 & non-finitarity | `FinitaryCompleteness.lean` | `S5Provable.iff_s5EntailsStd_of_finset`, `S5Provable.iff_s5EntailsStd_of_finite`, `S5Provable.iff_s5EntailsStd_empty`, `S5EntailsStd_not_implies_s5Provable` |
| Theorem 2.13 | `BoundedWidthAlgebra.lean` | `HasWidthLe`, `HasWidth`, `IsOrthogonalSet`, `fsi_widthLe_tfae`, `hasWidthLe_mono` |
| Lemma 2.14 | `MVFilterFunctional.lean`, `BoundedWidthAlgebra.lean` | `MVAlgebra.Filter`, `MaxMVFilter`, `rutledge_filter_extension` |
| Theorem 2.15 | `BoundedWidthAlgebra.lean` | `fsi_hasWidthLe_embedding`, `fsi_hasWidth_embedding` |
| Theorem 2.16 & Corollary 2.17 | `FinitaryCompleteness.lean` | `mmvWidthVariety`, `mmvWidthVariety_generated_by_finite_lukasiewicz`, `mmvWidthVariety_generated_by_standardFin` |
| Theorem 2.18 | `S5HilbertSoundness.lean`, `FinitaryCompleteness.lean` | `widthAxiom_sound_std`, `S5WidthProvable.iff_s5WidthEntailsStd_of_finset`, `S5WidthProvable.iff_s5WidthEntailsStd_of_finite` |
| Infinitary calculi `S5(ℒ)_∞`, `S5(ℒ)_∞'`, ordinal proofs, Theorem 3.1 | `InfinitaryCalculus.lean` | `S5AxInfProvable`, `S5InfProvable`, `S5WidthInfProvable`, `S5InfPrimeProvable`, `IsOrdinalInfProof`, `S5AxInfProvable.iff_exists_ordinalInfProof`, `S5AxInfProvable.sound_std_model`, `S5InfProvable.sound_std` |
| Remark 3.2, Lemmas 3.3–3.4, Corollaries 3.5–3.6 | `S5HilbertSoundness.lean`, `InfinitaryCalculus.lean` | `iff_box_of_isModalComb`, `box_join_hyp_right`, `box_join_hyp`, `box_prelinearity_elim`, `join_box_cut` |
| Theorem 3.7 | `InfinitaryCalculus.lean` | `IsInfTheory`, `IsBoxPrelinear`, `S5AxInfProvable.exists_isBoxPrelinear_extension`, `S5InfProvable.exists_isBoxPrelinear_extension` |
| Lemma 3.8 & Theorem 3.10 | `SimpleMonadicEmbedding.lean` | `isSimple_of_mvChain_pow_archimedean`, `IsSimpleMonadicMV.nonempty_maxMVFilter`, `simple_monadic_embedding_standard`, `simple_monadic_monadicMVHom_standard` |
| Lemma 3.9 (, repaired) | `InfinitaryCompleteness.lean` | `S5AxInfLindenbaum.isSimpleMonadicMV_of_isBoxPrelinear`, `S5InfLindenbaum.isSimpleMonadicMV_of_isBoxPrelinear`, `unguarded_boxPrelinear_lindenbaum_not_simple` |
| Theorem 3.11 & Theorem 3.12 | `InfinitaryCompleteness.lean` | `S5InfProvable.iff_s5EntailsStd`, `S5InfProvable.iff_s5InfPrimeProvable`, `S5InfPrimeProvable.iff_s5EntailsStd` |
| Lemma 3.13, Corollary 3.14, Theorem 3.15 | `SimpleMonadicEmbedding.lean`, `InfinitaryCompleteness.lean` | `card_maxMVFilter_le_of_hasWidthLe`, `simple_widthLe_embedding_standard`, `S5WidthInfProvable.iff_s5WidthEntailsStd` |

## File Organization

All formalization modules reside in `Papers/arxiv_2408_04757/` and are re-exported by [Papers/arxiv_2408_04757.lean](Papers/arxiv_2408_04757/):

- [MonadicMVAlgebra.lean](Papers/arxiv_2408_04757/MonadicMVAlgebra.lean): equational class `(M1)–(M5)`, quantifier arithmetic, congruences, FSI/SI/simple characterizations, and Example 2.1 functional algebras.
- [FunctionalRepresentation.lean](Papers/arxiv_2408_04757/FunctionalRepresentation.lean): finite Łukasiewicz algebras `L_m^n` and the functional representation of FSI monadic MV-algebras (`Theorem 2.5`).
- [FunctionalQuasivariety.lean](Papers/arxiv_2408_04757/FunctionalQuasivariety.lean): monadic MV first-order language, FEP (`Lemma 2.7`, `Theorem 2.8`), and quasivariety generation (`Corollary 2.6`, `Theorem 2.9`, `Corollary 2.10`).
- [MVFilterFunctional.lean](Papers/arxiv_2408_04757/MVFilterFunctional.lean): bundled maximal filters `MaxMVFilter` (reusing `MVAlgebra.Filter`) and finite-domain chain-valued functional algebras.
- [BoundedWidthAlgebra.lean](Papers/arxiv_2408_04757/BoundedWidthAlgebra.lean): `(W_k)` width characterizations (`Theorem 2.13`), Rutledge filter extension (`Lemma 2.14`), and bounded-width FSI representation (`Theorem 2.15`).
- [SimpleMonadicEmbedding.lean](Papers/arxiv_2408_04757/SimpleMonadicEmbedding.lean): simplicity criterion (`Lemma 3.8`), standard functional embedding of simple algebras (`Theorem 3.10`), maximal-filter bound (`Lemma 3.13`), and bounded-width simple embedding (`Corollary 3.14`).
- [S5SyntaxSemantics.lean](Papers/arxiv_2408_04757/S5SyntaxSemantics.lean): S5-modal Łukasiewicz syntax, algebraic evaluation, totalization-free safe relational semantics, and `S5(𝕄𝕍_to)`, `S5([0, 1]_Ł)`, and `S5_k([0, 1]_Ł)`.
- [S5HilbertSoundness.lean](Papers/arxiv_2408_04757/S5HilbertSoundness.lean): Hilbert calculi `S5(ℒ)` and `S5_k(ℒ)`, deduction combinators, Remark 3.2, and pigeonhole soundness of `(W_k)`.
- [S5LindenbaumSemantics.lean](Papers/arxiv_2408_04757/S5LindenbaumSemantics.lean): finitary Lindenbaum–Tarski algebras and equivalent algebraic semantics (`Theorem 2.11(2)`).
- [InfinitaryCalculus.lean](Papers/arxiv_2408_04757/InfinitaryCalculus.lean): infinitary calculi `S5(ℒ)_∞`, `S5_k(ℒ)_∞`, and `S5(ℒ)_∞'`, ordinal proofs, strong standard soundness (`Theorem 3.1`), modal cut lemmas (`Lemmas 3.3–3.4`, `Corollaries 3.5–3.6`), and `□`-prelinear theory extensions (`Theorem 3.7`).
- [FinitaryCompleteness.lean](Papers/arxiv_2408_04757/FinitaryCompleteness.lean): algebraic–Kripke bridges, `S5(𝕄𝕍_to)` strong completeness (`Theorem 2.11(1)`), finitary strong standard completeness for `S5(ℒ)` and `S5_k(ℒ)` (`Theorems 2.12, 2.16, 2.18`, `Corollary 2.17`), and non-finitarity/width-separation witnesses.
- [InfinitaryCompleteness.lean](Papers/arxiv_2408_04757/InfinitaryCompleteness.lean): infinitary Lindenbaum–Tarski algebras, repaired Lemma 3.9 with counterexample, and infinitary strong standard completeness (`Theorems 3.11, 3.12, 3.15`).
