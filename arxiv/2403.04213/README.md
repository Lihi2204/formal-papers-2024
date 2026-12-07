# Formalization of `arXiv:2403.04213v2`: *Representations of non-finitely graded Lie algebras related to Virasoro algebra*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Representations of non-finitely graded Lie algebras related to Virasoro algebra*
- **Author(s)**: Chunguang Xia, Tianyu Ma, Xiao Dong, Mingjing Zhang
- **Copyright**: Copyright © 2024 Chunguang Xia, Tianyu Ma, Xiao Dong, Mingjing Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04213 (`arXiv:2403.04213v2`); DOI: https://doi.org/10.1515/forum-2023-0320; Forum Mathematicum
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and results in Sections 1–4 of `arXiv:2403.04213v2` (compiled `main.tex`) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no extra axioms.

All declarations reside in `namespace Papers.arxiv_2403_04213` and are built on Mathlib's `LieRing`, `LieAlgebra`, `LieRingModule`, `LieModule`, `LieSubalgebra`, `LieSubmodule`, `LieModule.IsIrreducible`, `LieModule.IsTrivial`, `Finsupp`, `Polynomial`, `TauCeti.UniversalEnvelopingAlgebra`, and PaperLib's `LieAlgebra.Witt`, `LieAlgebra.Witt.cartanSubalgebra`, `LieAlgebra.Witt.OmegaModule`, and `EnvelopingFree`.

## Formalization Notes

None.

## Main Results & Module Map

| Module | Source reference | Key Lean declarations |
| :--- | :--- | :--- |
| `Papers/arxiv-2403.04213/Defs.lean` | §1 (Eq. (1.1)) | `Vir` (`LieAlgebra.Witt ℂ`), `Vir.gen`, `Vir.basis`, `Eps`, `WAlg`, `WPlus`, `WMinus`, `IsFreeRankOne` |
| `Papers/arxiv-2403.04213/LieAlgebras.lean` | §1 (Eq. (1.1)) | `Vir.cartanVir` (`LieAlgebra.Witt.cartanSubalgebra ℂ`), `WAlg.instLieAlgebraWPlus`, `WAlg.instLieAlgebraWMinus`, `virToWPlus`, `virToWPlus_injective`, `virToWMinus`, `virToWMinus_injective`, `cartanWPlus`, `cartanWMinus`, `exists_polynomial_model_of_isFreeRankOne`, `isFreeRankOne_of_polynomial_model` |
| `Papers/arxiv-2403.04213/VirPrelims.lean` | §2 (Eq. (2.1), Lemma 2.3) | `OmegaVir` (`LieAlgebra.Witt.OmegaModule ℂ`), `OmegaVir.isFreeRankOne`, `OmegaVir.tSubmodule`, `sequence_problem` |
| `Papers/arxiv-2403.04213/VirClassification.lean` | §2.1 (Lemma 2.1, Lemma 2.2) | `lemm_12`, `lemm_13`, `omegaVir_witness` |
| `Papers/arxiv-2403.04213/WPlusModule.lean` | §3.1 (Eq. (3.1), Proposition 3.1) | `OmegaWPlus`, `OmegaWPlus.isFreeRankOne`, `OmegaWPlus.tSubmodule`, `prop_W1_module` |
| `Papers/arxiv-2403.04213/WPlusActions.lean` | §3.2 (Lemma 3.3, Lemma 3.4) | `lemma_w1_action_on_tk`, `lemma_w1_action_on_1` |
| `Papers/arxiv-2403.04213/WPlusClassify.lean` | §3.2–3.3 (Theorem 3.2, Theorem 3.5, Theorem 3.6) | `thm_1`, `thm_w1_simplicity`, `thm_w1_iso_classification`, `omegaWPlus_witness` |
| `Papers/arxiv-2403.04213/WMinusModule.lean` | §4.1–4.2 (Eq. (4.1), Proposition 4.1, Lemma 4.3) | `binWMinus`, `OmegaWMinus`, `OmegaWMinus.isFreeRankOne`, `OmegaWMinus.tSubmodule`, `prop_WMinus_module`, `lemma_wMinus_action_on_tk`, `lemma_wMinus_action_on_tk_of_vir` |
| `Papers/arxiv-2403.04213/WMinusClaims1.lean` | §4.2 (Claim 1, Claim 2, Example 4.5) | `wMinusY`, `wMinus_add_eqa`, `wMinus_add_eqa_j_eq_i`, `claim_4_1`, `example_N_eq_3`, `claim_4_2` |
| `Papers/arxiv-2403.04213/WMinusClaims2.lean` | §4.2 (Claim 3, Claim 4, Claim 5) | `claim_4_3`, `claim_4_4`, `claim_4_5` |
| `Papers/arxiv-2403.04213/WMinusClassify.lean` | §4.2–4.3 (Lemma 4.4, Theorem 4.2, Theorem 4.6, Theorem 4.7) | `lemma_wMinus_action_on_1`, `thm_2`, `thm_wMinus_simplicity`, `thm_42`, `omegaWMinus_witness` |
