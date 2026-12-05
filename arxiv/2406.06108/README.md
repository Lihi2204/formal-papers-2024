# The TPTP Format for Interpretations (`arXiv:2406.06108`)

Lean 4 formalization of the semantic definitions, interpretation-formula representations, SZS
model-extension properties, splitting/compaction equivalences, and model-verification soundness and
completeness theorems from *"The TPTP Format for Interpretations"* (`arXiv:2406.06108`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero custom axioms.

## Source & Attribution

- **Title**: *The TPTP Format for Interpretations*
- **Author(s)**: Geoff Sutcliffe, Alexander Steen, Pascal Fontaine, Lydia Kondylidou
- **Copyright**: Copyright © 2024 Geoff Sutcliffe, Alexander Steen, Pascal Fontaine, Lydia Kondylidou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06108 (`arXiv:2406.06108`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source preprint (`main.tex`) is a specification and semantic
methodology paper for TPTP interpretation formats (with no formal `\begin{theorem}` environments
and with external `Examples/*` listings and PDF figures omitted from the source archive). All
formal logical definitions, semantic equivalences, and verification soundness/completeness claims
stated in prose across Sections 2–4 are formalized faithfully inside
`namespace Papers.arxiv_2406_06108`, together with unconditional non-degenerate witnesses modeled
on the paper's concrete examples (`FOF_Finite.s`, `TFF_Finite_Separate.s`, `TFF_Infinite.s`,
`THF_Finite.s`, and `NXF_Finite-Finite-Global.s`).

### Module Map & Source Correspondence

| Module | Source section (`main.tex`) | Key formalized declarations |
| :--- | :--- | :--- |
| `SZSModelExtending.lean` | §2.3 (`L375-385`), §2.4 (`L391-410`) | `IsCountermodel`, `ModelExtending` (`MEX`), `modelExtending_iff_entails`, `ModelExtending.refl`, `ModelExtending.comp`, `modelExtending_add_consequences`, `modelExtending_of_interp_entails`, `modelExtending_skolem1`, `szs_modelExtending_nonvacuity` |
| `FOFTarskian.lean` | §2.4.1–2.4.2 (`L429-444`, `L491-496`), §3.1 (`L558-592`), §3.5 (`L788-840`), §3.6 (`L842-852`) | `fofInterpretationTheory`, `fofCoarseSentence`, `fofMediumTheory`, `fofFineTheory`, `fofInterpretationTheory_equiv`, `fofInterpretationTheory_isComplete`, `fof_eval_proved_iff`, `fof_eval_disproved_iff`, `fof_verification_sound_and_complete`, `fof_interpretation_modelExtending`, `fof_coarse_iff_medium_models`, `fof_medium_iff_fine_models`, `fof_compaction_equiv`, `fof_grade_example_witness` |
| `HerbrandSaturation.lean` | §2.2 (`L273-309`), §2.4.1 (`L445-457`), §3.7 (`L854-869`) | `HerbrandUniverse`, `IsHerbrandStructure`, `HerbrandModels`, `IsSaturationOf`, `herbrand_realize_closedTerm`, `herbrandModels_empty`, `herbrandModels_eq_of_isSaturationOf`, `modelExtending_of_isSaturationOf`, `hi_eval_proved_true_in_all_herbrand`, `hi_eval_disproved_false_in_some_herbrand`, `hi_verification_sound`, `hi_disproved_without_herbrand_model_counterexample`, `herbrand_saturation_nonvacuity` |
| `TFFManySorted.lean` | §2.4.2 (`L500-503`), §3.2 (`L594-625`), §3.3 (`L627-718`), §3.4 (`L721-786`) | `MSSignature`, `MSStructure`, `MSEquiv`, `MSFormula`, `MSSigHom`, `tffReusedInterpTheory`, `tffReused_verification_sound_and_complete`, `tffSeparateInterpTheory`, `tffSeparate_promotion_bijective`, `tffSeparate_verification_sound_and_complete`, `tff_reused_iff_separate_entails`, `tffInfiniteInterpTheory`, `tffInfinite_domain_to_problem_equiv`, `tffInfinite_verification_sound_and_complete`, `tff_garfield_finite_witness`, `tff_peano_infinite_witness` |
| `THFHenkin.lean` | §2.2 (`L247`), §2.4.2 (`L500-501`), §3.3 (`L654-718`) | `SimpleType`, `HOSignature`, `FullTypeHierarchy`, `liftTypeEquiv`, `HenkinFrame`, `standardFrame`, `HenkinModel`, `HenkinEquiv`, `HOTerm`, `HOSigHom`, `thfSeparateInterpTheory`, `thfSeparate_base_bijective`, `thfSeparate_categoricity`, `thfSeparate_verification_sound_and_complete`, `thf_coffee_syrup_witness` |
| `KripkeModal.lean` | §2.2 (`L314-332`), §4 (`L895-1180`) | `FOKripkeModel`, `FOKripkeEquiv`, `ModalFOFormula`, `IsKripkeCountermodel`, `modal_diamond_dual`, `embedModalFormula`, `embedGlobal`, `embedLocal`, `kripke_embedding_faithful`, `kripkeInterpTheory`, `kripke_split_equiv`, `kripke_compaction_constant_domains_equiv`, `kripkeInterp_categoricity`, `kripke_verification_sound_and_complete`, `kripke_logic_underspecification`, `kripke_underspecification_witness`, `nxf3Accessible_serial_not_refl`, `kripke_nxf_three_world_witness` |

## Upstream Declarations Reused

- **`Mathlib.ModelTheory.*`**: `FirstOrder.Language`, `FirstOrder.Language.Structure`,
  `FirstOrder.Language.Equiv`, `FirstOrder.Language.Term`, `FirstOrder.Language.Formula`,
  `FirstOrder.Language.Sentence`, `FirstOrder.Language.Theory`, `FirstOrder.Language.LHom`,
  `FirstOrder.Language.LHom.reduct`, `FirstOrder.Language.withConstants`,
  `FirstOrder.Language.skolem₁` (`Mathlib.ModelTheory.Skolem`), and
  `FirstOrder.Language.Theory.IsComplete` (`Mathlib.ModelTheory.Satisfiability`).
- **`Cslib.Logics.Modal.*`**: `Cslib.Frame.ofRelation`, `Cslib.Logic.Modal.τUnimodal`,
  `Cslib.Logic.Modal.Satisfies`, and `Cslib.Logic.Modal.Unimodal.{Model, K, T, S4, S5, k_subset_t}`
  (`Cslib.Logics.Modal.Unimodal.Cube`).

## Formalization Notes

- **Herbrand HI-formula disproof requires existence of a Herbrand model (`main.tex:445-457`,
  `arXiv:2406.06108`)**: Section 2.4.1 states that if a formula can be disproved from a set of
  HI-formulae `H`, then it is false in some Herbrand interpretation determined by `H` (noting in the
  attached footnote that the soundness of HI-formula verification is debated). In first-order logic
  with equality, mere classical satisfiability of `H` does not guarantee that `H` admits a Herbrand
  model: `Papers.arxiv_2406_06108.hi_disproved_without_herbrand_model_counterexample` proves
  (under standard Lean axioms) on a language with one constant `c` that `H = {¬ ∀ x, x = c}` is
  classically satisfiable (in `Bool`) and classically disproves `∀ x, x = c`, yet
  `HerbrandModels H = ∅`, so no Herbrand model of `H` exists to falsify `∀ x, x = c`. Adding the
  sharp hypothesis `(HerbrandModels H).Nonempty` yields the proved soundness theorem
  `Papers.arxiv_2406_06108.hi_eval_disproved_false_in_some_herbrand` (whereas positive proof
  evaluation `Papers.arxiv_2406_06108.hi_eval_proved_true_in_all_herbrand` holds unconditionally).
