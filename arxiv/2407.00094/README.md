# Berwald $m$-Kropina Spaces of Arbitrary Signature: Metrizability and Ricci-Flatness

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Sjors Heefer, *"Berwald $m$-Kropina spaces of arbitrary signature: Metrizability and Ricci-flatness"* (`arXiv:2407.00094v2`, DOI [`10.1063/5.0227285`](https://doi.org/10.1063/5.0227285)).

## Source & Attribution

- **Title:** Berwald $m$-Kropina spaces of arbitrary signature: Metrizability and Ricci-flatness
- **Author:** Sjors Heefer
- **Copyright:** Copyright © 2024 the author(s)
- **Source:** [`https://arxiv.org/abs/2407.00094`](https://arxiv.org/abs/2407.00094) (`arXiv:2407.00094v2`), DOI: [`https://doi.org/10.1063/5.0227285`](https://doi.org/10.1063/5.0227285)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer (§5):** This material is provided on an "as-is" basis without warranties or representations of any kind, express or implied.
- **Modifications:** AI-generated Lean 4 adaptation translating and formalizing the mathematical definitions, theorem statements, and proofs from `main_V3__final_arXiv_version_.tex`.
- **Non-endorsement:** No endorsement of this formalization or adaptation by the original author is implied.

## Formalization Notes

- **Example 21, Eq. (41) (`main_V3__final_arXiv_version_.tex:694`, `arXiv:2407.00094v2`):** Eq. (41) prints the transformed $m$-Kropina metric with exponent $(\mathrm{d}\tilde t)^m$, whereas applying the coordinate transformation (Eq. (40)) to Eq. (39) yields $(\mathrm{d}\tilde t)^{-m}$ (and $(\mathrm{d}\tilde t)^m$ fails positive $1$-homogeneity for all $m \neq 0$). In `Papers/arxiv_2407_00094/CosmologicalExample.lean`, `Papers.arxiv_2407_00094.example14_printed_positive_exponent_counterexample` proves both the mismatch with $F$ on the conic domain and the failure of positive $1$-homogeneity for the printed $(\mathrm{d}\tilde t)^m$ formula, while `Papers.arxiv_2407_00094.flrwMKropinaMetric_eq_pullback_minkowskiConstantMKropina` and `Papers.arxiv_2407_00094.example14_deSitter_witness` formalize the corrected $(\mathrm{d}\tilde t)^{-m}$ identity and all downstream flatness/Ricci-flatness claims (note that the Lean identifiers in `CosmologicalExample.lean` use `example14_*` for Example 21).

## Modules

- `Papers.arxiv_2407_00094` (`Papers/arxiv_2407_00094.lean`): top-level umbrella module exporting all paper modules.
- `Papers.arxiv_2407_00094.Metrizability` (`Papers/arxiv_2407_00094/Metrizability.lean`): Sections 2–4 (Lemma 3, §3.1 Berwald condition, Lemma 6, Theorem 7, Proposition 8, Corollaries 9–10, Proposition 13, Corollaries 14–15, Theorem 16, Corollary 17).
- `Papers.arxiv_2407_00094.NullMetrization` (`Papers/arxiv_2407_00094/NullMetrization.lean`): Proposition 12 (local metrizability classification for null $1$-forms).
- `Papers.arxiv_2407_00094.ClosedNullMetrization` (`Papers/arxiv_2407_00094/ClosedNullMetrization.lean`): Proposition 11 (closed null $1$-form specialization and explicit metrization).
- `Papers.arxiv_2407_00094.CosmologicalExample` (`Papers/arxiv_2407_00094/CosmologicalExample.lean`): Example 21 (FLRW cosmological $m$-Kropina spacetime, corrected coordinate pullback identity, and printed-exponent counterexample).
- `Papers.arxiv_2407_00094.RicciFlatCriteria` (`Papers/arxiv_2407_00094/RicciFlatCriteria.lean`): local signature preservation, chart metric pullbacks, and the local Ricci-flatness criterion for $m$-Kropina spaces built from Ricci-flat metrics with parallel $1$-forms.
- `Papers.arxiv_2407_00094.RicciFlat` (`Papers/arxiv_2407_00094/RicciFlat.lean`): Section 5 (Proposition 18, Lemma 19, Corollary 20, Proposition 22, Lemma 23, Proposition 24).

## Paper-to-Lean Correspondence

| Paper Item | Source Label / Location | Lean Declaration(s) |
| :--- | :--- | :--- |
| Definition 1 (conic subbundle) | `main_V3__final_arXiv_version_.tex:221` | `FinslerGeometry.IsConicSubbundle` |
| Definition 2 (Finsler metric) | `def:Finsler_metric` (`:225`) | `FinslerGeometry.IsManifoldFinslerMetric` |
| Lemma 3 | `lem:RicciTensors` (`:292`) | `Papers.arxiv_2407_00094.lemma3_finslerRicciTensor_eq_symmetrization` |
| Definition 4 (metrizable Berwald) | `main_V3__final_arXiv_version_.tex:302` | `FinslerGeometry.IsMetrizableBerwald` |
| Definition 5 (locally metrizable Berwald) | `main_V3__final_arXiv_version_.tex:308` | `FinslerGeometry.IsLocallyMetrizableBerwald` |
| §3.1 Berwald condition | Eqs. (18)–(19) (`:332`) | `Papers.arxiv_2407_00094.berwald_mKropina_iff_existsUnique_berwaldOneForm` |
| Lemma 6 | `lem:ricci_general` (`:371`) | `Papers.arxiv_2407_00094.lemma6_skewAffineRicci_eq` |
| Theorem 7 | `theor:metrizability_main` (`:399`) | `Papers.arxiv_2407_00094.theorem7_localMetrizability_tfae`, `theorem7_localMetrizability_explicit` |
| Proposition 8 | `prop:ab_cc_pre` (`:434`) | `Papers.arxiv_2407_00094.prop8_alphaBeta_berwald_of_parallel` |
| Corollary 9 | `prop:non-nullmetrizable` (`:460`) | `Papers.arxiv_2407_00094.cor9_locallyMetrizable_of_nowhereNull` |
| Corollary 10 | `prop:posdefmetrizable` (`:463`) | `Papers.arxiv_2407_00094.cor10_locallyMetrizable_of_posDef` |
| Proposition 11 | `prop:main_previous` (`:472`) | `Papers.arxiv_2407_00094.prop11_closed_null_metrization`, `prop11_closed_null_metrization_explicit` |
| Proposition 12 | `prop:null_metrization_classification` (`:512`) | `Papers.arxiv_2407_00094.prop12_null_metrization_classification`, `prop12_null_metrization_explicit` |
| Proposition 13 | `prop:globmetr` (`:561`) | `Papers.arxiv_2407_00094.prop13_globallyMetrizable_of_exact` |
| Corollary 14 | `prop:non-nullmetrizable_global` (`:567`) | `Papers.arxiv_2407_00094.cor14_globallyMetrizable_of_nowhereNull` |
| Corollary 15 | `prop:posdefmetrizable_global` (`:573`) | `Papers.arxiv_2407_00094.cor15_globallyMetrizable_of_posDef` |
| Theorem 16 | `theor:metrizability_global` (`:581`) | `Papers.arxiv_2407_00094.theorem16_globalMetrizability_tfae`, `theorem16_globalMetrizability_explicit` |
| Corollary 17 | `main_V3__final_arXiv_version_.tex:597` | `Papers.arxiv_2407_00094.cor17_simplyConnected_metrizability_tfae` |
| Proposition 18 | `prop:Ricci_flat_F` (`:623`) | `Papers.arxiv_2407_00094.prop18_nowhereNull_ricciFlat_iff` |
| Lemma 19 | `lem:EFE_sol_with_parallel_field` (`:638`) | `Papers.arxiv_2407_00094.lemma19_flat_of_ricciFlat_lorentzian_parallel_oneForm`, `lemma19_flat_of_ricciFlat_lorentzian_parallel_vectorField` |
| Corollary 20 | `main_V3__final_arXiv_version_.tex:655` | `Papers.arxiv_2407_00094.cor20_conformallyFlat_of_nowhereNull_ricciFlat` |
| Example 21 | `example` (`:681`) | `Papers.arxiv_2407_00094.flrwMKropinaMetric_*`, `example14_printed_positive_exponent_counterexample`, `example14_deSitter_witness` |
| Proposition 22 | `main_V3__final_arXiv_version_.tex:703` | `Papers.arxiv_2407_00094.prop22_affinelyRicciFlat_iff_locallyMetrizable_and_ricciFlat` |
| Lemma 23 | `lem:coordchange` (`:715`) | `Papers.arxiv_2407_00094.lemma23_ricciFlat_brinkmann_to_harmonic_ppWave` |
| Proposition 24 | `prop:poep` (`:735`) | `Papers.arxiv_2407_00094.prop24_null_locallyMetrizable_ricciFlat_iff`, `prop24_ppWaveWitness4_witness` |
