# Formalization of `arXiv:2405.20264v2`: *Transmission of multiple pathogens across species*

Formalization in Lean 4 (`v4.36.0`, `module` system) of Clotilde Djuikem and Julien Arino, *"Transmission of multiple pathogens across species"* (`arXiv:2405.20264v2`, DOI `10.1007/s11538-025-01469-3`). All declarations live in `namespace Papers.arxiv_2405_20264` and depend only on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

> **Scope & Refutation Notice**: Every sound definition, deterministic stability theorem, stochastic extinction/outbreak result, and constructive counterexample in `arXiv:2405.20264v2` is formally verified in Lean 4 under standard Lean axioms. Section 5 **Conjecture 5 (`conj:exist-mixed-EP`, `main.tex:1422-1425`) is false as stated** under the standing assumptions and is formally refuted via `Papers.arxiv_2405_20264.not_existsMixedEquilibriumConjecture` (see [`## Refuted Key Results`](#refuted-key-results) and [Formalization Notes](#formalization-notes)). Empirical/illustrative numerical plots in Sections 3–4 are non-theorem visualizations.

---

## Source & Attribution

- **Title**: *Transmission of multiple pathogens across species*
- **Author(s)**: Clotilde Djuikem, Julien Arino
- **Copyright**: Copyright © 2025 Clotilde Djuikem, Julien Arino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.20264 (`arXiv:2405.20264v2`); DOI: https://doi.org/10.1007/s11538-025-01469-3; arXiv q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Refuted Key Results

- **Section 5 Conjecture 5 (`conj:exist-mixed-EP`, `main.tex:1422-1425`, `arXiv:2405.20264v2`)**: Formally disproved under all standing hypotheses by `Papers.arxiv_2405_20264.not_existsMixedEquilibriumConjecture` in [`DiscussionConjecture.lean`](Papers/arxiv_2405_20264/DiscussionConjecture.lean) (proved under standard Lean axioms only; non-vacuity witness `conjecture1_standing_hypotheses_nonvacuous`, counterexample `mixedEquilibrium_one_species_counterexample`, exclusion mechanism `singleSpecies_competitive_exclusion`; see [Formalization Notes](#formalization-notes)).

Downstream results not formalized (depend on refuted Conjecture 5): None (no subsequent results in `arXiv:2405.20264v2` depend on Conjecture 5).

---

## Canonical Upstream Foundation

Rather than redeveloping ODE existence/stability, Perron–Frobenius theory, or multitype branching processes locally, this formalization states its theorems directly on canonical shared carriers:

- ODE flow, invariance, local/global asymptotic stability, instability, and Lyapunov comparisons: `PaperLib.Analysis.ODE.{AutonomousFlow,Compartmental,CompactExit,PlanarEquilibrium,LocalStability,SpectralInstability,LyapunovComparison,RouthHurwitz}` and `PaperLib.Analysis.LinearInstability.Basic`.
- Metzler, nonsingular M-matrix, small-gain Perron weights, and Perron–Frobenius foundations: `PaperLib.LinearAlgebra.Matrix.{Metzler,MMatrix,MMatrixInverse,SmallGain,PerronReducible}` and `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative`.
- Multitype branching process substitution measures and minimal extinction fixed points: `PaperLib.Probability.GeneratingFunction.OffspringFixedPoint` and `PaperLib.Probability.BranchingProcess.{MultitypeSubstitution,MultitypeLimit}`.

---

## Module Map (`Papers.arxiv_2405_20264`)

| Module | Paper Section | Key Declarations & Results |
| :--- | :--- | :--- |
| [`../arxiv_2405_20264.lean`](Papers/arxiv_2405_20264/) | Barrel | Root `public import` aggregator of all 18 leaf modules. |
| [`Defs.lean`](Papers/arxiv_2405_20264/Defs.lean) | §§2.1–2.5 | `CompIdx`, `InfIdx`, `NonInfIdx`, `ModelParams`, `slirVecField`, `omegaSet`, `dfeState`, `GMatrix`, `WMatrix`, `BvMatrix`, `R0v`, `R0`, `R0pv`, `ctmcRate`, `bpaEventPMF`, `bpaOffspring`, `bpaPGF`. |
| [`NGMAnalysis.lean`](Papers/arxiv_2405_20264/NGMAnalysis.lean) | §2.3, App. A | `WInvMatrix_eq_inv`, `R0_eq_sup_R0v`, `R0v_eq_sup_R0pv_of_decoupled`, `R0pv_le_R0v`, `R0v_le_R0`, `appendixA_block_diag_counterexample`. |
| [`DFEJacobian.lean`](Papers/arxiv_2405_20264/DFEJacobian.lean) | §2.3–2.4 | `dfeJacobian`, `contDiff_slirVecField`, `hasFDerivAt_slirVecField_dfe`, `posRightWeight`, `posLeftWeight`. |
| [`LocalStability.lean`](Papers/arxiv_2405_20264/LocalStability.lean) | §2.4 (Lem. 1) | `dfe_isLocallyAsymptoticallyStable_of_R0_lt_one`, `dfe_not_isLyapunovStable_of_one_lt_R0`, `lemma1_las_multi_species`. |
| [`GlobalStability.lean`](Papers/arxiv_2405_20264/GlobalStability.lean) | §2.4, App. B (Thm. 2) | `isCompact_omegaSet`, `isPositivelyInvariant_omegaSet`, `existsUnique_globalForwardODESol_omegaSet`, `omegaSet_dissipative`, `theorem2_gas_R0`. |
| [`CTMCDrift.lean`](Papers/arxiv_2405_20264/CTMCDrift.lean) | §2.4 (Table 2) | `ctmcRate_expectedDrift`, `literalTable1Rate_expectedDrift_I`, `literalTable1Rate_drift_counterexample`. |
| [`BranchingExtinction.lean`](Papers/arxiv_2405_20264/BranchingExtinction.lean) | §2.5 (`eq:prob-ext-gen2`) | `canonicalSubstProcess_prod_pow_integral`, `canonicalSubstProcess_extinction_prob_eq`, `bpa_extinction_prob_eq`. |
| [`BranchingThreshold.lean`](Papers/arxiv_2405_20264/BranchingThreshold.lean) | §2.5 (Repaired Thm. 3) | `bpaPGF_fixedPt_pos`, `bpa_extinction_eq_one_of_R0_le_one`, `bpa_extinction_lt_one_of_one_lt_R0`, `bpa_extinction_prob_lt_one_of_pos_init`, `bpa_unique_fixedPt_of_forall_supercritical_isIrreducible`. |
| [`BranchingErrata.lean`](Papers/arxiv_2405_20264/BranchingErrata.lean) | §2.5 errata | `literalLambda_ne_trueLambda_witness`, `not_literal_th3_strict_lt_one_witness`, `not_literal_th3_unique_witness`. |
| [`TwoSpeciesOnePathogen.lean`](Papers/arxiv_2405_20264/TwoSpeciesOnePathogen.lean) | §§3.1–3.2 (IHN) | `R0_eq_R0v_twoSpeciesOnePathogen`, `R0_twoSpeciesOnePathogen_expanded`, `ihn_fixedPt_iff`, `literal_ihn_eq_counterexample`, `ihn_extinction_outbreak`. |
| [`WildToFarmVHS.lean`](Papers/arxiv_2405_20264/WildToFarmVHS.lean) | §§3.3–3.4 (WtF, VHS) | `wildToFarm_extinctionFixedPt`, `wildToFarm_four_regimes`, `wildToFarm_extinction_outbreak`, `vhs_extinctionFixedPt`, `vhs_extinction_outbreak`, plus five literal errata witnesses. |
| [`IntroductionModel.lean`](Papers/arxiv_2405_20264/IntroductionModel.lean) | §3.5 (`P₁⋆ → P₂`) | `introModelVecField_eq_slirVecField`, `introModel_isPositivelyInvariant_omega`, `introModel_existsUnique_globalForward`, `speciesTwoEndemicI2_isUniquePosRoot`, `introModel_unique_equilibrium`. |
| [`TwoSpeciesTwoPathogens.lean`](Papers/arxiv_2405_20264/TwoSpeciesTwoPathogens.lean) | §§4.1–4.2 (2P2V) | `restrictPathogen`, `R0_twoSpeciesTwoPathogens_expanded`, `hasFDerivAt_bpaPGF_2p2v`, `bpa_2p2v_extinction_outbreak`, plus four Section 4.2 errata witnesses. |
| [`Pathogen2Boundary.lean`](Papers/arxiv_2405_20264/Pathogen2Boundary.lean) | §4.1 (`R₀ = 1`, Case A) | `dfe_not_isLyapunovStable_at_R0_eq_one_witness`, `R0v_one_le_one_bounds`, `p2CaseA_stable_and_tendsto`. |
| [`Pathogen2BoundaryReducible.lean`](Papers/arxiv_2405_20264/Pathogen2BoundaryReducible.lean) | §4.1 (Cases B/C) | `p2CaseB_stable_and_tendsto`, `p2CaseC_stable_and_tendsto`, `pathogen2_lyapunovStable_omegaSet_of_le_one`, `pathogen2_tendsto_zero_omegaSet_of_le_one`, `subsystem_2p1v_omegaSet_gas_of_le_one`. |
| [`Pathogen1Endemic.lean`](Papers/arxiv_2405_20264/Pathogen1Endemic.lean) | §4.1 (Thm. 4, `0 ≤ β`) | `R0pv_lt_det_one_sub_BvMatrix`, `exists_pathogen1_endemic_equilibrium` (general coupled, cross-species, unidirectional, and decoupled `0 ≤ β` existence). |
| [`MixedEquilibrium.lean`](Papers/arxiv_2405_20264/MixedEquilibrium.lean) | §4.1, App. D (Thm. 4) | `existsUnique_pos_gamma1_gamma2_zero`, `exists_mixedEquilibrium_2p2v`, `theorem4_mixed_equilibrium`, `theorem4_subscript_conflation_witness`, `appendixD_tangent_sign_erratum_witness`. |
| [`DiscussionConjecture.lean`](Papers/arxiv_2405_20264/DiscussionConjecture.lean) | §5 (Conjecture 5) | `singleSpecies_competitive_exclusion`, `IsMixedEquilibrium`, `IsUnstableMixedEquilibrium`, `ExistsMixedEquilibriumConjecture`, `conjecture1_standing_hypotheses_nonvacuous`, `mixedEquilibrium_one_species_counterexample`, `not_existsMixedEquilibriumConjecture`. |

## Formalization Notes

This document records discrepancies between the compiled LaTeX source of Clotilde Djuikem and Julien Arino, *"Transmission of multiple pathogens across species"* (`arXiv:2405.20264v2`, DOI `10.1007/s11538-025-01469-3`), and the formal proofs verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Refuted Key Result: Section 5 Conjecture 5 (`conj:exist-mixed-EP`, `main.tex:1422-1425`)

- **Compiled statement (`main.tex:1422-1425`, `arXiv:2405.20264v2`)**: For every `P, V ≥ 1` and threshold `1 ≤ k < V` with `R_0^a < 1` for `a < k` and `R_0^e > 1` for `e ≥ k`, System `(1)` admits an unstable mixed equilibrium in which pathogens `< k` are absent and pathogens `≥ k` are present at an endemic level.
- **Discrepancy**: For a single host species (`P = 1`), steady-state equations force `R_0^v * S_0 = S_0^0` whenever `I_{0v} ≠ 0`, so two pathogens with `R_0^{e_1} ≠ R_0^{e_2}` cannot coexist at equilibrium (competitive exclusion).
- **Formalized results (`Papers.arxiv_2405_20264`)**:
  - Disproof: `Papers.arxiv_2405_20264.not_existsMixedEquilibriumConjecture` (`DiscussionConjecture.lean`) for `P = 1, V = 3, k = 1`.
  - Standing-hypothesis non-vacuity: `Papers.arxiv_2405_20264.conjecture1_standing_hypotheses_nonvacuous` (`DiscussionConjecture.lean`).
  - Concrete counterexample and exclusion mechanism: `Papers.arxiv_2405_20264.mixedEquilibrium_one_species_counterexample` and `Papers.arxiv_2405_20264.singleSpecies_competitive_exclusion` (`DiscussionConjecture.lean`).
- **Omitted downstream claims**: None (no downstream claim in `arXiv:2405.20264v2` depends on Conjecture 5).

---

### 2. Table 2 Recovery Transition (`main.tex:390`)

- **Compiled statement (`main.tex:390`, `arXiv:2405.20264v2`)**: The recovery event in Table 2 is printed as `I_{pv} → I_{pv} + 1, R_p → R_p + 1` instead of `I_{pv} → I_{pv} - 1, R_p → R_p + 1`.
- **Discrepancy**: Using `I_{pv} + 1` gives an extra `+2 γ_{pv} I_{pv}` contribution to the expected drift of `I_{pv}`, breaking exact mean-field agreement with the SLIR ODE.
- **Formalized results**:
  - Witness: `Papers.arxiv_2405_20264.literalTable1Rate_drift_counterexample` and `Papers.arxiv_2405_20264.literalTable1Rate_expectedDrift_I` (`CTMCDrift.lean`).
  - Repaired expected-drift identity: `Papers.arxiv_2405_20264.ctmcRate_expectedDrift` (`CTMCDrift.lean`).

---

### 3. Normalizing Rate `Λ_{pv}` (`main.tex:467`)

- **Compiled statement (`main.tex:467`, `arXiv:2405.20264v2`)**: Defines `Λ_{pv} = γ_{pv} + d_p + ∑_q β_{pqv} S_q^0`.
- **Discrepancy**: Transmission from `I_{pv}` to susceptible species `q` occurs at rate `β_{qpv} S_q^0`, not `β_{pqv} S_q^0`. Under asymmetric transmission (`β_{010} ≠ β_{100}`), the literal PGF evaluates away from `1` at `u = 1`.
- **Formalized results**:
  - Witness: `Papers.arxiv_2405_20264.literalLambda_ne_trueLambda_witness` (`BranchingErrata.lean`).
  - Sharp formulation: `Papers.arxiv_2405_20264.trueLambda` and `Papers.arxiv_2405_20264.bpaPGF` (`Defs.lean`).

---

### 4. Theorem 3 Existence and Uniqueness Hypotheses (`th:exists-q-multi-pv`, `main.tex:486, 500`)

- **Compiled statement (`main.tex:486, 500`, `arXiv:2405.20264v2`)**: Claims that whenever `R_0 > 1`, the PGF has a unique fixed point `q ∈ (0, 1)^{2PV}` satisfying strict componentwise inequalities `0 < q < 1`.
- **Discrepancy**:
  1. When `R_0 > 1` holds globally (`R_0 = max_v R_0^v > 1`) while some pathogen block `v` has `R_0^v ≤ 1`, every extinction fixed point satisfies `q_{pv}^ℓ = q_{pv}^i = 1` on block `v`, so no fixed point lies strictly in `(0, 1)^{2PV}`.
  2. When host species decouple (reducible `B_v`) with multiple supercritical blocks, `[0, 1]^{2PV} \ {1}` contains multiple distinct fixed points (with `1` on individual decoupled blocks).
- **Formalized results**:
  - Witnesses: `Papers.arxiv_2405_20264.not_literal_th3_strict_lt_one_witness` and `Papers.arxiv_2405_20264.not_literal_th3_unique_witness` (`BranchingErrata.lean`).
  - Repaired threshold and uniqueness theorems: `Papers.arxiv_2405_20264.bpa_extinction_lt_one_of_one_lt_R0`, `Papers.arxiv_2405_20264.bpa_extinction_prob_lt_one_of_pos_init`, and `Papers.arxiv_2405_20264.bpa_unique_fixedPt_of_forall_supercritical_isIrreducible` (`BranchingThreshold.lean`).

---

### 5. Section 3.2 IHN Fixed-Point Equations (`main.tex:771-772`)

- **Compiled statement (`main.tex:771-772`, `arXiv:2405.20264v2`)**: Writes `β_{11} S_2^0` and `β_{22} S_1^0` in place of `β_{21} S_2^0` and `β_{12} S_1^0` and omits the incubation progression factors `ε_i / (ε_i + d_i)` in the coupled quadratics for `(z_3, z_4)`.
- **Formalized results**:
  - Witness: `Papers.arxiv_2405_20264.literal_ihn_eq_counterexample` (`TwoSpeciesOnePathogen.lean`).
  - Repaired fixed-point characterization and threshold theorem: `Papers.arxiv_2405_20264.ihn_fixedPt_iff` and `Papers.arxiv_2405_20264.ihn_extinction_outbreak` (`TwoSpeciesOnePathogen.lean`).

---

### 6. Section 3.3 Wild-to-Farm Formulas and Omitted Regimes (`main.tex:915-922, 944, 950-951`)

- **Compiled statements (`main.tex:915-922, 944, 950-951`, `arXiv:2405.20264v2`)**:
  1. `main.tex:915-920` swaps `z_3` and `z_4` (putting `z_3 = 1/R_{01}` instead of `z_4 = min(1, 1/R_{02})`, since `β_{12} = 0` decouples species 1 from species 2).
  2. `main.tex:922` uses `d_1` in place of `d_2` in the denominator of `R_{02}`.
  3. `main.tex:944` omits `R_{02}` from the quadratic root denominator `2 R_{02}`.
  4. `main.tex:950-951` omits the mixed regimes `R_{01} ≤ 1 < R_{02}` and `R_{01} > 1 ≥ R_{02}`.
- **Formalized results**:
  - Witnesses: `Papers.arxiv_2405_20264.literal_wildToFarm_eq_counterexample`, `literal_wildToFarm_R02_counterexample`, `literal_wildToFarm_z4_counterexample`, and `literal_wildToFarm_boundary_counterexample` (`WildToFarmVHS.lean`).
  - Complete four-regime characterization: `Papers.arxiv_2405_20264.wildToFarm_four_regimes` and `Papers.arxiv_2405_20264.wildToFarm_extinction_outbreak` (`WildToFarmVHS.lean`).

---

### 7. Section 3.4 VHS Fixed-Point Equation (`main.tex:1037, 1050`)

- **Compiled statement (`main.tex:1037, 1050`, `arXiv:2405.20264v2`)**: States `β_{21} S_1^0 z_1 z_4 + γ_2 + d_2 = (β_{21} S_1^0 + γ_2 + d_2) z_4` and `z_4 = 1 / (c + 1)`.
- **Discrepancy**: With `β_{12} = β_{22} = 0`, species 2 infects neither species, so the true branching-process equation gives `z_2 = z_4 = 1`.
- **Formalized results**:
  - Witness: `Papers.arxiv_2405_20264.literal_vhs_eq_counterexample` (`WildToFarmVHS.lean`).
  - Repaired vector and outbreak theorem: `Papers.arxiv_2405_20264.vhs_extinctionFixedPt` and `Papers.arxiv_2405_20264.vhs_extinction_outbreak` (`WildToFarmVHS.lean`).

---

### 8. Section 4.1 Theorem 4 (`th:exist-mixed-EP`, `main.tex:1321-1326`) and Appendix D (`main.tex:1690, 1779, 1807`)

- **Compiled statements (`main.tex:1321-1326, 1690, 1779, 1807`, `arXiv:2405.20264v2`)**:
  1. `main.tex:1322, 1690` states hypotheses in terms of `R_{01}` and `R_{02}` rather than the per-pathogen spectral thresholds `R_0^1` and `R_0^2` (even when single-species `R_{0p}^v < 1`, cross-species coupling can make `R_0^2 > 1` and destabilize the pathogen-2-free manifold).
  2. `main.tex:1779, 1807` writes `R_{02} < 1` (reversing the `Γ_2` intercept and `T_2(0,0)` horizontal-sign inequality when `1 < R_{0,1}^0` yet `R_0^2 < 1`).
  3. Unconstrained `ℝ^4` Lyapunov stability of the DFE fails at the critical boundary `R_0 = 1`, whereas stability and global attractivity hold relative to the nonnegative biologically feasible domain `omegaSet`.
- **Formalized results**:
  - Witnesses: `Papers.arxiv_2405_20264.theorem4_subscript_conflation_witness` and `Papers.arxiv_2405_20264.appendixD_tangent_sign_erratum_witness` (`MixedEquilibrium.lean`), plus `Papers.arxiv_2405_20264.dfe_not_isLyapunovStable_at_R0_eq_one_witness` (`Pathogen2Boundary.lean`).
  - Sharp general theorem covering `R_0^1 > 1`, all `R_0^2 ≤ 1`, and all `β ≥ 0`: `Papers.arxiv_2405_20264.theorem4_mixed_equilibrium` (`MixedEquilibrium.lean`), backed by `exists_pathogen1_endemic_equilibrium` (`Pathogen1Endemic.lean`), `p2CaseA_stable_and_tendsto` (`Pathogen2Boundary.lean`), and `subsystem_2p1v_omegaSet_gas_of_le_one` (`Pathogen2BoundaryReducible.lean`), with Appendix D's strict-interior conic-section refinement `exists_mixedEquilibrium_2p2v` under `β_{qr0} > 0` (`MixedEquilibrium.lean`).

---

### 9. Section 4.2 2P2V Branching Process Equations (`main.tex:1331-1380`)

- **Compiled statements (`main.tex:1331-1380`, `arXiv:2405.20264v2`)**:
  1. The 8-tuple listing repeats `u_{21}^i` and `f_{21}^i` while omitting `u_{12}^i` and `f_{12}^i`.
  2. The infectious generating-function component `f_{pv}^i(u)` evaluates `u_{pv}^ℓ` inside the sum over species instead of `u_{qv}^ℓ`.
  3. The Jacobian blocks `M_{21}` and `M_{22}` swap off-diagonal `β` indices.
- **Formalized results**:
  - Witnesses: `Papers.arxiv_2405_20264.literal2p2vTupleIdx_erratum_witness`, `literal2p2vF_inr_erratum_witness`, `literal2p2vM21_erratum_witness`, and `literal2p2vM22_erratum_witness` (`TwoSpeciesTwoPathogens.lean`).
  - Sharp Jacobian and outbreak theorem: `Papers.arxiv_2405_20264.hasFDerivAt_bpaPGF_2p2v` and `Papers.arxiv_2405_20264.bpa_2p2v_extinction_outbreak` (`TwoSpeciesTwoPathogens.lean`).

---

### 10. Appendix A Normal-Form Block Diagonalizations (`eq:A22-block-diag-form`, `eq:DF_block`, `main.tex:1478-1495`)

- **Compiled statements (`main.tex:1478-1495`, `arXiv:2405.20264v2`, with `eq:DF` at `main.tex:1635-1653`)**: Claims that coordinate permutations conjugate `A_{22}` (`G - W`) and `DF(u)` to `2 × 2` block-diagonal forms with isolated `(p, v)` blocks.
- **Discrepancy**: Cross-species transmission couples `(p, v)` and `(q, v)` for `p ≠ q`, so permutation similarity preserves `tr(M^2)` whereas the literal block-diagonal matrices omit off-diagonal species couplings and have strictly different `tr(M^2)`.
- **Formalized results**:
  - Counterexample: `Papers.arxiv_2405_20264.appendixA_block_diag_counterexample` (`NGMAnalysis.lean`).
