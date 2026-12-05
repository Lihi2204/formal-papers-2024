# Quantum-Inspired Genetic Algorithm for Designing Planar Multilayer Photonic Structure (`arXiv:2405.05982`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, equations, lookup rules,
and structural properties in Zhihao Xu, Wenjie Shang, Seongmin Kim, Alexandria Bobbitt,
Eungkyu Lee, and Tengfei Luo, *Quantum-Inspired Genetic Algorithm for Designing Planar
Multilayer Photonic Structure* (`arXiv:2405.05982`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms.

## Source & Attribution

- **Title**: *Quantum-Inspired Genetic Algorithm for Designing Planar Multilayer Photonic Structure*
- **Author(s)**: Zhihao Xu, Wenjie Shang, Seongmin Kim, Alexandria Bobbitt, Eungkyu Lee, Tengfei Luo
- **Copyright**: Copyright © 2024 Zhihao Xu, Wenjie Shang, Seongmin Kim, Alexandria Bobbitt, Eungkyu Lee, Tengfei Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.05982 (`arXiv:2405.05982`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source preprint (`arXiv:2405.05982`) presents an applied quantum-inspired genetic algorithm
(QGA) paired with a Random Forest (RF) active-learning surrogate for designing planar multilayer
(PML) transparent radiative coolers (TRCs), without formal theorem/proof environments. This
formalization captures every mathematical equation (Eqs. (1)–(11) and Eq. (S1)), Table 1,
Supplementary Table 1, and their governing mathematical properties under standard Lean axioms:

- **Formalized in Lean 4**: single-qubit states, `n`-qubit quantum registers and product-state
  chromosomes with Born-rule measurement marginals, the `R_y(θ)`, Pauli-`X`, and Hadamard `H`
  quantum gates, the adaptive angle decay schedule, Table 1's rotation lookup rule and
  target-bit probability monotonicity, multi-iteration initialization and weighting factor
  analysis, the four-material `2N`-bit PML encoding and `4^N` search space, the Lebesgue
  interval-integral Figure-of-Merit (Eq. (S1)) and fitness `f = -100 * FOM`, lossless `2 × 2`
  Abeles transfer-matrix energy conservation (`R + T = 1` yielding `0 ≤ FOM ≤ 10`), Random
  Forest ensemble averaging via the Krogh–Vedelsby ambiguity decomposition, active-learning
  dataset growth accounting, and Supplementary Table 1 evaluation counts.
- **Outside mathematical proof scope**: numerical optimization trajectories (Figs. 3–7),
  D-Wave Advantage System 4.1 quantum annealing hardware runs (Supplementary Note 3),
  RF vs. Factorization Machine empirical RMSE benchmarks (Fig. 6), and U.S. building cooling
  simulations via EnergyPlus (Fig. 8).

## Modules & Correspondence

All declarations live inside `namespace Papers.arxiv_2405_05982` and are exported via
`Papers/arxiv_2405_05982.lean`. Upstream canonical carriers are reused directly from
`CslibFrontier` (`Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`,
`Cslib.Quantum.measure`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.pauliX`,
`Cslib.Quantum.Gate.not`, `Cslib.Quantum.Gate.hadamardMatrix`, `Cslib.Quantum.Gate.hadamard`),
`TauCeti` (`Matrix.SpecialLinearGroup.rotation`), `PaperLib` (`Matrix.pauliXFin`), and
`Mathlib` (`intervalIntegral`, `Matrix.unitaryGroup`, `PMF`).

| Source item (`paper.md`) | Module | Key Lean declarations (`Papers.arxiv_2405_05982.*`) |
| :--- | :--- | :--- |
| Eq. (1) `R_y(θ)` gate (`paper.md:39–42`) | `QuantumGates.lean` | `ryReal`, `ryMatrix`, `ryGate`, `ryReal_apply`, `det_ryReal`, `ryReal_mul`, `ryMatrix_mem_unitaryGroup`, `ryGate_mul`, `ryGate_inv` |
| Eq. (2) Qubit update (`paper.md:45–58`) | `QuantumGates.lean` | `RealQubit.rotateY`, `QubitState.rotateY`, `RealQubit.rotateY_eq_mulVec`, `QubitState.toQubits_rotateY`, `QuantumChromosome.placedGate_ryGate_eval` |
| Eq. (3) Adaptive angle (`paper.md:62–66, 169`) | `RotationStrategy.lean` | `adaptiveAngle`, `adaptiveAngle_zero`, `adaptiveAngle_end`, `adaptiveAngle_step`, `adaptiveAngle_strictAnti`, `adaptiveAngle_mem_Icc`, `adaptiveAngle_benchmark6_bounds` |
| Table 1 Rotation lookup (`paper.md:71–89`) | `RotationStrategy.lean` | `targetBit`, `table1Magnitude`, `table1Direction`, `table1Angle`, `table1Direction_eq_of_ne`, `table1_fixed_of_eq`, `table1_fixed_at_ketOne`, `table1_fixed_at_ketZero`, `table1_increases_target_one_prob`, `table1_increases_target_zero_prob`, `table1_clockwise_discrepancy_witness` |
| Eq. (4) Pauli-`X` mutation (`paper.md:94–103`) | `QuantumGates.lean` | `RealQubit.mutateX`, `QubitState.mutateX`, `RealQubit.mutateX_eq_pauliXFin_mulVec`, `QubitState.mutateX_amp_eq_pauliX_mulVec`, `QubitState.toQubits_mutateX`, `pauliXFin_conj_ryReal`, `RealQubit.mutateX_rotateY` |
| Eq. (5) Initialization (`paper.md:107–121`) | `RotationStrategy.lean` | `initQubitZero`, `initQubitZero_b_sq`, `initQubitZero_a_sq`, `initQubitZero_prob_bias`, `rawInitPair`, `rawInitPair_norm_sq`, `rawInitPair_norm_sq_lt_one`, `rawInitPair_zero_witness`, `normalizedInitQubit`, `rawInitPair_norm_sq_pos` |
| Eq. (6) Hadamard gate (`paper.md:122–133`) | `QuantumGates.lean` | `uniformRealQubit`, `uniformQubit`, `hadamardMatrix_mulVec_ketZero`, `hadamard_eval_ketZero`, `measureProb_uniformQubit_false`, `measureProb_uniformQubit_true` |
| Eq. (7) Weight `w_p` (`paper.md:136–140`) | `RotationStrategy.lean` | `weightFactor`, `weightFactor_eq_half`, `weightFactor_lt_half_of_pos`, `weightFactor_gt_half_of_neg_fitness`, `weightFactor_benchmark_discrepancy`, `weightFactorFromFOM`, `weightFactorFromFOM_bounds`, `weightFactorFromFOM_lt_half`, `weightFactorFromFOM_eq_inverted_fitness` |
| Eqs. (8)–(11) Qubits & chromosomes (`paper.md:241–267`) | `QuantumGates.lean` | `QubitState`, `RealQubit`, `QuantumRegister`, `QuantumChromosome`, `RealChromosome`, `QubitState.toQubits_eq_superposition`, `card_registerBasis`, `register_superposition`, `register_norm_sq_sum`, `QuantumChromosome.norm_toQubits`, `QuantumChromosome.measure_apply`, `QuantumChromosome.measureProb_bit_false`, `QuantumChromosome.measureProb_bit_true` |
| PML `2N`-bit encoding & `4^N` search (`paper.md:157–169, 189`) | `PhotonicFOM.lean` | `Material`, `PMLStructure`, `materialEquivBits`, `pmlEquivBinary`, `card_material`, `card_pmlStructure`, `card_pmlStructure_eq_two_pow`, `card_pmlStructure_six`, `optimalPML6`, `pmlEquivBinary_optimalPML6` |
| Eq. (S1) FOM & fitness `f = -100 * FOM` (`paper.md:35, 369–378`) | `PhotonicFOM.lean` | `idealTransmission`, `transmittedIrradiance`, `figureOfMerit`, `fitnessFromFOM`, `figureOfMerit_nonneg`, `figureOfMerit_ideal`, `figureOfMerit_eq_zero_iff_ae`, `figureOfMerit_le_ten`, `fitnessFromFOM_le_iff`, `fitnessFromFOM_mem_Icc`, `figureOfMerit_half_transmittance_witness` |
| Transfer Matrix Method (`paper.md:379`) | `PhotonicFOM.lean` | `tmmSystemMatrix`, `det_tmmSystemMatrix`, `abelesLayerMatrix`, `det_abelesLayerMatrix`, `IsFluxPreserving`, `abelesLayerMatrix_isFluxPreserving`, `tmmSystemMatrix_isFluxPreserving`, `tmmReflectance`, `tmmTransmittance`, `tmmReflectance_add_tmmTransmittance`, `tmmTransmittance_pos`, `tmmTransmittance_le_one`, `figureOfMerit_tmm_bounds` |
| Random Forest ensemble (`paper.md:201–208, 271`) | `ActiveLearning.lean` | `rfEnsembleAvg`, `datasetMSE`, `datasetRMSE`, `rfEnsembleAvg_ambiguity_decomp`, `rfEnsembleAvg_sq_err_le_avg`, `rfEnsembleAvg_sq_err_lt_avg_of_disagree`, `rfEnsembleAvg_mse_le_avg`, `rfEnsembleAvg_rmse_le_sqrt_avg_mse`, `rfEnsembleAvg_not_always_lt_every_tree` |
| Active learning & Supp. Table 1 (`paper.md:169, 275–277, 383–403`) | `ActiveLearning.lean` | `activeLearningStep`, `card_activeLearningStep`, `activeLearningTrace`, `card_activeLearningTrace`, `benchmark6_tmm_evals_lt_exhaustive`, `OptHyperparams`, `rfTotalEvaluations`, `suppTable1_verified` |

## Formalization Notes

During formalization of `arXiv:2405.05982`, several statement discrepancies in the source
equations and accompanying prose were identified and documented with machine-checked witnesses
and repairs under standard Lean axioms:

1. **Multi-iteration initialization norm non-preservation (Eq. (5), `paper.md:112–119`, `arXiv:2405.05982`)**:
   For `τ > 0`, Eq. (5) forms the convex linear combination
   `q_k(τ) = w_p [a_k, b_k]ᵀ + (1 - w_p) R_y(θ_k^rand) [1/√2, 1/√2]ᵀ` of two unit vectors.
   By `Papers.arxiv_2405_05982.rawInitPair_norm_sq`, its squared norm equals
   `1 - 2 w_p (1 - w_p) (1 - ⟨prev, v⟩)`, which is strictly less than `1` for every
   `w_p ∈ (0, 1)` whenever `prev ≠ v` (`Papers.arxiv_2405_05982.rawInitPair_norm_sq_lt_one`)
   and vanishes identically at `w_p = 1/2` for antipodal states
   (`Papers.arxiv_2405_05982.rawInitPair_zero_witness`), violating the normalization condition
   `|a_k|² + |b_k|² = 1` of Eqs. (8) and (11). Re-normalizing any non-antipodal combination
   (`Papers.arxiv_2405_05982.normalizedInitQubit` and `rawInitPair_norm_sq_pos`) restores a
   valid normalized qubit state.

2. **Weighting factor sign reversal under negative fitness (Eq. (7) and `paper.md:35, 136–140`, `arXiv:2405.05982`)**:
   Line 35 defines fitness as `f = -100 * FOM ≤ 0`, while Eq. (7) defines
   `w_p = (1/2) * (best_current / best_all)` and line 140 claims that when
   `best_all > best_current` the next iteration receives a higher degree of randomness
   (`1 - w_p > 1/2`). While this holds for positive fitnesses
   (`Papers.arxiv_2405_05982.weightFactor_lt_half_of_pos`), for negative fitnesses
   `best_current < best_all < 0` dividing by the negative number `best_all` reverses the
   inequality, yielding `w_p > 1/2` and `1 - w_p < 1/2`
   (`Papers.arxiv_2405_05982.weightFactor_gt_half_of_neg_fitness`). On the `N = 6` optimum
   `FOM_all = 1.7713` (`paper.md:169`) against a suboptimal `FOM_current = 4`, Eq. (7) yields
   `w_p > 1` and a negative random weight `1 - w_p < 0`
   (`Papers.arxiv_2405_05982.weightFactor_benchmark_discrepancy`). Using the inverse FOM ratio
   `weightFactorFromFOM fom_all fom_current = (1/2) * (fom_all / fom_current)` (equivalently
   `(1/2) * (best_all / best_current)` for negative fitnesses) restores `w_p ∈ (0, 1/2)` and
   `1 - w_p > 1/2` whenever `0 < FOM_all < FOM_current`
   (`Papers.arxiv_2405_05982.weightFactorFromFOM_bounds`, `weightFactorFromFOM_lt_half`).

3. **Table 1 rotation orientation convention (Eq. (1) and Table 1 Footnote `***`, `paper.md:39–42, 71–89`, `arXiv:2405.05982`)**:
   Footnote `***` states that `s = +1` represents clockwise rotation, whereas `R_y(+θ)` in
   Eq. (1) is a counterclockwise rotation by `θ/2` in `(a, b)` coordinates. Applying Table 1's
   sign literally inside Eq. (1)–(2) as `R_y(+s * θ_i)` strictly increases the target-bit
   measurement probability under the non-overshoot condition
   (`Papers.arxiv_2405_05982.table1_increases_target_one_prob`,
   `table1_increases_target_zero_prob`), whereas applying a literal clockwise rotation
   `R_y(-s * θ_i)` decreases the target-bit probability on the benchmark state `H |0⟩` with
   `θ_i = 0.1π` (`Papers.arxiv_2405_05982.table1_clockwise_discrepancy_witness`).

4. **Initial qubit probability bias for `θ_rand ∈ [0, π]` (Eq. (5), `paper.md:108–121`, `arXiv:2405.05982`)**:
   For `q_k(0) = R_y(θ_rand) H |0⟩`, `Papers.arxiv_2405_05982.initQubitZero_b_sq` proves
   `b² = (1 + sin θ_rand) / 2` and `a² = (1 - sin θ_rand) / 2`. Consequently, restricting
   `θ_rand ∈ [0, π]` forces `b² ∈ [1/2, 1]` and `a² ∈ [0, 1/2]`
   (`Papers.arxiv_2405_05982.initQubitZero_prob_bias`), biasing initial measurements toward
   `|1⟩` (allowing `θ_rand ∈ [-π, π]` or `[0, 2π]` spans the full range `[0, 1]`).

5. **Random Forest ensemble accuracy comparison (Methods, `paper.md:271`, `arXiv:2405.05982`)**:
   Line 271 states that averaging decision trees yields a more accurate final prediction than
   any individual tree. By the Krogh–Vedelsby ambiguity decomposition
   (`Papers.arxiv_2405_05982.rfEnsembleAvg_ambiguity_decomp`), the ensemble squared error
   never exceeds—and strictly improves upon whenever trees disagree—the *average* squared error
   of the constituent trees (`rfEnsembleAvg_sq_err_lt_avg_of_disagree`,
   `rfEnsembleAvg_mse_le_avg`), but need not beat the *single best* individual tree
   (`Papers.arxiv_2405_05982.rfEnsembleAvg_not_always_lt_every_tree`).
