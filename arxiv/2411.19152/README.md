# Universal Approximation of Continuous Functions with Minimal Quantum Circuits (`arXiv:2411.19152`)

Lean 4 (`v4.36.0`) formalization of **Adrián Pérez-Salinas, Mahtab Yaghubi Rad, Alice Barthe, and Vedran Dunjko**, *"Universal approximation of continuous functions with minimal quantum circuits"* (`arXiv:2411.19152v1`, 2024 preprint; subsequently published in *Physical Review A*, 2025, DOI `10.1103/t49h-jmty`).

All 19 compiled definitions, lemmas, theorems, and corollaries of `main.tex` (`arXiv:2411.19152v1`) are formalized inside `namespace Papers.arxiv_2411_19152` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with compiling counterexamples and sharp repairs for every literal frequency/domain/measure convention discrepancy noted in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Universal approximation of continuous functions with minimal quantum circuits*
- **Author(s)**: Adrián Pérez-Salinas, Mahtab Yaghubi Rad, Alice Barthe, Vedran Dunjko
- **Copyright**: Copyright © 2024 Adrián Pérez-Salinas, Mahtab Yaghubi Rad, Alice Barthe, Vedran Dunjko (2024 arXiv preprint retained under CC BY 4.0; journal version published in *Physical Review A*, 2025).
- **Source**: https://arxiv.org/abs/2411.19152v1 (`arXiv:2411.19152v1`, 2024 preprint); published in *Physical Review A* (2025), DOI: https://doi.org/10.1103/t49h-jmty
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the 2024 arXiv source preprint (`arXiv:2411.19152v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The formalization is organized into 11 modules re-exported by [Papers/arxiv_2411_19152.lean](Papers/arxiv_2411_19152/):

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2411_19152/Defs.lean](Papers/arxiv_2411_19152/Defs.lean) | Domains (`Cube`, `ScaledCube`), `IsUniversalUniform`/`IsUniversalL2`, Pauli/rotation gates (bridged to `TauCeti.pauli`), GQSP gates, single- and multi-qubit circuits, Frobenius/spectral norms, `cesaroMean` (Definition 4 / Definition A1). |
| [Papers/arxiv_2411_19152/FejerFourier.lean](Papers/arxiv_2411_19152/FejerFourier.lean) | Fejér's theorem (`fejer_tendstoUniformly`, `fejer_theorem`, Theorem 9 / Theorem A7), reflected periodic extension `reflectPeriodic`, and Theorem 3 / Theorem A1 (`fourier_universal_L2`, `not_universal_fourier_nat`). |
| [Papers/arxiv_2411_19152/CybenkoUAT.lean](Papers/arxiv_2411_19152/CybenkoUAT.lean) | Complex Radon integral via `TauCeti.RealRMK`, Theorem 4 / Theorem A2 (`uat_universal_complex`, `uat_exp_universal_real_weights`, counterexamples), and Corollary 1 (`cor_analysis_exists`, `cor_analysis_universal`). |
| [Papers/arxiv_2411_19152/FejerRiesz.lean](Papers/arxiv_2411_19152/FejerRiesz.lean) | Self-contained polynomial Fejér–Riesz spectral factorization `fejer_riesz` under standard Lean axioms. |
| [Papers/arxiv_2411_19152/GQSP.lean](Papers/arxiv_2411_19152/GQSP.lean) | Theorem 6 / Theorem A4 (`gqsp_theorem`, `gqsp_arbitrary_poly`), `su2_laurent_synthesis`, and Theorem 5 / Theorem A3 (`not_universal_univariateFixed_twoPi`, `universal_univariateFixed_pi`, `universal_univariateFixed_twoPi_halfInterval`). |
| [Papers/arxiv_2411_19152/TunableReuploading.lean](Papers/arxiv_2411_19152/TunableReuploading.lean) | Quantitative `SU(2)` Lie–Trotter bound (`su2_lie_trotter_bound`) and Theorem 8 / Theorem A6 (`universal_tunable_reuploading`). |
| [Papers/arxiv_2411_19152/OneGate.lean](Papers/arxiv_2411_19152/OneGate.lean) | Lemma 1 / Lemma A1 (`not_approx_oneGate_literal`, `approx_oneGate_general`, `approx_oneGate_halfPi`, `approx_oneGate_literal_halfInterval`) and Corollary 2 / Corollary A1 (`cor_errors_gate_count`). |
| [Papers/arxiv_2411_19152/SingleQubit.lean](Papers/arxiv_2411_19152/SingleQubit.lean) | Lemma 2 / Lemma A2 (`not_approx_tunable_by_literal_fixed`, `approx_tunable_by_multiFixed_general`, `approx_tunable_by_multiFixed_halfPi`, `approx_tunable_by_multiFixed_literal_halfCube`) and Theorem 1 / Theorem 10 (Theorem A8) (`not_universal_multiFixed_literal`, `universal_multiFixed_halfPi`, `universal_multiFixed_literal_halfCube`). |
| [Papers/arxiv_2411_19152/BernsteinCircuit.lean](Papers/arxiv_2411_19152/BernsteinCircuit.lean) | Theorem 7 / Theorem A5 (`bernsteinCircuit`, big-O qubit/parameter/depth bounds, `bernsteinFamily_mono`, `universal_multiQubit_bernstein`). |
| [Papers/arxiv_2411_19152/MultiQubit.lean](Papers/arxiv_2411_19152/MultiQubit.lean) | Shared `SU(n)` signed permutations and multi-qubit realizability, `O(log m)` qubit bounds, and Theorem 2 (`denseMultiQubit_embeds_multiFixed`, `universal_multidimension`, `universal_multidimension_qubits`). |
| [Papers/arxiv_2411_19152/CondensedMultiQubit.lean](Papers/arxiv_2411_19152/CondensedMultiQubit.lean) | Theorem 11 / Theorem A9 (`not_universal_condensed_one`, `condensedMultiQubit_embeds_multiFixed`, `universal_multidimension2`, `universal_multidimension2_qubits`) and joint non-vacuity witnesses (`nonvacuity_multivariate_universality`, `nonvacuity_univariate_and_gate_count`). |

Canonical upstream declarations reused directly include `TauCeti.pauli` (`TauCeti.Quantum.Pauli`), `TauCeti.RealRMK` (`TauCeti.MeasureTheory.RieszMarkovKakutani`), and Mathlib's `Matrix.specialUnitaryGroup`, `Matrix.unitaryGroup`, `Matrix.Norms.Frobenius`, `AddCircle`/`fourier`/`fourierCoeff`, `bernstein` (probability & variance identities), `ContinuousMap`, and `Polynomial`.

## Main Results

Every declaration below lives in `namespace Papers.arxiv_2411_19152`. In the compiled `main.tex` (`arXiv:2411.19152v1`), appendix environments continue the main-text counters sequentially (Theorems 3–11, Lemmas 1–2, Corollary 2, Definition 4), whereas Table 1 and the commented-out supplemental preamble refer to them with `A`-prefixed labels (Theorems A1–A9, Lemmas A1–A2, Corollary A1, Definition A1); both numberings are listed below.

| Paper item (`main.tex` / Table 1) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1 (`def.universality`, L148–157) | `IsUniversalUniform`, `IsUniversalL2` | Exact formalization |
| Definition 2 (`def.dru_multi_fixed`, L305–311) | `oneGateBlock`, `multiFixedCircuit`, `multiFixedFamily`, `multiFixedFamilyScaled` | Parameterized by encoding frequency `α` |
| Theorem 1 (`th.multivariate_fixed`, L315–321) | `not_universal_multiFixed_literal`, `universal_multiFixed_halfPi`, `universal_multiFixed_literal_halfCube` | Counterexample + sharp repairs (see Formalization Notes) |
| Corollary 1 (`cor.analysis`, L331–338) | `corAnalysisFn`, `corAnalysisSet`, `cor_analysis_exists`, `cor_analysis_universal` | Exact formalization |
| Definition 3 (`def.dru_fixed_large`, L349–357) | `denseEncodingGate`, `condensedEncodingGate`, `multiQubitCircuit`, `qubitCount`, `padWithIdentity` | Exact formalization |
| Theorem 2 (`th.multidimension`, L364–370) | `denseMultiQubit_embeds_multiFixed`, `universal_multidimension`, `universal_multidimension_qubits`, `qubitCount_two_mul_le_log` | Exact formalization for all `m ≥ 1` (`O(log m)` qubits, factor-1 overhead) |
| Theorem 3 / Theorem A1 (`th.fourier`, L494–503) | `not_universal_fourier_nat`, `fourier_universal_L2` | Counterexample + sharp repair (see Formalization Notes) |
| Theorem 4 / Theorem A2 (`th.uat`, L515–525) | `not_universal_uat_pos_measures`, `not_universal_uat_real_weights_real_activation`, `uat_universal_complex`, `exp_I_discriminatory`, `uat_exp_universal_real_weights` | Counterexamples + sharp repairs (see Formalization Notes) |
| Theorem 5 / Theorem A3 (`th.dru_fixed`, L537–545) | `not_universal_univariateFixed_twoPi`, `universal_univariateFixed_pi`, `universal_univariateFixed_twoPi_halfInterval` | Counterexample + sharp repairs (see Formalization Notes) |
| Theorem 6 / Theorem A4 (GQSP, `eq.R`, L548–565) | `gqspGate`, `fejer_riesz`, `gqsp_theorem`, `gqsp_arbitrary_poly`, `su2_laurent_synthesis` | Exact formalization |
| Theorem 7 / Theorem A5 (`th.dru_multi_fixed`, L604–606) | `bernsteinCircuit`, `bernsteinQubits_le_bigO`, `bernsteinParamCount_le_bigO`, `bernsteinDepthBound_le_bigO`, `bernsteinFamily_mono`, `universal_multiQubit_bernstein` | Exact formalization via explicit Householder unitary |
| Theorem 8 / Theorem A6 (`th.dru_tunable`, L608–617) | `tunableCircuit`, `tunableFamily`, `tunableFamily_mono`, `universal_tunable_reuploading` | Exact formalization |
| Lemma 1 / Lemma A1 (`le.one_gate`, L630–636) | `not_approx_oneGate_literal`, `approx_oneGate_general`, `approx_oneGate_halfPi`, `approx_oneGate_literal_halfInterval` | Counterexample + sharp repairs (see Formalization Notes) |
| Definition 4 / Definition A1 (Cesàro means, L653–662) | `cesaroMean`, `cesaroMean_eq_sum`, `cesaroMean_eq_avg_partial_sums` | Exact formalization (general period `T > 0`) |
| Theorem 9 / Theorem A7 (Fejér, `th.fejer`, L680–685) | `fejer_tendstoUniformly`, `fejer_theorem` | Exact formalization |
| Corollary 2 / Corollary A1 (`cor.errors`, L719–724) | `cor_errors_gate_count` | Quantitative bound `∃ C > 0, N ≤ C (|w| + ε⁻² log(2 + ε⁻¹))` |
| Lemma 2 / Lemma A2 (`le.distances`, L801–806) | `not_approx_tunable_by_literal_fixed`, `approx_tunable_by_multiFixed_general`, `approx_tunable_by_multiFixed_halfPi`, `approx_tunable_by_multiFixed_literal_halfCube` | Counterexample + sharp repairs (see Formalization Notes) |
| Theorem 10 / Theorem A8 (Appendix restatement of Theorem 1, L833–839) | `not_universal_multiFixed_literal`, `universal_multiFixed_halfPi`, `universal_multiFixed_literal_halfCube` | Counterexample + sharp repairs matching Theorem 1 |
| Theorem 11 / Theorem A9 (`th.multidimension2`, L1017–1023) | `not_universal_condensed_one`, `condensedMultiQubit_embeds_multiFixed`, `universal_multidimension2`, `universal_multidimension2_qubits`, `qubitCount_succ_le_qubitCount_two_mul` | Counterexample at `m = 1` + exact universality for all `m ≥ 2` (`O(m²)` overhead) |

## Formalization Notes

Six literal statements in `arXiv:2411.19152v1` exhibit small convention or edge-case discrepancies (index range, measure sign, factor-of-2 encoding frequency, or `m = 1` periodicity). In each case we formalize both a compiling counterexample theorem to the literal statement (strictly under standard Lean axioms) and the sharp mathematical repair(s) used by the paper's proofs:

1. **Fourier index range in Theorem 3 / Theorem A1 (`th.fourier`, `main.tex:494-503`, `arXiv:2411.19152v1`)**:
   The display writes `n_i ∈ [0, L]` (nonnegative integers `ℕ^m`), whereas functions with negative Fourier modes such as `x ↦ e^{-2π i x_0}` are orthogonal to all nonnegative harmonics on `[0, 1]^m` and therefore have `L²`-distance at least `1` from every nonnegative-frequency sum (`Papers.arxiv_2411_19152.not_universal_fourier_nat`). Allowing symmetric integer frequencies `n ∈ [-L, L]^m` recovers full `L²`-universality (`Papers.arxiv_2411_19152.fourier_universal_L2`).

2. **Complex measures and weights in Cybenko's UAT — Theorem 4 / Theorem A2 (`th.uat`, `main.tex:515-525`, `arXiv:2411.19152v1`)**:
   The statement writes positive Borel measures `μ ∈ M([0, 1]^m)` in the discriminatory condition and real outer weights `α_n ∈ ℝ` for arbitrary complex targets `f : [0, 1]^m → ℂ`. Both literal restrictions admit obstructions: (i) any constant nonzero function is discriminatory against positive measures yet spans only constant functions (`Papers.arxiv_2411_19152.not_universal_uat_pos_measures`), and (ii) real weights with a real-valued activation yield purely real approximants with distance `1` from the constant `i` (`Papers.arxiv_2411_19152.not_universal_uat_real_weights_real_activation`). Using finite complex Radon measures (via `TauCeti.RealRMK`) and complex outer weights yields full complex universality (`Papers.arxiv_2411_19152.uat_universal_complex`), and for `σ(t) = e^{it}` real outer weights already suffice because phases `φ_n ∈ ℝ` supply arbitrary signs/rotations (`Papers.arxiv_2411_19152.uat_exp_universal_real_weights`).

3. **Factor-of-2 encoding frequency in Theorem 5 / Theorem A3 (`th.dru_fixed`, `eq.dru_fixed`, `main.tex:537-545`, `arXiv:2411.19152v1`)**:
   Because `e^{i (2π x) σ_z} = diag(e^{2π i x}, e^{-2π i x})` has period `1 / 2` up to sign `(-1)` on `x ↦ x + 1 / 2`, every literal circuit with `α = 2π` satisfies `U(x + 1 / 2) = (-1)^L U(x)` and has `L²([0, 1])`-distance at least `1 / 2` from the smooth unit-bounded target `f(x) = (1 + e^{2π i x}) / 2` (`Papers.arxiv_2411_19152.not_universal_univariateFixed_twoPi`). Both natural sharp repairs hold unconditionally: setting `α = π` gives `L²([0, 1])`-universality (`Papers.arxiv_2411_19152.universal_univariateFixed_pi`), and keeping `α = 2π` gives `L²([0, 1/2])`-universality (`Papers.arxiv_2411_19152.universal_univariateFixed_twoPi_halfInterval`).

4. **Factor-of-2 encoding frequency in Lemma 1 / Lemma A1 (`le.one_gate`, `main.tex:630-636`) and Corollary 2 / Corollary A1 (`cor.errors`, `main.tex:719-724`, `arXiv:2411.19152v1`)**:
   In `eq.R_gate` (`main.tex:626`), the encoding gate `e^{i π x σ_z}` satisfies `e^{i π σ_z} = -I`, forcing every length-`N` block to satisfy `R(1) = (-1)^N R(0)` and preventing approximation of `e^{i (π / 2) x σ_z}` on `[0, 1]` to Frobenius error `< 1` (`Papers.arxiv_2411_19152.not_approx_oneGate_literal`). Note that the paper's own proof of Corollary 2 / Corollary A1 (`main.tex:729-733`) expands on period `2` with harmonics `e^{i n π x}`, corresponding to `α = π / 2`. We prove uniform approximation for every `0 < α < π` on `[0, 1]` (`Papers.arxiv_2411_19152.approx_oneGate_general`, specialized at `α = π / 2` in `Papers.arxiv_2411_19152.approx_oneGate_halfPi`), literal `α = π` approximation on `[0, 1/2]` (`Papers.arxiv_2411_19152.approx_oneGate_literal_halfInterval`), and the quantitative gate-count bound `∃ C > 0, N ≤ C (|w| + ε⁻² log(2 + ε⁻¹))` (`Papers.arxiv_2411_19152.cor_errors_gate_count`).

5. **Factor-of-2 encoding frequency in Lemma 2 / Lemma A2 (`le.distances`, `main.tex:801-806`) and Theorem 1 / Theorem 10 (Theorem A8) (`th.multivariate_fixed`, `main.tex:315-321` & `833-839`, `arXiv:2411.19152v1`)**:
   Inheriting the `e^{i π x_k σ_z}` gate from `def.dru_multi_fixed` (`main.tex:308`), every literal circuit satisfies `U(e_k) = (-1)^{LN} U(0)` at basis corners `e_k`, preventing uniform output approximation of the depth-1 tunable circuit `e^{i (π / 2) x_0 σ_z}` to error `< √2 / 2` (`Papers.arxiv_2411_19152.not_approx_tunable_by_literal_fixed`) and of `f(x) = x_0` on `[0, 1]^m` to error `< 1 / 2` (`Papers.arxiv_2411_19152.not_universal_multiFixed_literal`). Both sharp repairs hold unconditionally: setting `α = π / 2` yields full universality on `[0, 1]^m` (`Papers.arxiv_2411_19152.approx_tunable_by_multiFixed_halfPi`, `Papers.arxiv_2411_19152.universal_multiFixed_halfPi`), and keeping literal `α = π` yields full universality on `[0, 1/2]^m` (`Papers.arxiv_2411_19152.approx_tunable_by_multiFixed_literal_halfCube`, `Papers.arxiv_2411_19152.universal_multiFixed_literal_halfCube`).

6. **Edge case `m = 1` in Theorem 11 / Theorem A9 (`th.multidimension2`, `main.tex:1017-1023`, `arXiv:2411.19152v1`)**:
   At `m = 1`, the condensed encoding gate `V'_1(x) = diag(e^{i π x_0}, e^{-i π x_0}) = e^{i π x_0 σ_z}` satisfies `V'_1(1) = -I`, so every depth-`L` circuit satisfies `h(1) = (-1)^L h(0)` and cannot approximate `f(x) = x_0` on `[0, 1]` to error `< 1 / 2` (`Papers.arxiv_2411_19152.not_universal_condensed_one`). For every `m ≥ 2`, full `m`-cycle coordinate isolation and exact pair phase cancellation at effective frequency `α_m = π (m + 1) / (2 m) ∈ (0, π)` bypass the `α = π` periodicity obstruction and establish literal universality on `[0, 1]^m` with exact `m (m + 1) / 2 = O(m²)` depth overhead (`Papers.arxiv_2411_19152.condensedMultiQubit_embeds_multiFixed`, `Papers.arxiv_2411_19152.universal_multidimension2`, `Papers.arxiv_2411_19152.universal_multidimension2_qubits`).
