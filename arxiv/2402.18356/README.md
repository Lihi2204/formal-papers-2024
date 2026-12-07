# Port-Based State Preparation and Applications (`arXiv:2402.18356`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Garazi Muguruza and Florian Speelman, *Port-Based State Preparation and Applications* (`arXiv:2402.18356`, DOI `10.22331/q-2024-12-18-1573`), inside `namespace Papers.arxiv_2402_18356`.

## Source & Attribution

- **Title**: *Port-Based State Preparation and Applications*
- **Author(s)**: Garazi Muguruza, Florian Speelman
- **Copyright**: Copyright © 2024 Garazi Muguruza, Florian Speelman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.18356 (`arXiv:2402.18356v2`); DOI: https://doi.org/10.22331/q-2024-12-18-1573
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Package Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2402_18356/Channel.lean` | Base-2 binary entropy, pure states (`UnitVec`), squared Uhlmann fidelity, Fuchs–van de Graaf inequalities (`eq:fvdg`), CPTP `QuantumChannel` (with Choi–Kraus theorem and trace-distance data processing), diamond norm, and channel fidelities (Definitions 2.1–2.3). |
| `Papers/arxiv_2402_18356/Nayak.lean` | Quantum Random Access Codes (Definition 2.4), unconditional proof of Nayak's bound (Theorem 2.1, `thm:nayak`) via Holevo's theorem in `CslibFrontier`, and sharpness witness below `p = 1/2`. |
| `Papers/arxiv_2402_18356/PBSP.lean` | Port-Based Teleportation (Protocols 1–2), Port-Based State Preparation (Protocols 3–4, Remark 3.1), `N`-EPR resource states, subset-projector POVMs, and existence theorems (Theorems 3.1 and 3.2). |
| `Papers/arxiv_2402_18356/UPHP.lean` | Universal Programmable Quantum and Hybrid Processors (Definitions 2.5, 2.6, 4.1), PBSP-to-UPHP reductions, and the exponential-improvement UPHP construction (Theorem 4.1). |
| `Papers/arxiv_2402_18356/Optimality.lean` | Boolean-oracle QRAC lower bounds for UPHP and UPQP (Theorem 5.1), PBSP fidelity upper bound via UPHP (Theorem 5.2), non-signalling optimality bounds for EPR probabilistic and deterministic PBSP (Theorems 5.3 and 5.4), sharpness counterexamples, and joint non-vacuity witnesses. |
| `Papers/arxiv_2402_18356.lean` | Root umbrella re-exporting all five submodules. |

## Coverage Map

All 19 core items (7 Definitions, 8 Theorems, 4 Protocols) and 1 Remark in `main.tex` are formalized under `namespace Papers.arxiv_2402_18356`:

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Definition 2.1 (Entanglement fidelity) | `main.tex:218-223` (`def:entanglement_fid`) | `entanglementFidelity` |
| Definition 2.2 (Worst-case fidelity) | `main.tex:224-229` (`def:wc_fid`) | `worstCaseChannelFidelity` |
| Definition 2.3 (Average fidelity) | `main.tex:232-237` (`def:ac_fid`) | `averageChannelFidelity`, `haarUnitaryMeasure` |
| Definition 2.4 (QRAC) | `main.tex:248-250` | `QRAC`, `QubitQRAC` |
| Theorem 2.1 (Nayak's bound) | `main.tex:253-257` (`thm:nayak`) | `nayak_bound`, `nayak_bound_dim` |
| Protocol 1 (Probabilistic PBT) | `main.tex:264-279` (`alg:prob_pbt`) | `ProbabilisticPBT` |
| Protocol 2 (Deterministic PBT) | `main.tex:284-299` (`alg:det_pbt`) | `DeterministicPBT` |
| Definition 2.5 (UPQP) | `main.tex:336-341` | `IsUPQP` |
| Definition 2.6 (Approximate UPQP) | `main.tex:365-369` (`eq:aUPQP`) | `IsApproxUPQP`, `upqpInducedChannel` |
| Protocol 3 (Probabilistic PBSP) | `main.tex:448-463` (`alg:prob_pbsp`) | `ProbabilisticPBSP`, `ProbabilisticPBSP.IsCorrect`, `ProbabilisticPBSP.AchievesSuccessProb` |
| Remark 3.1 (Classical-quantum map fidelity) | `main.tex:467-484` | `worstCaseCQMapFidelity` |
| Protocol 4 (Deterministic PBSP) | `main.tex:486-501` (`alg:det_pbsp`) | `DeterministicPBSP`, `DeterministicPBSP.worstCaseFidelity`, `DeterministicPBSP.AchievesFidelity` |
| Theorem 3.1 (Probabilistic PBSP existence) | `main.tex:506-535` (`thm:prob_existence_pbsp`) | `prob_pbsp_existence`, `eprProbPBSP` |
| Theorem 3.2 (Deterministic PBSP existence) | `main.tex:539-566` (`thm:fid_existence_pbsp`) | `det_pbsp_existence`, `eprDetPBSP` |
| Definition 4.1 (`ε`-UPHP) | `main.tex:596-601` | `IsApproxUPHP`, `IsMixedApproxUPHP` |
| Theorem 4.1 (UPHP construction from PBSP) | `main.tex:670-717` (`thm:construction_uphp`) | `uphp_construction`, `eprDetPBSP_to_uphp`, `det_pbsp_to_mixed_uphp` |
| Theorem 5.1 (UPHP memory lower bound) | `main.tex:730-778` (`thm:optimal_uphp`) | `uphp_memory_lower_bound_two_eps`, `uphp_memory_lower_bound`, `mixed_uphp_memory_lower_bound`, `upqp_memory_lower_bound` |
| Theorem 5.2 (Deterministic PBSP fidelity bound via UPHP) | `main.tex:786-802` (`thm:optimal_fidelity_pbsp`) | `det_pbsp_fidelity_uphp_bound`, `det_pbsp_fidelity_uphp_bound_general` |
| Theorem 5.3 (EPR Probabilistic PBSP optimality) | `main.tex:880-913` (`thm:optimal_prob_pbsp`) | `prob_pbsp_epr_optimal`, `prob_pbsp_epr_optimal_pointwise` |
| Theorem 5.4 (EPR Deterministic PBSP optimality) | `main.tex:917-950` (`thm:optimal_fidelity_pbsp_2`) | `det_pbsp_epr_optimal`, `det_pbsp_epr_optimal_pointwise` |

## Upstream Libraries Reused

- **`CslibFrontier.Foundations.Quantum`**: `IsDensityMatrix`, `pureState`, `ket`, `partialTraceLeft`, `partialTraceRight`, `maxEntangled`, `POVM`, `POVM.densityProb`, `POVM.measureDensity`, `isDensityMatrix_pmf_sum`, `rootFidelity`, `traceDistance`, `one_sub_rootFidelity_le_traceDistance`, `traceDistance_le_sqrt_one_sub_rootFidelity_sq`, `traceDistance_kraus_le`, `POVM.abs_sum_densityProb_sub_le_traceDistance`, `holevoInformation`, `holevoInformation_le_logb_card`, `mutualInfo_measureDensity_le_holevoInformation`.
- **`Cslib.Probability.PMF` & `CslibFrontier.Probability`**: `uniformOfFintype`, `entropy`, `conditionalEntropy`, `mutualInfo`, `mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy`.
- **`TauCeti.Topology.Algebra.UnitaryGroup`**: `CompactSpace (Matrix.unitaryGroup n 𝕜)` for the probability Haar measure in Definition 2.3.
- **`Mathlib`**: `Real.binEntropy`, `strictConcave_binEntropy`, `Matrix.PosSemidef`, `CFC.sqrt`, `MeasureTheory.Measure.haarMeasure`, `Matrix.unitaryGroup`, and `Matrix.kroneckerMap`.

## Formalization Notes

During formalization of `arXiv:2402.18356`, three statements were found to require explicit domain hypotheses that are tacit in the source text; in each case we formalize both a concrete counterexample showing the necessity of the missing hypotheses and the sharp repaired theorem (together with all downstream results):

1. **Theorem 2.1 (`thm:nayak`, `main.tex:253-257`, `arXiv:2402.18356`)**: The source statement omits the standard hypothesis `p ∈ [1/2, 1]`. When `p < 1/2`, the inequality `m ≥ n (1 - h(p))` fails because `h` is symmetric around `1/2`; `Papers.arxiv_2402_18356.nayak_bound_counterexample_below_half` exhibits a concrete `(2, 1, 0)`-QRAC with `m = 1 < 2 = 2 (1 - h(0))`. Both `nayak_bound` and `nayak_bound_dim` explicitly include `1/2 ≤ p ≤ 1`.
2. **Theorem 5.1 (`thm:optimal_uphp`, `main.tex:730-735`, `arXiv:2402.18356`)**: The source statement asserts `m ≥ 2 ^ ((d / 2) (1 - h(2ε)))` without explicitly requiring `2 ∣ d` or `ε ≤ 1/4`. Both hypotheses are necessary for that formula:
   - `Papers.arxiv_2402_18356.uphp_lower_bound_counterexample_eps_half` shows that at `d = 2` (even), `m = 1`, and `ε = 1/2`, the maximally mixed processor `maxMixedUPHP 2` is a valid `2`-dimensional `(1/2)`-UPHP with `m = 1 < 2 = 2 ^ ((2 / 2) (1 - h(2 · 1/2)))`.
   - `Papers.arxiv_2402_18356.uphp_lower_bound_counterexample_d_one` shows that at `d = 1`, `m = 1`, and `ε = 0`, `maxMixedUPHP 1` is a valid `1`-dimensional `0`-UPHP with `m = 1 < √2 = 2 ^ ((1 / 2) (1 - h(0)))`.
   Applying the trace-distance variational bound (`POVM.abs_sum_densityProb_sub_le_traceDistance`) directly avoids the extra factor of `2` in `main.tex:767`, yielding the sharper bound `m ≥ 2 ^ (⌊d / 2⌋ (1 - h(ε)))` for all `d`, `m ≥ 1`, and `ε ∈ [0, 1/2]` (`mixed_uphp_memory_lower_bound`, and `uphp_memory_lower_bound` for even `d`, matching the introduction formula at `main.tex:127`). For even `d` and `ε ∈ [0, 1/4]`, monotonicity of `h` on `[0, 1/2]` recovers `uphp_memory_lower_bound_two_eps` (`m ≥ 2 ^ ((d / 2) (1 - h(2ε)))`).
3. **Theorem 5.2 (`thm:optimal_fidelity_pbsp`, `main.tex:786-802`, `arXiv:2402.18356`)**: The source statement asserts `1 - h(√(1 - F^*)) ≤ 4 N log₂(d) / d` without restricting to `F^* ≥ 3/4` (equivalently `√(1 - F^*) ≤ 1/2`) and even `d ≥ 2`, and `main.tex:798` writes `ε = √(1 - F)/2` rather than `ε = √(1 - F)`. Even for the exact global optimal fidelity `F^*`, the unrestricted inequality fails at low fidelity and at `d = 1`:
   - `Papers.arxiv_2402_18356.det_pbsp_fidelity_bound_counterexample_d64` proves that at `d = 64` (even) and `N = 1`, every `(64, 1)` deterministic PBSP protocol satisfies `F_wc ≤ 1/64` and `eprDetPBSP 64 1` attains `F^* = 1/64`, yet `4 · 1 · log₂(64) / 64 = 3/8 < 5/8 ≤ 1 - h(√(63/64))`.
   - `Papers.arxiv_2402_18356.det_pbsp_fidelity_bound_counterexample_d1` shows that at `d = 1` and `N = 1`, `eprDetPBSP 1 1` attains `F^* = 1`, yet `4 · 1 · log₂(1) / 1 = 0 < 1 = 1 - h(√(1 - 1))`.
   Combining the general mixed-program reduction `det_pbsp_to_mixed_uphp` (with `ε = √(1 - F)`) and the sharp `h(ε)` UPHP bound proves `det_pbsp_fidelity_uphp_bound` for all even `d ≥ 2`, `N : ℕ`, and `F ∈ [3/4, 1]`, as well as `det_pbsp_fidelity_uphp_bound_general` for all `d ≥ 1`.

Two proof refinements worth noting (where the source theorem statements themselves hold unconditionally):
- **Theorem 4.1 (`thm:construction_uphp`, `main.tex:670-717`)**: Computing the exact trace distance `½ ‖Φ_U(ψ) - U |ψ⟩⟨ψ| Uᴴ‖₁ = (1 - 1/d)^N` (`traceDistance_eprDetPBSP_outputState`) instead of invoking Fuchs–van de Graaf removes a factor-of-2 ceiling overshoot on `N`, establishing `m ≤ (1 / ε) ^ (4 d ln d)` for all `d ≥ 1` and `ε ∈ (0, 1]` (`uphp_construction`).
- **Theorem 5.4 (`thm:optimal_fidelity_pbsp_2`, `main.tex:917-950`)**: The proof sketch in `main.tex:924-949` is completed cleanly via the Loewner operator inequality `M_⊥(ψ) ≤ I_{B_{\bar{x}}} ⊗ (I - |ψ⟩⟨ψ|)_{B_x}` (`posSemidef_single_sub_bobFailProj`), giving a direct proof of `det_pbsp_epr_optimal`.
