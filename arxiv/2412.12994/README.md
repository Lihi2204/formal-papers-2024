# Model Agnostic Signal Encoding by Leaky Integrate and Fire, Performance and Uncertainty (`arXiv:2412.12994v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All numbered claims are referenced against `if_arxiv_v2.tex` (`arXiv:2412.12994v3`).

### 1. End Note 2: Boundary Case $M = 0$ (§7.2, `if_arxiv_v2.tex`)

#### Source statement
End Note 2 states that for any $M \in \mathbb{N}_0$ (explicitly including $M = 0$) and $s > 0$,
$$\sum_{\ell \geq M} (1 + \ell)^{-s-1} \leq \sum_{\ell \geq M} \int_{\ell}^{\ell + 1} x^{-s-1}\,dx = \int_{M}^{\infty} x^{-s-1}\,dx = \frac{1}{s} M^{-s}.$$

#### Note
At $M = 0$:
- The left-hand side satisfies $\sum_{\ell \geq 0} (1 + \ell)^{-s-1} \geq (1 + 0)^{-s-1} = 1 > 0$ for every $s > 0$.
- The improper integral $\int_0^\infty x^{-s-1}\,dx$ diverges near $x = 0$ because $-s - 1 < -1$, and in formal conventions $0^{-s} = 0$ makes the right-hand side $\frac{1}{s}\cdot 0^{-s} = 0 < 1$.
- For all integers $M \geq 1$, the monotonicity step $(1 + \ell)^{-s-1} \leq x^{-s-1}$ on $[\ell, \ell + 1]$ and the integral evaluation $\int_M^\infty x^{-s-1}\,dx = \frac{1}{s} M^{-s}$ hold verbatim. Note that in Propositions 4.1 and 4.3, the index $M = \lfloor \Omega \rfloor$ produced by the bandwidth lower bounds always satisfies $M \geq 1$ because the right-hand side is strictly positive.

#### Lean counterexamples and amended statement
In [Models.lean](Papers/arxiv_2412_12994/Models.lean):
- `not_tsum_add_one_rpow_le_zero`: proves for every `s > 0` that `¬ ((∑' ℓ : ℕ, (1 + (ℓ : ℝ)) ^ (-s - 1)) ≤ (1 / s) * (0 : ℝ) ^ (-s))`.
- `not_integrableOn_rpow_Ioi_zero`: proves for every `s > 0` that `x ↦ x ^ (-s - 1)` is not integrable on `(0, ∞)`.
- `tsum_add_one_rpow_le` and `tsum_ite_ge_add_one_rpow_le`: prove the sharp amended bound `(∑' ℓ : ℕ, (1 + (M + ℓ : ℝ)) ^ (-s - 1)) ≤ (1 / s) * (M : ℝ) ^ (-s)` under the tight hypothesis `1 ≤ M`.

## Source & Attribution

- **Title**: *Model agnostic signal encoding by leaky integrate and fire, performance and uncertainty*
- **Author(s)**: Diana Carbajal, José Luis Romero
- **Copyright**: Copyright © 2026 Diana Carbajal, José Luis Romero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.12994 (`arXiv:2412.12994v3`); DOI: https://doi.org/10.1016/j.acha.2026.101856; Applied and Computational Harmonic Analysis (2026-03-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in `if_arxiv_v2.tex` (`arXiv:2412.12994v3`, including Section 2 main theorems, Section 3 sensitivity and recovery proofs, Section 4 signal-model bandwidth estimates, and End Notes 1–3) are formalized in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no custom axioms or external theorem oracles.

Every result is formalized on canonical MeasureTheory/Fourier/OptimalTransport types (`Lp ℂ 2`, `Lp ℂ ∞`, tempered-distribution Fourier transforms `𝓢'(ℝ, ℂ)`, Bochner integrals, Wiener amalgam norms, and 1-Wasserstein extended distance `TauCeti.wassersteinEDist 1`), using:

- Reusable smooth subexponentially decaying frequency cut-off (`Gevrey.gevreyFreqCutoff`, `Gevrey.IsFreqCutoff`) in `PaperLib.Analysis.Calculus.GevreyBump.FourierCutoff` (End Note 1, §2.5).
- Reusable quantitative supercritical Ingham upper and lower bounds (`Fourier.ingham_upper_bound_ge_one_neg`, `Fourier.ingham_lower_bound_neg`, `Fourier.inghamUpperConst_div_inghamLowerConst_le`) in `PaperLib.Analysis.Fourier.InghamInequality.Upper` and `.Lower` (End Note 3).

One concrete discrepancy observed in End Note 2 (`M = 0` boundary case) is documented in `## Formalization Notes`, with explicit Lean counterexamples and repaired `1 ≤ M` theorems included.

## Section-to-Module Mapping

| Paper Section / Statements | Formalized Declarations | Module |
|:--- |:--- |:--- |
| §§2.1–2.5 Definitions (`L^∞`, `f̂ ∈ L¹`, bandwidth, charges, `u_{τ,α}`, `f_Ω`, `[T₁, T₂]`) | `linftyNorm`, `linftyNormOn`, `HasFourierTransformL1`, `HasApproxBandwidth`, `leakyIntegral`, `pastCharge`, `futureCharge`, `logUncertainty`, `spikeUncertainty`, `inferenceWindow`, `potential`, `bandAnsatz` | [Defs.lean](Papers/arxiv_2412_12994/Defs.lean) |
| §2.1 LIF Sampler (firing times, threshold, spike-count bound, phases) | `prevTime`, `lastTime`, `IsLIFOutput`, `IsLIFOutput.card_le_one_add_integral_div_theta`, `IsLIFOutput.unique`, `IsLIFOutput.rescale`, `exists_isLIFOutput` | [Sampler.lean](Papers/arxiv_2412_12994/Sampler.lean) |
| §3.1 Sensitivity (Lemma 3.1, Lemma 3.2, `W(L¹, L^∞)`) | `norm_potential_sub_le`, `potential_leakage_linfty_bound`, `wienerAmalgamL1Linf`, `wienerAmalgamLinfL1`, `convolution_wienerAmalgam_linfty_le`, `potential_spike_wienerAmalgam_bound` | [Sensitivity.lean](Papers/arxiv_2412_12994/Sensitivity.lean) |
| §3.2 Bandwidth-1 Recovery (Lemma 3.3) | `expPastFilter`, `expPastKernel`, `perfect_reconstruction_bound`, `perfect_reconstruction_bound_bandAnsatz` | [PerfectRecovery.lean](Papers/arxiv_2412_12994/PerfectRecovery.lean) |
| §§2.4–2.5 & §§3.3–3.4 Main Theorems (Theorem 2.1 & simplified bound, Theorem 2.2 & Wasserstein-1 identity, Proposition 3.4, Theorem 3.5) | `prop_bandwidth_one`, `main_plus`, `main_plus_of_one_le`, `main_theorem`, `main_theorem_simple`, `IsModelClass`, `model_encoding_stability`, `empiricalSpikeMeasure`, `wassersteinEDist_one_empiricalSpikeMeasure`, `transportCost_empiricalSpikeMeasure_eq_iInf`, `exists_nonzero_lif_signal_witness` | [MainTheorems.lean](Papers/arxiv_2412_12994/MainTheorems.lean) |
| End Note 2 & §4.1 (Proposition 4.1, shift-invariant spaces, Riesz basis & decay) | `tsum_add_one_rpow_le`, `not_tsum_add_one_rpow_le_zero`, `not_integrableOn_rpow_Ioi_zero`, `shiftLp`, `fourier_shiftLp`, `shiftInvariantSpace`, `IsRieszShiftSystem`, `ShiftInvariantClass`, `hasApproxBandwidth_shiftInvariant` | [Models.lean](Papers/arxiv_2412_12994/Models.lean) |
| §4.2 Free-Node Spline Models (Proposition 4.3, free-node expansions & Ingham bandwidth bound) & Witnesses | `besselNormSq_shiftLp_finset_le`, `summable_shiftLp_of_separated`, `SplineFreeNodesClass`, `hasApproxBandwidth_splineFreeNodes_explicit`, `hasApproxBandwidth_splineFreeNodes`, `exists_mem_shiftInvariantClass_witness`, `exists_mem_splineFreeNodesClass_witness` | [SplineFreeNodes.lean](Papers/arxiv_2412_12994/SplineFreeNodes.lean) |
| Public Umbrella | Re-exports all seven modules | [../arxiv-2412.12994.lean](Papers/arxiv_2412_12994/) |
