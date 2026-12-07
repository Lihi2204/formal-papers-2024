# Quantum Gravity Corrections to Hawking Radiation via GUP

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical derivations, spacetime geometry, Parikh-Wilczek contour tunneling calculation, and thermodynamic analysis in `arXiv:2407.19268v1`.

## Formalization Notes

The items below document compiled mathematical discrepancies observed during the Lean 4 formalization of `main.tex` (`arXiv:2407.19268v1`). Each item includes the exact source location, a verified compiling counterexample under the paper's standing assumptions (`0 < M`, `0 ≤ alpha ≤ 4 M^2`) in [`Errata.lean`](Papers/arxiv_2407_19268/Errata.lean), and the sharp amended statement used in the formalization.

1. **Horizon discriminant typo (Eqs. (II.5)--(II.6), Section II, lines 122--125)**
   - **Compiled statement**: Prints `r_inner = (2M - sqrt(4M - alpha)) / 2` and `r_outer = (2M + sqrt(4M - alpha)) / 2` with `4M` in place of `4M^2`.
   - **Counterexample**: At `(M, alpha) = (2, 9)` (`printedHorizonDiscriminant_neg_counterexample`), `0 < alpha ≤ 4 M^2 = 16` holds and real roots of `g(r) = 1 - 2M/r + alpha/(4r^2)` exist, yet `4M - alpha = -1 < 0`. Even when `4M - alpha > 0` at `(M, alpha) = (2, 1)` (`printedOuterHorizon_not_root_counterexample`, `printedInnerHorizon_not_root_counterexample`), `g(printedOuterHorizon 2 1) ≠ 0` and `g(printedInnerHorizon 2 1) ≠ 0`.
   - **Formalization**: Replace `4M - alpha` by `4M^2 - alpha` (`innerHorizon`, `outerHorizon`, `gupLapse_eq_zero_iff`), matching the paper's own expressions in lines 160--161, 182, 186, 190, 195, and 229--230.

2. **Tunneling endpoint label collision (Eqs. (III.4)--(III.5), Section III, line 161)**
   - **Compiled statement**: Prints both tunneling endpoint formulas at lines 160--161 (Eqs. (III.4) and (III.5) under `eqsecnum`) with the left-hand label `r_{in}`.
   - **Witness**: `shellOut_ne_shellIn_witness` shows the upper endpoint `shellOut 2 1 (1/2) (1/10)` is strictly smaller than `shellIn 2 1 (1/10)`.
   - **Formalization**: Name the second endpoint `r_out` (`shellOut`) in agreement with the preceding prose on line 158 and the integral limits on lines 174 and 178.

3. **Contour integrand, factor-of-2 action/probability mismatch, and Hawking temperature prefactor (Section III, Eq. (III.9) line 182, Eq. (III.10) line 186, Eq. (III.11) line 190, Eq. (III.12) line 195)**
   - **Compiled statements**:
     - Line 182 (Eq. (III.9)) writes `Im S = ∫_0^omega [2 pi (2(M-omega) + sqrt(4(M-omega)^2 - alpha))] / [4(M-omega)(2(M-omega) + sqrt(4(M-omega)^2 - alpha)) - 2 alpha]` (omitting the integration differential and mixing factors of `2 r_+` and `alpha` vs `2 alpha`).
     - Eq. (III.10) (line 186) writes `Im S ≈ 2 pi [2 omega (M - omega/2) + (M/2) sqrt(4M^2 - alpha) - ((M-omega)/2) sqrt(4(M-omega)^2 - alpha)]` (`imActionPaper`), and Eq. (III.11) (line 190) writes `Gamma ≈ exp(-2 Im S) = exp(Delta S_BH)`.
     - Eq. (III.12) (line 195) writes `T_H = sqrt(4M^2 - alpha) / (2 pi [2M + sqrt(4M^2 - alpha)]^2)` (`hawkingTempPaper`).
   - **Counterexamples**:
     - `printedIntegrand_mismatch_counterexample`: at `(M, alpha, omega) = (1, 0, 1/2)`, integrating line 182's integrand over `[0, 1/2]` gives `(pi / 2) log 2`, which differs strictly from both `imActionCorrected 1 0 (1/2) = 3 pi / 2` and `imActionPaper 1 0 (1/2) = 3 pi`.
     - `tunnelingProbPaper_ne_exp_deltaSBH_counterexample`: at `(M, alpha, omega) = (2, 1, 1/2)`, `tunnelingProbPaper = exp(2 * deltaSBH) < exp(deltaSBH)`.
     - `hawkingTempPaper_ne_classical_counterexample`: at `(M, alpha) = (1, 0)`, `hawkingTempPaper 1 0 = 1 / (16 pi)` rather than the classical Schwarzschild temperature `1 / (8 pi) = surfaceGravity 1 0 / (2 pi)` (note also that the red classical curve in Figure `bt.jpeg` plots `1 / (8 pi M)` while the blue GUP curve plots `hawkingTempPaper`).
   - **Formalization**: Using the semicircle half-residue `pi * Res` yields `imActionCorrected` (`pi [...]`), preserving `tunnelingProbCorrected = exp(Delta S_BH)` and `hawkingTemp = sqrt(4M^2 - alpha) / (pi [2M + sqrt(4M^2 - alpha)]^2) = kappa / (2 pi)`.

4. **Reissner-Nordström charge identification (Eq. (III.13), Section III, line 199)**
   - **Compiled statement**: Identifies `alpha = Q^2` when comparing the GUP-corrected black hole with the Reissner-Nordström black hole of charge `Q`.
   - **Counterexample**: `rnCharge_alpha_eq_Q_sq_counterexample` shows at `(M, Q, r) = (2, 1, 4)` that `gupLapse 2 (Q^2) r ≠ rnLapse 2 Q r`, `outerHorizon 2 (Q^2) ≠ rnOuterHorizon 2 Q`, and neither `hawkingTemp 2 (Q^2)` nor `hawkingTempPaper 2 (Q^2)` matches `rnHawkingTemp 2 Q`.
   - **Formalization**: Because `g(r) = 1 - 2M/r + alpha/(4r^2)`, the exact Reissner-Nordström correspondence is `alpha = 4 Q^2` (`gupLapse_four_mul_sq_eq_rnLapse`, `outerHorizon_four_mul_sq_eq_rnOuterHorizon`, `hawkingTemp_four_mul_sq_eq_rnHawkingTemp`).

5. **Remnant temperature and sign of the pair correlation `chi` (Section IV, lines 218--220 and 233)**
   - **Compiled statements**: Line 218 states that the remnant is left "with finite mass and with maximum temperature", and line 233 asserts unconditionally that "the value of the correlation function is nonzero" for emitted energies `omega_1, omega_2`.
   - **Counterexamples**:
     - `remnantMass_temp_lt_maxHawkingTemp_witness`: for any `alpha > 0`, the minimum horizon-forming mass `remnantMass alpha = sqrt(alpha) / 2` has `hawkingTemp = 0`, strictly below `maxHawkingTemp alpha` attained at `peakTempMass alpha = sqrt(alpha / 3) > remnantMass alpha`.
     - `exists_chi_eq_zero_counterexample`: because `entropyPrimitive alpha` is strictly convex on `[peakTempMass alpha, infty)` (`chi > 0`) and strictly concave on `[remnantMass alpha, peakTempMass alpha]` (`chi < 0`), at `alpha = 1`, `omega_1 = omega_2 = 1/50`, there exists `M_0 ∈ (56/100, 70/100)` satisfying `remnantMass 1 < M_0 - omega_1 - omega_2` for which `chiCorrected = 0` and `chiPaper = 0`.
   - **Formalization**: `hawkingTemp` attains its global maximum `maxHawkingTemp alpha` at `peakTempMass alpha = sqrt(alpha / 3)` and vanishes at the extremal remnant `remnantMass alpha = sqrt(alpha) / 2`; the pair correlation `chi` is strictly positive whenever the emission stays in `[peakTempMass alpha, infty)` (`chiCorrected_pos_of_superPeak`) and strictly negative whenever it lies within `[remnantMass alpha, peakTempMass alpha]` (`chiCorrected_neg_of_subPeak`).

## Source & Attribution

- **Title**: *Quantum Gravity Corrections to Hawking Radiation via GUP*
- **Author(s)**: Gaurav Bhandari, S. D. Pathak, Manabendra Sharma, Maxim Yu Khlopov
- **Copyright**: Copyright © 2024 Gaurav Bhandari, S. D. Pathak, Manabendra Sharma, Maxim Yu Khlopov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19268 (`arXiv:2407.19268v1`); arXiv gr-qc (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All results in `Papers.arxiv_2407_19268` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or open-conjecture hypotheses. Where the compiled preprint `arXiv:2407.19268v1` exhibits factor, discriminant, or sign discrepancies (see `## Formalization Notes`), both the source expressions and their verified corrections are formalized and explicitly compared.

## Module Map

- [`Papers/arxiv-2407.19268.lean`](Papers/arxiv_2407_19268/): Top-level public export of the formalization.
- [`Defs.lean`](Papers/arxiv_2407_19268/Defs.lean): Quadratic GUP inequality and minimal length bound `sqrt(alpha) * L_P`, classical and GUP-corrected lapse functions (`g(r)` and its `O(r^-3)` truncation), inner and outer horizons, Bekenstein-Hawking entropy `S_BH`, tunneling action/probability definitions, Hawking temperature, and radial null velocities.
- [`Metric.lean`](Papers/arxiv_2407_19268/Metric.lean): 4D Lorentzian static GUP-Schwarzschild and Painlevé-Gullstrand spacetime metrics of signature `(3, 1)`, smooth diffeomorphism `pgDiffeomorph` and metric pullback equivalence on the exterior domain, horizon light-cone tipping, and self-gravitating (`M - omega`) radial null vector characterizations.
- [`Tunneling.lean`](Papers/arxiv_2407_19268/Tunneling.lean): Complexified outgoing radial null velocity, simple-pole residue evaluation at `outerHorizon`, Cauchy principal value and semicircle contour deformation limits, frequency integration via `entropyPrimitive`, Bekenstein-Hawking relation `Gamma = exp(Delta S_BH)`, and first-order Hawking temperature expansion.
- [`Thermodynamics.lean`](Papers/arxiv_2407_19268/Thermodynamics.lean): Surface gravity identity `T_H = kappa / (2 pi)`, classical `M -> 0^+` divergence, exact Reissner-Nordström correspondence at `alpha = 4 Q^2`, remnant mass `sqrt(alpha) / 2` and unique temperature maximum at `sqrt(alpha / 3)`, Figure 1 (`bt.jpeg`, `alpha = 3 / 2`) profile comparisons, entropy convexity/concavity, and pair correlation `chi` sign regimes.
- [`Errata.lean`](Papers/arxiv_2407_19268/Errata.lean): Compiling counterexamples under the standing hypotheses of `arXiv:2407.19268v1` witnessing each statement discrepancy documented in `## Formalization Notes`.
