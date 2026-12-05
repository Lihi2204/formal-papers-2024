# Estimations of Fourier Coefficients for Controlled Distortion of a Periodic Function

Lean 4 formalization of Vladimir Sluchak, *Estimations of Fourier Coefficients For Controlled Distortion of a Periodic Function* (`arXiv:2412.10376v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Estimations of Fourier Coefficients For Controlled Distortion of a Periodic Function*
- **Author(s)**: Vladimir Sluchak
- **Copyright**: Copyright © 2024 Vladimir Sluchak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10376 (`arXiv:2412.10376v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

All formalizations reside inside `namespace Papers.arxiv_2412_10376` and reuse `FourierSeries.realFourierCosCoeff`, `FourierSeries.realFourierSinCoeff`, `eVariationOn`, `Dynamics.IsLapSubdivision`, `Polynomial.Chebyshev.measureT`, and `TauCeti.chebyshevTNormSq`:

- **`Papers/arxiv_2412_10376.lean`**: Root umbrella module re-exporting all formalization modules.
- **`Papers/arxiv_2412_10376/TrigonometricBounds.lean`**:
  - First mean value theorem for definite integrals (`integral_mul_eq_mul_integral_of_nonneg`, `integral_mul_eq_mul_integral_of_nonpos`, `integral_mul_eq_mul_integral_of_const_sign`).
  - Quarter-period integral decomposition and alternating-sign sample representations for `a_j(f)` (`realFourierCosCoeff_two_pi_eq_sum_quarter`, `exists_realFourierCosCoeff_eq_sum_sign`, `exists_realFourierCosCoeff_eq_sum_diff`, `exists_abs_realFourierCosCoeff_le_sum_abs_diff`).
  - Total variation bound `|a_j(f)| ≤ V_0^{2π}(f) / (π j)` (`abs_realFourierCosCoeff_le_eVariationOn_div`), derivative `L¹`-norm corollary (`abs_realFourierCosCoeff_le_integral_abs_deriv_div`), piecewise-monotone extremal increment bound (`abs_realFourierCosCoeff_le_sum_lap_diffs`), and oscillation bound `|a_j(f)| ≤ (2 / π) Δ(f)` (`abs_realFourierCosCoeff_le_two_div_pi_mul_oscillation`).
  - Corresponding oscillation, total variation, and extremal increment bounds for the sine Fourier coefficients `b_j(f)` (`abs_realFourierSinCoeff_le_two_div_pi_mul_oscillation`, `abs_realFourierSinCoeff_le_eVariationOn_div`, `abs_realFourierSinCoeff_le_sum_lap_diffs`).
- **`Papers/arxiv_2412_10376/ControlledDistortion.lean`**:
  - Zero-harmonic reference properties: constant functions (`realFourierCosCoeff_const_two_pi_eq_zero`), single-mode subtraction `f(x) - a_j(f) cos(j x)` (`realFourierCosCoeff_sub_cos_mode_eq_zero`), and its minimal `L²`-deviation property (`integral_sq_sub_cos_mode_le`).
  - Sufficiency criteria for harmonic reduction `|a_j(f̃)| ≤ |a_j^0| / q`: total variation condition `V_0^{2π}(f_Δ) ≤ |a_j^0| π j / q` (`abs_realFourierCosCoeff_le_div_of_eVariationOn_le`), proximity-band variation bound `V_0^{2π}(f_Δ) ≤ N δ` (`eVariationOn_le_mul_of_inProximityBand`), extremal-count band width `δ ≤ |a_j^0| π j / (q N)` (`abs_realFourierCosCoeff_le_div_of_inProximityBand_lap`), zero-extremum equidistant case `N = 0` (`realFourierCosCoeff_eq_of_const_diff`), and oscillation band width `δ ≤ |a_j^0| π / (2 q)` (`abs_realFourierCosCoeff_le_div_of_inProximityBand_oscillation`).
- **`Papers/arxiv_2412_10376/ChebyshevAndOrthogonal.lean`**:
  - Chebyshev first-kind expansion coefficient `chebyshevCosCoeff`, explicit weighted integral formula (`chebyshevCosCoeff_eq_intervalIntegral`), and trigonometric substitution `x = cos θ` (`chebyshevCosCoeff_eq_integral_cos`).
  - Alternating sample sum and paired-difference bounds on `[0, π]` (`exists_chebyshevCosCoeff_eq_sum_sign`, `exists_abs_chebyshevCosCoeff_le_sum_abs_diff`).
  - Total variation invariance `V_0^π(f ∘ cos) = V_{-1}^1(f)` (`eVariationOn_comp_cos_Icc_zero_pi`) and Chebyshev coefficient bound `|a_j(f)| ≤ 2 V_{-1}^1(f) / (π j)` (`abs_chebyshevCosCoeff_le_two_mul_eVariationOn_div`).
  - General weighted orthogonal basis estimate `|a_j| ≤ V_a^b(f) / (j ‖N‖²)` for alternating-half-wave systems (`abs_orthogonalCoeff_le_eVariationOn_div`) and its specialization to the Chebyshev system (`abs_chebyshevCosCoeff_via_orthogonal`).
