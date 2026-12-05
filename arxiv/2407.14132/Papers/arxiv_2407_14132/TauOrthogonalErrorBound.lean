module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rik Hoekstra, Daan Crommelin, Wouter
   Edeling, "Reduced Data-Driven Turbulence Closure for Capturing Long-Term Statistics",
   arXiv:2407.14132, https://arxiv.org/abs/2407.14132, DOI:
   https://doi.org/10.1016/j.compfluid.2024.106469. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14132.TauOrthogonalSurrogate
public import Papers.arxiv_2407_14132.TauOrthogonalAnalytic
public import Papers.arxiv_2407_14132.SpectralDiscretization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Post-Correction QoI Error Identities and Upper Bounds (Appendix D)

Formalization of Appendix D (`\label{app:error in correction}`,
`main.tex`, `lines 897–1042`) of Rik Hoekstra, Daan Crommelin,
and Wouter Edeling, *Reduced Data-Driven Turbulence Closure for Capturing Long-Term Statistics*:

1. **Post-correction enstrophy identity (`lines 910–957`)**:
   - `Papers.arxiv_2407_14132.toCorrectedVorticity` and
     `Papers.arxiv_2407_14132.enstrophy_toCorrectedVorticity_eq`, showing that for any
     tau-orthogonal pattern family the post-correction QoI splits into the target reference value
     plus a quadratic residual.
   - `Papers.arxiv_2407_14132.twoBand_lowBand_enstrophy_residual_eq`,
     `Papers.arxiv_2407_14132.enstrophyRelError` (`\label{eq: error term tussen 1}`, `line 956`),
     and `Papers.arxiv_2407_14132.twoBand_lowBand_enstrophy_relError_eq`.
2. **Generalized angle, Cauchy-Schwarz enstrophy bounds, and denominator-dropping counterexample
   (`lines 962–975`)**:
   - `Papers.arxiv_2407_14132.genAngleCos` (`line 962`) and
     `Papers.arxiv_2407_14132.one_sub_sq_mul_le_discrim` (`line 965`).
   - `Papers.arxiv_2407_14132.abs_enstrophyRelError_le_intermediate` (`line 969`),
     `Papers.arxiv_2407_14132.abs_enstrophyRelError_le_three_term_cs` (unconditional
     Cauchy-Schwarz bound for $\Delta Q_2 \ge 0$), and
     `Papers.arxiv_2407_14132.abs_enstrophyRelError_le_three_term` (`line 974`, for
     $\Delta Q_2 \ge 0$ and $E \ne 0$).
   - `Papers.arxiv_2407_14132.enstrophyRelError_drop_denom_counterexample_witness65`: explicit
     witness on `witnessPsi65`, `witnessOmega65` showing that dropping $\Delta Q_2 < 0$ from the
     denominator (`line 971`) strictly underestimates $|\epsilon|$.
3. **Post-correction energy identity and 6-term relative energy error bounds (`lines 981–1041`)**:
   - `Papers.arxiv_2407_14132.toCorrectedStream` (`line 985`) and
     `Papers.arxiv_2407_14132.energy_toCorrectedStream_eq` (`line 1017`).
   - `Papers.arxiv_2407_14132.twoBand_lowBand_energy_residual_eq`,
     `Papers.arxiv_2407_14132.energyRelError` (`line 1022`), and
     `Papers.arxiv_2407_14132.twoBand_lowBand_energy_relError_eq`.
   - `Papers.arxiv_2407_14132.abs_energyRelError_le_six_term` (`lines 1026–1034`),
     `Papers.arxiv_2407_14132.abs_energyRelError_le_six_term_0_15` (`line 1039`), and
     `Papers.arxiv_2407_14132.abs_energyRelError_le_six_term_16_21` (`line 1041`, using the sharp
     spectral lower bound $241 = 15^2 + 4^2$ on $\hat{R}_{[16,21]}$).

## Formalization Notes

1. Dropping $\Delta Q_2$ from the denominator of `\label{eq: error term tussen 1}` (`line 971`)
   is valid only when $\Delta Q_2 \ge 0$; for $-Z < \Delta Q_2 < 0$ (where $Z_{HF} = Z + \Delta Q_2
   > 0$), the denominator shrinks and dropping $\Delta Q_2$ underestimates $|\epsilon|$ by up to
   a factor of $2$ at $\Delta Q_2 = -Z / 2$, as proved in
   `Papers.arxiv_2407_14132.enstrophyRelError_drop_denom_counterexample_witness65`.
2. In `line 974`, the third denominator writes $|E|$ rather than $\sqrt{SZ}$; by Cauchy-Schwarz
   $|E| \le \sqrt{SZ}$, so the `line 974` bound holds whenever $\Delta Q_2 \ge 0$ and $E \ne 0$,
   while `abs_enstrophyRelError_le_three_term_cs` holds unconditionally for $\Delta Q_2 \ge 0$.
3. In `line 1041`, the inverse-Laplacian bound for the round filter $\hat{R}_{[16,21]}$ cites
   $k_{\min} = 16$ ($1 / 16^2 = 1 / 256$), whereas the round cutoff $\|\mathbf{k}\|_2 \ge 15.5$
   admits modes such as $(15, 4)$ with $\|\mathbf{k}\|_2^2 = 241 < 256$; the sharp bound
   $|F| \le (1 / 241) S$ is used in
   `Papers.arxiv_2407_14132.abs_energyRelError_le_six_term_16_21`.
-/

namespace Papers.arxiv_2407_14132

public section

open scoped BigOperators InnerProductSpace

/-! ### Private Helpers -/

private lemma twoBand_lowBand_filter_patterns
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R_low R_high : H →L[ℝ] H}
    (h_idem_low : R_low.comp R_low = R_low)
    (h_disj_lh : R_low.comp R_high = 0)
    (ψ_star ω_star : H) :
    R_low (twoBandPatterns R_low R_high ψ_star ω_star 0) =
        bandPattern1 (R_low ψ_star) (R_low ω_star) ∧
      R_low (twoBandPatterns R_low R_high ψ_star ω_star 1) =
        bandPattern2 (R_low ψ_star) (R_low ω_star) ∧
      R_low (twoBandPatterns R_low R_high ψ_star ω_star 2) = 0 ∧
      R_low (twoBandPatterns R_low R_high ψ_star ω_star 3) = 0 := by
  have hR_idem : ∀ x : H, R_low (R_low x) = R_low x := fun x ↦ DFunLike.congr_fun h_idem_low x
  have hR_disj : ∀ x : H, R_low (R_high x) = 0 := fun x ↦ DFunLike.congr_fun h_disj_lh x
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [twoBandPatterns_zero, bandPattern1_def, map_sub, map_neg, map_smul, hR_idem]
  · simp [twoBandPatterns_one, bandPattern2_def, map_add, map_smul, hR_idem]
  · simp [twoBandPatterns_two, bandPattern1_def, map_sub, map_neg, map_smul, hR_disj]
  · simp [twoBandPatterns_three, bandPattern2_def, map_add, map_smul, hR_disj]

private lemma twoBand_lowBand_surrogate_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R_low R_high : H →L[ℝ] H}
    (h_idem_low : R_low.comp R_low = R_low)
    (h_disj_lh : R_low.comp R_high = 0)
    {ψ_star ω_star : H}
    (hD : bandDiscrim (R_low ψ_star) (R_low ω_star) ≠ 0)
    (dQ : Fin 4 → ℝ) :
    let S := bandStreamSq (R_low ψ_star)
    let E := bandEnergy (R_low ψ_star) (R_low ω_star)
    let Z := bandEnstrophy (R_low ω_star)
    let D := bandDiscrim (R_low ψ_star) (R_low ω_star)
    let V := twoBandGrad R_low R_high ψ_star ω_star
    let P := twoBandPatterns R_low R_high ψ_star ω_star
    let R := twoBandLinearFilter R_low R_high
    (∑ i : Fin 4, tauForcingCoeff dQ V P R i • R_low (P i)) =
      ((-(dQ 0 * Z) + dQ 1 * E) / D) • R_low ψ_star +
        ((-(dQ 0 * E) + dQ 1 * S) / D) • R_low ω_star := by
  intro S E Z D V P R
  have hZ : Z ≠ 0 := bandEnstrophy_ne_zero_of_bandDiscrim_ne_zero hD
  have hS : S ≠ 0 := bandStreamSq_ne_zero_of_bandDiscrim_ne_zero hD
  obtain ⟨hP0, hP1, hP2, hP3⟩ := twoBand_lowBand_filter_patterns h_idem_low h_disj_lh ψ_star ω_star
  have hτ0 : tauForcingCoeff dQ V P R 0 = dQ 0 * Z / D := by
    rw [tauForcingCoeff_apply]
    dsimp [V, P, R]
    rw [twoBandGrad_zero, twoBandLinearFilter_apply, twoBandFilter_zero,
      ContinuousLinearMap.coe_coe, hP0, inner_neg_psi_bandPattern1 hZ]
    dsimp [D, Z]
    field_simp [hD, hZ]
  have hτ1 : tauForcingCoeff dQ V P R 1 = dQ 1 * S / D := by
    rw [tauForcingCoeff_apply]
    dsimp [V, P, R]
    rw [twoBandGrad_one, twoBandLinearFilter_apply, twoBandFilter_one,
      ContinuousLinearMap.coe_coe, hP1, inner_omega_bandPattern2 hS]
    dsimp [D, S]
    field_simp [hD, hS]
  rw [Fin.sum_univ_four]
  dsimp [P]
  rw [hP0, hP1, hP2, hP3, hτ0, hτ1, smul_zero, smul_zero, add_zero, add_zero,
    bandPattern1_def, bandPattern2_def]
  have hcψ : -(dQ 0 * Z / D) + (dQ 1 * S / D) * (E / S) = (-(dQ 0 * Z) + dQ 1 * E) / D := by
    field_simp [hD, hS]
  have hcω : -((dQ 0 * Z / D) * (E / Z)) + dQ 1 * S / D = (-(dQ 0 * E) + dQ 1 * S) / D := by
    field_simp [hD, hZ]
  dsimp [Z, E, S] at hcψ hcω ⊢
  rw [← hcψ, ← hcω]
  module

/-! ### 1. Post-Correction Enstrophy Identity -/

section PostCorrectionEnstrophy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Post-correction vorticity field $\bar{\omega}^{n+1}_{LF} = \bar{\omega}^{n+1^*} +
\sum_{i=1}^d \tau_i P_i^*$ produced by the additive tau-orthogonal nudging update. -/
noncomputable def toCorrectedVorticity {d : ℕ} (ω_star : H) (dQ : Fin d → ℝ)
    (V P : Fin d → H) (R : Fin d → (H →ₗ[ℝ] H)) : H :=
  ω_star + tauSurrogate (tauForcingCoeff dQ V P R) P

lemma toCorrectedVorticity_def {d : ℕ} (ω_star : H) (dQ : Fin d → ℝ)
    (V P : Fin d → H) (R : Fin d → (H →ₗ[ℝ] H)) :
    toCorrectedVorticity ω_star dQ V P R =
      ω_star + tauSurrogate (tauForcingCoeff dQ V P R) P := by
  rfl

/-- Exact post-correction quadratic QoI decomposition for any tau-orthogonal pattern family:
when $V_{i_0} = R_{i_0}\omega^*$ and $\langle V_{i_0}, R_{i_0} P_{i_0}\rangle \ne 0$, the
post-correction enstrophy-type functional equals the target value plus a quadratic residual. -/
theorem enstrophy_toCorrectedVorticity_eq {d : ℕ} {ω_star : H} {dQ : Fin d → ℝ}
    {V P : Fin d → H} {R : Fin d → (H →ₗ[ℝ] H)}
    (hP : IsTauOrthogonalPatterns V R P) (i₀ : Fin d)
    (hdiag : ⟪V i₀, R i₀ (P i₀)⟫_ℝ ≠ 0) (hV : V i₀ = R i₀ ω_star) :
    (1 / 2 : ℝ) * ⟪R i₀ (toCorrectedVorticity ω_star dQ V P R),
        R i₀ (toCorrectedVorticity ω_star dQ V P R)⟫_ℝ =
      ((1 / 2 : ℝ) * ⟪R i₀ ω_star, R i₀ ω_star⟫_ℝ + dQ i₀) +
        (1 / 2 : ℝ) * ⟪∑ i, tauForcingCoeff dQ V P R i • R i₀ (P i),
          ∑ i, tauForcingCoeff dQ V P R i • R i₀ (P i)⟫_ℝ := by
  have hRs :
      R i₀ (tauSurrogate (tauForcingCoeff dQ V P R) P) =
        ∑ i, tauForcingCoeff dQ V P R i • R i₀ (P i) := by
    simp [tauSurrogate_def, map_sum, map_smul]
  have hcross : ⟪R i₀ (tauSurrogate (tauForcingCoeff dQ V P R) P), R i₀ ω_star⟫_ℝ = dQ i₀ := by
    rw [real_inner_comm, ← hV]
    exact inner_tauSurrogate_tauForcingCoeff hP i₀ hdiag
  have hcross' : ⟪R i₀ ω_star, R i₀ (tauSurrogate (tauForcingCoeff dQ V P R) P)⟫_ℝ = dQ i₀ := by
    rw [real_inner_comm, hcross]
  rw [toCorrectedVorticity_def, map_add, inner_add_left, inner_add_right, inner_add_right,
    hcross, hcross', hRs]
  ring

/-- Closed-form low-band quadratic enstrophy residual for the 2-band 4-QoI tau-orthogonal
surrogate when `bandDiscrim (R_low ψ_star) (R_low ω_star) ≠ 0`. -/
theorem twoBand_lowBand_enstrophy_residual_eq
    {R_low R_high : H →L[ℝ] H}
    (h_idem_low : R_low.comp R_low = R_low)
    (h_disj_lh : R_low.comp R_high = 0)
    {ψ_star ω_star : H}
    (hD : bandDiscrim (R_low ψ_star) (R_low ω_star) ≠ 0)
    (dQ : Fin 4 → ℝ) :
    let V := twoBandGrad R_low R_high ψ_star ω_star
    let P := twoBandPatterns R_low R_high ψ_star ω_star
    let R := twoBandLinearFilter R_low R_high
    let S := bandStreamSq (R_low ψ_star)
    let E := bandEnergy (R_low ψ_star) (R_low ω_star)
    let Z := bandEnstrophy (R_low ω_star)
    (1 / 2 : ℝ) * ⟪∑ i, tauForcingCoeff dQ V P R i • R 1 (P i),
        ∑ i, tauForcingCoeff dQ V P R i • R 1 (P i)⟫_ℝ =
      (Z * dQ 0 ^ 2 + S * dQ 1 ^ 2 - 2 * E * dQ 0 * dQ 1) / (4 * (S * Z - E ^ 2)) := by
  intro V P R S E Z
  let D := bandDiscrim (R_low ψ_star) (R_low ω_star)
  have hdet : S * Z - E ^ 2 ≠ 0 := by
    intro hz
    apply hD
    rw [bandDiscrim_def]
    linarith
  have hD_eq : D = 2 * (S * Z - E ^ 2) := by
    dsimp [D]
    rw [bandDiscrim_def]
    ring
  have hsum :
      (∑ i : Fin 4, tauForcingCoeff dQ V P R i • R 1 (P i)) =
        ((-(dQ 0 * Z) + dQ 1 * E) / D) • R_low ψ_star +
          ((-(dQ 0 * E) + dQ 1 * S) / D) • R_low ω_star := by
    simpa [R, twoBandLinearFilter_apply, twoBandFilter_one] using
      twoBand_lowBand_surrogate_eq h_idem_low h_disj_lh hD dQ
  have hψψ : ⟪R_low ψ_star, R_low ψ_star⟫_ℝ = 2 * S := by
    dsimp [S]
    rw [bandStreamSq_def]
    ring
  have hωω : ⟪R_low ω_star, R_low ω_star⟫_ℝ = 2 * Z := by
    dsimp [Z]
    rw [bandEnstrophy_def]
    ring
  have hωψ : ⟪R_low ω_star, R_low ψ_star⟫_ℝ = -2 * E := by
    dsimp [E]
    rw [real_inner_comm, bandEnergy_def]
    ring
  have hψω : ⟪R_low ψ_star, R_low ω_star⟫_ℝ = -2 * E := by
    rw [real_inner_comm, hωψ]
  rw [hsum, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hψψ, hωω, hωψ, hψω, hD_eq]
  obtain ⟨u, hu, hu_ne⟩ : ∃ u, u = S * Z - E ^ 2 ∧ u ≠ 0 := ⟨S * Z - E ^ 2, rfl, hdet⟩
  rw [← hu]
  field_simp [hu_ne]
  rw [hu]
  ring

/-- Relative post-correction enstrophy error $\epsilon_Z$ relating
$Z_{LF} = (1 + \epsilon_Z) Z_{HF}$ where $Z_{HF} = Z + \Delta Q_2$. -/
noncomputable def enstrophyRelError (S E Z dQ₀ dQ₁ : ℝ) : ℝ :=
  (Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 - 2 * E * dQ₀ * dQ₁) / (4 * (S * Z - E ^ 2) * (Z + dQ₁))

lemma enstrophyRelError_def (S E Z dQ₀ dQ₁ : ℝ) :
    enstrophyRelError S E Z dQ₀ dQ₁ =
      (Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 - 2 * E * dQ₀ * dQ₁) / (4 * (S * Z - E ^ 2) * (Z + dQ₁)) := by
  rfl

/-- Exact relative error identity $Z_{LF} = (1 + \epsilon_Z) Z_{HF}$ for the post-correction
low-band enstrophy in the 2-band 4-QoI system whenever $Z_{HF} = Z + \Delta Q_2 \ne 0$. -/
theorem twoBand_lowBand_enstrophy_relError_eq
    {R_low R_high : H →L[ℝ] H}
    (h_idem_low : R_low.comp R_low = R_low)
    (h_disj_lh : R_low.comp R_high = 0)
    {ψ_star ω_star : H}
    (hD : bandDiscrim (R_low ψ_star) (R_low ω_star) ≠ 0)
    (dQ : Fin 4 → ℝ)
    (hZHF : bandEnstrophy (R_low ω_star) + dQ 1 ≠ 0) :
    let S := bandStreamSq (R_low ψ_star)
    let E := bandEnergy (R_low ψ_star) (R_low ω_star)
    let Z := bandEnstrophy (R_low ω_star)
    let V := twoBandGrad R_low R_high ψ_star ω_star
    let P := twoBandPatterns R_low R_high ψ_star ω_star
    let R := twoBandLinearFilter R_low R_high
    let Z_HF := Z + dQ 1
    let Z_LF := bandEnstrophy (R_low (toCorrectedVorticity ω_star dQ V P R))
    Z_LF = (1 + enstrophyRelError S E Z (dQ 0) (dQ 1)) * Z_HF := by
  intro S E Z V P R Z_HF Z_LF
  have hS : S ≠ 0 := bandStreamSq_ne_zero_of_bandDiscrim_ne_zero hD
  have hZ : Z ≠ 0 := bandEnstrophy_ne_zero_of_bandDiscrim_ne_zero hD
  have hdet : S * Z - E ^ 2 ≠ 0 := by
    intro hz
    apply hD
    rw [bandDiscrim_def]
    linarith
  obtain ⟨hP0, hP1, hP2, hP3⟩ := twoBand_lowBand_filter_patterns h_idem_low h_disj_lh ψ_star ω_star
  have hdiag : ⟪V 1, R 1 (P 1)⟫_ℝ ≠ 0 := by
    dsimp [V, R]
    rw [twoBandGrad_one, twoBandLinearFilter_apply, twoBandFilter_one,
      ContinuousLinearMap.coe_coe, hP1, inner_omega_bandPattern2 hS]
    exact div_ne_zero hD hS
  have hcross1 :
      ⟪R_low (tauSurrogate (tauForcingCoeff dQ V P R) P), R_low ω_star⟫_ℝ = dQ 1 := by
    rw [real_inner_comm]
    have hV1 : V 1 = R_low ω_star := twoBandGrad_one R_low R_high ψ_star ω_star
    have hR1 : R 1 = (R_low : H →ₗ[ℝ] H) := by
      dsimp [R]
      rw [twoBandLinearFilter_apply, twoBandFilter_one]
    have hR1_app : R_low (tauSurrogate (tauForcingCoeff dQ V P R) P) =
        R 1 (tauSurrogate (tauForcingCoeff dQ V P R) P) := by
      rw [hR1, ContinuousLinearMap.coe_coe]
    rw [← hV1, hR1_app, inner_tauSurrogate_eq_sum, Fin.sum_univ_four]
    have h10 : ⟪V 1, R 1 (P 0)⟫_ℝ = 0 := by
      rw [hV1, hR1, ContinuousLinearMap.coe_coe, hP0, inner_omega_bandPattern1 hZ]
    have h12 : ⟪V 1, R 1 (P 2)⟫_ℝ = 0 := by
      rw [hV1, hR1, ContinuousLinearMap.coe_coe, hP2, inner_zero_right]
    have h13 : ⟪V 1, R 1 (P 3)⟫_ℝ = 0 := by
      rw [hV1, hR1, ContinuousLinearMap.coe_coe, hP3, inner_zero_right]
    rw [h10, h12, h13, mul_zero, mul_zero, mul_zero, zero_add, add_zero, add_zero,
      tauForcingCoeff_apply, div_mul_cancel₀ _ hdiag]
  have hcross1' :
      ⟪R_low ω_star, R_low (tauSurrogate (tauForcingCoeff dQ V P R) P)⟫_ℝ = dQ 1 := by
    rw [real_inner_comm, hcross1]
  have hRs :
      R_low (tauSurrogate (tauForcingCoeff dQ V P R) P) =
        ∑ i, tauForcingCoeff dQ V P R i • R 1 (P i) := by
    simp [tauSurrogate_def, map_sum, map_smul, R, twoBandLinearFilter_apply, twoBandFilter_one]
  have hZLF_expand :
      Z_LF = Z_HF +
        (1 / 2 : ℝ) * ⟪∑ i, tauForcingCoeff dQ V P R i • R 1 (P i),
          ∑ i, tauForcingCoeff dQ V P R i • R 1 (P i)⟫_ℝ := by
    dsimp [Z_LF, Z_HF, Z]
    rw [bandEnstrophy_def, bandEnstrophy_def, toCorrectedVorticity_def, map_add, inner_add_left,
      inner_add_right, inner_add_right, hcross1, hcross1', hRs]
    ring
  rw [hZLF_expand, twoBand_lowBand_enstrophy_residual_eq h_idem_low h_disj_lh hD dQ,
    enstrophyRelError_def]
  dsimp [S, E, Z, Z_HF]
  field_simp [hdet, hZHF]

end PostCorrectionEnstrophy

/-! ### 2. Generalized Angle, Enstrophy Bounds, and Denominator-Dropping Counterexample -/

section EnstrophyErrorBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cosine of the generalized angle $\cos \theta_{u,v} = \langle u, v\rangle / (\|u\|\|v\|)$
between two vectors in a real inner product space. -/
noncomputable def genAngleCos (u v : H) : ℝ :=
  ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)

lemma genAngleCos_def (u v : H) :
    genAngleCos u v = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := by
  rfl

/-- Lower bound on the Gram determinant $SZ - E^2 \ge (1 - c^2) SZ > 0$ when
$|\cos\theta_{u,v}| \le c < 1$ and $u, v \ne 0$. -/
theorem one_sub_sq_mul_le_discrim {u v : H} (hu : u ≠ 0) (hv : v ≠ 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hang : |genAngleCos u v| ≤ c) :
    (1 - c ^ 2) * (bandStreamSq u * bandEnstrophy v) ≤
      bandStreamSq u * bandEnstrophy v - bandEnergy u v ^ 2 ∧
    0 < bandDiscrim u v := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hprod_pos : 0 < ‖u‖ * ‖v‖ := mul_pos hu_pos hv_pos
  have hsq_le : (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ^ 2 ≤ c ^ 2 := by
    rw [genAngleCos_def] at hang
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hc0]; exact hang)
  have hinner_sq : ⟪u, v⟫_ℝ ^ 2 ≤ c ^ 2 * (⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ) := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hprod_pos)] at hsq_le
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith [show (‖u‖ * ‖v‖) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 by ring]
  have hSZ_eq : bandStreamSq u * bandEnstrophy v = (1 / 4 : ℝ) * (⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ) := by
    rw [bandStreamSq_def, bandEnstrophy_def]
    ring
  have hE_eq : bandEnergy u v ^ 2 = (1 / 4 : ℝ) * ⟪u, v⟫_ℝ ^ 2 := by
    rw [bandEnergy_def]
    ring
  have hE_le : bandEnergy u v ^ 2 ≤ c ^ 2 * (bandStreamSq u * bandEnstrophy v) := by
    rw [hE_eq, hSZ_eq]
    linarith
  have hmain : (1 - c ^ 2) * (bandStreamSq u * bandEnstrophy v) ≤
      bandStreamSq u * bandEnstrophy v - bandEnergy u v ^ 2 := by
    linarith [show (1 - c ^ 2) * (bandStreamSq u * bandEnstrophy v) =
      bandStreamSq u * bandEnstrophy v - c ^ 2 * (bandStreamSq u * bandEnstrophy v) by ring]
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hS_pos : 0 < bandStreamSq u := by
    rw [bandStreamSq_def, real_inner_self_eq_norm_sq]
    positivity
  have hZ_pos : 0 < bandEnstrophy v := by
    rw [bandEnstrophy_def, real_inner_self_eq_norm_sq]
    positivity
  have hD_pos : 0 < bandDiscrim u v := by
    rw [bandDiscrim_def]
    have hmul_pos : 0 < (1 - c ^ 2) * (bandStreamSq u * bandEnstrophy v) :=
      mul_pos hc2 (mul_pos hS_pos hZ_pos)
    linarith
  exact ⟨hmain, hD_pos⟩

/-- Intermediate upper bound on $|\epsilon_Z|$ obtained by replacing $SZ - E^2$ in the denominator
by $(1 - c^2) SZ$. -/
theorem abs_enstrophyRelError_le_intermediate {u v : H} (hu : u ≠ 0) (hv : v ≠ 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hang : |genAngleCos u v| ≤ c)
    (dQ₀ dQ₁ : ℝ) (hZHF : bandEnstrophy v + dQ₁ ≠ 0) :
    let S := bandStreamSq u
    let E := bandEnergy u v
    let Z := bandEnstrophy v
    |enstrophyRelError S E Z dQ₀ dQ₁| ≤
      |(Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 - 2 * E * dQ₀ * dQ₁) /
        (4 * (1 - c ^ 2) * S * Z * (Z + dQ₁))| := by
  intro S E Z
  obtain ⟨hdisc, hD_pos⟩ := one_sub_sq_mul_le_discrim hu hv hc0 hc1 hang
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hS_pos : 0 < S := bandStreamSq_pos_of_bandDiscrim_ne_zero (ne_of_gt hD_pos)
  have hZ_pos : 0 < Z := bandEnstrophy_pos_of_bandDiscrim_ne_zero (ne_of_gt hD_pos)
  have hdet_pos : 0 < S * Z - E ^ 2 := by
    have hmul : 0 < (1 - c ^ 2) * (S * Z) := mul_pos hc2 (mul_pos hS_pos hZ_pos)
    linarith
  have hZHF_pos : 0 < |Z + dQ₁| := abs_pos.mpr hZHF
  let num := Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 - 2 * E * dQ₀ * dQ₁
  rw [enstrophyRelError_def, abs_div, abs_div]
  have hd1 : |4 * (S * Z - E ^ 2) * (Z + dQ₁)| = 4 * (S * Z - E ^ 2) * |Z + dQ₁| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  have hd2 : |4 * (1 - c ^ 2) * S * Z * (Z + dQ₁)| = 4 * (1 - c ^ 2) * S * Z * |Z + dQ₁| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  rw [hd1, hd2, div_le_div_iff₀ (by positivity) (by positivity)]
  have hden_le : 4 * (1 - c ^ 2) * S * Z * |Z + dQ₁| ≤ 4 * (S * Z - E ^ 2) * |Z + dQ₁| := by
    have h1 : 4 * (1 - c ^ 2) * S * Z ≤ 4 * (S * Z - E ^ 2) := by
      linarith [show 4 * (1 - c ^ 2) * S * Z = 4 * ((1 - c ^ 2) * (S * Z)) by ring]
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hZHF_pos)
  exact mul_le_mul_of_nonneg_left hden_le (abs_nonneg num)

/-- Unconditional 3-term Cauchy-Schwarz relative enstrophy error bound valid for all $\Delta Q_2
\ge 0$ (without assuming $E \ne 0$), with $Z\sqrt{SZ}$ in the third denominator. -/
theorem abs_enstrophyRelError_le_three_term_cs {u v : H} (hu : u ≠ 0) (hv : v ≠ 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hang : |genAngleCos u v| ≤ c)
    (dQ₀ : ℝ) {dQ₁ : ℝ} (hdQ₁ : 0 ≤ dQ₁) :
    let S := bandStreamSq u
    let E := bandEnergy u v
    let Z := bandEnstrophy v
    |enstrophyRelError S E Z dQ₀ dQ₁| ≤
      (1 / (4 * (1 - c ^ 2))) *
        (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| +
          2 * |dQ₀ * dQ₁ / (Z * Real.sqrt (S * Z))|) := by
  intro S E Z
  obtain ⟨_, hD_pos⟩ := one_sub_sq_mul_le_discrim hu hv hc0 hc1 hang
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hS_pos : 0 < S := bandStreamSq_pos_of_bandDiscrim_ne_zero (ne_of_gt hD_pos)
  have hZ_pos : 0 < Z := bandEnstrophy_pos_of_bandDiscrim_ne_zero (ne_of_gt hD_pos)
  have hZHF_ge : Z ≤ Z + dQ₁ := by linarith
  have hZHF_pos : 0 < Z + dQ₁ := lt_of_lt_of_le hZ_pos hZHF_ge
  have hinter :=
    abs_enstrophyRelError_le_intermediate hu hv hc0 hc1 hang dQ₀ dQ₁ (ne_of_gt hZHF_pos)
  have hE_sq : E ^ 2 ≤ S * Z := by
    have hnn := bandDiscrim_nonneg u v
    rw [bandDiscrim_def] at hnn
    linarith
  have hE_abs : |E| ≤ Real.sqrt (S * Z) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hE_sq
  have hnum_le :
      |Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 - 2 * E * dQ₀ * dQ₁| ≤
        Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 + 2 * Real.sqrt (S * Z) * |dQ₀ * dQ₁| := by
    have htri1 :
        |Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 - 2 * E * dQ₀ * dQ₁| ≤
          |Z * dQ₀ ^ 2 + S * dQ₁ ^ 2| + |2 * E * dQ₀ * dQ₁| :=
      abs_sub _ _
    have htri2 : |Z * dQ₀ ^ 2 + S * dQ₁ ^ 2| ≤ |Z * dQ₀ ^ 2| + |S * dQ₁ ^ 2| :=
      abs_add_le _ _
    have h1 : |Z * dQ₀ ^ 2| = Z * dQ₀ ^ 2 := abs_of_nonneg (by positivity)
    have h2 : |S * dQ₁ ^ 2| = S * dQ₁ ^ 2 := abs_of_nonneg (by positivity)
    have h3 : |2 * E * dQ₀ * dQ₁| = 2 * |E| * |dQ₀ * dQ₁| := by
      rw [show 2 * E * dQ₀ * dQ₁ = 2 * E * (dQ₀ * dQ₁) by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h4 : 2 * |E| * |dQ₀ * dQ₁| ≤ 2 * Real.sqrt (S * Z) * |dQ₀ * dQ₁| := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE_abs (by norm_num)) (abs_nonneg _)
    linarith
  have hstep1 :
      |(Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 - 2 * E * dQ₀ * dQ₁) /
        (4 * (1 - c ^ 2) * S * Z * (Z + dQ₁))| ≤
        (Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 + 2 * Real.sqrt (S * Z) * |dQ₀ * dQ₁|) /
          (4 * (1 - c ^ 2) * S * Z * Z) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * (1 - c ^ 2) * S * Z * (Z + dQ₁)),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hden_ge : 4 * (1 - c ^ 2) * S * Z * Z ≤ 4 * (1 - c ^ 2) * S * Z * (Z + dQ₁) :=
      mul_le_mul_of_nonneg_left hZHF_ge (by positivity)
    calc
      |Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 - 2 * E * dQ₀ * dQ₁| * (4 * (1 - c ^ 2) * S * Z * Z) ≤
          (Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 + 2 * Real.sqrt (S * Z) * |dQ₀ * dQ₁|) *
            (4 * (1 - c ^ 2) * S * Z * Z) :=
        mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ ≤ (Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 + 2 * Real.sqrt (S * Z) * |dQ₀ * dQ₁|) *
            (4 * (1 - c ^ 2) * S * Z * (Z + dQ₁)) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have hsqrt_pos : 0 < Real.sqrt (S * Z) := Real.sqrt_pos.mpr (mul_pos hS_pos hZ_pos)
  have hsqrt_ne : Real.sqrt (S * Z) ≠ 0 := ne_of_gt hsqrt_pos
  have hrhs_eq :
      (Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 + 2 * Real.sqrt (S * Z) * |dQ₀ * dQ₁|) /
        (4 * (1 - c ^ 2) * S * Z * Z) =
      (1 / (4 * (1 - c ^ 2))) *
        (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| +
          2 * |dQ₀ * dQ₁ / (Z * Real.sqrt (S * Z))|) := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg dQ₀) (mul_nonneg (le_of_lt hZ_pos) (le_of_lt hS_pos))),
      abs_of_nonneg (div_nonneg (sq_nonneg dQ₁) (mul_nonneg (le_of_lt hZ_pos) (le_of_lt hZ_pos))),
      abs_div, abs_of_pos (mul_pos hZ_pos hsqrt_pos)]
    field_simp [hc2.ne', hS_pos.ne', hZ_pos.ne', hsqrt_ne]
    linear_combination 2 * |dQ₀ * dQ₁| * (Real.sq_sqrt (by positivity : 0 ≤ Z * S))
  linarith [hinter, hstep1, hrhs_eq]

/-- Three-term relative enstrophy error bound with $Z|E|$ in the third denominator, valid whenever
$\Delta Q_2 \ge 0$ and $E \ne 0$. -/
theorem abs_enstrophyRelError_le_three_term {u v : H} (hu : u ≠ 0) (hv : v ≠ 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hang : |genAngleCos u v| ≤ c)
    (dQ₀ : ℝ) {dQ₁ : ℝ} (hdQ₁ : 0 ≤ dQ₁)
    (hE : bandEnergy u v ≠ 0) :
    let S := bandStreamSq u
    let E := bandEnergy u v
    let Z := bandEnstrophy v
    |enstrophyRelError S E Z dQ₀ dQ₁| ≤
      (1 / (4 * (1 - c ^ 2))) *
        (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| +
          2 * |dQ₀ * dQ₁ / (Z * E)|) := by
  intro S E Z
  obtain ⟨_, hD_pos⟩ := one_sub_sq_mul_le_discrim hu hv hc0 hc1 hang
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hS_pos : 0 < S := bandStreamSq_pos_of_bandDiscrim_ne_zero (ne_of_gt hD_pos)
  have hZ_pos : 0 < Z := bandEnstrophy_pos_of_bandDiscrim_ne_zero (ne_of_gt hD_pos)
  have hcs := abs_enstrophyRelError_le_three_term_cs hu hv hc0 hc1 hang dQ₀ hdQ₁
  have hE_sq : E ^ 2 ≤ S * Z := by
    have hnn := bandDiscrim_nonneg u v
    rw [bandDiscrim_def] at hnn
    linarith
  have hE_abs : |E| ≤ Real.sqrt (S * Z) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hE_sq
  have hE_pos : 0 < |E| := abs_pos.mpr hE
  have hsqrt_pos : 0 < Real.sqrt (S * Z) := Real.sqrt_pos.mpr (mul_pos hS_pos hZ_pos)
  have hterm3 :
      |dQ₀ * dQ₁ / (Z * Real.sqrt (S * Z))| ≤ |dQ₀ * dQ₁ / (Z * E)| := by
    rw [abs_div, abs_div, abs_of_pos (mul_pos hZ_pos hsqrt_pos),
      abs_mul Z E, abs_of_pos hZ_pos,
      div_le_div_iff₀ (mul_pos hZ_pos hsqrt_pos) (mul_pos hZ_pos hE_pos)]
    have hden : Z * |E| ≤ Z * Real.sqrt (S * Z) :=
      mul_le_mul_of_nonneg_left hE_abs (le_of_lt hZ_pos)
    exact mul_le_mul_of_nonneg_left hden (abs_nonneg _)
  have hpref : 0 ≤ 1 / (4 * (1 - c ^ 2)) := by positivity
  calc
    |enstrophyRelError S E Z dQ₀ dQ₁| ≤
        (1 / (4 * (1 - c ^ 2))) *
          (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| +
            2 * |dQ₀ * dQ₁ / (Z * Real.sqrt (S * Z))|) := hcs
    _ ≤ (1 / (4 * (1 - c ^ 2))) *
          (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| +
            2 * |dQ₀ * dQ₁ / (Z * E)|) := by
      gcongr

/-- Explicit counterexample on `witnessPsi65`, `witnessOmega65` showing that when $\Delta Q_1 = 0$
and $\Delta Q_2 = -Z / 2 < 0$ (so $Z_{HF} = Z + \Delta Q_2 > 0$), dropping $\Delta Q_2$ from the
denominator strictly underestimates $|\epsilon_Z|$ (by a factor of $2$), and the 3-term upper
bound fails. -/
theorem enstrophyRelError_drop_denom_counterexample_witness65 :
    let u := lowBandFilter65 witnessPsi65
    let v := lowBandFilter65 witnessOmega65
    let S := bandStreamSq u
    let E := bandEnergy u v
    let Z := bandEnstrophy v
    let dQ₀ : ℝ := 0
    let dQ₁ : ℝ := -Z / 2
    let c := |genAngleCos u v|
    0 < Z ∧ dQ₁ < 0 ∧ 0 < Z + dQ₁ ∧ 0 ≤ c ∧ c < 1 ∧ |genAngleCos u v| ≤ c ∧
      |(Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 - 2 * E * dQ₀ * dQ₁) / (4 * (S * Z - E ^ 2) * Z)| <
        |enstrophyRelError S E Z dQ₀ dQ₁| ∧
      (1 / (4 * (1 - c ^ 2))) *
        (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| + 2 * |dQ₀ * dQ₁ / (Z * E)|) <
        |enstrophyRelError S E Z dQ₀ dQ₁| := by
  intro u v S E Z dQ₀ dQ₁ c
  have hD_pos : 0 < bandDiscrim u v := bandDiscrim_lowBand_witness65_pos
  have hS_pos : 0 < S := bandStreamSq_pos_of_bandDiscrim_ne_zero (ne_of_gt hD_pos)
  have hZ_pos : 0 < Z := bandEnstrophy_pos_of_bandDiscrim_ne_zero (ne_of_gt hD_pos)
  have hdet_pos : 0 < S * Z - E ^ 2 := by
    rw [bandDiscrim_def] at hD_pos
    linarith
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [show S = bandStreamSq u from rfl, hu0, bandStreamSq_def, inner_zero_left,
      mul_zero] at hS_pos
    exact lt_irrefl 0 hS_pos
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [show Z = bandEnstrophy v from rfl, hv0, bandEnstrophy_def, inner_zero_left,
      mul_zero] at hZ_pos
    exact lt_irrefl 0 hZ_pos
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hc_lt_one : c < 1 := by
    have hlt_sq : c ^ 2 < 1 := by
      dsimp [c, genAngleCos]
      rw [sq_abs, div_pow, div_lt_one (by positivity)]
      have hgram : ⟪u, v⟫_ℝ ^ 2 < ⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ := (bandDiscrim_pos_iff u v).mp hD_pos
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hgram
      linarith [show (‖u‖ * ‖v‖) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 by ring]
    nlinarith [abs_nonneg (genAngleCos u v)]
  have hrel_eq : |enstrophyRelError S E Z dQ₀ dQ₁| = S * Z / (8 * (S * Z - E ^ 2)) := by
    rw [enstrophyRelError_def]
    have hval :
        (Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 - 2 * E * dQ₀ * dQ₁) / (4 * (S * Z - E ^ 2) * (Z + dQ₁)) =
          S * Z / (8 * (S * Z - E ^ 2)) := by
      dsimp [dQ₀, dQ₁]
      field_simp [hdet_pos.ne', hZ_pos.ne']
      ring
    rw [hval, abs_of_pos (by positivity)]
  have hdrop_eq :
      |(Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 - 2 * E * dQ₀ * dQ₁) / (4 * (S * Z - E ^ 2) * Z)| =
        S * Z / (16 * (S * Z - E ^ 2)) := by
    have hval :
        (Z * dQ₀ ^ 2 + S * dQ₁ ^ 2 - 2 * E * dQ₀ * dQ₁) / (4 * (S * Z - E ^ 2) * Z) =
          S * Z / (16 * (S * Z - E ^ 2)) := by
      dsimp [dQ₀, dQ₁]
      field_simp [hdet_pos.ne', hZ_pos.ne']
      ring
    rw [hval, abs_of_pos (by positivity)]
  have h1c2 : 1 - c ^ 2 = (S * Z - E ^ 2) / (S * Z) := by
    dsimp [c, genAngleCos, S, E, Z]
    rw [sq_abs, bandStreamSq_def, bandEnstrophy_def, bandEnergy_def,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    field_simp [hu_norm.ne', hv_norm.ne']
  have hbound_eq :
      (1 / (4 * (1 - c ^ 2))) *
        (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| + 2 * |dQ₀ * dQ₁ / (Z * E)|) =
        S * Z / (16 * (S * Z - E ^ 2)) := by
    rw [h1c2]
    dsimp [dQ₀, dQ₁]
    simp only [zero_pow two_ne_zero, zero_div, abs_zero, zero_mul, mul_zero, zero_add, add_zero]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hZ_pos) (le_of_lt hZ_pos)))]
    field_simp [hdet_pos.ne', hZ_pos.ne']
    ring
  refine ⟨hZ_pos, by dsimp [dQ₁]; linarith, by dsimp [dQ₁]; linarith, abs_nonneg _, hc_lt_one,
    le_rfl, ?_, ?_⟩
  · rw [hdrop_eq, hrel_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hS_pos hZ_pos]
  · rw [hbound_eq, hrel_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hS_pos hZ_pos]

end EnstrophyErrorBounds

/-! ### 3. Post-Correction Energy Identity and Six-Term Relative Error Bounds -/

section PostCorrectionEnergy

/-- Post-correction stream function field $\bar{\psi}^{n+1}_{LF} = \bar{\psi}^{n+1^*} +
\nabla^{-2} \sum_{i=1}^d \tau_i P_i^*$. -/
noncomputable def toCorrectedStream {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (ψ_star : H) (Linv : H →ₗ[ℝ] H) (dQ : Fin d → ℝ)
    (V P : Fin d → H) (R : Fin d → (H →ₗ[ℝ] H)) : H :=
  ψ_star + Linv (tauSurrogate (tauForcingCoeff dQ V P R) P)

lemma toCorrectedStream_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (ψ_star : H) (Linv : H →ₗ[ℝ] H) (dQ : Fin d → ℝ)
    (V P : Fin d → H) (R : Fin d → (H →ₗ[ℝ] H)) :
    toCorrectedStream ψ_star Linv dQ V P R =
      ψ_star + Linv (tauSurrogate (tauForcingCoeff dQ V P R) P) := by
  rfl

/-- Exact post-correction energy decomposition for symmetric commuting Laplacian and inverse
Laplacian operators $L, L^{-1}$: the post-correction energy equals the target reference energy
plus the inverse-Laplacian quadratic residual. -/
theorem energy_toCorrectedStream_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} {ψ_star ω_star : H} {L Linv : H →ₗ[ℝ] H} (hL_symm : L.IsSymmetric)
    {dQ : Fin d → ℝ} {V P : Fin d → H} {R : Fin d → (H →ₗ[ℝ] H)}
    (hP : IsTauOrthogonalPatterns V R P) (i₀ : Fin d)
    (hRL : R i₀ ∘ₗ L = L ∘ₗ R i₀) (hRLinv : R i₀ ∘ₗ Linv = Linv ∘ₗ R i₀)
    (hω : ω_star = L ψ_star)
    (hLLinv : ∀ i, L (Linv (R i₀ (P i))) = R i₀ (P i))
    (hdiag : ⟪V i₀, R i₀ (P i₀)⟫_ℝ ≠ 0) (hV : V i₀ = -R i₀ ψ_star) :
    -(1 / 2 : ℝ) * ⟪R i₀ (L (toCorrectedStream ψ_star Linv dQ V P R)),
        R i₀ (toCorrectedStream ψ_star Linv dQ V P R)⟫_ℝ =
      (-(1 / 2 : ℝ) * ⟪R i₀ ψ_star, R i₀ ω_star⟫_ℝ + dQ i₀) -
        (1 / 2 : ℝ) * ⟪∑ i, tauForcingCoeff dQ V P R i • R i₀ (P i),
          Linv (∑ i, tauForcingCoeff dQ V P R i • R i₀ (P i))⟫_ℝ := by
  let τ := tauForcingCoeff dQ V P R
  let s := tauSurrogate τ P
  let C := Linv s
  let W := ∑ i, τ i • R i₀ (P i)
  have hRL_apply : ∀ x : H, R i₀ (L x) = L (R i₀ x) := fun x ↦ LinearMap.congr_fun hRL x
  have hRLinv_apply : ∀ x : H, R i₀ (Linv x) = Linv (R i₀ x) :=
    fun x ↦ LinearMap.congr_fun hRLinv x
  have hRs : R i₀ s = W := by
    dsimp [s, W]
    rw [tauSurrogate_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ map_smul (R i₀) (τ i) (P i)
  have hRC : R i₀ C = Linv W := by
    dsimp [C]
    rw [hRLinv_apply, hRs]
  have hRLC : R i₀ (L C) = W := by
    rw [hRL_apply, hRC, show W = ∑ i, τ i • R i₀ (P i) from rfl, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, hLLinv i]
  have hcross1 : ⟪R i₀ (L ψ_star), R i₀ C⟫_ℝ = -dQ i₀ := by
    rw [hRL_apply, hL_symm (R i₀ ψ_star) (R i₀ C), ← hRL_apply, hRLC, ← hRs]
    have hneg : ⟪R i₀ ψ_star, R i₀ s⟫_ℝ = -⟪-R i₀ ψ_star, R i₀ s⟫_ℝ := by
      rw [inner_neg_left, neg_neg]
    rw [hneg, ← hV, inner_tauSurrogate_tauForcingCoeff hP i₀ hdiag]
  have hcross2 : ⟪R i₀ (L C), R i₀ ψ_star⟫_ℝ = -dQ i₀ := by
    rw [real_inner_comm, hRLC, ← hRs]
    have hneg : ⟪R i₀ ψ_star, R i₀ s⟫_ℝ = -⟪-R i₀ ψ_star, R i₀ s⟫_ℝ := by
      rw [inner_neg_left, neg_neg]
    rw [hneg, ← hV, inner_tauSurrogate_tauForcingCoeff hP i₀ hdiag]
  rw [toCorrectedStream_def]
  change -(1 / 2 : ℝ) * ⟪R i₀ (L (ψ_star + C)), R i₀ (ψ_star + C)⟫_ℝ = _
  rw [map_add, map_add, map_add, inner_add_left, inner_add_right, inner_add_right,
    hcross1, hcross2, hRLC, hRC, ← hω, real_inner_comm (R i₀ ω_star) (R i₀ ψ_star)]
  ring

/-- Relative post-correction energy error $\epsilon_E$ relating $E_{LF} = (1 + \epsilon_E) E_{HF}$
where $E_{HF} = E + \Delta Q_1$ and
$F = \frac{1}{2}\langle R_1\psi^*, R_1\nabla^{-2}\psi^*\rangle$. -/
noncomputable def energyRelError (S E Z F dQ₀ dQ₁ : ℝ) : ℝ :=
  ((-E * (S * Z - E ^ 2) - Z ^ 2 * F - E * S * Z) * dQ₀ ^ 2 +
    (-S ^ 2 * E - E ^ 2 * F) * dQ₁ ^ 2 +
    (2 * S ^ 2 * Z + 2 * Z * E * F) * dQ₀ * dQ₁) /
    (4 * (S * Z - E ^ 2) ^ 2 * (E + dQ₀))

lemma energyRelError_def (S E Z F dQ₀ dQ₁ : ℝ) :
    energyRelError S E Z F dQ₀ dQ₁ =
      ((-E * (S * Z - E ^ 2) - Z ^ 2 * F - E * S * Z) * dQ₀ ^ 2 +
        (-S ^ 2 * E - E ^ 2 * F) * dQ₁ ^ 2 +
        (2 * S ^ 2 * Z + 2 * Z * E * F) * dQ₀ * dQ₁) /
        (4 * (S * Z - E ^ 2) ^ 2 * (E + dQ₀)) := by
  rfl

/-- Closed-form low-band quadratic energy residual on `GridField2D N` in terms of $S, Z, E$, and
$F = \frac{1}{2}\langle R_{\mathrm{low}}\psi^*, R_{\mathrm{low}}\nabla^{-2}\psi^*\rangle$. -/
theorem twoBand_lowBand_energy_residual_eq
    {N : ℕ} [NeZero N] (hodd : N % 2 = 1) {l m l₂ m₂ : ℕ} (hm : m < l₂)
    {ψ_star : GridField2D N} (hmean : dft2D ψ_star 0 = 0)
    (hD : bandDiscrim (roundFilterCLM N l m hodd ψ_star)
      (roundFilterCLM N l m hodd (discreteLaplacian N hodd ψ_star)) ≠ 0)
    (dQ : Fin 4 → ℝ) :
    let R_low := roundFilterCLM N l m hodd
    let R_high := roundFilterCLM N l₂ m₂ hodd
    let ω_star := discreteLaplacian N hodd ψ_star
    let Linv := discreteInvLaplacian N hodd
    let V := twoBandGrad R_low R_high ψ_star ω_star
    let P := twoBandPatterns R_low R_high ψ_star ω_star
    let R := twoBandLinearFilter R_low R_high
    let S := bandStreamSq (R_low ψ_star)
    let E := bandEnergy (R_low ψ_star) (R_low ω_star)
    let Z := bandEnstrophy (R_low ω_star)
    let F := (1 / 2 : ℝ) * ⟪R_low ψ_star, R_low (Linv ψ_star)⟫_ℝ;
    -(1 / 2 : ℝ) * ⟪∑ i, tauForcingCoeff dQ V P R i • R 0 (P i),
        Linv (∑ i, tauForcingCoeff dQ V P R i • R 0 (P i))⟫_ℝ =
      ((-E * (S * Z - E ^ 2) - Z ^ 2 * F - E * S * Z) * dQ 0 ^ 2 +
        (-S ^ 2 * E - E ^ 2 * F) * dQ 1 ^ 2 +
        (2 * S ^ 2 * Z + 2 * Z * E * F) * dQ 0 * dQ 1) /
        (4 * (S * Z - E ^ 2) ^ 2) := by
  intro R_low R_high ω_star Linv V P R S E Z F
  let D := bandDiscrim (R_low ψ_star) (R_low ω_star)
  have hdet : S * Z - E ^ 2 ≠ 0 := by
    intro hz
    apply hD
    dsimp [S, E, Z] at hz
    rw [bandDiscrim_def]
    linarith
  have hD_eq : D = 2 * (S * Z - E ^ 2) := by
    dsimp [D, S, E, Z]
    rw [bandDiscrim_def]
    ring
  have h_idem_low : R_low.comp R_low = R_low := roundFilterCLM_idempotent N l m hodd
  have h_disj_lh : R_low.comp R_high = 0 :=
    ContinuousLinearMap.ext fun f ↦ by
      dsimp [R_low, R_high]
      rw [zero_apply, roundFilterCLM_apply, roundFilterCLM_apply]
      exact LinearMap.congr_fun (roundFilter_comp_eq_zero_of_lt hodd hm) f
  have hsum :
      (∑ i : Fin 4, tauForcingCoeff dQ V P R i • R 0 (P i)) =
        ((-(dQ 0 * Z) + dQ 1 * E) / D) • R_low ψ_star +
          ((-(dQ 0 * E) + dQ 1 * S) / D) • R_low ω_star := by
    simpa [R, twoBandLinearFilter_apply, twoBandFilter_zero] using
      twoBand_lowBand_surrogate_eq h_idem_low h_disj_lh hD dQ
  have hmean_low : dft2D (R_low ψ_star) 0 = 0 := by
    rw [roundFilterCLM_apply, roundFilter_def, dft2D_spectralFilter, hmean, mul_zero]
  have hLinv_comm :
      Linv (R_low ψ_star) = R_low (Linv ψ_star) := by
    dsimp [R_low, Linv]
    rw [roundFilterCLM_apply, roundFilterCLM_apply, roundFilter_def]
    exact LinearMap.congr_fun (discreteInvLaplacian_comm_spectralFilter hodd
      (roundMask N l m) (roundMask_neg hodd)) ψ_star
  have hL_comm :
      discreteLaplacian N hodd (R_low ψ_star) = R_low ω_star := by
    dsimp [R_low, ω_star]
    rw [roundFilterCLM_apply, roundFilterCLM_apply, roundFilter_def]
    exact LinearMap.congr_fun (discreteLaplacian_comm_spectralFilter hodd
      (roundMask N l m) (roundMask_neg hodd)) ψ_star
  have hLinv_ω : Linv (R_low ω_star) = R_low ψ_star := by
    rw [← hL_comm]
    exact discreteInvLaplacian_discreteLaplacian_of_mean_zero hodd hmean_low
  have hψLψ : ⟪R_low ψ_star, Linv (R_low ψ_star)⟫_ℝ = 2 * F := by
    dsimp [F]
    rw [hLinv_comm]
    ring
  have hψLω : ⟪R_low ψ_star, Linv (R_low ω_star)⟫_ℝ = 2 * S := by
    dsimp [S]
    rw [hLinv_ω, bandStreamSq_def]
    ring
  have hωLψ : ⟪R_low ω_star, Linv (R_low ψ_star)⟫_ℝ = 2 * S := by
    rw [← discreteInvLaplacian_isSymmetric N hodd (R_low ω_star) (R_low ψ_star),
      real_inner_comm, hψLω]
  have hωLω : ⟪R_low ω_star, Linv (R_low ω_star)⟫_ℝ = -2 * E := by
    dsimp [E]
    rw [hLinv_ω, real_inner_comm, bandEnergy_def]
    ring
  rw [hsum, map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hψLψ, hψLω, hωLψ, hωLω, hD_eq]
  field_simp [hdet]
  ring

/-- Exact relative energy error identity $E_{LF} = (1 + \epsilon_E) E_{HF}$ for the post-correction
low-band kinetic energy on `GridField2D N` whenever $E_{HF} = E + \Delta Q_1 \ne 0$. -/
theorem twoBand_lowBand_energy_relError_eq
    {N : ℕ} [NeZero N] (hodd : N % 2 = 1) {l m l₂ m₂ : ℕ} (hm : m < l₂)
    {ψ_star : GridField2D N} (hmean : dft2D ψ_star 0 = 0)
    (hD : bandDiscrim (roundFilterCLM N l m hodd ψ_star)
      (roundFilterCLM N l m hodd (discreteLaplacian N hodd ψ_star)) ≠ 0)
    (dQ : Fin 4 → ℝ)
    (hEHF : bandEnergy (roundFilterCLM N l m hodd ψ_star)
      (roundFilterCLM N l m hodd (discreteLaplacian N hodd ψ_star)) + dQ 0 ≠ 0) :
    let R_low := roundFilterCLM N l m hodd
    let R_high := roundFilterCLM N l₂ m₂ hodd
    let ω_star := discreteLaplacian N hodd ψ_star
    let Linv := discreteInvLaplacian N hodd
    let S := bandStreamSq (R_low ψ_star)
    let E := bandEnergy (R_low ψ_star) (R_low ω_star)
    let Z := bandEnstrophy (R_low ω_star)
    let F := (1 / 2 : ℝ) * ⟪R_low ψ_star, R_low (Linv ψ_star)⟫_ℝ
    let V := twoBandGrad R_low R_high ψ_star ω_star
    let P := twoBandPatterns R_low R_high ψ_star ω_star
    let R := twoBandLinearFilter R_low R_high
    let E_HF := E + dQ 0
    let E_LF := bandEnergy (R_low (toCorrectedStream ψ_star Linv dQ V P R))
      (R_low (discreteLaplacian N hodd (toCorrectedStream ψ_star Linv dQ V P R)))
    E_LF = (1 + energyRelError S E Z F (dQ 0) (dQ 1)) * E_HF := by
  intro R_low R_high ω_star Linv S E Z F V P R E_HF E_LF
  have hS : S ≠ 0 := bandStreamSq_ne_zero_of_bandDiscrim_ne_zero hD
  have hZ : Z ≠ 0 := bandEnstrophy_ne_zero_of_bandDiscrim_ne_zero hD
  have hdet : S * Z - E ^ 2 ≠ 0 := by
    intro hz
    apply hD
    rw [bandDiscrim_def]
    linarith
  have h_idem_low : R_low.comp R_low = R_low := roundFilterCLM_idempotent N l m hodd
  have h_disj_lh : R_low.comp R_high = 0 :=
    ContinuousLinearMap.ext fun f ↦ by
      dsimp [R_low, R_high]
      rw [zero_apply, roundFilterCLM_apply, roundFilterCLM_apply]
      exact LinearMap.congr_fun (roundFilter_comp_eq_zero_of_lt hodd hm) f
  obtain ⟨hP0, hP1, hP2, hP3⟩ := twoBand_lowBand_filter_patterns h_idem_low h_disj_lh ψ_star ω_star
  have hV0 : V 0 = -R_low ψ_star := twoBandGrad_zero R_low R_high ψ_star ω_star
  have hR0 : R 0 = (R_low : GridField2D N →ₗ[ℝ] GridField2D N) := by
    dsimp [R]
    rw [twoBandLinearFilter_apply, twoBandFilter_zero]
  have hdiag : ⟪V 0, R 0 (P 0)⟫_ℝ ≠ 0 := by
    rw [hV0, hR0, ContinuousLinearMap.coe_coe, hP0, inner_neg_psi_bandPattern1 hZ]
    exact div_ne_zero hD hZ
  have hcross0 : ⟪V 0, R 0 (tauSurrogate (tauForcingCoeff dQ V P R) P)⟫_ℝ = dQ 0 := by
    rw [inner_tauSurrogate_eq_sum, Fin.sum_univ_four]
    have h01 : ⟪V 0, R 0 (P 1)⟫_ℝ = 0 := by
      rw [hV0, hR0, ContinuousLinearMap.coe_coe, hP1, inner_neg_psi_bandPattern2 hS]
    have h02 : ⟪V 0, R 0 (P 2)⟫_ℝ = 0 := by
      rw [hV0, hR0, ContinuousLinearMap.coe_coe, hP2, inner_zero_right]
    have h03 : ⟪V 0, R 0 (P 3)⟫_ℝ = 0 := by
      rw [hV0, hR0, ContinuousLinearMap.coe_coe, hP3, inner_zero_right]
    rw [h01, h02, h03, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero,
      tauForcingCoeff_apply, div_mul_cancel₀ _ hdiag]
  let L := discreteLaplacian N hodd
  let s := tauSurrogate (tauForcingCoeff dQ V P R) P
  let C := Linv s
  let W := ∑ i, tauForcingCoeff dQ V P R i • R 0 (P i)
  have hcross0' : ⟪-R_low ψ_star, R_low s⟫_ℝ = dQ 0 := by
    simpa [s, hV0, hR0] using hcross0
  have hRL_apply : ∀ x : GridField2D N, R_low (L x) = L (R_low x) := fun x ↦ by
    rw [roundFilterCLM_apply, roundFilterCLM_apply, roundFilter_def]
    exact LinearMap.congr_fun (discreteLaplacian_comm_spectralFilter hodd
      (roundMask N l m) (roundMask_neg hodd)).symm x
  have hRLinv_apply : ∀ x : GridField2D N, R_low (Linv x) = Linv (R_low x) := fun x ↦ by
    rw [roundFilterCLM_apply, roundFilterCLM_apply, roundFilter_def]
    exact LinearMap.congr_fun (discreteInvLaplacian_comm_spectralFilter hodd
      (roundMask N l m) (roundMask_neg hodd)).symm x
  have hRs : R_low s = W := by
    simp [s, W, tauSurrogate_def, map_sum, map_smul, R, twoBandLinearFilter_apply,
      twoBandFilter_zero]
  have hRC : R_low C = Linv W := by
    dsimp [C]
    rw [hRLinv_apply, hRs]
  have hmean_low : dft2D (R_low ψ_star) 0 = 0 := by
    rw [roundFilterCLM_apply, roundFilter_def, dft2D_spectralFilter, hmean, mul_zero]
  have hmean_ω_low : dft2D (R_low ω_star) 0 = 0 := by
    rw [show R_low ω_star = L (R_low ψ_star) from hRL_apply ψ_star]
    exact dft2D_discreteLaplacian_zero hodd _
  have hLLinv_W : L (Linv W) = W := by
    apply discreteLaplacian_discreteInvLaplacian_of_mean_zero hodd
    dsimp [W, R]
    rw [Fin.sum_univ_four, twoBandLinearFilter_apply, twoBandFilter_zero,
      ContinuousLinearMap.coe_coe, hP0, hP1, hP2, hP3, smul_zero, smul_zero, add_zero, add_zero,
      dft2D_add, dft2D_smul, dft2D_smul,
      bandPattern1_def, bandPattern2_def, sub_eq_add_neg, dft2D_add, dft2D_add, dft2D_smul]
    have hneg_mean : dft2D (-R_low ψ_star) 0 = 0 := by
      rw [show -R_low ψ_star = (-1 : ℝ) • R_low ψ_star by simp, dft2D_smul, hmean_low, mul_zero]
    have hneg_smul :
        dft2D (-((bandEnergy (R_low ψ_star) (R_low ω_star) / bandEnstrophy (R_low ω_star)) •
          R_low ω_star)) 0 = 0 := by
      rw [show -((bandEnergy (R_low ψ_star) (R_low ω_star) / bandEnstrophy (R_low ω_star)) •
        R_low ω_star) = (-1 : ℝ) • ((bandEnergy (R_low ψ_star) (R_low ω_star) /
        bandEnstrophy (R_low ω_star)) • R_low ω_star) by simp, dft2D_smul, dft2D_smul,
        hmean_ω_low, mul_zero, mul_zero]
    rw [hneg_mean, hneg_smul, hmean_low, hmean_ω_low]
    simp
  have hRLC : R_low (L C) = W := by
    rw [hRL_apply, hRC, hLLinv_W]
  have hELF_expand :
      E_LF = E_HF -
        (1 / 2 : ℝ) * ⟪∑ i, tauForcingCoeff dQ V P R i • R 0 (P i),
          Linv (∑ i, tauForcingCoeff dQ V P R i • R 0 (P i))⟫_ℝ := by
    dsimp [E_LF, E_HF, E]
    rw [bandEnergy_def, bandEnergy_def,
      real_inner_comm (R_low (L (toCorrectedStream ψ_star Linv dQ V P R))),
      toCorrectedStream_def]
    change -(1 / 2 : ℝ) * ⟪R_low (L (ψ_star + C)), R_low (ψ_star + C)⟫_ℝ = _
    rw [map_add, map_add, map_add, inner_add_left, inner_add_right, inner_add_right,
      hRLC, hRC]
    have hc1 : ⟪R_low (L ψ_star), Linv W⟫_ℝ = -dQ 0 := by
      rw [hRL_apply, discreteLaplacian_isSymmetric N hodd (R_low ψ_star) (Linv W), hLLinv_W,
        ← hRs]
      have hneg : ⟪R_low ψ_star, R_low s⟫_ℝ = -⟪-R_low ψ_star, R_low s⟫_ℝ := by
        rw [inner_neg_left, neg_neg]
      rw [hneg]
      exact congrArg Neg.neg hcross0'
    have hc2 : ⟪W, R_low ψ_star⟫_ℝ = -dQ 0 := by
      rw [real_inner_comm, ← hRs]
      have hneg : ⟪R_low ψ_star, R_low s⟫_ℝ = -⟪-R_low ψ_star, R_low s⟫_ℝ := by
        rw [inner_neg_left, neg_neg]
      rw [hneg]
      exact congrArg Neg.neg hcross0'
    rw [hc1, hc2, real_inner_comm (R_low (L ψ_star)) (R_low ψ_star)]
    ring
  have hEHF' : E + dQ 0 ≠ 0 := hEHF
  have hres :
      -(1 / 2 : ℝ) * ⟪∑ i, tauForcingCoeff dQ V P R i • R 0 (P i),
          Linv (∑ i, tauForcingCoeff dQ V P R i • R 0 (P i))⟫_ℝ =
        ((-E * (S * Z - E ^ 2) - Z ^ 2 * F - E * S * Z) * dQ 0 ^ 2 +
          (-S ^ 2 * E - E ^ 2 * F) * dQ 1 ^ 2 +
          (2 * S ^ 2 * Z + 2 * Z * E * F) * dQ 0 * dQ 1) /
          (4 * (S * Z - E ^ 2) ^ 2) :=
    twoBand_lowBand_energy_residual_eq hodd (m₂ := m₂) hm hmean hD dQ
  rw [hELF_expand, sub_eq_add_neg, ← neg_mul, hres, energyRelError_def]
  dsimp only [E_HF]
  field_simp [hdet, hEHF']

/-- Six-term upper bound on the relative energy error $|\epsilon_E|$ derived from Cauchy-Schwarz
($E^2 \le SZ$) and the spectral moment inequality ($ES \le Z(-F)$) when $\Delta Q_1 \ge 0$. -/
theorem abs_energyRelError_le_six_term
    {N : ℕ} [NeZero N] (hodd : N % 2 = 1) (l m : ℕ)
    {ψ_star : GridField2D N} (hmean : dft2D ψ_star 0 = 0)
    (hu : roundFilterCLM N l m hodd ψ_star ≠ 0)
    (hv : roundFilterCLM N l m hodd (discreteLaplacian N hodd ψ_star) ≠ 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hang : |genAngleCos (roundFilterCLM N l m hodd ψ_star)
      (roundFilterCLM N l m hodd (discreteLaplacian N hodd ψ_star))| ≤ c)
    {dQ₀ : ℝ} (hdQ₀ : 0 ≤ dQ₀) (dQ₁ : ℝ) :
    let R_low := roundFilterCLM N l m hodd
    let ω_star := discreteLaplacian N hodd ψ_star
    let S := bandStreamSq (R_low ψ_star)
    let E := bandEnergy (R_low ψ_star) (R_low ω_star)
    let Z := bandEnstrophy (R_low ω_star)
    let F := (1 / 2 : ℝ) * ⟪R_low ψ_star, R_low (discreteInvLaplacian N hodd ψ_star)⟫_ℝ
    |energyRelError S E Z F dQ₀ dQ₁| ≤
      (1 / (4 * (1 - c ^ 2) ^ 2)) *
        (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| + 2 * |dQ₀ * dQ₁ / (Z * E)| +
          |dQ₀ ^ 2 * F / (E * S ^ 2)| + |dQ₁ ^ 2 * F / (Z * E * S)| +
          2 * |dQ₀ * dQ₁ * F / (Z * S ^ 2)|) := by
  intro R_low ω_star S E Z F
  obtain ⟨hdisc, hD_pos⟩ := one_sub_sq_mul_le_discrim hu hv hc0 hc1 hang
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hc2_le_one : 1 - c ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hS_pos : 0 < S := bandStreamSq_pos_of_bandDiscrim_ne_zero (ne_of_gt hD_pos)
  have hZ_pos : 0 < Z := bandEnstrophy_pos_of_bandDiscrim_ne_zero (ne_of_gt hD_pos)
  have hdet_pos : 0 < S * Z - E ^ 2 := by
    have hmul : 0 < (1 - c ^ 2) * (S * Z) := mul_pos hc2 (mul_pos hS_pos hZ_pos)
    linarith
  have hmean_low : dft2D (R_low ψ_star) 0 = 0 := by
    rw [roundFilterCLM_apply, roundFilter_def, dft2D_spectralFilter, hmean, mul_zero]
  have hL_comm :
      R_low ω_star = discreteLaplacian N hodd (R_low ψ_star) := by
    dsimp [R_low, ω_star]
    rw [roundFilterCLM_apply, roundFilterCLM_apply, roundFilter_def]
    exact LinearMap.congr_fun (discreteLaplacian_comm_spectralFilter hodd
      (roundMask N l m) (roundMask_neg hodd)).symm ψ_star
  have hE_pos : 0 < E := by
    dsimp [E]
    rw [bandEnergy_def, hL_comm]
    exact energy_discreteLaplacian_pos hodd hmean_low hu
  have hEHF_ge : E ≤ E + dQ₀ := by linarith
  have hEHF_pos : 0 < E + dQ₀ := lt_of_lt_of_le hE_pos hEHF_ge
  have hmom : E * S ≤ Z * (-F) := by
    have hraw := spectral_moment_ineq_of_mean_zero hodd (roundMask N l m) (roundMask_neg hodd) hmean
    dsimp only [R_low, ω_star, S, E, Z, F]
    simp only [bandStreamSq_def, bandEnergy_def, bandEnstrophy_def, roundFilterCLM_apply,
      roundFilter_def]
    exact hraw
  have hF_nonpos : F ≤ 0 := by
    have hES_nonneg : 0 ≤ E * S := mul_nonneg (le_of_lt hE_pos) (le_of_lt hS_pos)
    have hZF_nonneg : 0 ≤ Z * (-F) := le_trans hES_nonneg hmom
    have hnegF : 0 ≤ -F := nonneg_of_mul_nonneg_right hZF_nonneg hZ_pos
    linarith
  have hnegF_nonneg : 0 ≤ -F := by linarith
  have hF_abs : |F| = -F := abs_of_nonpos hF_nonpos
  have hE_sq : E ^ 2 ≤ S * Z := by
    have hnn := bandDiscrim_nonneg (R_low ψ_star) (R_low ω_star)
    rw [bandDiscrim_def] at hnn
    linarith
  have hterm1_num :
      |(-E * (S * Z - E ^ 2) - Z ^ 2 * F - E * S * Z) * dQ₀ ^ 2| ≤
        (E * (S * Z - E ^ 2) + Z ^ 2 * (-F)) * dQ₀ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg dQ₀)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg dQ₀)
    have hZ2F : 0 ≤ Z ^ 2 * (-F) - E * S * Z := by
      have : E * S * Z ≤ Z * (-F) * Z := mul_le_mul_of_nonneg_right hmom (le_of_lt hZ_pos)
      linarith [show Z * (-F) * Z = Z ^ 2 * (-F) by ring]
    have hdecomp :
        -E * (S * Z - E ^ 2) - Z ^ 2 * F - E * S * Z =
          -(E * (S * Z - E ^ 2)) + (Z ^ 2 * (-F) - E * S * Z) := by ring
    rw [hdecomp]
    calc
      |-(E * (S * Z - E ^ 2)) + (Z ^ 2 * (-F) - E * S * Z)| ≤
          |-(E * (S * Z - E ^ 2))| + |Z ^ 2 * (-F) - E * S * Z| := abs_add_le _ _
      _ = E * (S * Z - E ^ 2) + (Z ^ 2 * (-F) - E * S * Z) := by
        rw [abs_neg, abs_of_nonneg (mul_nonneg (le_of_lt hE_pos) (le_of_lt hdet_pos)),
          abs_of_nonneg hZ2F]
      _ ≤ E * (S * Z - E ^ 2) + Z ^ 2 * (-F) := by
        have hESZ_nonneg : 0 ≤ E * S * Z := mul_nonneg (mul_nonneg (le_of_lt hE_pos)
          (le_of_lt hS_pos)) (le_of_lt hZ_pos)
        linarith
  have hterm2_num :
      |(-S ^ 2 * E - E ^ 2 * F) * dQ₁ ^ 2| ≤
        (S ^ 2 * E + S * Z * (-F)) * dQ₁ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg dQ₁)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg dQ₁)
    have hE2F : E ^ 2 * (-F) ≤ S * Z * (-F) :=
      mul_le_mul_of_nonneg_right hE_sq (by linarith)
    calc
      |-S ^ 2 * E - E ^ 2 * F| ≤ |-S ^ 2 * E| + |E ^ 2 * F| := abs_sub _ _
      _ = S ^ 2 * E + E ^ 2 * (-F) := by
        rw [show -S ^ 2 * E = -(S ^ 2 * E) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg (sq_nonneg S) (le_of_lt hE_pos)),
          abs_mul, abs_of_nonneg (sq_nonneg E), hF_abs]
      _ ≤ S ^ 2 * E + S * Z * (-F) := by linarith
  have hterm3_num :
      |(2 * S ^ 2 * Z + 2 * Z * E * F) * dQ₀ * dQ₁| ≤
        (2 * S ^ 2 * Z + 2 * Z * E * (-F)) * |dQ₀ * dQ₁| := by
    rw [show (2 * S ^ 2 * Z + 2 * Z * E * F) * dQ₀ * dQ₁ =
      (2 * S ^ 2 * Z + 2 * Z * E * F) * (dQ₀ * dQ₁) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc
      |2 * S ^ 2 * Z + 2 * Z * E * F| ≤ |2 * S ^ 2 * Z| + |2 * Z * E * F| := abs_add_le _ _
      _ = 2 * S ^ 2 * Z + 2 * Z * E * (-F) := by
        have ha : |2 * S ^ 2 * Z| = 2 * S ^ 2 * Z :=
          abs_of_nonneg (by positivity)
        have hb : |2 * Z * E * F| = 2 * Z * E * (-F) := by
          rw [show 2 * Z * E * F = -(2 * Z * E * (-F)) by ring, abs_neg,
            abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hZ_pos))
              (le_of_lt hE_pos)) (by linarith))]
        rw [ha, hb]
  have hnum_le :
      |(-E * (S * Z - E ^ 2) - Z ^ 2 * F - E * S * Z) * dQ₀ ^ 2 +
        (-S ^ 2 * E - E ^ 2 * F) * dQ₁ ^ 2 +
        (2 * S ^ 2 * Z + 2 * Z * E * F) * dQ₀ * dQ₁| ≤
        (E * (S * Z - E ^ 2) + Z ^ 2 * (-F)) * dQ₀ ^ 2 +
          (S ^ 2 * E + S * Z * (-F)) * dQ₁ ^ 2 +
          (2 * S ^ 2 * Z + 2 * Z * E * (-F)) * |dQ₀ * dQ₁| := by
    have htri1 :
        |(-E * (S * Z - E ^ 2) - Z ^ 2 * F - E * S * Z) * dQ₀ ^ 2 +
          (-S ^ 2 * E - E ^ 2 * F) * dQ₁ ^ 2 +
          (2 * S ^ 2 * Z + 2 * Z * E * F) * dQ₀ * dQ₁| ≤
          |(-E * (S * Z - E ^ 2) - Z ^ 2 * F - E * S * Z) * dQ₀ ^ 2 +
            (-S ^ 2 * E - E ^ 2 * F) * dQ₁ ^ 2| +
          |(2 * S ^ 2 * Z + 2 * Z * E * F) * dQ₀ * dQ₁| :=
      abs_add_le _ _
    have htri2 :
        |(-E * (S * Z - E ^ 2) - Z ^ 2 * F - E * S * Z) * dQ₀ ^ 2 +
          (-S ^ 2 * E - E ^ 2 * F) * dQ₁ ^ 2| ≤
          |(-E * (S * Z - E ^ 2) - Z ^ 2 * F - E * S * Z) * dQ₀ ^ 2| +
          |(-S ^ 2 * E - E ^ 2 * F) * dQ₁ ^ 2| :=
      abs_add_le _ _
    linarith
  have hstep_den :
      |energyRelError S E Z F dQ₀ dQ₁| ≤
        ((E * (S * Z - E ^ 2) + Z ^ 2 * (-F)) * dQ₀ ^ 2 +
          (S ^ 2 * E + S * Z * (-F)) * dQ₁ ^ 2 +
          (2 * S ^ 2 * Z + 2 * Z * E * (-F)) * |dQ₀ * dQ₁|) /
          (4 * (S * Z - E ^ 2) ^ 2 * E) := by
    rw [energyRelError_def, abs_div,
      abs_of_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hdet_pos)) hEHF_pos),
      div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hdet_pos)) hEHF_pos)
        (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hdet_pos)) hE_pos)]
    have hden_ge : 4 * (S * Z - E ^ 2) ^ 2 * E ≤ 4 * (S * Z - E ^ 2) ^ 2 * (E + dQ₀) :=
      mul_le_mul_of_nonneg_left hEHF_ge (by positivity)
    calc
      |(-E * (S * Z - E ^ 2) - Z ^ 2 * F - E * S * Z) * dQ₀ ^ 2 +
          (-S ^ 2 * E - E ^ 2 * F) * dQ₁ ^ 2 +
          (2 * S ^ 2 * Z + 2 * Z * E * F) * dQ₀ * dQ₁| *
          (4 * (S * Z - E ^ 2) ^ 2 * E) ≤
        ((E * (S * Z - E ^ 2) + Z ^ 2 * (-F)) * dQ₀ ^ 2 +
          (S ^ 2 * E + S * Z * (-F)) * dQ₁ ^ 2 +
          (2 * S ^ 2 * Z + 2 * Z * E * (-F)) * |dQ₀ * dQ₁|) *
          (4 * (S * Z - E ^ 2) ^ 2 * E) :=
        mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ ≤ ((E * (S * Z - E ^ 2) + Z ^ 2 * (-F)) * dQ₀ ^ 2 +
          (S ^ 2 * E + S * Z * (-F)) * dQ₁ ^ 2 +
          (2 * S ^ 2 * Z + 2 * Z * E * (-F)) * |dQ₀ * dQ₁|) *
          (4 * (S * Z - E ^ 2) ^ 2 * (E + dQ₀)) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have hsplit :
      ((E * (S * Z - E ^ 2) + Z ^ 2 * (-F)) * dQ₀ ^ 2 +
        (S ^ 2 * E + S * Z * (-F)) * dQ₁ ^ 2 +
        (2 * S ^ 2 * Z + 2 * Z * E * (-F)) * |dQ₀ * dQ₁|) /
        (4 * (S * Z - E ^ 2) ^ 2 * E) =
      dQ₀ ^ 2 / (4 * (S * Z - E ^ 2)) +
        (Z ^ 2 * (-F) * dQ₀ ^ 2 + (S ^ 2 * E + S * Z * (-F)) * dQ₁ ^ 2 +
          (2 * S ^ 2 * Z + 2 * Z * E * (-F)) * |dQ₀ * dQ₁|) /
          (4 * (S * Z - E ^ 2) ^ 2 * E) := by
    field_simp [hdet_pos.ne', hE_pos.ne']
    ring
  have hc2_sq : (1 - c ^ 2) ^ 2 ≤ 1 - c ^ 2 := by nlinarith
  have hdet_lb1 : (1 - c ^ 2) ^ 2 * (S * Z) ≤ S * Z - E ^ 2 := by
    have hmul : (1 - c ^ 2) ^ 2 * (S * Z) ≤ (1 - c ^ 2) * (S * Z) :=
      mul_le_mul_of_nonneg_right hc2_sq (by positivity)
    linarith
  have hdet_lb2 : ((1 - c ^ 2) * (S * Z)) ^ 2 ≤ (S * Z - E ^ 2) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_pos (mul_pos hc2 (mul_pos hS_pos hZ_pos)), abs_of_pos hdet_pos]
      exact hdisc)
  have hb1 :
      dQ₀ ^ 2 / (4 * (S * Z - E ^ 2)) ≤
        dQ₀ ^ 2 / (4 * (1 - c ^ 2) ^ 2 * S * Z) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hdet_pos)
      (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hc2)) hS_pos) hZ_pos)]
    have hden : 4 * (1 - c ^ 2) ^ 2 * S * Z ≤ 4 * (S * Z - E ^ 2) := by
      linarith [show 4 * (1 - c ^ 2) ^ 2 * S * Z = 4 * ((1 - c ^ 2) ^ 2 * (S * Z)) by ring]
    exact mul_le_mul_of_nonneg_left hden (sq_nonneg dQ₀)
  have hb2 :
      (Z ^ 2 * (-F) * dQ₀ ^ 2 + (S ^ 2 * E + S * Z * (-F)) * dQ₁ ^ 2 +
        (2 * S ^ 2 * Z + 2 * Z * E * (-F)) * |dQ₀ * dQ₁|) /
        (4 * (S * Z - E ^ 2) ^ 2 * E) ≤
      (Z ^ 2 * (-F) * dQ₀ ^ 2 + (S ^ 2 * E + S * Z * (-F)) * dQ₁ ^ 2 +
        (2 * S ^ 2 * Z + 2 * Z * E * (-F)) * |dQ₀ * dQ₁|) /
        (4 * ((1 - c ^ 2) * (S * Z)) ^ 2 * E) := by
    rw [div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hdet_pos)) hE_pos)
      (mul_pos (mul_pos (by norm_num)
        (sq_pos_of_pos (mul_pos hc2 (mul_pos hS_pos hZ_pos)))) hE_pos)]
    have hden :
        4 * ((1 - c ^ 2) * (S * Z)) ^ 2 * E ≤ 4 * (S * Z - E ^ 2) ^ 2 * E :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdet_lb2 (by norm_num)) (le_of_lt hE_pos)
    exact mul_le_mul_of_nonneg_left hden (by positivity)
  have hrhs_eq :
      dQ₀ ^ 2 / (4 * (1 - c ^ 2) ^ 2 * S * Z) +
        (Z ^ 2 * (-F) * dQ₀ ^ 2 + (S ^ 2 * E + S * Z * (-F)) * dQ₁ ^ 2 +
          (2 * S ^ 2 * Z + 2 * Z * E * (-F)) * |dQ₀ * dQ₁|) /
          (4 * ((1 - c ^ 2) * (S * Z)) ^ 2 * E) =
      (1 / (4 * (1 - c ^ 2) ^ 2)) *
        (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| + 2 * |dQ₀ * dQ₁ / (Z * E)| +
          |dQ₀ ^ 2 * F / (E * S ^ 2)| + |dQ₁ ^ 2 * F / (Z * E * S)| +
          2 * |dQ₀ * dQ₁ * F / (Z * S ^ 2)|) := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg dQ₀) (mul_nonneg (le_of_lt hZ_pos) (le_of_lt hS_pos))),
      abs_of_nonneg (div_nonneg (sq_nonneg dQ₁) (mul_nonneg (le_of_lt hZ_pos) (le_of_lt hZ_pos))),
      abs_div (dQ₀ * dQ₁) (Z * E), abs_of_pos (mul_pos hZ_pos hE_pos),
      abs_div (dQ₀ ^ 2 * F) (E * S ^ 2), abs_mul (dQ₀ ^ 2) F,
      abs_of_nonneg (sq_nonneg dQ₀), hF_abs,
      abs_of_pos (mul_pos hE_pos (sq_pos_of_pos hS_pos)),
      abs_div (dQ₁ ^ 2 * F) (Z * E * S), abs_mul (dQ₁ ^ 2) F,
      abs_of_nonneg (sq_nonneg dQ₁), hF_abs,
      abs_of_pos (mul_pos (mul_pos hZ_pos hE_pos) hS_pos),
      abs_div (dQ₀ * dQ₁ * F) (Z * S ^ 2), abs_mul (dQ₀ * dQ₁) F, hF_abs,
      abs_of_pos (mul_pos hZ_pos (sq_pos_of_pos hS_pos))]
    field_simp [hc2.ne', hS_pos.ne', hZ_pos.ne', hE_pos.ne']
    ring
  linarith [hstep_den, hsplit, hb1, hb2, hrhs_eq]

private lemma abs_energyRelError_le_six_term_of_abs_F_le
    {N : ℕ} [NeZero N] (hodd : N % 2 = 1) (l m : ℕ)
    {ψ_star : GridField2D N} (hmean : dft2D ψ_star 0 = 0)
    (hu : roundFilterCLM N l m hodd ψ_star ≠ 0)
    (hv : roundFilterCLM N l m hodd (discreteLaplacian N hodd ψ_star) ≠ 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hang : |genAngleCos (roundFilterCLM N l m hodd ψ_star)
      (roundFilterCLM N l m hodd (discreteLaplacian N hodd ψ_star))| ≤ c)
    {dQ₀ : ℝ} (hdQ₀ : 0 ≤ dQ₀) (dQ₁ : ℝ)
    {κ : ℝ}
    (hF_le : |(1 / 2 : ℝ) * ⟪roundFilterCLM N l m hodd ψ_star,
      roundFilterCLM N l m hodd (discreteInvLaplacian N hodd ψ_star)⟫_ℝ| ≤
      κ * bandStreamSq (roundFilterCLM N l m hodd ψ_star)) :
    let R_low := roundFilterCLM N l m hodd
    let F := (1 / 2 : ℝ) * ⟪R_low ψ_star, R_low (discreteInvLaplacian N hodd ψ_star)⟫_ℝ
    let S := bandStreamSq (R_low ψ_star)
    let E := bandEnergy (R_low ψ_star) (R_low (discreteLaplacian N hodd ψ_star))
    let Z := bandEnstrophy (R_low (discreteLaplacian N hodd ψ_star))
    |energyRelError S E Z F dQ₀ dQ₁| ≤
      (1 / (4 * (1 - c ^ 2) ^ 2)) *
        (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| + 2 * |dQ₀ * dQ₁ / (Z * E)| +
          κ * |dQ₀ ^ 2 / (E * S)| + κ * |dQ₁ ^ 2 / (Z * E)| +
          2 * κ * |dQ₀ * dQ₁ / (Z * S)|) := by
  intro R_low F S E Z
  obtain ⟨_, hD_pos⟩ := one_sub_sq_mul_le_discrim hu hv hc0 hc1 hang
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hS_pos : 0 < S := bandStreamSq_pos_of_bandDiscrim_ne_zero (ne_of_gt hD_pos)
  have hZ_pos : 0 < Z := bandEnstrophy_pos_of_bandDiscrim_ne_zero (ne_of_gt hD_pos)
  have hmean_low : dft2D (R_low ψ_star) 0 = 0 := by
    rw [roundFilterCLM_apply, roundFilter_def, dft2D_spectralFilter, hmean, mul_zero]
  have hL_comm :
      R_low (discreteLaplacian N hodd ψ_star) = discreteLaplacian N hodd (R_low ψ_star) := by
    dsimp [R_low]
    rw [roundFilterCLM_apply, roundFilterCLM_apply, roundFilter_def]
    exact LinearMap.congr_fun (discreteLaplacian_comm_spectralFilter hodd
      (roundMask N l m) (roundMask_neg hodd)).symm ψ_star
  have hE_pos : 0 < E := by
    dsimp [E]
    rw [bandEnergy_def, hL_comm]
    exact energy_discreteLaplacian_pos hodd hmean_low hu
  have hsix := abs_energyRelError_le_six_term hodd l m hmean hu hv hc0 hc1 hang hdQ₀ dQ₁
  have ht4 : |dQ₀ ^ 2 * F / (E * S ^ 2)| ≤ κ * |dQ₀ ^ 2 / (E * S)| := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg dQ₀),
      abs_of_pos (mul_pos hE_pos (sq_pos_of_pos hS_pos)),
      abs_of_nonneg (div_nonneg (sq_nonneg dQ₀) (mul_nonneg (le_of_lt hE_pos) (le_of_lt hS_pos))),
      div_le_iff₀ (mul_pos hE_pos (sq_pos_of_pos hS_pos))]
    calc
      dQ₀ ^ 2 * |F| ≤ dQ₀ ^ 2 * (κ * S) :=
        mul_le_mul_of_nonneg_left hF_le (sq_nonneg dQ₀)
      _ = κ * (dQ₀ ^ 2 / (E * S)) * (E * S ^ 2) := by
        field_simp [hE_pos.ne', hS_pos.ne']
  have ht5 : |dQ₁ ^ 2 * F / (Z * E * S)| ≤ κ * |dQ₁ ^ 2 / (Z * E)| := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg dQ₁),
      abs_of_pos (mul_pos (mul_pos hZ_pos hE_pos) hS_pos),
      abs_of_nonneg (div_nonneg (sq_nonneg dQ₁) (mul_nonneg (le_of_lt hZ_pos) (le_of_lt hE_pos))),
      div_le_iff₀ (mul_pos (mul_pos hZ_pos hE_pos) hS_pos)]
    calc
      dQ₁ ^ 2 * |F| ≤ dQ₁ ^ 2 * (κ * S) :=
        mul_le_mul_of_nonneg_left hF_le (sq_nonneg dQ₁)
      _ = κ * (dQ₁ ^ 2 / (Z * E)) * (Z * E * S) := by
        field_simp [hZ_pos.ne', hE_pos.ne', hS_pos.ne']
  have ht6 : 2 * |dQ₀ * dQ₁ * F / (Z * S ^ 2)| ≤ 2 * κ * |dQ₀ * dQ₁ / (Z * S)| := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hZ_pos (sq_pos_of_pos hS_pos)),
      abs_div, abs_of_pos (mul_pos hZ_pos hS_pos)]
    calc
      2 * (|dQ₀ * dQ₁| * |F| / (Z * S ^ 2)) ≤ 2 * (|dQ₀ * dQ₁| * (κ * S) / (Z * S ^ 2)) := by
        gcongr
      _ = 2 * κ * (|dQ₀ * dQ₁| / (Z * S)) := by
        field_simp [hZ_pos.ne', hS_pos.ne']
  have hpref : 0 ≤ 1 / (4 * (1 - c ^ 2) ^ 2) := by positivity
  calc
    |energyRelError S E Z F dQ₀ dQ₁| ≤
        (1 / (4 * (1 - c ^ 2) ^ 2)) *
          (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| + 2 * |dQ₀ * dQ₁ / (Z * E)| +
            |dQ₀ ^ 2 * F / (E * S ^ 2)| + |dQ₁ ^ 2 * F / (Z * E * S)| +
            2 * |dQ₀ * dQ₁ * F / (Z * S ^ 2)|) := hsix
    _ ≤ (1 / (4 * (1 - c ^ 2) ^ 2)) *
          (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| + 2 * |dQ₀ * dQ₁ / (Z * E)| +
            κ * |dQ₀ ^ 2 / (E * S)| + κ * |dQ₁ ^ 2 / (Z * E)| +
            2 * κ * |dQ₀ * dQ₁ / (Z * S)|) := by
      gcongr

/-- Six-term relative energy error bound on the large-scale band $[0, 15]$ obtained by
substituting $|F| \le (1 / 1^2) S$. -/
theorem abs_energyRelError_le_six_term_0_15
    {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    {ψ_star : GridField2D N} (hmean : dft2D ψ_star 0 = 0)
    (hu : roundFilterCLM N 0 15 hodd ψ_star ≠ 0)
    (hv : roundFilterCLM N 0 15 hodd (discreteLaplacian N hodd ψ_star) ≠ 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hang : |genAngleCos (roundFilterCLM N 0 15 hodd ψ_star)
      (roundFilterCLM N 0 15 hodd (discreteLaplacian N hodd ψ_star))| ≤ c)
    {dQ₀ : ℝ} (hdQ₀ : 0 ≤ dQ₀) (dQ₁ : ℝ) :
    let R_low := roundFilterCLM N 0 15 hodd
    let S := bandStreamSq (R_low ψ_star)
    let E := bandEnergy (R_low ψ_star) (R_low (discreteLaplacian N hodd ψ_star))
    let Z := bandEnstrophy (R_low (discreteLaplacian N hodd ψ_star))
    let F := (1 / 2 : ℝ) * ⟪R_low ψ_star, R_low (discreteInvLaplacian N hodd ψ_star)⟫_ℝ
    |energyRelError S E Z F dQ₀ dQ₁| ≤
      (1 / (4 * (1 - c ^ 2) ^ 2)) *
        (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| + 2 * |dQ₀ * dQ₁ / (Z * E)| +
          (1 / (1 : ℝ) ^ 2) * |dQ₀ ^ 2 / (E * S)| +
          (1 / (1 : ℝ) ^ 2) * |dQ₁ ^ 2 / (Z * E)| +
          2 * (1 / (1 : ℝ) ^ 2) * |dQ₀ * dQ₁ / (Z * S)|) := by
  refine abs_energyRelError_le_six_term_of_abs_F_le hodd 0 15 hmean hu hv hc0 hc1 hang hdQ₀ dQ₁ ?_
  have hraw := invLaplacian_bound_0_15 hodd ψ_star
  dsimp only at hraw
  simp_rw [← roundFilterCLM_apply, ← bandStreamSq_def] at hraw
  exact hraw

/-- Six-term relative energy error bound on the small-scale band $[16, 21]$ obtained by
substituting the sharp spectral bound $|F| \le (1 / 241) S$ (accounting for modes such as $(15, 4)$
with $\|\mathbf{k}\|_2^2 = 241 < 16^2$ admitted by the round cutoff $\|\mathbf{k}\|_2 \ge 15.5$). -/
theorem abs_energyRelError_le_six_term_16_21
    {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    {ψ_star : GridField2D N} (hmean : dft2D ψ_star 0 = 0)
    (hu : roundFilterCLM N 16 21 hodd ψ_star ≠ 0)
    (hv : roundFilterCLM N 16 21 hodd (discreteLaplacian N hodd ψ_star) ≠ 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hang : |genAngleCos (roundFilterCLM N 16 21 hodd ψ_star)
      (roundFilterCLM N 16 21 hodd (discreteLaplacian N hodd ψ_star))| ≤ c)
    {dQ₀ : ℝ} (hdQ₀ : 0 ≤ dQ₀) (dQ₁ : ℝ) :
    let R_low := roundFilterCLM N 16 21 hodd
    let S := bandStreamSq (R_low ψ_star)
    let E := bandEnergy (R_low ψ_star) (R_low (discreteLaplacian N hodd ψ_star))
    let Z := bandEnstrophy (R_low (discreteLaplacian N hodd ψ_star))
    let F := (1 / 2 : ℝ) * ⟪R_low ψ_star, R_low (discreteInvLaplacian N hodd ψ_star)⟫_ℝ
    |energyRelError S E Z F dQ₀ dQ₁| ≤
      (1 / (4 * (1 - c ^ 2) ^ 2)) *
        (|dQ₀ ^ 2 / (Z * S)| + |dQ₁ ^ 2 / (Z * Z)| + 2 * |dQ₀ * dQ₁ / (Z * E)| +
          (1 / 241 : ℝ) * |dQ₀ ^ 2 / (E * S)| +
          (1 / 241 : ℝ) * |dQ₁ ^ 2 / (Z * E)| +
          2 * (1 / 241 : ℝ) * |dQ₀ * dQ₁ / (Z * S)|) := by
  refine abs_energyRelError_le_six_term_of_abs_F_le hodd 16 21 hmean hu hv hc0 hc1 hang hdQ₀ dQ₁ ?_
  have hraw := invLaplacian_bound_16_21 hodd ψ_star
  dsimp only at hraw
  simp_rw [← roundFilterCLM_apply, ← bandStreamSq_def] at hraw
  exact hraw

end PostCorrectionEnergy

end

end Papers.arxiv_2407_14132
