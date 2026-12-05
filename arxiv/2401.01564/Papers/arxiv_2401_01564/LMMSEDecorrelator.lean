module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Shuo Shao, Meixia tao, "Deep
   Learning Based Superposition Coded Modulation for Hierarchical Semantic Communications over
   Broadcast Channels", arXiv:2401.01564 (v1), https://arxiv.org/abs/2401.01564. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01564.Defs
public import Papers.arxiv_2401_01564.EntropyBound

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# LMMSE Decorrelator Optimality, Orthogonality, and Superposition Broadcast Channel Bounds

Formalization of the superposition modulation power and SNR relations (Section II, Eq. (3)) and
the linear minimum mean square error (LMMSE) decorrelator optimality and orthogonality theorems
(Section III-B, Eqs. (4)–(9)) in Yufei Bo, Shuo Shao, and Meixia Tao, *Deep Learning Based
Superposition Coded Modulation for Hierarchical Semantic Communications over Broadcast Channels*
(`arXiv:2401.01564v1`).

## Main declarations

- **Superposition modulation power and degraded broadcast SNR** (Section II):
  - `Papers.arxiv_2401_01564.norm_sq_superposeSignal`: exact expansion of
    `‖√a Y₁ + √(1 - a) Y₂‖²` for `a ∈ [0, 1]`.
  - `Papers.arxiv_2401_01564.avgTransmitPower_superposeSignal_eq_of_inner_re_eq_zero`,
    `Papers.arxiv_2401_01564.integral_avgTransmitPower_superposeSignal_eq_of_uncorrelated`:
    average transmit power invariance `P` under orthogonal or zero-mean uncorrelated inner and
    outer constellation sequences.
  - `Papers.arxiv_2401_01564.avgTransmitPower_superposeSignal_le_two_mul`: worst-case bound
    `avgTransmitPower n (superposeSignal a Y₁ Y₂) ≤ 2 * P`.
  - `Papers.arxiv_2401_01564.channelSNR_one_lt_channelSNR_two`: degraded broadcast channel SNR
    ordering `SNR₁ < SNR₂` when `0 < σ₂ < σ₁` and `0 < P`.
- **LMMSE decorrelator orthogonality and global MSE optimality** (Section III-B):
  - `Papers.arxiv_2401_01564.integral_optimalRefinement_eq_zero`: zero mean `E[R*] = 0`.
  - `Papers.arxiv_2401_01564.crossSecondMomentMatrix_U1_optimalRefinement_eq_zero`:
    orthogonality / uncorrelatedness `E[U₁ (R*)ᵀ] = 0` (Eq. (9)).
  - `Papers.arxiv_2401_01564.crossCovMatrix_optimalRefinement_U1_eq_zero`: vanishing
    cross-covariance `Cov[R*, U₁] = 0`.
  - `Papers.arxiv_2401_01564.integral_norm_sq_lmmseResidual_eq_add_of_normalEq`,
    `Papers.arxiv_2401_01564.integral_norm_sq_optimalRefinement_le`,
    `Papers.arxiv_2401_01564.eq_lmmseOptimal_of_integral_norm_sq_eq`: Pythagorean MSE
    decomposition and unique global optimality of `(W*, b*)` for Eq. (6).
  - `Papers.arxiv_2401_01564.integral_norm_sq_optimalRefinement_le_U2`,
    `Papers.arxiv_2401_01564.integral_norm_sq_optimalRefinement_lt_U2`,
    `Papers.arxiv_2401_01564.entropy_upperbound_optimalRefinement_lt_U2`: strict residual energy
    and differential-entropy upper-bound reduction when `U₁` and `U₂` are correlated.
- **Concrete intended-domain witness**:
  - `Papers.arxiv_2401_01564.correlated_pair_lmmse_witness`: explicit correlated pair
    `(U₁, U₂)` on `Fin 2` verifying `Cov[U₂, U₁] ≠ 0`, `E[U₁ (R*)ᵀ] = 0`, and
    `E[‖R*‖²] < E[‖U₂‖²]`.

## Source correspondence

- Section II (`conference_101719.tex`, lines 502–511): `norm_sq_superposeSignal`,
  `avgTransmitPower_superposeSignal_eq_of_inner_re_eq_zero`,
  `integral_avgTransmitPower_superposeSignal_eq_of_uncorrelated`,
  `avgTransmitPower_superposeSignal_le_two_mul`, `channelSNR_one_lt_channelSNR_two`.
- Section III-B, Eqs. (4)–(9) (`conference_101719.tex`, lines 801–874):
  `integral_optimalRefinement_eq_zero`, `crossSecondMomentMatrix_U1_optimalRefinement_eq_zero`,
  `crossCovMatrix_optimalRefinement_U1_eq_zero`, `integral_norm_sq_optimalRefinement_le`,
  `eq_lmmseOptimal_of_integral_norm_sq_eq`, `integral_norm_sq_optimalRefinement_lt_U2`,
  `entropy_upperbound_optimalRefinement_lt_U2`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2401_01564

/-! ### 1. Superposition Modulation Power and Degraded Broadcast SNR (Section II) -/

section SuperpositionPowerAndSNR

/-- **Squared norm expansion of a superposition-coded constellation sequence**:
for `0 ≤ a ≤ 1`,
`‖√a Y₁ + √(1 - a) Y₂‖² = a ‖Y₁‖² + 2 √a √(1 - a) Re⟪Y₁, Y₂⟫ + (1 - a) ‖Y₂‖²`. -/
theorem norm_sq_superposeSignal {n : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (Y₁ Y₂ : EuclideanSpace ℂ (Fin n)) :
    ‖superposeSignal a Y₁ Y₂‖ ^ 2 =
      a * ‖Y₁‖ ^ 2 + 2 * Real.sqrt a * Real.sqrt (1 - a) * inner ℝ Y₁ Y₂ + (1 - a) * ‖Y₂‖ ^ 2 := by
  rw [superposeSignal_def, norm_add_sq_real, norm_smul, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg a),
    Real.norm_of_nonneg (Real.sqrt_nonneg (1 - a)),
    mul_pow, mul_pow, Real.sq_sqrt ha0, Real.sq_sqrt (sub_nonneg.mpr ha1),
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- **Average transmit power preservation under orthogonal superposition**: if
`avgTransmitPower n Y₁ = P`, `avgTransmitPower n Y₂ = P`, and `inner ℝ Y₁ Y₂ = 0`, then
`avgTransmitPower n (superposeSignal a Y₁ Y₂) = P` for every valid PAF `a ∈ (0.5, 1)`. -/
theorem avgTransmitPower_superposeSignal_eq_of_inner_re_eq_zero {n : ℕ} {a P : ℝ}
    (ha : IsValidPAF a) {Y₁ Y₂ : EuclideanSpace ℂ (Fin n)}
    (hP₁ : avgTransmitPower n Y₁ = P) (hP₂ : avgTransmitPower n Y₂ = P)
    (horth : inner ℝ Y₁ Y₂ = 0) :
    avgTransmitPower n (superposeSignal a Y₁ Y₂) = P := by
  rw [avgTransmitPower_def, norm_sq_superposeSignal ha.pos.le ha.2.le, horth]
  have h1 : ‖Y₁‖ ^ 2 / (n : ℝ) = P := hP₁
  have h2 : ‖Y₂‖ ^ 2 / (n : ℝ) = P := hP₂
  calc
    (a * ‖Y₁‖ ^ 2 + 2 * Real.sqrt a * Real.sqrt (1 - a) * 0 + (1 - a) * ‖Y₂‖ ^ 2) / (n : ℝ)
        = a * (‖Y₁‖ ^ 2 / (n : ℝ)) + (1 - a) * (‖Y₂‖ ^ 2 / (n : ℝ)) := by ring
    _ = a * P + (1 - a) * P := by rw [h1, h2]
    _ = P := by ring

/-- **Expected average transmit power preservation under uncorrelated constellation sequences**:
if `E[avgTransmitPower n Y₁] = P`, `E[avgTransmitPower n Y₂] = P`, and `E[inner ℝ Y₁ Y₂] = 0`,
then `E[avgTransmitPower n (superposeSignal a Y₁ Y₂)] = P` for every valid PAF `a ∈ (0.5, 1)`. -/
theorem integral_avgTransmitPower_superposeSignal_eq_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {a P : ℝ}
    (ha : IsValidPAF a) {Y₁ Y₂ : Ω → EuclideanSpace ℂ (Fin n)}
    (hY₁ : MemLp Y₁ 2 μ) (hY₂ : MemLp Y₂ 2 μ)
    (hP₁ : ∫ ω, avgTransmitPower n (Y₁ ω) ∂μ = P)
    (hP₂ : ∫ ω, avgTransmitPower n (Y₂ ω) ∂μ = P)
    (huncorr : ∫ ω, inner ℝ (Y₁ ω) (Y₂ ω) ∂μ = 0) :
    ∫ ω, avgTransmitPower n (superposeSignal a (Y₁ ω) (Y₂ ω)) ∂μ = P := by
  have hint₁ : Integrable (fun ω ↦ ‖Y₁ ω‖ ^ 2) μ := hY₁.norm.integrable_sq
  have hint₂ : Integrable (fun ω ↦ ‖Y₂ ω‖ ^ 2) μ := hY₂.norm.integrable_sq
  have hint₁₂ : Integrable (fun ω ↦ inner ℝ (Y₁ ω) (Y₂ ω)) μ :=
    (hY₁.norm.integrable_mul hY₂.norm).mono'
      (hY₁.aestronglyMeasurable.inner hY₂.aestronglyMeasurable)
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (Y₁ ω) (Y₂ ω))
  have hpt : ∀ ω, avgTransmitPower n (superposeSignal a (Y₁ ω) (Y₂ ω)) =
      (a / (n : ℝ)) * ‖Y₁ ω‖ ^ 2 +
        ((2 * Real.sqrt a * Real.sqrt (1 - a) / (n : ℝ)) * inner ℝ (Y₁ ω) (Y₂ ω) +
          ((1 - a) / (n : ℝ)) * ‖Y₂ ω‖ ^ 2) := fun ω ↦ by
    rw [avgTransmitPower_def, norm_sq_superposeSignal ha.pos.le ha.2.le]
    ring
  simp_rw [hpt]
  have hint₁₂' : Integrable (fun ω ↦
      (2 * Real.sqrt a * Real.sqrt (1 - a) / (n : ℝ)) * inner ℝ (Y₁ ω) (Y₂ ω) +
        ((1 - a) / (n : ℝ)) * ‖Y₂ ω‖ ^ 2) μ :=
    (hint₁₂.const_mul _).add (hint₂.const_mul _)
  rw [integral_add (hint₁.const_mul _) hint₁₂',
    integral_add (hint₁₂.const_mul _) (hint₂.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, huncorr]
  have h1 : (∫ ω, ‖Y₁ ω‖ ^ 2 ∂μ) / (n : ℝ) = P := by
    simpa [avgTransmitPower_def, integral_div] using hP₁
  have h2 : (∫ ω, ‖Y₂ ω‖ ^ 2 ∂μ) / (n : ℝ) = P := by
    simpa [avgTransmitPower_def, integral_div] using hP₂
  calc
    a / (n : ℝ) * ∫ ω, ‖Y₁ ω‖ ^ 2 ∂μ +
        (2 * Real.sqrt a * Real.sqrt (1 - a) / (n : ℝ) * 0 +
          (1 - a) / (n : ℝ) * ∫ ω, ‖Y₂ ω‖ ^ 2 ∂μ)
        = a * ((∫ ω, ‖Y₁ ω‖ ^ 2 ∂μ) / (n : ℝ)) +
            (1 - a) * ((∫ ω, ‖Y₂ ω‖ ^ 2 ∂μ) / (n : ℝ)) := by ring
    _ = a * P + (1 - a) * P := by rw [h1, h2]
    _ = P := by ring

/-- **Worst-case average transmit power bound**: for any `a ∈ (0.5, 1)` and any `Y₁, Y₂` with
`avgTransmitPower n Y₁ ≤ P` and `avgTransmitPower n Y₂ ≤ P`,
`avgTransmitPower n (superposeSignal a Y₁ Y₂) ≤ 2 * P`. -/
theorem avgTransmitPower_superposeSignal_le_two_mul {n : ℕ} {a P : ℝ}
    (ha : IsValidPAF a) {Y₁ Y₂ : EuclideanSpace ℂ (Fin n)}
    (hP₁ : avgTransmitPower n Y₁ ≤ P) (hP₂ : avgTransmitPower n Y₂ ≤ P) :
    avgTransmitPower n (superposeSignal a Y₁ Y₂) ≤ 2 * P := by
  have hcs : 2 * Real.sqrt a * Real.sqrt (1 - a) * inner ℝ Y₁ Y₂ ≤
      a * ‖Y₁‖ ^ 2 + (1 - a) * ‖Y₂‖ ^ 2 := by
    have hinner : inner ℝ Y₁ Y₂ ≤ ‖Y₁‖ * ‖Y₂‖ := real_inner_le_norm Y₁ Y₂
    have hsq : 0 ≤ (Real.sqrt a * ‖Y₁‖ - Real.sqrt (1 - a) * ‖Y₂‖) ^ 2 := sq_nonneg _
    have hmul_nonneg : 0 ≤ 2 * Real.sqrt a * Real.sqrt (1 - a) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hinner hmul_nonneg
    have hcalc : (Real.sqrt a * ‖Y₁‖ - Real.sqrt (1 - a) * ‖Y₂‖) ^ 2 =
        a * ‖Y₁‖ ^ 2 - 2 * Real.sqrt a * Real.sqrt (1 - a) * (‖Y₁‖ * ‖Y₂‖) +
          (1 - a) * ‖Y₂‖ ^ 2 := by
      calc
        (Real.sqrt a * ‖Y₁‖ - Real.sqrt (1 - a) * ‖Y₂‖) ^ 2
            = Real.sqrt a ^ 2 * ‖Y₁‖ ^ 2 -
                2 * Real.sqrt a * Real.sqrt (1 - a) * (‖Y₁‖ * ‖Y₂‖) +
                Real.sqrt (1 - a) ^ 2 * ‖Y₂‖ ^ 2 := by ring
        _ = a * ‖Y₁‖ ^ 2 - 2 * Real.sqrt a * Real.sqrt (1 - a) * (‖Y₁‖ * ‖Y₂‖) +
              (1 - a) * ‖Y₂‖ ^ 2 := by
            rw [Real.sq_sqrt ha.pos.le, Real.sq_sqrt ha.one_sub_pos.le]
    linarith
  rw [avgTransmitPower_def, norm_sq_superposeSignal ha.pos.le ha.2.le]
  have hnum : a * ‖Y₁‖ ^ 2 + 2 * Real.sqrt a * Real.sqrt (1 - a) * inner ℝ Y₁ Y₂ +
      (1 - a) * ‖Y₂‖ ^ 2 ≤ 2 * (a * ‖Y₁‖ ^ 2 + (1 - a) * ‖Y₂‖ ^ 2) := by linarith
  calc
    (a * ‖Y₁‖ ^ 2 + 2 * Real.sqrt a * Real.sqrt (1 - a) * inner ℝ Y₁ Y₂ + (1 - a) * ‖Y₂‖ ^ 2) /
        (n : ℝ)
        ≤ 2 * (a * (‖Y₁‖ ^ 2 / (n : ℝ)) + (1 - a) * (‖Y₂‖ ^ 2 / (n : ℝ))) := by
          have : (2 * (a * ‖Y₁‖ ^ 2 + (1 - a) * ‖Y₂‖ ^ 2)) / (n : ℝ) =
              2 * (a * (‖Y₁‖ ^ 2 / (n : ℝ)) + (1 - a) * (‖Y₂‖ ^ 2 / (n : ℝ))) := by ring
          rw [← this]
          exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg n)
    _ ≤ 2 * (a * P + (1 - a) * P) := by
          have ha_nonneg : 0 ≤ a := ha.pos.le
          have h1a_nonneg : 0 ≤ 1 - a := ha.one_sub_pos.le
          have hP₁' : ‖Y₁‖ ^ 2 / (n : ℝ) ≤ P := hP₁
          have hP₂' : ‖Y₂‖ ^ 2 / (n : ℝ) ≤ P := hP₂
          nlinarith
    _ = 2 * P := by ring

/-- **Degraded Gaussian broadcast channel SNR ordering**: when `0 < σ₂ < σ₁` and `0 < P`,
Receiver 1 has strictly lower SNR than Receiver 2 (`SNR₁ < SNR₂`). -/
theorem channelSNR_one_lt_channelSNR_two {P σ₁ σ₂ : ℝ} (hP : 0 < P)
    (hdeg : IsDegradedGaussianBroadcast σ₁ σ₂) :
    channelSNR P σ₁ < channelSNR P σ₂ := by
  rw [channelSNR_def, channelSNR_def]
  have hσ₂_pos : 0 < σ₂ := hdeg.1
  have hσ₁_pos : 0 < σ₁ := hσ₂_pos.trans hdeg.2
  have hsq : σ₂ ^ 2 < σ₁ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hσ₂_pos, abs_of_pos hσ₁_pos]
    exact hdeg.2)
  exact div_lt_div_of_pos_left hP (sq_pos_of_pos hσ₂_pos) hsq

end SuperpositionPowerAndSNR

/-! ### 2. LMMSE Decorrelator Optimality and Orthogonality Principle (Section III-B) -/

section LMMSETheorems

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma toEuclideanLin_integral {d₁ d₂ : ℕ} {μ : Measure Ω}
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) {U : Ω → EuclideanSpace ℝ (Fin d₁)}
    (hU : Integrable U μ) :
    W.toEuclideanLin (∫ ω, U ω ∂μ) = ∫ ω, W.toEuclideanLin (U ω) ∂μ :=
  (W.toEuclideanLin.toContinuousLinearMap.integral_comp_comm hU).symm

/-- **Zero mean of residual under normal equations**: if
`b₀ = E[U₂] - W₀ E[U₁]`, then `E[U₂ - W₀ U₁ - b₀] = 0`. -/
theorem integral_lmmseResidual_eq_zero_of_normalEq {d₁ d₂ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W₀ : Matrix (Fin d₂) (Fin d₁) ℝ)
    {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ) :
    let b₀ := (∫ ω, U₂ ω ∂μ) - W₀.toEuclideanLin (∫ ω, U₁ ω ∂μ)
    ∫ ω, lmmseResidual W₀ b₀ U₁ U₂ ω ∂μ = 0 := by
  intro b₀
  have h1 : Integrable U₁ μ := hU₁.integrable one_le_two
  have h2 : Integrable U₂ μ := hU₂.integrable one_le_two
  have hW1 : Integrable (fun ω ↦ W₀.toEuclideanLin (U₁ ω)) μ :=
    W₀.toEuclideanLin.toContinuousLinearMap.integrable_comp h1
  have hsub12 : Integrable (fun ω ↦ U₂ ω - W₀.toEuclideanLin (U₁ ω)) μ := h2.sub hW1
  simp only [lmmseResidual_def]
  rw [integral_sub hsub12 (integrable_const b₀),
    integral_sub h2 hW1,
    ← toEuclideanLin_integral W₀ h1,
    integral_const, probReal_univ, one_smul]
  dsimp only [b₀]
  abel

/-- **Uncorrelatedness (vanishing cross-covariance) under normal equations**: if
`W₀ Var[U₁] = Cov[U₂, U₁]` and `b₀ = E[U₂] - W₀ E[U₁]`, then
`Cov[U₂ - W₀ U₁ - b₀, U₁] = 0`. -/
theorem crossCovMatrix_lmmseResidual_U1_eq_zero_of_normalEq {d₁ d₂ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W₀ : Matrix (Fin d₂) (Fin d₁) ℝ}
    {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ)
    (hnormal : W₀ * ProbabilityTheory.crossCovMatrix μ U₁ U₁ =
      ProbabilityTheory.crossCovMatrix μ U₂ U₁) :
    let b₀ := (∫ ω, U₂ ω ∂μ) - W₀.toEuclideanLin (∫ ω, U₁ ω ∂μ)
    ProbabilityTheory.crossCovMatrix μ (lmmseResidual W₀ b₀ U₁ U₂) U₁ = 0 := by
  intro b₀
  ext i k
  have hU₁_coord : ∀ j : Fin d₁, MemLp (fun ω ↦ U₁ ω j) 2 μ := fun j ↦ by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hU₁
  have hU₂_coord : ∀ r : Fin d₂, MemLp (fun ω ↦ U₂ ω r) 2 μ := fun r ↦ by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp' hU₂
  have hsum_memLp : MemLp (fun ω ↦ ∑ j : Fin d₁, W₀ i j * U₁ ω j) 2 μ := by
    induction (Finset.univ : Finset (Fin d₁)) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      convert ((hU₁_coord j).const_mul (W₀ i j)).add ih using 1
      ext ω
      simp [Finset.sum_insert hj]
  have hfn_eq : (fun ω ↦ lmmseResidual W₀ b₀ U₁ U₂ ω i) =
      fun ω ↦ (U₂ ω i - ∑ j : Fin d₁, W₀ i j * U₁ ω j) - b₀ i := by
    ext ω
    simp [lmmseResidual_apply]
  rw [ProbabilityTheory.crossCovMatrix_apply, hfn_eq, covariance_sub_const_left]
  · change cov[(fun ω ↦ (U₂ ω).ofLp i) - (fun ω ↦ ∑ j : Fin d₁, W₀ i j * (U₁ ω).ofLp j),
      fun ω ↦ (U₁ ω).ofLp k; μ] = _
    rw [covariance_sub_left (hU₂_coord i) hsum_memLp (hU₁_coord k),
      covariance_fun_sum_left (fun j ↦ (hU₁_coord j).const_mul (W₀ i j)) (hU₁_coord k)]
    simp_rw [covariance_const_mul_left]
    have hnorm_ik : (W₀ * ProbabilityTheory.crossCovMatrix μ U₁ U₁) i k =
        (ProbabilityTheory.crossCovMatrix μ U₂ U₁) i k := congrFun (congrFun hnormal i) k
    simp only [Matrix.mul_apply, ProbabilityTheory.crossCovMatrix_apply] at hnorm_ik
    simp only [Matrix.zero_apply]
    linarith
  · exact ((hU₂_coord i).sub hsum_memLp).integrable one_le_two

/-- **Orthogonality principle (Eq. (9) in `arXiv:2401.01564v1`) under normal equations**:
if `W₀ Var[U₁] = Cov[U₂, U₁]` and `b₀ = E[U₂] - W₀ E[U₁]`, then
`E[U₁ (R₀)ᵀ] = 0`. -/
theorem crossSecondMomentMatrix_U1_lmmseResidual_eq_zero_of_normalEq {d₁ d₂ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W₀ : Matrix (Fin d₂) (Fin d₁) ℝ}
    {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ)
    (hnormal : W₀ * ProbabilityTheory.crossCovMatrix μ U₁ U₁ =
      ProbabilityTheory.crossCovMatrix μ U₂ U₁) :
    let b₀ := (∫ ω, U₂ ω ∂μ) - W₀.toEuclideanLin (∫ ω, U₁ ω ∂μ)
    ProbabilityTheory.crossSecondMomentMatrix μ U₁ (lmmseResidual W₀ b₀ U₁ U₂) = 0 := by
  intro b₀
  have hR₀ : MemLp (lmmseResidual W₀ b₀ U₁ U₂) 2 μ := memLp_lmmseResidual W₀ b₀ hU₁ hU₂
  rw [ProbabilityTheory.crossSecondMomentMatrix_eq_crossCovMatrix_add_outer hU₁ hR₀,
    integral_lmmseResidual_eq_zero_of_normalEq W₀ hU₁ hU₂,
    WithLp.ofLp_zero,
    show Matrix.vecMulVec (∫ ω, U₁ ω ∂μ).ofLp (0 : Fin d₂ → ℝ) = 0 by
      ext; simp [Matrix.vecMulVec_apply],
    add_zero,
    ← ProbabilityTheory.crossCovMatrix_transpose,
    crossCovMatrix_lmmseResidual_U1_eq_zero_of_normalEq hU₁ hU₂ hnormal,
    Matrix.transpose_zero]

/-- **Orthogonality of residual `R₀` against every affine predictor `W U₁ + b`**:
`E[⟪W U₁ + b, R₀⟫] = 0`. -/
theorem integral_inner_linear_lmmseResidual_eq_zero_of_normalEq {d₁ d₂ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W₀ : Matrix (Fin d₂) (Fin d₁) ℝ}
    {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ)
    (hnormal : W₀ * ProbabilityTheory.crossCovMatrix μ U₁ U₁ =
      ProbabilityTheory.crossCovMatrix μ U₂ U₁)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin d₂)) :
    let b₀ := (∫ ω, U₂ ω ∂μ) - W₀.toEuclideanLin (∫ ω, U₁ ω ∂μ)
    ∫ ω, inner ℝ (W.toEuclideanLin (U₁ ω) + b) (lmmseResidual W₀ b₀ U₁ U₂ ω) ∂μ = 0 := by
  intro b₀
  set R₀ := lmmseResidual W₀ b₀ U₁ U₂
  have hR₀ : MemLp R₀ 2 μ := memLp_lmmseResidual W₀ b₀ hU₁ hU₂
  have hR₀_int : Integrable R₀ μ := hR₀.integrable one_le_two
  have hWU₁ : MemLp (fun ω ↦ W.toEuclideanLin (U₁ ω)) 2 μ :=
    W.toEuclideanLin.toContinuousLinearMap.comp_memLp' hU₁
  have hint_lin : Integrable (fun ω ↦ inner ℝ (W.toEuclideanLin (U₁ ω)) (R₀ ω)) μ :=
    (hWU₁.norm.integrable_mul hR₀.norm).mono'
      (hWU₁.aestronglyMeasurable.inner hR₀.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
  have hint_const : Integrable (fun ω ↦ inner ℝ b (R₀ ω)) μ := hR₀_int.const_inner b
  have hpt : ∀ ω, inner ℝ (W.toEuclideanLin (U₁ ω) + b) (R₀ ω) =
      inner ℝ (W.toEuclideanLin (U₁ ω)) (R₀ ω) + inner ℝ b (R₀ ω) := fun ω ↦
    inner_add_left _ _ _
  have hone : ∀ ω, R₀ ω = (1 : Matrix (Fin d₂) (Fin d₂) ℝ).toEuclideanLin (R₀ ω) := fun ω ↦ by
    ext i
    simp
  have h1_term : ∫ ω, inner ℝ (W.toEuclideanLin (U₁ ω)) (R₀ ω) ∂μ =
      ∫ ω, inner ℝ (W.toEuclideanLin (U₁ ω))
        ((1 : Matrix (Fin d₂) (Fin d₂) ℝ).toEuclideanLin (R₀ ω)) ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [← hone ω])
  simp_rw [hpt]
  rw [integral_add hint_lin hint_const, h1_term,
    ProbabilityTheory.integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hU₁ hR₀ W 1,
    ← ProbabilityTheory.crossSecondMomentMatrix_transpose,
    crossSecondMomentMatrix_U1_lmmseResidual_eq_zero_of_normalEq hU₁ hU₂ hnormal,
    Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero,
    integral_inner hR₀_int b,
    integral_lmmseResidual_eq_zero_of_normalEq W₀ hU₁ hU₂,
    inner_zero_right, add_zero]

/-- **Pythagorean MSE decomposition for the LMMSE decorrelator (Eq. (6))**:
for any `(W₀, b₀)` satisfying the normal equations and any competitor `(W, b)`,
```
E[‖U₂ - W U₁ - b‖²] = E[‖R₀‖²] + E[‖(W₀ - W) U₁ + (b₀ - b)‖²].
``` -/
theorem integral_norm_sq_lmmseResidual_eq_add_of_normalEq {d₁ d₂ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W₀ : Matrix (Fin d₂) (Fin d₁) ℝ}
    {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ)
    (hnormal : W₀ * ProbabilityTheory.crossCovMatrix μ U₁ U₁ =
      ProbabilityTheory.crossCovMatrix μ U₂ U₁)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin d₂)) :
    let b₀ := (∫ ω, U₂ ω ∂μ) - W₀.toEuclideanLin (∫ ω, U₁ ω ∂μ)
    ∫ ω, ‖lmmseResidual W b U₁ U₂ ω‖ ^ 2 ∂μ =
      (∫ ω, ‖lmmseResidual W₀ b₀ U₁ U₂ ω‖ ^ 2 ∂μ) +
        ∫ ω, ‖(W₀ - W).toEuclideanLin (U₁ ω) + (b₀ - b)‖ ^ 2 ∂μ := by
  intro b₀
  set R₀ := lmmseResidual W₀ b₀ U₁ U₂
  set D : Ω → EuclideanSpace ℝ (Fin d₂) :=
    fun ω ↦ (W₀ - W).toEuclideanLin (U₁ ω) + (b₀ - b)
  have hR₀ : MemLp R₀ 2 μ := memLp_lmmseResidual W₀ b₀ hU₁ hU₂
  have hD : MemLp D 2 μ :=
    ((W₀ - W).toEuclideanLin.toContinuousLinearMap.comp_memLp' hU₁).add (memLp_const (b₀ - b))
  have hint_R₀ : Integrable (fun ω ↦ ‖R₀ ω‖ ^ 2) μ := hR₀.norm.integrable_sq
  have hint_D : Integrable (fun ω ↦ ‖D ω‖ ^ 2) μ := hD.norm.integrable_sq
  have hint_cross : Integrable (fun ω ↦ 2 * inner ℝ (D ω) (R₀ ω)) μ :=
    ((hD.norm.integrable_mul hR₀.norm).mono'
      (hD.aestronglyMeasurable.inner hR₀.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (D ω) (R₀ ω))).const_mul 2
  have hdecomp : ∀ ω, lmmseResidual W b U₁ U₂ ω = D ω + R₀ ω := fun ω ↦ by
    ext i
    simp only [lmmseResidual_apply, D, R₀, PiLp.add_apply, PiLp.sub_apply, Matrix.toLpLin_apply,
      Matrix.sub_apply, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    ring
  have hpt : ∀ ω, ‖lmmseResidual W b U₁ U₂ ω‖ ^ 2 =
      (‖R₀ ω‖ ^ 2 + 2 * inner ℝ (D ω) (R₀ ω)) + ‖D ω‖ ^ 2 := fun ω ↦ by
    rw [hdecomp ω, norm_add_sq_real]
    ring
  simp_rw [hpt]
  have hint_12 : Integrable (fun ω ↦ ‖R₀ ω‖ ^ 2 + 2 * inner ℝ (D ω) (R₀ ω)) μ :=
    hint_R₀.add hint_cross
  rw [integral_add hint_12 hint_D,
    integral_add hint_R₀ hint_cross,
    integral_const_mul,
    integral_inner_linear_lmmseResidual_eq_zero_of_normalEq hU₁ hU₂ hnormal (W₀ - W) (b₀ - b)]
  ring

/-- **Normal equation satisfied by `lmmseOptimalWeight`** whenever `Var[U₁]` is positive
definite: `W* Var[U₁] = Cov[U₂, U₁]`. -/
theorem lmmseOptimalWeight_mul_crossCovMatrix {d₁ d₂ : ℕ}
    (μ : Measure Ω) {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hVar : (ProbabilityTheory.crossCovMatrix μ U₁ U₁).PosDef) :
    lmmseOptimalWeight μ U₁ U₂ * ProbabilityTheory.crossCovMatrix μ U₁ U₁ =
      ProbabilityTheory.crossCovMatrix μ U₂ U₁ := by
  rw [lmmseOptimalWeight_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hVar.det_pos.ne'), Matrix.mul_one]

/-- **Zero mean of the optimal successive refinement vector** `R*`: `E[R*] = 0`. -/
theorem integral_optimalRefinement_eq_zero {d₁ d₂ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ) :
    ∫ ω, optimalRefinement μ U₁ U₂ ω ∂μ = 0 :=
  integral_lmmseResidual_eq_zero_of_normalEq (lmmseOptimalWeight μ U₁ U₂) hU₁ hU₂

/-- **Uncorrelatedness of `R*` and `U₁`**: when `Var[U₁]` is positive definite,
`Cov[R*, U₁] = 0`. -/
theorem crossCovMatrix_optimalRefinement_U1_eq_zero {d₁ d₂ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ)
    (hVar : (ProbabilityTheory.crossCovMatrix μ U₁ U₁).PosDef) :
    ProbabilityTheory.crossCovMatrix μ (optimalRefinement μ U₁ U₂) U₁ = 0 :=
  crossCovMatrix_lmmseResidual_U1_eq_zero_of_normalEq hU₁ hU₂
    (lmmseOptimalWeight_mul_crossCovMatrix μ hVar)

/-- **Orthogonality principle for `R*` (Eq. (9) in `arXiv:2401.01564v1`)**: when `Var[U₁]` is
positive definite, `E[U₁ (R*)ᵀ] = 0`. -/
theorem crossSecondMomentMatrix_U1_optimalRefinement_eq_zero {d₁ d₂ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ)
    (hVar : (ProbabilityTheory.crossCovMatrix μ U₁ U₁).PosDef) :
    ProbabilityTheory.crossSecondMomentMatrix μ U₁ (optimalRefinement μ U₁ U₂) = 0 :=
  crossSecondMomentMatrix_U1_lmmseResidual_eq_zero_of_normalEq hU₁ hU₂
    (lmmseOptimalWeight_mul_crossCovMatrix μ hVar)

/-- **Global MSE optimality of `(W*, b*)` (Eqs. (6)–(8) in `arXiv:2401.01564v1`)**:
when `Var[U₁]` is positive definite, `R* = U₂ - W* U₁ - b*` minimizes `E[‖U₂ - W U₁ - b‖₂²]`
over all matrices `W` and bias vectors `b`. -/
theorem integral_norm_sq_optimalRefinement_le {d₁ d₂ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ)
    (hVar : (ProbabilityTheory.crossCovMatrix μ U₁ U₁).PosDef)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin d₂)) :
    ∫ ω, ‖optimalRefinement μ U₁ U₂ ω‖ ^ 2 ∂μ ≤
      ∫ ω, ‖lmmseResidual W b U₁ U₂ ω‖ ^ 2 ∂μ := by
  have hpyth := integral_norm_sq_lmmseResidual_eq_add_of_normalEq hU₁ hU₂
    (lmmseOptimalWeight_mul_crossCovMatrix μ hVar) W b
  have hnonneg : 0 ≤ ∫ ω, ‖(lmmseOptimalWeight μ U₁ U₂ - W).toEuclideanLin (U₁ ω) +
      (lmmseOptimalBias μ U₁ U₂ - b)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  dsimp only at hpyth
  simp only [optimalRefinement_def, lmmseOptimalBias_def] at hnonneg ⊢
  linarith

/-- **Uniqueness of the global LMMSE minimizer**: when `Var[U₁]` is positive definite, any
`(W, b)` achieving the minimum residual MSE `E[‖R*‖₂²]` must equal `(W*, b*)`. -/
theorem eq_lmmseOptimal_of_integral_norm_sq_eq {d₁ d₂ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ)
    (hVar : (ProbabilityTheory.crossCovMatrix μ U₁ U₁).PosDef)
    {W : Matrix (Fin d₂) (Fin d₁) ℝ} {b : EuclideanSpace ℝ (Fin d₂)}
    (heq : ∫ ω, ‖lmmseResidual W b U₁ U₂ ω‖ ^ 2 ∂μ =
      ∫ ω, ‖optimalRefinement μ U₁ U₂ ω‖ ^ 2 ∂μ) :
    W = lmmseOptimalWeight μ U₁ U₂ ∧ b = lmmseOptimalBias μ U₁ U₂ := by
  set W₀ := lmmseOptimalWeight μ U₁ U₂
  set b₀ := lmmseOptimalBias μ U₁ U₂
  set D : Ω → EuclideanSpace ℝ (Fin d₂) :=
    fun ω ↦ (W₀ - W).toEuclideanLin (U₁ ω) + (b₀ - b)
  have hpyth := integral_norm_sq_lmmseResidual_eq_add_of_normalEq hU₁ hU₂
    (lmmseOptimalWeight_mul_crossCovMatrix μ hVar) W b
  dsimp only at hpyth
  have hD_int_zero : ∫ ω, ‖D ω‖ ^ 2 ∂μ = 0 := by
    simp only [optimalRefinement_def, lmmseOptimalBias_def] at heq
    dsimp only [D, W₀, b₀, lmmseOptimalBias_def]
    linarith
  have hD : MemLp D 2 μ :=
    ((W₀ - W).toEuclideanLin.toContinuousLinearMap.comp_memLp' hU₁).add (memLp_const (b₀ - b))
  have hae_D : ∀ᵐ ω ∂μ, D ω = 0 := by
    have hsq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hD.norm.integrable_sq).mp
      hD_int_zero
    filter_upwards [hsq] with ω hω
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hD_mean : ∫ ω, D ω ∂μ = 0 := by
    rw [integral_congr_ae hae_D, integral_zero]
  have hmean_eq : (W₀ - W).toEuclideanLin (∫ ω, U₁ ω ∂μ) + (b₀ - b) = 0 := by
    have h1 : Integrable (fun ω ↦ (W₀ - W).toEuclideanLin (U₁ ω)) μ :=
      (W₀ - W).toEuclideanLin.toContinuousLinearMap.integrable_comp (hU₁.integrable one_le_two)
    rw [← hD_mean]
    dsimp only [D]
    rw [integral_add h1 (integrable_const (b₀ - b)),
      ← toEuclideanLin_integral (W₀ - W) (hU₁.integrable one_le_two),
      integral_const, probReal_univ, one_smul]
  have hae_lin : ∀ᵐ ω ∂μ, (W₀ - W).toEuclideanLin (U₁ ω - ∫ ω', U₁ ω' ∂μ) = 0 := by
    filter_upwards [hae_D] with ω hω
    have hsub : D ω - ((W₀ - W).toEuclideanLin (∫ ω', U₁ ω' ∂μ) + (b₀ - b)) = 0 := by
      rw [hω, hmean_eq, sub_zero]
    have hlin_sub : D ω - ((W₀ - W).toEuclideanLin (∫ ω', U₁ ω' ∂μ) + (b₀ - b)) =
        (W₀ - W).toEuclideanLin (U₁ ω - ∫ ω', U₁ ω' ∂μ) := by
      ext j
      simp only [D, PiLp.sub_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.sub_apply,
        Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
      rw [add_sub_add_right_eq_sub]
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rwa [hlin_sub] at hsub
  have hW_eq : W = W₀ := by
    ext i j
    have hquad : star (W₀ i - W i) ⬝ᵥ
        (ProbabilityTheory.crossCovMatrix μ U₁ U₁ *ᵥ (W₀ i - W i)) = 0 := by
      have hae_coord : ∀ᵐ ω ∂μ, (W₀ i - W i) ⬝ᵥ (U₁ ω - ∫ ω', U₁ ω' ∂μ).ofLp = 0 := by
        filter_upwards [hae_lin] with ω hω
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d₂) ↦ v i) hω
        simp only [Matrix.toLpLin_apply, Matrix.sub_apply, Matrix.mulVec, dotProduct,
          PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib, WithLp.ofLp_zero, Pi.zero_apply] at hi
        simp only [dotProduct, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]
        linarith
      set U₁c : Ω → EuclideanSpace ℝ (Fin d₁) := fun ω ↦ U₁ ω - ∫ ω', U₁ ω' ∂μ
      have hU₁c : MemLp U₁c 2 μ := hU₁.sub (memLp_const _)
      have hU₁c_mean : ∫ ω, U₁c ω ∂μ = 0 := by
        dsimp only [U₁c]
        rw [integral_sub (hU₁.integrable one_le_two) (integrable_const _),
          integral_const, probReal_univ, one_smul, sub_self]
      have hU₁c_cov : ProbabilityTheory.secondMomentMatrix μ U₁c =
          ProbabilityTheory.crossCovMatrix μ U₁ U₁ := by
        have hstein := ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hU₁c
        have hcov_shift : TauCeti.covMatrix (μ.map U₁c) =
            ProbabilityTheory.crossCovMatrix μ U₁ U₁ := by
          rw [ProbabilityTheory.crossCovMatrix_self_eq_covMatrix_map
            hU₁.aestronglyMeasurable.aemeasurable]
          have hint_U₁ : ∀ k : Fin d₁, Integrable (fun ω ↦ (U₁ ω).ofLp k) μ := fun k ↦ by
            have hc : MemLp (fun ω ↦ U₁ ω k) 2 μ := by
              simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
                (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hU₁
            exact hc.integrable one_le_two
          ext r s
          simp only [TauCeti.covMatrix_apply, ← EuclideanSpace.coe_proj]
          rw [covariance_map (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.aestronglyMeasurable
              (EuclideanSpace.proj (𝕜 := ℝ) s).continuous.aestronglyMeasurable
              hU₁c.aestronglyMeasurable.aemeasurable,
            covariance_map (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.aestronglyMeasurable
              (EuclideanSpace.proj (𝕜 := ℝ) s).continuous.aestronglyMeasurable
              hU₁.aestronglyMeasurable.aemeasurable]
          have hsub_r : (fun ω ↦ (U₁c ω).ofLp r) =
              (fun ω ↦ (U₁ ω).ofLp r) - fun _ ↦ (∫ ω', U₁ ω' ∂μ).ofLp r := funext fun _ ↦ rfl
          have hsub_s : (fun ω ↦ (U₁c ω).ofLp s) =
              (fun ω ↦ (U₁ ω).ofLp s) - fun _ ↦ (∫ ω', U₁ ω' ∂μ).ofLp s := funext fun _ ↦ rfl
          simp only [Function.comp_def, EuclideanSpace.coe_proj, hsub_r, hsub_s]
          change cov[fun ω ↦ (U₁ ω).ofLp r - (∫ ω', U₁ ω' ∂μ).ofLp r,
            fun ω ↦ (U₁ ω).ofLp s - (∫ ω', U₁ ω' ∂μ).ofLp s; μ] = _
          rw [covariance_sub_const_left, covariance_sub_const_right]
          · exact hint_U₁ s
          · exact hint_U₁ r
        rw [hU₁c_mean, WithLp.ofLp_zero, Matrix.vecMulVec_zero, add_zero, hcov_shift] at hstein
        exact hstein
      simp only [star_trivial]
      rw [← hU₁c_cov, ProbabilityTheory.dotProduct_secondMomentMatrix_mulVec hU₁c (W₀ i - W i)]
      exact integral_eq_zero_of_ae (hae_coord.mono fun ω hω ↦ by
        dsimp only [U₁c]
        rw [hω, sq, mul_zero]
        rfl)
    have hrow0 : W₀ i - W i = 0 := by
      by_contra hne
      exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hVar).2 hne).ne' hquad
    exact sub_eq_zero.mp (congrFun hrow0 j) |>.symm
  refine ⟨hW_eq, ?_⟩
  subst hW_eq
  simp only [sub_self, map_zero, LinearMap.zero_apply, zero_add] at hmean_eq
  exact (sub_eq_zero.mp hmean_eq).symm

/-- **Residual energy reduction (`E[‖R*‖₂²] ≤ E[‖U₂‖₂²]`)**: taking `(W, b) = (0, 0)` in global
LMMSE optimality shows that decorrelation never increases expected squared norm. -/
theorem integral_norm_sq_optimalRefinement_le_U2 {d₁ d₂ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ)
    (hVar : (ProbabilityTheory.crossCovMatrix μ U₁ U₁).PosDef) :
    ∫ ω, ‖optimalRefinement μ U₁ U₂ ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖U₂ ω‖ ^ 2 ∂μ := by
  have hopt := integral_norm_sq_optimalRefinement_le hU₁ hU₂ hVar 0 0
  have hzero : ∀ ω, lmmseResidual (0 : Matrix (Fin d₂) (Fin d₁) ℝ) 0 U₁ U₂ ω = U₂ ω := fun ω ↦ by
    simp [lmmseResidual_def]
  simp_rw [hzero] at hopt
  exact hopt

/-- **Strict residual energy reduction when `U₁` and `U₂` are correlated**: if `Var[U₁]` is
positive definite and `Cov[U₂, U₁] ≠ 0`, then `E[‖R*‖₂²] < E[‖U₂‖₂²]`. -/
theorem integral_norm_sq_optimalRefinement_lt_U2 {d₁ d₂ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ)
    (hVar : (ProbabilityTheory.crossCovMatrix μ U₁ U₁).PosDef)
    (hcorr : ProbabilityTheory.crossCovMatrix μ U₂ U₁ ≠ 0) :
    ∫ ω, ‖optimalRefinement μ U₁ U₂ ω‖ ^ 2 ∂μ < ∫ ω, ‖U₂ ω‖ ^ 2 ∂μ := by
  refine lt_of_le_of_ne (integral_norm_sq_optimalRefinement_le_U2 hU₁ hU₂ hVar) fun heq ↦ ?_
  have hzero : ∀ ω, lmmseResidual (0 : Matrix (Fin d₂) (Fin d₁) ℝ) 0 U₁ U₂ ω = U₂ ω := fun ω ↦ by
    simp [lmmseResidual_def]
  have heq' : ∫ ω, ‖lmmseResidual (0 : Matrix (Fin d₂) (Fin d₁) ℝ) 0 U₁ U₂ ω‖ ^ 2 ∂μ =
      ∫ ω, ‖optimalRefinement μ U₁ U₂ ω‖ ^ 2 ∂μ := by
    simp_rw [hzero]
    exact heq.symm
  obtain ⟨hW0, _⟩ := eq_lmmseOptimal_of_integral_norm_sq_eq hU₁ hU₂ hVar heq'
  have hnorm := lmmseOptimalWeight_mul_crossCovMatrix (U₂ := U₂) μ hVar
  rw [← hW0, Matrix.zero_mul] at hnorm
  exact hcorr hnorm.symm

/-- **Strict improvement of the Proposition 1 differential-entropy upper bound via LMMSE
decorrelation**: for `2n`-dimensional correlated feature vectors (`n ≥ 1`, `Var[U₁] ≻ 0`,
`Cov[U₂, U₁] ≠ 0`, `0 < E[‖R*‖₂²]`), the entropy upper bound of Proposition 1 for `R*` is
strictly smaller than that for `U₂`. -/
theorem entropy_upperbound_optimalRefinement_lt_U2 {n : ℕ} (hn : 0 < n)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U₁ U₂ : Ω → EuclideanSpace ℝ (Fin (2 * n))}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ)
    (hVar : (ProbabilityTheory.crossCovMatrix μ U₁ U₁).PosDef)
    (hcorr : ProbabilityTheory.crossCovMatrix μ U₂ U₁ ≠ 0)
    (hR_pos : 0 < ∫ ω, ‖optimalRefinement μ U₁ U₂ ω‖ ^ 2 ∂μ) :
    (n : ℝ) * Real.log (Real.pi * Real.exp 1 / (n : ℝ) *
        ∫ ω, ‖optimalRefinement μ U₁ U₂ ω‖ ^ 2 ∂μ) <
      (n : ℝ) * Real.log (Real.pi * Real.exp 1 / (n : ℝ) * ∫ ω, ‖U₂ ω‖ ^ 2 ∂μ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_pos : 0 < Real.pi * Real.exp 1 / (n : ℝ) := by positivity
  have hlt := integral_norm_sq_optimalRefinement_lt_U2 hU₁ hU₂ hVar hcorr
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (mul_pos hc_pos hR_pos) (mul_lt_mul_of_pos_left hlt hc_pos))
    hn_pos

end LMMSETheorems

/-! ### 3. Concrete Non-Vacuity Witness for Correlated Features (`n = 1`, `2n = 2`) -/

section NonVacuityWitness

/-- **Concrete correlated two-user feature witness (`n = 1`, `2n = 2`)**: on the product of two
independent two-dimensional standard Gaussian vectors `(U₁, ε)`, setting `U₂ = 2 • U₁ + ε`
produces `Var[U₁] = 1` (`PosDef`), `Cov[U₂, U₁] = 2 • 1 ≠ 0`, `W* = 2 • 1`, `b* = 0`,
`R* = ε`, `E[U₁ (R*)ᵀ] = 0`, and `E[‖R*‖²] = 2 < 10 = E[‖U₂‖²]`. -/
theorem correlated_pair_lmmse_witness :
    let Ω₀ := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
    let μ₀ : Measure Ω₀ :=
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1)
    let U₁ : Ω₀ → EuclideanSpace ℝ (Fin 2) := Prod.fst
    let U₂ : Ω₀ → EuclideanSpace ℝ (Fin 2) := fun ω ↦ (2 : ℝ) • ω.1 + ω.2
    (ProbabilityTheory.crossCovMatrix μ₀ U₁ U₁).PosDef ∧
      ProbabilityTheory.crossCovMatrix μ₀ U₂ U₁ ≠ 0 ∧
      ProbabilityTheory.crossSecondMomentMatrix μ₀ U₁ (optimalRefinement μ₀ U₁ U₂) = 0 ∧
      ∫ ω, ‖optimalRefinement μ₀ U₁ U₂ ω‖ ^ 2 ∂μ₀ < ∫ ω, ‖U₂ ω‖ ^ 2 ∂μ₀ := by
  intro Ω₀ μ₀ U₁ U₂
  have hU₁_mem : MemLp U₁ 2 μ₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp (by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
      exact ProbabilityTheory.IsGaussian.memLp_two_id)
  have hε_mem : MemLp (Prod.snd : Ω₀ → EuclideanSpace ℝ (Fin 2)) 2 μ₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp (by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
      exact ProbabilityTheory.IsGaussian.memLp_two_id)
  have hU₂_mem : MemLp U₂ 2 μ₀ := (hU₁_mem.const_smul (2 : ℝ)).add hε_mem
  have hVar1 : ProbabilityTheory.crossCovMatrix μ₀ U₁ U₁ = 1 := by
    rw [ProbabilityTheory.crossCovMatrix_self_eq_covMatrix_map measurable_fst.aemeasurable,
      Measure.map_fst_prod, measure_univ, one_smul,
      covMatrix_multivariateGaussian _ Matrix.PosDef.one.posSemidef]
  have hVar_pd : (ProbabilityTheory.crossCovMatrix μ₀ U₁ U₁).PosDef := by
    rw [hVar1]
    exact Matrix.PosDef.one
  have hindep : IndepFun U₁ (Prod.snd : Ω₀ → EuclideanSpace ℝ (Fin 2)) μ₀ :=
    indepFun_prod measurable_id measurable_id
  have hCov21 : ProbabilityTheory.crossCovMatrix μ₀ U₂ U₁ = (2 : ℝ) • 1 := by
    ext i j
    have h1i : MemLp (fun ω : Ω₀ ↦ ω.1 i) 2 μ₀ := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hU₁_mem
    have h1j : MemLp (fun ω : Ω₀ ↦ ω.1 j) 2 μ₀ := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hU₁_mem
    have h2i : MemLp (fun ω : Ω₀ ↦ ω.2 i) 2 μ₀ := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hε_mem
    have hindep_ij : IndepFun (fun ω : Ω₀ ↦ ω.2 i) (fun ω : Ω₀ ↦ ω.1 j) μ₀ :=
      (hindep.symm).comp (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
        (EuclideanSpace.proj (𝕜 := ℝ) j).measurable
    have hcov_eps : cov[fun ω : Ω₀ ↦ ω.2 i, fun ω : Ω₀ ↦ ω.1 j; μ₀] = 0 :=
      hindep_ij.covariance_eq_zero h2i h1j
    have hself : cov[fun ω : Ω₀ ↦ ω.1 i, fun ω : Ω₀ ↦ ω.1 j; μ₀] =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      have := congrFun (congrFun hVar1 i) j
      simpa [ProbabilityTheory.crossCovMatrix_apply] using this
    simp only [ProbabilityTheory.crossCovMatrix_apply, U₁, U₂, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.smul_apply]
    change cov[(fun ω : Ω₀ ↦ 2 * ω.1.ofLp i) + (fun ω : Ω₀ ↦ ω.2.ofLp i),
      fun ω : Ω₀ ↦ ω.1.ofLp j; μ₀] = 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [covariance_add_left (h1i.const_mul 2) h2i h1j,
      covariance_const_mul_left, hcov_eps, add_zero, hself]
  have hCov_ne : ProbabilityTheory.crossCovMatrix μ₀ U₂ U₁ ≠ 0 := by
    rw [hCov21]
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp at this
  exact ⟨hVar_pd, hCov_ne,
    crossSecondMomentMatrix_U1_optimalRefinement_eq_zero hU₁_mem hU₂_mem hVar_pd,
    integral_norm_sq_optimalRefinement_lt_U2 hU₁_mem hU₂_mem hVar_pd hCov_ne⟩

end NonVacuityWitness

end Papers.arxiv_2401_01564
