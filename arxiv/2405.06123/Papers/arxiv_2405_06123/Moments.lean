module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.Model
public import Papers.arxiv_2405_06123.KolmogorovKernel
public import Papers.arxiv_2405_06123.CanonicalProcess
public import Papers.arxiv_2405_06123.GeneratingFunction
public import Papers.arxiv_2405_06123.MixedPGF
public import Papers.arxiv_2405_06123.MomentExpectations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Conditional Moments, Mixed Moments, and Correlation Index (`arXiv:2405.06123v1`, Section 4)

This module formalizes Section 4 of Di Crescenzo and Paraggio (`arXiv:2405.06123v1`) under
standard Lean axioms: closed-form conditional moments (`meanX_eq`, `secondMomentX_eq`, `varX_eq`,
`meanY_eq`, `mixedMoment_eq`, `secondMomentY_eq`), Fano and CV identities, and the adimensional
correlation index `corrIndex` (`\label{coeffr}`, `\label{corr-index}`).

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 4 (`\label{Section4}`):
  - Eqs. `\label{mX}`, `\label{VarX}`: `meanX_eq`, `secondMomentX_eq`, `varX_eq`.
  - Proposition (`\label{mY}`): `meanY_eq`.
  - Proposition (`\label{mom2Y}`): `secondMomentY_eq`.
  - Proposition (`\label{mXY}`): `mixedMoment_eq`.
  - Definition `\label{coeffr}` (`\label{corr-index}`): `corrIndex_eq_gammaFun_div`,
    `corrIndex_lt_one_iff_covXY_neg`, `corrIndex_eq_one_iff_covXY_zero`,
    `one_lt_corrIndex_iff_covXY_pos`, and `corrXY` equivalences.
-/

public section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2405_06123

section MomentsAndCovariance

variable {Ω : Type*} [MeasurableSpace Ω]

theorem hasDerivWithinAt_meanX (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (meanX P X) ((lam t - mu t) * meanX P X t) (Set.Ici 0) t := by
  have hd := hasDerivWithinAt_expectation_poly (P := P) (X := X) (Y := Y)
    hlam hmu hlam_nn hmu_nn j
    (fun p ↦ (p.1 : ℝ)) 1 1 zero_le_one (fun p ↦ by
      rw [Nat.abs_cast, pow_one, one_mul]
      exact_mod_cast Nat.le_of_lt (by omega : p.1 < p.1 + p.2 + 1))
    ht
  refine (hd.congr (fun s hs ↦ meanX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j hs)
    (meanX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht)).congr_deriv ?_
  have heq :
      (∑' q : ℕ × ℕ, (q.1 : ℝ) *
        (lam t * (((q.1 + 1 : ℕ) : ℝ) - (q.1 : ℝ)) +
          mu t * (((q.1 - 1 : ℕ) : ℝ) - (q.1 : ℝ))) * stateProb P X Y t q.1 q.2) =
      ∑' q : ℕ × ℕ, (lam t - mu t) * ((q.1 : ℝ) * stateProb P X Y t q.1 q.2) := by
    refine tsum_congr fun q ↦ ?_
    rcases q.1 with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast; ring
  rw [heq, tsum_mul_left, ← meanX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht]

/-- **Eq. `\label{mX}`**: `m_X(t; j) = j η(t)` for all `t ≥ 0`. -/
theorem meanX_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t = (j : ℝ) * etaFun lam mu t := by
  let g : ℝ → ℝ := fun s ↦ meanX P X s / etaFun lam mu s
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
    have h1 := hasDerivWithinAt_meanX P X Y hlam hmu hlam_nn hmu_nn j hs
    have h2 := hasDerivWithinAt_inv_etaFun hlam hmu hs
    have hd := h1.mul h2
    refine (hd.congr (fun u _ ↦ div_eq_mul_inv _ _) (div_eq_mul_inv _ _)).congr_deriv ?_
    have hne : etaFun lam mu s ≠ 0 := etaFun_ne_zero lam mu s
    field_simp; ring
  have hg0 : g t = g 0 := eq_on_Ici_of_hasDerivWithinAt_zero hg_deriv ht
  have hz : g 0 = (j : ℝ) := by
    have hmean0 : meanX P X 0 = (j : ℝ) := by
      rw [meanX_def]
      have hcongr : (fun ω ↦ (X 0 ω : ℝ)) =ᵐ[P] fun _ ↦ (j : ℝ) :=
        (IsTwoDimBirthDeathProcess.init_X (P := P) (X := X) (Y := Y)
          (lam := lam) (mu := mu) (j := j)).mono fun ω hω ↦ by simp [hω]
      rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    simp [g, hmean0]
  rw [hz] at hg0
  have hne : etaFun lam mu t ≠ 0 := etaFun_ne_zero lam mu t
  exact (div_eq_iff hne).mp hg0

theorem hasDerivWithinAt_secondMomentX (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (secondMomentX P X)
      (2 * (lam t - mu t) * secondMomentX P X t + (lam t + mu t) * meanX P X t)
      (Set.Ici 0) t := by
  have hd := hasDerivWithinAt_expectation_poly (P := P) (X := X) (Y := Y)
    hlam hmu hlam_nn hmu_nn j
    (fun p ↦ (p.1 : ℝ) ^ 2) 2 1 zero_le_one (fun p ↦ by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast (by omega : p.1 ≤ p.1 + p.2 + 1)) 2)
    ht
  refine (hd.congr (fun s hs ↦ secondMomentX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j hs)
    (secondMomentX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht)).congr_deriv ?_
  have hs2 : Summable (fun q : ℕ × ℕ ↦
      (2 * (lam t - mu t)) * ((q.1 : ℝ) ^ 2 * stateProb P X Y t q.1 q.2)) :=
    (summable_pow_stateProb hlam hmu hlam_nn hmu_nn j ht (fun q ↦ (q.1 : ℝ) ^ 2) 2 fun q ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.le_add_right q.1 q.2) 2).mul_left _
  have hs1 : Summable (fun q : ℕ × ℕ ↦
      (lam t + mu t) * ((q.1 : ℝ) * stateProb P X Y t q.1 q.2)) :=
    (summable_pow_stateProb hlam hmu hlam_nn hmu_nn j ht (fun q ↦ (q.1 : ℝ)) 1 fun q ↦ by
      rw [Nat.abs_cast, pow_one]; exact_mod_cast Nat.le_add_right q.1 q.2).mul_left _
  have heq :
      (∑' q : ℕ × ℕ, (q.1 : ℝ) *
        (lam t * (((q.1 + 1 : ℕ) : ℝ) ^ 2 - (q.1 : ℝ) ^ 2) +
          mu t * (((q.1 - 1 : ℕ) : ℝ) ^ 2 - (q.1 : ℝ) ^ 2)) * stateProb P X Y t q.1 q.2) =
      ∑' q : ℕ × ℕ,
        (2 * (lam t - mu t) * ((q.1 : ℝ) ^ 2 * stateProb P X Y t q.1 q.2) +
          (lam t + mu t) * ((q.1 : ℝ) * stateProb P X Y t q.1 q.2)) := by
    refine tsum_congr fun q ↦ ?_
    rcases q.1 with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast; ring
  rw [heq, hs2.tsum_add hs1, tsum_mul_left, tsum_mul_left,
    ← secondMomentX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht,
    ← meanX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht]

/-- Closed-form expression for `secondMomentX` (`m_{2,X}(t; j)`). -/
theorem secondMomentX_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    secondMomentX P X t = (j : ℝ) ^ 2 * etaFun lam mu t ^ 2 +
      (j : ℝ) * etaFun lam mu t ^ 2 * (1 / etaFun lam mu t + 2 * phiXFun lam mu t - 1) := by
  let invE2 : ℝ → ℝ := fun s ↦ (etaFun lam mu s)⁻¹ ^ 2
  have hinvE2_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt invE2 (-2 * (lam s - mu s) * invE2 s) (Set.Ici 0) s := fun s hs ↦ by
    have hd := (hasDerivWithinAt_inv_etaFun hlam hmu hs).pow 2
    refine hd.congr_deriv ?_
    have hne : etaFun lam mu s ≠ 0 := etaFun_ne_zero lam mu s
    dsimp only [invE2]
    norm_num
    field_simp
    ring
  let g : ℝ → ℝ := fun s ↦
    secondMomentX P X s * invE2 s -
      ((j : ℝ) ^ 2 + (j : ℝ) * ∫ τ in (0 : ℝ)..s, (lam τ + mu τ) / etaFun lam mu τ)
  have hcont_int : ContinuousOn (fun τ ↦ (lam τ + mu τ) / etaFun lam mu τ) (Set.Ici 0) :=
    (hlam.add hmu).div (continuousOn_etaFun hlam hmu) (fun τ _ ↦ etaFun_ne_zero lam mu τ)
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
    have h1 := (hasDerivWithinAt_secondMomentX P X Y hlam hmu hlam_nn hmu_nn j hs).mul
      (hinvE2_deriv s hs)
    have h2 := (hasDerivWithinAt_integral_Ici hcont_int hs).const_mul (j : ℝ)
    have h2' := (hasDerivWithinAt_const s (Set.Ici 0) ((j : ℝ) ^ 2)).add h2
    refine (h1.sub h2').congr_deriv ?_
    rw [meanX_eq P X Y hlam hmu hlam_nn hmu_nn j hs]
    have hne : etaFun lam mu s ≠ 0 := etaFun_ne_zero lam mu s
    dsimp only [invE2]
    field_simp; ring
  have hg0 : g t = g 0 := eq_on_Ici_of_hasDerivWithinAt_zero hg_deriv ht
  have hz : g 0 = 0 := by
    have hm20 : secondMomentX P X 0 = (j : ℝ) ^ 2 := by
      rw [secondMomentX_def]
      have hcongr : (fun ω ↦ (X 0 ω : ℝ) ^ 2) =ᵐ[P] fun _ ↦ (j : ℝ) ^ 2 :=
        (IsTwoDimBirthDeathProcess.init_X (P := P) (X := X) (Y := Y)
          (lam := lam) (mu := mu) (j := j)).mono fun ω hω ↦ by simp [hω]
      rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    simp [g, invE2, hm20]
  rw [hz, sub_eq_zero, integral_lam_add_mu_div_etaFun hlam hmu ht] at hg0
  have hne : etaFun lam mu t ≠ 0 := etaFun_ne_zero lam mu t
  dsimp only [invE2] at hg0
  calc secondMomentX P X t
      = (secondMomentX P X t * (etaFun lam mu t)⁻¹ ^ 2) * etaFun lam mu t ^ 2 := by field_simp
    _ = ((j : ℝ) ^ 2 + (j : ℝ) * (1 / etaFun lam mu t + 2 * phiXFun lam mu t - 1)) *
          etaFun lam mu t ^ 2 := by rw [hg0]
    _ = (j : ℝ) ^ 2 * etaFun lam mu t ^ 2 +
          (j : ℝ) * etaFun lam mu t ^ 2 *
            (1 / etaFun lam mu t + 2 * phiXFun lam mu t - 1) := by ring

theorem varX_eq_secondMoment_sub (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = secondMomentX P X t - meanX P X t ^ 2 := by
  rw [varX_def, ProbabilityTheory.variance_eq_sub
    (memLp_spreaders P X Y hlam hmu hlam_nn hmu_nn j 2 ht), secondMomentX_def, meanX_def]
  rfl

/-- **Eq. `\label{VarX}`**: `Var_X(t; j) = j η(t)² (1 / η(t) + 2 φ_X(t) - 1)` for `t ≥ 0`. -/
theorem varX_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = (j : ℝ) * etaFun lam mu t ^ 2 *
      (1 / etaFun lam mu t + 2 * phiXFun lam mu t - 1) := by
  rw [varX_eq_secondMoment_sub P X Y hlam hmu hlam_nn hmu_nn j ht,
    secondMomentX_eq P X Y hlam hmu hlam_nn hmu_nn j ht,
    meanX_eq P X Y hlam hmu hlam_nn hmu_nn j ht]
  ring

theorem hasDerivWithinAt_meanY (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (meanY P Y) (mu t * meanX P X t) (Set.Ici 0) t := by
  have hd := hasDerivWithinAt_expectation_poly (P := P) (X := X) (Y := Y)
    hlam hmu hlam_nn hmu_nn j
    (fun p ↦ (p.2 : ℝ)) 1 1 zero_le_one (fun p ↦ by
      rw [Nat.abs_cast, pow_one, one_mul]
      exact_mod_cast Nat.le_of_lt (by omega : p.2 < p.1 + p.2 + 1))
    ht
  refine (hd.congr (fun s hs ↦ meanY_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j hs)
    (meanY_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht)).congr_deriv ?_
  have heq :
      (∑' q : ℕ × ℕ, (q.1 : ℝ) *
        (lam t * ((q.2 : ℝ) - (q.2 : ℝ)) + mu t * (((q.2 + 1 : ℕ) : ℝ) - (q.2 : ℝ))) *
          stateProb P X Y t q.1 q.2) =
      ∑' q : ℕ × ℕ, mu t * ((q.1 : ℝ) * stateProb P X Y t q.1 q.2) :=
    tsum_congr fun q ↦ by push_cast; ring
  rw [heq, tsum_mul_left, ← meanX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht]

/-- **Eq. `\label{mY}`**: `m_Y(t; j) = j (φ_Y(t) - η(t) + 1)` for all `t ≥ 0`. -/
theorem meanY_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t = (j : ℝ) * (phiYFun lam mu t - etaFun lam mu t + 1) := by
  let g : ℝ → ℝ := fun s ↦ meanY P Y s - (j : ℝ) * (phiYFun lam mu s - etaFun lam mu s + 1)
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
    have h1 := hasDerivWithinAt_meanY P X Y hlam hmu hlam_nn hmu_nn j hs
    have h2 :=
      ((hasDerivWithinAt_phiYFun hlam hmu hs).sub (hasDerivWithinAt_etaFun hlam hmu hs)).add
        (hasDerivWithinAt_const s (Set.Ici 0) 1)
    refine (h1.sub (h2.const_mul (j : ℝ))).congr_deriv ?_
    rw [meanX_eq P X Y hlam hmu hlam_nn hmu_nn j hs]
    ring
  have hg0 : g t = g 0 := eq_on_Ici_of_hasDerivWithinAt_zero hg_deriv ht
  have hz : g 0 = 0 := by
    have hmY0 : meanY P Y 0 = 0 := by
      rw [meanY_def]
      have hcongr : (fun ω ↦ (Y 0 ω : ℝ)) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
        (IsTwoDimBirthDeathProcess.init_Y (P := P) (X := X) (Y := Y)
          (lam := lam) (mu := mu) (j := j)).mono fun ω hω ↦ by simp [hω]
      rw [integral_congr_ae hcongr, integral_zero]
    simp [g, hmY0]
  linarith [hg0, hz]

theorem hasDerivWithinAt_mixedMoment (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (mixedMoment P X Y)
      ((lam t - mu t) * mixedMoment P X Y t + (secondMomentX P X t - meanX P X t) * mu t)
      (Set.Ici 0) t := by
  have hd := hasDerivWithinAt_expectation_poly (P := P) (X := X) (Y := Y)
    hlam hmu hlam_nn hmu_nn j
    (fun p ↦ (p.1 : ℝ) * (p.2 : ℝ)) 2 1 zero_le_one (fun p ↦ by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), one_mul, sq]
      exact mul_le_mul (by exact_mod_cast (by omega : p.1 ≤ p.1 + p.2 + 1))
        (by exact_mod_cast (by omega : p.2 ≤ p.1 + p.2 + 1)) (Nat.cast_nonneg _) (by positivity))
    ht
  refine (hd.congr (fun s hs ↦ mixedMoment_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j hs)
    (mixedMoment_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht)).congr_deriv ?_
  have hsxy : Summable (fun q : ℕ × ℕ ↦
      (lam t - mu t) * ((q.1 : ℝ) * (q.2 : ℝ) * stateProb P X Y t q.1 q.2)) :=
    (summable_pow_stateProb hlam hmu hlam_nn hmu_nn j ht (fun q ↦ (q.1 : ℝ) * (q.2 : ℝ)) 2
      fun q ↦ by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), sq]
        exact mul_le_mul (by exact_mod_cast Nat.le_add_right q.1 q.2)
          (by exact_mod_cast Nat.le_add_left q.2 q.1)
          (Nat.cast_nonneg _) (by positivity)).mul_left _
  have hs2x : Summable (fun q : ℕ × ℕ ↦
      mu t * ((q.1 : ℝ) ^ 2 * stateProb P X Y t q.1 q.2)) :=
    (summable_pow_stateProb hlam hmu hlam_nn hmu_nn j ht (fun q ↦ (q.1 : ℝ) ^ 2) 2 fun q ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.le_add_right q.1 q.2) 2).mul_left _
  have hs1x : Summable (fun q : ℕ × ℕ ↦
      mu t * ((q.1 : ℝ) * stateProb P X Y t q.1 q.2)) :=
    (summable_pow_stateProb hlam hmu hlam_nn hmu_nn j ht (fun q ↦ (q.1 : ℝ)) 1 fun q ↦ by
      rw [Nat.abs_cast, pow_one]; exact_mod_cast Nat.le_add_right q.1 q.2).mul_left _
  have heq :
      (∑' q : ℕ × ℕ, (q.1 : ℝ) *
        (lam t * (((q.1 + 1 : ℕ) : ℝ) * (q.2 : ℝ) - (q.1 : ℝ) * (q.2 : ℝ)) +
          mu t * (((q.1 - 1 : ℕ) : ℝ) * ((q.2 + 1 : ℕ) : ℝ) - (q.1 : ℝ) * (q.2 : ℝ))) *
          stateProb P X Y t q.1 q.2) =
      ∑' q : ℕ × ℕ,
        ((lam t - mu t) * ((q.1 : ℝ) * (q.2 : ℝ) * stateProb P X Y t q.1 q.2) +
          (mu t * ((q.1 : ℝ) ^ 2 * stateProb P X Y t q.1 q.2) -
            mu t * ((q.1 : ℝ) * stateProb P X Y t q.1 q.2))) := by
    refine tsum_congr fun q ↦ ?_
    rcases q.1 with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast; ring
  rw [heq, hsxy.tsum_add (hs2x.sub hs1x), hs2x.tsum_sub hs1x, tsum_mul_left, tsum_mul_left,
    tsum_mul_left, ← mixedMoment_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht,
    ← secondMomentX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht,
    ← meanX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht]
  ring

/-- **Eq. `\label{mXY}`**: `m_{X·Y}(t; j) = m_X(t; j) γ(t)` for all `t ≥ 0`. -/
theorem mixedMoment_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    mixedMoment P X Y t = meanX P X t * gammaFun lam mu j t := by
  let g : ℝ → ℝ := fun s ↦ mixedMoment P X Y s / etaFun lam mu s - (j : ℝ) * gammaFun lam mu j s
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
    have h1 := hasDerivWithinAt_mixedMoment P X Y hlam hmu hlam_nn hmu_nn j hs
    have h2 := hasDerivWithinAt_inv_etaFun hlam hmu hs
    have h12 := (h1.mul h2).congr (fun u _ ↦ div_eq_mul_inv _ _) (div_eq_mul_inv _ _)
    have h3 := (hasDerivWithinAt_gammaFun hlam hmu j hs).const_mul (j : ℝ)
    refine (h12.sub h3).congr_deriv ?_
    rw [secondMomentX_eq P X Y hlam hmu hlam_nn hmu_nn j hs,
      meanX_eq P X Y hlam hmu hlam_nn hmu_nn j hs]
    have hne : etaFun lam mu s ≠ 0 := etaFun_ne_zero lam mu s
    field_simp; ring
  have hg0 : g t = g 0 := eq_on_Ici_of_hasDerivWithinAt_zero hg_deriv ht
  have hz : g 0 = 0 := by
    have hm0 : mixedMoment P X Y 0 = 0 := by
      rw [mixedMoment_def]
      have hcongr : (fun ω ↦ (X 0 ω : ℝ) * (Y 0 ω : ℝ)) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
        (IsTwoDimBirthDeathProcess.init_Y (P := P) (X := X) (Y := Y)
          (lam := lam) (mu := mu) (j := j)).mono fun ω hω ↦ by simp [hω]
      rw [integral_congr_ae hcongr, integral_zero]
    simp [g, hm0]
  rw [hz, sub_eq_zero] at hg0
  have hne : etaFun lam mu t ≠ 0 := etaFun_ne_zero lam mu t
  have hmx : mixedMoment P X Y t = (j : ℝ) * etaFun lam mu t * gammaFun lam mu j t := by
    calc mixedMoment P X Y t = (mixedMoment P X Y t / etaFun lam mu t) * etaFun lam mu t :=
          (div_mul_cancel₀ _ hne).symm
      _ = ((j : ℝ) * gammaFun lam mu j t) * etaFun lam mu t := by rw [hg0]
      _ = (j : ℝ) * etaFun lam mu t * gammaFun lam mu j t := by ring
  rw [hmx, meanX_eq P X Y hlam hmu hlam_nn hmu_nn j ht]

theorem hasDerivWithinAt_secondMomentY (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (secondMomentY P Y)
      (mu t * meanX P X t + 2 * mu t * mixedMoment P X Y t) (Set.Ici 0) t := by
  have hd := hasDerivWithinAt_expectation_poly (P := P) (X := X) (Y := Y)
    hlam hmu hlam_nn hmu_nn j
    (fun p ↦ (p.2 : ℝ) ^ 2) 2 1 zero_le_one (fun p ↦ by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast (by omega : p.2 ≤ p.1 + p.2 + 1)) 2)
    ht
  refine (hd.congr (fun s hs ↦ secondMomentY_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j hs)
    (secondMomentY_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht)).congr_deriv ?_
  have hs1x : Summable (fun q : ℕ × ℕ ↦ mu t * ((q.1 : ℝ) * stateProb P X Y t q.1 q.2)) :=
    (summable_pow_stateProb hlam hmu hlam_nn hmu_nn j ht (fun q ↦ (q.1 : ℝ)) 1 fun q ↦ by
      rw [Nat.abs_cast, pow_one]; exact_mod_cast Nat.le_add_right q.1 q.2).mul_left _
  have hsxy : Summable (fun q : ℕ × ℕ ↦
      (2 * mu t) * ((q.1 : ℝ) * (q.2 : ℝ) * stateProb P X Y t q.1 q.2)) :=
    (summable_pow_stateProb hlam hmu hlam_nn hmu_nn j ht (fun q ↦ (q.1 : ℝ) * (q.2 : ℝ)) 2
      fun q ↦ by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), sq]
        exact mul_le_mul (by exact_mod_cast Nat.le_add_right q.1 q.2)
          (by exact_mod_cast Nat.le_add_left q.2 q.1)
          (Nat.cast_nonneg _) (by positivity)).mul_left _
  have heq :
      (∑' q : ℕ × ℕ, (q.1 : ℝ) *
        (lam t * ((q.2 : ℝ) ^ 2 - (q.2 : ℝ) ^ 2) +
          mu t * (((q.2 + 1 : ℕ) : ℝ) ^ 2 - (q.2 : ℝ) ^ 2)) * stateProb P X Y t q.1 q.2) =
      ∑' q : ℕ × ℕ,
        (mu t * ((q.1 : ℝ) * stateProb P X Y t q.1 q.2) +
          (2 * mu t) * ((q.1 : ℝ) * (q.2 : ℝ) * stateProb P X Y t q.1 q.2)) :=
    tsum_congr fun q ↦ by push_cast; ring
  rw [heq, hs1x.tsum_add hsxy, tsum_mul_left, tsum_mul_left,
    ← meanX_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht,
    ← mixedMoment_eq_tsum P X Y hlam hmu hlam_nn hmu_nn j ht]

/-- **Eq. `\label{mom2Y}`**: `m_{2,Y}(t; j) = ∫_0^t μ(τ) m_X(τ; j) (1 + 2 γ(τ)) dτ` for `t ≥ 0`. -/
theorem secondMomentY_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    secondMomentY P Y t =
      ∫ τ in (0 : ℝ)..t, mu τ * meanX P X τ * (1 + 2 * gammaFun lam mu j τ) := by
  have hcont_mx : ContinuousOn (fun τ ↦ meanX P X τ) (Set.Ici 0) :=
    (continuousOn_const.mul (continuousOn_etaFun hlam hmu)).congr
      fun τ hτ ↦ meanX_eq P X Y hlam hmu hlam_nn hmu_nn j hτ
  have hcont_int : ContinuousOn
      (fun τ ↦ mu τ * meanX P X τ * (1 + 2 * gammaFun lam mu j τ)) (Set.Ici 0) :=
    (hmu.mul hcont_mx).mul
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_gammaFun hlam hmu j)))
  let g : ℝ → ℝ := fun s ↦
    secondMomentY P Y s - ∫ τ in (0 : ℝ)..s, mu τ * meanX P X τ * (1 + 2 * gammaFun lam mu j τ)
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
    have h1 := hasDerivWithinAt_secondMomentY P X Y hlam hmu hlam_nn hmu_nn j hs
    have h2 := hasDerivWithinAt_integral_Ici hcont_int hs
    refine (h1.sub h2).congr_deriv ?_
    rw [mixedMoment_eq P X Y hlam hmu hlam_nn hmu_nn j hs]
    ring
  have hg0 : g t = g 0 := eq_on_Ici_of_hasDerivWithinAt_zero hg_deriv ht
  have hz : g 0 = 0 := by
    have hm2y0 : secondMomentY P Y 0 = 0 := by
      rw [secondMomentY_def]
      have hcongr : (fun ω ↦ (Y 0 ω : ℝ) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
        (IsTwoDimBirthDeathProcess.init_Y (P := P) (X := X) (Y := Y)
          (lam := lam) (mu := mu) (j := j)).mono fun ω hω ↦ by simp [hω]
      rw [integral_congr_ae hcongr, integral_zero]
    simp [g, hm2y0]
  linarith [hg0, hz]

theorem varY_eq_secondMoment_sub (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    varY P Y t = secondMomentY P Y t - meanY P Y t ^ 2 := by
  rw [varY_def, ProbabilityTheory.variance_eq_sub
    (memLp_inactives P X Y hlam hmu hlam_nn hmu_nn j 2 ht), secondMomentY_def, meanY_def]
  rfl

theorem covXY_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    covXY P X Y t = mixedMoment P X Y t - meanX P X t * meanY P Y t := by
  rw [covXY_def, ProbabilityTheory.covariance_eq_sub
    (memLp_spreaders P X Y hlam hmu hlam_nn hmu_nn j 2 ht)
    (memLp_inactives P X Y hlam hmu hlam_nn hmu_nn j 2 ht),
    mixedMoment_def, meanX_def, meanY_def]
  rfl

theorem fanoX_eq (P : Measure Ω) (X : ℝ → Ω → ℕ) (t : ℝ) :
    fanoX P X t = varX P X t / meanX P X t := by
  rw [fanoX_def, ProbabilityTheory.fanoFactor_def, ← varX_def, ← meanX_def]

theorem fanoY_eq (P : Measure Ω) (Y : ℝ → Ω → ℕ) (t : ℝ) :
    fanoY P Y t = varY P Y t / meanY P Y t := by
  rw [fanoY_def, ProbabilityTheory.fanoFactor_def, ← varY_def, ← meanY_def]

theorem cvX_eq (P : Measure Ω) (X : ℝ → Ω → ℕ) (t : ℝ) :
    cvX P X t = Real.sqrt (varX P X t) / meanX P X t := by
  rw [cvX_def]

theorem cvY_eq (P : Measure Ω) (Y : ℝ → Ω → ℕ) (t : ℝ) :
    cvY P Y t = Real.sqrt (varY P Y t) / meanY P Y t := by
  rw [cvY_def]

/-- **Definition 4.1 (`\label{coeffr}`, `\label{corr-index}`)**:
`r(t; j) = γ(t) / m_Y(t; j)` whenever `1 ≤ j` (valid even when `m_Y(t; j) = 0`). -/
theorem corrIndex_eq_gammaFun_div (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    corrIndex P X Y t = gammaFun lam mu j t / meanY P Y t := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmx0 : meanX P X t ≠ 0 := by
    rw [meanX_eq P X Y hlam hmu hlam_nn hmu_nn j ht]
    exact mul_ne_zero hj0 (etaFun_ne_zero lam mu t)
  rw [corrIndex_def, mixedMoment_eq P X Y hlam hmu hlam_nn hmu_nn j ht,
    mul_div_mul_left _ _ hmx0]

theorem corrIndex_lt_one_iff_covXY_neg (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t)
    (hmX : 0 < meanX P X t) (hmY : 0 < meanY P Y t) :
    corrIndex P X Y t < 1 ↔ covXY P X Y t < 0 := by
  rw [corrIndex_def, covXY_eq P X Y hlam hmu hlam_nn hmu_nn j ht,
    div_lt_one (mul_pos hmX hmY), sub_lt_zero]

theorem corrIndex_eq_one_iff_covXY_zero (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t)
    (hmX : 0 < meanX P X t) (hmY : 0 < meanY P Y t) :
    corrIndex P X Y t = 1 ↔ covXY P X Y t = 0 := by
  rw [corrIndex_def, covXY_eq P X Y hlam hmu hlam_nn hmu_nn j ht,
    div_eq_one_iff_eq (mul_pos hmX hmY).ne', sub_eq_zero]

theorem one_lt_corrIndex_iff_covXY_pos (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t)
    (hmX : 0 < meanX P X t) (hmY : 0 < meanY P Y t) :
    1 < corrIndex P X Y t ↔ 0 < covXY P X Y t := by
  rw [corrIndex_def, covXY_eq P X Y hlam hmu hlam_nn hmu_nn j ht,
    one_lt_div (mul_pos hmX hmY), sub_pos]

theorem corrIndex_lt_one_iff_corrXY_neg (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t)
    (hmX : 0 < meanX P X t) (hmY : 0 < meanY P Y t)
    (hvX : 0 < varX P X t) (hvY : 0 < varY P Y t) :
    corrIndex P X Y t < 1 ↔ corrXY P X Y t < 0 := by
  rw [corrIndex_lt_one_iff_covXY_neg P X Y hlam hmu hlam_nn hmu_nn j ht hmX hmY,
    corrXY_def, ProbabilityTheory.pearsonCorr_def,
    ← covXY_def, ← varX_def, ← varY_def, div_neg_iff]
  have hden : 0 < Real.sqrt (varX P X t) * Real.sqrt (varY P Y t) :=
    mul_pos (Real.sqrt_pos.mpr hvX) (Real.sqrt_pos.mpr hvY)
  exact ⟨fun h ↦ Or.inr ⟨h, hden⟩,
    fun h ↦ h.elim (fun h1 ↦ (hden.not_gt h1.2).elim) (fun h2 ↦ h2.1)⟩

theorem corrIndex_eq_one_iff_corrXY_zero (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t)
    (hmX : 0 < meanX P X t) (hmY : 0 < meanY P Y t)
    (hvX : 0 < varX P X t) (hvY : 0 < varY P Y t) :
    corrIndex P X Y t = 1 ↔ corrXY P X Y t = 0 := by
  rw [corrIndex_eq_one_iff_covXY_zero P X Y hlam hmu hlam_nn hmu_nn j ht hmX hmY,
    corrXY_def, ProbabilityTheory.pearsonCorr_def,
    ← covXY_def, ← varX_def, ← varY_def, div_eq_zero_iff]
  have hden : Real.sqrt (varX P X t) * Real.sqrt (varY P Y t) ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr hvX) (Real.sqrt_pos.mpr hvY)).ne'
  exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right hden⟩

theorem one_lt_corrIndex_iff_corrXY_pos (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t)
    (hmX : 0 < meanX P X t) (hmY : 0 < meanY P Y t)
    (hvX : 0 < varX P X t) (hvY : 0 < varY P Y t) :
    1 < corrIndex P X Y t ↔ 0 < corrXY P X Y t := by
  rw [one_lt_corrIndex_iff_covXY_pos P X Y hlam hmu hlam_nn hmu_nn j ht hmX hmY,
    corrXY_def, ProbabilityTheory.pearsonCorr_def,
    ← covXY_def, ← varX_def, ← varY_def, div_pos_iff]
  have hden : 0 < Real.sqrt (varX P X t) * Real.sqrt (varY P Y t) :=
    mul_pos (Real.sqrt_pos.mpr hvX) (Real.sqrt_pos.mpr hvY)
  exact ⟨fun h ↦ Or.inl ⟨h, hden⟩,
    fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ (hden.not_gt h2.2).elim)⟩

end MomentsAndCovariance

end Papers.arxiv_2405_06123
