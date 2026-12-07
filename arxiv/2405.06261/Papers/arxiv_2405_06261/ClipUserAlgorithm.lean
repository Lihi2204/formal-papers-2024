module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, "On
   Improving the Composition Privacy Loss in Differential Privacy for Fixed Estimation Error",
   arXiv:2405.06261 (v4), https://arxiv.org/abs/2405.06261. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06261.WorstCaseError
public import Papers.arxiv_2405_06261.SpecialClipping

import Mathlib.Tactic

/-!
# Error Metric, `Clip-User` Algorithm, and Post-Clipping (`arXiv:2405.06261v4`, §5)

This module formalizes Section 5 (`alg-clip.tex`) of V. Arvind Rameshwar and Anshoo Tandon,
*On Improving the Composition Privacy Loss in Differential Privacy for Fixed Estimation Error*
(`arXiv:2405.06261v4`):

- **Laplace `ℓ₁` expectations and worst-case error metric (`eq:eg`, `eq:alg1`)**:
  `integral_abs_sub_laplaceMeasure`, `integral_l1Norm_sub_measurePi_laplaceMeasure`,
  `integral_l1Norm_sub_laplacePiMeasure`, `integral_l1Norm_sub_gridClipMechanism`,
  `integral_l1Norm_sub_gridBaselineMechanism`, `gridClippedTotalError`, `maxClippedTotalError`,
  `gridBaselineError`, `maxBaselineError`, `gridClippedTotalError_eq_eg`,
  `baselineGridError_eq_sum_noise`, `gridBaselineError_eq_eg`, `eq_alg1_of_gt`, and the Case-1
  disproof `disproof_eq_alg1_literal`.
- **Terminating `Clip-User` (`alg:multi-hat`)**: `suppressUser`, `topActiveUsers`,
  `candidateGrids`, `postSuppressError`, `clipUserStep`, `clipUserLoop`, `clipUserCounts`,
  `clipUserK`, and invariant preservation (`clipUserCounts_le`,
  `clipUserCounts_totalSamples_pos`, `clipUserCounts_error_le`, `clipUserK_le_maxUserGrids`).
- **Privacy-utility guarantee (`prop:alg`) & strict-gap witnesses**: `clipPostMechanism`,
  `clipGridMechanism_eq_of_zero`, `isUserDP_clipPostMechanism`, `prop_alg_of_le`, `prop_alg`,
  `strict_privacy_gain_witness`, and `strict_error_witness`.
- **Post-clipping via pseudo-user creation (`eq:tkde1`)**: `activeMinContrib`,
  `pseudoUserGridCounts`, `pseudoUserGridError`, `postPseudoMinGridError`, `postPseudoMaxError`,
  `postPseudoMinGridError_le_post`, `postPseudoMaxError_le`, `strict_postPseudo_witness`, and
  `nonvacuity_clipUserAlgorithm`.
-/

namespace Papers.arxiv_2405_06261

open MeasureTheory InformationTheory

public section

/-! ## Laplace `ℓ₁` expectations (`eq:eg`) -/

/-- First central absolute moment of the scalar Laplace law with scale `b > 0`. -/
theorem integral_abs_sub_laplaceMeasure {b : ℝ} (hb : 0 < b) (μ : ℝ) :
    ∫ x : ℝ, |x - μ| ∂TauCeti.Probability.laplaceMeasure μ b = b := by
  simpa using TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb μ 1

private lemma integral_l1Norm_sub_measurePi {d : ℕ} (Q : Fin d → Measure ℝ)
    [∀ i : Fin d, IsProbabilityMeasure (Q i)] (μ : Fin d → ℝ)
    (hint : ∀ i : Fin d, Integrable (fun y : ℝ ↦ |y - μ i|) (Q i)) :
    ∫ x : Fin d → ℝ, l1Norm (x - μ) ∂Measure.pi Q =
      ∑ i : Fin d, ∫ y : ℝ, |y - μ i| ∂Q i := by
  have hint_pi : ∀ i : Fin d, Integrable (fun x : Fin d → ℝ ↦ |x i - μ i|) (Measure.pi Q) :=
    fun i ↦ (measurePreserving_eval Q i).integrable_comp_of_integrable (hint i)
  have hnorm : (fun x : Fin d → ℝ ↦ l1Norm (x - μ)) = fun x ↦ ∑ i : Fin d, |x i - μ i| := by
    ext x; rw [l1Norm_def]; rfl
  rw [hnorm, integral_finsetSum Finset.univ fun i _ ↦ hint_pi i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  symm
  rw [← (measurePreserving_eval Q i).map_eq]
  exact integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)

/-- Expected `ℓ₁`-deviation under a heterogeneous-scale product of Laplace laws (`0 < b i`). -/
theorem integral_l1Norm_sub_measurePi_laplaceMeasure {d : ℕ} (μ b : Fin d → ℝ)
    (hb : ∀ i : Fin d, 0 < b i) :
    ∫ x : Fin d → ℝ, l1Norm (x - μ)
      ∂Measure.pi (fun i ↦ TauCeti.Probability.laplaceMeasure (μ i) (b i)) =
      ∑ i : Fin d, b i := by
  let Q : Fin d → Measure ℝ := fun i ↦ TauCeti.Probability.laplaceMeasure (μ i) (b i)
  have _ : ∀ i : Fin d, IsProbabilityMeasure (Q i) := fun i ↦
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (hb i) (μ i)
  have hint : ∀ i : Fin d, Integrable (fun y : ℝ ↦ |y - μ i|) (Q i) := fun i ↦ by
    simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b i) (μ i) 1
  rw [integral_l1Norm_sub_measurePi Q μ hint]
  exact Finset.sum_congr rfl fun i _ ↦ integral_abs_sub_laplaceMeasure (hb i) (μ i)

/-- Expected `ℓ₁`-deviation under `laplacePiMeasure μ b` for uniform scale `b > 0`. -/
theorem integral_l1Norm_sub_laplacePiMeasure {d : ℕ} (μ : Fin d → ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ x : Fin d → ℝ, l1Norm (x - μ) ∂laplacePiMeasure μ b = (d : ℝ) * b := by
  rw [laplacePiMeasure_def,
    integral_l1Norm_sub_measurePi_laplaceMeasure μ (fun _ ↦ b) (fun _ ↦ hb),
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma integrable_abs_sub_gridLaplaceScalar {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ : GridDataset m U → ℝ) {Δ ε : ℝ} (hΔ : 0 ≤ Δ) (D : GridDataset m U) :
    Integrable (fun y : ℝ ↦ |y - θ D|) (gridLaplaceScalar θ Δ (ε / 2) D) := by
  by_cases h0 : Δ = 0
  · subst h0; rw [gridLaplaceScalar_zero]
    exact integrable_dirac eNorm_lt_top
  · have hpos : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm h0)
    rw [gridLaplaceScalar_of_pos θ hpos]
    simpa using
      TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := Δ / (ε / 2)) (θ D) 1

private lemma integral_abs_sub_gridLaplaceScalar {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ : GridDataset m U → ℝ) {Δ ε : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 < ε) (D : GridDataset m U) :
    ∫ y : ℝ, |y - θ D| ∂gridLaplaceScalar θ Δ (ε / 2) D = 2 * Δ / ε := by
  by_cases h0 : Δ = 0
  · subst h0; rw [gridLaplaceScalar_zero, integral_dirac]; simp
  · have hpos : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm h0)
    rw [gridLaplaceScalar_of_pos θ hpos,
      integral_abs_sub_laplaceMeasure (div_pos hpos (half_pos hε))]
    ring

private lemma integral_l1Norm_sub_twoLaplace {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ₁ θ₂ : GridDataset m U → ℝ) {Δ₁ Δ₂ ε : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂) (hε : 0 < ε)
    (D : GridDataset m U) :
    ∫ x : Fin 2 → ℝ, l1Norm (x - ![θ₁ D, θ₂ D])
      ∂Measure.pi ![gridLaplaceScalar θ₁ Δ₁ (ε / 2) D,
        gridLaplaceScalar θ₂ Δ₂ (ε / 2) D] = 2 * Δ₁ / ε + 2 * Δ₂ / ε := by
  let Q : Fin 2 → Measure ℝ :=
    ![gridLaplaceScalar θ₁ Δ₁ (ε / 2) D, gridLaplaceScalar θ₂ Δ₂ (ε / 2) D]
  have _ : ∀ i : Fin 2, IsProbabilityMeasure (Q i) := fun i ↦ by
    fin_cases i
    · exact isProbabilityMeasure_gridLaplaceScalar θ₁ hΔ₁ (half_pos hε) D
    · exact isProbabilityMeasure_gridLaplaceScalar θ₂ hΔ₂ (half_pos hε) D
  have hint : ∀ i : Fin 2, Integrable (fun y : ℝ ↦ |y - ![θ₁ D, θ₂ D] i|) (Q i) := fun i ↦ by
    fin_cases i
    · exact integrable_abs_sub_gridLaplaceScalar θ₁ hΔ₁ D
    · exact integrable_abs_sub_gridLaplaceScalar θ₂ hΔ₂ D
  rw [integral_l1Norm_sub_measurePi Q ![θ₁ D, θ₂ D] hint, Fin.sum_univ_two]
  simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [integral_abs_sub_gridLaplaceScalar θ₁ hΔ₁ hε D,
    integral_abs_sub_gridLaplaceScalar θ₂ hΔ₂ hε D]

/-- Expected `ℓ₁`-noise error of the single-grid `Clip` mechanism `gridClipMechanism`
(`eq:eg`, `alg-clip.tex:24`), handling both `Δ = 0` and `0 < Δ`. -/
theorem integral_l1Norm_sub_gridClipMechanism {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) {ε : ℝ} (hε : 0 < ε) (D : GridDataset m U) :
    ∫ x : Fin 2 → ℝ, l1Norm (x - ![singleClippedMean Γ D, singleClippedVar Γ D])
        ∂gridClipMechanism Γ ε D =
      2 * gridScalarSensitivity (singleClippedMean (m := m) (U := U) Γ) / ε +
        2 * gridScalarSensitivity (singleClippedVar (m := m) (U := U) Γ) / ε := by
  rw [gridClipMechanism_def]
  exact integral_l1Norm_sub_twoLaplace _ _ (gridScalarSensitivity_nonneg _)
    (gridScalarSensitivity_nonneg _) hε D

/-- Expected `ℓ₁`-noise error of the single-grid `Baseline` mechanism `gridBaselineMechanism`
(`eq:eg`, `alg-clip.tex:24, 39`), handling both `Δ = 0` and `0 < Δ`. -/
theorem integral_l1Norm_sub_gridBaselineMechanism {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    {ε : ℝ} (hε : 0 < ε) (D : GridDataset m U) :
    ∫ x : Fin 2 → ℝ, l1Norm (x - ![singleMean D, singleVar D])
        ∂gridBaselineMechanism ε D =
      2 * gridScalarSensitivity (singleMean (m := m) (U := U)) / ε +
        2 * gridScalarSensitivity (singleVar (m := m) (U := U)) / ε := by
  rw [gridBaselineMechanism_def]
  exact integral_l1Norm_sub_twoLaplace _ _ (gridScalarSensitivity_nonneg _)
    (gridScalarSensitivity_nonneg _) hε D

/-! ## Worst-case error metric and `eq:alg1` (`alg-clip.tex:21-42`) -/

/-- Worst-case total estimation error on a single grid under clipping counts `Γ` (`eq:eg`,
`eq:egl`): sum of worst-case mean and variance clipping biases plus expected `ℓ₁` Laplace
noise under `ε / 2` per statistic. -/
noncomputable def gridClippedTotalError {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (Γ : Fin L → ℕ) : ℝ :=
  worstMeanClipError m U Γ + worstVarClipError m U Γ +
    2 * gridScalarSensitivity (singleClippedMean (m := m) (U := U) Γ) / ε +
    2 * gridScalarSensitivity (singleClippedVar (m := m) (U := U) Γ) / ε

lemma gridClippedTotalError_def {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (Γ : Fin L → ℕ) :
    gridClippedTotalError m U ε Γ =
      worstMeanClipError m U Γ + worstVarClipError m U Γ +
        2 * gridScalarSensitivity (singleClippedMean (m := m) (U := U) Γ) / ε +
        2 * gridScalarSensitivity (singleClippedVar (m := m) (U := U) Γ) / ε := by
  unfold gridClippedTotalError; rfl

lemma gridClippedTotalError_nonneg {L : ℕ} (m : Fin L → ℕ) (U : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (Γ : Fin L → ℕ) : 0 ≤ gridClippedTotalError m U ε Γ := by
  rw [gridClippedTotalError_def]
  have h1 := worstMeanClipError_nonneg m U Γ
  have h2 := worstVarClipError_nonneg m U Γ
  have h3 := gridScalarSensitivity_nonneg (singleClippedMean (m := m) (U := U) Γ)
  have h4 := gridScalarSensitivity_nonneg (singleClippedVar (m := m) (U := U) Γ)
  positivity

/-- Maximum worst-case estimation error across all grids under clipping array `Γ`
(`E = max_{g ∈ G} E_g`, `alg-clip.tex:30`), equal to `0` when `G = 0`. -/
noncomputable def maxClippedTotalError {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) : ℝ :=
  if h : (Finset.univ : Finset (Fin G)).Nonempty then
    Finset.univ.sup' h (fun g ↦ gridClippedTotalError (m g) U ε (Γ g))
  else 0

lemma maxClippedTotalError_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) :
    maxClippedTotalError m U ε Γ =
      if h : (Finset.univ : Finset (Fin G)).Nonempty then
        Finset.univ.sup' h (fun g ↦ gridClippedTotalError (m g) U ε (Γ g))
      else 0 := by
  unfold maxClippedTotalError; rfl

lemma gridClippedTotalError_le_maxClippedTotalError {G L : ℕ} (m : Fin G → Fin L → ℕ)
    (U ε : ℝ) (Γ : Fin G → Fin L → ℕ) (g : Fin G) :
    gridClippedTotalError (m g) U ε (Γ g) ≤ maxClippedTotalError m U ε Γ := by
  have hne : (Finset.univ : Finset (Fin G)).Nonempty := ⟨g, Finset.mem_univ g⟩
  rw [maxClippedTotalError_def, dite_eq_left hne]
  exact Finset.le_sup' (fun g' ↦ gridClippedTotalError (m g') U ε (Γ g')) (Finset.mem_univ g)

lemma maxClippedTotalError_le_of_forall {G L : ℕ} {m : Fin G → Fin L → ℕ} {U ε : ℝ}
    {Γ : Fin G → Fin L → ℕ} {E : ℝ} (hG : 0 < G)
    (h : ∀ g : Fin G, gridClippedTotalError (m g) U ε (Γ g) ≤ E) :
    maxClippedTotalError m U ε Γ ≤ E := by
  have hne : (Finset.univ : Finset (Fin G)).Nonempty := ⟨⟨0, hG⟩, Finset.mem_univ _⟩
  rw [maxClippedTotalError_def, dite_eq_left hne]
  exact Finset.sup'_le hne _ fun g _ ↦ h g

lemma maxClippedTotalError_nonneg {G L : ℕ} (m : Fin G → Fin L → ℕ) (U : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (Γ : Fin G → Fin L → ℕ) : 0 ≤ maxClippedTotalError m U ε Γ := by
  rw [maxClippedTotalError_def]
  split_ifs with hne
  · obtain ⟨g, _⟩ := hne
    exact (gridClippedTotalError_nonneg (m g) U hε (Γ g)).trans
      (Finset.le_sup' (fun g' ↦ gridClippedTotalError (m g') U ε (Γ g')) (Finset.mem_univ g))
  · exact le_rfl

/-- Initial `Baseline` worst-case estimation error `E_g^{(0)}` on grid `g` (`alg-clip.tex:39`).
-/
noncomputable def gridBaselineError {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (g : Fin G) : ℝ :=
  gridClippedTotalError (m g) U ε (m g)

lemma gridBaselineError_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ) (g : Fin G) :
    gridBaselineError m U ε g = gridClippedTotalError (m g) U ε (m g) := by
  unfold gridBaselineError; rfl

lemma gridBaselineError_nonneg {G L : ℕ} (m : Fin G → Fin L → ℕ) (U : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (g : Fin G) : 0 ≤ gridBaselineError m U ε g :=
  gridClippedTotalError_nonneg (m g) U hε (m g)

/-- Initial maximum `Baseline` worst-case error `E = max_g E_g` (`alg-clip.tex:42`). -/
noncomputable def maxBaselineError {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ) : ℝ :=
  maxClippedTotalError m U ε m

lemma maxBaselineError_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ) :
    maxBaselineError m U ε = maxClippedTotalError m U ε m := by
  unfold maxBaselineError; rfl

lemma gridBaselineError_le_maxBaselineError {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (g : Fin G) : gridBaselineError m U ε g ≤ maxBaselineError m U ε := by
  rw [gridBaselineError_def, maxBaselineError_def]
  exact gridClippedTotalError_le_maxClippedTotalError m U ε m g

lemma maxBaselineError_nonneg {G L : ℕ} (m : Fin G → Fin L → ℕ) (U : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) : 0 ≤ maxBaselineError m U ε := by
  rw [maxBaselineError_def]
  exact maxClippedTotalError_nonneg m U hε m

/-- `gridClippedTotalError` matches the `eq:eg` sum of worst-case biases and expected `ℓ₁`
Laplace noise (`alg-clip.tex:24`) for every `D : GridDataset m U`. -/
theorem gridClippedTotalError_eq_eg {L : ℕ} (m : Fin L → ℕ) (U : ℝ) {ε : ℝ} (hε : 0 < ε)
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    gridClippedTotalError m U ε Γ =
      sSup { r : ℝ | ∃ D' : GridDataset m U, r = |singleMean D' - singleClippedMean Γ D'| } +
        sSup { r : ℝ | ∃ D' : GridDataset m U, r = |singleVar D' - singleClippedVar Γ D'| } +
        ∫ x : Fin 2 → ℝ,
          l1Norm (x - ![singleClippedMean Γ D, singleClippedVar Γ D])
            ∂gridClipMechanism Γ ε D := by
  rw [gridClippedTotalError_def, add_assoc, integral_l1Norm_sub_gridClipMechanism Γ hε D,
    worstMeanClipError_def, worstVarClipError_def]
  simp_rw [meanClipError_def, varClipError_def]

private lemma singleClippedMean_self_eq_singleMean {L : ℕ} (m : Fin L → ℕ) (U : ℝ) :
    singleClippedMean (m := m) (U := U) m = singleMean := by
  ext D
  rw [singleClippedMean_def, singleMean_def, singleTotalSamples_def]
  have hnum : (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), if (j : ℕ) < m ℓ then D.samples ℓ j else 0) =
      ∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D.samples ℓ j :=
    Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ite_eq_left j.2
  have hden : (∑ ℓ : Fin L, min (m ℓ) (m ℓ)) = ∑ ℓ : Fin L, m ℓ := by simp
  rw [hnum, hden]

private lemma singleClippedVar_self_eq_singleVar {L : ℕ} (m : Fin L → ℕ) (U : ℝ) :
    singleClippedVar (m := m) (U := U) m = singleVar := by
  ext D
  rw [singleClippedVar_def, singleVar_def, singleTotalSamples_def,
    singleClippedMean_self_eq_singleMean]
  have hnum : (∑ ℓ : Fin L, ∑ j : Fin (m ℓ),
      if (j : ℕ) < m ℓ then (D.samples ℓ j - singleMean D) ^ 2 else 0) =
      ∑ ℓ : Fin L, ∑ j : Fin (m ℓ), (D.samples ℓ j - singleMean D) ^ 2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ite_eq_left j.2
  have hden : (∑ ℓ : Fin L, min (m ℓ) (m ℓ)) = ∑ ℓ : Fin L, m ℓ := by simp
  rw [hnum, hden]

/-- Specialization of `gridClippedTotalError` to unclipped `Baseline` counts equals the sum of
Laplace noise expectations (`alg-clip.tex:39`). -/
theorem baselineGridError_eq_sum_noise {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (g : Fin G) :
    gridBaselineError m U ε g =
      2 * gridScalarSensitivity (singleMean (m := m g) (U := U)) / ε +
        2 * gridScalarSensitivity (singleVar (m := m g) (U := U)) / ε := by
  rw [gridBaselineError_def, gridClippedTotalError_def,
    worstMeanClipError_eq_zero_of_le (fun _ ↦ le_rfl),
    worstVarClipError_eq_zero_of_le (fun _ ↦ le_rfl),
    singleClippedMean_self_eq_singleMean, singleClippedVar_self_eq_singleVar]
  ring

/-- `gridBaselineError` equals the expected `ℓ₁`-deviation of `baselineGridMechanism` (`eq:eg`,
`alg-clip.tex:24, 39`). -/
theorem gridBaselineError_eq_eg {G L : ℕ} (m : Fin G → Fin L → ℕ) (U : ℝ) {ε : ℝ} (hε : 0 < ε)
    (g : Fin G) (D : Dataset m U) :
    gridBaselineError m U ε g =
      ∫ x : Fin 2 → ℝ,
        l1Norm (x - ![gridMean D g, gridVar D g]) ∂baselineGridMechanism ε g D := by
  rw [baselineGridError_eq_sum_noise, baselineGridMechanism_def, gridMean_def, gridVar_def,
    integral_l1Norm_sub_gridBaselineMechanism hε (D.toGrid g)]

/-- **Repaired `eq:alg1` (`alg-clip.tex:40`)**: the paper's explicit formula holds whenever
`0 ≤ U` and `2 * gridMaxContrib m g < gridTotalSamples m g`. -/
theorem eq_alg1_of_gt {G L : ℕ} (m : Fin G → Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U) (ε : ℝ)
    (g : Fin G) (hgt : 2 * gridMaxContrib m g < gridTotalSamples m g) :
    gridBaselineError m U ε g =
      2 * U * (gridMaxContrib m g : ℝ) / (ε * (gridTotalSamples m g : ℝ)) +
        2 * U ^ 2 * (gridMaxContrib m g : ℝ) *
          ((gridTotalSamples m g : ℝ) - (gridMaxContrib m g : ℝ)) /
          (ε * (gridTotalSamples m g : ℝ) ^ 2) := by
  have hm_pos : 0 < singleTotalSamples (m g) := by
    rw [singleTotalSamples_def, ← gridTotalSamples_def]; omega
  rw [baselineGridError_eq_sum_noise, gridScalarSensitivity_singleMean hU hm_pos,
    prop_varsens hU hm_pos, singleMaxContrib_def, singleTotalSamples_def, ← gridMaxContrib_def,
    ← gridTotalSamples_def, ite_eq_left hgt]
  ring

/-- **Case-1 Disproof of literal `eq:alg1` (`alg-clip.tex:40`)**: on `G = 1, L = 2`,
`m 0 = ![1, 3]`, `U = 1`, `ε = 1`, we have `∑ m_{0,ℓ} = 4 ≤ 6 = 2 m_0^\star`, so the true
`gridBaselineError` is `2` (via the even Popoviciu variance sensitivity `1 / 4`), strictly
exceeding the literal `eq:alg1` expression `15 / 8`. -/
theorem disproof_eq_alg1_literal :
    let m : Fin 1 → Fin 2 → ℕ := ![ ![1, 3] ]
    let U : ℝ := 1
    let ε : ℝ := 1
    0 < gridTotalSamples m 0 ∧
      gridTotalSamples m 0 ≤ 2 * gridMaxContrib m 0 ∧
      gridBaselineError m U ε 0 = 2 ∧
      2 * U * (gridMaxContrib m 0 : ℝ) / (ε * (gridTotalSamples m 0 : ℝ)) +
        2 * U ^ 2 * (gridMaxContrib m 0 : ℝ) *
          ((gridTotalSamples m 0 : ℝ) - (gridMaxContrib m 0 : ℝ)) /
          (ε * (gridTotalSamples m 0 : ℝ) ^ 2) = 15 / 8 ∧
      2 * U * (gridMaxContrib m 0 : ℝ) / (ε * (gridTotalSamples m 0 : ℝ)) +
        2 * U ^ 2 * (gridMaxContrib m 0 : ℝ) *
          ((gridTotalSamples m 0 : ℝ) - (gridMaxContrib m 0 : ℝ)) /
          (ε * (gridTotalSamples m 0 : ℝ) ^ 2) < gridBaselineError m U ε 0 := by
  intro m U ε
  have htot : gridTotalSamples m 0 = 4 := by rw [gridTotalSamples_def]; decide
  have hmax : gridMaxContrib m 0 = 3 := by rw [gridMaxContrib_def]; decide
  have htot_s : singleTotalSamples (m 0) = 4 := by
    rw [singleTotalSamples_def, ← gridTotalSamples_def, htot]
  have hmax_s : singleMaxContrib (m 0) = 3 := by
    rw [singleMaxContrib_def, ← gridMaxContrib_def, hmax]
  have herr : gridBaselineError m U ε 0 = 2 := by
    rw [baselineGridError_eq_sum_noise, gridScalarSensitivity_singleMean zero_le_one (by omega),
      prop_varsens zero_le_one (by omega), htot_s, hmax_s]
    norm_num [U, ε]
  have hlit : 2 * U * (gridMaxContrib m 0 : ℝ) / (ε * (gridTotalSamples m 0 : ℝ)) +
      2 * U ^ 2 * (gridMaxContrib m 0 : ℝ) *
        ((gridTotalSamples m 0 : ℝ) - (gridMaxContrib m 0 : ℝ)) /
        (ε * (gridTotalSamples m 0 : ℝ) ^ 2) = 15 / 8 := by
    rw [htot, hmax]
    norm_num [U, ε]
  refine ⟨by omega, by omega, herr, hlit, by linarith⟩

/-! ## Terminating `Clip-User` (`alg:multi-hat`, `alg-clip.tex:92-141`) -/

/-- Suppress all contributions of user `ℓ` in grid `g` (`Γ_{g,ℓ} ← 0`). -/
def suppressUser {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g : Fin G) (ℓ : Fin L) :
    Fin G → Fin L → ℕ :=
  fun g' ℓ' ↦ if g' = g ∧ ℓ' = ℓ then 0 else Γ g' ℓ'

lemma suppressUser_def {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g : Fin G) (ℓ : Fin L) :
    suppressUser Γ g ℓ = fun g' ℓ' ↦ if g' = g ∧ ℓ' = ℓ then 0 else Γ g' ℓ' := by
  unfold suppressUser; rfl

@[simp]
lemma suppressUser_apply {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g g' : Fin G) (ℓ ℓ' : Fin L) :
    suppressUser Γ g ℓ g' ℓ' = if g' = g ∧ ℓ' = ℓ then 0 else Γ g' ℓ' := by
  rw [suppressUser_def]

lemma suppressUser_self {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g : Fin G) (ℓ : Fin L) :
    suppressUser Γ g ℓ g ℓ = 0 := by
  simp

lemma suppressUser_ne_grid {G L : ℕ} (Γ : Fin G → Fin L → ℕ) {g g' : Fin G} (hg : g' ≠ g)
    (ℓ : Fin L) : suppressUser Γ g ℓ g' = Γ g' := by
  ext ℓ'; simp [hg]

lemma suppressUser_ne_user {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g g' : Fin G) {ℓ ℓ' : Fin L}
    (hℓ : ℓ' ≠ ℓ) : suppressUser Γ g ℓ g' ℓ' = Γ g' ℓ' := by
  simp [hℓ]

lemma suppressUser_le {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g g' : Fin G) (ℓ ℓ' : Fin L) :
    suppressUser Γ g ℓ g' ℓ' ≤ Γ g' ℓ' := by
  rw [suppressUser_apply]; split_ifs <;> omega

/-- Users occupying the maximum number of active grids under `Γ` (`L^{(t)}`,
`alg-clip.tex:49`). -/
def topActiveUsers {G L : ℕ} (Γ : Fin G → Fin L → ℕ) : Finset (Fin L) :=
  Finset.univ.filter (fun ℓ ↦ (activeGrids Γ ℓ).card = maxUserGrids Γ)

lemma topActiveUsers_def {G L : ℕ} (Γ : Fin G → Fin L → ℕ) :
    topActiveUsers Γ = Finset.univ.filter (fun ℓ ↦ (activeGrids Γ ℓ).card = maxUserGrids Γ) := by
  unfold topActiveUsers; rfl

lemma mem_topActiveUsers_iff {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (ℓ : Fin L) :
    ℓ ∈ topActiveUsers Γ ↔ (activeGrids Γ ℓ).card = maxUserGrids Γ := by
  simp [topActiveUsers_def]

lemma topActiveUsers_nonempty_of_pos {G L : ℕ} {Γ : Fin G → Fin L → ℕ}
    (hmax : 0 < maxUserGrids Γ) : (topActiveUsers Γ).Nonempty := by
  have hL : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    subst hL0
    rw [maxUserGrids_def] at hmax
    simp at hmax
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  obtain ⟨ℓ, _, hEq⟩ := Finset.exists_mem_eq_sup' hne (fun ℓ' ↦ (activeGrids Γ ℓ').card)
  refine ⟨ℓ, (mem_topActiveUsers_iff Γ ℓ).mpr ?_⟩
  rw [maxUserGrids_def, ← hEq]
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le hne _ fun ℓ' hi ↦
      Finset.le_sup (f := fun j ↦ (activeGrids Γ j).card) hi
  · exact Finset.sup_le fun ℓ' hi ↦ Finset.le_sup' (fun j ↦ (activeGrids Γ j).card) hi

/-- Active grids of user `ℓ` under `Γ` that retain at least one other active user
(`1 < (activeUsers Γ g).card`), preventing empty `0/0` grids upon suppression. -/
def candidateGrids {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (ℓ : Fin L) : Finset (Fin G) :=
  (activeGrids Γ ℓ).filter (fun g ↦ 1 < (activeUsers Γ g).card)

lemma candidateGrids_def {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (ℓ : Fin L) :
    candidateGrids Γ ℓ = (activeGrids Γ ℓ).filter (fun g ↦ 1 < (activeUsers Γ g).card) := by
  unfold candidateGrids; rfl

lemma mem_candidateGrids_iff {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (ℓ : Fin L) (g : Fin G) :
    g ∈ candidateGrids Γ ℓ ↔ 0 < Γ g ℓ ∧ 1 < (activeUsers Γ g).card := by
  rw [candidateGrids_def, Finset.mem_filter, mem_activeGrids_iff]

/-- Worst-case grid error `E_g(ℓ)` obtained after suppressing user `ℓ` in grid `g` (`eq:egl`,
`alg-clip.tex:61`). -/
noncomputable def postSuppressError {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) (g : Fin G) (ℓ : Fin L) : ℝ :=
  gridClippedTotalError (m g) U ε (suppressUser Γ g ℓ g)

lemma postSuppressError_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) (g : Fin G) (ℓ : Fin L) :
    postSuppressError m U ε Γ g ℓ =
      gridClippedTotalError (m g) U ε (suppressUser Γ g ℓ g) := by
  unfold postSuppressError; rfl

private lemma activeUsers_suppressUser_self {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g : Fin G)
    (ℓ : Fin L) : activeUsers (suppressUser Γ g ℓ) g = (activeUsers Γ g).erase ℓ := by
  ext ℓ'
  rw [mem_activeUsers_iff, Finset.mem_erase, mem_activeUsers_iff, suppressUser_apply]
  by_cases h : ℓ' = ℓ
  · subst h; simp
  · simp [h]

private lemma activeUsers_suppressUser_ne {G L : ℕ} (Γ : Fin G → Fin L → ℕ) {g g' : Fin G}
    (hg : g' ≠ g) (ℓ : Fin L) : activeUsers (suppressUser Γ g ℓ) g' = activeUsers Γ g' := by
  ext ℓ'
  rw [mem_activeUsers_iff, mem_activeUsers_iff, suppressUser_ne_grid Γ hg ℓ]

private lemma sum_activeUsers_suppressUser_lt {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g : Fin G)
    (ℓ : Fin L) (hpos : 0 < Γ g ℓ) :
    ∑ g' : Fin G, (activeUsers (suppressUser Γ g ℓ) g').card <
      ∑ g' : Fin G, (activeUsers Γ g').card := by
  refine Finset.sum_lt_sum (fun g' _ ↦ ?_) ⟨g, Finset.mem_univ g, ?_⟩
  · by_cases hg : g' = g
    · subst hg; rw [activeUsers_suppressUser_self]; exact Finset.card_erase_le
    · rw [activeUsers_suppressUser_ne Γ hg ℓ]
  · rw [activeUsers_suppressUser_self]
    exact Finset.card_erase_lt_of_mem ((mem_activeUsers_iff Γ g ℓ).mpr hpos)

private lemma mins_nonempty {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) (ℓ : Fin L) {cand : Finset (Fin G)} (hcand : cand.Nonempty) :
    (cand.filter (fun g ↦ postSuppressError m U ε Γ g ℓ =
      cand.inf' hcand (fun g' ↦ postSuppressError m U ε Γ g' ℓ))).Nonempty := by
  obtain ⟨g, hg, hEq⟩ :=
    Finset.exists_mem_eq_inf' hcand (fun g' ↦ postSuppressError m U ε Γ g' ℓ)
  exact ⟨g, Finset.mem_filter.mpr ⟨hg, hEq.symm⟩⟩

private noncomputable def clipUserStepAt {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ)
    (Γ : Fin G → Fin L → ℕ) (ℓ : Fin L) : Option (Fin G → Fin L → ℕ) :=
  let cand : Finset (Fin G) := candidateGrids Γ ℓ
  if hcand : cand.Nonempty then
    let minErr : ℝ := cand.inf' hcand (fun g ↦ postSuppressError m U ε Γ g ℓ)
    let mins : Finset (Fin G) :=
      cand.filter (fun g ↦ postSuppressError m U ε Γ g ℓ = minErr)
    let gStar : Fin G := mins.min' (mins_nonempty m U ε Γ ℓ hcand)
    if minErr ≤ E then some (suppressUser Γ gStar ℓ) else none
  else none

/-- Single suppression step of `Clip-User` (`alg:multi-hat`, `alg-clip.tex:100-124`): selects
the lowest-index user `ℓ` in `topActiveUsers Γ`, finds the lowest-index candidate grid `gStar`
minimizing `postSuppressError`, and suppresses `ℓ` in `gStar` iff the resulting error is at most
`E`. -/
noncomputable def clipUserStep {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ)
    (Γ : Fin G → Fin L → ℕ) : Option (Fin G → Fin L → ℕ) :=
  if hmax : 0 < maxUserGrids Γ then
    clipUserStepAt m U ε E Γ ((topActiveUsers Γ).min' (topActiveUsers_nonempty_of_pos hmax))
  else none

lemma clipUserStep_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ)
    (Γ : Fin G → Fin L → ℕ) :
    clipUserStep m U ε E Γ =
      if hmax : 0 < maxUserGrids Γ then
        let ℓ : Fin L := (topActiveUsers Γ).min' (topActiveUsers_nonempty_of_pos hmax)
        let cand : Finset (Fin G) := candidateGrids Γ ℓ
        if hcand : cand.Nonempty then
          let minErr : ℝ := cand.inf' hcand (fun g ↦ postSuppressError m U ε Γ g ℓ)
          let mins : Finset (Fin G) :=
            cand.filter (fun g ↦ postSuppressError m U ε Γ g ℓ = minErr)
          have hmins : mins.Nonempty := by
            obtain ⟨g, hg, hEq⟩ :=
              Finset.exists_mem_eq_inf' hcand (fun g ↦ postSuppressError m U ε Γ g ℓ)
            exact ⟨g, Finset.mem_filter.mpr ⟨hg, hEq.symm⟩⟩
          let gStar : Fin G := mins.min' hmins
          if minErr ≤ E then some (suppressUser Γ gStar ℓ) else none
        else none
      else none := by
  unfold clipUserStep clipUserStepAt; rfl

private lemma clipUserStep_eq_clipUserStepAt {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ)
    (Γ : Fin G → Fin L → ℕ) (hmax : 0 < maxUserGrids Γ) :
    clipUserStep m U ε E Γ =
      clipUserStepAt m U ε E Γ ((topActiveUsers Γ).min' (topActiveUsers_nonempty_of_pos hmax)) := by
  unfold clipUserStep; exact dite_eq_left hmax

private lemma clipUserStep_some_spec {G L : ℕ} {m : Fin G → Fin L → ℕ} {U ε E : ℝ}
    {Γ Γ' : Fin G → Fin L → ℕ} (h : clipUserStep m U ε E Γ = some Γ') :
    ∃ (ℓ : Fin L) (gStar : Fin G),
      gStar ∈ candidateGrids Γ ℓ ∧
      Γ' = suppressUser Γ gStar ℓ ∧
      postSuppressError m U ε Γ gStar ℓ ≤ E := by
  by_cases hmax : 0 < maxUserGrids Γ
  · rw [clipUserStep_eq_clipUserStepAt m U ε E Γ hmax] at h
    set ℓ : Fin L := (topActiveUsers Γ).min' (topActiveUsers_nonempty_of_pos hmax)
    unfold clipUserStepAt at h
    dsimp only at h
    by_cases hcand : (candidateGrids Γ ℓ).Nonempty
    · rw [dite_eq_left hcand] at h
      set minErr : ℝ := (candidateGrids Γ ℓ).inf' hcand (fun g ↦ postSuppressError m U ε Γ g ℓ)
      set mins : Finset (Fin G) :=
        (candidateGrids Γ ℓ).filter (fun g ↦ postSuppressError m U ε Γ g ℓ = minErr)
      by_cases hle : minErr ≤ E
      · rw [ite_eq_left hle] at h
        injection h with hEq
        have hgStar_mem : mins.min' (mins_nonempty m U ε Γ ℓ hcand) ∈ mins :=
          Finset.min'_mem mins _
        rw [Finset.mem_filter] at hgStar_mem
        exact ⟨ℓ, _, hgStar_mem.1, hEq.symm, hgStar_mem.2 ▸ hle⟩
      · rw [ite_eq_right hle] at h; cases h
    · rw [dite_eq_right hcand] at h; cases h
  · unfold clipUserStep at h; rw [dite_eq_right hmax] at h; cases h

private lemma sum_activeUsers_lt_of_clipUserStep {G L : ℕ} {m : Fin G → Fin L → ℕ}
    {U ε E : ℝ} {Γ Γ' : Fin G → Fin L → ℕ} (h : clipUserStep m U ε E Γ = some Γ') :
    ∑ g : Fin G, (activeUsers Γ' g).card < ∑ g : Fin G, (activeUsers Γ g).card := by
  obtain ⟨ℓ, gStar, hgStar, rfl, _⟩ := clipUserStep_some_spec h
  exact sum_activeUsers_suppressUser_lt Γ gStar ℓ ((mem_candidateGrids_iff Γ ℓ gStar).mp hgStar).1

/-- Total terminating `Clip-User` iteration (`alg:multi-hat`, `alg-clip.tex:92-141`) decreasing
the total number of active `(user, grid)` pairs `∑ g, (activeUsers Γ g).card` at every step. -/
noncomputable def clipUserLoop {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ)
    (Γ : Fin G → Fin L → ℕ) : Fin G → Fin L → ℕ :=
  match h : clipUserStep m U ε E Γ with
  | none => Γ
  | some Γ' =>
    have _ : ∑ g : Fin G, (activeUsers Γ' g).card < ∑ g : Fin G, (activeUsers Γ g).card :=
      sum_activeUsers_lt_of_clipUserStep h
    clipUserLoop m U ε E Γ'
termination_by ∑ g : Fin G, (activeUsers Γ g).card

lemma clipUserLoop_none {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ)
    (Γ : Fin G → Fin L → ℕ) (h : clipUserStep m U ε E Γ = none) :
    clipUserLoop m U ε E Γ = Γ := by
  conv_lhs => rw [clipUserLoop]
  split
  · rfl
  · next h' => rw [h] at h'; cases h'

lemma clipUserLoop_some {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ)
    (Γ Γ' : Fin G → Fin L → ℕ) (h : clipUserStep m U ε E Γ = some Γ') :
    clipUserLoop m U ε E Γ = clipUserLoop m U ε E Γ' := by
  conv_lhs => rw [clipUserLoop]
  split
  · next h' => rw [h] at h'; cases h'
  · next Γ'' h' => rw [h] at h'; injection h' with hEq; rw [hEq]

/-- Post-suppression contribution array returned by `Clip-User` (`Γ` in `alg:multi-hat`) for an
arbitrary target worst-case error threshold `E` (`alg-clip.tex:42` fn. 1). -/
noncomputable def clipUserCounts {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ) :
    Fin G → Fin L → ℕ :=
  clipUserLoop m U ε E m

lemma clipUserCounts_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ) :
    clipUserCounts m U ε E = clipUserLoop m U ε E m := by
  unfold clipUserCounts; rfl

/-- Post-suppression maximum grids occupied by any user (`K := max_ℓ |G_ℓ|`, `alg-clip.tex:137`).
-/
noncomputable def clipUserK {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ) : ℕ :=
  maxUserGrids (clipUserCounts m U ε E)

lemma clipUserK_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ) :
    clipUserK m U ε E = maxUserGrids (clipUserCounts m U ε E) := by
  unfold clipUserK; rfl

private lemma singleTotalSamples_suppressUser_pos {G L : ℕ} {Γ : Fin G → Fin L → ℕ}
    {gStar : Fin G} {ℓ : Fin L} (hg : gStar ∈ candidateGrids Γ ℓ) :
    0 < singleTotalSamples (suppressUser Γ gStar ℓ gStar) := by
  have hcard : 1 < (activeUsers Γ gStar).card := ((mem_candidateGrids_iff Γ ℓ gStar).mp hg).2
  have hmem : ℓ ∈ activeUsers Γ gStar :=
    (mem_activeUsers_iff Γ gStar ℓ).mpr ((mem_candidateGrids_iff Γ ℓ gStar).mp hg).1
  have herase_card : 0 < ((activeUsers Γ gStar).erase ℓ).card := by
    rw [Finset.card_erase_of_mem hmem]; omega
  obtain ⟨ℓ', hℓ'⟩ := Finset.card_pos.mp herase_card
  rw [Finset.mem_erase, mem_activeUsers_iff] at hℓ'
  rw [singleTotalSamples_def]
  refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨ℓ', Finset.mem_univ ℓ', ?_⟩
  rw [suppressUser_ne_user Γ gStar gStar hℓ'.1]
  exact hℓ'.2

private lemma activeGrids_mono {G L : ℕ} {Γ₁ Γ₂ : Fin G → Fin L → ℕ}
    (hle : ∀ g ℓ, Γ₁ g ℓ ≤ Γ₂ g ℓ) (ℓ : Fin L) : activeGrids Γ₁ ℓ ⊆ activeGrids Γ₂ ℓ := by
  intro g hg
  rw [mem_activeGrids_iff] at hg ⊢
  exact lt_of_lt_of_le hg (hle g ℓ)

private lemma maxUserGrids_mono {G L : ℕ} {Γ₁ Γ₂ : Fin G → Fin L → ℕ}
    (hle : ∀ g ℓ, Γ₁ g ℓ ≤ Γ₂ g ℓ) : maxUserGrids Γ₁ ≤ maxUserGrids Γ₂ := by
  rw [maxUserGrids_def, maxUserGrids_def]
  exact Finset.sup_mono_fun fun ℓ _ ↦ Finset.card_le_card (activeGrids_mono hle ℓ)

private lemma clipUserLoop_le {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ) :
    ∀ (n : ℕ) (Γ : Fin G → Fin L → ℕ), ∑ g : Fin G, (activeUsers Γ g).card ≤ n →
      ∀ g ℓ, clipUserLoop m U ε E Γ g ℓ ≤ Γ g ℓ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ hn g ℓ
    cases hstep : clipUserStep m U ε E Γ with
    | none => rw [clipUserLoop_none m U ε E Γ hstep]
    | some Γ' =>
      rw [clipUserLoop_some m U ε E Γ Γ' hstep]
      obtain ⟨ℓ₀, gStar, _, rfl, _⟩ := clipUserStep_some_spec hstep
      have hlt := sum_activeUsers_lt_of_clipUserStep hstep
      have hn' : ∑ g : Fin G, (activeUsers (suppressUser Γ gStar ℓ₀) g).card ≤ n - 1 := by
        omega
      exact (ih (n - 1) (by omega) _ hn' g ℓ).trans (suppressUser_le Γ gStar g ℓ₀ ℓ)

private lemma clipUserLoop_totalSamples_pos {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ) :
    ∀ (n : ℕ) (Γ : Fin G → Fin L → ℕ),
      ∑ g : Fin G, (activeUsers Γ g).card ≤ n →
      (∀ g, 0 < singleTotalSamples (Γ g)) →
      ∀ g, 0 < singleTotalSamples (clipUserLoop m U ε E Γ g) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ hn hpos g
    cases hstep : clipUserStep m U ε E Γ with
    | none => rw [clipUserLoop_none m U ε E Γ hstep]; exact hpos g
    | some Γ' =>
      rw [clipUserLoop_some m U ε E Γ Γ' hstep]
      obtain ⟨ℓ₀, gStar, hgStar, rfl, _⟩ := clipUserStep_some_spec hstep
      have hlt := sum_activeUsers_lt_of_clipUserStep hstep
      have hn' : ∑ g : Fin G, (activeUsers (suppressUser Γ gStar ℓ₀) g).card ≤ n - 1 := by
        omega
      refine ih (n - 1) (by omega) _ hn' (fun g' ↦ ?_) g
      by_cases hg : g' = gStar
      · subst hg; exact singleTotalSamples_suppressUser_pos hgStar
      · rw [suppressUser_ne_grid Γ hg ℓ₀]; exact hpos g'

private lemma clipUserLoop_error_le {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ) :
    ∀ (n : ℕ) (Γ : Fin G → Fin L → ℕ),
      ∑ g : Fin G, (activeUsers Γ g).card ≤ n →
      (∀ g, gridClippedTotalError (m g) U ε (Γ g) ≤ E) →
      ∀ g, gridClippedTotalError (m g) U ε (clipUserLoop m U ε E Γ g) ≤ E := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ hn herr g
    cases hstep : clipUserStep m U ε E Γ with
    | none => rw [clipUserLoop_none m U ε E Γ hstep]; exact herr g
    | some Γ' =>
      rw [clipUserLoop_some m U ε E Γ Γ' hstep]
      obtain ⟨ℓ₀, gStar, _, rfl, hpost⟩ := clipUserStep_some_spec hstep
      have hlt := sum_activeUsers_lt_of_clipUserStep hstep
      have hn' : ∑ g : Fin G, (activeUsers (suppressUser Γ gStar ℓ₀) g).card ≤ n - 1 := by
        omega
      refine ih (n - 1) (by omega) _ hn' (fun g' ↦ ?_) g
      by_cases hg : g' = gStar
      · subst hg; simpa [postSuppressError_def] using hpost
      · rw [suppressUser_ne_grid Γ hg ℓ₀]; exact herr g'

/-- Every entry of `clipUserCounts m U ε E` is at most the original sample count `m g ℓ`. -/
theorem clipUserCounts_le {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ) (g : Fin G)
    (ℓ : Fin L) : clipUserCounts m U ε E g ℓ ≤ m g ℓ := by
  rw [clipUserCounts_def]
  exact clipUserLoop_le m U ε E _ m le_rfl g ℓ

/-- Every grid retains strictly positive total samples after `Clip-User` whenever initially
positive. -/
theorem clipUserCounts_totalSamples_pos {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ)
    (hm : ∀ g : Fin G, 0 < gridTotalSamples m g) (g : Fin G) :
    0 < singleTotalSamples (clipUserCounts m U ε E g) := by
  rw [clipUserCounts_def]
  exact clipUserLoop_totalSamples_pos m U ε E _ m le_rfl (fun g' ↦ by
    rw [singleTotalSamples_def, ← gridTotalSamples_def]; exact hm g') g

/-- Every grid's worst-case error after `Clip-User` stays bounded by `E` whenever initially at
most `E` (`alg-clip.tex:42` fn. 1). -/
theorem clipUserCounts_error_le {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ)
    (hE : ∀ g : Fin G, gridClippedTotalError (m g) U ε (m g) ≤ E) (g : Fin G) :
    gridClippedTotalError (m g) U ε (clipUserCounts m U ε E g) ≤ E := by
  rw [clipUserCounts_def]
  exact clipUserLoop_error_le m U ε E _ m le_rfl hE g

/-- Specialization of `clipUserCounts_error_le` to `E = maxBaselineError m U ε`. -/
theorem clipUserCounts_error_le_maxBaselineError {G L : ℕ} (m : Fin G → Fin L → ℕ)
    (U ε : ℝ) (g : Fin G) :
    gridClippedTotalError (m g) U ε
        (clipUserCounts m U ε (maxBaselineError m U ε) g) ≤
      maxBaselineError m U ε :=
  clipUserCounts_error_le m U ε (maxBaselineError m U ε)
    (fun g' ↦ gridBaselineError_le_maxBaselineError m U ε g') g

/-- `clipUserK` never exceeds the initial maximum grid occupancy `maxUserGrids m`. -/
theorem clipUserK_le_maxUserGrids {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ) :
    clipUserK m U ε E ≤ maxUserGrids m := by
  rw [clipUserK_def]
  exact maxUserGrids_mono (clipUserCounts_le m U ε E)

/-- When `0 < G` and every grid initially has positive samples, `0 < clipUserK m U ε E`. -/
theorem clipUserK_pos {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ) (hG : 0 < G)
    (hm : ∀ g : Fin G, 0 < gridTotalSamples m g) : 0 < clipUserK m U ε E := by
  let g₀ : Fin G := ⟨0, hG⟩
  have hpos := clipUserCounts_totalSamples_pos m U ε E hm g₀
  rw [singleTotalSamples_def] at hpos
  obtain ⟨ℓ, _, hℓ_pos⟩ := Finset.sum_pos_iff.mp hpos
  rw [clipUserK_def]
  have hcard : 1 ≤ (activeGrids (clipUserCounts m U ε E) ℓ).card :=
    Finset.card_pos.mpr ⟨g₀, (mem_activeGrids_iff _ ℓ g₀).mpr hℓ_pos⟩
  exact lt_of_lt_of_le hcard (card_activeGrids_le_maxUserGrids _ ℓ)

/-! ## Privacy-utility guarantee (`prop:alg`) & strict-gap witnesses -/

/-- Post-suppression composed `Clip` mechanism `M_{clip, post}` (`alg-clip.tex:149-150`)
releasing noisy clipped `(μ_clip, Var_clip)` across all grids `g : Fin G`. -/
noncomputable def clipPostMechanism {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) (D : Dataset m U) : Measure (Fin G → Fin 2 → ℝ) :=
  Measure.pi fun g ↦ clipGridMechanism Γ ε g D

lemma clipPostMechanism_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) (D : Dataset m U) :
    clipPostMechanism m U ε Γ D = Measure.pi fun g ↦ clipGridMechanism Γ ε g D := by
  unfold clipPostMechanism; rfl

/-- If datasets `D₁` and `D₂` agree outside user `ℓ₀` and user `ℓ₀` is suppressed in grid `g`
(`Γ g ℓ₀ = 0`), then `clipGridMechanism Γ ε g` produces identical output distributions on `D₁`
and `D₂`. -/
theorem clipGridMechanism_eq_of_zero {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (Γ : Fin G → Fin L → ℕ) (ε : ℝ) (g : Fin G) {D₁ D₂ : Dataset m U} {ℓ₀ : Fin L}
    (hDiff : UserDiffersAt D₁ D₂ ℓ₀) (hzero : Γ g ℓ₀ = 0) :
    clipGridMechanism Γ ε g D₁ = clipGridMechanism Γ ε g D₂ := by
  rw [userDiffersAt_iff] at hDiff
  have hmean : singleClippedMean (Γ g) (D₁.toGrid g) =
      singleClippedMean (Γ g) (D₂.toGrid g) := by
    rw [singleClippedMean_def, singleClippedMean_def]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hℓ : ℓ = ℓ₀
    · subst hℓ; simp [hzero]
    · simp [hDiff g ℓ hℓ]
  have hvar : singleClippedVar (Γ g) (D₁.toGrid g) =
      singleClippedVar (Γ g) (D₂.toGrid g) := by
    rw [singleClippedVar_def, singleClippedVar_def, hmean]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hℓ : ℓ = ℓ₀
    · subst hℓ; simp [hzero]
    · simp [hDiff g ℓ hℓ]
  rw [clipGridMechanism_def, clipGridMechanism_def, gridClipMechanism_def,
    gridClipMechanism_def, gridLaplaceScalar_def, gridLaplaceScalar_def]
  simp only [gridLaplaceScalar_def, hmean, hvar]

/-- Product composition of `clipGridMechanism Γ ε g` is user-level `((maxUserGrids Γ) * ε)`-DP
because suppressed coordinates (`Γ g ℓ₀ = 0`) depend only on users `ℓ ≠ ℓ₀`. -/
theorem isUserDP_clipPostMechanism {G L : ℕ} (m : Fin G → Fin L → ℕ) (U : ℝ) {ε : ℝ}
    (hε : 0 < ε) (Γ : Fin G → Fin L → ℕ) :
    IsUserDP (clipPostMechanism m U ε Γ) ((maxUserGrids Γ : ℝ) * ε) := by
  rw [isUserDP_def]
  intro D₁ D₂ hN
  obtain ⟨ℓ₀, hDiff⟩ := (userNeighbors_iff D₁ D₂).mp hN
  have hcoord : ∀ g : Fin G,
      IsApproxIndistinguishable (if 0 < Γ g ℓ₀ then ε else 0) 0
        (clipGridMechanism Γ ε g D₁) (clipGridMechanism Γ ε g D₂) := by
    intro g
    by_cases hg : 0 < Γ g ℓ₀
    · rw [ite_eq_left hg]
      have hdp := isUserDP_clipGrid (m := m) (U := U) Γ g hε
      rw [isUserDP_def] at hdp
      exact hdp D₁ D₂ hN
    · have h0 : Γ g ℓ₀ = 0 := Nat.eq_zero_of_not_pos hg
      rw [ite_eq_right hg, clipGridMechanism_eq_of_zero Γ ε g hDiff h0]
      have _ : IsProbabilityMeasure (clipGridMechanism Γ ε g D₂) :=
        isProbabilityMeasure_clipGridMechanism Γ hε g D₂
      rw [isApproxIndistinguishable_iff_forall]
      intro E _; simp
  have hpi := IsApproxIndistinguishable.pi hcoord
  rw [clipPostMechanism_def, clipPostMechanism_def]
  refine hpi.mono ?_ le_rfl
  have hsum : (∑ g : Fin G, if 0 < Γ g ℓ₀ then ε else 0) =
      ((activeGrids Γ ℓ₀).card : ℝ) * ε := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← activeGrids_def]
  rw [hsum]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_activeGrids_le_maxUserGrids Γ ℓ₀)) hε.le

/-- **Generalized `prop:alg` (`alg-clip.tex:42` fn. 1, `151-154`)**: for any initial error bound
`E` satisfied by every unclipped grid, `M_{clip, post}` using `clipUserCounts m U ε E` is
`K ε`-DP while maintaining worst-case error at most `E` on every grid. -/
theorem prop_alg_of_le {G L : ℕ} (m : Fin G → Fin L → ℕ) (U : ℝ) {ε : ℝ} (hε : 0 < ε)
    (E : ℝ) (hE : ∀ g : Fin G, gridClippedTotalError (m g) U ε (m g) ≤ E) :
    let Γ := clipUserCounts m U ε E
    IsUserDP (clipPostMechanism m U ε Γ) ((clipUserK m U ε E : ℝ) * ε) ∧
      (∀ g : Fin G, gridClippedTotalError (m g) U ε (Γ g) ≤ E) :=
  ⟨isUserDP_clipPostMechanism m U hε (clipUserCounts m U ε E),
    clipUserCounts_error_le m U ε E hE⟩

/-- **Proposition (`prop:alg`, `alg-clip.tex:151-154`)**: executing `Clip-User` with threshold
`E = maxBaselineError m U ε` produces a `(clipUserK m U ε E) * ε`-DP mechanism
`clipPostMechanism` whose worst-case error on every grid and overall maximum error remain at most
`E`. -/
theorem prop_alg {G L : ℕ} (m : Fin G → Fin L → ℕ) (U : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let E := maxBaselineError m U ε
    let Γ := clipUserCounts m U ε E
    IsUserDP (clipPostMechanism m U ε Γ) ((clipUserK m U ε E : ℝ) * ε) ∧
      (∀ g : Fin G, gridClippedTotalError (m g) U ε (Γ g) ≤ E) ∧
      maxClippedTotalError m U ε Γ ≤ E := by
  refine ⟨isUserDP_clipPostMechanism m U hε _,
    clipUserCounts_error_le_maxBaselineError m U ε, ?_⟩
  by_cases hG : 0 < G
  · exact maxClippedTotalError_le_of_forall hG
      (clipUserCounts_error_le_maxBaselineError m U ε)
  · have hG0 : G = 0 := by omega
    subst hG0
    simp [maxClippedTotalError_def, maxBaselineError_def]

/-! ### Helper lemmas for exact `Clip-User` evaluation on witnesses -/

private lemma min'_topActiveUsers_eq {G L : ℕ} {Γ : Fin G → Fin L → ℕ}
    (hmax : 0 < maxUserGrids Γ) {ℓ₀ : Fin L}
    (hmem : ℓ₀ ∈ topActiveUsers Γ) (hmin : ∀ ℓ ∈ topActiveUsers Γ, ℓ₀ ≤ ℓ) :
    (topActiveUsers Γ).min' (topActiveUsers_nonempty_of_pos hmax) = ℓ₀ :=
  le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ hmin)

private lemma clipUserStep_eq_some_of {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ)
    (Γ : Fin G → Fin L → ℕ) (hmax : 0 < maxUserGrids Γ) {ℓ₀ : Fin L}
    (hℓ_mem : ℓ₀ ∈ topActiveUsers Γ) (hℓ_min : ∀ ℓ ∈ topActiveUsers Γ, ℓ₀ ≤ ℓ)
    {g₀ : Fin G} (hg_cand : g₀ ∈ candidateGrids Γ ℓ₀)
    (hg_inf : ∀ g ∈ candidateGrids Γ ℓ₀,
      postSuppressError m U ε Γ g₀ ℓ₀ ≤ postSuppressError m U ε Γ g ℓ₀)
    (hg_min : ∀ g ∈ candidateGrids Γ ℓ₀,
      postSuppressError m U ε Γ g ℓ₀ = postSuppressError m U ε Γ g₀ ℓ₀ → g₀ ≤ g)
    (hle : postSuppressError m U ε Γ g₀ ℓ₀ ≤ E) :
    clipUserStep m U ε E Γ = some (suppressUser Γ g₀ ℓ₀) := by
  rw [clipUserStep_eq_clipUserStepAt m U ε E Γ hmax, min'_topActiveUsers_eq hmax hℓ_mem hℓ_min]
  unfold clipUserStepAt
  dsimp only
  have hcand : (candidateGrids Γ ℓ₀).Nonempty := ⟨g₀, hg_cand⟩
  rw [dite_eq_left hcand]
  have hminErr : (candidateGrids Γ ℓ₀).inf' hcand (fun g ↦ postSuppressError m U ε Γ g ℓ₀) =
      postSuppressError m U ε Γ g₀ ℓ₀ :=
    le_antisymm (Finset.inf'_le _ hg_cand) (Finset.le_inf' _ _ hg_inf)
  rw [ite_eq_left (hminErr ▸ hle)]
  refine congrArg (fun g ↦ some (suppressUser Γ g ℓ₀)) ?_
  have hmins_mem : g₀ ∈ (candidateGrids Γ ℓ₀).filter
      (fun g ↦ postSuppressError m U ε Γ g ℓ₀ =
        (candidateGrids Γ ℓ₀).inf' hcand (fun g' ↦ postSuppressError m U ε Γ g' ℓ₀)) :=
    Finset.mem_filter.mpr ⟨hg_cand, hminErr.symm⟩
  exact le_antisymm (Finset.min'_le _ _ hmins_mem)
    (Finset.le_min' _ _ _ fun g hg ↦ hg_min g (Finset.mem_filter.mp hg).1
      ((Finset.mem_filter.mp hg).2.trans hminErr))

private lemma clipUserStep_eq_none_of_cand_empty {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ)
    (Γ : Fin G → Fin L → ℕ) (hmax : 0 < maxUserGrids Γ) {ℓ₀ : Fin L}
    (hℓ_mem : ℓ₀ ∈ topActiveUsers Γ) (hℓ_min : ∀ ℓ ∈ topActiveUsers Γ, ℓ₀ ≤ ℓ)
    (hcand : candidateGrids Γ ℓ₀ = ∅) :
    clipUserStep m U ε E Γ = none := by
  rw [clipUserStep_eq_clipUserStepAt m U ε E Γ hmax, min'_topActiveUsers_eq hmax hℓ_mem hℓ_min]
  unfold clipUserStepAt
  dsimp only
  rw [hcand]
  simp

private lemma clipUserStep_eq_none_of_lt {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε E : ℝ)
    (Γ : Fin G → Fin L → ℕ) (hmax : 0 < maxUserGrids Γ) {ℓ₀ : Fin L}
    (hℓ_mem : ℓ₀ ∈ topActiveUsers Γ) (hℓ_min : ∀ ℓ ∈ topActiveUsers Γ, ℓ₀ ≤ ℓ)
    (hcand : (candidateGrids Γ ℓ₀).Nonempty)
    (hlt : ∀ g ∈ candidateGrids Γ ℓ₀, E < postSuppressError m U ε Γ g ℓ₀) :
    clipUserStep m U ε E Γ = none := by
  rw [clipUserStep_eq_clipUserStepAt m U ε E Γ hmax, min'_topActiveUsers_eq hmax hℓ_mem hℓ_min]
  unfold clipUserStepAt
  dsimp only
  rw [dite_eq_left hcand]
  exact ite_eq_right (not_le.mpr ((Finset.lt_inf'_iff hcand).mpr hlt))

private lemma zero_is_min_topActiveUsers {G L : ℕ} [NeZero L] (Γ : Fin G → Fin L → ℕ)
    (hpos : 0 < (activeGrids Γ 0).card)
    (hle : ∀ ℓ : Fin L, (activeGrids Γ ℓ).card ≤ (activeGrids Γ 0).card) :
    0 < maxUserGrids Γ ∧
      (0 : Fin L) ∈ topActiveUsers Γ ∧
      ∀ ℓ ∈ topActiveUsers Γ, (0 : Fin L) ≤ ℓ := by
  have hmax_eq : maxUserGrids Γ = (activeGrids Γ 0).card := by
    rw [maxUserGrids_def]
    exact le_antisymm (Finset.sup_le fun ℓ _ ↦ hle ℓ)
      (Finset.le_sup (f := fun j ↦ (activeGrids Γ j).card) (Finset.mem_univ 0))
  exact ⟨hmax_eq ▸ hpos, (mem_topActiveUsers_iff Γ 0).mpr hmax_eq.symm,
    fun _ _ ↦ Fin.zero_le _⟩

private lemma gridClippedTotalError_eval_of_lt {L : ℕ} (m Γ : Fin L → ℕ) {U : ℝ}
    (hU : 0 ≤ U) (ε : ℝ) (hΓ_le : ∀ ℓ, Γ ℓ ≤ m ℓ) (hΓ_pos : 0 < singleTotalSamples Γ)
    (hlt : singleTotalSamples Γ < singleTotalSamples m) :
    gridClippedTotalError m U ε Γ =
      U * (1 - (singleTotalSamples Γ : ℝ) / (singleTotalSamples m : ℝ)) +
        (if singleTotalSamples m < 2 * singleTotalSamples Γ then
          U ^ 2 * (singleTotalSamples Γ : ℝ) *
            ((singleTotalSamples m : ℝ) - (singleTotalSamples Γ : ℝ)) /
            (singleTotalSamples m : ℝ) ^ 2
        else if Even (singleTotalSamples m) then U ^ 2 / 4
        else U ^ 2 / 4 * (1 - 1 / (singleTotalSamples m : ℝ) ^ 2)) +
        2 * (U * (singleMaxContrib Γ : ℝ) / (singleTotalSamples Γ : ℝ)) / ε +
        2 * (if 2 * singleMaxContrib Γ < singleTotalSamples Γ then
          U ^ 2 * (singleMaxContrib Γ : ℝ) *
            ((singleTotalSamples Γ : ℝ) - (singleMaxContrib Γ : ℝ)) /
            (singleTotalSamples Γ : ℝ) ^ 2
        else if Even (singleTotalSamples Γ) then U ^ 2 / 4
        else U ^ 2 / 4 * (1 - 1 / (singleTotalSamples Γ : ℝ) ^ 2)) / ε := by
  rw [gridClippedTotalError_def, thm_meanworst_of_le hU hΓ_le hΓ_pos,
    thm_varworst_of_le hU hΓ_le hΓ_pos hlt, eq_muarrsens_of_le hU hΓ_le hΓ_pos,
    lem_vararrsens_of_le hU hΓ_le hΓ_pos]

/-- Closed-form piecewise evaluation of `gridBaselineError` across all three branches of
`prop_varsens` (`alg-clip.tex:40`). -/
theorem gridBaselineError_eval {G L : ℕ} (m : Fin G → Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U)
    (ε : ℝ) (g : Fin G) (hm : 0 < singleTotalSamples (m g)) :
    gridBaselineError m U ε g =
      2 * (U * (singleMaxContrib (m g) : ℝ) / (singleTotalSamples (m g) : ℝ)) / ε +
        2 * (if 2 * singleMaxContrib (m g) < singleTotalSamples (m g) then
          U ^ 2 * (singleMaxContrib (m g) : ℝ) *
            ((singleTotalSamples (m g) : ℝ) - (singleMaxContrib (m g) : ℝ)) /
            (singleTotalSamples (m g) : ℝ) ^ 2
        else if Even (singleTotalSamples (m g)) then U ^ 2 / 4
        else U ^ 2 / 4 * (1 - 1 / (singleTotalSamples (m g) : ℝ) ^ 2)) / ε := by
  rw [baselineGridError_eq_sum_noise, gridScalarSensitivity_singleMean hU hm, prop_varsens hU hm]

/-- Strict privacy-gain witness for `Clip-User`: on `m = ![ ![1, 3, 3, 3], ![1, 0, 0, 0] ]`,
`U = 1`, `ε = 1`, `E = maxBaselineError m 1 1 = 2`, `Clip-User` suppresses user `0` in grid `0`
(`postSuppressError = 1171 / 900 ≤ 2`) and halts when grid `1` has only user `0`, achieving
`0 < clipUserK < maxUserGrids m` (`1 < 2`). -/
theorem strict_privacy_gain_witness :
    let m : Fin 2 → Fin 4 → ℕ := ![ ![1, 3, 3, 3], ![1, 0, 0, 0] ]
    let U : ℝ := 1
    let ε : ℝ := 1
    let E : ℝ := maxBaselineError m U ε
    E = 2 ∧
      clipUserCounts m U ε E = ![ ![0, 3, 3, 3], ![1, 0, 0, 0] ] ∧
      0 < clipUserK m U ε E ∧
      clipUserK m U ε E < maxUserGrids m := by
  intro m U ε E
  have hE0 : gridBaselineError m U ε 0 = 51 / 50 := by
    have hm0 : 0 < singleTotalSamples (m 0) := by rw [singleTotalSamples_def]; decide
    have htot : singleTotalSamples (m 0) = 10 := by rw [singleTotalSamples_def]; decide
    have hmax : singleMaxContrib (m 0) = 3 := by rw [singleMaxContrib_def]; decide
    rw [gridBaselineError_eval m zero_le_one ε 0 hm0, htot, hmax]
    norm_num [U, ε]
  have hE1 : gridBaselineError m U ε 1 = 2 := by
    have hm1 : 0 < singleTotalSamples (m 1) := by rw [singleTotalSamples_def]; decide
    have htot : singleTotalSamples (m 1) = 1 := by rw [singleTotalSamples_def]; decide
    have hmax : singleMaxContrib (m 1) = 1 := by rw [singleMaxContrib_def]; decide
    rw [gridBaselineError_eval m zero_le_one ε 1 hm1, htot, hmax]
    norm_num [U, ε]
  have hE_eq : E = 2 := by
    refine le_antisymm ?_ ?_
    · rw [show E = maxBaselineError m U ε from rfl, maxBaselineError_def]
      refine maxClippedTotalError_le_of_forall (by decide) fun g ↦ ?_
      obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
      · rw [← gridBaselineError_def, hE0]; norm_num
      · rw [← gridBaselineError_def, hE1]
    · rw [← hE1]
      exact gridBaselineError_le_maxBaselineError m U ε 1
  have hpost00 : postSuppressError m U ε m 0 0 = 1171 / 900 := by
    rw [postSuppressError_def]
    have hle : ∀ ℓ, suppressUser m 0 0 0 ℓ ≤ m 0 ℓ := fun ℓ ↦ suppressUser_le m 0 0 0 ℓ
    have hK_pos : 0 < singleTotalSamples (suppressUser m 0 0 0) := by
      rw [singleTotalSamples_def]; decide
    have hN_tot : singleTotalSamples (m 0) = 10 := by rw [singleTotalSamples_def]; decide
    have hK_tot : singleTotalSamples (suppressUser m 0 0 0) = 9 := by
      rw [singleTotalSamples_def]; decide
    have hK_max : singleMaxContrib (suppressUser m 0 0 0) = 3 := by
      rw [singleMaxContrib_def]; decide
    rw [gridClippedTotalError_eval_of_lt (m 0) (suppressUser m 0 0 0) zero_le_one ε hle
      hK_pos (by omega), hN_tot, hK_tot, hK_max]
    norm_num [U, ε]
  let Γ₁ : Fin 2 → Fin 4 → ℕ := ![ ![0, 3, 3, 3], ![1, 0, 0, 0] ]
  have hsup_eq : suppressUser m 0 0 = Γ₁ := by
    ext g ℓ; fin_cases g <;> fin_cases ℓ <;> decide
  have hstep1 : clipUserStep m U ε E m = some Γ₁ := by
    rw [← hsup_eq]
    obtain ⟨hmax, hℓ_mem, hℓ_min⟩ := zero_is_min_topActiveUsers m
      (by rw [activeGrids_def]; decide) (by simp_rw [activeGrids_def]; decide)
    have hcand : candidateGrids m 0 = {0} := by
      ext g; rw [mem_candidateGrids_iff, activeUsers_def]; fin_cases g <;> decide
    refine clipUserStep_eq_some_of m U ε E m hmax hℓ_mem hℓ_min ?_ ?_ ?_ ?_
    · rw [hcand]; exact Finset.mem_singleton_self 0
    · intro g hg; rw [hcand, Finset.mem_singleton] at hg; subst hg; exact le_rfl
    · intro g _ _; exact Fin.zero_le g
    · rw [hE_eq, hpost00]; norm_num
  have hstep2 : clipUserStep m U ε E Γ₁ = none := by
    obtain ⟨hmax, hℓ_mem, hℓ_min⟩ := zero_is_min_topActiveUsers Γ₁
      (by rw [activeGrids_def]; decide) (by simp_rw [activeGrids_def]; decide)
    have hcand : candidateGrids Γ₁ 0 = ∅ := by
      ext g; rw [mem_candidateGrids_iff, activeUsers_def]; fin_cases g <;> decide
    exact clipUserStep_eq_none_of_cand_empty m U ε E Γ₁ hmax hℓ_mem hℓ_min hcand
  have hcounts : clipUserCounts m U ε E = Γ₁ := by
    rw [clipUserCounts_def, clipUserLoop_some m U ε E m Γ₁ hstep1,
      clipUserLoop_none m U ε E Γ₁ hstep2]
  have hK_eq : clipUserK m U ε E = 1 := by
    rw [clipUserK_def, hcounts, maxUserGrids_def]; simp_rw [activeGrids_def]; decide
  have hm_max : maxUserGrids m = 2 := by
    rw [maxUserGrids_def]; simp_rw [activeGrids_def]; decide
  exact ⟨hE_eq, hcounts, by omega, by omega⟩

/-- Strict error-reduction witness for `Clip-User`: on `m = ![ ![3, 1, 1, 1], ![2, 2, 1, 1] ]`,
`U = 1`, `ε = 1 / 10`, `E = maxBaselineError m 1 (1 / 10) = 15`, `Clip-User` suppresses user `0`
in grid `0` (lowering grid `0`'s error to `427 / 36 < 15`) and then halts (`minErr = 140 / 9 > 15`),
leaving every grid's worst-case error strictly below `E`. -/
theorem strict_error_witness :
    let m : Fin 2 → Fin 4 → ℕ := ![ ![3, 1, 1, 1], ![2, 2, 1, 1] ]
    let U : ℝ := 1
    let ε : ℝ := 1 / 10
    let E : ℝ := maxBaselineError m U ε
    E = 15 ∧
      clipUserCounts m U ε E = ![ ![0, 1, 1, 1], ![2, 2, 1, 1] ] ∧
      (∀ g : Fin 2, gridClippedTotalError (m g) U ε (clipUserCounts m U ε E g) < E) ∧
      maxClippedTotalError m U ε (clipUserCounts m U ε E) < E := by
  intro m U ε E
  have hE0 : gridBaselineError m U ε 0 = 15 := by
    have hm0 : 0 < singleTotalSamples (m 0) := by rw [singleTotalSamples_def]; decide
    have htot : singleTotalSamples (m 0) = 6 := by rw [singleTotalSamples_def]; decide
    have hmax : singleMaxContrib (m 0) = 3 := by rw [singleMaxContrib_def]; decide
    rw [gridBaselineError_eval m zero_le_one ε 0 hm0, htot, hmax]
    norm_num [U, ε]
  have hE1 : gridBaselineError m U ε 1 = 100 / 9 := by
    have hm1 : 0 < singleTotalSamples (m 1) := by rw [singleTotalSamples_def]; decide
    have htot : singleTotalSamples (m 1) = 6 := by rw [singleTotalSamples_def]; decide
    have hmax : singleMaxContrib (m 1) = 2 := by rw [singleMaxContrib_def]; decide
    rw [gridBaselineError_eval m zero_le_one ε 1 hm1, htot, hmax]
    norm_num [U, ε]
  have hE_eq : E = 15 := by
    refine le_antisymm ?_ ?_
    · rw [show E = maxBaselineError m U ε from rfl, maxBaselineError_def]
      refine maxClippedTotalError_le_of_forall (by decide) fun g ↦ ?_
      obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
      · rw [← gridBaselineError_def, hE0]
      · rw [← gridBaselineError_def, hE1]; norm_num
    · rw [← hE0]
      exact gridBaselineError_le_maxBaselineError m U ε 0
  have hpost00 : postSuppressError m U ε m 0 0 = 427 / 36 := by
    rw [postSuppressError_def]
    have hK_pos : 0 < singleTotalSamples (suppressUser m 0 0 0) := by
      rw [singleTotalSamples_def]; decide
    have hN_tot : singleTotalSamples (m 0) = 6 := by rw [singleTotalSamples_def]; decide
    have hK_tot : singleTotalSamples (suppressUser m 0 0 0) = 3 := by
      rw [singleTotalSamples_def]; decide
    have hK_max : singleMaxContrib (suppressUser m 0 0 0) = 1 := by
      rw [singleMaxContrib_def]; decide
    rw [gridClippedTotalError_eval_of_lt (m 0) (suppressUser m 0 0 0) zero_le_one ε
      (suppressUser_le m 0 0 0) hK_pos (by omega), hN_tot, hK_tot, hK_max]
    norm_num [U, ε]
  have hpost10 : postSuppressError m U ε m 1 0 = 140 / 9 := by
    rw [postSuppressError_def]
    have hK_pos : 0 < singleTotalSamples (suppressUser m 1 0 1) := by
      rw [singleTotalSamples_def]; decide
    have hN_tot : singleTotalSamples (m 1) = 6 := by rw [singleTotalSamples_def]; decide
    have hK_tot : singleTotalSamples (suppressUser m 1 0 1) = 4 := by
      rw [singleTotalSamples_def]; decide
    have hK_max : singleMaxContrib (suppressUser m 1 0 1) = 2 := by
      rw [singleMaxContrib_def]; decide
    rw [gridClippedTotalError_eval_of_lt (m 1) (suppressUser m 1 0 1) zero_le_one ε
      (fun ℓ ↦ suppressUser_le m 1 1 0 ℓ) hK_pos (by omega), hN_tot, hK_tot, hK_max]
    norm_num [U, ε]
  let Γ₁ : Fin 2 → Fin 4 → ℕ := ![ ![0, 1, 1, 1], ![2, 2, 1, 1] ]
  have hsup_eq : suppressUser m 0 0 = Γ₁ := by
    ext g ℓ; fin_cases g <;> fin_cases ℓ <;> decide
  have hstep1 : clipUserStep m U ε E m = some Γ₁ := by
    rw [← hsup_eq]
    obtain ⟨hmax, hℓ_mem, hℓ_min⟩ := zero_is_min_topActiveUsers m
      (by rw [activeGrids_def]; decide) (by simp_rw [activeGrids_def]; decide)
    have hcand : (0 : Fin 2) ∈ candidateGrids m 0 := by
      rw [mem_candidateGrids_iff, activeUsers_def]; decide
    refine clipUserStep_eq_some_of m U ε E m hmax hℓ_mem hℓ_min hcand ?_ ?_ ?_
    · intro g _
      obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
      · exact le_rfl
      · rw [hpost00, hpost10]; norm_num
    · intro g _ _; exact Fin.zero_le g
    · rw [hE_eq, hpost00]; norm_num
  have hpost_Γ₁_0 : postSuppressError m U ε Γ₁ 0 1 = 191 / 12 := by
    rw [postSuppressError_def]
    have hle : ∀ ℓ, suppressUser Γ₁ 0 1 0 ℓ ≤ m 0 ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide
    have hK_pos : 0 < singleTotalSamples (suppressUser Γ₁ 0 1 0) := by
      rw [singleTotalSamples_def]; decide
    have hN_tot : singleTotalSamples (m 0) = 6 := by rw [singleTotalSamples_def]; decide
    have hK_tot : singleTotalSamples (suppressUser Γ₁ 0 1 0) = 2 := by
      rw [singleTotalSamples_def]; decide
    have hK_max : singleMaxContrib (suppressUser Γ₁ 0 1 0) = 1 := by
      rw [singleMaxContrib_def]; decide
    rw [gridClippedTotalError_eval_of_lt (m 0) (suppressUser Γ₁ 0 1 0) zero_le_one ε
      hle hK_pos (by omega), hN_tot, hK_tot, hK_max]
    norm_num [U, ε]
  have hpost_Γ₁_1 : postSuppressError m U ε Γ₁ 1 1 = 140 / 9 := by
    rw [postSuppressError_def]
    have hle : ∀ ℓ, suppressUser Γ₁ 1 1 1 ℓ ≤ m 1 ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide
    have hK_pos : 0 < singleTotalSamples (suppressUser Γ₁ 1 1 1) := by
      rw [singleTotalSamples_def]; decide
    have hN_tot : singleTotalSamples (m 1) = 6 := by rw [singleTotalSamples_def]; decide
    have hK_tot : singleTotalSamples (suppressUser Γ₁ 1 1 1) = 4 := by
      rw [singleTotalSamples_def]; decide
    have hK_max : singleMaxContrib (suppressUser Γ₁ 1 1 1) = 2 := by
      rw [singleMaxContrib_def]; decide
    rw [gridClippedTotalError_eval_of_lt (m 1) (suppressUser Γ₁ 1 1 1) zero_le_one ε
      hle hK_pos (by omega), hN_tot, hK_tot, hK_max]
    norm_num [U, ε]
  have hstep2 : clipUserStep m U ε E Γ₁ = none := by
    have hmax : 0 < maxUserGrids Γ₁ := by
      rw [maxUserGrids_def]; simp_rw [activeGrids_def]; decide
    have hℓ_mem : (1 : Fin 4) ∈ topActiveUsers Γ₁ := by
      rw [mem_topActiveUsers_iff, maxUserGrids_def]; simp_rw [activeGrids_def]; decide
    have hℓ_min : ∀ ℓ ∈ topActiveUsers Γ₁, (1 : Fin 4) ≤ ℓ := by
      intro ℓ hℓ
      rw [mem_topActiveUsers_iff, maxUserGrids_def] at hℓ
      simp_rw [activeGrids_def] at hℓ
      fin_cases ℓ
      · exact absurd hℓ (by decide)
      all_goals decide
    have hcand : (candidateGrids Γ₁ 1).Nonempty := ⟨0, by
      rw [mem_candidateGrids_iff, activeUsers_def]; decide⟩
    refine clipUserStep_eq_none_of_lt m U ε E Γ₁ hmax hℓ_mem hℓ_min hcand fun g _ ↦ ?_
    obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    · rw [hE_eq, hpost_Γ₁_0]; norm_num
    · rw [hE_eq, hpost_Γ₁_1]; norm_num
  have hcounts : clipUserCounts m U ε E = Γ₁ := by
    rw [clipUserCounts_def, clipUserLoop_some m U ε E m Γ₁ hstep1,
      clipUserLoop_none m U ε E Γ₁ hstep2]
  have herr_g : ∀ g : Fin 2, gridClippedTotalError (m g) U ε (Γ₁ g) < E := by
    intro g
    obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    · have h0 : gridClippedTotalError (m 0) U ε (Γ₁ 0) = 427 / 36 := by
        rw [postSuppressError_def, hsup_eq] at hpost00
        exact hpost00
      rw [h0, hE_eq]; norm_num
    · have hΓ₁_1 : Γ₁ 1 = m 1 := by ext ℓ; fin_cases ℓ <;> decide
      have h1 : gridClippedTotalError (m 1) U ε (Γ₁ 1) = 100 / 9 := by
        rw [hΓ₁_1, ← gridBaselineError_def]
        exact hE1
      rw [h1, hE_eq]; norm_num
  refine ⟨hE_eq, hcounts, fun g ↦ by rw [hcounts]; exact herr_g g, ?_⟩
  rw [hcounts, maxClippedTotalError_def, dite_eq_left ⟨0, Finset.mem_univ 0⟩]
  exact (Finset.sup'_lt_iff ⟨0, Finset.mem_univ 0⟩).mpr fun g _ ↦ herr_g g

/-! ## Post-clipping via pseudo-user creation (`eq:tkde1`, `alg-clip.tex:158-177`) -/

/-- Minimum positive contribution `Γ_{g,\star} := min_{ℓ ∈ L_g} Γ_{g,ℓ}` among active users in
grid `g` (`alg-clip.tex:162`), equal to `0` when no users are active in grid `g`. -/
def activeMinContrib {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g : Fin G) : ℕ :=
  if h : (activeUsers Γ g).Nonempty then (activeUsers Γ g).inf' h (fun ℓ ↦ Γ g ℓ) else 0

lemma activeMinContrib_def {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g : Fin G) :
    activeMinContrib Γ g =
      if h : (activeUsers Γ g).Nonempty then (activeUsers Γ g).inf' h (fun ℓ ↦ Γ g ℓ) else 0 := by
  unfold activeMinContrib; rfl

lemma activeMinContrib_le_singleMaxContrib {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g : Fin G) :
    activeMinContrib Γ g ≤ singleMaxContrib (Γ g) := by
  rw [activeMinContrib_def]
  split_ifs with hne
  · obtain ⟨ℓ, hℓ⟩ := hne
    exact (Finset.inf'_le (fun ℓ' ↦ Γ g ℓ') hℓ).trans (le_singleMaxContrib (Γ g) ℓ)
  · exact Nat.zero_le _

/-- Pseudo-user clipped user counts `overline{Γ}_{g,ℓ} = min(cap, Γ_{g,ℓ})` (`alg-clip.tex:162`),
implemented via `clipCount (Γ g) (uniformCapClip cap)`. -/
def pseudoUserGridCounts {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g : Fin G) (cap : ℕ) : Fin L → ℕ :=
  clipCount (Γ g) (uniformCapClip cap)

lemma pseudoUserGridCounts_def {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g : Fin G) (cap : ℕ) :
    pseudoUserGridCounts Γ g cap = clipCount (Γ g) (uniformCapClip cap) := by
  unfold pseudoUserGridCounts; rfl

@[simp]
lemma pseudoUserGridCounts_apply {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g : Fin G) (cap : ℕ)
    (ℓ : Fin L) : pseudoUserGridCounts Γ g cap ℓ = min cap (Γ g ℓ) := by
  rw [pseudoUserGridCounts_def, clipCount_def, uniformCapClip_apply]

lemma pseudoUserGridCounts_singleMaxContrib {G L : ℕ} (Γ : Fin G → Fin L → ℕ) (g : Fin G) :
    pseudoUserGridCounts Γ g (singleMaxContrib (Γ g)) = Γ g := by
  ext ℓ
  rw [pseudoUserGridCounts_apply, min_eq_right (le_singleMaxContrib (Γ g) ℓ)]

/-- Worst-case grid error `overline{E}_g(cap)` under uniform pseudo-user cap `cap`
(`alg-clip.tex:166`). -/
noncomputable def pseudoUserGridError {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) (g : Fin G) (cap : ℕ) : ℝ :=
  gridClippedTotalError (m g) U ε (pseudoUserGridCounts Γ g cap)

lemma pseudoUserGridError_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) (g : Fin G) (cap : ℕ) :
    pseudoUserGridError m U ε Γ g cap =
      gridClippedTotalError (m g) U ε (pseudoUserGridCounts Γ g cap) := by
  unfold pseudoUserGridError; rfl

/-- Minimum worst-case grid error `overline{E}_g` achieved over integer uniform caps in
`[Γ_{g,\star}, Γ_g^\star]` (`eq:tkde1`, `alg-clip.tex:171`). -/
noncomputable def postPseudoMinGridError {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) (g : Fin G) : ℝ :=
  (Finset.Icc (activeMinContrib Γ g) (singleMaxContrib (Γ g))).inf'
    (Finset.nonempty_Icc.mpr (activeMinContrib_le_singleMaxContrib Γ g))
    (pseudoUserGridError m U ε Γ g)

lemma postPseudoMinGridError_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) (g : Fin G) :
    postPseudoMinGridError m U ε Γ g =
      (Finset.Icc (activeMinContrib Γ g) (singleMaxContrib (Γ g))).inf'
        (Finset.nonempty_Icc.mpr (activeMinContrib_le_singleMaxContrib Γ g))
        (pseudoUserGridError m U ε Γ g) := by
  unfold postPseudoMinGridError; rfl

/-- Overall maximum post-clipping worst-case error `overline{E}_ε = max_g overline{E}_g`
(`alg-clip.tex:175`), equal to `0` when `G = 0`. -/
noncomputable def postPseudoMaxError {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) : ℝ :=
  if h : (Finset.univ : Finset (Fin G)).Nonempty then
    Finset.univ.sup' h (postPseudoMinGridError m U ε Γ)
  else 0

lemma postPseudoMaxError_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) :
    postPseudoMaxError m U ε Γ =
      if h : (Finset.univ : Finset (Fin G)).Nonempty then
        Finset.univ.sup' h (postPseudoMinGridError m U ε Γ)
      else 0 := by
  unfold postPseudoMaxError; rfl

/-- Post-clipping never increases a grid's worst-case error (`overline{E}_g ≤ E_g^{post}`),
attained via `cap = singleMaxContrib (Γ g)`. -/
theorem postPseudoMinGridError_le_post {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) (g : Fin G) :
    postPseudoMinGridError m U ε Γ g ≤ gridClippedTotalError (m g) U ε (Γ g) := by
  have hmem : singleMaxContrib (Γ g) ∈
      Finset.Icc (activeMinContrib Γ g) (singleMaxContrib (Γ g)) :=
    Finset.mem_Icc.mpr ⟨activeMinContrib_le_singleMaxContrib Γ g, le_rfl⟩
  calc
    postPseudoMinGridError m U ε Γ g
        ≤ pseudoUserGridError m U ε Γ g (singleMaxContrib (Γ g)) := by
      rw [postPseudoMinGridError_def]
      exact Finset.inf'_le (pseudoUserGridError m U ε Γ g) hmem
    _ = gridClippedTotalError (m g) U ε (Γ g) := by
      rw [pseudoUserGridError_def, pseudoUserGridCounts_singleMaxContrib]

/-- Post-clipping never increases the overall worst-case error (`overline{E}_ε ≤ E^{post}`). -/
theorem postPseudoMaxError_le {G L : ℕ} (m : Fin G → Fin L → ℕ) (U ε : ℝ)
    (Γ : Fin G → Fin L → ℕ) :
    postPseudoMaxError m U ε Γ ≤ maxClippedTotalError m U ε Γ := by
  rw [postPseudoMaxError_def]
  split_ifs with hne
  · refine Finset.sup'_le hne _ fun g _ ↦ ?_
    exact (postPseudoMinGridError_le_post m U ε Γ g).trans
      (gridClippedTotalError_le_maxClippedTotalError m U ε Γ g)
  · rw [maxClippedTotalError_def, dite_eq_right (by simpa using hne)]

/-- Strict post-clipping improvement witness (`alg-clip.tex:158-177`): on `G = 1, L = 4`,
`m 0 = ![1, 1, 1, 4]`, `U = 1`, `ε = 1 / 2`, `E = maxBaselineError m 1 (1 / 2) = 160 / 49`,
`Clip-User` halts immediately (`Γ = m`), whereas uniform pseudo-user cap `cap = 1 ∈ [1, 4]`
achieves `475 / 196 < 160 / 49`, so `postPseudoMaxError < maxClippedTotalError = E`. -/
theorem strict_postPseudo_witness :
    let m : Fin 1 → Fin 4 → ℕ := ![ ![1, 1, 1, 4] ]
    let U : ℝ := 1
    let ε : ℝ := 1 / 2
    let E : ℝ := maxBaselineError m U ε
    let Γ := clipUserCounts m U ε E
    E = 160 / 49 ∧
      Γ = m ∧
      pseudoUserGridError m U ε Γ 0 1 = 475 / 196 ∧
      postPseudoMaxError m U ε Γ ≤ 475 / 196 ∧
      postPseudoMaxError m U ε Γ < maxClippedTotalError m U ε Γ := by
  intro m U ε E Γ
  have hE0 : gridBaselineError m U ε 0 = 160 / 49 := by
    have hm0 : 0 < singleTotalSamples (m 0) := by rw [singleTotalSamples_def]; decide
    have htot : singleTotalSamples (m 0) = 7 := by rw [singleTotalSamples_def]; decide
    have hmax : singleMaxContrib (m 0) = 4 := by rw [singleMaxContrib_def]; decide
    rw [gridBaselineError_eval m zero_le_one ε 0 hm0, htot, hmax]
    norm_num [U, ε]
  have hE_eq : E = 160 / 49 := by
    refine le_antisymm ?_ ?_
    · rw [show E = maxBaselineError m U ε from rfl, maxBaselineError_def]
      refine maxClippedTotalError_le_of_forall (by decide) fun g ↦ ?_
      obtain rfl : g = 0 := Subsingleton.elim g 0
      rw [← gridBaselineError_def, hE0]
    · rw [← hE0]; exact gridBaselineError_le_maxBaselineError m U ε 0
  have hpost00 : postSuppressError m U ε m 0 0 = 578 / 147 := by
    rw [postSuppressError_def]
    have hK_pos : 0 < singleTotalSamples (suppressUser m 0 0 0) := by
      rw [singleTotalSamples_def]; decide
    have hN_tot : singleTotalSamples (m 0) = 7 := by rw [singleTotalSamples_def]; decide
    have hK_tot : singleTotalSamples (suppressUser m 0 0 0) = 6 := by
      rw [singleTotalSamples_def]; decide
    have hK_max : singleMaxContrib (suppressUser m 0 0 0) = 4 := by
      rw [singleMaxContrib_def]; decide
    rw [gridClippedTotalError_eval_of_lt (m 0) (suppressUser m 0 0 0) zero_le_one ε
      (suppressUser_le m 0 0 0) hK_pos (by omega), hN_tot, hK_tot, hK_max]
    norm_num [U, ε]
  have hstep1 : clipUserStep m U ε E m = none := by
    obtain ⟨hmax, hℓ_mem, hℓ_min⟩ := zero_is_min_topActiveUsers m
      (by rw [activeGrids_def]; decide) (by simp_rw [activeGrids_def]; decide)
    have hcand : (candidateGrids m 0).Nonempty := ⟨0, by
      rw [mem_candidateGrids_iff, activeUsers_def]; decide⟩
    refine clipUserStep_eq_none_of_lt m U ε E m hmax hℓ_mem hℓ_min hcand fun g _ ↦ ?_
    obtain rfl : g = 0 := Subsingleton.elim g 0
    rw [hE_eq, hpost00]; norm_num
  have hΓ_eq : Γ = m := by rw [show Γ = clipUserCounts m U ε E from rfl,
    clipUserCounts_def, clipUserLoop_none m U ε E m hstep1]
  have hpseudo : pseudoUserGridError m U ε Γ 0 1 = 475 / 196 := by
    rw [pseudoUserGridError_def, hΓ_eq]
    have hle : ∀ ℓ, pseudoUserGridCounts m 0 1 ℓ ≤ m 0 ℓ := fun ℓ ↦ by
      rw [pseudoUserGridCounts_apply]; exact min_le_right _ _
    have hK_pos : 0 < singleTotalSamples (pseudoUserGridCounts m 0 1) := by
      rw [singleTotalSamples_def]; simp_rw [pseudoUserGridCounts_apply]; decide
    have hN_tot : singleTotalSamples (m 0) = 7 := by rw [singleTotalSamples_def]; decide
    have hK_tot : singleTotalSamples (pseudoUserGridCounts m 0 1) = 4 := by
      rw [singleTotalSamples_def]; simp_rw [pseudoUserGridCounts_apply]; decide
    have hK_max : singleMaxContrib (pseudoUserGridCounts m 0 1) = 1 := by
      rw [singleMaxContrib_def]
      simp_rw [show pseudoUserGridCounts m 0 1 = fun ℓ ↦ min 1 (m 0 ℓ) from
        funext (pseudoUserGridCounts_apply m 0 1)]
      decide
    rw [gridClippedTotalError_eval_of_lt (m 0) (pseudoUserGridCounts m 0 1) zero_le_one ε
      hle hK_pos (by omega), hN_tot, hK_tot, hK_max]
    norm_num [U, ε]
  have hmin_le : postPseudoMaxError m U ε Γ ≤ 475 / 196 := by
    have hmem : (1 : ℕ) ∈ Finset.Icc (activeMinContrib Γ 0) (singleMaxContrib (Γ 0)) := by
      rw [hΓ_eq, Finset.mem_Icc, activeMinContrib_def, singleMaxContrib_def, activeUsers_def]
      constructor <;> decide
    have hle0 : postPseudoMinGridError m U ε Γ 0 ≤ 475 / 196 := by
      rw [postPseudoMinGridError_def, ← hpseudo]
      exact Finset.inf'_le (pseudoUserGridError m U ε Γ 0) hmem
    rw [postPseudoMaxError_def, dite_eq_left ⟨0, Finset.mem_univ 0⟩]
    refine Finset.sup'_le ⟨0, Finset.mem_univ 0⟩ _ fun g _ ↦ ?_
    obtain rfl : g = 0 := Subsingleton.elim g 0
    exact hle0
  have hmax_post : maxClippedTotalError m U ε Γ = 160 / 49 := by
    rw [hΓ_eq, ← maxBaselineError_def]; exact hE_eq
  exact ⟨hE_eq, hΓ_eq, hpseudo, hmin_le, lt_of_le_of_lt hmin_le (by rw [hmax_post]; norm_num)⟩

/-- Joint non-vacuity witness for `alg-clip.tex`: on `m = ![ ![1, 3, 3, 3], ![1, 0, 0, 0] ]`,
`U = 1`, `ε = 1`, `E = maxBaselineError m 1 1`, there exist distinct neighboring datasets `D₁ ≠ D₂`
such that `clipPostMechanism` is `(clipUserK m 1 1 E) * 1`-DP with strict privacy gain
`0 < clipUserK < 2`, positive samples in every grid,
`postPseudoMaxError ≤ maxClippedTotalError ≤ E`, and `eq:eg` holds at `D₁`. -/
theorem nonvacuity_clipUserAlgorithm :
    let m : Fin 2 → Fin 4 → ℕ := ![ ![1, 3, 3, 3], ![1, 0, 0, 0] ]
    let U : ℝ := 1
    let ε : ℝ := 1
    let E : ℝ := maxBaselineError m U ε
    let Γ := clipUserCounts m U ε E
    ∃ D₁ D₂ : Dataset m U,
      D₁ ≠ D₂ ∧ UserNeighbors D₁ D₂ ∧
      0 < clipUserK m U ε E ∧ clipUserK m U ε E < maxUserGrids m ∧
      (∀ g : Fin 2, 0 < singleTotalSamples (Γ g)) ∧
      IsUserDP (clipPostMechanism m U ε Γ) ((clipUserK m U ε E : ℝ) * ε) ∧
      postPseudoMaxError m U ε Γ ≤ maxClippedTotalError m U ε Γ ∧
      maxClippedTotalError m U ε Γ ≤ E ∧
      gridClippedTotalError (m 0) U ε (Γ 0) =
        sSup { r : ℝ | ∃ D' : GridDataset (m 0) U,
          r = |singleMean D' - singleClippedMean (Γ 0) D'| } +
        sSup { r : ℝ | ∃ D' : GridDataset (m 0) U,
          r = |singleVar D' - singleClippedVar (Γ 0) D'| } +
        ∫ x : Fin 2 → ℝ,
          l1Norm (x - ![singleClippedMean (Γ 0) (D₁.toGrid 0),
            singleClippedVar (Γ 0) (D₁.toGrid 0)]) ∂gridClipMechanism (Γ 0) ε (D₁.toGrid 0) := by
  intro m U ε E Γ
  let D₁ : Dataset m U :=
    { samples := fun _ _ _ ↦ 0
      mem_Icc := fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩ }
  let D₂ : Dataset m U :=
    { samples := fun g ℓ j ↦ if ℓ = 0 then 1 else 0
      mem_Icc := fun g ℓ j ↦ by split_ifs <;> norm_num }
  have hne : D₁ ≠ D₂ := fun hEq ↦ by
    have h0 : D₁.samples 0 0 ⟨0, by decide⟩ = D₂.samples 0 0 ⟨0, by decide⟩ :=
      congrFun (congrFun (congrFun (congrArg Dataset.samples hEq) 0) 0) ⟨0, by decide⟩
    dsimp only [D₁, D₂] at h0
    rw [ite_eq_left rfl] at h0
    linarith
  have hN : UserNeighbors D₁ D₂ := (userNeighbors_iff D₁ D₂).mpr ⟨0, (userDiffersAt_iff D₁ D₂ 0).mpr
    fun g ℓ hℓ ↦ by funext j; dsimp only [D₁, D₂]; rw [ite_eq_right hℓ]⟩
  obtain ⟨_, hΓ, hK_pos, hK_lt⟩ := strict_privacy_gain_witness
  have hprop := prop_alg m U zero_lt_one
  refine ⟨D₁, D₂, hne, hN, hK_pos, hK_lt, fun g ↦ ?_, hprop.1,
    postPseudoMaxError_le m U ε Γ, hprop.2.2,
    gridClippedTotalError_eq_eg (m 0) U zero_lt_one (Γ 0) (D₁.toGrid 0)⟩
  rw [show Γ = clipUserCounts m U ε E from rfl, hΓ, singleTotalSamples_def]
  fin_cases g <;> decide

end

end Papers.arxiv_2405_06261
