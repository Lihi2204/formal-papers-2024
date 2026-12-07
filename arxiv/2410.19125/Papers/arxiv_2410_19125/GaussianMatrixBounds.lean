module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renat Sergazinov, Armeen Taeb, Irina
   Gaynanova, "A spectral method for multi-view subspace learning using the product of
   projections", arXiv:2410.19125 (v2), https://arxiv.org/abs/2410.19125. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2410_19125.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic
import TauCeti.Probability.Moments.SubGaussian.Matrix

/-!
# Gaussian Random Matrix Bounds and Truncated-SVD Perturbation

Bridges between entrywise i.i.d. Gaussian matrices (`HasIIDGaussianEntries`), Mathlib's
sub-Gaussian MGF API (`HasSubgaussianMGF`), and `TauCeti.Probability.scaledGaussianMatrix`,
together with the operator-norm concentration bound (`lemma:gaussian_concentration`),
orthonormal-projection invariance (`lemma:linear_algebra`), the exact column-subspace
characterization of `Matrix.truncatedSVD`, and the deterministic and probabilistic truncated-SVD
subspace perturbation bounds (`lemma:probab`) for `arXiv:2410.19125v2`.

## Main declarations

* `Papers.«arxiv-2410.19125».hasSubgaussianMGF_of_hasLaw_gaussianReal`:
  centered Gaussian variables satisfy `HasSubgaussianMGF` with variance proxy `τ^2`.
* `Papers.«arxiv-2410.19125».hasLaw_scaledGaussianMatrix_of_hasIIDGaussianEntries`,
  `Papers.«arxiv-2410.19125».hasIIDGaussianEntries_of_hasLaw_scaledGaussianMatrix`:
  equivalence between `HasIIDGaussianEntries` and `HasLaw _ (scaledGaussianMatrix d₁ d₂ τ)`.
* `Papers.«arxiv-2410.19125».gaussian_matrix_tail_bound`,
  `Papers.«arxiv-2410.19125».lemma_gaussian_concentration`:
  operator-norm concentration for i.i.d. Gaussian matrices (standard deviation `τ`).
* `Papers.«arxiv-2410.19125».hasIIDGaussianEntries_mul_right`,
  `Papers.«arxiv-2410.19125».hasIIDGaussianEntries_transpose_mul`,
  `Papers.«arxiv-2410.19125».lemma_linear_algebra`:
  right and left orthonormal-column projections preserve i.i.d. Gaussian laws.
* `Papers.«arxiv-2410.19125».truncatedSVDLeftBasis`,
  `Papers.«arxiv-2410.19125».truncatedSVDRightBasis`,
  `Papers.«arxiv-2410.19125».truncatedSVD_colSubspace_basis`:
  exact top-`min rhat Y.rank` singular bases for `Matrix.truncatedSVD Y rhat`.
* `Papers.«arxiv-2410.19125».deterministic_truncatedSVD_proj_bound`:
  deterministic Cai–Zhang-style perturbation bound for `Matrix.truncatedSVD (X + Z) rhat`.
* `Papers.«arxiv-2410.19125».lemma_probab_exact_general`,
  `Papers.«arxiv-2410.19125».lemma_probab_exact_min`,
  `Papers.«arxiv-2410.19125».lemma_probab_overest_general`,
  `Papers.«arxiv-2410.19125».lemma_probab_overest_min`,
  `Papers.«arxiv-2410.19125».lemma_probab_exact_of_le`,
  `Papers.«arxiv-2410.19125».lemma_probab_overest_of_le`,
  `Papers.«arxiv-2410.19125».exists_goodEvent_probab`,
  `Papers.«arxiv-2410.19125».exists_goodEvent_probab_of_le`:
  probabilistic subspace estimation bounds (`lemma:probab`).

## Source correspondence

* `supplement1_technical_details_v0_arxiv_R1.tex`
  (Lemmas `lemma:gaussian_concentration`, `lemma:linear_algebra`, `lemma:probab`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2410_19125

section GaussianSubgaussianAndLaw

/-- A centered real Gaussian random variable with standard deviation `τ` (variance `τ^2`)
satisfies `HasSubgaussianMGF` with variance proxy `τ^2`. -/
theorem hasSubgaussianMGF_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {τ : ℝ}
    (hX : HasLaw X (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) μ) :
    HasSubgaussianMGF X ⟨τ ^ 2, sq_nonneg τ⟩ μ where
  integrable_exp_mul t := hX.integrable_comp (integrable_exp_mul_gaussianReal t)
  mgf_le t := by rw [mgf_gaussianReal hX t, zero_mul, zero_add]

private lemma measurePreserving_entry_scaledGaussianMatrix (d₁ d₂ : ℕ) (τ : ℝ) :
    MeasurePreserving
      (fun G : Matrix (Fin d₁) (Fin d₂) ℝ ↦ fun p : Fin d₁ × Fin d₂ ↦ G p.1 p.2)
      (TauCeti.Probability.scaledGaussianMatrix d₁ d₂ τ)
      (Measure.pi fun _ : Fin d₁ × Fin d₂ ↦ gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) := by
  have hmeas_entry :
      Measurable (fun G : Matrix (Fin d₁) (Fin d₂) ℝ ↦ fun p : Fin d₁ × Fin d₂ ↦ G p.1 p.2) :=
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hmeas_smul : Measurable (fun G : Matrix (Fin d₁) (Fin d₂) ℝ ↦ τ • G) :=
    (continuous_const_smul τ).measurable
  refine ⟨hmeas_entry, ?_⟩
  rw [TauCeti.Probability.scaledGaussianMatrix_def, Measure.map_map hmeas_entry hmeas_smul]
  have hcomp :
      ((fun G : Matrix (Fin d₁) (Fin d₂) ℝ ↦ fun p : Fin d₁ × Fin d₂ ↦ G p.1 p.2) ∘
          fun G : Matrix (Fin d₁) (Fin d₂) ℝ ↦ τ • G) =
        (fun x : Fin d₁ × Fin d₂ → ℝ ↦ fun p ↦ τ * x p) ∘
          (fun G : Matrix (Fin d₁) (Fin d₂) ℝ ↦ fun p : Fin d₁ × Fin d₂ ↦ G p.1 p.2) :=
    rfl
  have hmeas_mul : Measurable (fun (x : Fin d₁ × Fin d₂ → ℝ) (p : Fin d₁ × Fin d₂) ↦ τ * x p) :=
    measurable_pi_iff.mpr fun p ↦ measurable_const.mul (measurable_pi_apply p)
  rw [hcomp, ← Measure.map_map hmeas_mul
    (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix d₁ d₂).measurable,
    (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix d₁ d₂).map_eq]
  have hmap_pi := Measure.pi_map_pi (μ := fun _ : Fin d₁ × Fin d₂ ↦ gaussianReal 0 1)
    (f := fun _ x ↦ τ * x) (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)
  rw [hmap_pi]
  congr 1
  funext _
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  rfl

private lemma measurePreserving_of_pi_scaledGaussianMatrix (d₁ d₂ : ℕ) (τ : ℝ) :
    MeasurePreserving (fun x : Fin d₁ × Fin d₂ → ℝ ↦ Matrix.of fun i j ↦ x (i, j))
      (Measure.pi fun _ : Fin d₁ × Fin d₂ ↦ gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩)
      (TauCeti.Probability.scaledGaussianMatrix d₁ d₂ τ) := by
  let e : Matrix (Fin d₁) (Fin d₂) ℝ ≃ᵐ (Fin d₁ × Fin d₂ → ℝ) :=
    { toFun := fun G p ↦ G p.1 p.2
      invFun := fun x ↦ Matrix.of fun i j ↦ x (i, j)
      left_inv := fun G ↦ by ext i j; rfl
      right_inv := fun x ↦ by ext ⟨i, j⟩; rfl
      measurable_toFun := measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
      measurable_invFun := by
        change Measurable fun x : Fin d₁ × Fin d₂ → ℝ ↦ Matrix.of fun i j ↦ x (i, j)
        fun_prop }
  exact (measurePreserving_entry_scaledGaussianMatrix d₁ d₂ τ).symm e

/-- A random matrix with `HasIIDGaussianEntries μ Z τ` has law `scaledGaussianMatrix d₁ d₂ τ`. -/
theorem hasLaw_scaledGaussianMatrix_of_hasIIDGaussianEntries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d₁ d₂ : ℕ}
    {Z : Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {τ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z τ) :
    HasLaw Z (TauCeti.Probability.scaledGaussianMatrix d₁ d₂ τ) μ := by
  rcases (hasIIDGaussianEntries_def μ Z τ).mp hZ with ⟨hind, hentry⟩
  have hpi :
      HasLaw (fun ω (p : Fin d₁ × Fin d₂) ↦ Z ω p.1 p.2)
        (Measure.pi fun _ : Fin d₁ × Fin d₂ ↦ gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) μ :=
    hind.hasLaw_pi fun p ↦ hentry p.1 p.2
  have hcomp := (measurePreserving_of_pi_scaledGaussianMatrix d₁ d₂ τ).comp_hasLaw hpi
  have heq :
      ((fun x : Fin d₁ × Fin d₂ → ℝ ↦ Matrix.of fun i j ↦ x (i, j)) ∘
        fun ω (p : Fin d₁ × Fin d₂) ↦ Z ω p.1 p.2) = Z := by
    funext ω
    ext i j
    rfl
  rwa [heq] at hcomp

/-- Conversely, a random matrix with law `scaledGaussianMatrix d₁ d₂ τ` satisfies
`HasIIDGaussianEntries`. -/
theorem hasIIDGaussianEntries_of_hasLaw_scaledGaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d₁ d₂ : ℕ} {Z : Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {τ : ℝ}
    (hZ : HasLaw Z (TauCeti.Probability.scaledGaussianMatrix d₁ d₂ τ) μ) :
    HasIIDGaussianEntries μ Z τ := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  have : IsProbabilityMeasure (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) :=
    instIsProbabilityMeasureGaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩
  have hpi :
      HasLaw (fun ω (p : Fin d₁ × Fin d₂) ↦ Z ω p.1 p.2)
        (Measure.pi fun _ : Fin d₁ × Fin d₂ ↦ gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) μ :=
    (measurePreserving_entry_scaledGaussianMatrix d₁ d₂ τ).fun_comp_hasLaw hZ
  have hentry :
      ∀ p : Fin d₁ × Fin d₂,
        HasLaw (fun ω ↦ Z ω p.1 p.2) (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) μ :=
    fun p ↦ (measurePreserving_eval _ p).fun_comp_hasLaw hpi
  exact (hasIIDGaussianEntries_def μ Z τ).mpr
    ⟨(iIndepFun_iff_hasLaw_pi_pi hentry).mpr hpi, fun i j ↦ hentry (i, j)⟩

end GaussianSubgaussianAndLaw

section GaussianConcentration

/-- Sub-Gaussian operator-norm tail bound for an i.i.d. Gaussian matrix with standard deviation
`τ`. -/
theorem gaussian_matrix_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d₁ d₂ : ℕ} {Z : Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {τ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z τ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * |τ| * (Real.sqrt d₁ + Real.sqrt d₂ + t) < Matrix.spectralNorm (Z ω)} ≤
      2 * Real.exp (-(t ^ 2)) := by
  rcases (hasIIDGaussianEntries_def μ Z τ).mp hZ with ⟨hind, hentry⟩
  let K : ℝ≥0 := ⟨|τ|, abs_nonneg τ⟩
  have hKsq : K ^ 2 = ⟨τ ^ 2, sq_nonneg τ⟩ :=
    NNReal.eq (by rw [NNReal.coe_pow]; exact sq_abs τ)
  have hsub : ∀ i j, HasSubgaussianMGF (fun ω ↦ Z ω i j) (K ^ 2) μ := fun i j ↦ by
    rw [hKsq]
    exact hasSubgaussianMGF_of_hasLaw_gaussianReal (hentry i j)
  have htail := hind.measureReal_matrix_l2_opNorm_gt_le hsub ht
  have hKcoe : (K : ℝ) = |τ| := rfl
  simp only [Fintype.card_fin, hKcoe] at htail
  simpa only [Matrix.spectralNorm_eq_l2OpNorm] using htail

private lemma aemeasurable_of_hasIIDGaussianEntries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d₁ d₂ : ℕ} {Z : Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {τ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z τ) :
    AEMeasurable Z μ :=
  aemeasurable_pi_iff.mpr fun i ↦
    aemeasurable_pi_iff.mpr fun j ↦ (((hasIIDGaussianEntries_def μ Z τ).mp hZ).2 i j).aemeasurable

private lemma continuous_spectralNorm (d₁ d₂ : ℕ) :
    Continuous (Matrix.spectralNorm : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) := by
  let φ : Matrix (Fin d₁) (Fin d₂) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₁)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  change Continuous fun A : Matrix (Fin d₁) (Fin d₂) ℝ ↦ ‖φ A‖
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)

private lemma nullMeasurableSet_spectralNorm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d₁ d₂ : ℕ} {Z : Ω → Matrix (Fin d₁) (Fin d₂) ℝ}
    (hZ : AEMeasurable Z μ) (c : ℝ) :
    NullMeasurableSet {ω | Matrix.spectralNorm (Z ω) ≤ c} μ :=
  ((continuous_spectralNorm d₁ d₂).measurable.comp_aemeasurable hZ).nullMeasurable
    measurableSet_Iic

private lemma nullMeasurableSet_spectralNorm_gt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d₁ d₂ : ℕ} {Z : Ω → Matrix (Fin d₁) (Fin d₂) ℝ}
    (hZ : AEMeasurable Z μ) (c : ℝ) :
    NullMeasurableSet {ω | c < Matrix.spectralNorm (Z ω)} μ :=
  ((continuous_spectralNorm d₁ d₂).measurable.comp_aemeasurable hZ).nullMeasurable
    measurableSet_Ioi

/-- Lemma `lemma:gaussian_concentration` (`supplement1_technical_details_v0_arxiv_R1.tex:147-149`,
repaired to standard deviation `τ`): for `Z` with i.i.d. `N(0, τ^2)` entries,
`‖Z‖₂ ≤ 24 |τ| (√d₁ + √d₂)` holds with probability strictly greater than
`1 - 2 exp (-max d₁ d₂)`. -/
theorem lemma_gaussian_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d₁ d₂ : ℕ} {Z : Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {τ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z τ) :
    1 - 2 * Real.exp (-(max d₁ d₂ : ℝ)) <
      μ.real {ω |
        Matrix.spectralNorm (Z ω) ≤ 24 * |τ| * (Real.sqrt d₁ + Real.sqrt d₂)} := by
  by_cases h0 : d₁ = 0 ∨ d₂ = 0
  · have huniv :
        {ω | Matrix.spectralNorm (Z ω) ≤ 24 * |τ| * (Real.sqrt d₁ + Real.sqrt d₂)} =
          Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hZ0 : Z ω = 0 := by
        ext i j
        rcases h0 with rfl | rfl
        · exact Fin.elim0 i
        · exact Fin.elim0 j
      rw [hZ0, Matrix.spectralNorm_zero]
      positivity
    rw [huniv, probReal_univ]
    linarith [Real.exp_pos (-(max d₁ d₂ : ℝ))]
  · have hd₁ : 1 ≤ d₁ := Nat.one_le_iff_ne_zero.mpr (fun h ↦ h0 (Or.inl h))
    have hd₂ : 1 ≤ d₂ := Nat.one_le_iff_ne_zero.mpr (fun h ↦ h0 (Or.inr h))
    let m : ℝ := max (d₁ : ℝ) (d₂ : ℝ)
    have hm_pos : 0 < m := lt_max_of_lt_left (Nat.cast_pos.mpr hd₁)
    let t : ℝ := Real.sqrt (2 * m)
    have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
    have ht_sq : t ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
    have ht_le : t ≤ 2 * (Real.sqrt d₁ + Real.sqrt d₂) := by
      refine (sq_le_sq₀ ht_nonneg (by positivity)).mp ?_
      rw [ht_sq]
      have hm_le : m ≤ (d₁ : ℝ) + d₂ :=
        max_le (le_add_of_nonneg_right (Nat.cast_nonneg d₂))
          (le_add_of_nonneg_left (Nat.cast_nonneg d₁))
      have hsq₁ : Real.sqrt d₁ ^ 2 = d₁ := Real.sq_sqrt (Nat.cast_nonneg d₁)
      have hsq₂ : Real.sqrt d₂ ^ 2 = d₂ := Real.sq_sqrt (Nat.cast_nonneg d₂)
      nlinarith [mul_nonneg (Real.sqrt_nonneg d₁) (Real.sqrt_nonneg d₂)]
    have htail := gaussian_matrix_tail_bound hZ ht_nonneg
    have hsub :
        {ω | 24 * |τ| * (Real.sqrt d₁ + Real.sqrt d₂) < Matrix.spectralNorm (Z ω)} ⊆
          {ω | 8 * |τ| * (Real.sqrt d₁ + Real.sqrt d₂ + t) < Matrix.spectralNorm (Z ω)} := by
      intro ω hω
      have hmul :
          8 * |τ| * (Real.sqrt d₁ + Real.sqrt d₂ + t) ≤
            24 * |τ| * (Real.sqrt d₁ + Real.sqrt d₂) := by
        nlinarith [abs_nonneg τ]
      exact lt_of_le_of_lt hmul hω
    have hgt_le :
        μ.real {ω | 24 * |τ| * (Real.sqrt d₁ + Real.sqrt d₂) < Matrix.spectralNorm (Z ω)} ≤
          2 * Real.exp (-(t ^ 2)) :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans htail
    have hexp_lt : 2 * Real.exp (-(t ^ 2)) < 2 * Real.exp (-m) := by
      rw [ht_sq]
      gcongr
      linarith
    have hcompl :
        {ω | 24 * |τ| * (Real.sqrt d₁ + Real.sqrt d₂) < Matrix.spectralNorm (Z ω)}ᶜ =
          {ω | Matrix.spectralNorm (Z ω) ≤ 24 * |τ| * (Real.sqrt d₁ + Real.sqrt d₂)} := by
      ext ω
      simp [not_lt]
    have hadd := measureReal_add_measureReal_compl₀
      (nullMeasurableSet_spectralNorm_gt (aemeasurable_of_hasIIDGaussianEntries hZ)
        (24 * |τ| * (Real.sqrt d₁ + Real.sqrt d₂)))
    rw [hcompl, probReal_univ] at hadd
    linarith [hgt_le, hexp_lt]

end GaussianConcentration

section LinearAlgebraInvariance

private lemma measurePreserving_mul_right_scaledGaussianMatrix {d₁ d₂ t : ℕ} (τ : ℝ)
    {V : Matrix (Fin d₂) (Fin t) ℝ} (hV : V.IsOrthonormalCols) :
    MeasurePreserving (fun G : Matrix (Fin d₁) (Fin d₂) ℝ ↦ G * V)
      (TauCeti.Probability.scaledGaussianMatrix d₁ d₂ τ)
      (TauCeti.Probability.scaledGaussianMatrix d₁ t τ) := by
  have hmeas : Measurable (fun G : Matrix (Fin d₁) (Fin d₂) ℝ ↦ G * V) :=
    (continuous_id.matrix_mul continuous_const).measurable
  refine ⟨hmeas, ?_⟩
  have hcomm :
      (fun G : Matrix (Fin d₁) (Fin d₂) ℝ ↦ G * V) ∘ (fun G ↦ τ • G) =
        (fun G : Matrix (Fin d₁) (Fin t) ℝ ↦ τ • G) ∘ (fun G ↦ G * V) := by
    funext G
    simp [Matrix.smul_mul]
  rw [TauCeti.Probability.scaledGaussianMatrix_def, TauCeti.Probability.scaledGaussianMatrix_def,
    Measure.map_map hmeas (continuous_const_smul τ).measurable, hcomm,
    ← Measure.map_map (continuous_const_smul τ).measurable
      (TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix
        (Matrix.isOrthonormalCols_iff.mp hV)).measurable,
    (TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix
      (Matrix.isOrthonormalCols_iff.mp hV)).map_eq]

/-- Right multiplication of an i.i.d. Gaussian matrix by an orthonormal-column matrix `V`
preserves the i.i.d. Gaussian entry distribution (`lemma:linear_algebra`, right part). -/
theorem hasIIDGaussianEntries_mul_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d₁ d₂ t : ℕ} {Z : Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {τ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z τ) {V : Matrix (Fin d₂) (Fin t) ℝ}
    (hV : V.IsOrthonormalCols) :
    HasIIDGaussianEntries μ (fun ω ↦ Z ω * V) τ :=
  hasIIDGaussianEntries_of_hasLaw_scaledGaussianMatrix
    ((measurePreserving_mul_right_scaledGaussianMatrix τ hV).fun_comp_hasLaw
      (hasLaw_scaledGaussianMatrix_of_hasIIDGaussianEntries hZ))

private lemma hasIIDGaussianEntries_transpose {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d₁ d₂ : ℕ} {Z : Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {τ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z τ) :
    HasIIDGaussianEntries μ (fun ω ↦ (Z ω)ᵀ) τ := by
  rcases (hasIIDGaussianEntries_def μ Z τ).mp hZ with ⟨hind, hentry⟩
  refine (hasIIDGaussianEntries_def μ (fun ω ↦ (Z ω)ᵀ) τ).mpr ⟨?_, fun i j ↦ hentry j i⟩
  have hswap :
      (fun p : Fin d₂ × Fin d₁ ↦ fun ω ↦ (Z ω)ᵀ p.1 p.2) =
        (fun p : Fin d₂ × Fin d₁ ↦
          (fun q : Fin d₁ × Fin d₂ ↦ fun ω ↦ Z ω q.1 q.2)
            (Equiv.prodComm (Fin d₂) (Fin d₁) p)) := by
    funext p ω
    rfl
  rw [hswap]
  exact hind.precomp (Equiv.prodComm (Fin d₂) (Fin d₁)).injective

/-- Left multiplication of `Zᵀ` by an orthonormal-column matrix `U` (equivalently `(Uᵀ * Z)ᵀ`)
preserves the i.i.d. Gaussian entry distribution (`lemma:linear_algebra`, left part). -/
theorem hasIIDGaussianEntries_transpose_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d₁ d₂ t : ℕ} {Z : Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {τ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z τ) {U : Matrix (Fin d₁) (Fin t) ℝ}
    (hU : U.IsOrthonormalCols) :
    HasIIDGaussianEntries μ (fun ω ↦ (Z ω)ᵀ * U) τ :=
  hasIIDGaussianEntries_mul_right (hasIIDGaussianEntries_transpose hZ) hU

/-- Combined Lemma `lemma:linear_algebra` (`supplement1_technical_details_v0_arxiv_R1.tex:151-153`):
for `Z` with i.i.d. `N(0, τ^2)` entries and orthonormal-column matrices `U, V` (which also entail
`t ≤ min d₁ d₂`), both `Z * V` and `Zᵀ * U` have i.i.d. `N(0, τ^2)` entries. -/
theorem lemma_linear_algebra {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d₁ d₂ t : ℕ} {Z : Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {τ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z τ)
    {U : Matrix (Fin d₁) (Fin t) ℝ} (hU : U.IsOrthonormalCols)
    {V : Matrix (Fin d₂) (Fin t) ℝ} (hV : V.IsOrthonormalCols) :
    HasIIDGaussianEntries μ (fun ω ↦ Z ω * V) τ ∧
      HasIIDGaussianEntries μ (fun ω ↦ (Z ω)ᵀ * U) τ :=
  ⟨hasIIDGaussianEntries_mul_right hZ hV, hasIIDGaussianEntries_transpose_mul hZ hU⟩

end LinearAlgebraInvariance

section TruncatedSVDBasisAndPerturbation

private lemma toEuclideanLin_ofLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private lemma mul_toEuclideanLin_eq {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma one_toEuclideanLin_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin x = x := by
  ext i
  exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma inner_toEuclideanLin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma toEuclideanLin_transpose_eq_adjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
  have hconj : Aᵀ = Aᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

/-- Top-`min rhat Y.rank` left singular vectors of `Y : Matrix (Fin n) (Fin p) ℝ`, arranged as
columns of an `n × min rhat Y.rank` matrix. -/
def truncatedSVDLeftBasis {n p : ℕ} (Y : Matrix (Fin n) (Fin p) ℝ) (rhat : ℕ) :
    Matrix (Fin n) (Fin (min rhat Y.rank)) ℝ :=
  Matrix.of fun i j ↦
    (Y.toEuclideanLin.leftSingularVector
      ⟨j.1, lt_of_lt_of_le j.2 ((min_le_right rhat Y.rank).trans
        ((Matrix.rank_le_width Y).trans_eq finrank_euclideanSpace_fin.symm))⟩).ofLp i

theorem truncatedSVDLeftBasis_def {n p : ℕ} (Y : Matrix (Fin n) (Fin p) ℝ) (rhat : ℕ) :
    truncatedSVDLeftBasis Y rhat =
      Matrix.of fun i j ↦
        (Y.toEuclideanLin.leftSingularVector
          ⟨j.1, lt_of_lt_of_le j.2 ((min_le_right rhat Y.rank).trans
            ((Matrix.rank_le_width Y).trans_eq finrank_euclideanSpace_fin.symm))⟩).ofLp i := by
  rfl

/-- Top-`min rhat Y.rank` right singular vectors of `Y : Matrix (Fin n) (Fin p) ℝ`, arranged as
columns of a `p × min rhat Y.rank` matrix. -/
def truncatedSVDRightBasis {n p : ℕ} (Y : Matrix (Fin n) (Fin p) ℝ) (rhat : ℕ) :
    Matrix (Fin p) (Fin (min rhat Y.rank)) ℝ :=
  Matrix.of fun i j ↦
    (Y.toEuclideanLin.rightSingularBasis
      ⟨j.1, lt_of_lt_of_le j.2 ((min_le_right rhat Y.rank).trans
        ((Matrix.rank_le_width Y).trans_eq finrank_euclideanSpace_fin.symm))⟩).ofLp i

theorem truncatedSVDRightBasis_def {n p : ℕ} (Y : Matrix (Fin n) (Fin p) ℝ) (rhat : ℕ) :
    truncatedSVDRightBasis Y rhat =
      Matrix.of fun i j ↦
        (Y.toEuclideanLin.rightSingularBasis
          ⟨j.1, lt_of_lt_of_le j.2 ((min_le_right rhat Y.rank).trans
            ((Matrix.rank_le_width Y).trans_eq finrank_euclideanSpace_fin.symm))⟩).ofLp i := by
  rfl

/-- Exact singular-basis, column-space, projection, and action identities for
`Matrix.truncatedSVD Y rhat`. Establishes that `Uhat = truncatedSVDLeftBasis Y rhat` and
`Vhat = truncatedSVDRightBasis Y rhat` have orthonormal columns,
`colSubspace (Matrix.truncatedSVD Y rhat) = range Uhat.toEuclideanLin`,
`colProj (Matrix.truncatedSVD Y rhat) = Uhat * Uhatᵀ`,
`Matrix.IsTopLeftSingularBasis Y (min rhat Y.rank) Uhat`, and
`Y * Vhat = Uhat * Σhat`, `Yᵀ * Uhat = Vhat * Σhat`. -/
theorem truncatedSVD_colSubspace_basis {n p : ℕ} (Y : Matrix (Fin n) (Fin p) ℝ) (rhat : ℕ) :
    let Uhat := truncatedSVDLeftBasis Y rhat
    let Vhat := truncatedSVDRightBasis Y rhat
    Uhat.IsOrthonormalCols ∧
      Vhat.IsOrthonormalCols ∧
      LinearMap.range Uhat.toEuclideanLin = colSubspace (Matrix.truncatedSVD Y rhat) ∧
      colProj (Matrix.truncatedSVD Y rhat) = Uhat * Uhatᵀ ∧
      Matrix.IsTopLeftSingularBasis Y (min rhat Y.rank) Uhat ∧
      Y * Vhat = Uhat * Matrix.diagonal (fun j : Fin (min rhat Y.rank) ↦ Y.singularValue j) ∧
      Yᵀ * Uhat = Vhat * Matrix.diagonal (fun j : Fin (min rhat Y.rank) ↦ Y.singularValue j) := by
  classical
  set s : ℕ := min rhat Y.rank
  set Uhat := truncatedSVDLeftBasis Y rhat
  set Vhat := truncatedSVDRightBasis Y rhat
  let idx : Fin s → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p))) := fun j ↦
    ⟨j.1, lt_of_lt_of_le j.2 ((min_le_right rhat Y.rank).trans
      ((Matrix.rank_le_width Y).trans_eq finrank_euclideanSpace_fin.symm))⟩
  have hUhat_col : ∀ j : Fin s,
      Uhat.toEuclideanLin (EuclideanSpace.single j 1) =
        Y.toEuclideanLin.leftSingularVector (idx j) := fun j ↦ by
    ext i
    simp [Uhat, truncatedSVDLeftBasis, toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, idx]
  have hVhat_col : ∀ j : Fin s,
      Vhat.toEuclideanLin (EuclideanSpace.single j 1) =
        Y.toEuclideanLin.rightSingularBasis (idx j) := fun j ↦ by
    ext i
    simp [Vhat, truncatedSVDRightBasis, toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, idx]
  have hUhat_orth : Uhat.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext j k
    rw [Matrix.one_apply]
    have hinner :
        (Uhatᵀ * Uhat) j k =
          ⟪Y.toEuclideanLin.leftSingularVector (idx j),
            Y.toEuclideanLin.leftSingularVector (idx k)⟫_ℝ := by
      simp only [Uhat, truncatedSVDLeftBasis, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, idx]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hsv_ne : Y.toEuclideanLin.singularValues (idx j) ≠ 0 := by
      have hj : (j : ℕ) < Y.rank := lt_of_lt_of_le j.2 (min_le_right rhat Y.rank)
      exact (Matrix.singularValue_pos_of_lt_rank hj).ne'
    rw [hinner, Y.toEuclideanLin.inner_leftSingularVector (idx j) (idx k)]
    simp [idx, Fin.ext_iff, hsv_ne]
  have hVhat_orth : Vhat.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext j k
    rw [Matrix.one_apply]
    have hinner :
        (Vhatᵀ * Vhat) j k =
          ⟪Y.toEuclideanLin.rightSingularBasis (idx j),
            Y.toEuclideanLin.rightSingularBasis (idx k)⟫_ℝ := by
      simp only [Vhat, truncatedSVDRightBasis, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, idx]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp Y.toEuclideanLin.rightSingularBasis.orthonormal]
    simp [idx, Fin.ext_iff]
  have hdiag_single : ∀ (d : Fin s → ℝ) (j : Fin s),
      (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.single j 1) =
        d j • EuclideanSpace.single j (1 : ℝ) := fun d j ↦ by
    ext i
    by_cases hij : i = j <;> simp [hij, toEuclideanLin_ofLp, Matrix.mulVec_diagonal]
  have hspan_single : ∀ y : EuclideanSpace ℝ (Fin s),
      y = ∑ j : Fin s, y.ofLp j • EuclideanSpace.single j (1 : ℝ) := fun y ↦ by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hYV : Y * Vhat = Uhat * Matrix.diagonal (fun j : Fin s ↦ Y.singularValue j) := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro y
    rw [hspan_single y, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul]
    congr 1
    rw [mul_toEuclideanLin_eq, hVhat_col j, mul_toEuclideanLin_eq, hdiag_single, map_smul,
      hUhat_col j, Y.toEuclideanLin.apply_rightSingularBasis (idx j)]
    rfl
  have hYtU : Yᵀ * Uhat = Vhat * Matrix.diagonal (fun j : Fin s ↦ Y.singularValue j) := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro y
    rw [hspan_single y, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul]
    congr 1
    rw [mul_toEuclideanLin_eq, hUhat_col j, toEuclideanLin_transpose_eq_adjoint,
      Y.toEuclideanLin.adjoint_leftSingularVector (idx j), mul_toEuclideanLin_eq, hdiag_single,
      map_smul, hVhat_col j]
    rfl
  have hRange : LinearMap.range Uhat.toEuclideanLin = colSubspace (Matrix.truncatedSVD Y rhat) := by
    rw [colSubspace_def]
    let v := Y.toEuclideanLin.rightSingularBasis
    let V := v.spanIndices {i | (i : ℕ) < rhat}
    have hT_eq : (Matrix.truncatedSVD Y rhat).toEuclideanLin =
        Y.toEuclideanLin ∘ₗ V.starProjection.toLinearMap := by
      rw [Matrix.truncatedSVD_def]
      exact Matrix.toEuclideanLin.apply_symm_apply _
    rw [hT_eq]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rw [hspan_single y, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      let i₀ : Fin p :=
        ⟨j.1, lt_of_lt_of_le j.2 ((min_le_right rhat Y.rank).trans (Matrix.rank_le_width Y))⟩
      let idx₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p))) := Fin.cast (by simp) i₀
      have hmem : v idx₀ ∈ V := v.mem_spanIndices_of_mem (lt_of_lt_of_le j.2 (min_le_left _ _))
      have hTv :
          (Y.toEuclideanLin ∘ₗ V.starProjection.toLinearMap) (v idx₀) =
            Y.toEuclideanLin.singularValues i₀ •
              Uhat.toEuclideanLin (EuclideanSpace.single j 1) := by
        change Y.toEuclideanLin (V.starProjection (v idx₀)) = _
        rw [Submodule.starProjection_eq_self_iff.mpr hmem,
          Y.toEuclideanLin.apply_rightSingularBasis idx₀, hUhat_col j]
        rfl
      have hσ_pos : 0 < Y.toEuclideanLin.singularValues i₀ := by
        change 0 < Y.singularValue i₀
        exact Matrix.singularValue_pos_of_lt_rank (lt_of_lt_of_le j.2 (min_le_right rhat Y.rank))
      refine ⟨(Y.toEuclideanLin.singularValues i₀)⁻¹ • v idx₀, ?_⟩
      rw [map_smul, hTv, smul_smul, inv_mul_cancel₀ hσ_pos.ne', one_smul]
    · rintro _ ⟨x, rfl⟩
      change Y.toEuclideanLin (V.starProjection x) ∈ _
      have hx : V.starProjection x = ∑ i, ⟪v i, V.starProjection x⟫_ℝ • v i :=
        (v.sum_repr' (V.starProjection x)).symm
      rw [hx, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul, Y.toEuclideanLin.apply_rightSingularBasis i, smul_smul]
      by_cases his : (i : ℕ) < s
      · refine Submodule.smul_mem _ _ ⟨EuclideanSpace.single ⟨i.1, his⟩ 1, ?_⟩
        rw [hUhat_col ⟨i.1, his⟩]
      · have hzero : ⟪v i, V.starProjection x⟫_ℝ * Y.toEuclideanLin.singularValues i = 0 := by
          rcases le_or_gt rhat (i : ℕ) with hir | hir
          · have horth : v i ∈ Vᗮ :=
              v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem (not_lt.mpr hir)
            rw [Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem V x)
              horth, zero_mul]
          · have hrank : Y.rank ≤ (i : ℕ) := by omega
            have hσ0 : Y.toEuclideanLin.singularValues i = 0 := by
              rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
                ← Matrix.rank_eq_finrank_range_toEuclideanLin]
              exact hrank
            rw [hσ0, mul_zero]
        change (⟪v i, V.starProjection x⟫_ℝ * Y.toEuclideanLin.singularValues i) • _ ∈ _
        rw [hzero, zero_smul]
        exact Submodule.zero_mem _
  have hColProj : colProj (Matrix.truncatedSVD Y rhat) = Uhat * Uhatᵀ := by
    rw [colProj_def]
    exact orthProj_eq_mul_transpose_of_range hUhat_orth hRange
  have hTop : Matrix.IsTopLeftSingularBasis Y s Uhat := by
    refine (Matrix.isTopLeftSingularBasis_def Y s Uhat).mpr ⟨hUhat_orth, ?_, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      have hYYU :
          (Y * Yᵀ) * Uhat =
            Uhat * (Matrix.diagonal (fun j : Fin s ↦ Y.singularValue j) *
              Matrix.diagonal (fun j : Fin s ↦ Y.singularValue j)) := by
        rw [Matrix.mul_assoc, hYtU, ← Matrix.mul_assoc, hYV, Matrix.mul_assoc]
      refine ⟨(Matrix.diagonal (fun j : Fin s ↦ Y.singularValue j) *
        Matrix.diagonal (fun j : Fin s ↦ Y.singularValue j)).toEuclideanLin y, ?_⟩
      rw [← mul_toEuclideanLin_eq, ← mul_toEuclideanLin_eq, hYYU]
    · rintro _ ⟨y, rfl⟩
      split_ifs with hs0
      · rw [zero_mul]
        exact norm_nonneg _
      · have hnorm_x : ‖Uhat.toEuclideanLin y‖ = ‖y‖ := hUhat_orth.norm_toEuclideanLin y
        have hnorm_Yt :
            ‖Yᵀ.toEuclideanLin (Uhat.toEuclideanLin y)‖ =
              ‖(Matrix.diagonal (fun j : Fin s ↦ Y.singularValue j)).toEuclideanLin y‖ := by
          rw [← mul_toEuclideanLin_eq, hYtU, mul_toEuclideanLin_eq, hVhat_orth.norm_toEuclideanLin]
        rw [hnorm_x, hnorm_Yt]
        refine (sq_le_sq₀ (mul_nonneg (Y.singularValue_nonneg _) (norm_nonneg _))
          (norm_nonneg _)).mp ?_
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [toEuclideanLin_ofLp, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow]
        have hj_le : (j : ℕ) ≤ s - 1 := Nat.le_sub_one_of_lt j.2
        have hσ_le : Y.singularValue (s - 1) ≤ Y.singularValue j := Y.singularValue_antitone hj_le
        have hsq_le : Y.singularValue (s - 1) ^ 2 ≤ Y.singularValue j ^ 2 :=
          pow_le_pow_left₀ (Y.singularValue_nonneg _) hσ_le 2
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    · intro y hy
      let b := Y.toEuclideanLin.rightSingularBasis
      have hsq :
          ‖Yᵀ.toEuclideanLin y‖ ^ 2 ≤ (Y.singularValue s * ‖y‖) ^ 2 := by
        rw [← b.sum_sq_norm_inner_right (Yᵀ.toEuclideanLin y), mul_pow]
        have hterm :
            ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p))),
              ‖⟪b i, Yᵀ.toEuclideanLin y⟫_ℝ‖ ^ 2 ≤
                Y.singularValue s ^ 2 *
                  ‖⟪Y.toEuclideanLin.leftSingularVector i, y⟫_ℝ‖ ^ 2 := fun i ↦ by
          have hinner :
              ⟪b i, Yᵀ.toEuclideanLin y⟫_ℝ =
                Y.toEuclideanLin.singularValues i *
                  ⟪Y.toEuclideanLin.leftSingularVector i, y⟫_ℝ := by
            rw [← inner_toEuclideanLin_transpose, Y.toEuclideanLin.apply_rightSingularBasis i,
              real_inner_smul_left]
            rfl
          rw [hinner, Real.norm_eq_abs, sq_abs, mul_pow, Real.norm_eq_abs, sq_abs]
          by_cases his : (i : ℕ) < s
          · have hmem :
                Y.toEuclideanLin.leftSingularVector i ∈ LinearMap.range Uhat.toEuclideanLin := by
              refine ⟨EuclideanSpace.single ⟨i.1, his⟩ 1, ?_⟩
              exact hUhat_col ⟨i.1, his⟩
            have hzero : ⟪Y.toEuclideanLin.leftSingularVector i, y⟫_ℝ = 0 :=
              Submodule.inner_right_of_mem_orthogonal hmem hy
            simp [hzero]
          · have hle : Y.singularValue i ≤ Y.singularValue s :=
              Y.singularValue_antitone (Nat.le_of_not_lt his)
            have hsq_le : Y.toEuclideanLin.singularValues i ^ 2 ≤ Y.singularValue s ^ 2 :=
              pow_le_pow_left₀ (Y.toEuclideanLin.singularValues_nonneg i) hle 2
            exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
        calc
          ∑ i, ‖⟪b i, Yᵀ.toEuclideanLin y⟫_ℝ‖ ^ 2
              ≤ ∑ i, Y.singularValue s ^ 2 *
                  ‖⟪Y.toEuclideanLin.leftSingularVector i, y⟫_ℝ‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
          _ = Y.singularValue s ^ 2 *
                ∑ i, ‖⟪Y.toEuclideanLin.leftSingularVector i, y⟫_ℝ‖ ^ 2 := by
            rw [← Finset.mul_sum]
          _ ≤ Y.singularValue s ^ 2 * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Y.toEuclideanLin.sum_norm_inner_leftSingularVector_sq_le y)
              (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Y.singularValue_nonneg s) (norm_nonneg y))).mp hsq
  exact ⟨hUhat_orth, hVhat_orth, hRange, hColProj, hTop, hYV, hYtU⟩

private lemma det_ne_zero_of_singularValue_pos {r : ℕ} (hr : 1 ≤ r)
    (S : Matrix (Fin r) (Fin r) ℝ) (hσ : 0 < S.singularValue (r - 1)) :
    S.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun hx ↦ hv_ne <| funext fun i ↦
    congrArg (fun w : EuclideanSpace ℝ (Fin r) ↦ w.ofLp i) hx
  have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hSx : S.toEuclideanLin x = 0 := by
    ext i
    simp [x, hv_zero]
  have hlow := Matrix.singularValue_min_mul_norm_le_norm_apply hr S x
  rw [hSx, norm_zero] at hlow
  linarith [mul_pos hσ hx_norm]

/-- Deterministic Cai–Zhang-style perturbation bound (`lemma:probab`, deterministic core) for
`Matrix.truncatedSVD (X + Z) rhat` when `r ≤ rhat` and `2 * ‖Z‖₂ ≤ σ_{r-1}(X)`. Gives both the
projected `‖P * (P - Phat)‖₂` bound for any `rhat ≥ r` and the full `‖P - Phat‖₂` bound when
`rhat = r`. -/
theorem deterministic_truncatedSVD_proj_bound {n p rhat : ℕ}
    (X Z : Matrix (Fin n) (Fin p) ℝ) (hr : 1 ≤ X.rank)
    {U : Matrix (Fin n) (Fin X.rank) ℝ} (hU : Matrix.IsTopLeftSingularBasis X X.rank U)
    {V : Matrix (Fin p) (Fin X.rank) ℝ} (hV : Matrix.IsTopLeftSingularBasis Xᵀ X.rank V)
    (hrhat : X.rank ≤ rhat)
    (hpert : 2 * Matrix.spectralNorm Z ≤ X.singularValue (X.rank - 1)) :
    let P := colProj X
    let Phat := colProj (Matrix.truncatedSVD (X + Z) rhat)
    Matrix.spectralNorm (P * (P - Phat)) ≤
        2 * (Matrix.spectralNorm (Z * V) / X.singularValue (X.rank - 1) +
          Matrix.spectralNorm Z * Matrix.spectralNorm (Zᵀ * U) /
            X.singularValue (X.rank - 1) ^ 2) ∧
      (rhat = X.rank →
        Matrix.spectralNorm (P - Phat) ≤
          2 * (Matrix.spectralNorm (Z * V) / X.singularValue (X.rank - 1) +
            Matrix.spectralNorm Z * Matrix.spectralNorm (Zᵀ * U) /
              X.singularValue (X.rank - 1) ^ 2)) := by
  classical
  let r : ℕ := X.rank
  let Y : Matrix (Fin n) (Fin p) ℝ := X + Z
  let σ : ℝ := X.singularValue (r - 1)
  have hσ_pos : 0 < σ := Matrix.singularValue_pos_of_lt_rank (Nat.sub_lt hr Nat.zero_lt_one)
  have hY_sv_pos : 0 < Y.singularValue (r - 1) := by
    have hw := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le Y X (r - 1))).2
    have hYX : Y - X = Z := by simp [Y]
    rw [hYX] at hw
    linarith
  have hr_le_Y : r ≤ Y.rank := by
    have hlt := (Matrix.singularValue_pos_iff Y (r - 1)).mp hY_sv_pos
    omega
  let s : ℕ := min rhat Y.rank
  have hr_le_s : r ≤ s := le_min hrhat hr_le_Y
  obtain ⟨hU_orth, hUX⟩ := (Matrix.isTopLeftSingularBasis_iff_of_rank_eq rfl U).mp hU
  obtain ⟨hV_orth, hVXt⟩ :=
    (Matrix.isTopLeftSingularBasis_iff_of_rank_eq (Matrix.rank_transpose X) V).mp hV
  have hXV : X * V * Vᵀ = X := by
    have ht := congrArg Matrix.transpose hVXt
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using ht
  have hRange_U : LinearMap.range U.toEuclideanLin = colSubspace X := by
    rw [colSubspace_def]
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rintro _ ⟨x, rfl⟩
      exact ⟨(Uᵀ * X).toEuclideanLin x, by rw [← mul_toEuclideanLin_eq, ← Matrix.mul_assoc, hUX]⟩
    · rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin, hU_orth.rank_eq_card, Fintype.card_fin]
  have hP_eq : colProj X = U * Uᵀ := by
    rw [colProj_def]
    exact orthProj_eq_mul_transpose_of_range hU_orth hRange_U
  let Uhat := truncatedSVDLeftBasis Y rhat
  let Vhat := truncatedSVDRightBasis Y rhat
  obtain ⟨hUhat_orth, hVhat_orth, hRange_Uhat, hPhat_eq, hUhat_top, hYVhat, hYtUhat⟩ :=
    truncatedSVD_colSubspace_basis Y rhat
  obtain ⟨Uhat_perp, hUhp_orth, hUhp_orth_rel, hUhp_sum⟩ :=
    Matrix.exists_isOrthonormalCols_compl hUhat_orth
  obtain ⟨Vhat_perp, hVhp_orth, hVhp_orth_rel, hVhp_sum⟩ :=
    Matrix.exists_isOrthonormalCols_compl hVhat_orth
  have hUhp_Uhat : Uhat_perpᵀ * Uhat = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hUhp_orth_rel
  have hVhp_Vhat : Vhat_perpᵀ * Vhat = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hVhp_orth_rel
  have hUhp_YVhat : Uhat_perpᵀ * Y * Vhat = 0 := by
    rw [Matrix.mul_assoc, hYVhat, ← Matrix.mul_assoc, hUhp_Uhat, Matrix.zero_mul]
  have hVhp_YtUhat : Vhat_perpᵀ * Yᵀ * Uhat = 0 := by
    rw [Matrix.mul_assoc, hYtUhat, ← Matrix.mul_assoc, hVhp_Vhat, Matrix.zero_mul]
  let S : Matrix (Fin r) (Fin r) ℝ := Uᵀ * X * V
  have hX_eq : X = U * S * Vᵀ := by
    calc
      X = U * Uᵀ * X * V * Vᵀ := by rw [hUX, hXV]
      _ = U * S * Vᵀ := by simp only [S, Matrix.mul_assoc]
  have hS_sv : S.singularValue (r - 1) = σ := by
    change S.singularValue (r - 1) = X.singularValue (r - 1)
    conv_rhs => rw [hX_eq]
    rw [hV_orth.singularValue_mul_transpose_right, hU_orth.singularValue_mul_left]
  have hS_unit : IsUnit S.det :=
    (det_ne_zero_of_singularValue_pos hr S (hS_sv ▸ hσ_pos)).isUnit
  have hS_mul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hSinv_norm : Matrix.spectralNorm S⁻¹ ≤ σ⁻¹ := by
    refine (Matrix.spectralNorm_le_iff (inv_nonneg.mpr hσ_pos.le)).mpr fun y ↦ ?_
    have hSy : S.toEuclideanLin (S⁻¹.toEuclideanLin y) = y := by
      rw [← mul_toEuclideanLin_eq, hS_mul, one_toEuclideanLin_apply]
    have hlow := Matrix.singularValue_min_mul_norm_le_norm_apply hr S (S⁻¹.toEuclideanLin y)
    rw [hS_sv, hSy] at hlow
    exact (le_inv_mul_iff₀ hσ_pos).mpr hlow
  have hU_rec : U = X * V * S⁻¹ := by
    calc
      U = U * (S * S⁻¹) := by rw [hS_mul, Matrix.mul_one]
      _ = (U * (Uᵀ * X * V)) * S⁻¹ := by simp only [S, Matrix.mul_assoc]
      _ = (U * Uᵀ * X) * V * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = X * V * S⁻¹ := by rw [hUX]
  have hV_rec : V = Xᵀ * U * (S⁻¹)ᵀ := by
    have hSt_inv : Sᵀ * (S⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hS_inv_mul, Matrix.transpose_one]
    calc
      V = V * (Sᵀ * (S⁻¹)ᵀ) := by rw [hSt_inv, Matrix.mul_one]
      _ = (V * (Vᵀ * Xᵀ * U)) * (S⁻¹)ᵀ := by
          simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (V * Vᵀ * Xᵀ) * U * (S⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = Xᵀ * U * (S⁻¹)ᵀ := by rw [hVXt]
  let M₂₂ : Matrix (Fin (n - s)) (Fin (p - s)) ℝ := Uhat_perpᵀ * Y * Vhat_perp
  have hM₂₂_le : Matrix.spectralNorm M₂₂ ≤ Matrix.spectralNorm Z := by
    have hM_le_s : Matrix.spectralNorm M₂₂ ≤ Y.singularValue s := by
      refine (Matrix.spectralNorm_mul_le _ _).trans <|
        (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _)
          hVhp_orth.spectralNorm_le_one).trans ?_
      rw [← Matrix.spectralNorm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      refine (Matrix.spectralNorm_le_iff (Y.singularValue_nonneg s)).mpr fun v ↦ ?_
      rw [mul_toEuclideanLin_eq]
      have hmem :
          Uhat_perp.toEuclideanLin v ∈ (LinearMap.range Uhat.toEuclideanLin)ᗮ := by
        rintro _ ⟨w, rfl⟩
        rw [inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq, hUhp_orth_rel, map_zero,
          LinearMap.zero_apply, inner_zero_right]
      exact (hUhat_top.2.2.2 _ hmem).trans_eq (by rw [hUhp_orth.norm_toEuclideanLin])
    have hs_le_r : Y.singularValue s ≤ Y.singularValue r := Y.singularValue_antitone hr_le_s
    have hr_le_Z : Y.singularValue r ≤ Matrix.spectralNorm Z := by
      have hw := Matrix.abs_singularValue_sub_le Y X r
      have hXr0 : X.singularValue r = 0 := Matrix.singularValue_eq_zero_of_rank_le le_rfl
      rwa [hXr0, sub_zero, abs_of_nonneg (Y.singularValue_nonneg r),
        show Y - X = Z by simp [Y]] at hw
    exact hM_le_s.trans (hs_le_r.trans hr_le_Z)
  have hXU : Uhat_perpᵀ * U = (M₂₂ * (Vhat_perpᵀ * V) - Uhat_perpᵀ * (Z * V)) * S⁻¹ := by
    calc
      Uhat_perpᵀ * U
          = Uhat_perpᵀ * (X * V * S⁻¹) := by conv_lhs => rw [hU_rec]
      _ = (Uhat_perpᵀ * ((Y - Z) * V)) * S⁻¹ := by
          simp only [show X = Y - Z by simp [Y], Matrix.mul_assoc]
      _ = (Uhat_perpᵀ * Y * (Vhat * Vhatᵀ + Vhat_perp * Vhat_perpᵀ) * V -
            Uhat_perpᵀ * (Z * V)) * S⁻¹ := by
          rw [hVhp_sum, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub]
          simp only [Matrix.mul_assoc]
      _ = (M₂₂ * (Vhat_perpᵀ * V) - Uhat_perpᵀ * (Z * V)) * S⁻¹ := by
          rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (Uhat_perpᵀ * Y), hUhp_YVhat,
            Matrix.zero_mul, Matrix.zero_mul, zero_add]
          simp only [M₂₂, Matrix.mul_assoc]
  have hXV : Vhat_perpᵀ * V = (M₂₂ᵀ * (Uhat_perpᵀ * U) - Vhat_perpᵀ * (Zᵀ * U)) * (S⁻¹)ᵀ := by
    calc
      Vhat_perpᵀ * V
          = Vhat_perpᵀ * (Xᵀ * U * (S⁻¹)ᵀ) := by conv_lhs => rw [hV_rec]
      _ = (Vhat_perpᵀ * ((Yᵀ - Zᵀ) * U)) * (S⁻¹)ᵀ := by
          simp only [show Xᵀ = Yᵀ - Zᵀ by simp [Y], Matrix.mul_assoc]
      _ = (Vhat_perpᵀ * Yᵀ * (Uhat * Uhatᵀ + Uhat_perp * Uhat_perpᵀ) * U -
            Vhat_perpᵀ * (Zᵀ * U)) * (S⁻¹)ᵀ := by
          rw [hUhp_sum, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub]
          simp only [Matrix.mul_assoc]
      _ = (M₂₂ᵀ * (Uhat_perpᵀ * U) - Vhat_perpᵀ * (Zᵀ * U)) * (S⁻¹)ᵀ := by
          rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (Vhat_perpᵀ * Yᵀ), hVhp_YtUhat,
            Matrix.zero_mul, Matrix.zero_mul, zero_add]
          simp only [M₂₂, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  let xU : ℝ := Matrix.spectralNorm (Uhat_perpᵀ * U)
  let xV : ℝ := Matrix.spectralNorm (Vhat_perpᵀ * V)
  let e : ℝ := Matrix.spectralNorm Z
  have hUhp_le : Matrix.spectralNorm (Uhat_perpᵀ * (Z * V)) ≤ Matrix.spectralNorm (Z * V) := by
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    rw [Matrix.spectralNorm_transpose]
    exact (mul_le_of_le_one_left (Matrix.spectralNorm_nonneg _)
      hUhp_orth.spectralNorm_le_one)
  have hVhp_le : Matrix.spectralNorm (Vhat_perpᵀ * (Zᵀ * U)) ≤ Matrix.spectralNorm (Zᵀ * U) := by
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    rw [Matrix.spectralNorm_transpose]
    exact (mul_le_of_le_one_left (Matrix.spectralNorm_nonneg _)
      hVhp_orth.spectralNorm_le_one)
  have he_nn : 0 ≤ e := Matrix.spectralNorm_nonneg Z
  have hxU_le : xU ≤ (e * xV + Matrix.spectralNorm (Z * V)) * σ⁻¹ := by
    change Matrix.spectralNorm (Uhat_perpᵀ * U) ≤ _
    rw [hXU]
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    refine mul_le_mul ((Matrix.spectralNorm_sub_le _ _).trans (add_le_add
      ((Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hM₂₂_le (Matrix.spectralNorm_nonneg _)))
      hUhp_le)) hSinv_norm (Matrix.spectralNorm_nonneg _)
      (add_nonneg (mul_nonneg he_nn (Matrix.spectralNorm_nonneg _)) (Matrix.spectralNorm_nonneg _))
  have hxV_le : xV ≤ (e * xU + Matrix.spectralNorm (Zᵀ * U)) * σ⁻¹ := by
    change Matrix.spectralNorm (Vhat_perpᵀ * V) ≤ _
    rw [hXV]
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    refine mul_le_mul ((Matrix.spectralNorm_sub_le _ _).trans (add_le_add
      ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((Matrix.spectralNorm_transpose M₂₂).trans_le hM₂₂_le) (Matrix.spectralNorm_nonneg _)))
      hVhp_le)) ((Matrix.spectralNorm_transpose S⁻¹).trans_le hSinv_norm)
      (Matrix.spectralNorm_nonneg _)
      (add_nonneg (mul_nonneg he_nn (Matrix.spectralNorm_nonneg _)) (Matrix.spectralNorm_nonneg _))
  have hxU_bound :
      xU ≤ 2 * (Matrix.spectralNorm (Z * V) / σ + e * Matrix.spectralNorm (Zᵀ * U) / σ ^ 2) := by
    have hcomb :
        (1 - e ^ 2 / σ ^ 2) * xU ≤
          Matrix.spectralNorm (Z * V) / σ + e * Matrix.spectralNorm (Zᵀ * U) / σ ^ 2 := by
      have h1 :
          xU ≤
            (e * ((e * xU + Matrix.spectralNorm (Zᵀ * U)) * σ⁻¹) +
              Matrix.spectralNorm (Z * V)) * σ⁻¹ :=
        hxU_le.trans <| mul_le_mul_of_nonneg_right
          (add_le_add_left (mul_le_mul_of_nonneg_left hxV_le he_nn)
            (Matrix.spectralNorm (Z * V)))
          (inv_nonneg.mpr hσ_pos.le)
      have h_eq :
          (e * ((e * xU + Matrix.spectralNorm (Zᵀ * U)) * σ⁻¹) +
              Matrix.spectralNorm (Z * V)) * σ⁻¹ =
            (e ^ 2 / σ ^ 2) * xU +
              (Matrix.spectralNorm (Z * V) / σ + e * Matrix.spectralNorm (Zᵀ * U) / σ ^ 2) := by
        field_simp
        ring
      rw [h_eq] at h1
      linarith
    have hfrac : e ^ 2 / σ ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hσ_pos)]
      nlinarith [he_nn]
    have hhalf : (1 / 2 : ℝ) * xU ≤ (1 - e ^ 2 / σ ^ 2) * xU :=
      mul_le_mul_of_nonneg_right (by linarith) (Matrix.spectralNorm_nonneg _)
    linarith
  have hP_sub_norm :
      Matrix.spectralNorm
        (colProj X * (colProj X - colProj (Matrix.truncatedSVD Y rhat))) = xU := by
    rw [hP_eq, hPhat_eq]
    have hmul_eq :
        (U * Uᵀ) * (U * Uᵀ - Uhat * Uhatᵀ) =
          U * ((Uhat_perpᵀ * U)ᵀ * Uhat_perpᵀ) := by
      have h1U : 1 - Uhat * Uhatᵀ = Uhat_perp * Uhat_perpᵀ := (eq_sub_of_add_eq' hUhp_sum).symm
      calc
        (U * Uᵀ) * (U * Uᵀ - Uhat * Uhatᵀ)
            = U * (Uᵀ * U) * Uᵀ - U * Uᵀ * (Uhat * Uhatᵀ) := by
              rw [Matrix.mul_sub]
              simp only [Matrix.mul_assoc]
        _ = U * Uᵀ * (1 - Uhat * Uhatᵀ) := by
              rw [Matrix.isOrthonormalCols_iff.mp hU_orth, Matrix.mul_one, Matrix.mul_sub,
                Matrix.mul_one]
        _ = U * ((Uhat_perpᵀ * U)ᵀ * Uhat_perpᵀ) := by
              rw [h1U, Matrix.transpose_mul, Matrix.transpose_transpose]
              simp only [Matrix.mul_assoc]
    rw [hmul_eq, hU_orth.spectralNorm_mul_left, hUhp_orth.spectralNorm_mul_transpose_right,
      Matrix.spectralNorm_transpose]
  refine ⟨hP_sub_norm.symm ▸ hxU_bound, fun hr_eq ↦ ?_⟩
  have hL_fin : Module.finrank ℝ (colSubspace X) = r := by
    rw [colSubspace_def, ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hLhat_fin : Module.finrank ℝ (colSubspace (Matrix.truncatedSVD Y rhat)) = r := by
    rw [← hRange_Uhat, ← Matrix.rank_eq_finrank_range_toEuclideanLin, hUhat_orth.rank_eq_card,
      Fintype.card_fin]
    have hs_eq : min rhat Y.rank = r := by
      rw [hr_eq]
      exact min_eq_left hr_le_Y
    exact hs_eq
  have hfin_eq :
      Module.finrank ℝ (colSubspace X) =
        Module.finrank ℝ (colSubspace (Matrix.truncatedSVD Y rhat)) :=
    hL_fin.trans hLhat_fin.symm
  have hgap_eq :
      Matrix.spectralNorm (colProj X - colProj (Matrix.truncatedSVD Y rhat)) = xU := by
    rw [colProj_def, colProj_def, spectralNorm_orthProj_sub,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq _ _ hfin_eq,
      Submodule.directedProjectionGap_def]
    have hcomp_eq :
        (colSubspace (Matrix.truncatedSVD Y rhat))ᗮ.starProjection ∘L
            (colSubspace X).starProjection =
          LinearMap.toContinuousLinearMap
            ((Uhat_perp * Uhat_perpᵀ) * (U * Uᵀ)).toEuclideanLin := by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      rw [← toEuclideanCLM_orthProj (colSubspace X),
        ← toEuclideanCLM_orthProj (colSubspace (Matrix.truncatedSVD Y rhat))ᗮ]
      change (orthProj (colSubspace (Matrix.truncatedSVD Y rhat))ᗮ).toEuclideanLin
          ((orthProj (colSubspace X)).toEuclideanLin w) =
        ((Uhat_perp * Uhat_perpᵀ) * (U * Uᵀ)).toEuclideanLin w
      rw [orthProj_orthogonal, ← colProj_def, ← colProj_def, hPhat_eq, hP_eq,
        (eq_sub_of_add_eq' hUhp_sum).symm, ← mul_toEuclideanLin_eq]
    rw [hcomp_eq, ← Matrix.spectralNorm_def,
      show (Uhat_perp * Uhat_perpᵀ) * (U * Uᵀ) = Uhat_perp * ((Uhat_perpᵀ * U) * Uᵀ) by
        simp only [Matrix.mul_assoc],
      hUhp_orth.spectralNorm_mul_left, hU_orth.spectralNorm_mul_transpose_right]
  exact hgap_eq.symm ▸ hxU_bound

private lemma coeff_le_of_good_norms {n p r : ℕ} {σ δ eZ eZV eZtU : ℝ}
    (hσ : 0 < σ) (heZtU : 0 ≤ eZtU)
    (h1 : eZ ≤ 24 * |δ| * (Real.sqrt n + Real.sqrt p))
    (h2 : eZV ≤ 24 * |δ| * (Real.sqrt n + Real.sqrt r))
    (h3 : eZtU ≤ 24 * |δ| * (Real.sqrt p + Real.sqrt r)) :
    2 * (eZV / σ + eZ * eZtU / σ ^ 2) ≤
      1152 *
        (|δ| * (Real.sqrt n + Real.sqrt r) / σ +
          δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt r) / σ ^ 2) := by
  have h13 :
      eZ * eZtU ≤
        576 * (δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt r)) := by
    have hprod := mul_le_mul h1 h3 heZtU (by positivity)
    calc
      eZ * eZtU
          ≤ 24 * |δ| * (Real.sqrt n + Real.sqrt p) *
              (24 * |δ| * (Real.sqrt p + Real.sqrt r)) := hprod
      _ = 576 * (|δ| ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt r)) := by ring
      _ = 576 * (δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt r)) := by
        rw [sq_abs]
  have hterm1 : 2 * (eZV / σ) ≤ 1152 * (|δ| * (Real.sqrt n + Real.sqrt r) / σ) := by
    have hdiv : eZV / σ ≤ 24 * (|δ| * (Real.sqrt n + Real.sqrt r) / σ) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hσ.le
    have hnn : 0 ≤ |δ| * (Real.sqrt n + Real.sqrt r) / σ := by positivity
    linarith
  have hterm2 :
      2 * (eZ * eZtU / σ ^ 2) ≤
        1152 * (δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt r) / σ ^ 2) := by
    have hdiv :
        eZ * eZtU / σ ^ 2 ≤
          576 * (δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt r) / σ ^ 2) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right h13 (sq_nonneg σ)
    linarith
  linarith

/-- Explicit good-event bundle for `lemma:probab` (`supplement1_technical_details_v0_arxiv_R1.tex`
lines 158-258): constructs a `NullMeasurableSet E μ` with
`μ.real Eᶜ < 2 exp(-max n p) + 2 exp(-n) + 2 exp(-p)` on which both the noise concentration bound
`‖Z‖₂ ≤ 24 |δ| (√n + √p)` and the truncated-SVD projection bounds hold simultaneously. -/
theorem exists_goodEvent_probab {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p rhat : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {δ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z δ) (hrhat : X.rank ≤ rhat)
    (hSNR : SignalToNoiseCondition X |δ| 48) :
    ∃ E : Set Ω,
      NullMeasurableSet E μ ∧
      μ.real Eᶜ <
        2 * Real.exp (-(max n p : ℝ)) + 2 * Real.exp (-(n : ℝ)) + 2 * Real.exp (-(p : ℝ)) ∧
      ∀ ω ∈ E,
        let Y := X + Z ω
        let P := colProj X
        let Phat := colProj (Matrix.truncatedSVD Y rhat)
        Matrix.spectralNorm (Z ω) ≤ 24 * |δ| * (Real.sqrt n + Real.sqrt p) ∧
          Matrix.spectralNorm (P * (P - Phat)) ≤
            1152 *
              (|δ| * (Real.sqrt n + Real.sqrt X.rank) / X.singularValue (X.rank - 1) +
                δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt X.rank) /
                  X.singularValue (X.rank - 1) ^ 2) ∧
          (rhat = X.rank →
            Matrix.spectralNorm (P - Phat) ≤
              1152 *
                (|δ| * (Real.sqrt n + Real.sqrt X.rank) / X.singularValue (X.rank - 1) +
                  δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt X.rank) /
                    X.singularValue (X.rank - 1) ^ 2)) := by
  rcases (signalToNoiseCondition_def X |δ| 48).mp hSNR with ⟨hr, hsnr⟩
  let r : ℕ := X.rank
  have hr_n : r ≤ n := Matrix.rank_le_height X
  have hr_p : r ≤ p := Matrix.rank_le_width X
  obtain ⟨U, hU⟩ := Matrix.exists_isTopLeftSingularBasis X (by simpa using hr_n)
  obtain ⟨V, hV⟩ := Matrix.exists_isTopLeftSingularBasis Xᵀ (by simpa using hr_p)
  have hZV := hasIIDGaussianEntries_mul_right hZ hV.1
  have hZtU := hasIIDGaussianEntries_transpose_mul hZ hU.1
  let G₁ := {ω | Matrix.spectralNorm (Z ω) ≤ 24 * |δ| * (Real.sqrt n + Real.sqrt p)}
  let G₂ := {ω | Matrix.spectralNorm (Z ω * V) ≤ 24 * |δ| * (Real.sqrt n + Real.sqrt r)}
  let G₃ := {ω | Matrix.spectralNorm ((Z ω)ᵀ * U) ≤ 24 * |δ| * (Real.sqrt p + Real.sqrt r)}
  have hG₁_nm : NullMeasurableSet G₁ μ :=
    nullMeasurableSet_spectralNorm_le (aemeasurable_of_hasIIDGaussianEntries hZ) _
  have hG₂_nm : NullMeasurableSet G₂ μ :=
    nullMeasurableSet_spectralNorm_le (aemeasurable_of_hasIIDGaussianEntries hZV) _
  have hG₃_nm : NullMeasurableSet G₃ μ :=
    nullMeasurableSet_spectralNorm_le (aemeasurable_of_hasIIDGaussianEntries hZtU) _
  let E := G₁ ∩ G₂ ∩ G₃
  have hE_nm : NullMeasurableSet E μ := (hG₁_nm.inter hG₂_nm).inter hG₃_nm
  have hcompl_le : ∀ {S : Set Ω} {b : ℝ},
      NullMeasurableSet S μ → 1 - b < μ.real S → μ.real Sᶜ < b := by
    intro S b hS hlt
    have hadd := measureReal_add_measureReal_compl₀ hS
    rw [probReal_univ] at hadd
    linarith
  have hB₁ : μ.real G₁ᶜ < 2 * Real.exp (-(max n p : ℝ)) :=
    hcompl_le hG₁_nm (lemma_gaussian_concentration hZ)
  have hB₂ : μ.real G₂ᶜ < 2 * Real.exp (-(n : ℝ)) := by
    have hc := hcompl_le hG₂_nm (lemma_gaussian_concentration hZV)
    have hmax : max (n : ℝ) (r : ℝ) = n := max_eq_left (Nat.cast_le.mpr hr_n)
    rwa [hmax] at hc
  have hB₃ : μ.real G₃ᶜ < 2 * Real.exp (-(p : ℝ)) := by
    have hc := hcompl_le hG₃_nm (lemma_gaussian_concentration hZtU)
    have hmax : max (p : ℝ) (r : ℝ) = p := max_eq_left (Nat.cast_le.mpr hr_p)
    rwa [hmax] at hc
  have hEc_lt :
      μ.real Eᶜ <
        2 * Real.exp (-(max n p : ℝ)) + 2 * Real.exp (-(n : ℝ)) + 2 * Real.exp (-(p : ℝ)) := by
    have hEq : Eᶜ = G₁ᶜ ∪ G₂ᶜ ∪ G₃ᶜ := by
      simp only [E, Set.compl_inter, Set.union_assoc]
    rw [hEq]
    have hu1 := measureReal_union_le (μ := μ) (G₁ᶜ ∪ G₂ᶜ) G₃ᶜ
    have hu2 := measureReal_union_le (μ := μ) G₁ᶜ G₂ᶜ
    linarith
  refine ⟨E, hE_nm, hEc_lt, fun ω ⟨⟨h1, h2⟩, h3⟩ ↦ ?_⟩
  change Matrix.spectralNorm (Z ω) ≤ 24 * |δ| * (Real.sqrt n + Real.sqrt p) at h1
  have hpert : 2 * Matrix.spectralNorm (Z ω) ≤ X.singularValue (r - 1) := by linarith
  have hσ_pos : 0 < X.singularValue (r - 1) :=
    Matrix.singularValue_pos_of_lt_rank (Nat.sub_lt hr Nat.zero_lt_one)
  have hdet := deterministic_truncatedSVD_proj_bound X (Z ω) hr hU hV hrhat hpert
  have hcoeff := coeff_le_of_good_norms (n := n) (p := p) (r := r) hσ_pos
    (Matrix.spectralNorm_nonneg _) h1 h2 h3
  exact ⟨h1, hdet.1.trans hcoeff, fun hreq ↦ (hdet.2 hreq).trans hcoeff⟩

/-- High-probability `p ≤ n` refinement of `exists_goodEvent_probab`: gives a `NullMeasurableSet`
good event `E` with `μ.real Eᶜ < 4 * exp (-max n p)` by choosing sub-Gaussian deviation `√(2 * n)`
for `(Z * V)` and `(Zᵀ * U)`. -/
theorem exists_goodEvent_probab_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p rhat : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {δ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z δ) (hrhat : X.rank ≤ rhat)
    (hSNR : SignalToNoiseCondition X |δ| 48) (hpn : p ≤ n) :
    ∃ E : Set Ω,
      NullMeasurableSet E μ ∧
      μ.real Eᶜ < 4 * Real.exp (-(max n p : ℝ)) ∧
      ∀ ω ∈ E,
        let Y := X + Z ω
        let P := colProj X
        let Phat := colProj (Matrix.truncatedSVD Y rhat)
        Matrix.spectralNorm (Z ω) ≤ 24 * |δ| * (Real.sqrt n + Real.sqrt p) ∧
          Matrix.spectralNorm (P * (P - Phat)) ≤
            1152 *
              (|δ| * (Real.sqrt n + Real.sqrt X.rank) / X.singularValue (X.rank - 1) +
                δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt X.rank) /
                  X.singularValue (X.rank - 1) ^ 2) ∧
          (rhat = X.rank →
            Matrix.spectralNorm (P - Phat) ≤
              1152 *
                (|δ| * (Real.sqrt n + Real.sqrt X.rank) / X.singularValue (X.rank - 1) +
                  δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt X.rank) /
                    X.singularValue (X.rank - 1) ^ 2)) := by
  rcases (signalToNoiseCondition_def X |δ| 48).mp hSNR with ⟨hr, hsnr⟩
  let r : ℕ := X.rank
  have hr_n : r ≤ n := Matrix.rank_le_height X
  have hr_p : r ≤ p := Matrix.rank_le_width X
  have hn1 : 1 ≤ n := hr.trans hr_n
  obtain ⟨U, hU⟩ := Matrix.exists_isTopLeftSingularBasis X (by simpa using hr_n)
  obtain ⟨V, hV⟩ := Matrix.exists_isTopLeftSingularBasis Xᵀ (by simpa using hr_p)
  have hZV := hasIIDGaussianEntries_mul_right hZ hV.1
  have hZtU := hasIIDGaussianEntries_transpose_mul hZ hU.1
  let t : ℝ := Real.sqrt (2 * n)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  let c₁ : ℝ := 24 * |δ| * (Real.sqrt n + Real.sqrt p)
  let c₂ : ℝ := 24 * |δ| * (Real.sqrt n + Real.sqrt r)
  let c₃ : ℝ := 8 * |δ| * (Real.sqrt p + Real.sqrt r + t)
  let G₁ := {ω | Matrix.spectralNorm (Z ω) ≤ c₁}
  let G₂ := {ω | Matrix.spectralNorm (Z ω * V) ≤ c₂}
  let G₃ := {ω | Matrix.spectralNorm ((Z ω)ᵀ * U) ≤ c₃}
  have hG₁_nm : NullMeasurableSet G₁ μ :=
    nullMeasurableSet_spectralNorm_le (aemeasurable_of_hasIIDGaussianEntries hZ) _
  have hG₂_nm : NullMeasurableSet G₂ μ :=
    nullMeasurableSet_spectralNorm_le (aemeasurable_of_hasIIDGaussianEntries hZV) _
  have hG₃_nm : NullMeasurableSet G₃ μ :=
    nullMeasurableSet_spectralNorm_le (aemeasurable_of_hasIIDGaussianEntries hZtU) _
  let E := G₁ ∩ G₂ ∩ G₃
  have hE_nm : NullMeasurableSet E μ := (hG₁_nm.inter hG₂_nm).inter hG₃_nm
  have ht_le_np : t ≤ 2 * (Real.sqrt n + Real.sqrt p) := by
    refine (sq_le_sq₀ ht_nn (by positivity)).mp ?_
    rw [ht_sq]
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    nlinarith [Real.sqrt_nonneg n, Real.sqrt_nonneg p]
  have ht_le_nr : t ≤ 2 * (Real.sqrt n + Real.sqrt r) := by
    refine (sq_le_sq₀ ht_nn (by positivity)).mp ?_
    rw [ht_sq]
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    nlinarith [Real.sqrt_nonneg n, Real.sqrt_nonneg r]
  have hB₁ : μ.real G₁ᶜ ≤ 2 * Real.exp (-(2 * (n : ℝ))) := by
    have hsub :
        G₁ᶜ ⊆ {ω | 8 * |δ| * (Real.sqrt n + Real.sqrt p + t) < Matrix.spectralNorm (Z ω)} :=
      fun ω hω ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, G₁, c₁] at hω ⊢
        have hmul : 8 * |δ| * (Real.sqrt n + Real.sqrt p + t) ≤ c₁ := by nlinarith [abs_nonneg δ]
        exact lt_of_le_of_lt hmul hω
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((gaussian_matrix_tail_bound hZ ht_nn).trans_eq (by rw [ht_sq]))
  have hB₂ : μ.real G₂ᶜ ≤ 2 * Real.exp (-(2 * (n : ℝ))) := by
    have hsub :
        G₂ᶜ ⊆
          {ω | 8 * |δ| * (Real.sqrt n + Real.sqrt r + t) < Matrix.spectralNorm (Z ω * V)} :=
      fun ω hω ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, G₂, c₂] at hω ⊢
        have hmul : 8 * |δ| * (Real.sqrt n + Real.sqrt r + t) ≤ c₂ := by nlinarith [abs_nonneg δ]
        exact lt_of_le_of_lt hmul hω
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((gaussian_matrix_tail_bound hZV ht_nn).trans_eq (by rw [ht_sq]))
  have hB₃ : μ.real G₃ᶜ ≤ 2 * Real.exp (-(2 * (n : ℝ))) := by
    have hc : G₃ᶜ = {ω | c₃ < Matrix.spectralNorm ((Z ω)ᵀ * U)} := by
      ext ω
      simp [G₃, not_le]
    rw [hc]
    exact (gaussian_matrix_tail_bound hZtU ht_nn).trans_eq (by rw [ht_sq])
  have hEc_lt : μ.real Eᶜ < 4 * Real.exp (-(max n p : ℝ)) := by
    have hEq : Eᶜ = G₁ᶜ ∪ G₂ᶜ ∪ G₃ᶜ := by
      simp only [E, Set.compl_inter, Set.union_assoc]
    have hsum6 : μ.real Eᶜ ≤ 6 * Real.exp (-(2 * (n : ℝ))) := by
      rw [hEq]
      have hu1 := measureReal_union_le (μ := μ) (G₁ᶜ ∪ G₂ᶜ) G₃ᶜ
      have hu2 := measureReal_union_le (μ := μ) G₁ᶜ G₂ᶜ
      linarith
    have hmax : max (n : ℝ) (p : ℝ) = n := max_eq_left (Nat.cast_le.mpr hpn)
    rw [hmax]
    have hexp1 : 6 * Real.exp (-1) < 4 := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hexp_inv : Real.exp (-1) < (2.7 : ℝ)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_strictAnti₀ (by norm_num) he1
      linarith
    have hn_le : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hexp_n : Real.exp (-(n : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2n : Real.exp (-(2 * (n : ℝ))) = Real.exp (-(n : ℝ)) * Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_add]
      ring_nf
    calc
      μ.real Eᶜ ≤ 6 * Real.exp (-(2 * (n : ℝ))) := hsum6
      _ = (6 * Real.exp (-(n : ℝ))) * Real.exp (-(n : ℝ)) := by rw [h2n]; ring
      _ ≤ (6 * Real.exp (-1)) * Real.exp (-(n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ < 4 * Real.exp (-(n : ℝ)) := mul_lt_mul_of_pos_right hexp1 (Real.exp_pos _)
  refine ⟨E, hE_nm, hEc_lt, fun ω ⟨⟨h1, h2⟩, h3⟩ ↦ ?_⟩
  change Matrix.spectralNorm (Z ω) ≤ c₁ at h1
  change Matrix.spectralNorm (Z ω * V) ≤ c₂ at h2
  change Matrix.spectralNorm ((Z ω)ᵀ * U) ≤ c₃ at h3
  have hpert : 2 * Matrix.spectralNorm (Z ω) ≤ X.singularValue (r - 1) := by
    change Matrix.spectralNorm (Z ω) ≤ 24 * |δ| * (Real.sqrt n + Real.sqrt p) at h1
    linarith
  have hσ_pos : 0 < X.singularValue (r - 1) :=
    Matrix.singularValue_pos_of_lt_rank (Nat.sub_lt hr Nat.zero_lt_one)
  have hdet := deterministic_truncatedSVD_proj_bound X (Z ω) hr hU hV hrhat hpert
  have hbound_le :
      2 * (Matrix.spectralNorm (Z ω * V) / X.singularValue (r - 1) +
          Matrix.spectralNorm (Z ω) * Matrix.spectralNorm ((Z ω)ᵀ * U) /
            X.singularValue (r - 1) ^ 2) ≤
        1152 *
          (|δ| * (Real.sqrt n + Real.sqrt r) / X.singularValue (r - 1) +
            δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt r) /
              X.singularValue (r - 1) ^ 2) := by
    let σ := X.singularValue (r - 1)
    have hprod_le : Matrix.spectralNorm (Z ω) * Matrix.spectralNorm ((Z ω)ᵀ * U) ≤ c₁ * c₃ :=
      mul_le_mul h1 h3 (Matrix.spectralNorm_nonneg _) (by positivity)
    have hc13_eq :
        2 * (c₁ * c₃ / σ ^ 2) =
          384 * (δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt r) / σ ^ 2) +
            (384 * |δ| * (Real.sqrt n + Real.sqrt p)) * |δ| * t / σ ^ 2 := by
      dsimp only [c₁, c₃]
      rw [← sq_abs δ]
      ring
    have hcross :
        (384 * |δ| * (Real.sqrt n + Real.sqrt p)) * |δ| * t / σ ^ 2 ≤
          16 * (|δ| * (Real.sqrt n + Real.sqrt r) / σ) := by
      have h384 : 384 * |δ| * (Real.sqrt n + Real.sqrt p) ≤ 8 * σ := by linarith
      have hmul :
          (384 * |δ| * (Real.sqrt n + Real.sqrt p)) * (|δ| * t) ≤ (8 * σ) * (|δ| * t) :=
        mul_le_mul_of_nonneg_right h384 (mul_nonneg (abs_nonneg δ) ht_nn)
      have hdiv :
          (384 * |δ| * (Real.sqrt n + Real.sqrt p)) * |δ| * t / σ ^ 2 ≤ 8 * |δ| * t / σ := by
        rw [show (384 * |δ| * (Real.sqrt n + Real.sqrt p)) * |δ| * t =
          (384 * |δ| * (Real.sqrt n + Real.sqrt p)) * (|δ| * t) by ring]
        calc
          (384 * |δ| * (Real.sqrt n + Real.sqrt p)) * (|δ| * t) / σ ^ 2
              ≤ (8 * σ) * (|δ| * t) / σ ^ 2 := div_le_div_of_nonneg_right hmul (sq_nonneg σ)
          _ = 8 * |δ| * t / σ := by field_simp
      have h8t : 8 * |δ| * t ≤ 16 * (|δ| * (Real.sqrt n + Real.sqrt r)) := by
        nlinarith [abs_nonneg δ, ht_le_nr]
      exact hdiv.trans
        ((div_le_div_of_nonneg_right h8t hσ_pos.le).trans_eq (mul_div_assoc _ _ _))
    have hpart1 :
        2 * (Matrix.spectralNorm (Z ω * V) / σ) ≤ 48 * (|δ| * (Real.sqrt n + Real.sqrt r) / σ) :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hσ_pos.le) zero_le_two).trans_eq
        (by dsimp only [c₂]; ring)
    have hpart2 :
        2 * (Matrix.spectralNorm (Z ω) * Matrix.spectralNorm ((Z ω)ᵀ * U) / σ ^ 2) ≤
          384 * (δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt r) / σ ^ 2) +
            16 * (|δ| * (Real.sqrt n + Real.sqrt r) / σ) := by
      have h2_le :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod_le (sq_nonneg σ)) zero_le_two
      rw [hc13_eq] at h2_le
      linarith
    have hnn1 : 0 ≤ |δ| * (Real.sqrt n + Real.sqrt r) / σ := by positivity
    have hnn2 :
        0 ≤ δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt r) / σ ^ 2 := by
      positivity
    linarith
  exact ⟨h1, hdet.1.trans hbound_le, fun hreq ↦ (hdet.2 hreq).trans hbound_le⟩

private lemma prob_compl_lt_to_prob_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E G : Set Ω} (hE : NullMeasurableSet E μ) (hEG : E ⊆ G)
    {b : ℝ} (hb : μ.real Eᶜ < b) : 1 - b < μ.real G := by
  have hadd := measureReal_add_measureReal_compl₀ hE
  rw [probReal_univ] at hadd
  have hmono := measureReal_mono hEG (measure_ne_top μ G)
  linarith

/-- Lemma `lemma:probab` (`supplement1_technical_details_v0_arxiv_R1.tex:158-258`, exact rank case
`rhat = X.rank`, general aspect ratio): bounds `‖P - Phat‖₂` with probability strictly greater
than `1 - (2 exp(-max n p) + 2 exp(-n) + 2 exp(-p))`. -/
theorem lemma_probab_exact_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p rhat : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {δ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z δ) (hrhat : rhat = X.rank)
    (hSNR : SignalToNoiseCondition X |δ| 48) :
    1 - (2 * Real.exp (-(max n p : ℝ)) + 2 * Real.exp (-(n : ℝ)) + 2 * Real.exp (-(p : ℝ))) <
      μ.real {ω |
        Matrix.spectralNorm (colProj X - colProj (Matrix.truncatedSVD (X + Z ω) rhat)) ≤
          1152 * (|δ| * (Real.sqrt n + Real.sqrt X.rank) / X.singularValue (X.rank - 1) +
            δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt X.rank) /
              X.singularValue (X.rank - 1) ^ 2)} := by
  obtain ⟨E, hE, hEc, hgood⟩ := exists_goodEvent_probab X hZ hrhat.symm.le hSNR
  exact prob_compl_lt_to_prob_gt hE (fun ω hω ↦ (hgood ω hω).2.2 hrhat) hEc

/-- Lemma `lemma:probab` (exact rank case, simplified `1 - 6 exp(-min n p)` tail). -/
theorem lemma_probab_exact_min {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p rhat : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {δ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z δ) (hrhat : rhat = X.rank)
    (hSNR : SignalToNoiseCondition X |δ| 48) :
    1 - 6 * Real.exp (-(min n p : ℝ)) <
      μ.real {ω |
        Matrix.spectralNorm (colProj X - colProj (Matrix.truncatedSVD (X + Z ω) rhat)) ≤
          1152 * (|δ| * (Real.sqrt n + Real.sqrt X.rank) / X.singularValue (X.rank - 1) +
            δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt X.rank) /
              X.singularValue (X.rank - 1) ^ 2)} := by
  have hgen := lemma_probab_exact_general X hZ hrhat hSNR
  have h1 : Real.exp (-(max n p : ℝ)) ≤ Real.exp (-(min n p : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg min_le_max)
  have h2 : Real.exp (-(n : ℝ)) ≤ Real.exp (-(min n p : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))
  have h3 : Real.exp (-(p : ℝ)) ≤ Real.exp (-(min n p : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
  linarith

/-- Lemma `lemma:probab` (`supplement1_technical_details_v0_arxiv_R1.tex:158-258`, rank
overestimation case `X.rank ≤ rhat`, general aspect ratio): bounds `‖P * (P - Phat)‖₂` with
probability strictly greater than `1 - (2 exp(-max n p) + 2 exp(-n) + 2 exp(-p))`. -/
theorem lemma_probab_overest_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p rhat : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {δ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z δ) (hrhat : X.rank ≤ rhat)
    (hSNR : SignalToNoiseCondition X |δ| 48) :
    1 - (2 * Real.exp (-(max n p : ℝ)) + 2 * Real.exp (-(n : ℝ)) + 2 * Real.exp (-(p : ℝ))) <
      μ.real {ω |
        Matrix.spectralNorm
            (colProj X * (colProj X - colProj (Matrix.truncatedSVD (X + Z ω) rhat))) ≤
          1152 * (|δ| * (Real.sqrt n + Real.sqrt X.rank) / X.singularValue (X.rank - 1) +
            δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt X.rank) /
              X.singularValue (X.rank - 1) ^ 2)} := by
  obtain ⟨E, hE, hEc, hgood⟩ := exists_goodEvent_probab X hZ hrhat hSNR
  exact prob_compl_lt_to_prob_gt hE (fun ω hω ↦ (hgood ω hω).2.1) hEc

/-- Lemma `lemma:probab` (rank overestimation case, simplified `1 - 6 exp(-min n p)` tail). -/
theorem lemma_probab_overest_min {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p rhat : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {δ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z δ) (hrhat : X.rank ≤ rhat)
    (hSNR : SignalToNoiseCondition X |δ| 48) :
    1 - 6 * Real.exp (-(min n p : ℝ)) <
      μ.real {ω |
        Matrix.spectralNorm
            (colProj X * (colProj X - colProj (Matrix.truncatedSVD (X + Z ω) rhat))) ≤
          1152 * (|δ| * (Real.sqrt n + Real.sqrt X.rank) / X.singularValue (X.rank - 1) +
            δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt X.rank) /
              X.singularValue (X.rank - 1) ^ 2)} := by
  have hgen := lemma_probab_overest_general X hZ hrhat hSNR
  have h1 : Real.exp (-(max n p : ℝ)) ≤ Real.exp (-(min n p : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg min_le_max)
  have h2 : Real.exp (-(n : ℝ)) ≤ Real.exp (-(min n p : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))
  have h3 : Real.exp (-(p : ℝ)) ≤ Real.exp (-(min n p : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
  linarith

/-- Lemma `lemma:probab` (exact rank case `rhat = X.rank` with `p ≤ n`): recovers the literal
`1 - 4 exp(-max n p)` high-probability bound. -/
theorem lemma_probab_exact_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p rhat : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {δ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z δ) (hrhat : rhat = X.rank)
    (hSNR : SignalToNoiseCondition X |δ| 48) (hpn : p ≤ n) :
    1 - 4 * Real.exp (-(max n p : ℝ)) <
      μ.real {ω |
        Matrix.spectralNorm (colProj X - colProj (Matrix.truncatedSVD (X + Z ω) rhat)) ≤
          1152 * (|δ| * (Real.sqrt n + Real.sqrt X.rank) / X.singularValue (X.rank - 1) +
            δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt X.rank) /
              X.singularValue (X.rank - 1) ^ 2)} := by
  obtain ⟨E, hE, hEc, hgood⟩ := exists_goodEvent_probab_of_le X hZ hrhat.symm.le hSNR hpn
  exact prob_compl_lt_to_prob_gt hE (fun ω hω ↦ (hgood ω hω).2.2 hrhat) hEc

/-- Lemma `lemma:probab` (rank overestimation case `X.rank ≤ rhat` with `p ≤ n`): recovers the
literal `1 - 4 exp(-max n p)` high-probability bound. -/
theorem lemma_probab_overest_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p rhat : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {δ : ℝ}
    (hZ : HasIIDGaussianEntries μ Z δ) (hrhat : X.rank ≤ rhat)
    (hSNR : SignalToNoiseCondition X |δ| 48) (hpn : p ≤ n) :
    1 - 4 * Real.exp (-(max n p : ℝ)) <
      μ.real {ω |
        Matrix.spectralNorm
            (colProj X * (colProj X - colProj (Matrix.truncatedSVD (X + Z ω) rhat))) ≤
          1152 * (|δ| * (Real.sqrt n + Real.sqrt X.rank) / X.singularValue (X.rank - 1) +
            δ ^ 2 * (Real.sqrt n + Real.sqrt p) * (Real.sqrt p + Real.sqrt X.rank) /
              X.singularValue (X.rank - 1) ^ 2)} := by
  obtain ⟨E, hE, hEc, hgood⟩ := exists_goodEvent_probab_of_le X hZ hrhat hSNR hpn
  exact prob_compl_lt_to_prob_gt hE (fun ω hω ↦ (hgood ω hω).2.1) hEc

end TruncatedSVDBasisAndPerturbation

end Papers.arxiv_2410_19125
