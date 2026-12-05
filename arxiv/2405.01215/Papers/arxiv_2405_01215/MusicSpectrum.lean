module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyan Ma, Lipeng Zhu, Rui Zhang, "Movable
   Antenna Enhanced Wireless Sensing Via Antenna Position Optimization", arXiv:2405.01215 (v1),
   https://arxiv.org/abs/2405.01215. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2405_01215.Defs
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance

/-!
# Multi-Snapshot CSCG Observation Law, MUSIC Subspace Spectrum, and Grating-Lobe Ambiguity

Probabilistic multi-snapshot CSCG signal model, sample-to-ensemble covariance expectation,
signal/noise subspace eigenstructure, exact MUSIC null-spectrum identities, and steering-vector
ambiguity analysis for 1D and 2D movable-antenna arrays, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.01215».complexMatrixCLE`, `complexMatrixMeasurableEquiv`, `cscgMeanVec`,
  `cscgSnapshotMeasure`, `integral_entry_cscgSnapshotMeasure`,
  `integral_sub_mul_star_cscgSnapshotMeasure`, `integral_sampleCovMatrix_eq_ensembleCovMatrix`.
* `Papers.«arxiv-2405.01215».ensembleCovMatrix_losChannel1D_mulVec_steeringVec1D`,
  `IsNoiseSubspaceBasis`, `exists_isNoiseSubspaceBasis`,
  `ensembleCovMatrix_eq_unitary_mul_diagonal`, `musicNullDenom_steeringVec1D_eq`,
  `musicNullDenom_steeringVec2D_eq`, `musicNullDenom_steeringVec1D_le`,
  `musicNullDenom_steeringVec1D_lt_iff`, `musicNullDenom_steeringVec2D_le`,
  `musicNullDenom_steeringVec2D_lt_iff`, `musicObjective_steeringVec1D_pos_iff`.
* `Papers.«arxiv-2405.01215».steeringCorr1D_ulahAPV_lt_one`,
  `steeringCorr1D_ulafAPV_16_sub_three_halves`, `steeringCorr1D_ulafAPV_16_example`,
  `steeringCorr2D_upafAPV_6_add_int`, `steeringCorr2D_upafAPV_6_rounded_grating_lobes`,
  `steeringCorr2D_upafAPV_6_exact_grating_lobes`, `steeringCorr2D_upafAPV_6_sign_typo_lt_one`.

## Source correspondence

* Wenyan Ma, Lipeng Zhu, and Rui Zhang, `arXiv:2405.01215v1` (`manuscript.tex`): Section II-B
  (`114–144`), Section III-B (`225–230`), Section V-A (`456–461`), and Section V-B (`546`).

## Formalization notes

* **Section II-B (`manuscript.tex:140`)**: Non-orthogonality of `steeringVec1D lam x uBar` to `Uz`
  (`musicNullDenom ≠ 0`) holds if and only if `steeringCorr1D lam x u uBar < 1`; for sparse
  arrays it fails at grating lobes (witnessed by `musicNullDenom_ulafAPV_16_example_eq_zero`).
* **MUSIC optimality (`\eqref{MUSIC1D}`, `\eqref{MUSIC2D}`)**: Because `musicObjective` uses real
  `0⁻¹ = 0` totalization at exact nulls of `Uz^H α`, global optimality of the true AoA is stated
  via minimization of `musicNullDenom` (`musicNullDenom_steeringVec1D_le`,
  `musicNullDenom_steeringVec1D_lt_iff`, `musicNullDenom_steeringVec2D_le`,
  `musicNullDenom_steeringVec2D_lt_iff`).
* **Section V-B (`manuscript.tex:546`)**: For `θ = 45°`, `φ = 60°` on the `6 × 6` UPAF (`A = 5λ`),
  the true AoA `[√2/4, √2/2]^T` is rounded in the text to `[0.35, 0.71]^T`, whose `ℤ²`-shifted
  grating lobes are `[0.35, -0.29]^T`, `[-0.65, -0.29]^T`, `[-0.65, 0.71]^T` (rounded in the
  text to `[0.35, -0.28]^T`, `[-0.64, -0.28]^T`, `[-0.64, 0.71]^T`). Moreover, `[-0.64, 0.28]^T`
  printed in `manuscript.tex:546` omits a minus sign on `0.28` and has correlation `< 1`
  (`steeringCorr2D_upafAPV_6_sign_typo_lt_one`).
-/

public section

namespace Papers.arxiv_2405_01215

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder InnerProductSpace

/-! ### Real–Complex Matrix Equivalence and Multi-Snapshot CSCG Law -/

/-- Continuous `ℝ`-linear equivalence identifying `EuclideanSpace ℝ (Fin N × Fin T × Bool)` of
stacked `(Re, Im)` entries with `Matrix (Fin N) (Fin T) ℂ`. -/
noncomputable def complexMatrixCLE (N T : ℕ) :
    EuclideanSpace ℝ (Fin N × Fin T × Bool) ≃L[ℝ] Matrix (Fin N) (Fin T) ℂ where
  toFun y := Matrix.of fun n t ↦ (⟨y (n, t, false), y (n, t, true)⟩ : ℂ)
  map_add' x y := by ext n t; apply Complex.ext <;> simp
  map_smul' c x := by ext n t; apply Complex.ext <;> simp
  invFun Y := (EuclideanSpace.equiv (Fin N × Fin T × Bool) ℝ).symm fun p ↦
    if p.2.2 then (Y p.1 p.2.1).im else (Y p.1 p.2.1).re
  left_inv y := by ext ⟨n, t, b⟩; cases b <;> rfl
  right_inv Y := by ext n t; apply Complex.ext <;> rfl
  continuous_toFun := continuous_pi fun n ↦ continuous_pi fun t ↦ by
    have hfun : (fun y : EuclideanSpace ℝ (Fin N × Fin T × Bool) ↦
        (⟨y (n, t, false), y (n, t, true)⟩ : ℂ)) =
        fun y ↦ (y (n, t, false) : ℂ) + (y (n, t, true) : ℂ) * Complex.I := by
      ext y; apply Complex.ext <;> simp
    dsimp only [Matrix.of_apply]; rw [hfun]
    exact (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (n, t, false)).continuous).add
      ((Complex.continuous_ofReal.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (n, t, true)).continuous).mul continuous_const)
  continuous_invFun := (EuclideanSpace.equiv (Fin N × Fin T × Bool) ℝ).symm.continuous.comp
    (continuous_pi fun ⟨n, t, b⟩ ↦ by
      have heval : Continuous (fun Y : Matrix (Fin N) (Fin T) ℂ ↦ Y n t) :=
        (continuous_apply t).comp (continuous_apply n)
      cases b <;> [exact Complex.continuous_re.comp heval; exact Complex.continuous_im.comp heval])

theorem complexMatrixCLE_def (N T : ℕ) (y : EuclideanSpace ℝ (Fin N × Fin T × Bool)) :
    complexMatrixCLE N T y = Matrix.of fun n t ↦ (⟨y (n, t, false), y (n, t, true)⟩ : ℂ) := by rfl
@[simp] theorem complexMatrixCLE_apply (N T : ℕ) (y : EuclideanSpace ℝ (Fin N × Fin T × Bool))
    (n : Fin N) (t : Fin T) :
    complexMatrixCLE N T y n t = (⟨y (n, t, false), y (n, t, true)⟩ : ℂ) := by rfl
theorem complexMatrixCLE_symm_apply (N T : ℕ) (Y : Matrix (Fin N) (Fin T) ℂ)
    (p : Fin N × Fin T × Bool) :
    (complexMatrixCLE N T).symm Y p = if p.2.2 then (Y p.1 p.2.1).im else (Y p.1 p.2.1).re := by rfl
@[simp] theorem complexMatrixCLE_symm_apply_false (N T : ℕ) (Y : Matrix (Fin N) (Fin T) ℂ)
    (n : Fin N) (t : Fin T) : (complexMatrixCLE N T).symm Y (n, t, false) = (Y n t).re := by rfl
@[simp] theorem complexMatrixCLE_symm_apply_true (N T : ℕ) (Y : Matrix (Fin N) (Fin T) ℂ)
    (n : Fin N) (t : Fin T) : (complexMatrixCLE N T).symm Y (n, t, true) = (Y n t).im := by rfl

/-- Measurable equivalence identifying `EuclideanSpace ℝ (Fin N × Fin T × Bool)` with
`Matrix (Fin N) (Fin T) ℂ` induced by `complexMatrixCLE`. -/
noncomputable def complexMatrixMeasurableEquiv (N T : ℕ) :
    EuclideanSpace ℝ (Fin N × Fin T × Bool) ≃ᵐ Matrix (Fin N) (Fin T) ℂ :=
  (complexMatrixCLE N T).toHomeomorph.toMeasurableEquiv

theorem complexMatrixMeasurableEquiv_def (N T : ℕ) :
    complexMatrixMeasurableEquiv N T =
      (complexMatrixCLE N T).toHomeomorph.toMeasurableEquiv := by rfl
@[simp] theorem complexMatrixMeasurableEquiv_apply (N T : ℕ)
    (y : EuclideanSpace ℝ (Fin N × Fin T × Bool)) :
    complexMatrixMeasurableEquiv N T y = complexMatrixCLE N T y := by rfl
@[simp] theorem complexMatrixMeasurableEquiv_symm_apply (N T : ℕ) (Y : Matrix (Fin N) (Fin T) ℂ) :
    (complexMatrixMeasurableEquiv N T).symm Y = (complexMatrixCLE N T).symm Y := by rfl

/-- Stacked real mean vector for the noiseless multi-snapshot signal matrix `h s^T`. -/
noncomputable def cscgMeanVec {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ) :
    EuclideanSpace ℝ (Fin N × Fin T × Bool) :=
  (complexMatrixCLE N T).symm (Matrix.of fun n t ↦ h n * s t)

theorem cscgMeanVec_def {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ) :
    cscgMeanVec h s = (complexMatrixCLE N T).symm (Matrix.of fun n t ↦ h n * s t) := by rfl
theorem cscgMeanVec_apply {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ) (p : Fin N × Fin T × Bool) :
    cscgMeanVec h s p = if p.2.2 then (h p.1 * s p.2.1).im else (h p.1 * s p.2.1).re := by rfl
@[simp] theorem cscgMeanVec_apply_false {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ)
    (n : Fin N) (t : Fin T) : cscgMeanVec h s (n, t, false) = (h n * s t).re := by rfl
@[simp] theorem cscgMeanVec_apply_true {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ)
    (n : Fin N) (t : Fin T) : cscgMeanVec h s (n, t, true) = (h n * s t).im := by rfl
@[simp] theorem complexMatrixCLE_cscgMeanVec {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ) :
    complexMatrixCLE N T (cscgMeanVec h s) = Matrix.of fun n t ↦ h n * s t :=
  (complexMatrixCLE N T).apply_symm_apply _

/-- Multi-snapshot CSCG observation measure on `Matrix (Fin N) (Fin T) ℂ` for `Y = h s^T + Z` with
per-quadrature noise variance `σ^2 / 2`. -/
noncomputable def cscgSnapshotMeasure {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ) (σ : ℝ) :
    Measure (Matrix (Fin N) (Fin T) ℂ) :=
  (multivariateGaussian (cscgMeanVec h s) (((σ / Real.sqrt 2) ^ 2) • 1)).map
    (complexMatrixMeasurableEquiv N T)

theorem cscgSnapshotMeasure_def {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ) (σ : ℝ) :
    cscgSnapshotMeasure h s σ =
      (multivariateGaussian (cscgMeanVec h s) (((σ / Real.sqrt 2) ^ 2) • 1)).map
        (complexMatrixMeasurableEquiv N T) := by rfl

/-- The multi-snapshot CSCG observation measure is a probability measure. -/
instance isProbabilityMeasure_cscgSnapshotMeasure {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ)
    (σ : ℝ) : IsProbabilityMeasure (cscgSnapshotMeasure h s σ) :=
  ⟨by rw [cscgSnapshotMeasure_def,
      Measure.map_apply (complexMatrixMeasurableEquiv N T).measurable .univ]; simp⟩

private lemma memLp_two_coord_multivariateGaussian {α : Type*} [Fintype α] [DecidableEq α]
    (m : EuclideanSpace ℝ α) (S : Matrix α α ℝ) (p : α) :
    MemLp (fun y : EuclideanSpace ℝ α ↦ y p) 2 (multivariateGaussian m S) :=
  (EuclideanSpace.proj (𝕜 := ℝ) p).comp_memLp' (IsGaussian.memLp_two_id (μ := _))

private lemma integrable_centered_mul_multivariateGaussian {α : Type*} [Fintype α]
    [DecidableEq α] (m : EuclideanSpace ℝ α) (S : Matrix α α ℝ) (p q : α) :
    Integrable (fun y : EuclideanSpace ℝ α ↦ (y p - m p) * (y q - m q))
      (multivariateGaussian m S) :=
  ((memLp_two_coord_multivariateGaussian m S p).sub (memLp_const _)).integrable_mul
    ((memLp_two_coord_multivariateGaussian m S q).sub (memLp_const _))

private lemma integral_centered_mul_multivariateGaussian {α : Type*} [Fintype α]
    [DecidableEq α] (m : EuclideanSpace ℝ α) {τ : ℝ} (p q : α) :
    ∫ y, (y p - m p) * (y q - m q) ∂(multivariateGaussian m ((τ ^ 2) • 1)) =
      if p = q then τ ^ 2 else 0 := by
  have hcov := covariance_eval_multivariateGaussian (μ := m)
    (Matrix.PosDef.one.posSemidef.smul (sq_nonneg τ)) p q
  rw [covariance, TauCeti.Probability.integral_eval_multivariateGaussian,
    TauCeti.Probability.integral_eval_multivariateGaussian] at hcov
  simpa [Matrix.one_apply] using hcov

/-- Every entry `Y ↦ Y n t` is integrable under `cscgSnapshotMeasure h s σ`. -/
theorem integrable_entry_cscgSnapshotMeasure {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ) (σ : ℝ)
    (n : Fin N) (t : Fin T) :
    Integrable (fun Y : Matrix (Fin N) (Fin T) ℂ ↦ Y n t) (cscgSnapshotMeasure h s σ) := by
  rw [cscgSnapshotMeasure_def, integrable_map_measure Matrix.measurable_apply.aestronglyMeasurable
    (complexMatrixMeasurableEquiv N T).measurable.aemeasurable]
  set S : Matrix (Fin N × Fin T × Bool) (Fin N × Fin T × Bool) ℝ := ((σ / Real.sqrt 2) ^ 2) • 1
  refine ((Complex.ofRealCLM.integrable_comp ((memLp_two_coord_multivariateGaussian
      (cscgMeanVec h s) S (n, t, false)).integrable one_le_two)).add
    ((Complex.ofRealCLM.integrable_comp ((memLp_two_coord_multivariateGaussian (cscgMeanVec h s) S
      (n, t, true)).integrable one_le_two)).mul_const Complex.I)).congr (ae_of_all _ fun y ↦ ?_)
  change (y (n, t, false) : ℂ) + (y (n, t, true) : ℂ) * Complex.I = complexMatrixCLE N T y n t
  apply Complex.ext <;> simp

/-- Entrywise expectation `E[Y_{n, t}] = h_n s_t` under the CSCG multi-snapshot law. -/
theorem integral_entry_cscgSnapshotMeasure {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ) (σ : ℝ)
    (n : Fin N) (t : Fin T) : ∫ Y, Y n t ∂(cscgSnapshotMeasure h s σ) = h n * s t := by
  have hint := integrable_entry_cscgSnapshotMeasure h s σ n t
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint, cscgSnapshotMeasure_def]
    simp_rw [Complex.reCLM_apply]
    have hmeas : Measurable fun Y : Matrix (Fin N) (Fin T) ℂ ↦ (Y n t).re :=
      Complex.measurable_re.comp Matrix.measurable_apply
    rw [integral_map (complexMatrixMeasurableEquiv N T).measurable.aemeasurable
      hmeas.aestronglyMeasurable]
    exact TauCeti.Probability.integral_eval_multivariateGaussian _ _ (n, t, false)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint, cscgSnapshotMeasure_def]
    simp_rw [Complex.imCLM_apply]
    have hmeas : Measurable fun Y : Matrix (Fin N) (Fin T) ℂ ↦ (Y n t).im :=
      Complex.measurable_im.comp Matrix.measurable_apply
    rw [integral_map (complexMatrixMeasurableEquiv N T).measurable.aemeasurable
      hmeas.aestronglyMeasurable]
    exact TauCeti.Probability.integral_eval_multivariateGaussian _ _ (n, t, true)

private lemma integrable_and_integral_sub_mul_star_cscg {N T : ℕ} (h : Fin N → ℂ)
    (s : Fin T → ℂ) (σ : ℝ) (m n : Fin N) (t₁ t₂ : Fin T) :
    Integrable (fun Y : Matrix (Fin N) (Fin T) ℂ ↦
        (Y m t₁ - h m * s t₁) * star (Y n t₂ - h n * s t₂)) (cscgSnapshotMeasure h s σ) ∧
      ∫ Y, (Y m t₁ - h m * s t₁) * star (Y n t₂ - h n * s t₂) ∂(cscgSnapshotMeasure h s σ) =
        if m = n ∧ t₁ = t₂ then ((σ ^ 2 : ℝ) : ℂ) else 0 := by
  have hmeas : Measurable (fun Y : Matrix (Fin N) (Fin T) ℂ ↦
      (Y m t₁ - h m * s t₁) * star (Y n t₂ - h n * s t₂)) :=
    (Matrix.measurable_apply.sub measurable_const).mul
      (continuous_star.measurable.comp (Matrix.measurable_apply.sub measurable_const))
  set μ := cscgMeanVec h s; set τ := σ / Real.sqrt 2
  set S : Matrix (Fin N × Fin T × Bool) (Fin N × Fin T × Bool) ℝ := (τ ^ 2) • 1
  have hrr := integrable_centered_mul_multivariateGaussian μ S (m, t₁, false) (n, t₂, false)
  have hii := integrable_centered_mul_multivariateGaussian μ S (m, t₁, true) (n, t₂, true)
  have hir := integrable_centered_mul_multivariateGaussian μ S (m, t₁, true) (n, t₂, false)
  have hri := integrable_centered_mul_multivariateGaussian μ S (m, t₁, false) (n, t₂, true)
  let gRe : EuclideanSpace ℝ (Fin N × Fin T × Bool) → ℝ := fun y ↦
    (y (m, t₁, false) - μ (m, t₁, false)) * (y (n, t₂, false) - μ (n, t₂, false)) +
      (y (m, t₁, true) - μ (m, t₁, true)) * (y (n, t₂, true) - μ (n, t₂, true))
  let gIm : EuclideanSpace ℝ (Fin N × Fin T × Bool) → ℝ := fun y ↦
    (y (m, t₁, true) - μ (m, t₁, true)) * (y (n, t₂, false) - μ (n, t₂, false)) -
      (y (m, t₁, false) - μ (m, t₁, false)) * (y (n, t₂, true) - μ (n, t₂, true))
  have hgRe : Integrable gRe (multivariateGaussian μ S) := hrr.add hii
  have hgIm : Integrable gIm (multivariateGaussian μ S) := hir.sub hri
  have hre_int := Complex.ofRealCLM.integrable_comp hgRe
  have him_int := (Complex.ofRealCLM.integrable_comp hgIm).mul_const Complex.I
  have hpull : (fun y ↦ (complexMatrixCLE N T y m t₁ - h m * s t₁) *
      star (complexMatrixCLE N T y n t₂ - h n * s t₂)) =
      fun y ↦ Complex.ofRealCLM (gRe y) + Complex.ofRealCLM (gIm y) * Complex.I := by
    ext y; apply Complex.ext <;> simp [gRe, gIm, μ] <;> ring
  have hint : Integrable (fun Y : Matrix (Fin N) (Fin T) ℂ ↦
      (Y m t₁ - h m * s t₁) * star (Y n t₂ - h n * s t₂)) (cscgSnapshotMeasure h s σ) := by
    rw [cscgSnapshotMeasure_def, integrable_map_measure hmeas.aestronglyMeasurable
      (complexMatrixMeasurableEquiv N T).measurable.aemeasurable]
    exact (hre_int.add him_int).congr (ae_of_all _ fun y ↦ (congrFun hpull y).symm)
  refine ⟨hint, ?_⟩
  rw [cscgSnapshotMeasure_def, integral_map
    (complexMatrixMeasurableEquiv N T).measurable.aemeasurable hmeas.aestronglyMeasurable]
  simp_rw [complexMatrixMeasurableEquiv_apply]
  rw [hpull, integral_add hre_int him_int, integral_mul_const,
    Complex.ofRealCLM.integral_comp_comm hgRe, Complex.ofRealCLM.integral_comp_comm hgIm,
    integral_add hrr hii, integral_sub hir hri,
    integral_centered_mul_multivariateGaussian μ (m, t₁, false) (n, t₂, false),
    integral_centered_mul_multivariateGaussian μ (m, t₁, true) (n, t₂, true),
    integral_centered_mul_multivariateGaussian μ (m, t₁, true) (n, t₂, false),
    integral_centered_mul_multivariateGaussian μ (m, t₁, false) (n, t₂, true)]
  simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte, sub_self, Complex.ofRealCLM_apply,
    Complex.ofReal_zero, zero_mul, add_zero]
  by_cases hmn : m = n ∧ t₁ = t₂
  · rcases hmn with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    congr 1; dsimp [τ]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  · simp [hmn]

/-- Entrywise circularly symmetric AWGN second-moment identity. -/
theorem integral_sub_mul_star_cscgSnapshotMeasure {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ)
    (σ : ℝ) (m n : Fin N) (t₁ t₂ : Fin T) :
    ∫ Y, (Y m t₁ - h m * s t₁) * star (Y n t₂ - h n * s t₂) ∂(cscgSnapshotMeasure h s σ) =
      if m = n ∧ t₁ = t₂ then ((σ ^ 2 : ℝ) : ℂ) else 0 :=
  (integrable_and_integral_sub_mul_star_cscg h s σ m n t₁ t₂).2

/-- Per-entry noise variance `E[‖Y_{n, t} - h_n s_t‖^2] = σ^2` under `cscgSnapshotMeasure`. -/
theorem integral_norm_sub_sq_cscgSnapshotMeasure {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ)
    (σ : ℝ) (n : Fin N) (t : Fin T) :
    ∫ Y, ‖Y n t - h n * s t‖ ^ 2 ∂(cscgSnapshotMeasure h s σ) = σ ^ 2 := by
  have hint := (integrable_and_integral_sub_mul_star_cscg h s σ n n t t).1
  have hre : (fun Y : Matrix (Fin N) (Fin T) ℂ ↦ ‖Y n t - h n * s t‖ ^ 2) =
      fun Y ↦ Complex.reCLM ((Y n t - h n * s t) * star (Y n t - h n * s t)) := by
    ext Y; rw [Complex.reCLM_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  rw [hre, Complex.reCLM.integral_comp_comm hint, integral_sub_mul_star_cscgSnapshotMeasure]
  simp only [and_self, ↓reduceIte, Complex.reCLM_apply, Complex.ofReal_re]

private lemma integrable_and_integral_mul_star_cscgSnapshotMeasure {N T : ℕ} (h : Fin N → ℂ)
    (s : Fin T → ℂ) (σ : ℝ) (m n : Fin N) (t : Fin T) :
    Integrable (fun Y : Matrix (Fin N) (Fin T) ℂ ↦ Y m t * star (Y n t))
        (cscgSnapshotMeasure h s σ) ∧
      ∫ Y, Y m t * star (Y n t) ∂(cscgSnapshotMeasure h s σ) =
        ((‖s t‖ ^ 2 : ℝ) : ℂ) * (h m * star (h n)) +
          if m = n then ((σ ^ 2 : ℝ) : ℂ) else 0 := by
  have hz := (integrable_and_integral_sub_mul_star_cscg h s σ m n t t).1
  have hm := integrable_entry_cscgSnapshotMeasure h s σ m t
  have hn : Integrable (fun Y ↦ star (Y n t)) (cscgSnapshotMeasure h s σ) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (integrable_entry_cscgSnapshotMeasure h s σ n t)
  have hf₁ : Integrable (fun Y ↦ (Y m t - h m * s t) * star (Y n t - h n * s t) +
      Y m t * star (h n * s t)) (cscgSnapshotMeasure h s σ) := hz.add (hm.mul_const _)
  have hf₂ : Integrable (fun Y ↦ ((Y m t - h m * s t) * star (Y n t - h n * s t) +
      Y m t * star (h n * s t)) + h m * s t * star (Y n t)) (cscgSnapshotMeasure h s σ) :=
    hf₁.add (hn.const_mul _)
  have hf₃ : Integrable (fun _ : Matrix (Fin N) (Fin T) ℂ ↦ h m * s t * star (h n * s t))
      (cscgSnapshotMeasure h s σ) := integrable_const _
  have hexp : (fun Y : Matrix (Fin N) (Fin T) ℂ ↦ Y m t * star (Y n t)) =
      fun Y ↦ (((Y m t - h m * s t) * star (Y n t - h n * s t) + Y m t * star (h n * s t)) +
        h m * s t * star (Y n t)) - h m * s t * star (h n * s t) := by
    ext Y; rw [star_sub]; ring
  refine ⟨(hf₂.sub hf₃).congr (ae_of_all _ fun Y ↦ (congrFun hexp Y).symm), ?_⟩
  have hconj : ∫ Y, star (Y n t) ∂(cscgSnapshotMeasure h s σ) =
      star (∫ Y, Y n t ∂(cscgSnapshotMeasure h s σ)) :=
    Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      (integrable_entry_cscgSnapshotMeasure h s σ n t)
  rw [hexp, integral_sub hf₂ hf₃, integral_add hf₁ (hn.const_mul _),
    integral_add hz (hm.mul_const _), integral_sub_mul_star_cscgSnapshotMeasure,
    integral_mul_const, integral_const_mul, integral_const, integral_entry_cscgSnapshotMeasure,
    hconj, integral_entry_cscgSnapshotMeasure]
  have hst : h m * s t * star (h n * s t) = ((‖s t‖ ^ 2 : ℝ) : ℂ) * (h m * star (h n)) := by
    have hs : s t * star (s t) = ((‖s t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [star_mul', show h m * s t * (star (h n) * star (s t)) =
      (s t * star (s t)) * (h m * star (h n)) by ring, hs]
  simp only [and_true, probReal_univ, one_smul, hst]; ring

private lemma integral_finset_sum_complex {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℂ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ ∧
      ∫ ω, (∑ a ∈ s, f a ω) ∂μ = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rcases ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) with ⟨hs_int, hs_eq⟩
      have ha_int := hf a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

/-- Multi-snapshot sample-covariance expectation identity: for `0 < T`, `E[(1 / T) Y Y^H]` under
`cscgSnapshotMeasure` equals `ensembleCovMatrix h s σ`. -/
theorem integral_sampleCovMatrix_eq_ensembleCovMatrix {N T : ℕ} (hT : 0 < T)
    (h : Fin N → ℂ) (s : Fin T → ℂ) (σ : ℝ) (m n : Fin N) :
    ∫ Y, Matrix.sampleCovariance Y m n ∂(cscgSnapshotMeasure h s σ) =
      ensembleCovMatrix h s σ m n := by
  simp_rw [Matrix.sampleCovariance_apply, Fintype.card_fin, Complex.real_smul,
    one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [integral_const_mul, (integral_finset_sum_complex Finset.univ fun t _ ↦
    (integrable_and_integral_mul_star_cscgSnapshotMeasure h s σ m n t).1).2]
  simp_rw [(integrable_and_integral_mul_star_cscgSnapshotMeasure h s σ m n _).2]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ensembleCovMatrix_apply, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast]
  have hTne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  by_cases hmn : m = n <;> simp only [hmn, ↓reduceIte, mul_zero, add_zero] <;> field_simp [hTne]

private lemma ensembleCovMatrix_mul_eq {N T : ℕ} {β : ℂ} (α : Fin N → ℂ) {s : Fin T → ℂ}
    {σ P : ℝ} (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P) :
    ensembleCovMatrix (fun n ↦ β * α n) s σ =
      ((P * ‖β‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec α (star α) + ((σ ^ 2 : ℝ) : ℂ) • 1 := by
  ext m n; simp only [ensembleCovMatrix_apply, hP, star_mul', Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one,
    mul_zero]; congr 1
  have hβ : β * star β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show (P : ℂ) * (β * α m * (star β * star (α n))) =
    (P : ℂ) * (β * star β) * (α m * star (α n)) by ring, hβ, Complex.ofReal_mul]

/-- Constant-average-power decomposition of the 1D LoS ensemble covariance matrix. -/
theorem ensembleCovMatrix_losChannel1D_eq {N T : ℕ} {lam : ℝ} {β : ℂ} {x : Fin N → ℝ} {u : ℝ}
    {s : Fin T → ℂ} {σ P : ℝ} (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P) :
    ensembleCovMatrix (losChannel1D lam β x u) s σ =
      ((P * ‖β‖ ^ 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (steeringVec1D lam x u) (star (steeringVec1D lam x u)) +
        ((σ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [losChannel1D_def]; exact ensembleCovMatrix_mul_eq (steeringVec1D lam x u) hP

/-- Constant-average-power decomposition of the 2D LoS ensemble covariance matrix. -/
theorem ensembleCovMatrix_losChannel2D_eq {N T : ℕ} {lam : ℝ} {β : ℂ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} {η : Fin 2 → ℝ} {s : Fin T → ℂ} {σ P : ℝ}
    (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P) :
    ensembleCovMatrix (losChannel2D lam β r η) s σ =
      ((P * ‖β‖ ^ 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (steeringVec2D lam r η) (star (steeringVec2D lam r η)) +
        ((σ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [losChannel2D_def]; exact ensembleCovMatrix_mul_eq (steeringVec2D lam r η) hP

/-! ### Signal/Noise Subspace Eigenstructure and MUSIC Spectrum Identities -/

private lemma vecMulVec_star_mulVec {N : ℕ} (α w : Fin N → ℂ) :
    Matrix.vecMulVec α (star α) *ᵥ w = (star α ⬝ᵥ w) • α := by
  ext m; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma star_dotProduct_self_of_norm_sq {N : ℕ} {α : Fin N → ℂ}
    (hα : ∑ n : Fin N, ‖α n‖ ^ 2 = (N : ℝ)) : star α ⬝ᵥ α = (N : ℂ) := by
  rw [dotProduct]
  have hterm : ∀ n : Fin N, star (α n) * α n = ((‖α n‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [Pi.star_apply, hterm, ← Complex.ofReal_sum, hα, Complex.ofReal_natCast]

private lemma ensembleCovMatrix_mul_mulVec_self {N T : ℕ} {β : ℂ} {α : Fin N → ℂ} {s : Fin T → ℂ}
    {σ P : ℝ} (hα : ∑ n : Fin N, ‖α n‖ ^ 2 = (N : ℝ))
    (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P) :
    ensembleCovMatrix (fun n ↦ β * α n) s σ *ᵥ α =
      (((N : ℝ) * P * ‖β‖ ^ 2 + σ ^ 2 : ℝ) : ℂ) • α := by
  rw [ensembleCovMatrix_mul_eq α hP, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, vecMulVec_star_mulVec, star_dotProduct_self_of_norm_sq hα]
  ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

private lemma ensembleCovMatrix_mul_mulVec_of_orthog {N T : ℕ} {β : ℂ} {α w : Fin N → ℂ}
    {s : Fin T → ℂ} {σ : ℝ} (hw : star α ⬝ᵥ w = 0) :
    ensembleCovMatrix (fun n ↦ β * α n) s σ *ᵥ w = ((σ ^ 2 : ℝ) : ℂ) • w := by
  rw [ensembleCovMatrix_mul_eq α rfl, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, vecMulVec_star_mulVec, hw, zero_smul, smul_zero, zero_add]

/-- Signal-subspace eigenvector identity for the 1D LoS ensemble covariance matrix. -/
theorem ensembleCovMatrix_losChannel1D_mulVec_steeringVec1D {N T : ℕ} {lam : ℝ} {β : ℂ}
    {x : Fin N → ℝ} {u : ℝ} {s : Fin T → ℂ} {σ P : ℝ}
    (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P) :
    ensembleCovMatrix (losChannel1D lam β x u) s σ *ᵥ steeringVec1D lam x u =
      (((N : ℝ) * P * ‖β‖ ^ 2 + σ ^ 2 : ℝ) : ℂ) • steeringVec1D lam x u := by
  rw [losChannel1D_def]
  exact ensembleCovMatrix_mul_mulVec_self (sum_norm_sq_steeringVec1D _ _ _) hP

/-- Noise-subspace eigenvector identity for the 1D LoS ensemble covariance matrix. -/
theorem ensembleCovMatrix_losChannel1D_mulVec_of_orthog {N T : ℕ} {lam : ℝ} {β : ℂ}
    {x : Fin N → ℝ} {u : ℝ} {s : Fin T → ℂ} {σ : ℝ} {w : Fin N → ℂ}
    (hw : star (steeringVec1D lam x u) ⬝ᵥ w = 0) :
    ensembleCovMatrix (losChannel1D lam β x u) s σ *ᵥ w = ((σ ^ 2 : ℝ) : ℂ) • w := by
  rw [losChannel1D_def]; exact ensembleCovMatrix_mul_mulVec_of_orthog hw

/-- Signal-subspace eigenvector identity for the 2D LoS ensemble covariance matrix. -/
theorem ensembleCovMatrix_losChannel2D_mulVec_steeringVec2D {N T : ℕ} {lam : ℝ} {β : ℂ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} {η : Fin 2 → ℝ} {s : Fin T → ℂ} {σ P : ℝ}
    (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P) :
    ensembleCovMatrix (losChannel2D lam β r η) s σ *ᵥ steeringVec2D lam r η =
      (((N : ℝ) * P * ‖β‖ ^ 2 + σ ^ 2 : ℝ) : ℂ) • steeringVec2D lam r η := by
  rw [losChannel2D_def]
  exact ensembleCovMatrix_mul_mulVec_self (sum_norm_sq_steeringVec2D _ _ _) hP

/-- Noise-subspace eigenvector identity for the 2D LoS ensemble covariance matrix. -/
theorem ensembleCovMatrix_losChannel2D_mulVec_of_orthog {N T : ℕ} {lam : ℝ} {β : ℂ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} {η : Fin 2 → ℝ} {s : Fin T → ℂ} {σ : ℝ}
    {w : Fin N → ℂ} (hw : star (steeringVec2D lam r η) ⬝ᵥ w = 0) :
    ensembleCovMatrix (losChannel2D lam β r η) s σ *ᵥ w = ((σ ^ 2 : ℝ) : ℂ) • w := by
  rw [losChannel2D_def]; exact ensembleCovMatrix_mul_mulVec_of_orthog hw

/-- Predicate stating that `Uz` resolves the noise-subspace projector `I_N - (1 / N) α₀ α₀^H`. -/
def IsNoiseSubspaceBasis {N M : ℕ} (α₀ : Fin N → ℂ) (Uz : Matrix (Fin N) (Fin M) ℂ) : Prop :=
  Uz * Uzᴴ = 1 - ((N : ℂ)⁻¹) • Matrix.vecMulVec α₀ (star α₀)
theorem isNoiseSubspaceBasis_def {N M : ℕ} (α₀ : Fin N → ℂ) (Uz : Matrix (Fin N) (Fin M) ℂ) :
    IsNoiseSubspaceBasis α₀ Uz =
      (Uz * Uzᴴ = 1 - ((N : ℂ)⁻¹) • Matrix.vecMulVec α₀ (star α₀)) := by rfl
@[simp] theorem isNoiseSubspaceBasis_iff {N M : ℕ} (α₀ : Fin N → ℂ)
    (Uz : Matrix (Fin N) (Fin M) ℂ) :
    IsNoiseSubspaceBasis α₀ Uz ↔ Uz * Uzᴴ = 1 - ((N : ℂ)⁻¹) • Matrix.vecMulVec α₀ (star α₀) := by
  rfl

/-- Existence of an orthonormal `N × (N - 1)` noise-subspace basis matrix `Uz` satisfying
`Uz^H Uz = I_{N - 1}`, `Uz^H α₀ = 0`, and `IsNoiseSubspaceBasis α₀ Uz` for every nonempty vector
`α₀ : Fin N → ℂ` with unit-modulus entries. -/
theorem exists_isNoiseSubspaceBasis {N : ℕ} (hN : 0 < N) {α₀ : Fin N → ℂ}
    (hα₀ : ∀ n : Fin N, ‖α₀ n‖ = 1) :
    ∃ Uz : Matrix (Fin N) (Fin (N - 1)) ℂ,
      Uzᴴ * Uz = 1 ∧ Uzᴴ *ᵥ α₀ = 0 ∧ IsNoiseSubspaceBasis α₀ Uz := by
  let v₀ : EuclideanSpace ℂ (Fin N) := (EuclideanSpace.equiv (Fin N) ℂ).symm α₀
  have hv₀_inner : ⟪v₀, v₀⟫_ℂ = (N : ℂ) := by
    rw [PiLp.inner_apply]
    have hterm : ∀ n : Fin N, ⟪v₀ n, v₀ n⟫_ℂ = (1 : ℂ) := fun n ↦ by
      rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      change ((‖α₀ n‖ ^ 2 : ℝ) : ℂ) = 1; rw [hα₀ n]; norm_num
    simp_rw [hterm]; simp
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
    hN_ne (by rw [h0, inner_zero_left] at hv₀_inner; exact hv₀_inner.symm)
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := ℂ ∙ v₀
  have hdim_sum := Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace, Fintype.card_fin, finrank_span_singleton hv₀_ne] at hdim_sum
  let b : OrthonormalBasis (Fin (N - 1)) ℂ Kᗮ :=
    (stdOrthonormalBasis ℂ Kᗮ).reindex (finCongr (by omega))
  let Uz : Matrix (Fin N) (Fin (N - 1)) ℂ := Matrix.of fun n k ↦ (b k : EuclideanSpace ℂ (Fin N)) n
  have hb_orth_v₀ : ∀ k : Fin (N - 1), ⟪(b k : EuclideanSpace ℂ (Fin N)), v₀⟫_ℂ = 0 := fun k ↦ by
    have hmem := (b k).property; rw [Submodule.mem_orthogonal] at hmem
    exact inner_eq_zero_symm.mp (hmem v₀ (Submodule.mem_span_singleton_self v₀))
  refine ⟨Uz, ?_, ?_, ?_⟩
  · ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ n : Fin N, (Uzᴴ j n) * Uz n k = ⟪b j, b k⟫_ℂ := by
      rw [Submodule.coe_inner, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun n _ ↦ by simp [Uz, RCLike.inner_apply, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal]
  · ext k; rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hinner : ∑ n : Fin N, Uzᴴ k n * α₀ n = ⟪(b k : EuclideanSpace ℂ (Fin N)), v₀⟫_ℂ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun n _ ↦ by simp [Uz, v₀, RCLike.inner_apply, mul_comm]
    rw [hinner, hb_orth_v₀ k]
  · rw [isNoiseSubspaceBasis_iff]; ext m n
    let e_n : EuclideanSpace ℂ (Fin N) := (EuclideanSpace.equiv (Fin N) ℂ).symm (Pi.single n 1)
    let c : ℂ := (N : ℂ)⁻¹ * ⟪v₀, e_n⟫_ℂ
    let w : EuclideanSpace ℂ (Fin N) := e_n - c • v₀
    have hw_mem : w ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
      rw [inner_smul_left, inner_sub_right, inner_smul_right, hv₀_inner,
        show c * (N : ℂ) = ⟪v₀, e_n⟫_ℂ by dsimp [c]; field_simp [hN_ne], sub_self, mul_zero]
    let eval_m : Kᗮ →ₗ[ℂ] ℂ :=
      (LinearMap.proj m).comp ((EuclideanSpace.equiv (Fin N) ℂ).toLinearMap.comp Kᗮ.subtype)
    have hsum_val := congrArg eval_m (b.sum_repr ⟨w, hw_mem⟩)
    simp only [map_sum, map_smul, eval_m, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, Submodule.coe_subtype,
      OrthonormalBasis.repr_apply_apply, Submodule.coe_inner, smul_eq_mul] at hsum_val
    have hbk_w : ∀ k : Fin (N - 1), ⟪(b k : EuclideanSpace ℂ (Fin N)), w⟫_ℂ = star (Uz n k) := by
      intro k; dsimp [w]; rw [inner_sub_right, inner_smul_right, hb_orth_v₀ k, mul_zero, sub_zero,
        PiLp.inner_apply]; simp [e_n, Uz, RCLike.inner_apply]
    have hv₀_en : ⟪v₀, e_n⟫_ℂ = star (α₀ n) := by
      rw [PiLp.inner_apply]; simp [v₀, e_n, RCLike.inner_apply]
    have hw_m : (EuclideanSpace.equiv (Fin N) ℂ) w m =
        (if m = n then (1 : ℂ) else 0) - (N : ℂ)⁻¹ * star (α₀ n) * α₀ m := by
      change (e_n - c • v₀).ofLp m = _
      dsimp [c, v₀, e_n]; rw [hv₀_en]; by_cases hmn : m = n <;> simp [hmn]
    rw [Matrix.mul_apply, show ∑ k : Fin (N - 1), Uz m k * (Uzᴴ k n) =
      ∑ k : Fin (N - 1), ⟪(b k : EuclideanSpace ℂ (Fin N)), w⟫_ℂ *
        (EuclideanSpace.equiv (Fin N) ℂ) (b k : EuclideanSpace ℂ (Fin N)) m from
      Finset.sum_congr rfl fun k _ ↦ by rw [hbk_w k]; dsimp [Uz]; exact mul_comm _ _,
      hsum_val, hw_m]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul]; ring

/-- Block unitary eigendecomposition of `ensembleCovMatrix (β • α₀) s σ`: extending an
`N × (N - 1)` noise-subspace basis `Uz` (`IsNoiseSubspaceBasis α₀ Uz`) by the normalized signal
direction `(√N)⁻¹ • α₀` produces an `N × N` unitary matrix `U` diagonalizing
`ensembleCovMatrix (β • α₀) s σ` into `[γ_s, σ^2, ..., σ^2]`. -/
theorem ensembleCovMatrix_eq_unitary_mul_diagonal {N T : ℕ} (hN : 0 < N) {α₀ : Fin N → ℂ}
    {Uz : Matrix (Fin N) (Fin (N - 1)) ℂ}
    (hUz : IsNoiseSubspaceBasis α₀ Uz) (β : ℂ) (s : Fin T → ℂ) (σ : ℝ) :
    ∃ (U : Matrix (Fin N) (Fin N) ℂ) (γ : Fin N → ℂ),
      (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
        (∀ i : Fin N, U i ⟨0, hN⟩ = ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹ * α₀ i) ∧
        (∀ (i : Fin N) (j : Fin (N - 1)), U i ⟨j.val + 1, by omega⟩ = Uz i j) ∧
        γ ⟨0, hN⟩ = (N : ℂ) * (↑‖β‖ ^ 2 * ((∑ t : Fin T, (↑‖s t‖ ^ 2 : ℂ)) / (T : ℂ))) +
          ↑(σ ^ 2) ∧
        (∀ j : Fin (N - 1), γ ⟨j.val + 1, by omega⟩ = ↑(σ ^ 2)) ∧
        ensembleCovMatrix (β • α₀) s σ = U * Matrix.diagonal γ * Uᴴ := by
  let invSqrtN : ℂ := ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹
  let γs : ℂ :=
    (N : ℂ) * (↑‖β‖ ^ 2 * ((∑ t : Fin T, (↑‖s t‖ ^ 2 : ℂ)) / (T : ℂ))) + ↑(σ ^ 2)
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i k ↦
    if hk : k.val = 0 then invSqrtN * α₀ i else Uz i ⟨k.val - 1, by omega⟩
  let γ : Fin N → ℂ := fun k ↦ if k.val = 0 then γs else ↑(σ ^ 2)
  have hU0 : ∀ i : Fin N, U i ⟨0, hN⟩ = invSqrtN * α₀ i := fun i ↦ by simp [U]
  have hUj : ∀ (i : Fin N) (j : Fin (N - 1)), U i ⟨j.val + 1, by omega⟩ = Uz i j :=
    fun i j ↦ by simp [U]
  have hγ0 : γ ⟨0, hN⟩ = γs := by simp [γ]
  have hγj : ∀ j : Fin (N - 1), γ ⟨j.val + 1, by omega⟩ = ↑(σ ^ 2) := fun j ↦ by simp [γ]
  have hsum_split : ∀ g : Fin N → ℂ,
      ∑ k : Fin N, g k = g ⟨0, hN⟩ + ∑ j : Fin (N - 1), g ⟨j.val + 1, by omega⟩ := fun g ↦ by
    rw [← Equiv.sum_comp (finCongr (by omega : N - 1 + 1 = N)) g, Fin.sum_univ_succ]; rfl
  have hinvSqrt_sq : invSqrtN * star invSqrtN = (N : ℂ)⁻¹ := by
    change ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹ *
      starRingEnd ℂ ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹ = (N : ℂ)⁻¹
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]
  have hUz_entry : ∀ m n : Fin N, ∑ j : Fin (N - 1), Uz m j * star (Uz n j) =
      (if m = n then (1 : ℂ) else 0) - (N : ℂ)⁻¹ * (α₀ m * star (α₀ n)) := fun m n ↦ by
    have h := congrFun (congrFun ((isNoiseSubspaceBasis_iff α₀ Uz).mp hUz) m) n
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul] using h
  have hUU : U * Uᴴ = 1 := by
    ext m n; rw [Matrix.mul_apply, Matrix.one_apply, hsum_split]
    simp_rw [Matrix.conjTranspose_apply, hU0, hUj]
    rw [hUz_entry, show invSqrtN * α₀ m * star (invSqrtN * α₀ n) =
      (invSqrtN * star invSqrtN) * (α₀ m * star (α₀ n)) by rw [star_mul']; ring, hinvSqrt_sq]
    ring
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨U, γ, ⟨(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hUU, hUU⟩, hU0, hUj,
    hγ0, hγj, ?_⟩
  ext m n
  have hdiag : (U * Matrix.diagonal γ * Uᴴ) m n = ∑ k : Fin N, U m k * γ k * star (U n k) := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp [Matrix.diagonal_apply]
  rw [hdiag, hsum_split]
  simp_rw [hU0, hUj, hγ0, hγj]
  rw [show invSqrtN * α₀ m * γs * star (invSqrtN * α₀ n) =
    ((invSqrtN * star invSqrtN) * γs) * (α₀ m * star (α₀ n)) by rw [star_mul']; ring,
    hinvSqrt_sq, show ∑ j : Fin (N - 1), Uz m j * ↑(σ ^ 2) * star (Uz n j) =
      ↑(σ ^ 2) * ∑ j : Fin (N - 1), Uz m j * star (Uz n j) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hUz_entry]
  have hpow_s : (((∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) : ℝ) : ℂ) =
      (∑ t : Fin T, (↑‖s t‖ ^ 2 : ℂ)) / (T : ℂ) := by
    simp [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hβ : β * star β = ↑‖β‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [ensembleCovMatrix_apply, hpow_s]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  rw [show β * α₀ m * (star β * star (α₀ n)) = (β * star β) * (α₀ m * star (α₀ n)) by ring, hβ]
  dsimp [γs]; field_simp [hNne]; by_cases hmn : m = n <;> simp [hmn] <;> ring

private lemma musicNullDenom_eq_of_isNoiseSubspaceBasis {N M : ℕ} (hN : 0 < N)
    {α₀ α : Fin N → ℂ} {Uz : Matrix (Fin N) (Fin M) ℂ}
    (hα : ∑ n : Fin N, ‖α n‖ ^ 2 = (N : ℝ)) (hUz : IsNoiseSubspaceBasis α₀ Uz) :
    musicNullDenom α Uz =
      (N : ℝ) * (1 - ‖∑ n : Fin N, star (α₀ n) * α n‖ ^ 2 / (N : ℝ) ^ 2) := by
  rw [← re_dotProduct_star_mulVec_conjTranspose α Uz, (isNoiseSubspaceBasis_iff α₀ Uz).mp hUz,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, star_dotProduct_self_of_norm_sq hα]
  have hproj : star α ⬝ᵥ (Matrix.vecMulVec α₀ (star α₀) *ᵥ α) =
      ((‖∑ n : Fin N, star (α₀ n) * α n‖ ^ 2 : ℝ) : ℂ) := by
    rw [vecMulVec_star_mulVec, dotProduct_smul, smul_eq_mul]
    set S : ℂ := ∑ n : Fin N, star (α₀ n) * α n
    have hdot_S : star α ⬝ᵥ α₀ = star S := by
      rw [dotProduct, star_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Pi.star_apply, star_mul', star_star, mul_comm]
    rw [show star α₀ ⬝ᵥ α = S from rfl, hdot_S, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [hproj, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re]
  field_simp [show (N : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hN.ne']

/-- Exact 1D MUSIC spectrum–correlation identity. -/
theorem musicNullDenom_steeringVec1D_eq {N M : ℕ} (hN : 0 < N) {lam : ℝ} {x : Fin N → ℝ} {u : ℝ}
    {Uz : Matrix (Fin N) (Fin M) ℂ} (hUz : IsNoiseSubspaceBasis (steeringVec1D lam x u) Uz)
    (uBar : ℝ) :
    musicNullDenom (steeringVec1D lam x uBar) Uz = (N : ℝ) * (1 - steeringCorr1D lam x u uBar) := by
  rw [musicNullDenom_eq_of_isNoiseSubspaceBasis hN (sum_norm_sq_steeringVec1D _ _ _) hUz,
    steeringCorr1D_def]

/-- Exact 2D MUSIC spectrum–correlation identity. -/
theorem musicNullDenom_steeringVec2D_eq {N M : ℕ} (hN : 0 < N) {lam : ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} {η : Fin 2 → ℝ} {Uz : Matrix (Fin N) (Fin M) ℂ}
    (hUz : IsNoiseSubspaceBasis (steeringVec2D lam r η) Uz) (ηBar : Fin 2 → ℝ) :
    musicNullDenom (steeringVec2D lam r ηBar) Uz = (N : ℝ) * (1 - steeringCorr2D lam r η ηBar) := by
  rw [musicNullDenom_eq_of_isNoiseSubspaceBasis hN (sum_norm_sq_steeringVec2D _ _ _) hUz,
    steeringCorr2D_def]

/-- True-AoA nulling in 1D MUSIC: at `uBar = u`, `musicNullDenom` vanishes identically. -/
theorem musicNullDenom_steeringVec1D_self {N M : ℕ} (hN : 0 < N) {lam : ℝ} {x : Fin N → ℝ}
    {u : ℝ} {Uz : Matrix (Fin N) (Fin M) ℂ}
    (hUz : IsNoiseSubspaceBasis (steeringVec1D lam x u) Uz) :
    musicNullDenom (steeringVec1D lam x u) Uz = 0 := by
  rw [musicNullDenom_steeringVec1D_eq hN hUz u, steeringCorr1D_self hN]; ring

/-- True-AoA nulling in 2D MUSIC: at `ηBar = η`, `musicNullDenom` vanishes identically. -/
theorem musicNullDenom_steeringVec2D_self {N M : ℕ} (hN : 0 < N) {lam : ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} {η : Fin 2 → ℝ} {Uz : Matrix (Fin N) (Fin M) ℂ}
    (hUz : IsNoiseSubspaceBasis (steeringVec2D lam r η) Uz) :
    musicNullDenom (steeringVec2D lam r η) Uz = 0 := by
  rw [musicNullDenom_steeringVec2D_eq hN hUz η, steeringCorr2D_self hN]; ring

private lemma mul_one_sub_ne_zero_iff_lt_one {N : ℕ} (hN : 0 < N) {q : ℝ} (hle : q ≤ 1) :
    (N : ℝ) * (1 - q) ≠ 0 ↔ q < 1 :=
  ⟨fun hne ↦ lt_of_le_of_ne hle fun heq ↦ right_ne_zero_of_mul hne (by linarith),
    fun hlt ↦ mul_ne_zero (Nat.cast_pos.mpr hN).ne' (by linarith)⟩

/-- In 1D MUSIC, `musicNullDenom ≠ 0` iff `steeringCorr1D lam x u uBar < 1`. -/
theorem musicNullDenom_steeringVec1D_ne_zero_iff {N M : ℕ} (hN : 0 < N) {lam : ℝ}
    {x : Fin N → ℝ} {u uBar : ℝ} {Uz : Matrix (Fin N) (Fin M) ℂ}
    (hUz : IsNoiseSubspaceBasis (steeringVec1D lam x u) Uz) :
    musicNullDenom (steeringVec1D lam x uBar) Uz ≠ 0 ↔ steeringCorr1D lam x u uBar < 1 :=
  (musicNullDenom_steeringVec1D_eq hN hUz uBar).symm ▸
    mul_one_sub_ne_zero_iff_lt_one hN (steeringCorr1D_le_one lam x u uBar)

/-- Equivalence between strict positivity of `musicObjective` and `steeringCorr1D < 1`. -/
theorem musicObjective_steeringVec1D_pos_iff {N M : ℕ} (hN : 0 < N) {lam : ℝ}
    {x : Fin N → ℝ} {u uBar : ℝ} {Uz : Matrix (Fin N) (Fin M) ℂ}
    (hUz : IsNoiseSubspaceBasis (steeringVec1D lam x u) Uz) :
    0 < musicObjective (steeringVec1D lam x uBar) Uz ↔ steeringCorr1D lam x u uBar < 1 := by
  rw [musicObjective_def, inv_pos,
    lt_iff_le_and_ne.trans (and_iff_right (musicNullDenom_nonneg _ _)), ne_comm,
    musicNullDenom_steeringVec1D_ne_zero_iff hN hUz]

/-- In 2D MUSIC, `musicNullDenom ≠ 0` iff `steeringCorr2D lam r η ηBar < 1`. -/
theorem musicNullDenom_steeringVec2D_ne_zero_iff {N M : ℕ} (hN : 0 < N) {lam : ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} {η ηBar : Fin 2 → ℝ} {Uz : Matrix (Fin N) (Fin M) ℂ}
    (hUz : IsNoiseSubspaceBasis (steeringVec2D lam r η) Uz) :
    musicNullDenom (steeringVec2D lam r ηBar) Uz ≠ 0 ↔ steeringCorr2D lam r η ηBar < 1 :=
  (musicNullDenom_steeringVec2D_eq hN hUz ηBar).symm ▸
    mul_one_sub_ne_zero_iff_lt_one hN (steeringCorr2D_le_one lam r η ηBar)

/-- Equivalence between strict positivity of 2D `musicObjective` and `steeringCorr2D < 1`. -/
theorem musicObjective_steeringVec2D_pos_iff {N M : ℕ} (hN : 0 < N) {lam : ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} {η ηBar : Fin 2 → ℝ} {Uz : Matrix (Fin N) (Fin M) ℂ}
    (hUz : IsNoiseSubspaceBasis (steeringVec2D lam r η) Uz) :
    0 < musicObjective (steeringVec2D lam r ηBar) Uz ↔ steeringCorr2D lam r η ηBar < 1 := by
  rw [musicObjective_def, inv_pos,
    lt_iff_le_and_ne.trans (and_iff_right (musicNullDenom_nonneg _ _)), ne_comm,
    musicNullDenom_steeringVec2D_ne_zero_iff hN hUz]

/-- Global-minimum characterization of `\eqref{MUSIC1D}` via `musicNullDenom`: the true AoA `u`
achieves the global minimum `0` of `musicNullDenom`. -/
theorem musicNullDenom_steeringVec1D_le {N M : ℕ} (hN : 0 < N) {lam : ℝ} {x : Fin N → ℝ} {u : ℝ}
    {Uz : Matrix (Fin N) (Fin M) ℂ} (hUz : IsNoiseSubspaceBasis (steeringVec1D lam x u) Uz)
    (uBar : ℝ) :
    musicNullDenom (steeringVec1D lam x u) Uz ≤ musicNullDenom (steeringVec1D lam x uBar) Uz := by
  rw [musicNullDenom_steeringVec1D_self hN hUz]
  exact musicNullDenom_nonneg _ _

/-- Strict global-minimum characterization of `\eqref{MUSIC1D}` via `musicNullDenom`: the true
AoA `u` strictly beats `uBar` iff `steeringCorr1D lam x u uBar < 1`. -/
theorem musicNullDenom_steeringVec1D_lt_iff {N M : ℕ} (hN : 0 < N) {lam : ℝ} {x : Fin N → ℝ}
    {u uBar : ℝ} {Uz : Matrix (Fin N) (Fin M) ℂ}
    (hUz : IsNoiseSubspaceBasis (steeringVec1D lam x u) Uz) :
    musicNullDenom (steeringVec1D lam x u) Uz <
        musicNullDenom (steeringVec1D lam x uBar) Uz ↔
      steeringCorr1D lam x u uBar < 1 := by
  rw [musicNullDenom_steeringVec1D_self hN hUz,
    lt_iff_le_and_ne.trans (and_iff_right (musicNullDenom_nonneg _ _)), ne_comm,
    musicNullDenom_steeringVec1D_ne_zero_iff hN hUz]

/-- Global-minimum characterization of `\eqref{MUSIC2D}` via `musicNullDenom`: the true AoA pair
`η` achieves the global minimum `0` of `musicNullDenom`. -/
theorem musicNullDenom_steeringVec2D_le {N M : ℕ} (hN : 0 < N) {lam : ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} {η : Fin 2 → ℝ} {Uz : Matrix (Fin N) (Fin M) ℂ}
    (hUz : IsNoiseSubspaceBasis (steeringVec2D lam r η) Uz) (ηBar : Fin 2 → ℝ) :
    musicNullDenom (steeringVec2D lam r η) Uz ≤ musicNullDenom (steeringVec2D lam r ηBar) Uz := by
  rw [musicNullDenom_steeringVec2D_self hN hUz]
  exact musicNullDenom_nonneg _ _

/-- Strict global-minimum characterization of `\eqref{MUSIC2D}` via `musicNullDenom`: the true
AoA pair `η` strictly beats `ηBar` iff `steeringCorr2D lam r η ηBar < 1`. -/
theorem musicNullDenom_steeringVec2D_lt_iff {N M : ℕ} (hN : 0 < N) {lam : ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} {η ηBar : Fin 2 → ℝ} {Uz : Matrix (Fin N) (Fin M) ℂ}
    (hUz : IsNoiseSubspaceBasis (steeringVec2D lam r η) Uz) :
    musicNullDenom (steeringVec2D lam r η) Uz <
        musicNullDenom (steeringVec2D lam r ηBar) Uz ↔
      steeringCorr2D lam r η ηBar < 1 := by
  rw [musicNullDenom_steeringVec2D_self hN hUz,
    lt_iff_le_and_ne.trans (and_iff_right (musicNullDenom_nonneg _ _)), ne_comm,
    musicNullDenom_steeringVec2D_ne_zero_iff hN hUz]

/-! ### Half-Wavelength Non-Ambiguity vs. Grating-Lobe Ambiguity -/

private lemma norm_one_add_exp_I_lt_two {θ : ℝ} (h0 : θ ≠ 0) (hlt : |θ| < 2 * Real.pi) :
    ‖(1 : ℂ) + Complex.exp (Complex.I * ↑θ)‖ < 2 := by
  have hcos_ne : Real.cos θ ≠ 1 := fun hcos ↦ by
    rw [Real.cos_eq_one_iff] at hcos; rcases hcos with ⟨k, hk⟩
    have habs : |(k : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
      have h1 : |(k : ℝ)| * (2 * Real.pi) = |θ| := by
        rw [← hk, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      linarith
    have hk_bounds := abs_lt.mp (show |k| < 1 by
      exact_mod_cast (show |(k : ℝ)| < 1 by nlinarith [Real.pi_pos]))
    exact h0 (by rw [← hk, show k = 0 by omega]; simp)
  have hcos_lt : Real.cos θ < 1 := lt_of_le_of_ne (Real.cos_le_one θ) hcos_ne
  have hexp : Complex.exp (Complex.I * ↑θ) = (⟨Real.cos θ, Real.sin θ⟩ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hsq : ‖(1 : ℂ) + Complex.exp (Complex.I * ↑θ)‖ ^ 2 < 2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hexp, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  nlinarith [norm_nonneg ((1 : ℂ) + Complex.exp (Complex.I * ↑θ))]

/-- Unambiguous angular resolution of the half-wavelength uniform linear array (`ulahAPV N lam`):
for `2 ≤ N`, `lam ≠ 0`, and `u ≠ uBar` with `|uBar - u| < 2`, `steeringCorr1D < 1`. -/
theorem steeringCorr1D_ulahAPV_lt_one {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : lam ≠ 0)
    {u uBar : ℝ} (hne : u ≠ uBar) (hdiff : |uBar - u| < 2) :
    steeringCorr1D lam (ulahAPV N lam) u uBar < 1 := by
  rw [steeringCorr1D_def]
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num [i0, i1])
  let f : Fin N → ℂ := fun n ↦
    star (steeringVec1D lam (ulahAPV N lam) u n) * steeringVec1D lam (ulahAPV N lam) uBar n
  let sRest : Finset (Fin N) := (Finset.univ.erase i0).erase i1
  have hi0_mem : i0 ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i0
  have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
  have hsplit : ∑ n : Fin N, f n = (f i0 + f i1) + ∑ n ∈ sRest, f n := by
    rw [← Finset.add_sum_erase _ f hi0_mem, ← Finset.add_sum_erase _ f hi1_mem, add_assoc]
  have hcard : sRest.card = N - 2 := by
    dsimp [sRest]; rw [Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem hi0_mem,
      Finset.card_univ, Fintype.card_fin]; omega
  have hf0 : f i0 = 1 := by
    dsimp only [f]; rw [star_steeringVec1D_mul_steeringVec1D, ulahAPV_apply]; simp [i0]
  have hf1 : f i1 = Complex.exp (Complex.I * ↑(Real.pi * (uBar - u))) := by
    dsimp only [f]; rw [star_steeringVec1D_mul_steeringVec1D, ulahAPV_apply]
    congr 2; simp only [i1, Nat.cast_one]; field_simp [hlam]
  have hpair : ‖f i0 + f i1‖ < 2 := hf0 ▸ hf1 ▸
    norm_one_add_exp_I_lt_two (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hne.symm))
      (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
  have hrest : ‖∑ n ∈ sRest, f n‖ ≤ ((N - 2 : ℕ) : ℝ) := by
    calc ‖∑ n ∈ sRest, f n‖ ≤ ∑ n ∈ sRest, ‖f n‖ := norm_sum_le _ _
      _ = ∑ _n ∈ sRest, (1 : ℝ) := Finset.sum_congr rfl fun n _ ↦ by
            dsimp only [f]
            rw [norm_mul, norm_star, norm_steeringVec1D_apply, norm_steeringVec1D_apply, mul_one]
      _ = ((N - 2 : ℕ) : ℝ) := by simp [hcard]
  have hsum_lt : ‖∑ n : Fin N, f n‖ < (N : ℝ) := by
    rw [hsplit]; have htri := norm_add_le (f i0 + f i1) (∑ n ∈ sRest, f n)
    have hcast : (2 : ℝ) + ((N - 2 : ℕ) : ℝ) = (N : ℝ) := by rw [Nat.cast_sub hN]; push_cast; ring
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  exact (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hsum_lt (norm_nonneg _) two_ne_zero)

/-- Half-wavelength ULA non-ambiguity across the open visible region `(-1, 1)`. -/
theorem steeringCorr1D_ulahAPV_lt_one_of_mem_Ioo {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : lam ≠ 0)
    {u uBar : ℝ} (hu : u ∈ Set.Ioo (-1) 1) (huBar : uBar ∈ Set.Ioo (-1) 1) (hne : u ≠ uBar) :
    steeringCorr1D lam (ulahAPV N lam) u uBar < 1 :=
  steeringCorr1D_ulahAPV_lt_one hN hlam hne
    (abs_lt.mpr ⟨by linarith [hu.2, huBar.1], by linarith [hu.1, huBar.2]⟩)

/-- Full-aperture 1D ULAF grating-lobe ambiguity (`N = 16`, `A = 10 λ`, spacing `2 λ / 3`). -/
theorem steeringCorr1D_ulafAPV_16_sub_three_halves {lam : ℝ} (hlam : lam ≠ 0) (u : ℝ) :
    steeringCorr1D lam (ulafAPV 16 (10 * lam)) u (u - 3 / 2) = 1 := by
  rw [steeringCorr1D_def]
  have hterm : ∀ n : Fin 16,
      star (steeringVec1D lam (ulafAPV 16 (10 * lam)) u n) *
        steeringVec1D lam (ulafAPV 16 (10 * lam)) (u - 3 / 2) n = 1 := fun n ↦ by
    rw [star_steeringVec1D_mul_steeringVec1D, ulafAPV_apply,
      show Complex.I * ↑(2 * Real.pi / lam * ((n : ℝ) * (10 * lam / (((16 : ℕ) : ℝ) - 1))) *
        (u - 3 / 2 - u)) = ↑(-(n : ℤ)) * (2 * ↑Real.pi * Complex.I) by
        push_cast; field_simp [hlam]; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-(n : ℤ))
  simp_rw [hterm]; norm_num

/-- Concrete 1D ULAF false-AoA ambiguity between `u = 0.71` and `uBar = -0.79` (`N = 16`). -/
theorem steeringCorr1D_ulafAPV_16_example {lam : ℝ} (hlam : lam ≠ 0) :
    steeringCorr1D lam (ulafAPV 16 (10 * lam)) (71 / 100) (-79 / 100) = 1 := by
  rw [show (-79 / 100 : ℝ) = 71 / 100 - 3 / 2 by norm_num]
  exact steeringCorr1D_ulafAPV_16_sub_three_halves hlam (71 / 100)

/-- Spurious exact zero of `musicNullDenom` at `uBar = -0.79` for true `u = 0.71` on 16-MA ULAF. -/
theorem musicNullDenom_ulafAPV_16_example_eq_zero {M : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {Uz : Matrix (Fin 16) (Fin M) ℂ}
    (hUz : IsNoiseSubspaceBasis (steeringVec1D lam (ulafAPV 16 (10 * lam)) (71 / 100)) Uz) :
    musicNullDenom (steeringVec1D lam (ulafAPV 16 (10 * lam)) (-79 / 100)) Uz = 0 := by
  rw [musicNullDenom_steeringVec1D_eq (by norm_num) hUz (-79 / 100),
    steeringCorr1D_ulafAPV_16_example hlam]; ring

/-- Full-aperture 2D UPAF grating-lobe ambiguity (`6 × 6` array, `N = 36`, `A = 5 λ`): shifting
`![u, v]` by any integer vector `![ku, kv]` yields unit correlation `1`. -/
theorem steeringCorr2D_upafAPV_6_add_int {lam : ℝ} (hlam : lam ≠ 0) (u v : ℝ) (ku kv : ℤ) :
    steeringCorr2D lam (upafAPV 6 (5 * lam)) ![u, v] ![u + (ku : ℝ), v + (kv : ℝ)] = 1 := by
  rw [steeringCorr2D_def]
  let c : ℂ := Complex.exp (Complex.I * ↑(-5 * Real.pi * ((ku : ℝ) + (kv : ℝ))))
  have hterm : ∀ n : Fin (6 * 6),
      star (steeringVec2D lam (upafAPV 6 (5 * lam)) ![u, v] n) *
        steeringVec2D lam (upafAPV 6 (5 * lam)) ![u + (ku : ℝ), v + (kv : ℝ)] n = c := fun n ↦ by
    rw [star_steeringVec2D_mul_steeringVec2D]
    have hspac : upafSpacing (6 * 6) (5 * lam) = lam := by
      rw [upafSpacing_mul_self]; field_simp; ring
    set nx : ℕ := n.val / 6; set ny : ℕ := n.val % 6
    have hdiff : propDistDiff2D (upafAPV 6 (5 * lam) n) ![u + (ku : ℝ), v + (kv : ℝ)] -
        propDistDiff2D (upafAPV 6 (5 * lam) n) ![u, v] =
        (((nx : ℝ) - 5 / 2) * (ku : ℝ) + ((ny : ℝ) - 5 / 2) * (kv : ℝ)) * lam := by
      simp only [propDistDiff2D_apply, upafAPV_apply, hspac, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change ((nx : ℝ) - ((6 : ℝ) - 1) / 2) * lam * (u + (ku : ℝ)) +
        ((ny : ℝ) - ((6 : ℝ) - 1) / 2) * lam * (v + (kv : ℝ)) -
        (((nx : ℝ) - ((6 : ℝ) - 1) / 2) * lam * u +
          ((ny : ℝ) - ((6 : ℝ) - 1) / 2) * lam * v) = _; ring
    let kInt : ℤ := (nx : ℤ) * ku + (ny : ℤ) * kv
    rw [hdiff, show Complex.I * ↑(2 * Real.pi / lam *
        ((((nx : ℝ) - 5 / 2) * (ku : ℝ) + ((ny : ℝ) - 5 / 2) * (kv : ℝ)) * lam)) =
        ↑kInt * (2 * ↑Real.pi * Complex.I) +
          Complex.I * ↑(-5 * Real.pi * ((ku : ℝ) + (kv : ℝ))) by
        dsimp [kInt]; push_cast; field_simp [hlam]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I kInt, one_mul]
  simp_rw [hterm]
  have hc_norm : ‖c‖ = 1 := by dsimp [c]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_mul, hc_norm,
    mul_one]; norm_num

/-- Every integer-lattice shift `![u + ku, v + kv]` produces an exact zero in `musicNullDenom` for
the `6 × 6` full-aperture UPAF array (`A = 5 λ`). -/
theorem musicNullDenom_upafAPV_6_add_int_eq_zero {M : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (u v : ℝ) (ku kv : ℤ) {Uz : Matrix (Fin (6 * 6)) (Fin M) ℂ}
    (hUz : IsNoiseSubspaceBasis (steeringVec2D lam (upafAPV 6 (5 * lam)) ![u, v]) Uz) :
    musicNullDenom
      (steeringVec2D lam (upafAPV 6 (5 * lam)) ![u + (ku : ℝ), v + (kv : ℝ)]) Uz = 0 := by
  rw [musicNullDenom_steeringVec2D_eq (by norm_num) hUz,
    steeringCorr2D_upafAPV_6_add_int hlam u v ku kv]; ring

/-- Concrete Section V-B rounded grating lobes for `6 × 6` UPAF (`A = 5 λ`) at
`η = [0.35, 0.71]^T`: integer shifts by `(0, -1)`, `(-1, -1)`, and `(-1, 0)` give
`[0.35, -0.29]^T`, `[-0.65, -0.29]^T`, and `[-0.65, 0.71]^T`, all with unit correlation `1`. -/
theorem steeringCorr2D_upafAPV_6_rounded_grating_lobes {lam : ℝ} (hlam : lam ≠ 0) :
    steeringCorr2D lam (upafAPV 6 (5 * lam)) ![35 / 100, 71 / 100] ![35 / 100, -29 / 100] = 1 ∧
      steeringCorr2D lam (upafAPV 6 (5 * lam))
        ![35 / 100, 71 / 100] ![-65 / 100, -29 / 100] = 1 ∧
      steeringCorr2D lam (upafAPV 6 (5 * lam))
        ![35 / 100, 71 / 100] ![-65 / 100, 71 / 100] = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := steeringCorr2D_upafAPV_6_add_int hlam (35 / 100) (71 / 100) 0 (-1)
    rwa [show (![35 / 100 + ((0 : ℤ) : ℝ), 71 / 100 + ((-1 : ℤ) : ℝ)] : Fin 2 → ℝ) =
      ![35 / 100, -29 / 100] by ext i; fin_cases i <;> norm_num] at h
  · have h := steeringCorr2D_upafAPV_6_add_int hlam (35 / 100) (71 / 100) (-1) (-1)
    rwa [show (![35 / 100 + ((-1 : ℤ) : ℝ), 71 / 100 + ((-1 : ℤ) : ℝ)] : Fin 2 → ℝ) =
      ![-65 / 100, -29 / 100] by ext i; fin_cases i <;> norm_num] at h
  · have h := steeringCorr2D_upafAPV_6_add_int hlam (35 / 100) (71 / 100) (-1) 0
    rwa [show (![35 / 100 + ((-1 : ℤ) : ℝ), 71 / 100 + ((0 : ℤ) : ℝ)] : Fin 2 → ℝ) =
      ![-65 / 100, 71 / 100] by ext i; fin_cases i <;> norm_num] at h

/-- Exact Section V-B grating lobes for `6 × 6` UPAF (`A = 5 λ`) at true physical angles
`θ = π / 4`, `φ = π / 3` (`spatialAoA2D (π / 4) (π / 3) = [√2 / 4, √2 / 2]^T`) shifted by
`(0, -1)`, `(-1, -1)`, and `(-1, 0)`. -/
theorem steeringCorr2D_upafAPV_6_exact_grating_lobes {lam : ℝ} (hlam : lam ≠ 0) :
    steeringCorr2D lam (upafAPV 6 (5 * lam)) (spatialAoA2D (Real.pi / 4) (Real.pi / 3))
        ![Real.sqrt 2 / 4, Real.sqrt 2 / 2 - 1] = 1 ∧
      steeringCorr2D lam (upafAPV 6 (5 * lam)) (spatialAoA2D (Real.pi / 4) (Real.pi / 3))
        ![Real.sqrt 2 / 4 - 1, Real.sqrt 2 / 2 - 1] = 1 ∧
      steeringCorr2D lam (upafAPV 6 (5 * lam)) (spatialAoA2D (Real.pi / 4) (Real.pi / 3))
        ![Real.sqrt 2 / 4 - 1, Real.sqrt 2 / 2] = 1 := by
  have hη : spatialAoA2D (Real.pi / 4) (Real.pi / 3) = ![Real.sqrt 2 / 4, Real.sqrt 2 / 2] := by
    ext i; fin_cases i <;> simp [Real.sin_pi_div_four, Real.cos_pi_div_three, Real.cos_pi_div_four]
    ring
  rw [hη]
  refine ⟨?_, ?_, ?_⟩
  · have h := steeringCorr2D_upafAPV_6_add_int hlam (Real.sqrt 2 / 4) (Real.sqrt 2 / 2) 0 (-1)
    rwa [show (![Real.sqrt 2 / 4 + ((0 : ℤ) : ℝ), Real.sqrt 2 / 2 + ((-1 : ℤ) : ℝ)] :
      Fin 2 → ℝ) = ![Real.sqrt 2 / 4, Real.sqrt 2 / 2 - 1] by
      ext i; fin_cases i <;> norm_num; ring] at h
  · have h := steeringCorr2D_upafAPV_6_add_int hlam (Real.sqrt 2 / 4) (Real.sqrt 2 / 2) (-1) (-1)
    rwa [show (![Real.sqrt 2 / 4 + ((-1 : ℤ) : ℝ), Real.sqrt 2 / 2 + ((-1 : ℤ) : ℝ)] :
      Fin 2 → ℝ) = ![Real.sqrt 2 / 4 - 1, Real.sqrt 2 / 2 - 1] by
      ext i; fin_cases i <;> norm_num <;> ring] at h
  · have h := steeringCorr2D_upafAPV_6_add_int hlam (Real.sqrt 2 / 4) (Real.sqrt 2 / 2) (-1) 0
    rwa [show (![Real.sqrt 2 / 4 + ((-1 : ℤ) : ℝ), Real.sqrt 2 / 2 + ((0 : ℤ) : ℝ)] :
      Fin 2 → ℝ) = ![Real.sqrt 2 / 4 - 1, Real.sqrt 2 / 2] by
      ext i; fin_cases i <;> norm_num; ring] at h

/-- Disproof of the sign typo `[-0.64, 0.28]^T` printed in `manuscript.tex:546`: for `η = [0.35,
0.71]^T` on `upafAPV 6 (5 * lam)`, `[-0.64, 0.28]^T` (missing minus sign on `0.28`) has steering
correlation strictly less than `1`. -/
theorem steeringCorr2D_upafAPV_6_sign_typo_lt_one {lam : ℝ} (hlam : lam ≠ 0) :
    steeringCorr2D lam (upafAPV 6 (5 * lam)) ![35 / 100, 71 / 100] ![-64 / 100, 28 / 100] < 1 := by
  rw [steeringCorr2D_def]
  let i0 : Fin (6 * 6) := ⟨0, by norm_num⟩; let i1 : Fin (6 * 6) := ⟨1, by norm_num⟩
  have hi01 : i0 ≠ i1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num [i0, i1])
  let f : Fin (6 * 6) → ℂ := fun n ↦
    star (steeringVec2D lam (upafAPV 6 (5 * lam)) ![35 / 100, 71 / 100] n) *
      steeringVec2D lam (upafAPV 6 (5 * lam)) ![-64 / 100, 28 / 100] n
  let sRest : Finset (Fin (6 * 6)) := (Finset.univ.erase i0).erase i1
  have hi0_mem : i0 ∈ (Finset.univ : Finset (Fin (6 * 6))) := Finset.mem_univ i0
  have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
  have hsplit : ∑ n : Fin (6 * 6), f n = (f i0 + f i1) + ∑ n ∈ sRest, f n := by
    rw [← Finset.add_sum_erase _ f hi0_mem, ← Finset.add_sum_erase _ f hi1_mem, add_assoc]
  have hf_norm : ∀ n, ‖f n‖ = 1 := fun n ↦ by
    dsimp [f]
    rw [norm_mul, Complex.norm_conj, norm_steeringVec2D_apply,
      norm_steeringVec2D_apply, mul_one]
  have hf_exp : ∀ n, f n = Complex.exp (Complex.I * ↑(2 * Real.pi / lam *
      (propDistDiff2D (upafAPV 6 (5 * lam) n) ![-64 / 100, 28 / 100] -
        propDistDiff2D (upafAPV 6 (5 * lam) n) ![35 / 100, 71 / 100]))) :=
    fun n ↦ star_steeringVec2D_mul_steeringVec2D _ _ _ _ n
  have hratio : star (f i0) * f i1 = Complex.exp (Complex.I * ↑(2 * Real.pi * (-43 / 100))) := by
    have hspac : upafSpacing (6 * 6) (5 * lam) = lam := by
      rw [upafSpacing_mul_self]; field_simp; ring
    rw [hf_exp i0, hf_exp i1, Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, ← Complex.exp_add]
    congr 1
    simp only [propDistDiff2D_apply, upafAPV_apply, hspac, Matrix.cons_val_zero,
      Matrix.cons_val_one, i0, i1]
    push_cast; field_simp [hlam]; norm_num
  have hpair : ‖f i0 + f i1‖ < 2 := by
    have hfact : f i0 + f i1 = f i0 * (1 + star (f i0) * f i1) := by
      have hunit : f i0 * star (f i0) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf_norm i0]; norm_num
      rw [mul_add, mul_one, ← mul_assoc, hunit, one_mul]
    rw [hfact, norm_mul, hf_norm i0, one_mul, hratio]
    refine norm_one_add_exp_I_lt_two (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (by norm_num)) ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; norm_num; linarith [Real.pi_pos]
  have hrest : ‖∑ n ∈ sRest, f n‖ ≤ 34 := by
    have hcard : sRest.card = 34 := by
      dsimp [sRest]; rw [Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem hi0_mem,
        Finset.card_univ, Fintype.card_fin]
    calc ‖∑ n ∈ sRest, f n‖ ≤ ∑ n ∈ sRest, ‖f n‖ := norm_sum_le _ _
      _ = ∑ _n ∈ sRest, (1 : ℝ) := Finset.sum_congr rfl fun n _ ↦ hf_norm n
      _ = 34 := by simp [hcard]
  have hsum_lt : ‖∑ n : Fin (6 * 6), f n‖ < ((6 * 6 : ℕ) : ℝ) := by
    rw [hsplit]; have htri := norm_add_le (f i0 + f i1) (∑ n ∈ sRest, f n)
    norm_num at htri ⊢; linarith
  exact (div_lt_one (by norm_num : (0 : ℝ) < ((6 * 6 : ℕ) : ℝ) ^ 2)).mpr
    (pow_lt_pow_left₀ hsum_lt (norm_nonneg _) two_ne_zero)

end Papers.arxiv_2405_01215
