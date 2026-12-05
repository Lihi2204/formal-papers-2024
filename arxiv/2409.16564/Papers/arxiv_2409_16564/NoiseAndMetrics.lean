module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16564.SelectionAndMetricDefs
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Measurement Noise Model and Reconstruction Quality Metrics

Formalizes the isotropic Gaussian measurement noise model and reconstruction evaluation metrics
from Section `sec:5` of Chao Wang and Alexandre H. Thiery's *Normalizing flow regularization for
photoacoustic tomography* (`arXiv:2409.16564`, compiled source `glow_3rd_clean.tex`):

1. **Isotropic Gaussian measurement noise (`eq:4.1`)**: positive definiteness of the covariance
   matrix `(sigma * maxY)^2 • 1`, `withDensity` and explicit isotropic Gaussian Lebesgue density
   characterizations, and `HasPDF` identification for random noise vectors.
2. **Relative Reconstruction Accuracy and affine scaling (`eq:4.2`)**: nonnegativity,
   self-vanishing, and nonzero ground-truth zero characterization of `rra`, orthogonal-projection
   existence of `IsAffineScaledRecon`, and optimality of affine-scaled reconstructions in `rra`.
3. **PSNR and SSIM**: strict antitonicity and antitonicity of `psnr` in the reconstruction error
   norm, and symmetry, self-similarity, and `[-1, 1]` magnitude bounds for `ssim`.

## Main declarations

* `Papers.arxiv_2409_16564.noiseCov_posDef`,
  `Papers.arxiv_2409_16564.noiseMeasure_eq_withDensity`,
  `Papers.arxiv_2409_16564.noiseMeasure_eq_withDensity_isotropic`,
  `Papers.arxiv_2409_16564.noiseMeasure_hasPDF`.
* `Papers.arxiv_2409_16564.rra_nonneg`,
  `Papers.arxiv_2409_16564.rra_self`,
  `Papers.arxiv_2409_16564.rra_eq_zero_iff`,
  `Papers.arxiv_2409_16564.isAffineScaledRecon_iff_starProjection`,
  `Papers.arxiv_2409_16564.exists_isAffineScaledRecon`,
  `Papers.arxiv_2409_16564.isAffineScaledRecon_unique`,
  `Papers.arxiv_2409_16564.sum_eq_of_isAffineScaledRecon`,
  `Papers.arxiv_2409_16564.rra_le_rra_of_isAffineScaledRecon`,
  `Papers.arxiv_2409_16564.rra_le_rra_unscaled`,
  `Papers.arxiv_2409_16564.rra_le_rra_zero`.
* `Papers.arxiv_2409_16564.psnr_strictAnti_norm_sub`,
  `Papers.arxiv_2409_16564.psnr_antitone_norm_sub`,
  `Papers.arxiv_2409_16564.psnr_lt_psnr_iff`,
  `Papers.arxiv_2409_16564.psnr_le_psnr_iff`.
* `Papers.arxiv_2409_16564.ssim_comm`,
  `Papers.arxiv_2409_16564.ssim_self`,
  `Papers.arxiv_2409_16564.ssim_eq_one_iff`,
  `Papers.arxiv_2409_16564.neg_one_lt_ssim`,
  `Papers.arxiv_2409_16564.abs_ssim_le_one`.

## Source correspondence

* `sec:5`, `eq:4.1`: isotropic Gaussian measurement noise model and Lebesgue density.
* `sec:5`, lines 913–923, `eq:4.2`: affine-scaled unbiased reconstruction uniqueness and unbiased
  mean identity, RRA, PSNR, and SSIM properties.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2409_16564

open InnerProductSpace MeasureTheory ProbabilityTheory Set TauCeti
open scoped InnerProductSpace Real Topology

section NoiseAndMetrics

/-- The isotropic measurement-noise covariance matrix `(sigma * maxY) ^ 2 • 1` is positive
definite whenever `sigma * maxY ≠ 0`. -/
theorem noiseCov_posDef {Dy : ℕ} {sigma maxY : ℝ} (h : sigma * maxY ≠ 0) :
    ((sigma * maxY) ^ 2 • (1 : Matrix (Fin Dy) (Fin Dy) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_ne_zero h)

/-- Whenever `sigma * maxY ≠ 0`, the Gaussian noise law
`multivariateGaussian 0 ((sigma * maxY) ^ 2 • 1)` equals Lebesgue measure weighted by
`multivariateGaussianPDF`. -/
theorem noiseMeasure_eq_withDensity {Dy : ℕ} {sigma maxY : ℝ} (h : sigma * maxY ≠ 0) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin Dy)) ((sigma * maxY) ^ 2 • 1) =
      volume.withDensity
        (Probability.multivariateGaussianPDF 0 ((sigma * maxY) ^ 2 • 1)) :=
  Probability.multivariateGaussian_eq_withDensity (noiseCov_posDef h) 0

/-- Explicit isotropic density representation of `multivariateGaussian 0 ((sigma * maxY) ^ 2 • 1)`
when `sigma * maxY ≠ 0`. -/
theorem noiseMeasure_eq_withDensity_isotropic {Dy : ℕ} {sigma maxY : ℝ} (h : sigma * maxY ≠ 0) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin Dy)) ((sigma * maxY) ^ 2 • 1) =
      volume.withDensity fun x ↦
        ENNReal.ofReal
          ((2 * Real.pi * (sigma * maxY) ^ 2) ^ (-(Dy : ℝ) / 2) *
            Real.exp (-‖x‖ ^ 2 / (2 * (sigma * maxY) ^ 2))) := by
  rw [noiseMeasure_eq_withDensity h, Probability.multivariateGaussianPDF_def]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  refine congrArg ENNReal.ofReal ?_
  set c : ℝ := (sigma * maxY) ^ 2
  have hc : 0 < c := sq_pos_of_ne_zero h
  have hS_inv : (c • (1 : Matrix (Fin Dy) (Fin Dy) ℝ))⁻¹ = c⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    simp [hc.ne']
  have hdet : (c • (1 : Matrix (Fin Dy) (Fin Dy) ℝ)).det = c ^ Dy := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hrpow : (c ^ Dy) ^ (-(1 : ℝ) / 2) = c ^ (-(Dy : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1
    ring
  have hlin : (c⁻¹ • (1 : Matrix (Fin Dy) (Fin Dy) ℝ)).toEuclideanLin x = c⁻¹ • x := by
    rw [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply]
  have hquad : ⟪x - 0, (c • (1 : Matrix (Fin Dy) (Fin Dy) ℝ))⁻¹.toEuclideanLin (x - 0)⟫_ℝ =
      c⁻¹ * ‖x‖ ^ 2 := by
    rw [sub_zero, hS_inv, hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, hdet, hrpow, hquad, ← Real.mul_rpow (by positivity) hc.le]
  congr 2
  field_simp [hc.ne']

/-- Any random noise vector distributed as `multivariateGaussian 0 ((sigma * maxY) ^ 2 • 1)`
with `sigma * maxY ≠ 0` admits a Lebesgue probability density (`HasPDF`) equal almost everywhere
to `Probability.multivariateGaussianPDF 0 ((sigma * maxY) ^ 2 • 1)`. -/
theorem noiseMeasure_hasPDF {Dy : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (Fin Dy)} {sigma maxY : ℝ} (h : sigma * maxY ≠ 0)
    (hη : HasLaw η
      (multivariateGaussian 0 ((sigma * maxY) ^ 2 • 1)) P) :
    HasPDF η P ∧
      pdf η P =ᵐ[volume] Probability.multivariateGaussianPDF 0 ((sigma * maxY) ^ 2 • 1) := by
  have hpos := noiseCov_posDef (Dy := Dy) h
  exact ⟨Probability.hasPDF_of_hasLaw_multivariateGaussian hpos hη,
    Probability.pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian hpos hη⟩

/-- Relative Reconstruction Accuracy (`rra`) is always nonnegative. -/
theorem rra_nonneg {E : Type*} [NormedAddCommGroup E] (xRecon xTrue : E) :
    0 ≤ rra xRecon xTrue := by
  rw [rra_def]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- `rra xTrue xTrue = 0`. -/
theorem rra_self {E : Type*} [NormedAddCommGroup E] (xTrue : E) :
    rra xTrue xTrue = 0 := by
  rw [rra_def, sub_self, norm_zero, zero_div]

/-- For nonzero ground truth `xTrue ≠ 0`, `rra xRecon xTrue = 0 ↔ xRecon = xTrue`. -/
theorem rra_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {xRecon xTrue : E}
    (hx : xTrue ≠ 0) :
    rra xRecon xTrue = 0 ↔ xRecon = xTrue := by
  rw [rra_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero, or_iff_left hx]

/-- Exact orthogonal-projection characterization (`sec:5`, lines 913–917): `xRecon` satisfies
`IsAffineScaledRecon xTrue xBar xRecon` if and only if `xRecon` is the orthogonal projection of
`xTrue` onto `span ℝ {xBar, 1}`. -/
theorem isAffineScaledRecon_iff_starProjection {d : ℕ}
    (xTrue xBar xRecon : EuclideanSpace ℝ (Fin d)) :
    IsAffineScaledRecon xTrue xBar xRecon ↔
      xRecon =
        (Submodule.span ℝ
          ({xBar, WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)} : Set _)).starProjection xTrue := by
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ ({xBar, ones} : Set _)
  let p : EuclideanSpace ℝ (Fin d) := S.starProjection xTrue
  have hmem_pair : ∀ a' b' : ℝ, a' • xBar + b' • ones ∈ S := fun a' b' ↦
    S.add_mem (S.smul_mem a' (Submodule.subset_span (by simp)))
      (S.smul_mem b' (Submodule.subset_span (by simp)))
  have hp_orth : ∀ w ∈ S, ‖xTrue - p‖ ^ 2 + ‖p - w‖ ^ 2 = ‖xTrue - w‖ ^ 2 := fun w hw ↦ by
    have horth : ⟪xTrue - p, p - w⟫_ℝ = 0 :=
      S.starProjection_inner_eq_zero xTrue (p - w) (S.sub_mem (S.starProjection_apply_mem xTrue) hw)
    have hsplit : xTrue - w = (xTrue - p) + (p - w) := by abel
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  rw [isAffineScaledRecon_def]
  constructor
  · rintro ⟨a, b, rfl, hmin⟩
    obtain ⟨a₀, b₀, hp_eq⟩ := Submodule.mem_span_pair.mp (S.starProjection_apply_mem xTrue)
    have hle : ‖xTrue - (a • xBar + b • ones)‖ ≤ ‖xTrue - p‖ := by
      have hmin0 : ‖xTrue - (a • xBar + b • ones)‖ ≤ ‖xTrue - (a₀ • xBar + b₀ • ones)‖ :=
        hmin a₀ b₀
      rwa [hp_eq] at hmin0
    have hsq_le : ‖xTrue - (a • xBar + b • ones)‖ ^ 2 ≤ ‖xTrue - p‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hpyth := hp_orth (a • xBar + b • ones) (hmem_pair a b)
    have hzero : ‖p - (a • xBar + b • ones)‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖p - (a • xBar + b • ones)‖]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm
  · rintro rfl
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (S.starProjection_apply_mem xTrue)
    refine ⟨a, b, hab.symm, fun a' b' ↦ ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← hp_orth _ (hmem_pair a' b')]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Existence of an affine-scaled unbiased reconstruction `IsAffineScaledRecon xTrue xBar xRecon`
for every `xTrue, xBar : EuclideanSpace ℝ (Fin d)`, obtained by orthogonal projection onto
`span ℝ {xBar, 1}`. -/
theorem exists_isAffineScaledRecon {d : ℕ} (xTrue xBar : EuclideanSpace ℝ (Fin d)) :
    ∃ xRecon : EuclideanSpace ℝ (Fin d), IsAffineScaledRecon xTrue xBar xRecon :=
  ⟨_, (isAffineScaledRecon_iff_starProjection xTrue xBar _).mpr rfl⟩

/-- Uniqueness of the affine-scaled unbiased reconstruction `xRecon`. -/
theorem isAffineScaledRecon_unique {d : ℕ} {xTrue xBar x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : IsAffineScaledRecon xTrue xBar x₁) (h₂ : IsAffineScaledRecon xTrue xBar x₂) :
    x₁ = x₂ :=
  ((isAffineScaledRecon_iff_starProjection xTrue xBar x₁).mp h₁).trans
    ((isAffineScaledRecon_iff_starProjection xTrue xBar x₂).mp h₂).symm

/-- Unbiasedness (`sec:5`, line 913): every affine-scaled reconstruction `xRecon` has the exact
same coordinate sum (and hence empirical mean) as `xTrue`. -/
theorem sum_eq_of_isAffineScaledRecon {d : ℕ} {xTrue xBar xRecon : EuclideanSpace ℝ (Fin d)}
    (h : IsAffineScaledRecon xTrue xBar xRecon) :
    (∑ i : Fin d, xRecon i) = ∑ i : Fin d, xTrue i := by
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ ({xBar, ones} : Set _)
  have hp := (isAffineScaledRecon_iff_starProjection xTrue xBar xRecon).mp h
  have hones : ones ∈ S := Submodule.subset_span (by simp)
  have horth : ⟪xTrue - xRecon, ones⟫_ℝ = 0 := by
    rw [hp]
    exact S.starProjection_inner_eq_zero xTrue ones hones
  rw [PiLp.inner_apply] at horth
  have hsum : (∑ i : Fin d, (xTrue i - xRecon i)) = 0 := by
    simpa [ones] using horth
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hsum
  exact hsum.symm

/-- An affine-scaled reconstruction achieves `rra` at most that of any affine combination
`a' • xBar + b' • 1`. -/
theorem rra_le_rra_of_isAffineScaledRecon {d : ℕ} {xTrue xBar xRecon : EuclideanSpace ℝ (Fin d)}
    (h : IsAffineScaledRecon xTrue xBar xRecon) (a' b' : ℝ) :
    rra xRecon xTrue ≤
      rra (a' • xBar + b' • WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) xTrue := by
  obtain ⟨_, _, _, hmin⟩ := isAffineScaledRecon_def xTrue xBar xRecon ▸ h
  rw [rra_def, rra_def]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg xTrue)
  rw [norm_sub_rev xRecon xTrue, norm_sub_rev _ xTrue]
  exact hmin a' b'

/-- An affine-scaled reconstruction never worsens `rra` relative to the unscaled `xBar`. -/
theorem rra_le_rra_unscaled {d : ℕ} {xTrue xBar xRecon : EuclideanSpace ℝ (Fin d)}
    (h : IsAffineScaledRecon xTrue xBar xRecon) :
    rra xRecon xTrue ≤ rra xBar xTrue := by
  simpa using rra_le_rra_of_isAffineScaledRecon h 1 0

/-- An affine-scaled reconstruction achieves `rra` at most `rra 0 xTrue` (at most `1` when
`xTrue ≠ 0`). -/
theorem rra_le_rra_zero {d : ℕ} {xTrue xBar xRecon : EuclideanSpace ℝ (Fin d)}
    (h : IsAffineScaledRecon xTrue xBar xRecon) :
    rra xRecon xTrue ≤ rra 0 xTrue := by
  simpa using rra_le_rra_of_isAffineScaledRecon h 0 0

/-- PSNR is strictly antitone in the reconstruction error norm `‖x - xTrue‖` when `0 < d`,
`0 < maxVal`, and `0 < ‖x₁ - xTrue‖ < ‖x₂ - xTrue‖`. -/
theorem psnr_strictAnti_norm_sub {d : ℕ} {maxVal : ℝ}
    {x₁ x₂ xTrue : EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hmax : 0 < maxVal)
    (hx₁ : 0 < ‖x₁ - xTrue‖) (hlt : ‖x₁ - xTrue‖ < ‖x₂ - xTrue‖) :
    psnr maxVal x₂ xTrue < psnr maxVal x₁ xTrue := by
  rw [psnr_def, psnr_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : ‖x₁ - xTrue‖ ^ 2 < ‖x₂ - xTrue‖ ^ 2 := by nlinarith
  have hmse₁ : 0 < ‖x₁ - xTrue‖ ^ 2 / (d : ℝ) := div_pos (sq_pos_of_pos hx₁) hd_pos
  have hmse_lt : ‖x₁ - xTrue‖ ^ 2 / (d : ℝ) < ‖x₂ - xTrue‖ ^ 2 / (d : ℝ) :=
    div_lt_div_of_pos_right hsq hd_pos
  have hmse₂ : 0 < ‖x₂ - xTrue‖ ^ 2 / (d : ℝ) := hmse₁.trans hmse_lt
  have harg_pos : 0 < maxVal ^ 2 / (‖x₂ - xTrue‖ ^ 2 / (d : ℝ)) :=
    div_pos (sq_pos_of_pos hmax) hmse₂
  have harg_lt :
      maxVal ^ 2 / (‖x₂ - xTrue‖ ^ 2 / (d : ℝ)) < maxVal ^ 2 / (‖x₁ - xTrue‖ ^ 2 / (d : ℝ)) :=
    div_lt_div_of_pos_left (sq_pos_of_pos hmax) hmse₁ hmse_lt
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (Real.log_lt_log harg_pos harg_lt) hlog10) (by norm_num)

/-- Antitone version of `psnr` in the reconstruction error norm. -/
theorem psnr_antitone_norm_sub {d : ℕ} {maxVal : ℝ}
    {x₁ x₂ xTrue : EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hmax : 0 < maxVal)
    (hx₁ : 0 < ‖x₁ - xTrue‖) (hle : ‖x₁ - xTrue‖ ≤ ‖x₂ - xTrue‖) :
    psnr maxVal x₂ xTrue ≤ psnr maxVal x₁ xTrue := by
  rcases hle.eq_or_lt with heq | hlt
  · rw [psnr_def, psnr_def, heq]
  · exact (psnr_strictAnti_norm_sub hd hmax hx₁ hlt).le

/-- Exact strict-order equivalence for `psnr` when both reconstructions are distinct from `xTrue`.
-/
theorem psnr_lt_psnr_iff {d : ℕ} {maxVal : ℝ}
    {x₁ x₂ xTrue : EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hmax : 0 < maxVal)
    (hx₁ : 0 < ‖x₁ - xTrue‖) (hx₂ : 0 < ‖x₂ - xTrue‖) :
    psnr maxVal x₂ xTrue < psnr maxVal x₁ xTrue ↔ ‖x₁ - xTrue‖ < ‖x₂ - xTrue‖ := by
  refine ⟨fun hlt ↦ ?_, psnr_strictAnti_norm_sub hd hmax hx₁⟩
  by_contra hnot
  exact absurd hlt (not_lt.mpr (psnr_antitone_norm_sub hd hmax hx₂ (le_of_not_gt hnot)))

/-- Exact non-strict order equivalence for `psnr` when both reconstructions are distinct from
`xTrue`. -/
theorem psnr_le_psnr_iff {d : ℕ} {maxVal : ℝ}
    {x₁ x₂ xTrue : EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hmax : 0 < maxVal)
    (hx₁ : 0 < ‖x₁ - xTrue‖) (hx₂ : 0 < ‖x₂ - xTrue‖) :
    psnr maxVal x₂ xTrue ≤ psnr maxVal x₁ xTrue ↔ ‖x₁ - xTrue‖ ≤ ‖x₂ - xTrue‖ := by
  rw [← not_lt, psnr_lt_psnr_iff hd hmax hx₂ hx₁, not_lt]

/-- SSIM is symmetric in its two signal arguments. -/
theorem ssim_comm (d : ℕ) (c₁ c₂ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ssim d c₁ c₂ x y = ssim d c₁ c₂ y x := by
  rw [ssim_def, ssim_def]
  dsimp only
  have hcov :
      (∑ i : Fin d, (x i - (∑ j : Fin d, x j) / (d : ℝ)) *
        (y i - (∑ j : Fin d, y j) / (d : ℝ))) / (d : ℝ) =
      (∑ i : Fin d, (y i - (∑ j : Fin d, y j) / (d : ℝ)) *
        (x i - (∑ j : Fin d, x j) / (d : ℝ))) / (d : ℝ) := by
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcov]
  ring

/-- Self-similarity of SSIM: for `0 < d`, `0 < c₁`, `0 < c₂`, `ssim d c₁ c₂ x x = 1`. -/
theorem ssim_self {d : ℕ} {c₁ c₂ : ℝ} (hd : 0 < d) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    ssim d c₁ c₂ x x = 1 := by
  rw [ssim_def]
  dsimp only
  have hn : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  set μ := (∑ i : Fin d, x i) / (d : ℝ)
  set v := (∑ i : Fin d, (x i - μ) ^ 2) / (d : ℝ)
  have hcov : (∑ i : Fin d, (x i - μ) * (x i - μ)) / (d : ℝ) = v := by
    simp only [← sq, v]
  have hv0 : 0 ≤ v := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn.le
  have hden : (μ ^ 2 + μ ^ 2 + c₁) * (v + v + c₂) ≠ 0 := by positivity
  rw [hcov]
  have hnum : (2 * μ * μ + c₁) * (2 * v + c₂) = (μ ^ 2 + μ ^ 2 + c₁) * (v + v + c₂) := by
    ring
  rw [hnum, div_self hden]

private lemma ssim_diff_sum_decomp {d : ℕ} {c₁ c₂ : ℝ} (hd : 0 < d) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (x y : EuclideanSpace ℝ (Fin d)) :
    let μx := (∑ i : Fin d, x i) / (d : ℝ)
    let μy := (∑ i : Fin d, y i) / (d : ℝ)
    let dA := (μx - μy) ^ 2
    let sA := (μx + μy) ^ 2 + 2 * c₁
    let dB := (∑ i : Fin d, ((x i - μx) - (y i - μy)) ^ 2) / (d : ℝ)
    let sB := (∑ i : Fin d, ((x i - μx) + (y i - μy)) ^ 2) / (d : ℝ) + 2 * c₂
    ∃ den : ℝ, 0 < den ∧ 0 ≤ dA ∧ 0 < sA ∧ 0 ≤ dB ∧ 0 < sB ∧
      1 - ssim d c₁ c₂ x y = (dA * sB + sA * dB) / (2 * den) ∧
      1 + ssim d c₁ c₂ x y = (sA * sB + dA * dB) / (2 * den) := by
  have hn : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  set μx := (∑ i : Fin d, x i) / (d : ℝ)
  set μy := (∑ i : Fin d, y i) / (d : ℝ)
  set vx := (∑ i : Fin d, (x i - μx) ^ 2) / (d : ℝ)
  set vy := (∑ i : Fin d, (y i - μy) ^ 2) / (d : ℝ)
  set cxy := (∑ i : Fin d, (x i - μx) * (y i - μy)) / (d : ℝ)
  set A := 2 * μx * μy + c₁
  set Amax := μx ^ 2 + μy ^ 2 + c₁
  set B := 2 * cxy + c₂
  set Bmax := vx + vy + c₂
  have hvx0 : 0 ≤ vx := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn.le
  have hvy0 : 0 ≤ vy := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn.le
  have hden_pos : 0 < Amax * Bmax := by
    dsimp only [Amax, Bmax]
    positivity
  have hcenter_sq : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      vx + vy + sgn * (2 * cxy) =
        (∑ i : Fin d, ((x i - μx) + sgn * (y i - μy)) ^ 2) / (d : ℝ) := by
    intro sgn hsgn
    dsimp only [vx, vy, cxy]
    rw [show (∑ i : Fin d, (x i - μx) ^ 2) / (d : ℝ) +
        (∑ i : Fin d, (y i - μy) ^ 2) / (d : ℝ) +
        sgn * (2 * ((∑ i : Fin d, (x i - μx) * (y i - μy)) / (d : ℝ))) =
        (∑ i : Fin d, (x i - μx) ^ 2 + ∑ i : Fin d, (y i - μy) ^ 2 +
          ∑ i : Fin d, (2 * sgn) * ((x i - μx) * (y i - μy))) / (d : ℝ) by
      rw [← Finset.mul_sum]
      ring]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      (x i - μx) ^ 2 + (y i - μy) ^ 2 + (2 * sgn) * ((x i - μx) * (y i - μy))
        = (x i - μx) ^ 2 + sgn ^ 2 * (y i - μy) ^ 2 +
            2 * (x i - μx) * (sgn * (y i - μy)) := by rw [hsgn]; ring
      _ = ((x i - μx) + sgn * (y i - μy)) ^ 2 := by ring
  have hdA_eq : Amax - A = (μx - μy) ^ 2 := by
    dsimp only [A, Amax]
    ring
  have hsA_eq : Amax + A = (μx + μy) ^ 2 + 2 * c₁ := by
    dsimp only [A, Amax]
    ring
  have hdB_eq : Bmax - B = (∑ i : Fin d, ((x i - μx) - (y i - μy)) ^ 2) / (d : ℝ) := by
    have hm := hcenter_sq (-1) (by norm_num)
    have hlhs : Bmax - B = vx + vy + (-1) * (2 * cxy) := by
      dsimp only [B, Bmax]
      ring
    rw [hlhs, hm]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsB_eq : Bmax + B =
      (∑ i : Fin d, ((x i - μx) + (y i - μy)) ^ 2) / (d : ℝ) + 2 * c₂ := by
    have hp := hcenter_sq 1 (by norm_num)
    have hlhs : Bmax + B = (vx + vy + 1 * (2 * cxy)) + 2 * c₂ := by
      dsimp only [B, Bmax]
      ring
    rw [hlhs, hp]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hssim : ssim d c₁ c₂ x y = (A * B) / (Amax * Bmax) := by
    rw [ssim_def]
  have hAmax_pos : 0 < Amax := by
    dsimp only [Amax]
    positivity
  have hBmax_pos : 0 < Bmax := by
    dsimp only [Bmax]
    positivity
  have hdB0 : 0 ≤ (∑ i : Fin d, ((x i - μx) - (y i - μy)) ^ 2) / (d : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn.le
  have hsB0 : 0 < (∑ i : Fin d, ((x i - μx) + (y i - μy)) ^ 2) / (d : ℝ) + 2 * c₂ := by
    have hnn : 0 ≤ (∑ i : Fin d, ((x i - μx) + (y i - μy)) ^ 2) / (d : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn.le
    linarith
  refine ⟨Amax * Bmax, hden_pos, sq_nonneg _, by nlinarith [sq_nonneg (μx + μy)], hdB0, hsB0,
    ?_, ?_⟩
  · rw [hssim, ← hdA_eq, ← hsA_eq, ← hdB_eq, ← hsB_eq]
    field_simp [hAmax_pos.ne', hBmax_pos.ne']
    ring
  · rw [hssim, ← hdA_eq, ← hsA_eq, ← hdB_eq, ← hsB_eq]
    field_simp [hAmax_pos.ne', hBmax_pos.ne']
    ring

/-- Strict lower bound `-1 < ssim d c₁ c₂ x y` for `0 < d`, `0 < c₁`, `0 < c₂`. -/
theorem neg_one_lt_ssim {d : ℕ} {c₁ c₂ : ℝ} (hd : 0 < d) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (x y : EuclideanSpace ℝ (Fin d)) :
    -1 < ssim d c₁ c₂ x y := by
  obtain ⟨den, hden, hdA, hsA, hdB, hsB, _, hplus⟩ := ssim_diff_sum_decomp hd hc₁ hc₂ x y
  have hpos : 0 < 1 + ssim d c₁ c₂ x y := by
    rw [hplus]
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos hsA hsB) (mul_nonneg hdA hdB)) (by linarith)
  linarith

/-- Magnitude bound `|ssim d c₁ c₂ x y| ≤ 1` for `0 < d`, `0 < c₁`, `0 < c₂`, via
`(μx ± μy)^2 ≥ 0` and centered variance-covariance decomposition. -/
theorem abs_ssim_le_one {d : ℕ} {c₁ c₂ : ℝ} (hd : 0 < d) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |ssim d c₁ c₂ x y| ≤ 1 := by
  obtain ⟨den, hden, hdA, hsA, hdB, hsB, hminus, _⟩ := ssim_diff_sum_decomp hd hc₁ hc₂ x y
  have hnn : 0 ≤ 1 - ssim d c₁ c₂ x y := by
    rw [hminus]
    exact div_nonneg (add_nonneg (mul_nonneg hdA hsB.le) (mul_nonneg hsA.le hdB)) (by linarith)
  exact abs_le.mpr ⟨(neg_one_lt_ssim hd hc₁ hc₂ x y).le, by linarith⟩

/-- Exact identity characterization of SSIM (`sec:5`): for `0 < d`, `0 < c₁`, `0 < c₂`,
`ssim d c₁ c₂ x y = 1 ↔ x = y`. -/
theorem ssim_eq_one_iff {d : ℕ} {c₁ c₂ : ℝ} (hd : 0 < d) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ssim d c₁ c₂ x y = 1 ↔ x = y := by
  refine ⟨fun h1 ↦ ?_, fun hxy ↦ hxy ▸ ssim_self hd hc₁ hc₂ x⟩
  have hn : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨den, hden, hdA, hsA, hdB, hsB, hminus, _⟩ := ssim_diff_sum_decomp hd hc₁ hc₂ x y
  rw [h1, sub_self, eq_comm, div_eq_zero_iff] at hminus
  have hsum0 := hminus.resolve_right (by linarith)
  have hterm1 : ((∑ i : Fin d, x i) / (d : ℝ) - (∑ i : Fin d, y i) / (d : ℝ)) ^ 2 *
      ((∑ i : Fin d, ((x i - (∑ j : Fin d, x j) / (d : ℝ)) +
        (y i - (∑ j : Fin d, y j) / (d : ℝ))) ^ 2) / (d : ℝ) + 2 * c₂) = 0 :=
    le_antisymm (by linarith [mul_nonneg hsA.le hdB]) (mul_nonneg hdA hsB.le)
  have hterm2 : (((∑ i : Fin d, x i) / (d : ℝ) + (∑ i : Fin d, y i) / (d : ℝ)) ^ 2 + 2 * c₁) *
      ((∑ i : Fin d, ((x i - (∑ j : Fin d, x j) / (d : ℝ)) -
        (y i - (∑ j : Fin d, y j) / (d : ℝ))) ^ 2) / (d : ℝ)) = 0 := by linarith
  have hμ : (∑ i : Fin d, x i) / (d : ℝ) = (∑ i : Fin d, y i) / (d : ℝ) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm1).resolve_right hsB.ne'))
  have hdiv0 := (mul_eq_zero.mp hterm2).resolve_left hsA.ne'
  have hsq_sum := (div_eq_zero_iff.mp hdiv0).resolve_right hn.ne'
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq_sum
  ext i
  have hi := sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
  linarith [hμ]

end NoiseAndMetrics

end Papers.arxiv_2409_16564
