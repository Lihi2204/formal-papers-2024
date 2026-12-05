module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssem Sifaou, Osvaldo Simeone,
   "Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems",
   arXiv:2405.15415 (v1), https://arxiv.org/abs/2405.15415v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Statistics.GaussianProcess.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2405_15415.Covariance
public import Papers.arxiv_2405_15415.Defs

import Mathlib.Analysis.Convex.Mul

/-!
# Prediction-Powered mmWave Massive MIMO Beam Alignment

This module formalizes codebook-based analog beam selection, SNR and spectral efficiency
(channel capacity), RBF kernel Nyström feature extraction, location-based regularized softmax
regression, convexity and strict convexity of the ERM and tuned CPPI objectives, channel knowledge
map (CKM) multipath geometry, 2D uniform planar array (UPA) steering vectors, uniform UPA DFT
grid codebooks, and CKM-driven beam prediction from Section VIII of Sifaou and Simeone,
*Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems*
(`arXiv:2405.15415v1`), in Lean under standard Lean axioms.

## Main declarations

* `beamAmplitude`, `beamGain`, `IsOptimalBeam`, `optimalBeam`, `isOptimalBeam_optimalBeam`,
  `optimalBeam_eq_of_strictMax`, `beamSNR`, `beamCapacity`, `beamSNR_le_of_isOptimalBeam`,
  `beamCapacity_le_of_isOptimalBeam`: analog beamforming gain, optimal codebook selection, SNR,
  and channel capacity $\log_2(1 + \mathrm{SNR})$.
* `rbfKernel`, `rbfKernel_def`, `rbfKernel_self`, `rbfKernel_symm`, `rbfKernel_pos`,
  `rbfKernel_le_one`, `nystromFeatureMap`, `nystromFeatureMap_def`, `nystromFeatureMap_apply`:
  Gaussian RBF kernel on 3D UE positions (specializing `ProbabilityTheory.rbfKernel`) and
  Nyström kernel feature map $\psi(x) \in \mathbb{R}^m$.
* `beamSoftmaxScore`, `beamSoftmaxProb`, `beamSoftmaxProb_le_iff_score_le`,
  `IsSoftmaxPredictedBeam`, `isSoftmaxPredictedBeam_iff_score`, `softmaxPredictedBeam`,
  `isSoftmaxPredictedBeam_softmaxPredictedBeam`, `beamSoftmaxLoss`,
  `beamSoftmaxLoss_eq_logSumExp_sub`: softmax logits, probabilities, score-monotonicity
  equivalence, deterministic argmax beam predictor, and regularized cross-entropy loss.
* `beamSoftmaxLoss_convexOn`, `beamSoftmaxLoss_strictConvexOn`,
  `ermLoss_beamSoftmaxLoss_convexOn`, `ermLoss_beamSoftmaxLoss_strictConvexOn`,
  `tunedCppiLoss_beamSoftmaxLoss_convexOn`, `tunedCppiLoss_beamSoftmaxLoss_strictConvexOn`,
  `isPopulationMinimizer_beamSoftmaxLoss_iff`, `IsErmMinimizer.eq_of_beamSoftmaxLoss`,
  `IsTunedCppiMinimizer.eq_of_beamSoftmaxLoss`: convexity, strict convexity, and minimizer
  characterization/uniqueness for regularized beam softmax regression.
* `upaSteeringVec`, `upaSteeringVec_apply_finProdFinEquiv`, `upaSteeringVec_apply_mul`,
  `norm_upaSteeringVec_eq_one`, `upaGridBeam`, `upaGridBeam_def`, `norm_upaGridBeam_eq_one`,
  `cos_arccos_upaGridBeam`, `sin_arcsin_upaGridBeam`, `upaGridCodebook`, `upaGridCodebook_def`,
  `upaGridCodebook_apply`, `norm_upaGridCodebook_eq_one`, `upaMultipathChannel`,
  `beamAmplitude_upaMultipathChannel`, `ckmBeamPredictor`, `isOptimalBeam_ckmBeamPredictor`,
  `ckm_beam_alignment_witness`: Kronecker UPA steering vectors, uniform UPA DFT grid codebooks,
  CKM multipath channel model (using `MultipathComponent` and `MultipathInfo` defined in
  `Papers.arxiv_2405_15415.Defs`), pathwise inner-product expansion, CKM predictor optimality,
  and concrete intended-domain witness.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2405.15415v1`):

* Section VIII-A (`\label{beam_alignment}`, `\eqref{beam_selection}`,
  `\eqref{linear_softmax_reg}` [eq. (44), noting that the source omits a closing parenthesis in
  the softmax denominator], `\eqref{opt_param}`, `\eqref{loss_func}`): `beamAmplitude`,
  `beamGain`, `IsOptimalBeam`, `optimalBeam`, `rbfKernel` (via `ProbabilityTheory.rbfKernel`),
  `nystromFeatureMap`, `beamSoftmaxScore`, `beamSoftmaxProb`, `IsSoftmaxPredictedBeam`,
  `isSoftmaxPredictedBeam_iff_score`, `softmaxPredictedBeam`, `beamSoftmaxLoss`,
  `beamSoftmaxLoss_eq_logSumExp_sub`, `beamSoftmaxLoss_convexOn`, `beamSoftmaxLoss_strictConvexOn`,
  `tunedCppiLoss_beamSoftmaxLoss_convexOn`, `tunedCppiLoss_beamSoftmaxLoss_strictConvexOn`,
  `isPopulationMinimizer_beamSoftmaxLoss_iff`, `IsErmMinimizer.eq_of_beamSoftmaxLoss`,
  `IsTunedCppiMinimizer.eq_of_beamSoftmaxLoss`.
* Section VIII-B (`\eqref{model_f_beam}`, `\eqref{Z_expression}`, `\eqref{channel_func}`):
  `MultipathComponent` and `MultipathInfo` (from `Papers.arxiv_2405_15415.Defs`),
  `upaSteeringVec`, `norm_upaSteeringVec_eq_one`, `upaMultipathChannel`,
  `beamAmplitude_upaMultipathChannel`, `ckmBeamPredictor`, `isOptimalBeam_ckmBeamPredictor`.
* Section VIII-C (eq. (50), channel capacity $\log_2(1 + \mathrm{SNR})$, and the Kronecker
  product-based UPA DFT grid codebook uniformly sampled over $\sin(\phi)$ and $\cos(\theta)$
  with resolutions $1/(2N_y)$ and $1/(2N_z)$): `beamSNR`, `beamCapacity`,
  `beamSNR_le_of_isOptimalBeam`, `beamCapacity_le_of_isOptimalBeam`, `upaGridBeam`,
  `norm_upaGridBeam_eq_one`, `cos_arccos_upaGridBeam`, `sin_arcsin_upaGridBeam`,
  `upaGridCodebook`, `norm_upaGridCodebook_eq_one`, `ckm_beam_alignment_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_15415

open scoped InnerProductSpace Matrix
open MeasureTheory Set Finset WithLp

/-! ### Private Convexity Helpers -/

section Helpers

private lemma strictConvexOn_norm_sq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : StrictConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)))
  have h1 : a - a ^ 2 = a * b := by
    calc a - a ^ 2 = a * (a + b) - a ^ 2 := by rw [hab, mul_one]
      _ = a * b := by ring
  have h2 : b - b ^ 2 = a * b := by
    calc b - b ^ 2 = b * (a + b) - b ^ 2 := by rw [hab, mul_one]
      _ = a * b := by ring
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right]
    calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
          ((a * ‖x‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫_ℝ)) + (b * ‖y‖) ^ 2)
        = (a - a ^ 2) * ‖x‖ ^ 2 + (b - b ^ 2) * ‖y‖ ^ 2 - 2 * a * b * ⟪x, y⟫_ℝ := by ring
      _ = a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by rw [h1, h2]; ring
  dsimp only; simp only [smul_eq_mul]; linarith

private lemma convexOn_norm_sq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) :=
  strictConvexOn_norm_sq_univ.convexOn

private lemma convexOn_sum_norm_sq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k : ℕ) :
    ConvexOn ℝ Set.univ (fun θ : Fin k → E ↦ ∑ j : Fin k, ‖θ j‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦
    convexOn_norm_sq_univ.2 (mem_univ (x j)) (mem_univ (y j)) ha hb hab

private lemma strictConvexOn_sum_norm_sq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k : ℕ) :
    StrictConvexOn ℝ Set.univ (fun θ : Fin k → E ↦ ∑ j : Fin k, ‖θ j‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hne : ∃ j₀ : Fin k, x j₀ ≠ y j₀ := by by_contra h; push Not at h; exact hxy (funext h)
  obtain ⟨j₀, hj₀⟩ := hne
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · exact convexOn_norm_sq_univ.2 (mem_univ (x j)) (mem_univ (y j)) ha.le hb.le hab
  · exact strictConvexOn_norm_sq_univ.2 (mem_univ (x j₀)) (mem_univ (y j₀)) hj₀ ha hb hab

end Helpers

/-! ### Codebook Beamforming, SNR, and Channel Capacity -/

section CodebookBeamforming

/-- Complex beamformed channel amplitude $u^H H w \in \mathbb{C}$. -/
def beamAmplitude {N_TX N_RX : ℕ} (u : EuclideanSpace ℂ (Fin N_TX))
    (w : EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ) : ℂ :=
  star u.ofLp ⬝ᵥ H *ᵥ w.ofLp

/-- Definitional expansion of `beamAmplitude`. -/
lemma beamAmplitude_def {N_TX N_RX : ℕ} (u : EuclideanSpace ℂ (Fin N_TX))
    (w : EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ) :
    beamAmplitude u w H = star u.ofLp ⬝ᵥ H *ᵥ w.ofLp := by rfl

/-- Real beamformed channel power gain $|u^H H w|^2 \in \mathbb{R}$. -/
noncomputable def beamGain {N_TX N_RX : ℕ} (u : EuclideanSpace ℂ (Fin N_TX))
    (w : EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ) : ℝ :=
  ‖star u.ofLp ⬝ᵥ H *ᵥ w.ofLp‖ ^ 2

/-- Definitional expansion of `beamGain`. -/
lemma beamGain_def {N_TX N_RX : ℕ} (u : EuclideanSpace ℂ (Fin N_TX))
    (w : EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ) :
    beamGain u w H = ‖star u.ofLp ⬝ᵥ H *ᵥ w.ofLp‖ ^ 2 := by rfl

/-- `beamGain` equals the squared complex norm of `beamAmplitude`. -/
lemma beamGain_eq_norm_beamAmplitude_sq {N_TX N_RX : ℕ} (u : EuclideanSpace ℂ (Fin N_TX))
    (w : EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ) :
    beamGain u w H = ‖beamAmplitude u w H‖ ^ 2 := by
  rw [beamGain_def, beamAmplitude_def]

/-- `beamGain` is always nonnegative. -/
lemma beamGain_nonneg {N_TX N_RX : ℕ} (u : EuclideanSpace ℂ (Fin N_TX))
    (w : EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ) :
    0 ≤ beamGain u w H := by
  rw [beamGain_def]; exact sq_nonneg _

/-- Predicate asserting that codebook index `jStar` maximizes $|u_j^H H w_j|^2$ over `Fin J`. -/
def IsOptimalBeam {J N_TX N_RX : ℕ} (u : Fin J → EuclideanSpace ℂ (Fin N_TX))
    (w : Fin J → EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ)
    (jStar : Fin J) : Prop :=
  ∀ j : Fin J, beamGain (u j) (w j) H ≤ beamGain (u jStar) (w jStar) H

/-- Definitional expansion of `IsOptimalBeam`. -/
lemma isOptimalBeam_def {J N_TX N_RX : ℕ} (u : Fin J → EuclideanSpace ℂ (Fin N_TX))
    (w : Fin J → EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ)
    (jStar : Fin J) : IsOptimalBeam u w H jStar =
      ∀ j : Fin J, beamGain (u j) (w j) H ≤ beamGain (u jStar) (w jStar) H := by rfl

/-- Characterization of `IsOptimalBeam`. -/
@[simp, grind =] lemma isOptimalBeam_iff {J N_TX N_RX : ℕ}
    (u : Fin J → EuclideanSpace ℂ (Fin N_TX)) (w : Fin J → EuclideanSpace ℂ (Fin N_RX))
    (H : Matrix (Fin N_TX) (Fin N_RX) ℂ) (jStar : Fin J) :
    IsOptimalBeam u w H jStar ↔
      ∀ j : Fin J, beamGain (u j) (w j) H ≤ beamGain (u jStar) (w jStar) H := by
  rw [isOptimalBeam_def]

/-- Deterministic codebook maximizer $\arg\max_{j \in \mathcal{J}} |u_j^H H w_j|^2$ for `0 < J`. -/
noncomputable def optimalBeam {J N_TX N_RX : ℕ} (u : Fin J → EuclideanSpace ℂ (Fin N_TX))
    (w : Fin J → EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ)
    (hJ : 0 < J) : Fin J :=
  ((List.finRange J).argmax (fun j ↦ beamGain (u j) (w j) H)).getD ⟨0, hJ⟩

/-- Definitional expansion of `optimalBeam`. -/
lemma optimalBeam_def {J N_TX N_RX : ℕ} (u : Fin J → EuclideanSpace ℂ (Fin N_TX))
    (w : Fin J → EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ)
    (hJ : 0 < J) : optimalBeam u w H hJ =
      ((List.finRange J).argmax (fun j ↦ beamGain (u j) (w j) H)).getD ⟨0, hJ⟩ := by rfl

/-- `optimalBeam` always achieves the maximum beam gain over the codebook. -/
theorem isOptimalBeam_optimalBeam {J N_TX N_RX : ℕ} (u : Fin J → EuclideanSpace ℂ (Fin N_TX))
    (w : Fin J → EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ)
    (hJ : 0 < J) : IsOptimalBeam u w H (optimalBeam u w H hJ) := by
  rw [isOptimalBeam_iff]
  intro j
  rcases hArg : (List.finRange J).argmax (fun k ↦ beamGain (u k) (w k) H) with - | m
  · exact (hJ.ne' (List.finRange_eq_nil_iff.mp (List.argmax_eq_none.mp hArg))).elim
  · rw [show optimalBeam u w H hJ = m from by rw [optimalBeam_def, hArg]; rfl]
    exact List.le_of_mem_argmax (List.mem_finRange j) hArg

/-- If `jStar` strictly beats all other beams in gain, then `optimalBeam` equals `jStar`. -/
theorem optimalBeam_eq_of_strictMax {J N_TX N_RX : ℕ} (u : Fin J → EuclideanSpace ℂ (Fin N_TX))
    (w : Fin J → EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ)
    (hJ : 0 < J) {jStar : Fin J}
    (hStrict : ∀ j : Fin J, j ≠ jStar →
      beamGain (u j) (w j) H < beamGain (u jStar) (w jStar) H) :
    optimalBeam u w H hJ = jStar := by
  by_contra hne
  have h1 := (isOptimalBeam_iff u w H _).mp (isOptimalBeam_optimalBeam u w H hJ) jStar
  have h2 := hStrict (optimalBeam u w H hJ) hne
  linarith

/-- Signal-to-noise ratio $\mathrm{SNR} = P |u^H H w|^2 / \sigma^2$. Division by `σ_sq ≤ 0`
totalizes in Lean; all SNR and capacity theorems carry the `0 < σ_sq` guard. -/
noncomputable def beamSNR {N_TX N_RX : ℕ} (P σ_sq : ℝ) (u : EuclideanSpace ℂ (Fin N_TX))
    (w : EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ) : ℝ :=
  P * beamGain u w H / σ_sq

/-- Definitional expansion of `beamSNR`. -/
lemma beamSNR_def {N_TX N_RX : ℕ} (P σ_sq : ℝ) (u : EuclideanSpace ℂ (Fin N_TX))
    (w : EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ) :
    beamSNR P σ_sq u w H = P * beamGain u w H / σ_sq := by rfl

/-- Nonnegativity of `beamSNR` under `0 ≤ P` and `0 < σ_sq`. -/
theorem beamSNR_nonneg {N_TX N_RX : ℕ} {P σ_sq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σ_sq)
    (u : EuclideanSpace ℂ (Fin N_TX)) (w : EuclideanSpace ℂ (Fin N_RX))
    (H : Matrix (Fin N_TX) (Fin N_RX) ℂ) : 0 ≤ beamSNR P σ_sq u w H := by
  rw [beamSNR_def]
  exact div_nonneg (mul_nonneg hP (beamGain_nonneg u w H)) hσ.le

/-- Any optimal beam maximizes `beamSNR` over the codebook when `0 ≤ P` and `0 < σ_sq`. -/
theorem beamSNR_le_of_isOptimalBeam {J N_TX N_RX : ℕ} {P σ_sq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σ_sq)
    {u : Fin J → EuclideanSpace ℂ (Fin N_TX)} {w : Fin J → EuclideanSpace ℂ (Fin N_RX)}
    {H : Matrix (Fin N_TX) (Fin N_RX) ℂ} {jStar : Fin J}
    (hOpt : IsOptimalBeam u w H jStar) (j : Fin J) :
    beamSNR P σ_sq (u j) (w j) H ≤ beamSNR P σ_sq (u jStar) (w jStar) H := by
  rw [beamSNR_def, beamSNR_def]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((isOptimalBeam_iff u w H jStar).mp hOpt j) hP) hσ.le

/-- Channel capacity $\log_2(1 + \mathrm{SNR})$ in bps/Hz. -/
noncomputable def beamCapacity {N_TX N_RX : ℕ} (P σ_sq : ℝ) (u : EuclideanSpace ℂ (Fin N_TX))
    (w : EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ) : ℝ :=
  Real.logb 2 (1 + beamSNR P σ_sq u w H)

/-- Definitional expansion of `beamCapacity`. -/
lemma beamCapacity_def {N_TX N_RX : ℕ} (P σ_sq : ℝ) (u : EuclideanSpace ℂ (Fin N_TX))
    (w : EuclideanSpace ℂ (Fin N_RX)) (H : Matrix (Fin N_TX) (Fin N_RX) ℂ) :
    beamCapacity P σ_sq u w H = Real.logb 2 (1 + beamSNR P σ_sq u w H) := by rfl

/-- Nonnegativity of `beamCapacity` under `0 ≤ P` and `0 < σ_sq`. -/
theorem beamCapacity_nonneg {N_TX N_RX : ℕ} {P σ_sq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σ_sq)
    (u : EuclideanSpace ℂ (Fin N_TX)) (w : EuclideanSpace ℂ (Fin N_RX))
    (H : Matrix (Fin N_TX) (Fin N_RX) ℂ) : 0 ≤ beamCapacity P σ_sq u w H := by
  rw [beamCapacity_def]
  exact Real.logb_nonneg (by norm_num) (by linarith [beamSNR_nonneg hP hσ u w H])

/-- Any optimal beam maximizes `beamCapacity` over the codebook when `0 ≤ P` and `0 < σ_sq`. -/
theorem beamCapacity_le_of_isOptimalBeam {J N_TX N_RX : ℕ} {P σ_sq : ℝ} (hP : 0 ≤ P)
    (hσ : 0 < σ_sq) {u : Fin J → EuclideanSpace ℂ (Fin N_TX)}
    {w : Fin J → EuclideanSpace ℂ (Fin N_RX)} {H : Matrix (Fin N_TX) (Fin N_RX) ℂ}
    {jStar : Fin J} (hOpt : IsOptimalBeam u w H jStar) (j : Fin J) :
    beamCapacity P σ_sq (u j) (w j) H ≤ beamCapacity P σ_sq (u jStar) (w jStar) H := by
  rw [beamCapacity_def, beamCapacity_def]
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith [beamSNR_nonneg hP hσ (u j) (w j) H])
    (by linarith [beamSNR_le_of_isOptimalBeam hP hσ hOpt j])

end CodebookBeamforming

/-! ### Location-Based Softmax Regression and Convexity -/

section SoftmaxRegression

/-- Radial basis function (RBF) kernel $k(x, x') = \exp(-\gamma \|x - x'\|^2)$ on 3D UE
locations, specializing `ProbabilityTheory.rbfKernel`. -/
noncomputable abbrev rbfKernel (gamma : ℝ) (x x' : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ProbabilityTheory.rbfKernel gamma x x'

/-- Definitional expansion of `rbfKernel`. -/
lemma rbfKernel_def (gamma : ℝ) (x x' : EuclideanSpace ℝ (Fin 3)) :
    rbfKernel gamma x x' = Real.exp (-gamma * ‖x - x'‖ ^ 2) :=
  ProbabilityTheory.rbfKernel_def gamma x x'

/-- Self-evaluation `rbfKernel gamma x x = 1`. -/
lemma rbfKernel_self (gamma : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rbfKernel gamma x x = 1 :=
  ProbabilityTheory.rbfKernel_self gamma x

/-- Symmetry `rbfKernel gamma x x' = rbfKernel gamma x' x`. -/
lemma rbfKernel_symm (gamma : ℝ) (x x' : EuclideanSpace ℝ (Fin 3)) :
    rbfKernel gamma x x' = rbfKernel gamma x' x :=
  ProbabilityTheory.rbfKernel_symm gamma x x'

/-- Strict positivity of `rbfKernel`. -/
lemma rbfKernel_pos (gamma : ℝ) (x x' : EuclideanSpace ℝ (Fin 3)) :
    0 < rbfKernel gamma x x' :=
  ProbabilityTheory.rbfKernel_pos gamma x x'

/-- Upper bound `rbfKernel gamma x x' ≤ 1` for nonnegative bandwidth parameter `0 ≤ gamma`. -/
lemma rbfKernel_le_one {gamma : ℝ} (hgamma : 0 ≤ gamma) (x x' : EuclideanSpace ℝ (Fin 3)) :
    rbfKernel gamma x x' ≤ 1 :=
  ProbabilityTheory.rbfKernel_le_one hgamma x x'

/-- Nyström kernel feature map
$\psi(x) = K_{mm}^{-1/2} [k(x, \tilde x_1), \dots, k(x, \tilde x_m)]^T$ mapping a 3D UE location
`x` to `EuclideanSpace ℝ (Fin m)`, using `rbfKernel` (`ProbabilityTheory.rbfKernel`). -/
noncomputable def nystromFeatureMap {m : ℕ} (gamma : ℝ)
    (landmarks : Fin m → EuclideanSpace ℝ (Fin 3)) (invSqrtK : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanLin invSqrtK (WithLp.toLp 2 fun i ↦ rbfKernel gamma x (landmarks i))

/-- Function-level expansion of `nystromFeatureMap`. -/
lemma nystromFeatureMap_def {m : ℕ} (gamma : ℝ)
    (landmarks : Fin m → EuclideanSpace ℝ (Fin 3)) (invSqrtK : Matrix (Fin m) (Fin m) ℝ) :
    nystromFeatureMap gamma landmarks invSqrtK = fun x ↦
      Matrix.toEuclideanLin invSqrtK
        (WithLp.toLp 2 fun i ↦ rbfKernel gamma x (landmarks i)) := by rfl

/-- Pointwise evaluation formula for `nystromFeatureMap`. -/
@[simp, grind =] lemma nystromFeatureMap_apply {m : ℕ} (gamma : ℝ)
    (landmarks : Fin m → EuclideanSpace ℝ (Fin 3)) (invSqrtK : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    nystromFeatureMap gamma landmarks invSqrtK x =
      Matrix.toEuclideanLin invSqrtK
        (WithLp.toLp 2 fun i ↦ rbfKernel gamma x (landmarks i)) := by rfl

/-- Softmax linear logit score $\langle \theta_j, \psi(x) \rangle$ for beam index `j`. -/
noncomputable def beamSoftmaxScore {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin J) : ℝ :=
  ⟪θ j, ψ x⟫_ℝ

/-- Function-level expansion of `beamSoftmaxScore`. -/
lemma beamSoftmaxScore_def {J m : ℕ} (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) :
    beamSoftmaxScore ψ θ x = fun j ↦ ⟪θ j, ψ x⟫_ℝ := by rfl

/-- Pointwise evaluation formula for `beamSoftmaxScore`. -/
@[simp, grind =] lemma beamSoftmaxScore_apply {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin J) :
    beamSoftmaxScore ψ θ x j = ⟪θ j, ψ x⟫_ℝ := by rfl

/-- Softmax class probability $\exp(\theta_j^T \psi(x)) / \sum_{j'} \exp(\theta_{j'}^T \psi(x))$. -/
noncomputable def beamSoftmaxProb {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin J) : ℝ :=
  Finset.univ.softmax (beamSoftmaxScore ψ θ x) j

/-- Function-level expansion of `beamSoftmaxProb`. -/
lemma beamSoftmaxProb_def {J m : ℕ} (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) :
    beamSoftmaxProb ψ θ x = Finset.univ.softmax (beamSoftmaxScore ψ θ x) := by rfl

/-- Explicit exponential-ratio formula for `beamSoftmaxProb`. -/
lemma beamSoftmaxProb_apply {J m : ℕ} (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin J) :
    beamSoftmaxProb ψ θ x j =
      Real.exp ⟪θ j, ψ x⟫_ℝ / ∑ j' : Fin J, Real.exp ⟪θ j', ψ x⟫_ℝ := by
  rw [beamSoftmaxProb_def, Finset.softmax_apply]
  simp only [beamSoftmaxScore_apply]

/-- Positivity of `beamSoftmaxProb`. -/
lemma beamSoftmaxProb_pos {J m : ℕ} (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin J) :
    0 < beamSoftmaxProb ψ θ x j := by
  rw [beamSoftmaxProb_def]
  exact Finset.softmax_pos ⟨j, Finset.mem_univ j⟩ _ j

/-- Upper bound `beamSoftmaxProb ≤ 1`. -/
lemma beamSoftmaxProb_le_one {J m : ℕ} (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin J) :
    beamSoftmaxProb ψ θ x j ≤ 1 := by
  rw [beamSoftmaxProb_def]
  exact Finset.softmax_le_one _ (Finset.mem_univ j)

/-- For `0 < J`, `beamSoftmaxProb` sums to `1` over the codebook. -/
lemma sum_beamSoftmaxProb {J m : ℕ} (hJ : 0 < J)
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin J, beamSoftmaxProb ψ θ x j = 1 := by
  rw [beamSoftmaxProb_def]
  exact Finset.sum_softmax ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ _

/-- Monotonicity equivalence between softmax probabilities and linear logit scores. -/
theorem beamSoftmaxProb_le_iff_score_le {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (j₁ j₂ : Fin J) :
    beamSoftmaxProb ψ θ x j₁ ≤ beamSoftmaxProb ψ θ x j₂ ↔
      beamSoftmaxScore ψ θ x j₁ ≤ beamSoftmaxScore ψ θ x j₂ := by
  have hSumPos : 0 < ∑ j' : Fin J, Real.exp ⟪θ j', ψ x⟫_ℝ :=
    Finset.sum_pos (fun j' _ ↦ Real.exp_pos _) ⟨j₁, Finset.mem_univ j₁⟩
  rw [beamSoftmaxProb_apply, beamSoftmaxProb_apply, div_le_div_iff_of_pos_right hSumPos,
    Real.exp_le_exp, beamSoftmaxScore_apply, beamSoftmaxScore_apply]

/-- Predicate asserting that `jHat` achieves the maximum softmax probability at location `x`. -/
def IsSoftmaxPredictedBeam {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (jHat : Fin J) :
    Prop :=
  ∀ j : Fin J, beamSoftmaxProb ψ θ x j ≤ beamSoftmaxProb ψ θ x jHat

/-- Definitional expansion of `IsSoftmaxPredictedBeam`. -/
lemma isSoftmaxPredictedBeam_def {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (jHat : Fin J) :
    IsSoftmaxPredictedBeam ψ θ x jHat =
      ∀ j : Fin J, beamSoftmaxProb ψ θ x j ≤ beamSoftmaxProb ψ θ x jHat := by rfl

/-- Characterization of `IsSoftmaxPredictedBeam`. -/
@[simp, grind =] lemma isSoftmaxPredictedBeam_iff {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (jHat : Fin J) :
    IsSoftmaxPredictedBeam ψ θ x jHat ↔
      ∀ j : Fin J, beamSoftmaxProb ψ θ x j ≤ beamSoftmaxProb ψ θ x jHat := by
  rw [isSoftmaxPredictedBeam_def]

/-- Maximizing `beamSoftmaxProb` over `Fin J` is equivalent to maximizing the linear logit score
`beamSoftmaxScore`. -/
theorem isSoftmaxPredictedBeam_iff_score {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (jHat : Fin J) :
    IsSoftmaxPredictedBeam ψ θ x jHat ↔
      ∀ j : Fin J, beamSoftmaxScore ψ θ x j ≤ beamSoftmaxScore ψ θ x jHat := by
  rw [isSoftmaxPredictedBeam_iff]
  exact forall_congr' fun j ↦ beamSoftmaxProb_le_iff_score_le ψ θ x j jHat

/-- Deterministic softmax-regression beam predictor
$\hat{Y}(x) = \arg\max_{j \in \mathcal{J}} p_j(x; \theta)$ for `0 < J`. -/
noncomputable def softmaxPredictedBeam {J m : ℕ} (hJ : 0 < J)
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) : Fin J :=
  ((List.finRange J).argmax (beamSoftmaxProb ψ θ x)).getD ⟨0, hJ⟩

/-- Definitional expansion of `softmaxPredictedBeam`. -/
lemma softmaxPredictedBeam_def {J m : ℕ} (hJ : 0 < J)
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) :
    softmaxPredictedBeam hJ ψ θ x =
      ((List.finRange J).argmax (beamSoftmaxProb ψ θ x)).getD ⟨0, hJ⟩ := by rfl

/-- `softmaxPredictedBeam` achieves the maximum softmax class probability over `Fin J`. -/
theorem isSoftmaxPredictedBeam_softmaxPredictedBeam {J m : ℕ} (hJ : 0 < J)
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) :
    IsSoftmaxPredictedBeam ψ θ x (softmaxPredictedBeam hJ ψ θ x) := by
  rw [isSoftmaxPredictedBeam_iff]
  intro j
  rcases hArg : (List.finRange J).argmax (beamSoftmaxProb ψ θ x) with - | mIdx
  · exact (hJ.ne' (List.finRange_eq_nil_iff.mp (List.argmax_eq_none.mp hArg))).elim
  · rw [show softmaxPredictedBeam hJ ψ θ x = mIdx from by rw [softmaxPredictedBeam_def, hArg]; rfl]
    exact List.le_of_mem_argmax (List.mem_finRange j) hArg

/-- Regularized softmax regression cross-entropy loss:
$-\sum_{j \in \mathcal{J}} \mathbbm{1}_{\{y = j\}} \log p_j(x; \theta) + \gamma \|\theta\|_2^2$. -/
noncomputable def beamSoftmaxLoss {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (y : Fin J) : ℝ :=
  -(∑ j : Fin J, (if y = j then (1 : ℝ) else 0) * Real.log (beamSoftmaxProb ψ θ x j)) +
    γ * ∑ j : Fin J, ‖θ j‖ ^ 2

/-- Function-level expansion of `beamSoftmaxLoss`. -/
lemma beamSoftmaxLoss_def {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) (γ : ℝ) :
    beamSoftmaxLoss ψ γ = fun (θ : Fin J → EuclideanSpace ℝ (Fin m)) x y ↦
      -(∑ j : Fin J, (if y = j then (1 : ℝ) else 0) * Real.log (beamSoftmaxProb ψ θ x j)) +
        γ * ∑ j : Fin J, ‖θ j‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `beamSoftmaxLoss`. -/
@[simp, grind =] lemma beamSoftmaxLoss_apply {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (y : Fin J) :
    beamSoftmaxLoss ψ γ θ x y =
      -(∑ j : Fin J, (if y = j then (1 : ℝ) else 0) * Real.log (beamSoftmaxProb ψ θ x j)) +
        γ * ∑ j : Fin J, ‖θ j‖ ^ 2 := by rfl

/-- Reduction of the indicator sum in `beamSoftmaxLoss` to $-\log p_y(x; \theta)$ plus the ridge
penalty. -/
lemma beamSoftmaxLoss_eq_neg_log {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (y : Fin J) :
    beamSoftmaxLoss ψ γ θ x y =
      -Real.log (beamSoftmaxProb ψ θ x y) + γ * ∑ j : Fin J, ‖θ j‖ ^ 2 := by
  simp [beamSoftmaxLoss_apply, Finset.sum_ite_eq]

/-- Log-sum-exp representation of `beamSoftmaxLoss`. -/
theorem beamSoftmaxLoss_eq_logSumExp_sub {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (y : Fin J) :
    beamSoftmaxLoss ψ γ θ x y =
      Finset.univ.logSumExp (beamSoftmaxScore ψ θ x) - ⟪θ y, ψ x⟫_ℝ +
        γ * ∑ j : Fin J, ‖θ j‖ ^ 2 := by
  rw [beamSoftmaxLoss_eq_neg_log, beamSoftmaxProb_def, Finset.log_softmax ⟨y, Finset.mem_univ y⟩]
  simp only [beamSoftmaxScore_apply]; ring

/-- Nonnegativity of `beamSoftmaxLoss` when `0 ≤ γ`. -/
theorem beamSoftmaxLoss_nonneg {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 ≤ γ)
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (y : Fin J) :
    0 ≤ beamSoftmaxLoss ψ γ θ x y := by
  rw [beamSoftmaxLoss_eq_neg_log]
  have hlog : Real.log (beamSoftmaxProb ψ θ x y) ≤ 0 :=
    Real.log_nonpos (beamSoftmaxProb_pos ψ θ x y).le (beamSoftmaxProb_le_one ψ θ x y)
  have hreg : 0 ≤ γ * ∑ j : Fin J, ‖θ j‖ ^ 2 :=
    mul_nonneg hγ (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  linarith

private noncomputable def beamSoftmaxBase {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (θ : Fin J → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Finset.univ.logSumExp (beamSoftmaxScore ψ θ x) + γ * ∑ j : Fin J, ‖θ j‖ ^ 2

private noncomputable def beamSoftmaxLin {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin 3)) (y : Fin J) :
    (Fin J → EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] ℝ where
  toFun θ := -⟪θ y, ψ x⟫_ℝ
  map_add' θ₁ θ₂ := by simp only [Pi.add_apply, inner_add_left]; ring
  map_smul' c θ := by
    simp only [Pi.smul_apply, real_inner_smul_left, smul_eq_mul, RingHom.id_apply]; ring

private lemma beamSoftmaxLoss_glm {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin 3)) (y : Fin J) :
    beamSoftmaxLoss ψ γ θ x y =
      beamSoftmaxBase ψ γ x θ + beamSoftmaxLin ψ x y θ + 0 := by
  rw [beamSoftmaxLoss_eq_logSumExp_sub]
  simp only [beamSoftmaxBase, beamSoftmaxLin, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private lemma convexOn_logSumExp_beamScore {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ConvexOn ℝ Set.univ (fun θ : Fin J → EuclideanSpace ℝ (Fin m) ↦
      Finset.univ.logSumExp (beamSoftmaxScore ψ θ x)) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b _ _ _ ↦ ?_⟩
    have h12 : θ₁ = θ₂ := Subsingleton.elim _ _
    subst h12; simp
  · let L : (Fin J → EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] (Fin J → ℝ) :=
      { toFun := fun θ j ↦ ⟪θ j, ψ x⟫_ℝ
        map_add' := fun θ₁ θ₂ ↦ by ext j; simp [inner_add_left]
        map_smul' := fun c θ ↦ by ext j; simp [real_inner_smul_left] }
    exact (Finset.convexOn_univ_logSumExp ⟨⟨0, hJ⟩, Finset.mem_univ _⟩).comp_linearMap L

private lemma beamSoftmaxBase_convexOn {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ConvexOn ℝ Set.univ (@beamSoftmaxBase J m ψ γ x) :=
  (convexOn_logSumExp_beamScore (J := J) ψ x).add ((convexOn_sum_norm_sq_univ J).smul hγ)

private lemma beamSoftmaxBase_strictConvexOn {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    StrictConvexOn ℝ Set.univ (@beamSoftmaxBase J m ψ γ x) := by
  have hReg : StrictConvexOn ℝ Set.univ (fun θ : Fin J → EuclideanSpace ℝ (Fin m) ↦
      γ * ∑ j : Fin J, ‖θ j‖ ^ 2) := by
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ hne a b ha hb hab ↦ ?_⟩
    have hlt := (strictConvexOn_sum_norm_sq_univ J).2 (mem_univ θ₁) (mem_univ θ₂) hne ha hb hab
    simpa [smul_eq_mul, mul_add, mul_left_comm] using mul_lt_mul_of_pos_left hlt hγ
  exact (convexOn_logSumExp_beamScore (J := J) ψ x).add_strictConvexOn hReg

/-- Pointwise convexity of `beamSoftmaxLoss` in `θ` when `0 ≤ γ`. -/
theorem beamSoftmaxLoss_convexOn {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ (Fin 3)) (y : Fin J) :
    ConvexOn ℝ Set.univ (fun θ ↦ beamSoftmaxLoss ψ γ θ x y) := by
  have hEq : (fun θ ↦ beamSoftmaxLoss ψ γ θ x y) =
      fun θ ↦ beamSoftmaxBase ψ γ x θ + (beamSoftmaxLin ψ x y θ + 0) := by
    ext θ; rw [beamSoftmaxLoss_glm]; ring
  rw [hEq]
  exact (beamSoftmaxBase_convexOn ψ hγ x).add
    (((beamSoftmaxLin ψ x y).convexOn convex_univ).add_const 0)

/-- Pointwise strict convexity of `beamSoftmaxLoss` in `θ` when `0 < γ`. -/
theorem beamSoftmaxLoss_strictConvexOn {J m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin 3)) (y : Fin J) :
    StrictConvexOn ℝ Set.univ (fun θ ↦ beamSoftmaxLoss ψ γ θ x y) := by
  have hEq : (fun θ ↦ beamSoftmaxLoss ψ γ θ x y) =
      fun θ ↦ beamSoftmaxBase ψ γ x θ + (beamSoftmaxLin ψ x y θ + 0) := by
    ext θ; rw [beamSoftmaxLoss_glm]; ring
  rw [hEq]
  exact (beamSoftmaxBase_strictConvexOn ψ hγ x).add_convexOn
    (((beamSoftmaxLin ψ x y).convexOn convex_univ).add_const 0)

/-- Convexity of `ermLoss` for regularized beam softmax regression when `0 ≤ γ`. -/
theorem ermLoss_beamSoftmaxLoss_convexOn {J m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 ≤ γ)
    (X : Fin n → EuclideanSpace ℝ (Fin 3)) (Y : Fin n → Fin J) :
    ConvexOn ℝ Set.univ (ermLoss (beamSoftmaxLoss ψ γ) X Y) :=
  ermLoss_convexOn (beamSoftmaxLoss_convexOn ψ hγ) X Y

/-- Strict convexity of `ermLoss` for regularized beam softmax regression when `0 < n` and
`0 < γ`. -/
theorem ermLoss_beamSoftmaxLoss_strictConvexOn {J m n : ℕ} (hn : 0 < n)
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ)
    (X : Fin n → EuclideanSpace ℝ (Fin 3)) (Y : Fin n → Fin J) :
    StrictConvexOn ℝ Set.univ (ermLoss (beamSoftmaxLoss ψ γ) X Y) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ hne a b ha hb hab ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  simp only [ermLoss_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, beamSoftmaxLoss ψ γ (a • θ₁ + b • θ₂) (X i) (Y i) <
      ∑ i : Fin n,
        (a * beamSoftmaxLoss ψ γ θ₁ (X i) (Y i) + b * beamSoftmaxLoss ψ γ θ₂ (X i) (Y i)) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
    · exact (beamSoftmaxLoss_convexOn ψ hγ.le (X i) (Y i)).2
        (mem_univ θ₁) (mem_univ θ₂) ha.le hb.le hab
    · exact (beamSoftmaxLoss_strictConvexOn ψ hγ (X ⟨0, hn⟩) (Y ⟨0, hn⟩)).2
        (mem_univ θ₁) (mem_univ θ₂) hne ha hb hab
  have hmul := mul_lt_mul_of_pos_left hsum hn_pos
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hmul
  linarith

/-- Convexity of `tunedCppiLoss` for regularized beam softmax regression when `0 ≤ γ` and
`lam ∈ [0, 1]`. -/
theorem tunedCppiLoss_beamSoftmaxLoss_convexOn {J m n N K : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 ≤ γ)
    (X : Fin n → EuclideanSpace ℝ (Fin 3)) (Y : Fin n → Fin J)
    (Xtilde : Fin N → EuclideanSpace ℝ (Fin 3)) (fold : Fin n → Fin K)
    (f : Fin K → EuclideanSpace ℝ (Fin 3) → Fin J) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (tunedCppiLoss (beamSoftmaxLoss ψ γ) X Y Xtilde fold f lam) :=
  tunedCppiLoss_convexOn_of_glm (beamSoftmaxBase_convexOn ψ hγ) (beamSoftmaxLin ψ)
    (fun _ _ ↦ 0) (beamSoftmaxLoss_glm ψ γ) X Y Xtilde fold f hlam

/-- Strict convexity of `tunedCppiLoss` for regularized beam softmax regression when `0 < n`,
`0 < N`, `0 < K`, `0 < γ`, and `lam ∈ (0, 1)`. -/
theorem tunedCppiLoss_beamSoftmaxLoss_strictConvexOn {J m n N K : ℕ} (hn : 0 < n) (hN : 0 < N)
    (hK : 0 < K) (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ)
    (X : Fin n → EuclideanSpace ℝ (Fin 3)) (Y : Fin n → Fin J)
    (Xtilde : Fin N → EuclideanSpace ℝ (Fin 3)) (fold : Fin n → Fin K)
    (f : Fin K → EuclideanSpace ℝ (Fin 3) → Fin J) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConvexOn ℝ Set.univ (tunedCppiLoss (beamSoftmaxLoss ψ γ) X Y Xtilde fold f lam) :=
  tunedCppiLoss_strictConvexOn_of_glm hn hN hK (beamSoftmaxBase_strictConvexOn ψ hγ)
    (beamSoftmaxLin ψ) (fun _ _ ↦ 0) (beamSoftmaxLoss_glm ψ γ) X Y Xtilde fold f hlam

/-- Characterization of `IsPopulationMinimizer` for regularized beam softmax regression. -/
theorem isPopulationMinimizer_beamSoftmaxLoss_iff {J m : ℕ} [MeasurableSpace (Fin J)]
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (P_XY : Measure (EuclideanSpace ℝ (Fin 3) × Fin J))
    (θ : Fin J → EuclideanSpace ℝ (Fin m)) :
    IsPopulationMinimizer (beamSoftmaxLoss ψ γ) P_XY θ ↔
      ∀ θ' : Fin J → EuclideanSpace ℝ (Fin m),
        ∫ z, beamSoftmaxLoss ψ γ θ z.1 z.2 ∂P_XY ≤
          ∫ z, beamSoftmaxLoss ψ γ θ' z.1 z.2 ∂P_XY := by
  simp only [isPopulationMinimizer_iff, populationLoss_apply]

/-- Uniqueness of global ERM minimizers for regularized beam softmax regression when `0 < n` and
`0 < γ`. -/
theorem IsErmMinimizer.eq_of_beamSoftmaxLoss {J m n : ℕ} (hn : 0 < n)
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)} {γ : ℝ} (hγ : 0 < γ)
    {X : Fin n → EuclideanSpace ℝ (Fin 3)} {Y : Fin n → Fin J}
    {θ₁ θ₂ : Fin J → EuclideanSpace ℝ (Fin m)}
    (h₁ : IsErmMinimizer (beamSoftmaxLoss ψ γ) X Y θ₁)
    (h₂ : IsErmMinimizer (beamSoftmaxLoss ψ γ) X Y θ₂) :
    θ₁ = θ₂ := by
  by_contra hne
  have hsc := ermLoss_beamSoftmaxLoss_strictConvexOn hn ψ hγ X Y
  have hlt := @hsc.2 θ₁ (mem_univ θ₁) θ₂ (mem_univ θ₂) hne (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hle1 := (isErmMinimizer_iff _ _ _ _).mp h₁ ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂)
  have hle2 := (isErmMinimizer_iff _ _ _ _).mp h₂ θ₁
  simp only [smul_eq_mul] at hlt
  linarith

/-- Uniqueness of global tuned CPPI minimizers for regularized beam softmax regression when
`0 < n`, `0 < N`, `0 < K`, `0 < γ`, and `lam ∈ (0, 1)`. -/
theorem IsTunedCppiMinimizer.eq_of_beamSoftmaxLoss {J m n N K : ℕ} (hn : 0 < n) (hN : 0 < N)
    (hK : 0 < K) {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin m)} {γ : ℝ} (hγ : 0 < γ)
    {X : Fin n → EuclideanSpace ℝ (Fin 3)} {Y : Fin n → Fin J}
    {Xtilde : Fin N → EuclideanSpace ℝ (Fin 3)} {fold : Fin n → Fin K}
    {f : Fin K → EuclideanSpace ℝ (Fin 3) → Fin J} {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {θ₁ θ₂ : Fin J → EuclideanSpace ℝ (Fin m)}
    (h₁ : IsTunedCppiMinimizer (beamSoftmaxLoss ψ γ) X Y Xtilde fold f lam θ₁)
    (h₂ : IsTunedCppiMinimizer (beamSoftmaxLoss ψ γ) X Y Xtilde fold f lam θ₂) :
    θ₁ = θ₂ := by
  by_contra hne
  have hsc := tunedCppiLoss_beamSoftmaxLoss_strictConvexOn hn hN hK ψ hγ X Y Xtilde fold f hlam
  have hlt := @hsc.2 θ₁ (mem_univ θ₁) θ₂ (mem_univ θ₂) hne (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hle1 := (isTunedCppiMinimizer_iff _ _ _ _ _ _ _ _).mp h₁
    ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂)
  have hle2 := (isTunedCppiMinimizer_iff _ _ _ _ _ _ _ _).mp h₂ θ₁
  simp only [smul_eq_mul] at hlt
  linarith

end SoftmaxRegression

/-! ### CKM Multipath Representation, UPA Steering Vectors, and Beam Prediction -/

section CKMChannelModel

/-- Half-wavelength $N_y \times N_z$ uniform planar array (UPA) steering vector at zenith angle
`theta` and azimuth angle `phi`. -/
noncomputable def upaSteeringVec (Ny Nz : ℕ) (theta phi : ℝ) :
    EuclideanSpace ℂ (Fin (Ny * Nz)) :=
  WithLp.toLp 2 fun k ↦
    let p := finProdFinEquiv.symm k
    ((Real.sqrt (Ny * Nz : ℝ))⁻¹ : ℂ) *
      Complex.exp (Complex.I * Real.pi *
        ((p.1 : ℝ) * Real.sin theta * Real.sin phi + (p.2 : ℝ) * Real.cos theta))

/-- Definitional expansion of `upaSteeringVec`. -/
lemma upaSteeringVec_def (Ny Nz : ℕ) (theta phi : ℝ) :
    upaSteeringVec Ny Nz theta phi = WithLp.toLp 2 fun k ↦
      let p := finProdFinEquiv.symm k
      ((Real.sqrt (Ny * Nz : ℝ))⁻¹ : ℂ) *
        Complex.exp (Complex.I * Real.pi *
          ((p.1 : ℝ) * Real.sin theta * Real.sin phi + (p.2 : ℝ) * Real.cos theta)) := by rfl

/-- Evaluation of `upaSteeringVec` at planar index `finProdFinEquiv (iy, iz)`. -/
lemma upaSteeringVec_apply_finProdFinEquiv (Ny Nz : ℕ) (theta phi : ℝ) (iy : Fin Ny)
    (iz : Fin Nz) :
    upaSteeringVec Ny Nz theta phi (finProdFinEquiv (iy, iz)) =
      ((Real.sqrt (Ny * Nz : ℝ))⁻¹ : ℂ) *
        Complex.exp (Complex.I * Real.pi *
          ((iy : ℝ) * Real.sin theta * Real.sin phi + (iz : ℝ) * Real.cos theta)) := by
  rw [upaSteeringVec_def, PiLp.toLp_apply]; dsimp only; rw [Equiv.symm_apply_apply]

/-- Separable Kronecker factorization of `upaSteeringVec` across the `y`- and `z`-axes. -/
theorem upaSteeringVec_apply_mul (Ny Nz : ℕ) (theta phi : ℝ) (iy : Fin Ny) (iz : Fin Nz) :
    upaSteeringVec Ny Nz theta phi (finProdFinEquiv (iy, iz)) =
      (((Real.sqrt (Ny : ℝ))⁻¹ : ℂ) *
        Complex.exp (Complex.I * Real.pi * ((iy : ℝ) * Real.sin theta * Real.sin phi))) *
      (((Real.sqrt (Nz : ℝ))⁻¹ : ℂ) *
        Complex.exp (Complex.I * Real.pi * ((iz : ℝ) * Real.cos theta))) := by
  rw [upaSteeringVec_apply_finProdFinEquiv, Real.sqrt_mul (Nat.cast_nonneg Ny),
    Complex.ofReal_mul, mul_inv, mul_add, Complex.exp_add]
  ring

/-- For positive array dimensions `0 < Ny` and `0 < Nz`, `upaSteeringVec` has unit norm `1`. -/
theorem norm_upaSteeringVec_eq_one {Ny Nz : ℕ} (hNy : 0 < Ny) (hNz : 0 < Nz) (theta phi : ℝ) :
    ‖upaSteeringVec Ny Nz theta phi‖ = 1 := by
  have hPos : (0 : ℝ) < Ny * Nz := mul_pos (Nat.cast_pos.mpr hNy) (Nat.cast_pos.mpr hNz)
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hEntry : ∀ k : Fin (Ny * Nz),
      ‖upaSteeringVec Ny Nz theta phi k‖ ^ 2 = ((Ny * Nz : ℝ))⁻¹ := fun k ↦ by
    rw [upaSteeringVec_def, PiLp.toLp_apply]
    dsimp only
    rw [norm_mul, norm_inv, Complex.norm_real]
    have hPhase : ‖Complex.exp (Complex.I * Real.pi *
        ((((finProdFinEquiv.symm k).1 : ℝ) * Real.sin theta * Real.sin phi +
          ((finProdFinEquiv.symm k).2 : ℝ) * Real.cos theta) : ℂ))‖ = 1 := by
      rw [show Complex.I * Real.pi *
          ((((finProdFinEquiv.symm k).1 : ℝ) * Real.sin theta * Real.sin phi +
            ((finProdFinEquiv.symm k).2 : ℝ) * Real.cos theta) : ℂ) =
          ((Real.pi * (((finProdFinEquiv.symm k).1 : ℝ) * Real.sin theta * Real.sin phi +
            ((finProdFinEquiv.symm k).2 : ℝ) * Real.cos theta) : ℝ) : ℂ) * Complex.I from by
          push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hPhase, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hPos.le]
  simp_rw [hEntry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, mul_inv_cancel₀ hPos.ne']

/-- Uniform planar array (UPA) DFT grid beam at indices `(jy, jz)` with uniform sampling
resolutions $1/(2N_y)$ over $\sin\phi \in (-1, 1]$ and $1/(2N_z)$ over $\cos\theta \in (-1, 1]$. -/
noncomputable def upaGridBeam (Ny Nz : ℕ) (jy : Fin (4 * Ny)) (jz : Fin (4 * Nz)) :
    EuclideanSpace ℂ (Fin (Ny * Nz)) :=
  upaSteeringVec Ny Nz (Real.arccos (1 - (jz : ℝ) / (2 * Nz)))
    (Real.arcsin (1 - (jy : ℝ) / (2 * Ny)))

/-- Definitional expansion of `upaGridBeam`. -/
lemma upaGridBeam_def (Ny Nz : ℕ) (jy : Fin (4 * Ny)) (jz : Fin (4 * Nz)) :
    upaGridBeam Ny Nz jy jz =
      upaSteeringVec Ny Nz (Real.arccos (1 - (jz : ℝ) / (2 * Nz)))
        (Real.arcsin (1 - (jy : ℝ) / (2 * Ny))) := by rfl

/-- For positive array dimensions `0 < Ny` and `0 < Nz`, every grid beam `upaGridBeam` has unit
norm `1`. -/
theorem norm_upaGridBeam_eq_one {Ny Nz : ℕ} (hNy : 0 < Ny) (hNz : 0 < Nz)
    (jy : Fin (4 * Ny)) (jz : Fin (4 * Nz)) :
    ‖upaGridBeam Ny Nz jy jz‖ = 1 := by
  rw [upaGridBeam_def]
  exact norm_upaSteeringVec_eq_one hNy hNz _ _

/-- Exact cosine grid coordinate for `upaGridBeam`: when `0 < Nz`,
`1 - (jz : ℝ) / (2 * Nz) ∈ (-1, 1]`, so `Real.cos (Real.arccos (1 - (jz : ℝ) / (2 * Nz)))`
equals `1 - (jz : ℝ) / (2 * Nz)` with step resolution `1 / (2 * Nz)`. -/
theorem cos_arccos_upaGridBeam {Nz : ℕ} (hNz : 0 < Nz) (jz : Fin (4 * Nz)) :
    Real.cos (Real.arccos (1 - (jz : ℝ) / (2 * Nz))) = 1 - (jz : ℝ) / (2 * Nz) := by
  have hNz_pos : (0 : ℝ) < Nz := Nat.cast_pos.mpr hNz
  have hjz_lt : (jz : ℝ) < 4 * Nz := by exact_mod_cast jz.isLt
  have hdiv_le : (jz : ℝ) / (2 * Nz) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hdiv_nonneg : 0 ≤ (jz : ℝ) / (2 * Nz) := by positivity
  exact Real.cos_arccos (by linarith) (by linarith)

/-- Exact sine grid coordinate for `upaGridBeam`: when `0 < Ny`,
`1 - (jy : ℝ) / (2 * Ny) ∈ (-1, 1]`, so `Real.sin (Real.arcsin (1 - (jy : ℝ) / (2 * Ny)))`
equals `1 - (jy : ℝ) / (2 * Ny)` with step resolution `1 / (2 * Ny)`. -/
theorem sin_arcsin_upaGridBeam {Ny : ℕ} (hNy : 0 < Ny) (jy : Fin (4 * Ny)) :
    Real.sin (Real.arcsin (1 - (jy : ℝ) / (2 * Ny))) = 1 - (jy : ℝ) / (2 * Ny) := by
  have hNy_pos : (0 : ℝ) < Ny := Nat.cast_pos.mpr hNy
  have hjy_lt : (jy : ℝ) < 4 * Ny := by exact_mod_cast jy.isLt
  have hdiv_le : (jy : ℝ) / (2 * Ny) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hdiv_nonneg : 0 ≤ (jy : ℝ) / (2 * Ny) := by positivity
  exact Real.sin_arcsin (by linarith) (by linarith)

/-- Kronecker product-based UPA DFT grid codebook indexing all `(4 * Ny) * (4 * Nz)` beams
`(jy, jz)` via `finProdFinEquiv.symm`. -/
noncomputable def upaGridCodebook (Ny Nz : ℕ) :
    Fin ((4 * Ny) * (4 * Nz)) → EuclideanSpace ℂ (Fin (Ny * Nz)) :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    upaGridBeam Ny Nz p.1 p.2

/-- Function-level expansion of `upaGridCodebook`. -/
lemma upaGridCodebook_def (Ny Nz : ℕ) :
    upaGridCodebook Ny Nz = fun idx ↦
      let p := finProdFinEquiv.symm idx
      upaGridBeam Ny Nz p.1 p.2 := by rfl

/-- Pointwise evaluation formula for `upaGridCodebook`. -/
@[simp, grind =] lemma upaGridCodebook_apply (Ny Nz : ℕ) (idx : Fin ((4 * Ny) * (4 * Nz))) :
    upaGridCodebook Ny Nz idx =
      upaGridBeam Ny Nz (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl

/-- For positive array dimensions `0 < Ny` and `0 < Nz`, every beam in `upaGridCodebook` has
unit norm `1`. -/
theorem norm_upaGridCodebook_eq_one {Ny Nz : ℕ} (hNy : 0 < Ny) (hNz : 0 < Nz)
    (idx : Fin ((4 * Ny) * (4 * Nz))) :
    ‖upaGridCodebook Ny Nz idx‖ = 1 := by
  rw [upaGridCodebook_apply]
  exact norm_upaGridBeam_eq_one hNy hNz _ _

/-- Reconstructed narrowband multipath MIMO channel matrix $H = h(Z)$ for UPA arrays at BS/UE. -/
noncomputable def upaMultipathChannel (NyTx NzTx NyRx NzRx : ℕ) (Z : MultipathInfo) :
    Matrix (Fin (NyTx * NzTx)) (Fin (NyRx * NzRx)) ℂ :=
  ∑ l : Fin Z.L, (Z.paths l).gain •
    Matrix.vecMulVec
      (upaSteeringVec NyTx NzTx (Z.paths l).thetaAoD (Z.paths l).phiAoD).ofLp
      (star (upaSteeringVec NyRx NzRx (Z.paths l).thetaAoA (Z.paths l).phiAoA).ofLp)

/-- Definitional expansion of `upaMultipathChannel`. -/
lemma upaMultipathChannel_def (NyTx NzTx NyRx NzRx : ℕ) (Z : MultipathInfo) :
    upaMultipathChannel NyTx NzTx NyRx NzRx Z =
      ∑ l : Fin Z.L, (Z.paths l).gain •
        Matrix.vecMulVec
          (upaSteeringVec NyTx NzTx (Z.paths l).thetaAoD (Z.paths l).phiAoD).ofLp
          (star (upaSteeringVec NyRx NzRx (Z.paths l).thetaAoA (Z.paths l).phiAoA).ofLp) := by rfl

/-- Complex beam amplitude under `upaMultipathChannel` splits as a pathwise sum of inner
products with TX and RX steering vectors. -/
theorem beamAmplitude_upaMultipathChannel {NyTx NzTx NyRx NzRx : ℕ} (Z : MultipathInfo)
    (u : EuclideanSpace ℂ (Fin (NyTx * NzTx))) (w : EuclideanSpace ℂ (Fin (NyRx * NzRx))) :
    beamAmplitude u w (upaMultipathChannel NyTx NzTx NyRx NzRx Z) =
      ∑ l : Fin Z.L, (Z.paths l).gain *
        ⟪u, upaSteeringVec NyTx NzTx (Z.paths l).thetaAoD (Z.paths l).phiAoD⟫_ℂ *
        ⟪upaSteeringVec NyRx NzRx (Z.paths l).thetaAoA (Z.paths l).phiAoA, w⟫_ℂ := by
  simp only [beamAmplitude_def, upaMultipathChannel_def, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hVec : ((Matrix.vecMulVec
      (upaSteeringVec NyTx NzTx (Z.paths l).thetaAoD (Z.paths l).phiAoD).ofLp
      (star (upaSteeringVec NyRx NzRx (Z.paths l).thetaAoA (Z.paths l).phiAoA).ofLp)) *ᵥ
      w.ofLp) =
      ⟪upaSteeringVec NyRx NzRx (Z.paths l).thetaAoA (Z.paths l).phiAoA, w⟫_ℂ •
        (upaSteeringVec NyTx NzTx (Z.paths l).thetaAoD (Z.paths l).phiAoD).ofLp := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hVec, dotProduct_smul, smul_eq_mul, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct]
  ring

/-- CKM-based beam predictor $f(x) = g(c(x))$ selecting the optimal codebook index for the
CKM-predicted channel matrix $c(x)$. -/
noncomputable def ckmBeamPredictor {J N_TX N_RX : ℕ} (hJ : 0 < J)
    (u : Fin J → EuclideanSpace ℂ (Fin N_TX)) (w : Fin J → EuclideanSpace ℂ (Fin N_RX))
    (c : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N_TX) (Fin N_RX) ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : Fin J :=
  optimalBeam u w (c x) hJ

/-- Function-level expansion of `ckmBeamPredictor`. -/
lemma ckmBeamPredictor_def {J N_TX N_RX : ℕ} (hJ : 0 < J)
    (u : Fin J → EuclideanSpace ℂ (Fin N_TX)) (w : Fin J → EuclideanSpace ℂ (Fin N_RX))
    (c : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N_TX) (Fin N_RX) ℂ) :
    ckmBeamPredictor hJ u w c = fun x ↦ optimalBeam u w (c x) hJ := by rfl

/-- Pointwise evaluation formula for `ckmBeamPredictor`. -/
@[simp, grind =] lemma ckmBeamPredictor_apply {J N_TX N_RX : ℕ} (hJ : 0 < J)
    (u : Fin J → EuclideanSpace ℂ (Fin N_TX)) (w : Fin J → EuclideanSpace ℂ (Fin N_RX))
    (c : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N_TX) (Fin N_RX) ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ckmBeamPredictor hJ u w c x = optimalBeam u w (c x) hJ := by rfl

/-- `ckmBeamPredictor` yields an optimal beam for the CKM-estimated channel matrix `c x`. -/
theorem isOptimalBeam_ckmBeamPredictor {J N_TX N_RX : ℕ} (hJ : 0 < J)
    (u : Fin J → EuclideanSpace ℂ (Fin N_TX)) (w : Fin J → EuclideanSpace ℂ (Fin N_RX))
    (c : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N_TX) (Fin N_RX) ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    IsOptimalBeam u w (c x) (ckmBeamPredictor hJ u w c x) := by
  rw [ckmBeamPredictor_apply]
  exact isOptimalBeam_optimalBeam u w (c x) hJ

/-- Concrete finite intended-domain witness (`N_TX = 2, N_RX = 1, J = 2, m = 2, γ = 1`)
instantiating `MultipathComponent`, `MultipathInfo`, `upaMultipathChannel`, `upaGridCodebook`,
`rbfKernel` (`ProbabilityTheory.rbfKernel`), `nystromFeatureMap`, exact `beamGain`,
`IsOptimalBeam`, `optimalBeam`, `beamSNR`, `beamCapacity = Real.logb 2 5`,
`IsSoftmaxPredictedBeam`, and `StrictConvexOn` of `tunedCppiLoss` for regularized beam softmax
regression. -/
theorem ckm_beam_alignment_witness :
    let comp : MultipathComponent := ⟨(2 : ℂ), Real.pi / 2, 0, Real.pi / 2, 0⟩
    let Z : MultipathInfo := ⟨1, fun _ ↦ comp⟩
    let H : Matrix (Fin 2) (Fin 1) ℂ := upaMultipathChannel 2 1 1 1 Z
    let a0 : EuclideanSpace ℂ (Fin 2) := upaSteeringVec 2 1 (Real.pi / 2) 0
    let a1 : EuclideanSpace ℂ (Fin 2) :=
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • WithLp.toLp 2 ![(1 : ℂ), -1]
    let u : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![a0, a1]
    let w : Fin 2 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ upaSteeringVec 1 1 (Real.pi / 2) 0
    let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0, x 1]
    let θ_demo : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![![2, 0] |> WithLp.toLp 2, 0]
    let X : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[1, 0, 0], !₂[0, 1, 0]]
    let Y : Fin 2 → Fin 2 := ![0, 1]
    let Xtilde : Fin 1 → EuclideanSpace ℝ (Fin 3) := ![!₂[1, 1, 0]]
    let fold : Fin 2 → Fin 2 := finProdFold 2 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 3) → Fin 2 := fun _ _ ↦ 0
    let idx0 : Fin ((4 * 2) * (4 * 1)) := finProdFinEquiv (⟨4, by decide⟩, ⟨2, by decide⟩)
    let invSqrtK : Matrix (Fin 2) (Fin 2) ℝ := 1
    beamGain (u 0) (w 0) H = 4 ∧
      beamGain (u 1) (w 1) H = 0 ∧
      IsOptimalBeam u w H 0 ∧
      optimalBeam u w H (by decide) = 0 ∧
      beamSNR 1 1 (u 0) (w 0) H = 4 ∧
      beamCapacity 1 1 (u 0) (w 0) H = Real.logb 2 5 ∧
      IsSoftmaxPredictedBeam ψ θ_demo (X 0) 0 ∧
      StrictConvexOn ℝ Set.univ
        (tunedCppiLoss (beamSoftmaxLoss ψ 1) X Y Xtilde fold f (1 / 2)) ∧
      upaGridCodebook 2 1 idx0 = a0 ∧
      ‖upaGridCodebook 2 1 idx0‖ = 1 ∧
      rbfKernel 1 (X 0) (X 0) = 1 ∧
      rbfKernel 1 (X 0) (X 1) = Real.exp (-2) ∧
      nystromFeatureMap 1 X invSqrtK (X 0) = WithLp.toLp 2 ![1, Real.exp (-2)] := by
  intro comp Z H a0 a1 u w ψ θ_demo X Y Xtilde fold f idx0 invSqrtK
  have ha0 : ‖a0‖ = 1 := norm_upaSteeringVec_eq_one (by decide) (by decide) (Real.pi / 2) 0
  have ha1_ortho : ⟪a1, a0⟫_ℂ = 0 := by
    have ha0_val : a0 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • WithLp.toLp 2 ![(1 : ℂ), 1] := by
      ext k; fin_cases k <;> simp [a0, upaSteeringVec_def, Real.sin_zero, Real.cos_pi_div_two]
    rw [ha0_val, inner_smul_left, inner_smul_right]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hw0 : ‖w 0‖ = 1 := norm_upaSteeringVec_eq_one (by decide) (by decide) (Real.pi / 2) 0
  have hAmp0 : beamAmplitude (u 0) (w 0) H = 2 := by
    have hEq := beamAmplitude_upaMultipathChannel (NyTx := 2) (NzTx := 1) (NyRx := 1) (NzRx := 1)
      Z a0 (w 0)
    change beamAmplitude a0 (w 0) (upaMultipathChannel 2 1 1 1 Z) = 2
    rw [hEq, Fin.sum_univ_one]
    have h00 : ⟪a0, a0⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ha0]; norm_num
    have h11 : ⟪w 0, w 0⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw0]; norm_num
    change (2 : ℂ) * ⟪a0, a0⟫_ℂ * ⟪w 0, w 0⟫_ℂ = 2
    rw [h00, h11]; ring
  have hAmp1 : beamAmplitude (u 1) (w 1) H = 0 := by
    have hEq := beamAmplitude_upaMultipathChannel (NyTx := 2) (NzTx := 1) (NyRx := 1) (NzRx := 1)
      Z a1 (w 1)
    change beamAmplitude a1 (w 1) (upaMultipathChannel 2 1 1 1 Z) = 0
    rw [hEq, Fin.sum_univ_one]
    change (2 : ℂ) * ⟪a1, a0⟫_ℂ * ⟪w 0, w 1⟫_ℂ = 0
    rw [ha1_ortho, mul_zero, zero_mul]
  have hGain0 : beamGain (u 0) (w 0) H = 4 := by
    rw [beamGain_eq_norm_beamAmplitude_sq, hAmp0]; norm_num
  have hGain1 : beamGain (u 1) (w 1) H = 0 := by
    rw [beamGain_eq_norm_beamAmplitude_sq, hAmp1]; norm_num
  have hOpt : IsOptimalBeam u w H 0 := by
    rw [isOptimalBeam_iff]; intro j
    fin_cases j
    · exact le_rfl
    · change beamGain (u 1) (w 1) H ≤ beamGain (u 0) (w 0) H; rw [hGain0, hGain1]; norm_num
  have hBest : optimalBeam u w H (by decide) = 0 := by
    refine optimalBeam_eq_of_strictMax u w H (by decide) fun j hj ↦ ?_
    fin_cases j
    · exact (hj rfl).elim
    · change beamGain (u 1) (w 1) H < beamGain (u 0) (w 0) H; rw [hGain0, hGain1]; norm_num
  have hSNR : beamSNR 1 1 (u 0) (w 0) H = 4 := by rw [beamSNR_def, hGain0]; norm_num
  have hCap : beamCapacity 1 1 (u 0) (w 0) H = Real.logb 2 5 := by
    rw [beamCapacity_def, hSNR]; norm_num
  have hSoft : IsSoftmaxPredictedBeam ψ θ_demo (X 0) 0 := by
    rw [isSoftmaxPredictedBeam_iff_score]
    intro j; fin_cases j
    · exact le_rfl
    · simp only [beamSoftmaxScore_apply, θ_demo, ψ, X, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hGridBeam : upaGridCodebook 2 1 idx0 = a0 := by
    rw [upaGridCodebook_apply]
    dsimp only [idx0]
    rw [Equiv.symm_apply_apply]
    dsimp only [upaGridBeam, a0]
    have hCos : (1 - ((⟨2, by decide⟩ : Fin (4 * 1)) : ℝ) / (2 * (1 : ℕ))) = 0 := by norm_num
    have hSin : (1 - ((⟨4, by decide⟩ : Fin (4 * 2)) : ℝ) / (2 * (2 : ℕ))) = 0 := by norm_num
    rw [hCos, hSin, Real.arccos_zero, Real.arcsin_zero]
  have hGridNorm : ‖upaGridCodebook 2 1 idx0‖ = 1 :=
    norm_upaGridCodebook_eq_one (by decide) (by decide) idx0
  have hRbf0 : rbfKernel 1 (X 0) (X 0) = 1 := rbfKernel_self 1 (X 0)
  have hRbf1 : rbfKernel 1 (X 0) (X 1) = Real.exp (-2) := by
    rw [rbfKernel_def]
    congr 1
    have hNormSq : ‖X 0 - X 1‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [X, Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs, sq_abs]
      norm_num
    linarith
  have hNystrom : nystromFeatureMap 1 X invSqrtK (X 0) = WithLp.toLp 2 ![1, Real.exp (-2)] := by
    rw [nystromFeatureMap_apply, Matrix.toLpLin_apply]
    dsimp only [invSqrtK]
    rw [Matrix.one_mulVec]
    congr 1
    ext i; fin_cases i
    · exact hRbf0
    · exact hRbf1
  exact ⟨hGain0, hGain1, hOpt, hBest, hSNR, hCap, hSoft,
    tunedCppiLoss_beamSoftmaxLoss_strictConvexOn (by decide) (by decide) (by decide)
      ψ zero_lt_one X Y Xtilde fold f ⟨by norm_num, by norm_num⟩,
    hGridBeam, hGridNorm, hRbf0, hRbf1, hNystrom⟩

end CKMChannelModel

end Papers.arxiv_2405_15415
