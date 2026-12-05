module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Pic, Clément Dombry, Philippe
   Naveau, Maxime Taillardat, "Proper Scoring Rules for Multivariate Probabilistic Forecasts
   based on Aggregation and Transformation", arXiv:2407.00650 (v1),
   https://arxiv.org/abs/2407.00650v1, DOI: https://doi.org/10.5194/ascmo-11-23-2025. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00650.KernelScoringRules
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Monotone
import Papers.arxiv_2407_00650.UnivariateScores

/-!
# CRPS Haar Wavelet Parseval Series Expansion

This module formalizes the Haar wavelet system on $\mathbb{R}$, its plateau and triangle
primitives, the Brownian-covariance kernel bridge for the continuous ranked probability score
(`Statistics.crps`), and the complete unconditional Parseval wavelet series expansion of
$\mathrm{CRPS}(F, y)$ into shifted plateau and dyadic triangle squared-error transforms for all
$F \in \mathcal{P}_1(\mathbb{R})$ from Pic, Dombry, Naveau, and Taillardat, *Proper Scoring Rules
for Multivariate Probabilistic Forecasts based on Aggregation and Transformation*
(`arXiv:2407.00650v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_00650.haarScaling`, `Papers.arxiv_2407_00650.haarMother`,
  `Papers.arxiv_2407_00650.haarScalingShift`, `Papers.arxiv_2407_00650.haarWavelet`,
  `Papers.arxiv_2407_00650.crpsPlateau`, `Papers.arxiv_2407_00650.crpsTriangle`,
  `Papers.arxiv_2407_00650.crpsPlateauShift`, `Papers.arxiv_2407_00650.crpsTriangleWavelet`,
  `Papers.arxiv_2407_00650.crps_eq_kernelScoringRule_crpsKernel`, and
  `Papers.arxiv_2407_00650.crps_eq_tsum_plateau_add_triangle` (for `Statistics.crps`).

## Source correspondence

* Section 3 (lines 351, 382–391) and Appendix C.3 (`\label{appendix:proof-kernel-examples}`, lines
  1121–1142): `Statistics.crps`, `crps_eq_kernelScoringRule_crpsKernel`, `haarScaling`,
  `haarMother`, `haarScalingShift`, `haarWavelet`, `crpsPlateau`, `crpsTriangle`,
  `crpsPlateauShift`, `crpsTriangleWavelet`, `integral_cdf_sub_indicator_mul_haarScalingShift`,
  `sq_integral_cdf_sub_indicator_mul_haarScalingShift_eq_transformScoringRule`,
  `integral_cdf_sub_indicator_mul_haarWavelet`,
  `sq_integral_cdf_sub_indicator_mul_haarWavelet_eq_transformScoringRule`,
  `crps_eq_tsum_plateau_add_triangle`.

## Formalization Notes

* In Section 3, line 389, the final term of the CRPS wavelet expansion prints $T(2^m y - l)$ in
  place of $T^1(2^m y - l)$ (`crps_eq_tsum_plateau_add_triangle`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2407_00650

/-!
### Section 3 (Lines 382–391) & Appendix C.3 (Lines 1121–1142): CRPS Haar Wavelet Series
-/

section CRPSWaveletSeries

/-- Exact identification of `Statistics.crps` with the kernel scoring rule of `crpsKernel` on
$\mathcal{P}_1(\mathbb{R})$. -/
theorem crps_eq_kernelScoringRule_crpsKernel
    {F : Measure ℝ} (hF : F ∈ probMomentClass 1 ℝ) (y : ℝ) :
    Statistics.crps F y = kernelScoringRule crpsKernel F y := by
  rw [crps_eq_expectation_abs_sub hF y, kernelScoringRule_crpsKernel_eq hF y]

/-- The Haar scaling function $H^0(x) = \mathbf{1}_{[0, 1)}(x)$. -/
noncomputable def haarScaling (x : ℝ) : ℝ := (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ 1) x

/-- Unfolding lemma for `haarScaling`. -/
theorem haarScaling_def (x : ℝ) :
    haarScaling x = (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ 1) x := by rfl

/-- The Haar mother wavelet $H^1(x) = \mathbf{1}_{[0, 1/2)}(x) - \mathbf{1}_{[1/2, 1)}(x)$. -/
noncomputable def haarMother (x : ℝ) : ℝ :=
  (Set.Ico (0 : ℝ) (1 / 2)).indicator (fun _ ↦ 1) x -
    (Set.Ico (1 / 2 : ℝ) 1).indicator (fun _ ↦ 1) x

/-- Unfolding lemma for `haarMother`. -/
theorem haarMother_def (x : ℝ) :
    haarMother x = (Set.Ico (0 : ℝ) (1 / 2)).indicator (fun _ ↦ 1) x -
      (Set.Ico (1 / 2 : ℝ) 1).indicator (fun _ ↦ 1) x := by rfl

/-- Shifted Haar scaling function $H^0_l(x) = H^0(x - l)$ for $l \in \mathbb{Z}$. -/
noncomputable def haarScalingShift (l : ℤ) (x : ℝ) : ℝ := haarScaling (x - l)

/-- Unfolding lemma for `haarScalingShift`. -/
theorem haarScalingShift_def (l : ℤ) (x : ℝ) :
    haarScalingShift l x = haarScaling (x - l) := by rfl

/-- Scaled and shifted Haar wavelet $H^1_{l,m}(x) = 2^{m/2} H^1(2^m x - l)$ for $l \in \mathbb{Z}$
and $m \in \mathbb{N}$. -/
noncomputable def haarWavelet (l : ℤ) (m : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ ((m : ℝ) / 2) * haarMother ((2 : ℝ) ^ m * x - l)

/-- Unfolding lemma for `haarWavelet`. -/
theorem haarWavelet_def (l : ℤ) (m : ℕ) (x : ℝ) :
    haarWavelet l m x = (2 : ℝ) ^ ((m : ℝ) / 2) * haarMother ((2 : ℝ) ^ m * x - l) := by rfl

/-- The plateau primitive transformation $T^0(x) = x\mathbf{1}_{[0, 1)}(x) +
\mathbf{1}_{[1, +\infty)}(x)$ of $H^0$. -/
noncomputable def crpsPlateau (x : ℝ) : ℝ :=
  (Set.Ico (0 : ℝ) 1).indicator id x + (Set.Ici (1 : ℝ)).indicator (fun _ ↦ 1) x

/-- Unfolding lemma for `crpsPlateau`. -/
theorem crpsPlateau_def (x : ℝ) :
    crpsPlateau x =
      (Set.Ico (0 : ℝ) 1).indicator id x + (Set.Ici (1 : ℝ)).indicator (fun _ ↦ 1) x := by rfl

/-- The triangle primitive transformation $T^1(x) = (1/2 - |x - 1/2|)\mathbf{1}_{[0, 1]}(x)$ of
$H^1$. -/
noncomputable def crpsTriangle (x : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator (fun u ↦ 1 / 2 - |u - 1 / 2|) x

/-- Unfolding lemma for `crpsTriangle`. -/
theorem crpsTriangle_def (x : ℝ) :
    crpsTriangle x = (Set.Icc (0 : ℝ) 1).indicator (fun u ↦ 1 / 2 - |u - 1 / 2|) x := by rfl

/-- Shifted plateau transformation $T^0_l(x) = T^0(x - l)$ for $l \in \mathbb{Z}$. -/
noncomputable def crpsPlateauShift (l : ℤ) (x : ℝ) : ℝ := crpsPlateau (x - l)

/-- Unfolding lemma for `crpsPlateauShift`. -/
theorem crpsPlateauShift_def (l : ℤ) (x : ℝ) :
    crpsPlateauShift l x = crpsPlateau (x - l) := by rfl

/-- Scaled and shifted triangle transformation $T^1_{l,m}(x) = 2^{-m/2} T^1(2^m x - l)$ for
$l \in \mathbb{Z}$ and $m \in \mathbb{N}$. -/
noncomputable def crpsTriangleWavelet (l : ℤ) (m : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(m : ℝ) / 2) * crpsTriangle ((2 : ℝ) ^ m * x - l)

/-- Unfolding lemma for `crpsTriangleWavelet`. -/
theorem crpsTriangleWavelet_def (l : ℤ) (m : ℕ) (x : ℝ) :
    crpsTriangleWavelet l m x =
      (2 : ℝ) ^ (-(m : ℝ) / 2) * crpsTriangle ((2 : ℝ) ^ m * x - l) := by rfl

/-- Closed-form clamping expression for `crpsPlateau`:
$T^0(x) = 1 - \max(0, 1 - \max(0, x))$. -/
theorem crpsPlateau_eq_one_sub_max (x : ℝ) :
    crpsPlateau x = 1 - max 0 (1 - max 0 x) := by
  rw [crpsPlateau_def]
  by_cases hx0 : x < 0
  · have h1 : x ∉ Set.Ico (0 : ℝ) 1 := fun h ↦ not_le_of_gt hx0 h.1
    have h2 : x ∉ Set.Ici (1 : ℝ) := fun h ↦ by linarith [Set.mem_Ici.mp h]
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, max_eq_left hx0.le, sub_zero,
      max_eq_right zero_le_one]; ring
  · push Not at hx0
    by_cases hx1 : x < 1
    · have h1 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have h2 : x ∉ Set.Ici (1 : ℝ) := fun h ↦ not_le_of_gt hx1 (Set.mem_Ici.mp h)
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, id_eq, max_eq_right hx0,
        max_eq_right (by linarith)]; ring
    · push Not at hx1
      have h1 : x ∉ Set.Ico (0 : ℝ) 1 := fun h ↦ not_lt_of_ge hx1 h.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem (hx1 : x ∈ Set.Ici (1 : ℝ)),
        max_eq_right hx0, max_eq_left (by linarith)]; ring

/-- Continuity of `crpsPlateau`. -/
theorem continuous_crpsPlateau : Continuous crpsPlateau := by
  rw [funext crpsPlateau_eq_one_sub_max]; fun_prop

/-- Measurability of `crpsPlateauShift l`. -/
theorem measurable_crpsPlateauShift (l : ℤ) : Measurable (crpsPlateauShift l) := by
  rw [funext (crpsPlateauShift_def l)]
  exact (continuous_crpsPlateau.comp (continuous_id.sub continuous_const)).measurable

/-- Closed-form clamping expression for `crpsTriangle`:
$T^1(x) = \max(0, 1 - \max(1 / 2, x)) - \max(0, 1 / 2 - \max(0, x))$. -/
theorem crpsTriangle_eq_max_sub_max (x : ℝ) :
    crpsTriangle x = max 0 (1 - max (1 / 2) x) - max 0 (1 / 2 - max 0 x) := by
  rw [crpsTriangle_def]
  by_cases hx0 : x < 0
  · have h : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ not_le_of_gt hx0 h.1
    rw [Set.indicator_of_notMem h, max_eq_left hx0.le, max_eq_left (by linarith : x ≤ 1 / 2)]
    norm_num
  · push Not at hx0
    by_cases hx1 : x ≤ 1
    · rw [Set.indicator_of_mem (⟨hx0, hx1⟩ : x ∈ Set.Icc (0 : ℝ) 1), max_eq_right hx0]
      by_cases hxh : x ≤ 1 / 2
      · rw [abs_of_nonpos (by linarith), max_eq_left hxh, max_eq_right (by linarith),
          max_eq_right (by linarith)]; ring
      · push Not at hxh
        rw [abs_of_pos (by linarith), max_eq_right hxh.le, max_eq_right (by linarith),
          max_eq_left (by linarith)]; ring
    · push Not at hx1
      have h : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.2 hx1
      rw [Set.indicator_of_notMem h, max_eq_right hx0,
        max_eq_right (by linarith : (1 / 2 : ℝ) ≤ x), max_eq_left (by linarith),
        max_eq_left (by linarith)]; ring

/-- Continuity of `crpsTriangle`. -/
theorem continuous_crpsTriangle : Continuous crpsTriangle := by
  rw [funext crpsTriangle_eq_max_sub_max]; fun_prop

/-- Measurability of `crpsTriangleWavelet l m`. -/
theorem measurable_crpsTriangleWavelet (l : ℤ) (m : ℕ) :
    Measurable (crpsTriangleWavelet l m) := by
  rw [funext (crpsTriangleWavelet_def l m)]
  have hlin : Continuous (fun x : ℝ ↦ (2 : ℝ) ^ m * x - (l : ℝ)) := by fun_prop
  exact (continuous_const.mul (continuous_crpsTriangle.comp hlin)).measurable

private theorem integrable_indicator_Ico_const (a b c : ℝ) :
    Integrable ((Set.Ico a b).indicator (fun _ ↦ c)) :=
  (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const (hs := measure_Ico_lt_top.ne))

private theorem indicator_Iic_mul_indicator_Ico_eq (a b y : ℝ) :
    (fun z : ℝ ↦ (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y *
      (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) z) =
      (Set.Ico (max a y) b).indicator (fun _ ↦ (1 : ℝ)) := by
  ext z
  by_cases hyz : y ≤ z <;> by_cases hza : a ≤ z <;> by_cases hzb : z < b <;>
    simp [Set.mem_Ico, hyz, hza, hzb]

private theorem integrable_indicator_Iic_mul_indicator_Ico (a b y : ℝ) :
    Integrable (fun z : ℝ ↦ (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y *
      (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) z) := by
  rw [indicator_Iic_mul_indicator_Ico_eq]
  exact integrable_indicator_Ico_const (max a y) b 1

private theorem integral_indicator_Iic_mul_indicator_Ico (a b y : ℝ) :
    ∫ z, (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y *
      (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) z = max 0 (b - max a y) := by
  rw [indicator_Iic_mul_indicator_Ico_eq, integral_indicator_const _ measurableSet_Ico,
    smul_eq_mul, mul_one, Measure.real, Real.volume_Ico]
  rcases le_total 0 (b - max a y) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]

/-- Pointwise rewrite of `haarScalingShift l` as the indicator of $[l, l + 1)$. -/
theorem haarScalingShift_eq_indicator_Ico (l : ℤ) (z : ℝ) :
    haarScalingShift l z = (Set.Ico (l : ℝ) ((l : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) z := by
  rw [haarScalingShift_def, haarScaling_def]
  by_cases hz : z ∈ Set.Ico (l : ℝ) ((l : ℝ) + 1)
  · rw [Set.indicator_of_mem hz,
      Set.indicator_of_mem (⟨by linarith [hz.1], by linarith [hz.2]⟩ : z - l ∈ Set.Ico 0 1)]
  · rw [Set.indicator_of_notMem hz,
      Set.indicator_of_notMem (fun h : z - l ∈ Set.Ico 0 1 ↦
        hz ⟨by linarith [h.1], by linarith [h.2]⟩)]

/-- Integral of $\mathbf{1}_{y \le z} H^0_l(z)$ over $z \in \mathbb{R}$ equals $1 - T^0_l(y)$. -/
theorem integral_indicator_Iic_mul_haarScalingShift (l : ℤ) (y : ℝ) :
    ∫ z, (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y * haarScalingShift l z =
      1 - crpsPlateauShift l y := by
  simp_rw [haarScalingShift_eq_indicator_Ico]
  rw [integral_indicator_Iic_mul_indicator_Ico, crpsPlateauShift_def, crpsPlateau_eq_one_sub_max]
  have hmax : (l : ℝ) + 1 - max (l : ℝ) y = 1 - max 0 (y - (l : ℝ)) := by
    rcases le_total (l : ℝ) y with hly | hyl
    · rw [max_eq_right hly, max_eq_right (sub_nonneg.mpr hly)]; ring
    · rw [max_eq_left hyl, max_eq_left (sub_nonpos.mpr hyl)]; ring
  rw [hmax]; ring

/-- **Primitive Difference Identity for Shifted Haar Scaling Functions**:
$\int_{\mathbb{R}} (\mathbf{1}_{x \le z} - \mathbf{1}_{y \le z}) H^0_l(z)\,\mathrm{d}z =
T^0_l(y) - T^0_l(x)$. -/
theorem integral_indicator_sub_mul_haarScalingShift (l : ℤ) (x y : ℝ) :
    ∫ z, ((Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) x -
      (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y) * haarScalingShift l z =
      crpsPlateauShift l y - crpsPlateauShift l x := by
  have hint : ∀ u : ℝ, Integrable (fun z : ℝ ↦ (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) u *
      haarScalingShift l z) := fun u ↦ by
    simp_rw [haarScalingShift_eq_indicator_Ico]
    exact integrable_indicator_Iic_mul_indicator_Ico (l : ℝ) ((l : ℝ) + 1) u
  simp_rw [sub_mul]
  rw [integral_sub (hint x) (hint y), integral_indicator_Iic_mul_haarScalingShift,
    integral_indicator_Iic_mul_haarScalingShift]; ring

/-- Pointwise rewrite of `haarWavelet l m` in terms of indicators of the left and right dyadic
half-intervals $[\frac{l}{2^m}, \frac{l + 1/2}{2^m})$ and
$[\frac{l + 1/2}{2^m}, \frac{l + 1}{2^m})$. -/
theorem haarWavelet_eq_sub_indicator_Ico (l : ℤ) (m : ℕ) (z : ℝ) :
    haarWavelet l m z = (2 : ℝ) ^ ((m : ℝ) / 2) *
      ((Set.Ico ((l : ℝ) / (2 : ℝ) ^ m) (((l : ℝ) + 1 / 2) / (2 : ℝ) ^ m)).indicator
          (fun _ ↦ (1 : ℝ)) z -
        (Set.Ico (((l : ℝ) + 1 / 2) / (2 : ℝ) ^ m) (((l : ℝ) + 1) / (2 : ℝ) ^ m)).indicator
          (fun _ ↦ (1 : ℝ)) z) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hind (u v : ℝ) : (Set.Ico u v).indicator (fun _ ↦ (1 : ℝ)) ((2 : ℝ) ^ m * z - l) =
      (Set.Ico (((l : ℝ) + u) / (2 : ℝ) ^ m) (((l : ℝ) + v) / (2 : ℝ) ^ m)).indicator
        (fun _ ↦ (1 : ℝ)) z := by
    have hiff : (2 : ℝ) ^ m * z - l ∈ Set.Ico u v ↔
        z ∈ Set.Ico (((l : ℝ) + u) / (2 : ℝ) ^ m) (((l : ℝ) + v) / (2 : ℝ) ^ m) := by
      simp only [Set.mem_Ico, div_le_iff₀ hpow, lt_div_iff₀ hpow]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hz : z ∈ Set.Ico (((l : ℝ) + u) / (2 : ℝ) ^ m) (((l : ℝ) + v) / (2 : ℝ) ^ m)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hiff.mpr hz)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hiff.mp hz)]
  rw [haarWavelet_def, haarMother_def, hind 0 (1 / 2), hind (1 / 2) 1, add_zero]

private theorem mul_haarWavelet_eq (f : ℝ → ℝ) (l : ℤ) (m : ℕ) :
    (fun z : ℝ ↦ f z * haarWavelet l m z) = fun z : ℝ ↦ (2 : ℝ) ^ ((m : ℝ) / 2) *
      (f z * (Set.Ico ((l : ℝ) / (2 : ℝ) ^ m)
          (((l : ℝ) + 1 / 2) / (2 : ℝ) ^ m)).indicator (fun _ ↦ (1 : ℝ)) z -
        f z * (Set.Ico (((l : ℝ) + 1 / 2) / (2 : ℝ) ^ m)
          (((l : ℝ) + 1) / (2 : ℝ) ^ m)).indicator (fun _ ↦ (1 : ℝ)) z) := by
  ext z; rw [haarWavelet_eq_sub_indicator_Ico]; ring

private theorem max_dyadic_sub_eq_neg_crpsTriangleWavelet (l : ℤ) (m : ℕ) (y : ℝ) :
    (2 : ℝ) ^ ((m : ℝ) / 2) *
      (max 0 ((((l : ℝ) + 1 / 2) / (2 : ℝ) ^ m) - max ((l : ℝ) / (2 : ℝ) ^ m) y) -
        max 0 ((((l : ℝ) + 1) / (2 : ℝ) ^ m) - max (((l : ℝ) + 1 / 2) / (2 : ℝ) ^ m) y)) =
      -crpsTriangleWavelet l m y := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hscale (u v : ℝ) :
      max 0 (((l : ℝ) + v) / (2 : ℝ) ^ m - max (((l : ℝ) + u) / (2 : ℝ) ^ m) y) =
        ((2 : ℝ) ^ m)⁻¹ * max 0 (v - max u ((2 : ℝ) ^ m * y - (l : ℝ))) := by
    have hsub : ((l : ℝ) + v) / (2 : ℝ) ^ m - max (((l : ℝ) + u) / (2 : ℝ) ^ m) y =
        ((2 : ℝ) ^ m)⁻¹ * (v - max u ((2 : ℝ) ^ m * y - (l : ℝ))) := by
      rcases le_total (((l : ℝ) + u) / (2 : ℝ) ^ m) y with hle | hge
      · have h0 : u ≤ (2 : ℝ) ^ m * y - (l : ℝ) := by
          have := (div_le_iff₀ hpow).mp hle; linarith
        rw [max_eq_right hle, max_eq_right h0]; field_simp; ring
      · have h0 : (2 : ℝ) ^ m * y - (l : ℝ) ≤ u := by
          have := (le_div_iff₀ hpow).mp hge; linarith
        rw [max_eq_left hge, max_eq_left h0]; field_simp; ring
    rw [hsub, mul_max_of_nonneg _ _ (inv_nonneg.mpr hpow.le), mul_zero]
  have hrpow : (2 : ℝ) ^ ((m : ℝ) / 2) * ((2 : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_natCast 2 m, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]
    congr 1; ring
  have h1 := hscale 0 (1 / 2)
  rw [add_zero] at h1
  rw [h1, hscale (1 / 2) 1, crpsTriangleWavelet_def, crpsTriangle_eq_max_sub_max, ← mul_sub,
    ← mul_assoc, hrpow]
  ring

/-- Integral of $\mathbf{1}_{y \le z} H^1_{l,m}(z)$ over $z \in \mathbb{R}$ equals
$-T^1_{l,m}(y)$. -/
theorem integral_indicator_Iic_mul_haarWavelet (l : ℤ) (m : ℕ) (y : ℝ) :
    ∫ z, (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y * haarWavelet l m z =
      -crpsTriangleWavelet l m y := by
  rw [mul_haarWavelet_eq (fun z ↦ (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y) l m,
    integral_const_mul, integral_sub (integrable_indicator_Iic_mul_indicator_Ico _ _ y)
      (integrable_indicator_Iic_mul_indicator_Ico _ _ y),
    integral_indicator_Iic_mul_indicator_Ico, integral_indicator_Iic_mul_indicator_Ico]
  exact max_dyadic_sub_eq_neg_crpsTriangleWavelet l m y

/-- **Primitive Difference Identity for Haar Wavelets**:
$\int_{\mathbb{R}} (\mathbf{1}_{x \le z} - \mathbf{1}_{y \le z}) H^1_{l,m}(z)\,\mathrm{d}z =
T^1_{l,m}(y) - T^1_{l,m}(x)$. -/
theorem integral_indicator_sub_mul_haarWavelet (l : ℤ) (m : ℕ) (x y : ℝ) :
    ∫ z, ((Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) x -
      (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y) * haarWavelet l m z =
      crpsTriangleWavelet l m y - crpsTriangleWavelet l m x := by
  have hint (w : ℝ) : Integrable (fun z : ℝ ↦
      (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) w * haarWavelet l m z) := by
    rw [mul_haarWavelet_eq (fun z ↦ (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) w) l m]
    exact ((integrable_indicator_Iic_mul_indicator_Ico _ _ w).sub
      (integrable_indicator_Iic_mul_indicator_Ico _ _ w)).const_mul _
  simp_rw [sub_mul]
  rw [integral_sub (hint x) (hint y), integral_indicator_Iic_mul_haarWavelet,
    integral_indicator_Iic_mul_haarWavelet]; ring

private theorem integrable_cdf_mul_indicator_Ico (F : Measure ℝ) (a b : ℝ) :
    Integrable (fun z : ℝ ↦ cdf F z * (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) z) := by
  have hmeas : Measurable (fun z : ℝ ↦ cdf F z * (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) z) :=
    (monotone_cdf F).measurable.mul (measurable_const.indicator measurableSet_Ico)
  refine (integrable_indicator_Ico_const a b 1).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  by_cases hz : z ∈ Set.Ico a b
  · rw [Set.indicator_of_mem hz, mul_one, abs_of_nonneg (cdf_nonneg F z)]; exact cdf_le_one F z
  · simp [Set.indicator_of_notMem hz]

private theorem integral_cdf_mul_indicator_Ico (F : Measure ℝ) [IsProbabilityMeasure F]
    (a b : ℝ) :
    ∫ z, cdf F z * (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) z =
      ∫ x, max 0 (b - max a x) ∂F := by
  have hInt_prod : Integrable (fun p : ℝ × ℝ ↦
      (Set.Iic p.2).indicator (fun _ ↦ (1 : ℝ)) p.1 *
        (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) p.2) (F.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦
        (1 : ℝ) * (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) p.2) (F.prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod (integrable_indicator_Ico_const a b 1)
    have hmeas1 : Measurable (fun p : ℝ × ℝ ↦
        {q : ℝ × ℝ | q.1 ≤ q.2}.indicator (fun _ ↦ (1 : ℝ)) p) :=
      measurable_const.indicator (isClosed_le continuous_fst continuous_snd).measurableSet
    have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
        (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) p.2) :=
      (measurable_const.indicator measurableSet_Ico).comp measurable_snd
    have hmeas : Measurable (fun p : ℝ × ℝ ↦
        (Set.Iic p.2).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) p.2) := by
      convert hmeas1.mul hmeas2 using 1
      ext ⟨x, z⟩; by_cases h : x ≤ z <;> simp [h]
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with ⟨x, z⟩
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |(Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
      by_cases h : x ∈ Set.Iic z <;> simp [h]
    have h3 : |(Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) z| =
        (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) z := by
      by_cases h : z ∈ Set.Ico a b <;> simp [h]
    rw [h3]; exact mul_le_mul_of_nonneg_right h1 (h3 ▸ abs_nonneg _)
  have hcdf_eq (z : ℝ) : cdf F z = ∫ x, (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) x ∂F := by
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]
  calc
    ∫ z, cdf F z * (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) z =
      ∫ z, (∫ x, (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) x *
        (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) z ∂F) := by
      congr 1 with z; rw [integral_mul_const, ← hcdf_eq z]
    _ = ∫ x, (∫ z, (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) x *
        (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) z) ∂F := by
      rw [← integral_prod_symm _ hInt_prod, integral_prod _ hInt_prod]
    _ = ∫ x, max 0 (b - max a x) ∂F := by
      congr 1 with x; exact integral_indicator_Iic_mul_indicator_Ico a b x

/-- For any probability measure $F$ on $\mathbb{R}$, $T^0_l$ is $F$-integrable and
$\int_{\mathbb{R}} (\mathrm{cdf}(F, z) - \mathbf{1}_{y \le z}) H^0_l(z)\,\mathrm{d}z =
T^0_l(y) - \int T^0_l(x)\,F(\mathrm{d}x)$. -/
theorem integral_cdf_sub_indicator_mul_haarScalingShift
    (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℤ) (y : ℝ) :
    ∫ z, (cdf F z - (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y) * haarScalingShift l z =
      crpsPlateauShift l y - ∫ x, crpsPlateauShift l x ∂F := by
  have hInt_plat : Integrable (crpsPlateauShift l) F := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_crpsPlateauShift l).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, crpsPlateauShift_def, crpsPlateau_eq_one_sub_max]
    have h0 : 0 ≤ max 0 (1 - max 0 (x - l)) := le_max_left 0 _
    have h1 : max 0 (1 - max 0 (x - l)) ≤ 1 :=
      max_le zero_le_one (sub_le_self 1 (le_max_left 0 _))
    rw [abs_of_nonneg (by linarith)]; linarith
  have hInt_cdf : Integrable (fun z : ℝ ↦ cdf F z * haarScalingShift l z) := by
    simp_rw [haarScalingShift_eq_indicator_Ico]
    exact integrable_cdf_mul_indicator_Ico F (l : ℝ) ((l : ℝ) + 1)
  have hInt_ind : Integrable (fun z : ℝ ↦
      (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y * haarScalingShift l z) := by
    simp_rw [haarScalingShift_eq_indicator_Ico]
    exact integrable_indicator_Iic_mul_indicator_Ico (l : ℝ) ((l : ℝ) + 1) y
  simp_rw [sub_mul]
  rw [integral_sub hInt_cdf hInt_ind, integral_indicator_Iic_mul_haarScalingShift]
  have hcdf_int : ∫ z, cdf F z * haarScalingShift l z = 1 - ∫ x, crpsPlateauShift l x ∂F := by
    simp_rw [haarScalingShift_eq_indicator_Ico]
    rw [integral_cdf_mul_indicator_Ico]
    have hrew : (fun x : ℝ ↦ max 0 ((l : ℝ) + 1 - max (l : ℝ) x)) =
        fun x : ℝ ↦ 1 - crpsPlateauShift l x := by
      ext x; rw [crpsPlateauShift_def, crpsPlateau_eq_one_sub_max]
      rcases le_total (l : ℝ) x with hlx | hxl
      · rw [max_eq_right hlx, max_eq_right (sub_nonneg.mpr hlx)]
        have h1 : (l : ℝ) + 1 - x = 1 - (x - (l : ℝ)) := by ring
        rw [h1]; ring
      · rw [max_eq_left hxl, max_eq_left (sub_nonpos.mpr hxl), add_sub_cancel_left]
        norm_num
    rw [hrew, integral_sub (integrable_const 1) hInt_plat,
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hcdf_int]; ring

/-- Squared Haar-scaling projection identity:
$\left(\int_{\mathbb{R}} (\mathrm{cdf}(F, z) - \mathbf{1}_{y \le z}) H^0_l(z)\,\mathrm{d}z\right)^2
= \mathrm{SE}(T^0_l(F), T^0_l(y)) = (\int T^0(x - l)\,F(\mathrm{d}x) - T^0(y - l))^2$. -/
theorem sq_integral_cdf_sub_indicator_mul_haarScalingShift_eq_transformScoringRule
    (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℤ) (y : ℝ) :
    (∫ z, (cdf F z - (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y) * haarScalingShift l z) ^ 2 =
      transformScoringRule univariateSE (crpsPlateauShift l) F y ∧
    transformScoringRule univariateSE (crpsPlateauShift l) F y =
      ((∫ x, crpsPlateau (x - l) ∂F) - crpsPlateau (y - l)) ^ 2 := by
  have hmap : ∫ u, u ∂(F.map (crpsPlateauShift l)) = ∫ x, crpsPlateauShift l x ∂F :=
    integral_map (measurable_crpsPlateauShift l).aemeasurable
      (aestronglyMeasurable_id : AEStronglyMeasurable (fun u : ℝ ↦ u) _)
  refine ⟨?_, ?_⟩
  · rw [integral_cdf_sub_indicator_mul_haarScalingShift, transformScoringRule_apply,
      univariateSE_apply, mean1D_def, hmap]; ring
  · rw [transformScoringRule_apply, univariateSE_apply, mean1D_def, hmap]
    simp_rw [crpsPlateauShift_def]

/-- For any probability measure $F$ on $\mathbb{R}$, $T^1_{l,m}$ is $F$-integrable and
$\int_{\mathbb{R}} (\mathrm{cdf}(F, z) - \mathbf{1}_{y \le z}) H^1_{l,m}(z)\,\mathrm{d}z =
T^1_{l,m}(y) - \int T^1_{l,m}(x)\,F(\mathrm{d}x)$. -/
theorem integral_cdf_sub_indicator_mul_haarWavelet
    (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℤ) (m : ℕ) (y : ℝ) :
    ∫ z, (cdf F z - (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y) * haarWavelet l m z =
      crpsTriangleWavelet l m y - ∫ x, crpsTriangleWavelet l m x ∂F := by
  have hInt_cdf : Integrable (fun z : ℝ ↦ cdf F z * haarWavelet l m z) := by
    rw [mul_haarWavelet_eq (cdf F) l m]
    exact ((integrable_cdf_mul_indicator_Ico F _ _).sub
      (integrable_cdf_mul_indicator_Ico F _ _)).const_mul _
  have hInt_ind : Integrable (fun z : ℝ ↦
      (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y * haarWavelet l m z) := by
    rw [mul_haarWavelet_eq (fun z ↦ (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y) l m]
    exact ((integrable_indicator_Iic_mul_indicator_Ico _ _ y).sub
      (integrable_indicator_Iic_mul_indicator_Ico _ _ y)).const_mul _
  simp_rw [sub_mul]
  rw [integral_sub hInt_cdf hInt_ind, integral_indicator_Iic_mul_haarWavelet]
  have hcdf_int : ∫ z, cdf F z * haarWavelet l m z = -∫ x, crpsTriangleWavelet l m x ∂F := by
    have hInt_max (u v : ℝ) : Integrable (fun x : ℝ ↦ max 0 (v - max u x)) F := by
      have hcont : Continuous (fun x : ℝ ↦ max 0 (v - max u x)) := by fun_prop
      refine (integrable_const (max 0 (v - u))).mono' hcont.measurable.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le_max_left 0 (sub_le_sub_left (le_max_left u x) v)
    rw [mul_haarWavelet_eq (cdf F) l m, integral_const_mul,
      integral_sub (integrable_cdf_mul_indicator_Ico F _ _)
        (integrable_cdf_mul_indicator_Ico F _ _),
      integral_cdf_mul_indicator_Ico, integral_cdf_mul_indicator_Ico,
      ← integral_sub (hInt_max _ _) (hInt_max _ _), ← integral_const_mul, ← integral_neg]
    congr 1 with x
    exact max_dyadic_sub_eq_neg_crpsTriangleWavelet l m x
  rw [hcdf_int]; ring

/-- Squared Haar-wavelet projection identity:
$\left(\int_{\mathbb{R}} (\mathrm{cdf}(F, z) - \mathbf{1}_{y \le z})
H^1_{l,m}(z)\,\mathrm{d}z\right)^2 = \mathrm{SE}(T^1_{l,m}(F), T^1_{l,m}(y)) =
2^{-m} (\int T^1(2^m x - l)\,F(\mathrm{d}x) - T^1(2^m y - l))^2$. -/
theorem sq_integral_cdf_sub_indicator_mul_haarWavelet_eq_transformScoringRule
    (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℤ) (m : ℕ) (y : ℝ) :
    (∫ z, (cdf F z - (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y) * haarWavelet l m z) ^ 2 =
      transformScoringRule univariateSE (crpsTriangleWavelet l m) F y ∧
    transformScoringRule univariateSE (crpsTriangleWavelet l m) F y =
      (2 : ℝ) ^ (-(m : ℤ)) *
        ((∫ x, crpsTriangle ((2 : ℝ) ^ m * x - l) ∂F) -
          crpsTriangle ((2 : ℝ) ^ m * y - l)) ^ 2 := by
  have hmap : ∫ u, u ∂(F.map (crpsTriangleWavelet l m)) = ∫ x, crpsTriangleWavelet l m x ∂F :=
    integral_map (measurable_crpsTriangleWavelet l m).aemeasurable
      (aestronglyMeasurable_id : AEStronglyMeasurable (fun u : ℝ ↦ u) _)
  refine ⟨?_, ?_⟩
  · rw [integral_cdf_sub_indicator_mul_haarWavelet, transformScoringRule_apply,
      univariateSE_apply, mean1D_def, hmap]; ring
  · have hsq : ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_intCast]
      congr 1; push_cast; ring
    rw [transformScoringRule_apply, univariateSE_apply, mean1D_def, hmap]
    simp_rw [crpsTriangleWavelet_def]
    rw [integral_const_mul, ← mul_sub, mul_pow, hsq]

/-! #### Dyadic Haar Parseval Identity on Unit Intervals and Full CRPS Wavelet Series -/

private noncomputable def crpsDiff (F : Measure ℝ) (y z : ℝ) : ℝ :=
  cdf F z - (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y

private theorem measurable_crpsDiff (F : Measure ℝ) (y : ℝ) :
    Measurable (crpsDiff F y) := by
  have heq : (fun z : ℝ ↦ (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y) =
      (Set.Ici y).indicator (fun _ ↦ (1 : ℝ)) := by
    ext z; by_cases hyz : y ≤ z <;> simp [hyz]
  exact (monotone_cdf F).measurable.sub (heq ▸ measurable_const.indicator measurableSet_Ici)

private theorem abs_crpsDiff_le_one (F : Measure ℝ) (y z : ℝ) :
    |crpsDiff F y z| ≤ 1 := by
  dsimp [crpsDiff]
  have h0 : 0 ≤ cdf F z := cdf_nonneg F z
  have h1 : cdf F z ≤ 1 := cdf_le_one F z
  by_cases hyz : y ≤ z
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hyz), abs_le]; constructor <;> linarith
  · rw [Set.indicator_of_notMem (Set.notMem_Iic.mpr (lt_of_not_ge hyz)), sub_zero,
      abs_of_nonneg h0]; exact h1

private theorem ae_continuousAt_crpsDiff (F : Measure ℝ) (y : ℝ) :
    ∀ᵐ z : ℝ ∂volume, ContinuousAt (crpsDiff F y) z := by
  have hmono_ind : Monotone (fun z : ℝ ↦ (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y) := by
    intro z₁ z₂ hz; dsimp only
    by_cases hy1 : y ≤ z₁
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hy1),
        Set.indicator_of_mem (Set.mem_Iic.mpr (hy1.trans hz))]
    · rw [Set.indicator_of_notMem (Set.notMem_Iic.mpr (lt_of_not_ge hy1))]
      by_cases hy2 : y ≤ z₂ <;> simp [hy2]
  have hae1 : ∀ᵐ z : ℝ ∂volume, ContinuousAt (cdf F) z :=
    mem_ae_iff.mpr (((monotone_cdf F).countable_not_continuousAt).measure_zero volume)
  have hae2 : ∀ᵐ z : ℝ ∂volume,
      ContinuousAt (fun u : ℝ ↦ (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) y) z :=
    mem_ae_iff.mpr ((hmono_ind.countable_not_continuousAt).measure_zero volume)
  filter_upwards [hae1, hae2] with z hc1 hc2 using hc1.sub hc2

private theorem integrableOn_of_abs_le_one {g : ℝ → ℝ} (hg : Measurable g)
    (hbdd : ∀ u, |g u| ≤ 1) {s : Set ℝ} (hfin : volume s < ∞) :
    IntegrableOn g s volume := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).mono' hg.aestronglyMeasurable ?_
  filter_upwards with u; rw [Real.norm_eq_abs]; exact hbdd u

private noncomputable abbrev dyadicIco (l : ℤ) (N k : ℕ) : Set ℝ :=
  Set.Ico ((l : ℝ) + (k : ℝ) / (2 : ℝ) ^ N) ((l : ℝ) + ((k : ℝ) + 1) / (2 : ℝ) ^ N)

private theorem dyadicIco_subset_unit (l : ℤ) {N k : ℕ} (hk : k < 2 ^ N) :
    dyadicIco l N k ⊆ Set.Ico (l : ℝ) ((l : ℝ) + 1) := by
  intro z hz
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ N := by positivity
  have hk1 : ((k : ℝ) + 1) / (2 : ℝ) ^ N ≤ 1 :=
    (div_le_one hpow).mpr (by exact_mod_cast (hk : k + 1 ≤ 2 ^ N))
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

private theorem dyadicIco_disjoint (l : ℤ) (N : ℕ) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (dyadicIco l N k₁) (dyadicIco l N k₂) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext z
  simp only [dyadicIco, Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false,
    not_and, and_imp]
  intro h11 h12 h21 h22
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [div_le_div_of_nonneg_right
      (by exact_mod_cast (hlt : k₁ + 1 ≤ k₂) : ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ)) hpow.le]
  · linarith [div_le_div_of_nonneg_right
      (by exact_mod_cast (hgt : k₂ + 1 ≤ k₁) : ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ)) hpow.le]

private theorem volume_real_dyadicIco (l : ℤ) (N k : ℕ) :
    volume.real (dyadicIco l N k) = ((2 : ℝ) ^ N)⁻¹ := by
  have hlen : ((l : ℝ) + ((k : ℝ) + 1) / (2 : ℝ) ^ N) -
      ((l : ℝ) + (k : ℝ) / (2 : ℝ) ^ N) = ((2 : ℝ) ^ N)⁻¹ := by field_simp; ring
  rw [dyadicIco, Measure.real, Real.volume_Ico, hlen, ENNReal.toReal_ofReal (by positivity)]

private theorem exists_mem_dyadicIco (l : ℤ) (N : ℕ) {z : ℝ}
    (hz : z ∈ Set.Ico (l : ℝ) ((l : ℝ) + 1)) :
    ∃ k < 2 ^ N, z ∈ dyadicIco l N k := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hnn : 0 ≤ (z - (l : ℝ)) * (2 : ℝ) ^ N := mul_nonneg (sub_nonneg.mpr hz.1) hpow.le
  let k : ℕ := ⌊(z - (l : ℝ)) * (2 : ℝ) ^ N⌋₊
  have hk_lt : k < 2 ^ N := by
    rw [Nat.floor_lt hnn]
    calc
      (z - (l : ℝ)) * (2 : ℝ) ^ N < 1 * (2 : ℝ) ^ N :=
        mul_lt_mul_of_pos_right (by linarith [hz.2]) hpow
      _ = ((2 ^ N : ℕ) : ℝ) := by push_cast; ring
  have h1 := (div_le_iff₀ hpow).mpr (Nat.floor_le hnn)
  have h2 := (lt_div_iff₀ hpow).mpr (Nat.lt_floor_add_one ((z - (l : ℝ)) * (2 : ℝ) ^ N))
  exact ⟨k, hk_lt, by linarith, by linarith⟩

private noncomputable def dyadicStep (g : ℝ → ℝ) (l : ℤ) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ N),
    (dyadicIco l N k).indicator (fun _ ↦ (2 : ℝ) ^ N * ∫ u in dyadicIco l N k, g u) z

private theorem dyadicStep_of_mem {g : ℝ → ℝ} {l : ℤ} {N k : ℕ} (hk : k < 2 ^ N)
    {z : ℝ} (hz : z ∈ dyadicIco l N k) :
    dyadicStep g l N z = (2 : ℝ) ^ N * ∫ u in dyadicIco l N k, g u := by
  rw [dyadicStep, Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hz _
  · intro j _ hjne
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (dyadicIco_disjoint l N hjne.symm) hz) _
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk))

private theorem dyadicStep_sq_eq_sum (g : ℝ → ℝ) (l : ℤ) (N : ℕ) (z : ℝ) :
    (dyadicStep g l N z) ^ 2 = ∑ k ∈ Finset.range (2 ^ N),
      (dyadicIco l N k).indicator (fun _ ↦ ((2 : ℝ) ^ N * ∫ u in dyadicIco l N k, g u) ^ 2) z := by
  by_cases hmem : ∃ k < 2 ^ N, z ∈ dyadicIco l N k
  · rcases hmem with ⟨k₀, hk₀, hzk₀⟩
    rw [dyadicStep_of_mem hk₀ hzk₀, Finset.sum_eq_single k₀]
    · rw [Set.indicator_of_mem hzk₀]
    · intro j _ hjne
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (dyadicIco_disjoint l N hjne.symm) hzk₀) _
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk₀))
  · push Not at hmem
    rw [dyadicStep, Finset.sum_eq_zero (fun k hk ↦
        Set.indicator_of_notMem (hmem k (Finset.mem_range.mp hk)) _),
      Finset.sum_eq_zero (fun k hk ↦
        Set.indicator_of_notMem (hmem k (Finset.mem_range.mp hk)) _), zero_pow two_ne_zero]

private theorem norm_dyadicStep_sq_le_one {g : ℝ → ℝ} (hbdd : ∀ u, |g u| ≤ 1)
    (l : ℤ) (N : ℕ) (z : ℝ) :
    ‖(dyadicStep g l N z) ^ 2‖ ≤ 1 := by
  have habs_step : |dyadicStep g l N z| ≤ 1 := by
    by_cases hmem : ∃ k < 2 ^ N, z ∈ dyadicIco l N k
    · rcases hmem with ⟨k, hk, hzk⟩
      rw [dyadicStep_of_mem hk hzk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
      have h1 : ‖∫ u in dyadicIco l N k, g u‖ ≤ ((2 : ℝ) ^ N)⁻¹ := by
        calc
          ‖∫ u in dyadicIco l N k, g u‖ ≤ ∫ _ in dyadicIco l N k, (1 : ℝ) := by
            refine norm_integral_le_of_norm_le
              (integrableOn_const (hs := measure_Ico_lt_top.ne)) ?_
            filter_upwards with u; rw [Real.norm_eq_abs]; exact hbdd u
          _ = ((2 : ℝ) ^ N)⁻¹ := by
            rw [setIntegral_const, smul_eq_mul, mul_one, volume_real_dyadicIco]
      rw [Real.norm_eq_abs] at h1
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity))
    · push Not at hmem
      rw [dyadicStep, Finset.sum_eq_zero (fun k hk ↦
        Set.indicator_of_notMem (hmem k (Finset.mem_range.mp hk)) _), abs_zero]
      exact zero_le_one
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  nlinarith [abs_nonneg (dyadicStep g l N z)]

private theorem tendsto_dyadicStep_sq_of_continuousAt {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hbdd : ∀ u, |g u| ≤ 1) {l : ℤ} {z : ℝ}
    (hz : z ∈ Set.Ico (l : ℝ) ((l : ℝ) + 1)) (hcont : ContinuousAt g z) :
    Tendsto (fun N : ℕ ↦ (dyadicStep g l N z) ^ 2) atTop (𝓝 ((g z) ^ 2)) := by
  refine Tendsto.pow (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_) 2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  have hpow_lim : Tendsto (fun N : ℕ ↦ ((1 / 2 : ℝ) ^ N)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hpow_lim) δ hδ_pos
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨k, hk, hzk⟩ := exists_mem_dyadicIco l N hz
  have hinv_lt : ((2 : ℝ) ^ N)⁻¹ < δ := by
    have h := hN₀ N hN
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity), one_div, inv_pow] at h
  have hgz_eq : g z = (2 : ℝ) ^ N * ∫ _ in dyadicIco l N k, g z := by
    rw [setIntegral_const, smul_eq_mul, volume_real_dyadicIco, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  rw [Real.dist_eq, dyadicStep_of_mem hk hzk]
  have hdiff : (2 : ℝ) ^ N * (∫ u in dyadicIco l N k, g u) - g z =
      (2 : ℝ) ^ N * ∫ u in dyadicIco l N k, (g u - g z) := by
    rw [integral_sub (integrableOn_of_abs_le_one hg_meas hbdd measure_Ico_lt_top)
      (integrableOn_const (hs := measure_Ico_lt_top.ne)), mul_sub, ← hgz_eq]
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
  have hbound : ‖∫ u in dyadicIco l N k, (g u - g z)‖ ≤ ((2 : ℝ) ^ N)⁻¹ * (ε / 2) := by
    calc
      ‖∫ u in dyadicIco l N k, (g u - g z)‖ ≤ ∫ _ in dyadicIco l N k, (ε / 2) := by
        refine norm_integral_le_of_norm_le (integrableOn_const (hs := measure_Ico_lt_top.ne)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
        have hlen : ((l : ℝ) + ((k : ℝ) + 1) / (2 : ℝ) ^ N) -
            ((l : ℝ) + (k : ℝ) / (2 : ℝ) ^ N) = ((2 : ℝ) ^ N)⁻¹ := by field_simp; ring
        refine (hδ ?_).le
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, hzk.1, hzk.2]
      _ = ((2 : ℝ) ^ N)⁻¹ * (ε / 2) := by
        rw [setIntegral_const, smul_eq_mul, volume_real_dyadicIco]
  rw [Real.norm_eq_abs] at hbound
  calc
    (2 : ℝ) ^ N * |∫ u in dyadicIco l N k, (g u - g z)| ≤
        (2 : ℝ) ^ N * (((2 : ℝ) ^ N)⁻¹ * (ε / 2)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ε / 2 := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ < ε := half_lt_self hε

private theorem setIntegral_dyadicStep_sq (g : ℝ → ℝ) (l : ℤ) (N : ℕ) :
    ∫ z in Set.Ico (l : ℝ) ((l : ℝ) + 1), (dyadicStep g l N z) ^ 2 =
      ∑ k ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * (∫ u in dyadicIco l N k, g u) ^ 2 := by
  have hind_eq : (Set.Ico (l : ℝ) ((l : ℝ) + 1)).indicator
      (fun z ↦ (dyadicStep g l N z) ^ 2) = fun z ↦ (dyadicStep g l N z) ^ 2 := by
    ext z
    by_cases hz : z ∈ Set.Ico (l : ℝ) ((l : ℝ) + 1)
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz, dyadicStep_sq_eq_sum]
      exact (Finset.sum_eq_zero (fun k hk ↦ Set.indicator_of_notMem
        (fun hmem ↦ hz (dyadicIco_subset_unit l (Finset.mem_range.mp hk) hmem)) _)).symm
  rw [← integral_indicator measurableSet_Ico, hind_eq]
  simp_rw [dyadicStep_sq_eq_sum]
  rw [integral_finsetSum _ (fun k _ ↦ integrable_indicator_Ico_const _ _ _)]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, volume_real_dyadicIco]
  have hpow : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [hpow]

private theorem sum_range_two_mul {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.range (2 * M), f k = ∑ j ∈ Finset.range M, (f (2 * j) + f (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private theorem dyadicIco_split (l : ℤ) (m j : ℕ) :
    dyadicIco l m j = dyadicIco l (m + 1) (2 * j) ∪ dyadicIco l (m + 1) (2 * j + 1) := by
  have hpow1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have ha : (l : ℝ) + (j : ℝ) / (2 : ℝ) ^ m =
      (l : ℝ) + ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by
    push_cast; rw [pow_succ]; field_simp
  have hb : (l : ℝ) + ((j : ℝ) + 1) / (2 : ℝ) ^ m =
      (l : ℝ) + (((2 * j + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (m + 1) := by
    push_cast; rw [pow_succ]; field_simp; ring
  have hle1 : (l : ℝ) + ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) ≤
      (l : ℝ) + (((2 * j : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (m + 1) := by
    linarith [div_le_div_of_nonneg_right
      (by linarith : ((2 * j : ℕ) : ℝ) ≤ ((2 * j : ℕ) : ℝ) + 1) hpow1.le]
  have hle2 : (l : ℝ) + (((2 * j : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (m + 1) ≤
      (l : ℝ) + (((2 * j + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (m + 1) := by
    linarith [div_le_div_of_nonneg_right
      (by push_cast; linarith : (((2 * j : ℕ) : ℝ) + 1) ≤ ((2 * j + 1 : ℕ) : ℝ) + 1) hpow1.le]
  have hmid : (l : ℝ) + (((2 * j : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (m + 1) =
      (l : ℝ) + ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by push_cast; ring
  dsimp [dyadicIco]
  rw [ha, hb, ← hmid]
  exact (Set.Ico_union_Ico_eq_Ico hle1 (hmid ▸ hle2)).symm

private theorem sq_integral_haarWavelet_dyadic {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hbdd : ∀ u, |g u| ≤ 1) (l : ℤ) (m j : ℕ) :
    (∫ z, g z * haarWavelet ((2 : ℤ) ^ m * l + (j : ℤ)) m z) ^ 2 =
      (2 : ℝ) ^ m * ((∫ u in dyadicIco l (m + 1) (2 * j), g u) -
        (∫ u in dyadicIco l (m + 1) (2 * j + 1), g u)) ^ 2 := by
  let l' : ℤ := (2 : ℤ) ^ m * l + (j : ℤ)
  have hL : Set.Ico ((l' : ℝ) / (2 : ℝ) ^ m) (((l' : ℝ) + 1 / 2) / (2 : ℝ) ^ m) =
      dyadicIco l (m + 1) (2 * j) := by
    dsimp [dyadicIco, l']; congr 1
    · push_cast; field_simp; ring
    · push_cast; rw [pow_succ]; field_simp; ring
  have hR : Set.Ico (((l' : ℝ) + 1 / 2) / (2 : ℝ) ^ m) (((l' : ℝ) + 1) / (2 : ℝ) ^ m) =
      dyadicIco l (m + 1) (2 * j + 1) := by
    dsimp [dyadicIco, l']; congr 1
    · push_cast; rw [pow_succ]; field_simp; ring
    · push_cast; rw [pow_succ]; field_simp; ring
  have hInt_Ico (k : ℕ) : Integrable ((dyadicIco l (m + 1) k).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_of_abs_le_one hg_meas hbdd measure_Ico_lt_top)
  have hrew : (fun z : ℝ ↦ g z * haarWavelet l' m z) = fun z : ℝ ↦
      (2 : ℝ) ^ ((m : ℝ) / 2) * ((dyadicIco l (m + 1) (2 * j)).indicator g z -
        (dyadicIco l (m + 1) (2 * j + 1)).indicator g z) := by
    ext z
    rw [haarWavelet_eq_sub_indicator_Ico, hL, hR]
    have hmul_ind (k : ℕ) : g z * (dyadicIco l (m + 1) k).indicator (fun _ ↦ (1 : ℝ)) z =
        (dyadicIco l (m + 1) k).indicator g z := by
      by_cases hz : z ∈ dyadicIco l (m + 1) k <;> simp [hz]
    rw [← mul_assoc, mul_comm (g z), mul_assoc, mul_sub, hmul_ind, hmul_ind]
  rw [hrew, integral_const_mul, integral_sub (hInt_Ico _) (hInt_Ico _),
    integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ico, mul_pow]
  congr 1
  rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two]
  have hm : (m : ℝ) / 2 * 2 = (m : ℝ) := by ring
  rw [hm, Real.rpow_natCast]

private theorem dyadic_energy_telescope {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hbdd : ∀ u, |g u| ≤ 1) (l : ℤ) (N : ℕ) :
    ∑ k ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * (∫ u in dyadicIco l N k, g u) ^ 2 =
      (∫ z, g z * haarScalingShift l z) ^ 2 +
        ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (2 ^ m),
          (∫ z, g z * haarWavelet ((2 : ℤ) ^ m * l + (j : ℤ)) m z) ^ 2 := by
  induction N with
  | zero =>
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, one_mul, Finset.range_zero,
      Finset.sum_empty, add_zero]
    have h0 : dyadicIco l 0 0 = Set.Ico (l : ℝ) ((l : ℝ) + 1) := by dsimp [dyadicIco]; norm_num
    rw [h0, ← integral_indicator measurableSet_Ico]
    congr 2 with z; rw [haarScalingShift_eq_indicator_Ico]
    by_cases hz : z ∈ Set.Ico (l : ℝ) ((l : ℝ) + 1) <;> simp [hz]
  | succ m ih =>
    have hpow_nat : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [hpow_nat, sum_range_two_mul, Finset.sum_range_succ, ← add_assoc, ← ih]
    have hpair : ∀ j ∈ Finset.range (2 ^ m),
        (2 : ℝ) ^ (m + 1) * (∫ u in dyadicIco l (m + 1) (2 * j), g u) ^ 2 +
          (2 : ℝ) ^ (m + 1) * (∫ u in dyadicIco l (m + 1) (2 * j + 1), g u) ^ 2 =
        (2 : ℝ) ^ m * (∫ u in dyadicIco l m j, g u) ^ 2 +
          (∫ z, g z * haarWavelet ((2 : ℤ) ^ m * l + (j : ℤ)) m z) ^ 2 := by
      intro j _
      have hg_on (k : ℕ) : IntegrableOn g (dyadicIco l (m + 1) k) volume :=
        integrableOn_of_abs_le_one hg_meas hbdd measure_Ico_lt_top
      have hunion : ∫ u in dyadicIco l m j, g u =
          (∫ u in dyadicIco l (m + 1) (2 * j), g u) +
            ∫ u in dyadicIco l (m + 1) (2 * j + 1), g u := by
        rw [dyadicIco_split l m j, setIntegral_union (dyadicIco_disjoint l (m + 1) (by omega))
          measurableSet_Ico (hg_on _) (hg_on _)]
      rw [hunion, sq_integral_haarWavelet_dyadic hg_meas hbdd l m j, pow_succ]; ring
    rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib]

private theorem hasSum_unit_interval_haar_crpsDiff
    (F : Measure ℝ) (l : ℤ) (y : ℝ) :
    HasSum (fun m : ℕ ↦ ∑ j ∈ Finset.range (2 ^ m),
        (∫ z, crpsDiff F y z * haarWavelet ((2 : ℤ) ^ m * l + (j : ℤ)) m z) ^ 2)
      ((∫ z in Set.Ico (l : ℝ) ((l : ℝ) + 1), (crpsDiff F y z) ^ 2) -
        (∫ z, crpsDiff F y z * haarScalingShift l z) ^ 2) := by
  let g := crpsDiff F y
  have hg_meas : Measurable g := measurable_crpsDiff F y
  have hbdd : ∀ u, |g u| ≤ 1 := abs_crpsDiff_le_one F y
  have hStep_meas (N : ℕ) : AEStronglyMeasurable (fun z ↦ (dyadicStep g l N z) ^ 2)
      (volume.restrict (Set.Ico (l : ℝ) ((l : ℝ) + 1))) :=
    ((Finset.measurable_sum _
      (fun _ _ ↦ measurable_const.indicator measurableSet_Ico)).pow_const 2).aestronglyMeasurable
  have hbound (N : ℕ) : ∀ᵐ z ∂(volume.restrict (Set.Ico (l : ℝ) ((l : ℝ) + 1))),
      ‖(dyadicStep g l N z) ^ 2‖ ≤ 1 :=
    Filter.Eventually.of_forall (norm_dyadicStep_sq_le_one hbdd l N)
  have hae_lim : ∀ᵐ z ∂(volume.restrict (Set.Ico (l : ℝ) ((l : ℝ) + 1))),
      Tendsto (fun N : ℕ ↦ (dyadicStep g l N z) ^ 2) atTop (𝓝 ((g z) ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico,
      ae_restrict_of_ae (ae_continuousAt_crpsDiff F y)] with z hz hcont
    exact tendsto_dyadicStep_sq_of_continuousAt hg_meas hbdd hz hcont
  have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hStep_meas
    (integrableOn_const (hs := measure_Ico_lt_top.ne)) hbound hae_lim
  simp_rw [setIntegral_dyadicStep_sq g l, dyadic_energy_telescope hg_meas hbdd l] at hint_lim
  have hsub := hint_lim.sub_const ((∫ z, g z * haarScalingShift l z) ^ 2)
  simp only [add_sub_cancel_left] at hsub
  exact (hasSum_iff_tendsto_nat_of_nonneg
    (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) _).mpr hsub

private def dyadicShiftEquiv (m : ℕ) : ℤ × Fin (2 ^ m) ≃ ℤ where
  toFun p := (2 : ℤ) ^ m * p.1 + (p.2 : ℤ)
  invFun z :=
    let M : ℤ := (2 : ℤ) ^ m
    (z / M, ⟨(z % M).toNat, by
      have hM : (0 : ℤ) < M := by positivity
      have hnn : 0 ≤ z % M := Int.emod_nonneg z hM.ne'
      have hlt : z % M < ((2 ^ m : ℕ) : ℤ) := by simpa [M] using Int.emod_lt_of_pos z hM
      omega⟩)
  left_inv := by
    rintro ⟨l, ⟨j, hj⟩⟩; dsimp only
    set M : ℤ := (2 : ℤ) ^ m
    have hM : (0 : ℤ) < M := by positivity
    have hj_lt : (j : ℤ) < M := by have : ((2 ^ m : ℕ) : ℤ) = M := by simp [M]
                                   omega
    set z : ℤ := M * l + (j : ℤ)
    have hdiv_mod : M * (z / M) + z % M = M * l + (j : ℤ) := EuclideanDomain.div_add_mod z M
    have hmod_nn : 0 ≤ z % M := Int.emod_nonneg z hM.ne'
    have hmod_lt : z % M < M := Int.emod_lt_of_pos z hM
    have hnot_le : ¬ (z / M ≤ l - 1) := fun hle ↦ by
      have := Int.mul_le_mul_of_nonneg_left hle hM.le; nlinarith
    have hnot_ge : ¬ (l + 1 ≤ z / M) := fun hge ↦ by
      have := Int.mul_le_mul_of_nonneg_left hge hM.le; nlinarith
    have hq : z / M = l := by omega
    have hr : z % M = (j : ℤ) := by rw [hq] at hdiv_mod; omega
    ext; · exact hq
    · dsimp only; rw [hr]; omega
  right_inv z := by
    dsimp only
    have hM : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
    rw [Int.toNat_of_nonneg (Int.emod_nonneg z hM.ne')]
    exact EuclideanDomain.div_add_mod z ((2 : ℤ) ^ m)

/-- **CRPS Haar Wavelet Series Expansion** (for `Statistics.crps`):
For every predictive distribution $F \in \mathcal{P}_1(\mathbb{R})$ and observation
$y \in \mathbb{R}$, both the plateau squared-error series over $l \in \mathbb{Z}$ and the double
triangle-wavelet squared-error series over $(l, m) \in \mathbb{Z} \times \mathbb{N}$ converge
unconditionally, and
$\mathrm{CRPS}(F, y) = \sum_{l \in \mathbb{Z}} \mathrm{SE}(T^0_l(F), T^0_l(y)) +
\sum_{l \in \mathbb{Z}} \sum_{m=0}^\infty \mathrm{SE}(T^1_{l,m}(F), T^1_{l,m}(y)) =
\sum_{l \in \mathbb{Z}} (\mathbb{E}_F[T^0(X - l)] - T^0(y - l))^2 +
\sum_{l \in \mathbb{Z}} \sum_{m=0}^\infty 2^{-m} (\mathbb{E}_F[T^1(2^m X - l)] -
T^1(2^m y - l))^2$. -/
theorem crps_eq_tsum_plateau_add_triangle
    {F : Measure ℝ} (hF : F ∈ probMomentClass 1 ℝ) (y : ℝ) :
    Summable (fun l : ℤ ↦ transformScoringRule univariateSE (crpsPlateauShift l) F y) ∧
    Summable (fun p : ℤ × ℕ ↦
      transformScoringRule univariateSE (crpsTriangleWavelet p.1 p.2) F y) ∧
    (∀ l : ℤ, Summable (fun m : ℕ ↦
      transformScoringRule univariateSE (crpsTriangleWavelet l m) F y)) ∧
    Summable (fun l : ℤ ↦ ∑' m : ℕ,
      transformScoringRule univariateSE (crpsTriangleWavelet l m) F y) ∧
    Statistics.crps F y =
      (∑' l : ℤ, transformScoringRule univariateSE (crpsPlateauShift l) F y) +
      ∑' l : ℤ, ∑' m : ℕ, transformScoringRule univariateSE (crpsTriangleWavelet l m) F y ∧
    Statistics.crps F y =
      (∑' l : ℤ, ((∫ x, crpsPlateau (x - l) ∂F) - crpsPlateau (y - l)) ^ 2) +
      ∑' l : ℤ, ∑' m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) *
        ((∫ x, crpsTriangle ((2 : ℝ) ^ m * x - l) ∂F) -
          crpsTriangle ((2 : ℝ) ^ m * y - l)) ^ 2 := by
  have : IsProbabilityMeasure F := hF.1
  let a : ℤ → ℝ := fun l ↦ transformScoringRule univariateSE (crpsPlateauShift l) F y
  let w : ℤ → ℕ → ℝ := fun l m ↦ transformScoringRule univariateSE (crpsTriangleWavelet l m) F y
  let I_int : ℤ → ℝ := fun l ↦ ∫ z in Set.Ico (l : ℝ) ((l : ℝ) + 1), brierThresholdScore z F y
  have ha_nn (l : ℤ) : 0 ≤ a l := by
    change 0 ≤ transformScoringRule univariateSE (crpsPlateauShift l) F y
    rw [← (sq_integral_cdf_sub_indicator_mul_haarScalingShift_eq_transformScoringRule F l y).1]
    exact sq_nonneg _
  have hw_nn (l : ℤ) (m : ℕ) : 0 ≤ w l m := by
    change 0 ≤ transformScoringRule univariateSE (crpsTriangleWavelet l m) F y
    rw [← (sq_integral_cdf_sub_indicator_mul_haarWavelet_eq_transformScoringRule F l m y).1]
    exact sq_nonneg _
  have hunit (l : ℤ) :
      HasSum (fun m : ℕ ↦ ∑ j ∈ Finset.range (2 ^ m), w ((2 : ℤ) ^ m * l + (j : ℤ)) m)
        (I_int l - a l) := by
    have h := hasSum_unit_interval_haar_crpsDiff F l y
    have hI_eq : (∫ z in Set.Ico (l : ℝ) ((l : ℝ) + 1), (crpsDiff F y z) ^ 2) = I_int l := rfl
    have ha_eq : (∫ z, crpsDiff F y z * haarScalingShift l z) ^ 2 = a l :=
      (sq_integral_cdf_sub_indicator_mul_haarScalingShift_eq_transformScoringRule F l y).1
    rw [hI_eq, ha_eq] at h
    exact h.congr_fun (fun m ↦ Finset.sum_congr rfl (fun j _ ↦
      (sq_integral_cdf_sub_indicator_mul_haarWavelet_eq_transformScoringRule F
        ((2 : ℤ) ^ m * l + (j : ℤ)) m y).1.symm))
  have hdisj_Z : Pairwise (Function.onFun Disjoint fun l : ℤ ↦ Set.Ico (l : ℝ) ((l : ℝ) + 1)) := by
    intro l₁ l₂ hne
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]; ext z
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false,
      not_and, and_imp]
    intro h11 h12 h21 h22
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [show (l₁ : ℝ) + 1 ≤ (l₂ : ℝ) by exact_mod_cast (hlt : l₁ + 1 ≤ l₂)]
    · linarith [show (l₂ : ℝ) + 1 ≤ (l₁ : ℝ) by exact_mod_cast (hgt : l₂ + 1 ≤ l₁)]
  have hunion_Z : (⋃ l : ℤ, Set.Ico (l : ℝ) ((l : ℝ) + 1)) = Set.univ := by
    ext z; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨⌊z⌋, Int.floor_le z, Int.lt_floor_add_one z⟩
  have hI_hasSum : HasSum I_int (Statistics.crps F y) := by
    have hbs_int : IntegrableOn (fun z : ℝ ↦ brierThresholdScore z F y)
        (⋃ l : ℤ, Set.Ico (l : ℝ) ((l : ℝ) + 1)) volume := by
      rw [hunion_Z]; exact (integrable_brierThresholdScore_volume hF.2 y).integrableOn
    have hsum_union := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) hdisj_Z hbs_int
    rwa [hunion_Z, Measure.restrict_univ, ← crps_eq_integral_brierThresholdScore] at hsum_union
  have ha_le_I (l : ℤ) : a l ≤ I_int l := by
    linarith [(hunit l).nonneg (fun m ↦ Finset.sum_nonneg (fun _ _ ↦ hw_nn _ _))]
  have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nn ha_le_I hI_hasSum.summable
  let B : ℤ → ℝ := fun l ↦ I_int l - a l
  have hB_nn (l : ℤ) : 0 ≤ B l := sub_nonneg.mpr (ha_le_I l)
  have hB_sum : Summable B := hI_hasSum.summable.sub ha_sum
  have hlevel_ennreal (m : ℕ) : (∑' l' : ℤ, ENNReal.ofReal (w l' m)) =
      ∑' l : ℤ, ENNReal.ofReal (∑ j ∈ Finset.range (2 ^ m), w ((2 : ℤ) ^ m * l + (j : ℤ)) m) := by
    rw [← (dyadicShiftEquiv m).tsum_eq, tsum_prod']
    refine tsum_congr (fun l ↦ ?_)
    rw [tsum_fintype]; dsimp only [dyadicShiftEquiv]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw_nn _ _), ← Fin.sum_univ_eq_sum_range]
    rfl
  have hprod_ennreal : (∑' p : ℤ × ℕ, ENNReal.ofReal (w p.1 p.2)) =
      ENNReal.ofReal (∑' l : ℤ, B l) := by
    calc
      (∑' p : ℤ × ℕ, ENNReal.ofReal (w p.1 p.2)) =
          ∑' l' : ℤ, ∑' m : ℕ, ENNReal.ofReal (w l' m) :=
        CompleteLattice.summable.tsum_prod' (fun _ ↦ CompleteLattice.summable)
      _ = ∑' m : ℕ, ∑' l' : ℤ, ENNReal.ofReal (w l' m) :=
        CompleteLattice.summable.tsum_comm'
          (fun _ ↦ CompleteLattice.summable) (fun _ ↦ CompleteLattice.summable)
      _ = ∑' m : ℕ, ∑' l : ℤ,
            ENNReal.ofReal (∑ j ∈ Finset.range (2 ^ m), w ((2 : ℤ) ^ m * l + (j : ℤ)) m) :=
        tsum_congr hlevel_ennreal
      _ = ∑' l : ℤ, ∑' m : ℕ,
            ENNReal.ofReal (∑ j ∈ Finset.range (2 ^ m), w ((2 : ℤ) ^ m * l + (j : ℤ)) m) :=
        CompleteLattice.summable.tsum_comm'
          (fun _ ↦ CompleteLattice.summable) (fun _ ↦ CompleteLattice.summable)
      _ = ∑' l : ℤ, ENNReal.ofReal (B l) := tsum_congr (fun l ↦ by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ hw_nn _ _)) (hunit l).summable,
          (hunit l).tsum_eq])
      _ = ENNReal.ofReal (∑' l : ℤ, B l) := (ENNReal.ofReal_tsum_of_nonneg hB_nn hB_sum).symm
  have hw_prod_sum : Summable (fun p : ℤ × ℕ ↦ w p.1 p.2) := by
    refine summable_of_sum_le (c := ∑' l : ℤ, B l) (fun p ↦ hw_nn p.1 p.2) (fun s ↦ ?_)
    have hle_enn : ENNReal.ofReal (∑ p ∈ s, w p.1 p.2) ≤ ENNReal.ofReal (∑' l : ℤ, B l) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hw_nn p.1 p.2), ← hprod_ennreal]
      exact sum_le_tsum s
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hB_nn)).mp hle_enn
  obtain ⟨hw_inner_sum, hw_outer_sum⟩ :=
    (summable_prod_of_nonneg (fun p : ℤ × ℕ ↦ hw_nn p.1 p.2)).mp hw_prod_sum
  have hw_tsum_eq : (∑' l' : ℤ, ∑' m : ℕ, w l' m) = ∑' l : ℤ, B l := by
    have henn : ENNReal.ofReal (∑' l' : ℤ, ∑' m : ℕ, w l' m) =
        ENNReal.ofReal (∑' l : ℤ, B l) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun l' ↦ tsum_nonneg (hw_nn l')) hw_outer_sum]
      exact (tsum_congr (fun l' ↦
        ENNReal.ofReal_tsum_of_nonneg (hw_nn l') (hw_inner_sum l'))).trans
        ((CompleteLattice.summable.tsum_prod'
          (fun _ ↦ CompleteLattice.summable)).symm.trans hprod_ennreal)
    exact (ENNReal.ofReal_eq_ofReal_iff
      (tsum_nonneg (fun l' ↦ tsum_nonneg (hw_nn l'))) (tsum_nonneg hB_nn)).mp henn
  have hcrps_se : Statistics.crps F y = (∑' l : ℤ, a l) + ∑' l' : ℤ, ∑' m : ℕ, w l' m := by
    rw [hw_tsum_eq, ← hI_hasSum.tsum_eq]
    have hadd := ha_sum.hasSum.add hB_sum.hasSum
    have hIB : (fun l : ℤ ↦ a l + B l) = I_int := by ext l; dsimp [B]; ring
    rw [hIB] at hadd; exact hadd.tsum_eq
  refine ⟨ha_sum, hw_prod_sum, hw_inner_sum, hw_outer_sum, hcrps_se, ?_⟩
  rw [hcrps_se]; congr 1
  · exact tsum_congr (fun l ↦
      (sq_integral_cdf_sub_indicator_mul_haarScalingShift_eq_transformScoringRule F l y).2)
  · exact tsum_congr (fun l ↦ tsum_congr (fun m ↦
      (sq_integral_cdf_sub_indicator_mul_haarWavelet_eq_transformScoringRule F l m y).2))

end CRPSWaveletSeries

end Papers.arxiv_2407_00650
