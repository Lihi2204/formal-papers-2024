module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Long, Coralia Cartis, Paz Fink Shustin,
   "Dimensionality Reduction Techniques for Global Bayesian Optimisation", arXiv:2412.09183 (v1),
   https://arxiv.org/abs/2412.09183. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2412_09183.BenchmarksAndProfiles
public import Papers.arxiv_2412_09183.MaternGP
public import Papers.arxiv_2412_09183.VariationalAutoencoder

/-!
# Sequential Domain Reduction, Domain Normalization, and BO-VAE Algorithmic Mechanics

This module formalizes under standard Lean axioms the Sequential Domain Reduction (SDR) update
equations, coordinate domain-normalization bijections, outer-loop retraining budget counts, dataset
augmentation invariants, ambient BO-SDR and latent BO-VAE Expected Improvement step theorems, and
a joint concrete instance in ambient dimension $D = 100$ and latent dimension $d = 2$ from
Long, Cartis, and Fink Shustin (`arXiv:2412.09183v1`).

## Main declarations

* **Initial Region of Interest and coordinate bounds** (`sdrInitLower`, `sdrInitUpper`,
  `sdrRegionBox`): `sdrInitUpper_sub_sdrInitLower`, `sdrInitLower_add_sdrInitUpper`,
  `mem_Icc_sdrInitBounds_iff`, `center_mem_sdrRegionBox`, `sdrRegionBox_nonempty`,
  `isCompact_sdrRegionBox`, `convex_sdrRegionBox`, `sdrRegionBox_zero_const`.
* **Normalized steps, oscillation indicators, and signed square-root normalization** (`sdrRelStep`,
  `sdrOscillation`, `sdrNormOscillation`): `abs_sdrRelStep_le_one`, `abs_sdrRelStep_lt_one`,
  `abs_sdrOscillation_le_one`, `sdrNormOscillation_zero`, `sdrNormOscillation_neg`,
  `sdrNormOscillation_of_pos`, `sdrNormOscillation_of_neg`, `abs_sdrNormOscillation`,
  `sdrNormOscillation_mul_abs`, `sq_sdrNormOscillation_mul_sign`, `sdrNormOscillation_mem_Icc`.
* **Contraction parameters, contraction rates, and range updates** (`sdrContractionParam`,
  `sdrContractionRate`, `sdrNextRange`): `sdrContractionParam_one`, `sdrContractionParam_neg_one`,
  `sdrContractionParam_zero`, `sdrContractionParam_mem_Icc`, `sdrContractionRate_bounds`,
  `sdrContractionRate_pos_and_le`, `sdrContractionRate_pos_and_lt_one`, `sdrNextRange_pos_and_lt`,
  `sdrNextRange_zero_iterate`.
* **Trimmed Regions of Interest and periodic thresholded updates** (`sdrTrimmedBox`,
  `sdrPeriodicRangeUpdate`): `sdrTrimmedBox_eq_inter`, `sdrTrimmedBox_subset_domain`,
  `center_mem_sdrTrimmedBox`, `isCompact_sdrTrimmedBox`, `convex_sdrTrimmedBox`,
  `sdrTrimmedBox_midpoint_eq_hyperbox`, `sdrPeriodicRangeUpdate_pos`, `sdrPeriodicRangeUpdate_le`.
* **Affine hypercube domain normalization** (`affineBoxToCube`, `affineCubeToBox`):
  `affineCubeToBox_affineBoxToCube`, `affineBoxToCube_affineCubeToBox`,
  `bijective_affineBoxToCube`, `bijective_affineCubeToBox`, `image_affineBoxToCube_hyperbox`,
  `image_affineCubeToBox_cube`, `globalOptimum_comp_affineCubeToBox`.
* **Retraining outer-loop counts, best observed values, and BO-SDR / BO-VAE step mechanics**
  (`retrainOuterLoops`, `bestObservedMin`, `bestObservedMax`, `latentMeanEncode`):
  `le_retrainOuterLoops_mul`, `retrainOuterLoops_sub_one_mul_lt`, `retrainOuterLoops_benchmark`,
  `bestObservedMin_le`, `exists_eq_bestObservedMin`, `globalOptimum_le_bestObservedMin`,
  `bestObservedMin_snoc`, `bestObservedMin_snoc_le`, `exists_unsampled_mem_sdrTrimmedBox`,
  `exists_boSdr_next_iterate`, `exists_boSdr_next_iterate_of_pos_range`,
  `exists_boVae_next_latent_iterate`, `exists_boVae_next_latent_iterate_of_pos_range`.
* **Concrete $100$-dimensional Ackley BO-VAE-SDR non-vacuity instance**:
  `exists_hundred_dim_ackley_bovae_sdr_instance`.

## Source correspondence

* `appendix.tex`, Section B.1 (`\label{Appendix BO_BOVAE with SDR}`,
  lines 89–110): initial RoI bounds, oscillation indicator and
  normalized step, signed square-root normalization, contraction parameter, and contraction
  rate / range update.
* `main.tex`, Section 3 (`\label{general BOVAE}`, lines 109–172) and
  `appendix.tex`, Sections B.1 and B.3 (`\label{BOSDR}`, lines 111–164, 208–266): outer-loop
  retraining
  count $L \equiv \lceil B / q \rceil$, mean-encoded latent datasets, Expected Improvement
  maximization on trimmed RoIs, dataset augmentation, and periodic thresholded SDR updates.
* `main.tex`, Section 4 (lines 175–178) and
  `appendix.tex`, Section C
  (`\label{Appendix Additional Details for Section 4 Numerical Experiments}`, lines 301, 317):
  affine normalization onto $[-3, 3]^D$ (and $[-1, 1]^D$), experimental SDR configuration
  $(\gamma_o, \gamma_p, \eta, t, \xi) = (0.7, 1.0, 0.9, 0.5, 1)$ on $R^0 = [-5, 5]^d$, budget
  $B = 350$, $q = 50$, and $D = 100$, $d = 2$ Ackley setup.

## Formalization Notes

None in the Sequential Domain Reduction algebraic formulas or outer/inner dataset update mechanics.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2412_09183

/-! ### Initial Region of Interest Bounds and Coordinate Boxes -/

/-- Lower coordinate bound $x_0 - r_0 / 2$ of a Region of Interest centered at `x0`. -/
def sdrInitLower (x0 r0 : ℝ) : ℝ := x0 - r0 / 2

/-- Definitional formula for `sdrInitLower`. -/
theorem sdrInitLower_def (x0 r0 : ℝ) : sdrInitLower x0 r0 = x0 - r0 / 2 := by rfl

/-- Upper coordinate bound $x_0 + r_0 / 2$ of a Region of Interest centered at `x0`. -/
def sdrInitUpper (x0 r0 : ℝ) : ℝ := x0 + r0 / 2

/-- Definitional formula for `sdrInitUpper`. -/
theorem sdrInitUpper_def (x0 r0 : ℝ) : sdrInitUpper x0 r0 = x0 + r0 / 2 := by rfl

/-- Width identity `(x0 + r0 / 2) - (x0 - r0 / 2) = r0` for SDR coordinate bounds. -/
@[simp, grind =] theorem sdrInitUpper_sub_sdrInitLower (x0 r0 : ℝ) :
    sdrInitUpper x0 r0 - sdrInitLower x0 r0 = r0 := by rw [sdrInitUpper_def, sdrInitLower_def]; ring

/-- Midpoint identity `((x0 - r0 / 2) + (x0 + r0 / 2)) / 2 = x0` for SDR coordinate bounds. -/
@[simp, grind =] theorem sdrInitLower_add_sdrInitUpper (x0 r0 : ℝ) :
    (sdrInitLower x0 r0 + sdrInitUpper x0 r0) / 2 = x0 := by
  rw [sdrInitLower_def, sdrInitUpper_def]; ring

/-- Ordering `sdrInitLower x0 r0 ≤ sdrInitUpper x0 r0` for nonnegative range `0 ≤ r0`. -/
theorem sdrInitLower_le_sdrInitUpper (x0 : ℝ) {r0 : ℝ} (hr : 0 ≤ r0) :
    sdrInitLower x0 r0 ≤ sdrInitUpper x0 r0 := by rw [sdrInitLower_def, sdrInitUpper_def]; linarith

/-- Strict ordering `sdrInitLower x0 r0 < sdrInitUpper x0 r0` for positive range `0 < r0`. -/
theorem sdrInitLower_lt_sdrInitUpper (x0 : ℝ) {r0 : ℝ} (hr : 0 < r0) :
    sdrInitLower x0 r0 < sdrInitUpper x0 r0 := by rw [sdrInitLower_def, sdrInitUpper_def]; linarith

/-- Interval membership characterization `x ∈ [x0 - r0 / 2, x0 + r0 / 2] ↔ |x - x0| ≤ r0 / 2`. -/
theorem mem_Icc_sdrInitBounds_iff {x0 r0 x : ℝ} :
    x ∈ Set.Icc (sdrInitLower x0 r0) (sdrInitUpper x0 r0) ↔ |x - x0| ≤ r0 / 2 := by
  rw [Set.mem_Icc, sdrInitLower_def, sdrInitUpper_def, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Axis-aligned Region of Interest box centered at `center` with coordinate widths `range`. -/
def sdrRegionBox {D : ℕ} (center range : Fin D → ℝ) : Set (EuclideanSpace ℝ (Fin D)) :=
  hyperbox (fun i ↦ sdrInitLower (center i) (range i)) (fun i ↦ sdrInitUpper (center i) (range i))

/-- Definitional formula for `sdrRegionBox`. -/
theorem sdrRegionBox_def {D : ℕ} (center range : Fin D → ℝ) :
    sdrRegionBox center range = hyperbox (fun i ↦ sdrInitLower (center i) (range i))
      (fun i ↦ sdrInitUpper (center i) (range i)) := by rfl

/-- Coordinatewise membership characterization for `sdrRegionBox`. -/
@[simp, grind =] theorem mem_sdrRegionBox {D : ℕ} {center range : Fin D → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} : x ∈ sdrRegionBox center range ↔
      ∀ i, sdrInitLower (center i) (range i) ≤ x i ∧ x i ≤ sdrInitUpper (center i) (range i) := by
  rw [sdrRegionBox_def, mem_hyperbox]

/-- Whenever `0 ≤ range i` holds coordinatewise, the center point belongs to `sdrRegionBox`. -/
theorem center_mem_sdrRegionBox {D : ℕ} {center range : Fin D → ℝ} (hr : ∀ i, 0 ≤ range i) :
    WithLp.toLp 2 center ∈ sdrRegionBox center range := by
  rw [mem_sdrRegionBox]; intro i; rw [sdrInitLower_def, sdrInitUpper_def]; have hri := hr i
  change center i - range i / 2 ≤ center i ∧ center i ≤ center i + range i / 2
  exact ⟨by linarith, by linarith⟩

/-- For componentwise nonnegative `range`, `sdrRegionBox center range` is nonempty. -/
theorem sdrRegionBox_nonempty {D : ℕ} {center range : Fin D → ℝ} (hr : ∀ i, 0 ≤ range i) :
    (sdrRegionBox center range).Nonempty := ⟨WithLp.toLp 2 center, center_mem_sdrRegionBox hr⟩

/-- Every `sdrRegionBox` is compact in `EuclideanSpace ℝ (Fin D)`. -/
theorem isCompact_sdrRegionBox {D : ℕ} (center range : Fin D → ℝ) :
    IsCompact (sdrRegionBox center range) := by rw [sdrRegionBox_def]; exact isCompact_hyperbox _ _

/-- Every `sdrRegionBox` is convex in `EuclideanSpace ℝ (Fin D)`. -/
theorem convex_sdrRegionBox {D : ℕ} (center range : Fin D → ℝ) :
    Convex ℝ (sdrRegionBox center range) := by rw [sdrRegionBox_def]; exact convex_hyperbox _ _

/-- Origin-centered `sdrRegionBox` with uniform range `2 * r` equals `[-r, r]^D`. -/
theorem sdrRegionBox_zero_const (D : ℕ) (r : ℝ) :
    sdrRegionBox (0 : Fin D → ℝ) (fun _ ↦ 2 * r) = hyperbox (fun _ ↦ -r) (fun _ ↦ r) := by
  rw [sdrRegionBox_def]; congr 1 <;> (ext i; simp [sdrInitLower_def, sdrInitUpper_def])

/-! ### Normalized Steps, Oscillation Indicators, and Signed Square-Root Normalization -/

/-- Normalized coordinate step $d = 2 (x_{\mathrm{curr}} - x_{\mathrm{prev}}) / r_{\mathrm{prev}}$
relative to `rPrev`. -/
def sdrRelStep (xPrev xCurr rPrev : ℝ) : ℝ := 2 * (xCurr - xPrev) / rPrev

/-- Definitional formula for `sdrRelStep`. -/
theorem sdrRelStep_def (xPrev xCurr rPrev : ℝ) :
    sdrRelStep xPrev xCurr rPrev = 2 * (xCurr - xPrev) / rPrev := by rfl

/-- Zero displacement yields zero normalized step. -/
@[simp, grind =] theorem sdrRelStep_self (xPrev rPrev : ℝ) :
    sdrRelStep xPrev xPrev rPrev = 0 := by simp [sdrRelStep_def]

/-- If `0 < rPrev` and `xCurr ∈ [xPrev - rPrev / 2, xPrev + rPrev / 2]`, then
`|sdrRelStep xPrev xCurr rPrev| ≤ 1`. -/
theorem abs_sdrRelStep_le_one {xPrev xCurr rPrev : ℝ} (hr : 0 < rPrev)
    (hx : xCurr ∈ Set.Icc (sdrInitLower xPrev rPrev) (sdrInitUpper xPrev rPrev)) :
    |sdrRelStep xPrev xCurr rPrev| ≤ 1 := by
  have habs : |xCurr - xPrev| ≤ rPrev / 2 := mem_Icc_sdrInitBounds_iff.mp hx
  rw [sdrRelStep_def, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hr, div_le_one hr]; linarith

/-- If `0 < rPrev` and `xCurr ∈ (xPrev - rPrev / 2, xPrev + rPrev / 2)`, then
`|sdrRelStep xPrev xCurr rPrev| < 1`. -/
theorem abs_sdrRelStep_lt_one {xPrev xCurr rPrev : ℝ} (hr : 0 < rPrev)
    (hx : xCurr ∈ Set.Ioo (sdrInitLower xPrev rPrev) (sdrInitUpper xPrev rPrev)) :
    |sdrRelStep xPrev xCurr rPrev| < 1 := by
  rw [Set.mem_Ioo, sdrInitLower_def, sdrInitUpper_def] at hx
  have habs : |xCurr - xPrev| < rPrev / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [sdrRelStep_def, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hr, div_lt_one hr]; linarith

/-- Coordinate oscillation indicator $c^{(k)} = d^{(k)} d^{(k - 1)}$. -/
def sdrOscillation (dPrev dCurr : ℝ) : ℝ := dCurr * dPrev

/-- Definitional formula for `sdrOscillation`. -/
theorem sdrOscillation_def (dPrev dCurr : ℝ) : sdrOscillation dPrev dCurr = dCurr * dPrev := by rfl

/-- Vanishing of `sdrOscillation` when the previous step is zero. -/
@[simp, grind =] theorem sdrOscillation_zero_left (dCurr : ℝ) :
    sdrOscillation 0 dCurr = 0 := by simp [sdrOscillation_def]

/-- Vanishing of `sdrOscillation` when the current step is zero. -/
@[simp, grind =] theorem sdrOscillation_zero_right (dPrev : ℝ) :
    sdrOscillation dPrev 0 = 0 := by simp [sdrOscillation_def]

/-- Unit-interval closure `|sdrOscillation dPrev dCurr| ≤ 1` when `|dPrev| ≤ 1` and `|dCurr| ≤ 1`.
-/
theorem abs_sdrOscillation_le_one {dPrev dCurr : ℝ} (hPrev : |dPrev| ≤ 1) (hCurr : |dCurr| ≤ 1) :
    |sdrOscillation dPrev dCurr| ≤ 1 := by
  rw [sdrOscillation_def, abs_mul]
  exact (mul_le_mul hCurr hPrev (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Signed square-root normalization $\hat{c} = \sqrt{|c|}\,\mathrm{sign}(c)$. -/
def sdrNormOscillation (c : ℝ) : ℝ := Real.sqrt |c| * Real.sign c

/-- Definitional formula for `sdrNormOscillation`. -/
theorem sdrNormOscillation_def (c : ℝ) :
    sdrNormOscillation c = Real.sqrt |c| * Real.sign c := by rfl

/-- `sdrNormOscillation` vanishes at `0`. -/
@[simp, grind =] theorem sdrNormOscillation_zero : sdrNormOscillation 0 = 0 := by
  simp [sdrNormOscillation_def]

/-- `sdrNormOscillation` fixes `1`. -/
@[simp, grind =] theorem sdrNormOscillation_one : sdrNormOscillation 1 = 1 := by
  simp [sdrNormOscillation_def]

/-- Oddness `sdrNormOscillation (-c) = -sdrNormOscillation c`. -/
@[simp, grind =] theorem sdrNormOscillation_neg (c : ℝ) :
    sdrNormOscillation (-c) = -sdrNormOscillation c := by
  rw [sdrNormOscillation_def, sdrNormOscillation_def, abs_neg, Real.sign_neg, mul_neg]

/-- `sdrNormOscillation` fixes `-1`. -/
@[grind =] theorem sdrNormOscillation_neg_one : sdrNormOscillation (-1) = -1 := by
  rw [sdrNormOscillation_neg, sdrNormOscillation_one]

/-- Positive-input formula `sdrNormOscillation c = √c` for `0 < c`. -/
theorem sdrNormOscillation_of_pos {c : ℝ} (hc : 0 < c) : sdrNormOscillation c = Real.sqrt c := by
  rw [sdrNormOscillation_def, abs_of_pos hc, Real.sign_of_pos hc, mul_one]

/-- Negative-input formula `sdrNormOscillation c = -√(-c)` for `c < 0`. -/
theorem sdrNormOscillation_of_neg {c : ℝ} (hc : c < 0) :
    sdrNormOscillation c = -Real.sqrt (-c) := by
  rw [sdrNormOscillation_def, abs_of_neg hc, Real.sign_of_neg hc, mul_neg_one]

/-- Exact magnitude identity `|sdrNormOscillation c| = √|c|` for every `c : ℝ`. -/
@[simp, grind =] theorem abs_sdrNormOscillation (c : ℝ) :
    |sdrNormOscillation c| = Real.sqrt |c| := by
  obtain hc | rfl | hc := lt_trichotomy c 0
  · rw [sdrNormOscillation_of_neg hc, abs_neg, abs_of_neg hc, abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp
  · rw [sdrNormOscillation_of_pos hc, abs_of_pos hc, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Reconstruction identity `sdrNormOscillation c * √|c| = c`. -/
theorem sdrNormOscillation_mul_abs (c : ℝ) : sdrNormOscillation c * Real.sqrt |c| = c := by
  obtain hc | rfl | hc := lt_trichotomy c 0
  · rw [sdrNormOscillation_of_neg hc, abs_of_neg hc, neg_mul,
      Real.mul_self_sqrt (neg_pos.mpr hc).le, neg_neg]
  · simp
  · rw [sdrNormOscillation_of_pos hc, abs_of_pos hc, Real.mul_self_sqrt hc.le]

/-- Signed square reconstruction `(sdrNormOscillation c)^2 * sign c = c`. -/
theorem sq_sdrNormOscillation_mul_sign (c : ℝ) :
    (sdrNormOscillation c) ^ 2 * Real.sign c = c := by
  obtain hc | rfl | hc := lt_trichotomy c 0
  · rw [sdrNormOscillation_of_neg hc, Real.sign_of_neg hc, neg_sq,
      Real.sq_sqrt (neg_pos.mpr hc).le, mul_neg_one, neg_neg]
  · simp
  · rw [sdrNormOscillation_of_pos hc, Real.sign_of_pos hc, Real.sq_sqrt hc.le, mul_one]

/-- Whenever `|c| ≤ 1`, `sdrNormOscillation c ∈ [-1, 1]`. -/
theorem sdrNormOscillation_mem_Icc {c : ℝ} (hc : |c| ≤ 1) :
    sdrNormOscillation c ∈ Set.Icc (-1) 1 := by
  rw [Set.mem_Icc, ← abs_le, abs_sdrNormOscillation]; exact Real.sqrt_le_one.mpr hc

/-! ### Contraction Parameter, Contraction Rate, and Range Update -/

/-- SDR contraction parameter $\gamma = (\gamma_p (1 + \hat{c}) + \gamma_o (1 - \hat{c})) / 2$
interpolating between pure oscillation `γo` and pure panning `γp`. -/
def sdrContractionParam (γp γo cHat : ℝ) : ℝ := (γp * (1 + cHat) + γo * (1 - cHat)) / 2

/-- Definitional formula for `sdrContractionParam`. -/
theorem sdrContractionParam_def (γp γo cHat : ℝ) :
    sdrContractionParam γp γo cHat = (γp * (1 + cHat) + γo * (1 - cHat)) / 2 := by rfl

/-- Pure panning specialization: `cHat = 1` yields `γp`. -/
@[simp, grind =] theorem sdrContractionParam_one (γp γo : ℝ) :
    sdrContractionParam γp γo 1 = γp := by rw [sdrContractionParam_def]; ring

/-- Pure oscillation specialization: `cHat = -1` yields `γo`. -/
@[simp, grind =] theorem sdrContractionParam_neg_one (γp γo : ℝ) :
    sdrContractionParam γp γo (-1) = γo := by rw [sdrContractionParam_def]; ring

/-- Stationary specialization: `cHat = 0` yields `(γp + γo) / 2`. -/
@[simp, grind =] theorem sdrContractionParam_zero (γp γo : ℝ) :
    sdrContractionParam γp γo 0 = (γp + γo) / 2 := by rw [sdrContractionParam_def]; ring

/-- Convex-combination enclosure `sdrContractionParam γp γo cHat ∈ [γo, γp]` for `γo ≤ γp` and
`cHat ∈ [-1, 1]`. -/
theorem sdrContractionParam_mem_Icc {γp γo cHat : ℝ} (hγ : γo ≤ γp)
    (hc : cHat ∈ Set.Icc (-1) 1) : sdrContractionParam γp γo cHat ∈ Set.Icc γo γp := by
  obtain ⟨hc1, hc2⟩ := hc; rw [sdrContractionParam_def, Set.mem_Icc]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Coordinate contraction rate $\lambda = \eta + |d| (\gamma - \eta)$ blending `η` and `γ`. -/
def sdrContractionRate (η γ dCurr : ℝ) : ℝ := η + |dCurr| * (γ - η)

/-- Definitional formula for `sdrContractionRate`. -/
theorem sdrContractionRate_def (η γ dCurr : ℝ) :
    sdrContractionRate η γ dCurr = η + |dCurr| * (γ - η) := by rfl

/-- Stationary step `dCurr = 0` contracts at the pure zooming rate `η`. -/
@[simp, grind =] theorem sdrContractionRate_zero (η γ : ℝ) :
    sdrContractionRate η γ 0 = η := by simp [sdrContractionRate_def]

/-- Boundary step `dCurr = 1` contracts at rate `γ`. -/
@[simp, grind =] theorem sdrContractionRate_one (η γ : ℝ) :
    sdrContractionRate η γ 1 = γ := by rw [sdrContractionRate_def, abs_one]; ring

/-- Opposite boundary step `dCurr = -1` contracts at rate `γ`. -/
@[simp, grind =] theorem sdrContractionRate_neg_one (η γ : ℝ) :
    sdrContractionRate η γ (-1) = γ := by rw [sdrContractionRate_def, abs_neg, abs_one]; ring

/-- Updated coordinate RoI range $r^{(k)} = \lambda r^{(k - 1)}$. -/
def sdrNextRange (η γ dCurr rPrev : ℝ) : ℝ := sdrContractionRate η γ dCurr * rPrev

/-- Definitional formula for `sdrNextRange`. -/
theorem sdrNextRange_def (η γ dCurr rPrev : ℝ) :
    sdrNextRange η γ dCurr rPrev = sdrContractionRate η γ dCurr * rPrev := by rfl

/-- Stationary range update `sdrNextRange η γ 0 rPrev = η * rPrev`. -/
@[simp, grind =] theorem sdrNextRange_zero (η γ rPrev : ℝ) :
    sdrNextRange η γ 0 rPrev = η * rPrev := by simp [sdrNextRange_def]

/-- Convex-hull bounds `min η γ ≤ sdrContractionRate η γ dCurr ≤ max η γ` whenever `|dCurr| ≤ 1`. -/
theorem sdrContractionRate_bounds {η γ dCurr : ℝ} (hd : |dCurr| ≤ 1) :
    min η γ ≤ sdrContractionRate η γ dCurr ∧ sdrContractionRate η γ dCurr ≤ max η γ := by
  have hd0 : 0 ≤ |dCurr| := abs_nonneg dCurr; rw [sdrContractionRate_def]
  rcases le_total η γ with hηγ | hγη
  · rw [min_eq_left hηγ, max_eq_right hηγ]; exact ⟨by nlinarith, by nlinarith⟩
  · rw [min_eq_right hγη, max_eq_left hγη]; exact ⟨by nlinarith, by nlinarith⟩

/-- Strict positivity and interval bounds for `sdrContractionRate` when `0 < η`, `0 < γ`, and
`|dCurr| ≤ 1`. -/
theorem sdrContractionRate_pos_and_le {η γ dCurr : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hd : |dCurr| ≤ 1) : 0 < sdrContractionRate η γ dCurr ∧
      min η γ ≤ sdrContractionRate η γ dCurr ∧ sdrContractionRate η γ dCurr ≤ max η γ := by
  obtain ⟨hlo, hhi⟩ := sdrContractionRate_bounds (η := η) (γ := γ) hd
  exact ⟨(lt_min hη hγ).trans_le hlo, hlo, hhi⟩

/-- **Strict Contraction Rate under Zooming and Damped Oscillation**: for `0 < η < 1`,
`0 < γo < 1`, `γo ≤ γp ≤ 1`, `cHat ∈ [-1, 1]`, and `|dCurr| ≤ 1`, whenever `|dCurr| < 1`,
`γp < 1`, or `cHat < 1`, the composite contraction rate lies strictly in `(0, 1)`. -/
theorem sdrContractionRate_pos_and_lt_one {η γp γo cHat dCurr : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hγo0 : 0 < γo) (hγo1 : γo < 1) (hγop : γo ≤ γp) (hγp1 : γp ≤ 1)
    (hc : cHat ∈ Set.Icc (-1) 1) (hd : |dCurr| ≤ 1)
    (hstrict : |dCurr| < 1 ∨ γp < 1 ∨ cHat < 1) :
    0 < sdrContractionRate η (sdrContractionParam γp γo cHat) dCurr ∧
      sdrContractionRate η (sdrContractionParam γp γo cHat) dCurr < 1 := by
  set γ := sdrContractionParam γp γo cHat
  obtain ⟨hγ_lo, hγ_hi⟩ := sdrContractionParam_mem_Icc hγop hc
  refine ⟨(sdrContractionRate_pos_and_le hη0 (hγo0.trans_le hγ_lo) hd).1, ?_⟩
  obtain ⟨hc1, hc2⟩ := hc
  have h1 : 0 ≤ (1 - |dCurr|) * (1 - η) := mul_nonneg (by linarith) (by linarith)
  rw [sdrContractionRate_def]
  rcases hstrict with hd_lt | hγp_lt | hc_lt
  · have h2 : 0 ≤ |dCurr| * (1 - γ) :=
      mul_nonneg (abs_nonneg dCurr) (sub_nonneg.mpr (hγ_hi.trans hγp1))
    linarith [mul_pos (sub_pos.mpr hd_lt) (sub_pos.mpr hη1)]
  · rcases eq_or_lt_of_le (abs_nonneg dCurr) with hd0 | hd_pos
    · rw [← hd0]; linarith
    · linarith [mul_pos hd_pos (sub_pos.mpr (hγ_hi.trans_lt hγp_lt))]
  · rcases eq_or_lt_of_le (abs_nonneg dCurr) with hd0 | hd_pos
    · rw [← hd0]; linarith
    · have hγ_lt_one : γ < 1 := by
        change (γp * (1 + cHat) + γo * (1 - cHat)) / 2 < 1; nlinarith
      linarith [mul_pos hd_pos (sub_pos.mpr hγ_lt_one)]

/-- **Strict Range Contraction**: under the hypotheses of `sdrContractionRate_pos_and_lt_one` and
`0 < rPrev`, `sdrNextRange` satisfies `0 < rNext ∧ rNext < rPrev`. -/
theorem sdrNextRange_pos_and_lt {η γp γo cHat dCurr rPrev : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hγo0 : 0 < γo) (hγo1 : γo < 1) (hγop : γo ≤ γp) (hγp1 : γp ≤ 1)
    (hc : cHat ∈ Set.Icc (-1) 1) (hd : |dCurr| ≤ 1)
    (hstrict : |dCurr| < 1 ∨ γp < 1 ∨ cHat < 1) (hr : 0 < rPrev) :
    0 < sdrNextRange η (sdrContractionParam γp γo cHat) dCurr rPrev ∧
      sdrNextRange η (sdrContractionParam γp γo cHat) dCurr rPrev < rPrev := by
  obtain ⟨hr0, hr1⟩ := sdrContractionRate_pos_and_lt_one hη0 hη1 hγo0 hγo1 hγop hγp1 hc hd hstrict
  rw [sdrNextRange_def]; exact ⟨mul_pos hr0 hr, mul_lt_of_lt_one_left hr hr1⟩

/-- **Stationary Exponential Contraction**: `k` stationary SDR updates scale `r0` to `η ^ k * r0`.
-/
theorem sdrNextRange_zero_iterate (η γ r0 : ℝ) (k : ℕ) :
    (fun r ↦ sdrNextRange η γ 0 r)^[k] r0 = η ^ k * r0 := by
  induction k generalizing r0 with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, sdrNextRange_zero, ih, pow_succ]; ring

/-! ### Trimmed Region of Interest Updates and Periodic Thresholded Rules -/

/-- Trimmed Region of Interest intersecting `sdrRegionBox center range` with `hyperbox domL domU`.
-/
def sdrTrimmedBox {D : ℕ} (domL domU center range : Fin D → ℝ) : Set (EuclideanSpace ℝ (Fin D)) :=
  hyperbox (fun i ↦ max (domL i) (sdrInitLower (center i) (range i)))
    (fun i ↦ min (domU i) (sdrInitUpper (center i) (range i)))

/-- Definitional formula for `sdrTrimmedBox`. -/
theorem sdrTrimmedBox_def {D : ℕ} (domL domU center range : Fin D → ℝ) :
    sdrTrimmedBox domL domU center range =
      hyperbox (fun i ↦ max (domL i) (sdrInitLower (center i) (range i)))
        (fun i ↦ min (domU i) (sdrInitUpper (center i) (range i))) := by rfl

/-- Coordinatewise membership characterization for `sdrTrimmedBox`. -/
@[simp, grind =] theorem mem_sdrTrimmedBox {D : ℕ} {domL domU center range : Fin D → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} : x ∈ sdrTrimmedBox domL domU center range ↔
      ∀ i, max (domL i) (sdrInitLower (center i) (range i)) ≤ x i ∧
        x i ≤ min (domU i) (sdrInitUpper (center i) (range i)) := by
  rw [sdrTrimmedBox_def, mem_hyperbox]

/-- Exact intersection identity `sdrTrimmedBox = hyperbox domL domU ∩ sdrRegionBox center range`. -/
theorem sdrTrimmedBox_eq_inter {D : ℕ} (domL domU center range : Fin D → ℝ) :
    sdrTrimmedBox domL domU center range = hyperbox domL domU ∩ sdrRegionBox center range := by
  ext x; simp only [mem_sdrTrimmedBox, Set.mem_inter_iff, mem_hyperbox, mem_sdrRegionBox,
    max_le_iff, le_min_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩,
    fun ⟨h1, h2⟩ i ↦ ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩⟩

/-- Every point of `sdrTrimmedBox` remains feasible inside `hyperbox domL domU`. -/
theorem sdrTrimmedBox_subset_domain {D : ℕ} (domL domU center range : Fin D → ℝ) :
    sdrTrimmedBox domL domU center range ⊆ hyperbox domL domU := by
  rw [sdrTrimmedBox_eq_inter]; exact Set.inter_subset_left

/-- Every point of `sdrTrimmedBox` lies inside the untrimmed `sdrRegionBox`. -/
theorem sdrTrimmedBox_subset_sdrRegionBox {D : ℕ} (domL domU center range : Fin D → ℝ) :
    sdrTrimmedBox domL domU center range ⊆ sdrRegionBox center range := by
  rw [sdrTrimmedBox_eq_inter]; exact Set.inter_subset_right

/-- Feasible `center` with `0 ≤ range i` belongs to `sdrTrimmedBox`. -/
theorem center_mem_sdrTrimmedBox {D : ℕ} {domL domU center range : Fin D → ℝ}
    (hdom : WithLp.toLp 2 center ∈ hyperbox domL domU) (hr : ∀ i, 0 ≤ range i) :
    WithLp.toLp 2 center ∈ sdrTrimmedBox domL domU center range := by
  rw [sdrTrimmedBox_eq_inter]; exact ⟨hdom, center_mem_sdrRegionBox hr⟩

/-- Nonemptiness of `sdrTrimmedBox` whenever `center ∈ hyperbox domL domU` and `0 ≤ range i`. -/
theorem sdrTrimmedBox_nonempty {D : ℕ} {domL domU center range : Fin D → ℝ}
    (hdom : WithLp.toLp 2 center ∈ hyperbox domL domU) (hr : ∀ i, 0 ≤ range i) :
    (sdrTrimmedBox domL domU center range).Nonempty :=
  ⟨WithLp.toLp 2 center, center_mem_sdrTrimmedBox hdom hr⟩

/-- Every `sdrTrimmedBox` is compact in `EuclideanSpace ℝ (Fin D)`. -/
theorem isCompact_sdrTrimmedBox {D : ℕ} (domL domU center range : Fin D → ℝ) :
    IsCompact (sdrTrimmedBox domL domU center range) := by
  rw [sdrTrimmedBox_def]; exact isCompact_hyperbox _ _

/-- Every `sdrTrimmedBox` is convex in `EuclideanSpace ℝ (Fin D)`. -/
theorem convex_sdrTrimmedBox {D : ℕ} (domL domU center range : Fin D → ℝ) :
    Convex ℝ (sdrTrimmedBox domL domU center range) := by
  rw [sdrTrimmedBox_def]; exact convex_hyperbox _ _

/-- Midpoint center `(domL i + domU i) / 2` with full width `domU i - domL i` gives `hyperbox`. -/
theorem sdrTrimmedBox_midpoint_eq_hyperbox {D : ℕ} (domL domU : Fin D → ℝ) :
    sdrTrimmedBox domL domU (fun i ↦ (domL i + domU i) / 2) (fun i ↦ domU i - domL i) =
      hyperbox domL domU := by
  rw [sdrTrimmedBox_def]; congr 1
  · ext i; rw [sdrInitLower_def]; convert max_self (domL i) using 2; ring
  · ext i; rw [sdrInitUpper_def]; convert min_self (domU i) using 2; ring

/-- Periodic thresholded coordinate range update contracting at multiples `k % ξ = 0` (`ξ ≠ 0`) when
`t ≤ rPrev`. -/
def sdrPeriodicRangeUpdate (ξ k : ℕ) (t η γp γo dPrev dCurr rPrev : ℝ) : ℝ :=
  if ξ ≠ 0 ∧ k % ξ = 0 ∧ t ≤ rPrev then
    sdrNextRange η (sdrContractionParam γp γo (sdrNormOscillation (sdrOscillation dPrev dCurr)))
      dCurr rPrev
  else rPrev

/-- Definitional formula for `sdrPeriodicRangeUpdate`. -/
theorem sdrPeriodicRangeUpdate_def (ξ k : ℕ) (t η γp γo dPrev dCurr rPrev : ℝ) :
    sdrPeriodicRangeUpdate ξ k t η γp γo dPrev dCurr rPrev =
      if ξ ≠ 0 ∧ k % ξ = 0 ∧ t ≤ rPrev then
        sdrNextRange η
          (sdrContractionParam γp γo (sdrNormOscillation (sdrOscillation dPrev dCurr))) dCurr rPrev
      else rPrev := by rfl

/-- Below threshold `t`, `sdrPeriodicRangeUpdate` leaves `rPrev` unchanged. -/
theorem sdrPeriodicRangeUpdate_of_lt_threshold (ξ k : ℕ) {t rPrev : ℝ} (hlt : rPrev < t)
    (η γp γo dPrev dCurr : ℝ) :
    sdrPeriodicRangeUpdate ξ k t η γp γo dPrev dCurr rPrev = rPrev := by
  rw [sdrPeriodicRangeUpdate_def, ite_eq_right_iff]
  rintro ⟨_, _, hle⟩; exact False.elim ((not_le_of_gt hlt) hle)

/-- Off periodic multiples (`k % ξ ≠ 0`), `sdrPeriodicRangeUpdate` leaves `rPrev` unchanged. -/
theorem sdrPeriodicRangeUpdate_of_mod_ne_zero {ξ k : ℕ} (hmod : k % ξ ≠ 0)
    (t η γp γo dPrev dCurr rPrev : ℝ) :
    sdrPeriodicRangeUpdate ξ k t η γp γo dPrev dCurr rPrev = rPrev := by
  rw [sdrPeriodicRangeUpdate_def, ite_eq_right_iff]; rintro ⟨_, h0, _⟩; exact False.elim (hmod h0)

/-- Positivity preservation of `sdrPeriodicRangeUpdate` when `0 < rPrev`, `0 < η`, `0 < γo ≤ γp`,
`|dPrev| ≤ 1`, and `|dCurr| ≤ 1`. -/
theorem sdrPeriodicRangeUpdate_pos (ξ k : ℕ) (t : ℝ) {η γp γo dPrev dCurr rPrev : ℝ}
    (hr : 0 < rPrev) (hη : 0 < η) (hγo : 0 < γo) (hγop : γo ≤ γp) (hdPrev : |dPrev| ≤ 1)
    (hdCurr : |dCurr| ≤ 1) : 0 < sdrPeriodicRangeUpdate ξ k t η γp γo dPrev dCurr rPrev := by
  rw [sdrPeriodicRangeUpdate_def]; split_ifs with h
  · have hc := sdrNormOscillation_mem_Icc (abs_sdrOscillation_le_one hdPrev hdCurr)
    have hγ_pos := hγo.trans_le (sdrContractionParam_mem_Icc hγop hc).1
    rw [sdrNextRange_def]; exact mul_pos (sdrContractionRate_pos_and_le hη hγ_pos hdCurr).1 hr
  · exact hr

/-- Non-expansion `sdrPeriodicRangeUpdate ... rPrev ≤ rPrev` when `0 ≤ rPrev`, `η ≤ 1`,
`γo ≤ γp ≤ 1`, `|dPrev| ≤ 1`, and `|dCurr| ≤ 1`. -/
theorem sdrPeriodicRangeUpdate_le (ξ k : ℕ) (t : ℝ) {η γp γo dPrev dCurr rPrev : ℝ}
    (hr : 0 ≤ rPrev) (hη : η ≤ 1) (hγop : γo ≤ γp) (hγp : γp ≤ 1) (hdPrev : |dPrev| ≤ 1)
    (hdCurr : |dCurr| ≤ 1) : sdrPeriodicRangeUpdate ξ k t η γp γo dPrev dCurr rPrev ≤ rPrev := by
  rw [sdrPeriodicRangeUpdate_def]; split_ifs with h
  · have hc := sdrNormOscillation_mem_Icc (abs_sdrOscillation_le_one hdPrev hdCurr)
    have hγ_le := (sdrContractionParam_mem_Icc hγop hc).2.trans hγp
    have hrate_le := (sdrContractionRate_bounds hdCurr).2.trans (max_le hη hγ_le)
    rw [sdrNextRange_def]; exact mul_le_of_le_one_left hr hrate_le
  · exact le_rfl

/-! ### Affine Hyperbox-to-Hypercube Domain Normalization -/

/-- Coordinatewise affine rescaling mapping `hyperbox l u` onto `[-a, a]^D`. -/
def affineBoxToCube {D : ℕ} (a : ℝ) (l u : Fin D → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun i ↦ a * (2 * x i - (l i + u i)) / (u i - l i)

/-- Definitional formula for `affineBoxToCube`. -/
theorem affineBoxToCube_def {D : ℕ} (a : ℝ) (l u : Fin D → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    affineBoxToCube a l u x =
      WithLp.toLp 2 fun i ↦ a * (2 * x i - (l i + u i)) / (u i - l i) := by rfl

/-- Coordinatewise evaluation of `affineBoxToCube`. -/
@[simp, grind =] theorem affineBoxToCube_apply {D : ℕ} (a : ℝ) (l u : Fin D → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    affineBoxToCube a l u x i = a * (2 * x i - (l i + u i)) / (u i - l i) := by rfl

/-- Inverse coordinatewise affine rescaling mapping `[-a, a]^D` onto `hyperbox l u`. -/
def affineCubeToBox {D : ℕ} (a : ℝ) (l u : Fin D → ℝ) (y : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun i ↦ ((l i + u i) + (u i - l i) * (y i / a)) / 2

/-- Definitional formula for `affineCubeToBox`. -/
theorem affineCubeToBox_def {D : ℕ} (a : ℝ) (l u : Fin D → ℝ) (y : EuclideanSpace ℝ (Fin D)) :
    affineCubeToBox a l u y =
      WithLp.toLp 2 fun i ↦ ((l i + u i) + (u i - l i) * (y i / a)) / 2 := by rfl

/-- Coordinatewise evaluation of `affineCubeToBox`. -/
@[simp, grind =] theorem affineCubeToBox_apply {D : ℕ} (a : ℝ) (l u : Fin D → ℝ)
    (y : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    affineCubeToBox a l u y i = ((l i + u i) + (u i - l i) * (y i / a)) / 2 := by rfl

/-- Continuity of `affineBoxToCube` on `EuclideanSpace ℝ (Fin D)`. -/
theorem continuous_affineBoxToCube {D : ℕ} (a : ℝ) (l u : Fin D → ℝ) :
    Continuous (affineBoxToCube a l u) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin D ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦ x i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin D ↦ ℝ))
  exact (continuous_const.mul ((continuous_const.mul hc).sub continuous_const)).div_const _

/-- Continuity of `affineCubeToBox` on `EuclideanSpace ℝ (Fin D)`. -/
theorem continuous_affineCubeToBox {D : ℕ} (a : ℝ) (l u : Fin D → ℝ) :
    Continuous (affineCubeToBox a l u) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin D ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin D) ↦ y i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin D ↦ ℝ))
  exact (continuous_const.add (continuous_const.mul (hc.div_const a))).div_const 2

/-- Left-inverse identity `affineCubeToBox a l u (affineBoxToCube a l u x) = x` when `a ≠ 0` and
`l i < u i`. -/
theorem affineCubeToBox_affineBoxToCube {D : ℕ} {a : ℝ} (ha : a ≠ 0) {l u : Fin D → ℝ}
    (hlu : ∀ i, l i < u i) (x : EuclideanSpace ℝ (Fin D)) :
    affineCubeToBox a l u (affineBoxToCube a l u x) = x := by
  ext i; have hsub : u i - l i ≠ 0 := sub_ne_zero.mpr (hlu i).ne'
  rw [affineCubeToBox_apply, affineBoxToCube_apply]; field_simp [ha, hsub]; ring

/-- Right-inverse identity `affineBoxToCube a l u (affineCubeToBox a l u y) = y` when `a ≠ 0` and
`l i < u i`. -/
theorem affineBoxToCube_affineCubeToBox {D : ℕ} {a : ℝ} (ha : a ≠ 0) {l u : Fin D → ℝ}
    (hlu : ∀ i, l i < u i) (y : EuclideanSpace ℝ (Fin D)) :
    affineBoxToCube a l u (affineCubeToBox a l u y) = y := by
  ext i; have hsub : u i - l i ≠ 0 := sub_ne_zero.mpr (hlu i).ne'
  rw [affineBoxToCube_apply, affineCubeToBox_apply]; field_simp [ha, hsub]; ring

/-- `affineBoxToCube a l u` is bijective when `a ≠ 0` and `l i < u i`. -/
theorem bijective_affineBoxToCube {D : ℕ} {a : ℝ} (ha : a ≠ 0) {l u : Fin D → ℝ}
    (hlu : ∀ i, l i < u i) : Function.Bijective (affineBoxToCube a l u) :=
  Function.bijective_iff_has_inverse.mpr ⟨affineCubeToBox a l u,
    affineCubeToBox_affineBoxToCube ha hlu, affineBoxToCube_affineCubeToBox ha hlu⟩

/-- `affineCubeToBox a l u` is bijective when `a ≠ 0` and `l i < u i`. -/
theorem bijective_affineCubeToBox {D : ℕ} {a : ℝ} (ha : a ≠ 0) {l u : Fin D → ℝ}
    (hlu : ∀ i, l i < u i) : Function.Bijective (affineCubeToBox a l u) :=
  Function.bijective_iff_has_inverse.mpr ⟨affineBoxToCube a l u,
    affineBoxToCube_affineCubeToBox ha hlu, affineCubeToBox_affineBoxToCube ha hlu⟩

/-- Exact box-to-cube membership equivalence for `0 < a` and `l i < u i`. -/
theorem affineBoxToCube_mem_cube_iff {D : ℕ} {a : ℝ} (ha : 0 < a) {l u : Fin D → ℝ}
    (hlu : ∀ i, l i < u i) (x : EuclideanSpace ℝ (Fin D)) :
    affineBoxToCube a l u x ∈ hyperbox (fun _ ↦ -a) (fun _ ↦ a) ↔ x ∈ hyperbox l u := by
  simp only [mem_hyperbox, affineBoxToCube_apply]; refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hpos : 0 < u i - l i := sub_pos.mpr (hlu i); obtain ⟨h1, h2⟩ := h i
    rw [le_div_iff₀ hpos] at h1; rw [div_le_iff₀ hpos] at h2; exact ⟨by nlinarith, by nlinarith⟩
  · have hpos : 0 < u i - l i := sub_pos.mpr (hlu i); obtain ⟨h1, h2⟩ := h i
    exact ⟨(le_div_iff₀ hpos).mpr (by nlinarith), (div_le_iff₀ hpos).mpr (by nlinarith)⟩

/-- Exact cube-to-box membership equivalence for `0 < a` and `l i < u i`. -/
theorem affineCubeToBox_mem_box_iff {D : ℕ} {a : ℝ} (ha : 0 < a) {l u : Fin D → ℝ}
    (hlu : ∀ i, l i < u i) (y : EuclideanSpace ℝ (Fin D)) :
    affineCubeToBox a l u y ∈ hyperbox l u ↔ y ∈ hyperbox (fun _ ↦ -a) (fun _ ↦ a) := by
  rw [← affineBoxToCube_mem_cube_iff ha hlu, affineBoxToCube_affineCubeToBox ha.ne' hlu]

/-- `affineBoxToCube a l u` maps `hyperbox l u` onto `[-a, a]^D` when `0 < a` and `l i < u i`. -/
theorem image_affineBoxToCube_hyperbox {D : ℕ} {a : ℝ} (ha : 0 < a) {l u : Fin D → ℝ}
    (hlu : ∀ i, l i < u i) :
    affineBoxToCube a l u '' hyperbox l u = hyperbox (fun _ ↦ -a) (fun _ ↦ a) := by
  ext y; refine ⟨?_, fun hy ↦ ⟨affineCubeToBox a l u y, (affineCubeToBox_mem_box_iff ha hlu y).mpr
    hy, affineBoxToCube_affineCubeToBox ha.ne' hlu y⟩⟩
  rintro ⟨x, hx, rfl⟩; exact (affineBoxToCube_mem_cube_iff ha hlu x).mpr hx

/-- `affineCubeToBox a l u` maps `[-a, a]^D` onto `hyperbox l u` when `0 < a` and `l i < u i`. -/
theorem image_affineCubeToBox_cube {D : ℕ} {a : ℝ} (ha : 0 < a) {l u : Fin D → ℝ}
    (hlu : ∀ i, l i < u i) :
    affineCubeToBox a l u '' hyperbox (fun _ ↦ -a) (fun _ ↦ a) = hyperbox l u := by
  ext x; refine ⟨?_, fun hx ↦ ⟨affineBoxToCube a l u x, (affineBoxToCube_mem_cube_iff ha hlu x).mpr
    hx, affineCubeToBox_affineBoxToCube ha.ne' hlu x⟩⟩
  rintro ⟨y, hy, rfl⟩; exact (affineCubeToBox_mem_box_iff ha hlu y).mpr hy

/-- **Global Optimum Invariance under Affine Domain Normalization**: rescaling `hyperbox l u` to
`[-a, a]^D` preserves `globalOptimum` identically for every objective `f`. -/
theorem globalOptimum_comp_affineCubeToBox {D : ℕ} {a : ℝ} (ha : 0 < a) {l u : Fin D → ℝ}
    (hlu : ∀ i, l i < u i) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    globalOptimum (f ∘ affineCubeToBox a l u) (hyperbox (fun _ ↦ -a) (fun _ ↦ a)) =
      globalOptimum f (hyperbox l u) := by
  rw [globalOptimum_def, globalOptimum_def, Set.image_comp, image_affineCubeToBox_cube ha hlu]

/-! ### Outer-Loop Budget Count and Dataset Best-Value Monotonicity -/

/-- Ceiling outer-loop retraining count $L = \lceil B / q \rceil = \lfloor (B + q - 1) / q \rfloor$.
-/
def retrainOuterLoops (B q : ℕ) : ℕ := (B + q - 1) / q

/-- Definitional formula for `retrainOuterLoops`. -/
theorem retrainOuterLoops_def (B q : ℕ) : retrainOuterLoops B q = (B + q - 1) / q := by rfl

/-- Zero budget requires zero outer retraining loops. -/
@[simp, grind =] theorem retrainOuterLoops_zero_left (q : ℕ) : retrainOuterLoops 0 q = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [retrainOuterLoops_def]
  · rw [retrainOuterLoops_def, zero_add]
    exact Nat.div_eq_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero hq) zero_lt_one)

/-- Budget coverage bound `B ≤ retrainOuterLoops B q * q` for `0 < q`. -/
theorem le_retrainOuterLoops_mul (B : ℕ) {q : ℕ} (hq : 0 < q) :
    B ≤ retrainOuterLoops B q * q := by
  rw [retrainOuterLoops_def, mul_comm]; have hmod := Nat.mod_lt (B + q - 1) hq
  have hdiv := Nat.div_add_mod (B + q - 1) q; omega

/-- Ceiling minimality `(retrainOuterLoops B q - 1) * q < B` when `0 < B` and `0 < q`. -/
theorem retrainOuterLoops_sub_one_mul_lt {B q : ℕ} (hB : 0 < B) (hq : 0 < q) :
    (retrainOuterLoops B q - 1) * q < B := by
  rw [retrainOuterLoops_def]; set L := (B + q - 1) / q
  have hpos : 1 ≤ L := Nat.div_pos (by omega) hq
  have hdiv : q * L + (B + q - 1) % q = B + q - 1 := Nat.div_add_mod (B + q - 1) q
  have hqL : q ≤ L * q := by simpa [one_mul] using Nat.mul_le_mul_right q hpos
  have hcomm : L * q = q * L := mul_comm L q; rw [Nat.sub_mul, one_mul]; omega

/-- Exact divisibility evaluation `retrainOuterLoops (k * q) q = k` for `0 < q`. -/
theorem retrainOuterLoops_mul_self (k : ℕ) {q : ℕ} (hq : 0 < q) :
    retrainOuterLoops (k * q) q = k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk; have hlt : q - 1 < q := Nat.sub_lt hq zero_lt_one
    have hsplit : k * q + q - 1 = (q - 1) + k * q := by omega
    rw [retrainOuterLoops_def, hsplit, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hlt, zero_add]

/-- Budget `B = 350` with period `q = 50` gives `7` outer retraining iterations. -/
theorem retrainOuterLoops_benchmark : retrainOuterLoops 350 50 = 7 := by
  norm_num [retrainOuterLoops_def]

/-- Minimum observed objective value $\min_{i < n} y_i$ across a nonempty dataset of size `n`. -/
def bestObservedMin {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y

/-- Definitional formula for `bestObservedMin`. -/
theorem bestObservedMin_def {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    bestObservedMin hn y = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y := by rfl

/-- Maximum observed objective value $\max_{i < n} y_i$ across a nonempty dataset of size `n`. -/
def bestObservedMax {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y

/-- Definitional formula for `bestObservedMax`. -/
theorem bestObservedMax_def {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    bestObservedMax hn y = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y := by rfl

/-- `bestObservedMin hn y` bounds every sample evaluation `y i` from below. -/
theorem bestObservedMin_le {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (i : Fin n) :
    bestObservedMin hn y ≤ y i := by
  rw [bestObservedMin_def]; exact Finset.inf'_le y (Finset.mem_univ i)

/-- Greatest-lower-bound characterization of `bestObservedMin`. -/
theorem le_bestObservedMin_iff {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (c : ℝ) :
    c ≤ bestObservedMin hn y ↔ ∀ i, c ≤ y i := by
  rw [bestObservedMin_def, Finset.le_inf'_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Attainment of `bestObservedMin` at some observed index `i : Fin n`. -/
theorem exists_eq_bestObservedMin {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    ∃ i : Fin n, y i = bestObservedMin hn y := by
  rw [bestObservedMin_def]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y
  exact ⟨i, hi.symm⟩

/-- `bestObservedMax hn y` bounds every sample evaluation `y i` from above. -/
theorem le_bestObservedMax {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (i : Fin n) :
    y i ≤ bestObservedMax hn y := by
  rw [bestObservedMax_def]; exact Finset.le_sup' y (Finset.mem_univ i)

/-- Attainment of `bestObservedMax` at some observed index `i : Fin n`. -/
theorem exists_eq_bestObservedMax {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    ∃ i : Fin n, y i = bestObservedMax hn y := by
  rw [bestObservedMax_def]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y
  exact ⟨i, hi.symm⟩

/-- Sign duality `bestObservedMax hn (-y) = -bestObservedMin hn y`. -/
theorem bestObservedMax_neg {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    bestObservedMax hn (-y) = -bestObservedMin hn y := by
  obtain ⟨i, hi⟩ := exists_eq_bestObservedMin hn y; refine le_antisymm ?_ ?_
  · rw [bestObservedMax_def, Finset.sup'_le_iff]
    intro j _; simp only [Pi.neg_apply]; linarith [bestObservedMin_le hn y j]
  · have hle := le_bestObservedMax hn (-y) i; simp only [Pi.neg_apply] at hle; linarith

/-- Every feasible finite evaluation dataset has `globalOptimum f S ≤ bestObservedMin`. -/
theorem globalOptimum_le_bestObservedMin {X : Type*} {n : ℕ} (hn : 0 < n) {f : X → ℝ}
    {S : Set X} {x : Fin n → X} (hx : ∀ i, x i ∈ S) (hbdd : BddBelow (f '' S)) :
    globalOptimum f S ≤ bestObservedMin hn (fun i ↦ f (x i)) :=
  (le_bestObservedMin_iff hn _ _).mpr fun i ↦ globalOptimum_le hbdd (hx i)

/-- Exact recurrence for `bestObservedMin` when appending `yNew` via `Fin.snoc`. -/
@[simp, grind =] theorem bestObservedMin_snoc {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (yNew : ℝ) :
    bestObservedMin (Nat.succ_pos n) (Fin.snoc y yNew) = min (bestObservedMin hn y) yNew := by
  refine le_antisymm ?_ ?_
  · refine le_min ((le_bestObservedMin_iff hn y _).mpr fun i ↦ ?_) ?_
    · simpa [Fin.snoc_castSucc] using
        bestObservedMin_le (Nat.succ_pos n) (Fin.snoc y yNew) i.castSucc
    · simpa [Fin.snoc_last] using bestObservedMin_le (Nat.succ_pos n) (Fin.snoc y yNew) (Fin.last n)
  · refine (le_bestObservedMin_iff (Nat.succ_pos n) _ _).mpr fun j ↦ ?_
    refine j.lastCases (by simp [Fin.snoc_last]) fun i ↦ ?_
    simp only [Fin.snoc_castSucc]; exact (min_le_left _ _).trans (bestObservedMin_le hn y i)

/-- **Dataset Augmentation Monotonicity**: appending `yNew` never increases `bestObservedMin`. -/
theorem bestObservedMin_snoc_le {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (yNew : ℝ) :
    bestObservedMin (Nat.succ_pos n) (Fin.snoc y yNew) ≤ bestObservedMin hn y := by
  rw [bestObservedMin_snoc hn]; exact min_le_left _ _

/-- Appending `yNew` bounds `bestObservedMin` above by `yNew`. -/
theorem bestObservedMin_snoc_le_new {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (yNew : ℝ) :
    bestObservedMin (Nat.succ_pos n) (Fin.snoc y yNew) ≤ yNew := by
  rw [bestObservedMin_snoc hn]; exact min_le_right _ _

/-! ### Ambient BO-SDR and Latent BO-VAE Expected Improvement Step Theorems -/

/-- Any positive-width trimmed RoI in positive dimension `0 < D` contains an unsampled point
outside any finite sample tuple `x : Fin n → EuclideanSpace ℝ (Fin D)`. -/
theorem exists_unsampled_mem_sdrTrimmedBox {D n : ℕ} (hD : 0 < D)
    {domL domU center range : Fin D → ℝ} (hdom_lt : ∀ i, domL i < domU i)
    (hcenter : WithLp.toLp 2 center ∈ hyperbox domL domU) (hrange : ∀ i, 0 < range i)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    ∃ x0 ∈ sdrTrimmedBox domL domU center range, x0 ∉ Set.range x := by
  let a : Fin D → ℝ := fun i ↦ max (domL i) (sdrInitLower (center i) (range i))
  let b : Fin D → ℝ := fun i ↦ min (domU i) (sdrInitUpper (center i) (range i))
  have hab : ∀ i : Fin D, a i < b i := fun i ↦ by
    obtain ⟨hci_lo, hci_hi⟩ := mem_hyperbox.mp hcenter i
    have hri : 0 < range i := hrange i
    have hlt_dom : domL i < domU i := hdom_lt i
    change max (domL i) (sdrInitLower (center i) (range i)) <
      min (domU i) (sdrInitUpper (center i) (range i))
    rw [sdrInitLower_def, sdrInitUpper_def, max_lt_iff]
    exact ⟨lt_min hlt_dom (by linarith), lt_min (by linarith) (by linarith)⟩
  let i0 : Fin D := ⟨0, hD⟩
  have hba0 : 0 < b i0 - a i0 := sub_pos.mpr (hab i0)
  let g : Fin (n + 1) → EuclideanSpace ℝ (Fin D) := fun m ↦
    WithLp.toLp 2 (Function.update a i0 (a i0 + ((m : ℝ) / ((n : ℝ) + 1)) * (b i0 - a i0)))
  have hg_mem : ∀ m, g m ∈ sdrTrimmedBox domL domU center range := fun m ↦ by
    rw [mem_sdrTrimmedBox]; intro i
    by_cases hi : i = i0
    · subst hi
      have hm_lt : (m : ℝ) < (n : ℝ) + 1 := by exact_mod_cast m.2
      have hdiv0 : 0 ≤ (m : ℝ) / ((n : ℝ) + 1) := by positivity
      have hdiv1 : (m : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr hm_lt.le
      simp only [g, Function.update_self]
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [g, Function.update_of_ne hi]
      exact ⟨le_rfl, (hab i).le⟩
  have hg_inj : Function.Injective g := fun m1 m2 hm ↦ by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v i0) hm
    simp only [g, Function.update_self, add_right_inj, mul_eq_mul_right_iff] at hcoord
    have hdiv := hcoord.resolve_right hba0.ne'
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff hn_ne hn_ne, mul_left_inj' hn_ne] at hdiv
    exact Fin.ext (Nat.cast_injective hdiv)
  by_contra hnone; push Not at hnone
  choose φ hφ using fun m ↦ hnone (g m) (hg_mem m)
  have hφ_inj : Function.Injective φ := fun m1 m2 heq ↦
    hg_inj ((hφ m1).symm.trans ((congrArg x heq).trans (hφ m2)))
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  simp only [Fintype.card_fin] at hcard; omega

/-- **Ambient BO-SDR Step Theorem**: given distinct ambient observations `x : Fin n → ℝ^D`
(`0 < n`), continuous prior mean `m0`, Matérn-$5/2$ hyperparameters `0 < σSq`, `0 < ℓ`, and a
trimmed RoI `sdrTrimmedBox domL domU center range` containing at least one unsampled point, there
exists an Expected Improvement maximizer `xNext` in the trimmed RoI that remains feasible in
`hyperbox domL domU`, is strictly novel (`Fin.snoc x xNext` injective with positive-definite
updated GP covariance matrix), and preserves monotone best observed objective values. -/
theorem exists_boSdr_next_iterate {D n : ℕ} (hn : 0 < n) {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) {m0 : EuclideanSpace ℝ (Fin D) → ℝ} (hm0 : Continuous m0)
    {domL domU center range : Fin D → ℝ}
    (hunsamp : ∃ x0 ∈ sdrTrimmedBox domL domU center range, x0 ∉ Set.range x) :
    ∃ xNext ∈ sdrTrimmedBox domL domU center range,
      IsMaxOn (gpExpectedImprovementMin σSq ℓ m0 x (fun i ↦ f (x i))
        (bestObservedMin hn fun i ↦ f (x i))) (sdrTrimmedBox domL domU center range) xNext ∧
      xNext ∈ hyperbox domL domU ∧ xNext ∉ Set.range x ∧ Function.Injective (Fin.snoc x xNext) ∧
      (gpCovMatrix σSq ℓ (Fin.snoc x xNext)).PosDef ∧
      bestObservedMin (Nat.succ_pos n) (Fin.snoc (fun i ↦ f (x i)) (f xNext)) ≤
        bestObservedMin hn (fun i ↦ f (x i)) := by
  obtain ⟨xNext, hxNext_mem, hmax, hnotMem, hsnoc_inj⟩ :=
    exists_novel_maximizer_gpExpectedImprovementMin hσ hℓ hx hm0
      (bestObservedMin_le hn fun i ↦ f (x i))
      (isCompact_sdrTrimmedBox domL domU center range) hunsamp
  exact ⟨xNext, hxNext_mem, hmax, sdrTrimmedBox_subset_domain domL domU center range hxNext_mem,
    hnotMem, hsnoc_inj, posDef_gpCovMatrix hσ hℓ hsnoc_inj,
    bestObservedMin_snoc_le hn (fun i ↦ f (x i)) (f xNext)⟩

/-- Unconditional ambient BO-SDR step when `0 < D`, `domL i < domU i`, `center` is feasible, and
`0 < range i` coordinatewise. -/
theorem exists_boSdr_next_iterate_of_pos_range {D n : ℕ} (hD : 0 < D) (hn : 0 < n) {σSq ℓ : ℝ}
    (hσ : 0 < σSq) (hℓ : 0 < ℓ) {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) {m0 : EuclideanSpace ℝ (Fin D) → ℝ} (hm0 : Continuous m0)
    {domL domU center range : Fin D → ℝ} (hdom_lt : ∀ i, domL i < domU i)
    (hcenter : WithLp.toLp 2 center ∈ hyperbox domL domU) (hrange : ∀ i, 0 < range i) :
    WithLp.toLp 2 center ∈ sdrTrimmedBox domL domU center range ∧
    ∃ xNext ∈ sdrTrimmedBox domL domU center range,
      IsMaxOn (gpExpectedImprovementMin σSq ℓ m0 x (fun i ↦ f (x i))
        (bestObservedMin hn fun i ↦ f (x i))) (sdrTrimmedBox domL domU center range) xNext ∧
      xNext ∈ hyperbox domL domU ∧ xNext ∉ Set.range x ∧ Function.Injective (Fin.snoc x xNext) ∧
      (gpCovMatrix σSq ℓ (Fin.snoc x xNext)).PosDef ∧
      bestObservedMin (Nat.succ_pos n) (Fin.snoc (fun i ↦ f (x i)) (f xNext)) ≤
        bestObservedMin hn (fun i ↦ f (x i)) :=
  ⟨center_mem_sdrTrimmedBox hcenter fun i ↦ (hrange i).le,
    exists_boSdr_next_iterate hn hσ hℓ hx f hm0
      (exists_unsampled_mem_sdrTrimmedBox hD hdom_lt hcenter hrange x)⟩

/-- Posterior mean encoding $z(x) = \mathbb{E}_{z \sim \mathcal{N}(\mu(x), \mathrm{diag}(v(x)))}[z]$
mapping an ambient input `x` to its expected latent representation in `EuclideanSpace ℝ (Fin d)`. -/
def latentMeanEncode {X : Type*} {d : ℕ} (μEnc : X → EuclideanSpace ℝ (Fin d))
    (vEnc : X → Fin d → ℝ≥0) (x : X) : EuclideanSpace ℝ (Fin d) :=
  ∫ z, z ∂(diagGaussianEuclidean (μEnc x) (vEnc x))

/-- Definitional formula for `latentMeanEncode`. -/
theorem latentMeanEncode_def {X : Type*} {d : ℕ} (μEnc : X → EuclideanSpace ℝ (Fin d))
    (vEnc : X → Fin d → ℝ≥0) (x : X) :
    latentMeanEncode μEnc vEnc x = ∫ z, z ∂(diagGaussianEuclidean (μEnc x) (vEnc x)) := by rfl

/-- Exact evaluation `latentMeanEncode μEnc vEnc x = μEnc x` of the Gaussian encoder expectation. -/
@[simp, grind =] theorem latentMeanEncode_eq {X : Type*} {d : ℕ}
    (μEnc : X → EuclideanSpace ℝ (Fin d)) (vEnc : X → Fin d → ℝ≥0) (x : X) :
    latentMeanEncode μEnc vEnc x = μEnc x := by
  rw [latentMeanEncode_def]; exact integral_id_diagGaussianEuclidean (μEnc x) (vEnc x)

/-- **Latent BO-VAE Step Theorem**: given ambient points `x : Fin n → ℝ^D` (`0 < n`) whose
mean-encoded latent points `zEnc i = latentMeanEncode μEnc vEnc (x i)` are pairwise distinct in
`ℝ^d`, continuous latent prior mean `m0`, Matérn-$5/2$ hyperparameters `0 < σSq`, `0 < ℓ`, a
latent RoI `sdrTrimmedBox zL zU zCenter zRange` with an unsampled latent point, and a probability
decoder `dec` supported on `hyperbox domL domU`, there exist a novel latent Expected Improvement
maximizer `zHat` and a feasible decoded ambient sample `xHat ∈ hyperbox domL domU` preserving
positive-definite latent GP covariance and monotone best observed values. -/
theorem exists_boVae_next_latent_iterate {D d n : ℕ} (hn : 0 < n) {σSq ℓ : ℝ} (hσ : 0 < σSq)
    (hℓ : 0 < ℓ) (x : Fin n → EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (μEnc : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (vEnc : EuclideanSpace ℝ (Fin D) → Fin d → ℝ≥0)
    (hz_inj : Function.Injective (fun i ↦ latentMeanEncode μEnc vEnc (x i)))
    {m0 : EuclideanSpace ℝ (Fin d) → ℝ} (hm0 : Continuous m0) {zL zU zCenter zRange : Fin d → ℝ}
    (hunsamp : ∃ z0 ∈ sdrTrimmedBox zL zU zCenter zRange,
      z0 ∉ Set.range (fun i ↦ latentMeanEncode μEnc vEnc (x i)))
    (dec : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin D)))
    [∀ z, IsProbabilityMeasure (dec z)] {domL domU : Fin D → ℝ}
    (hdec_supp : ∀ z ∈ hyperbox zL zU, dec z (hyperbox domL domU)ᶜ = 0) :
    let zEnc : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ latentMeanEncode μEnc vEnc (x i)
    (∀ i, zEnc i = μEnc (x i)) ∧
    ∃ zHat ∈ sdrTrimmedBox zL zU zCenter zRange, zHat ∈ hyperbox zL zU ∧
      IsMaxOn (gpExpectedImprovementMin σSq ℓ m0 zEnc (fun i ↦ f (x i))
        (bestObservedMin hn fun i ↦ f (x i))) (sdrTrimmedBox zL zU zCenter zRange) zHat ∧
      0 < gpExpectedImprovementMin σSq ℓ m0 zEnc (fun i ↦ f (x i))
        (bestObservedMin hn fun i ↦ f (x i)) zHat ∧
      zHat ∉ Set.range zEnc ∧ Function.Injective (Fin.snoc zEnc zHat) ∧
      (gpCovMatrix σSq ℓ (Fin.snoc zEnc zHat)).PosDef ∧
      ∃ xHat ∈ hyperbox domL domU,
        bestObservedMin (Nat.succ_pos n) (Fin.snoc (fun i ↦ f (x i)) (f xHat)) ≤
          bestObservedMin hn (fun i ↦ f (x i)) := by
  let zEnc : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ latentMeanEncode μEnc vEnc (x i)
  refine ⟨fun i ↦ latentMeanEncode_eq μEnc vEnc (x i), ?_⟩
  obtain ⟨zHat, hzHat_mem, hmax, hnotMem, hsnoc_inj⟩ :=
    exists_novel_maximizer_gpExpectedImprovementMin hσ hℓ hz_inj hm0
      (bestObservedMin_le hn fun i ↦ f (x i))
      (isCompact_sdrTrimmedBox zL zU zCenter zRange) hunsamp
  have hzHat_dom : zHat ∈ hyperbox zL zU :=
    sdrTrimmedBox_subset_domain zL zU zCenter zRange hzHat_mem
  have hei_pos := gpExpectedImprovementMin_pos_of_notMem_range hσ hℓ hz_inj m0
    (fun i ↦ f (x i)) (bestObservedMin hn fun i ↦ f (x i)) hnotMem
  obtain ⟨xHat, hxHat_mem⟩ := (ae_iff.mpr (hdec_supp zHat hzHat_dom)).exists
  exact ⟨zHat, hzHat_mem, hzHat_dom, hmax, hei_pos, hnotMem, hsnoc_inj,
    posDef_gpCovMatrix hσ hℓ hsnoc_inj, xHat, hxHat_mem,
    bestObservedMin_snoc_le hn (fun i ↦ f (x i)) (f xHat)⟩

/-- Unconditional latent BO-VAE step when `0 < d`, `zL j < zU j`, `zCenter` is feasible in
`hyperbox zL zU`, and `0 < zRange j` coordinatewise. -/
theorem exists_boVae_next_latent_iterate_of_pos_range {D d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ) (x : Fin n → EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (μEnc : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (vEnc : EuclideanSpace ℝ (Fin D) → Fin d → ℝ≥0)
    (hz_inj : Function.Injective (fun i ↦ latentMeanEncode μEnc vEnc (x i)))
    {m0 : EuclideanSpace ℝ (Fin d) → ℝ} (hm0 : Continuous m0) {zL zU zCenter zRange : Fin d → ℝ}
    (hz_lt : ∀ j, zL j < zU j) (hz_center : WithLp.toLp 2 zCenter ∈ hyperbox zL zU)
    (hz_range : ∀ j, 0 < zRange j)
    (dec : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin D)))
    [∀ z, IsProbabilityMeasure (dec z)] {domL domU : Fin D → ℝ}
    (hdec_supp : ∀ z ∈ hyperbox zL zU, dec z (hyperbox domL domU)ᶜ = 0) :
    let zEnc : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ latentMeanEncode μEnc vEnc (x i)
    WithLp.toLp 2 zCenter ∈ sdrTrimmedBox zL zU zCenter zRange ∧ (∀ i, zEnc i = μEnc (x i)) ∧
    ∃ zHat ∈ sdrTrimmedBox zL zU zCenter zRange, zHat ∈ hyperbox zL zU ∧
      IsMaxOn (gpExpectedImprovementMin σSq ℓ m0 zEnc (fun i ↦ f (x i))
        (bestObservedMin hn fun i ↦ f (x i))) (sdrTrimmedBox zL zU zCenter zRange) zHat ∧
      0 < gpExpectedImprovementMin σSq ℓ m0 zEnc (fun i ↦ f (x i))
        (bestObservedMin hn fun i ↦ f (x i)) zHat ∧
      zHat ∉ Set.range zEnc ∧ Function.Injective (Fin.snoc zEnc zHat) ∧
      (gpCovMatrix σSq ℓ (Fin.snoc zEnc zHat)).PosDef ∧
      ∃ xHat ∈ hyperbox domL domU,
        bestObservedMin (Nat.succ_pos n) (Fin.snoc (fun i ↦ f (x i)) (f xHat)) ≤
          bestObservedMin hn (fun i ↦ f (x i)) :=
  ⟨center_mem_sdrTrimmedBox hz_center fun j ↦ (hz_range j).le,
    exists_boVae_next_latent_iterate hn hσ hℓ x f μEnc vEnc hz_inj hm0
      (exists_unsampled_mem_sdrTrimmedBox hd hz_lt hz_center hz_range _) dec hdec_supp⟩

/-! ### Concrete $100$-Dimensional Ackley / $2$-Dimensional Latent BO-VAE-SDR Instance -/

private lemma ackleyDomain_eq_hyperbox (D : ℕ) :
    ackleyDomain D = hyperbox (fun _ ↦ -30) (fun _ ↦ 30) := rfl

private def hundredDimGaussianLik (x : EuclideanSpace ℝ (Fin 100)) (z : Fin 2 → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ 100 *
    Real.exp (- (∑ i : Fin 100, (z ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ - x i) ^ 2) / 2)

private lemma hundredDimGaussianLik_pos (x : EuclideanSpace ℝ (Fin 100)) (z : Fin 2 → ℝ) :
    0 < hundredDimGaussianLik x z := by rw [hundredDimGaussianLik]; positivity

private lemma integrable_hundredDimGaussianLik (x : EuclideanSpace ℝ (Fin 100)) :
    Integrable (hundredDimGaussianLik x) (stdGaussianLatent 2) := by
  have hterm : ∀ i : Fin 100,
      Continuous (fun z : Fin 2 → ℝ ↦ (z ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ - x i) ^ 2) :=
    fun _ ↦ by fun_prop
  have hsum : Continuous (fun z : Fin 2 → ℝ ↦
      ∑ i : Fin 100, (z ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ - x i) ^ 2) := by fun_prop
  have hcont : Continuous (hundredDimGaussianLik x) := by
    rw [show hundredDimGaussianLik x = fun z : Fin 2 → ℝ ↦
      (Real.sqrt (2 * Real.pi))⁻¹ ^ 100 *
        Real.exp (- (∑ i : Fin 100, (z ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ - x i) ^ 2) / 2) from rfl]
    exact continuous_const.mul (Real.continuous_exp.comp (hsum.neg.div_const 2))
  refine Integrable.of_mem_Icc 0 ((Real.sqrt (2 * Real.pi))⁻¹ ^ 100) hcont.aemeasurable
    (ae_of_all _ fun z ↦ ⟨(hundredDimGaussianLik_pos x z).le, ?_⟩)
  rw [hundredDimGaussianLik]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    sq_nonneg (z ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ - x i)]

private lemma integrable_log_hundredDimGaussianLik (x : EuclideanSpace ℝ (Fin 100))
    (μ : Fin 2 → ℝ) (v : Fin 2 → ℝ≥0) :
    Integrable (fun z ↦ Real.log (hundredDimGaussianLik x z)) (diagGaussianLatent μ v) := by
  have heq : (fun z : Fin 2 → ℝ ↦ Real.log (hundredDimGaussianLik x z)) =
      fun z ↦ Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ 100) -
        (∑ i : Fin 100, (z ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ - x i) ^ 2) / 2 := by
    ext z; rw [hundredDimGaussianLik, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp]; ring
  rw [heq]
  refine (integrable_const _).sub ((integrable_finsetSum Finset.univ fun i _ ↦ ?_).div_const 2)
  rw [diagGaussianLatent_def]
  exact (measurePreserving_eval (fun k ↦ gaussianReal (μ k) (v k))
    ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩).integrable_comp_of_integrable
      (InformationTheory.integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) (x i))

/-- **Concrete Intended-Domain Joint Non-Vacuity Theorem** in ambient dimension `D = 100` and
latent dimension `d = 2`: simultaneously instantiates
1. `ackleyFunction` on `ackleyDomain 100 = [-30, 30]^100` with unique global minimum `0` at `0`,
2. the affine domain-normalization bijection onto `[-3, 3]^100` preserving `globalOptimum`,
3. `stdGaussianLatent 2` with a positive diagonal-Gaussian encoder/decoder pair satisfying finite
   KL divergence and exact VAE ELBO decomposition,
4. experimental SDR hyperparameters `(γo, γp, η, t, ξ) = (7 / 10, 1, 9 / 10, 1 / 2, 1)` on initial
   latent box `R^0 = [-5, 5]^2 = sdrRegionBox 0 (fun _ ↦ 10)` and `retrainOuterLoops 350 50 = 7`,
5. a Matérn-$5/2$ GP (`σSq = 1`, `ℓ = 1`) on `2` distinct mean-encoded latent points with
   positive-definite covariance matrix, strictly positive posterior variance and Expected
   Improvement off the training set, and a feasible novel latent EI maximizer `zHat ∈ [-5, 5]^2`.
-/
theorem exists_hundred_dim_ackley_bovae_sdr_instance :
    Continuous (ackleyFunction (D := 100)) ∧ IsCompact (ackleyDomain 100) ∧
    globalOptimum ackleyFunction (ackleyDomain 100) = 0 ∧
    (∀ x : EuclideanSpace ℝ (Fin 100), ackleyFunction x = 0 ↔ x = 0) ∧
    Function.Bijective (affineBoxToCube (D := 100) 3 (fun _ ↦ -30) (fun _ ↦ 30)) ∧
    affineBoxToCube (D := 100) 3 (fun _ ↦ -30) (fun _ ↦ 30) '' ackleyDomain 100 =
      hyperbox (fun _ ↦ -3) (fun _ ↦ 3) ∧
    globalOptimum (ackleyFunction ∘ affineCubeToBox (D := 100) 3 (fun _ ↦ -30) (fun _ ↦ 30))
      (hyperbox (fun _ ↦ -3) (fun _ ↦ 3)) = 0 ∧
    sdrRegionBox (0 : Fin 2 → ℝ) (fun _ ↦ 10) = hyperbox (fun _ : Fin 2 ↦ -5) (fun _ ↦ 5) ∧
    retrainOuterLoops 350 50 = 7 ∧
    sdrPeriodicRangeUpdate 1 0 (1 / 2) (9 / 10) 1 (7 / 10) 1 (-1) 10 = 7 ∧
    sdrPeriodicRangeUpdate 1 0 (1 / 2) (9 / 10) 1 (7 / 10) 0 0 10 = 9 ∧
    ∃ (μEnc : EuclideanSpace ℝ (Fin 100) → EuclideanSpace ℝ (Fin 2))
      (vEnc : EuclideanSpace ℝ (Fin 100) → Fin 2 → ℝ≥0)
      (lik : EuclideanSpace ℝ (Fin 100) → (Fin 2 → ℝ) → ℝ)
      (xTrain : Fin 2 → EuclideanSpace ℝ (Fin 100)) (zQuery zHat : EuclideanSpace ℝ (Fin 2)),
      let zTrain : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ latentMeanEncode μEnc vEnc (xTrain i)
      let yTrain : Fin 2 → ℝ := fun i ↦ ackleyFunction (xTrain i)
      (∀ x j, vEnc x j ≠ 0) ∧
      (∀ x, InformationTheory.klDiv (diagGaussianLatent (μEnc x).ofLp (vEnc x))
        (stdGaussianLatent 2) ≠ ⊤) ∧
      (∀ x, vaeElbo (stdGaussianLatent 2) lik (diagGaussianLatent (μEnc x).ofLp (vEnc x)) x =
        Real.log (vaeMarginalLik (stdGaussianLatent 2) lik x) -
          (InformationTheory.klDiv (diagGaussianLatent (μEnc x).ofLp (vEnc x))
            (vaeBayesPosterior (stdGaussianLatent 2) lik x)).toReal) ∧
      (∀ i, xTrain i ∈ ackleyDomain 100) ∧
      (∀ i, zTrain i ∈ sdrRegionBox (0 : Fin 2 → ℝ) (fun _ ↦ 10)) ∧
      Function.Injective zTrain ∧ (gpCovMatrix 1 1 zTrain).PosDef ∧
      zQuery ∈ sdrRegionBox (0 : Fin 2 → ℝ) (fun _ ↦ 10) ∧ zQuery ∉ Set.range zTrain ∧
      0 < gpPosteriorVar 1 1 zTrain zQuery ∧
      0 < gpExpectedImprovementMin 1 1 (fun _ ↦ 0) zTrain yTrain
        (bestObservedMin two_pos yTrain) zQuery ∧
      zHat ∈ hyperbox (fun _ : Fin 2 ↦ -5) (fun _ ↦ 5) ∧
      IsMaxOn (gpExpectedImprovementMin 1 1 (fun _ ↦ 0) zTrain yTrain
        (bestObservedMin two_pos yTrain)) (sdrRegionBox (0 : Fin 2 → ℝ) (fun _ ↦ 10)) zHat ∧
      zHat ∉ Set.range zTrain ∧ Function.Injective (Fin.snoc zTrain zHat) ∧
      (gpCovMatrix 1 1 (Fin.snoc zTrain zHat)).PosDef := by
  have h100 : 0 < 100 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hlu30 : ∀ _ : Fin 100, (-30 : ℝ) < 30 := fun _ ↦ by norm_num
  have hack_dom : ackleyDomain 100 = hyperbox (fun _ ↦ -30) (fun _ ↦ 30) :=
    ackleyDomain_eq_hyperbox 100
  have hack_opt : globalOptimum ackleyFunction (ackleyDomain 100) = 0 := by
    rw [globalOptimum_def, sInf_ackleyFunction_eq_zero h100]
  have hsdr_box :
      sdrRegionBox (0 : Fin 2 → ℝ) (fun _ ↦ 10) = hyperbox (fun _ : Fin 2 ↦ -5) (fun _ ↦ 5) := by
    simpa [show (2 : ℝ) * 5 = 10 by norm_num] using sdrRegionBox_zero_const 2 5
  have hsdr_osc : sdrPeriodicRangeUpdate 1 0 (1 / 2) (9 / 10) 1 (7 / 10) 1 (-1) 10 = 7 := by
    rw [sdrPeriodicRangeUpdate_def, ite_eq_left ⟨one_ne_zero, rfl, by norm_num⟩,
      sdrOscillation_def, show (-1 : ℝ) * 1 = -1 by ring, sdrNormOscillation_neg_one,
      sdrContractionParam_neg_one, sdrNextRange_def, sdrContractionRate_neg_one]; norm_num
  have hsdr_stat : sdrPeriodicRangeUpdate 1 0 (1 / 2) (9 / 10) 1 (7 / 10) 0 0 10 = 9 := by
    rw [sdrPeriodicRangeUpdate_def, ite_eq_left ⟨one_ne_zero, rfl, by norm_num⟩,
      sdrNextRange_zero]; norm_num
  refine ⟨continuous_ackleyFunction, hack_dom ▸ isCompact_hyperbox _ _, hack_opt,
    ackleyFunction_eq_zero_iff h100, bijective_affineBoxToCube h3.ne' hlu30,
    hack_dom ▸ image_affineBoxToCube_hyperbox h3 hlu30,
    (globalOptimum_comp_affineCubeToBox h3 hlu30 ackleyFunction).trans (hack_dom ▸ hack_opt),
    hsdr_box, retrainOuterLoops_benchmark, hsdr_osc, hsdr_stat, ?_⟩
  let μEnc : EuclideanSpace ℝ (Fin 100) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0 / 10, x 1 / 10]
  let vEnc : EuclideanSpace ℝ (Fin 100) → Fin 2 → ℝ≥0 := fun _ _ ↦ 1
  let xTrain : Fin 2 → EuclideanSpace ℝ (Fin 100) :=
    ![0, WithLp.toLp 2 (fun _ : Fin 100 ↦ (10 : ℝ))]
  let zQuery : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hv_ne : ∀ x j, vEnc x j ≠ 0 := fun _ _ ↦ one_ne_zero
  have hkl_ne : ∀ x, InformationTheory.klDiv (diagGaussianLatent (μEnc x).ofLp (vEnc x))
      (stdGaussianLatent 2) ≠ ⊤ :=
    fun x ↦ klDiv_diagGaussianLatent_std_ne_top (μEnc x).ofLp (hv_ne x)
  have helbo : ∀ x,
      vaeElbo (stdGaussianLatent 2) hundredDimGaussianLik
        (diagGaussianLatent (μEnc x).ofLp (vEnc x)) x =
      Real.log (vaeMarginalLik (stdGaussianLatent 2) hundredDimGaussianLik x) -
        (InformationTheory.klDiv (diagGaussianLatent (μEnc x).ofLp (vEnc x))
          (vaeBayesPosterior (stdGaussianLatent 2) hundredDimGaussianLik x)).toReal :=
    fun x ↦ vaeElbo_eq_log_marginal_sub_klDiv (stdGaussianLatent 2) (hundredDimGaussianLik_pos x)
      (integrable_hundredDimGaussianLik x) (hkl_ne x)
      (integrable_log_hundredDimGaussianLik x (μEnc x).ofLp (vEnc x))
  have hx_dom : ∀ i : Fin 2, xTrain i ∈ ackleyDomain 100 := fun i ↦ by
    rw [hack_dom, mem_hyperbox]; intro m; fin_cases i <;> (simp only [xTrain]; norm_num)
  have hz_mem : ∀ i : Fin 2,
      latentMeanEncode μEnc vEnc (xTrain i) ∈ sdrRegionBox (0 : Fin 2 → ℝ) (fun _ ↦ 10) :=
    fun i ↦ by
      rw [latentMeanEncode_eq, hsdr_box, mem_hyperbox]; intro j
      fin_cases i <;> fin_cases j <;> (dsimp [μEnc, xTrain]; norm_num)
  have hz_inj : Function.Injective (fun i ↦ latentMeanEncode μEnc vEnc (xTrain i)) := by
    intro i1 i2 heq; simp only [latentMeanEncode_eq] at heq
    fin_cases i1 <;> fin_cases i2
    · rfl
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq; simp [μEnc, xTrain] at h0
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq; simp [μEnc, xTrain] at h0
    · rfl
  have hzQ_mem : zQuery ∈ sdrRegionBox (0 : Fin 2 → ℝ) (fun _ ↦ 10) := by
    rw [hsdr_box, mem_hyperbox]; intro j; fin_cases j <;> (dsimp [zQuery]; norm_num)
  have hzQ_notMem : zQuery ∉ Set.range (fun i ↦ latentMeanEncode μEnc vEnc (xTrain i)) := by
    rintro ⟨i, hi⟩; simp only [latentMeanEncode_eq] at hi
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hi
    fin_cases i <;> simp [μEnc, xTrain, zQuery] at h0
  obtain ⟨zHat, hzHat_mem, hmax, hzHat_notMem, hzHat_snoc⟩ :=
    exists_novel_maximizer_gpExpectedImprovementMin (σSq := 1) (ℓ := 1) zero_lt_one zero_lt_one
      hz_inj (m0 := fun _ ↦ 0) continuous_const
      (bestObservedMin_le two_pos fun i ↦ ackleyFunction (xTrain i))
      (isCompact_sdrRegionBox _ _) ⟨zQuery, hzQ_mem, hzQ_notMem⟩
  exact ⟨μEnc, vEnc, hundredDimGaussianLik, xTrain, zQuery, zHat, hv_ne, hkl_ne, helbo, hx_dom,
    hz_mem, hz_inj, posDef_gpCovMatrix zero_lt_one zero_lt_one hz_inj, hzQ_mem, hzQ_notMem,
    gpPosteriorVar_pos_of_notMem_range zero_lt_one zero_lt_one hz_inj hzQ_notMem,
    gpExpectedImprovementMin_pos_of_notMem_range zero_lt_one zero_lt_one hz_inj _ _ _ hzQ_notMem,
    hsdr_box ▸ hzHat_mem, hmax, hzHat_notMem, hzHat_snoc,
    posDef_gpCovMatrix zero_lt_one zero_lt_one hzHat_snoc⟩

end Papers.arxiv_2412_09183
end
