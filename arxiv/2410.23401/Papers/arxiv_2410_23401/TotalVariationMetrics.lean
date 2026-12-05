module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jon Henshaw, Aviv Gibali, and Thomas Humphries,
"Plug-and-play superiorization", arXiv:2410.23401 (v2), https://arxiv.org/abs/2410.23401.
Original paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smoothed Discrete Total Variation and Image Reconstruction Metrics

This module formalizes the smoothed discrete two-dimensional total variation penalty and the
quantitative image-reconstruction quality metrics from Section 3.1 of Henshaw, Gibali, and
Humphries, *Plug-and-play superiorization* (`arXiv:2410.23401v2`).

Doubly-indexed two-dimensional images of dimensions $(M + 1) \times (N + 1)$ are represented as
functions `Fin (M + 1) → Fin (N + 1) → ℝ`, connected via
`Papers.arxiv_2410_23401.imageEuclidLinearEquiv` to the Hilbert carrier
`EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1))` used by superiorization algorithms.

## Main declarations

- **Smoothed and isotropic 2D total variation**:
  - `Papers.arxiv_2410_23401.smoothedTV`, `Papers.arxiv_2410_23401.smoothedTVEuclid`,
    `Papers.arxiv_2410_23401.isotropicTV`, `Papers.arxiv_2410_23401.imageEuclidLinearEquiv`: the
    $\epsilon$-smoothed discrete 2D total variation, its Euclidean-space counterpart, the
    unsmoothed isotropic total variation ($\epsilon = 0$), and the canonical linear equivalence
    between 2D image arrays and Euclidean image vectors.
  - `Papers.arxiv_2410_23401.smoothedTV_nonneg`, `Papers.arxiv_2410_23401.mul_abs_le_smoothedTV`,
    `Papers.arxiv_2410_23401.smoothedTV_pos`, `Papers.arxiv_2410_23401.smoothedTV_const`,
    `smoothedTV_le_of_const`, `smoothedTV_add_const`:
    nonnegativity, lower bound $M N |\epsilon|$, strict positivity for $M, N > 0$ and
    $\epsilon \neq 0$, constant evaluation, global optimality of constant images, and translation
    invariance.
  - `Papers.arxiv_2410_23401.isotropicTV_le_smoothedTV_le`,
    `Papers.arxiv_2410_23401.tendsto_smoothedTV_isotropicTV`: sandwich estimate
    $\mathrm{TV}_0(x) \le \phi_\epsilon(x) \le \mathrm{TV}_0(x) + M N |\epsilon|$ and convergence
    $\phi_\epsilon(x) \to \mathrm{TV}_0(x)$ as $\epsilon \to 0$.
  - `Papers.arxiv_2410_23401.contDiff_smoothedTVEuclid`,
    `Papers.arxiv_2410_23401.differentiable_smoothedTVEuclid`,
    `Papers.arxiv_2410_23401.convexOn_smoothedTVEuclid`: $C^\infty$ smoothness and everywhere
    differentiability for $\epsilon \neq 0$, and unconditional convexity on `EuclideanSpace ℝ` for
    every $\epsilon \in \mathbb{R}$.
- **Mean squared error and PSNR**:
  - `Papers.arxiv_2410_23401.meanSquaredError`, `Papers.arxiv_2410_23401.maxEntry`,
    `Papers.arxiv_2410_23401.psnr`: sample mean squared error, maximum baseline intensity, and peak
    signal-to-noise ratio.
  - `Papers.arxiv_2410_23401.meanSquaredError_nonneg`,
    `Papers.arxiv_2410_23401.meanSquaredError_comm`,
    `Papers.arxiv_2410_23401.meanSquaredError_eq_zero_iff`,
    `Papers.arxiv_2410_23401.meanSquaredError_pos_iff`,
    `Papers.arxiv_2410_23401.psnr_lt_psnr_of_mse_lt`: metric properties of MSE and strict decreasing
    monotonicity of PSNR with respect to MSE.
- **Structural similarity index (SSIM)**:
  - `Papers.arxiv_2410_23401.imgMean`, `Papers.arxiv_2410_23401.imgVar`,
    `Papers.arxiv_2410_23401.imgCov`, `Papers.arxiv_2410_23401.ssim`: sample image mean, variance,
    covariance, and global SSIM index with stability constants $C_1, C_2$.
  - `Papers.arxiv_2410_23401.imgVar_nonneg`, `Papers.arxiv_2410_23401.imgVar_eq_zero_iff_const`,
    `Papers.arxiv_2410_23401.imgCov_comm`, `Papers.arxiv_2410_23401.imgCov_self`,
    `Papers.arxiv_2410_23401.two_mul_abs_imgCov_le`: moments and Cauchy-Schwarz variance bound
    $2 |\sigma_{xy}| \le \sigma_x^2 + \sigma_y^2$.
  - `Papers.arxiv_2410_23401.ssim_denom_pos`, `Papers.arxiv_2410_23401.ssim_comm`,
    `Papers.arxiv_2410_23401.ssim_self`, `Papers.arxiv_2410_23401.ssim_mem_Ioc_neg_one_one`,
    `Papers.arxiv_2410_23401.ssim_mem_Icc_neg_one_one`, `Papers.arxiv_2410_23401.ssim_eq_one_iff`:
    positivity of the denominator, symmetry, self-similarity, unconditional range in $(-1, 1]$, and
    exact identity characterization $\mathrm{SSIM}(x, y) = 1 \leftrightarrow x = y$ for
    $C_1, C_2 > 0$.
  - `Papers.arxiv_2410_23401.ssim_neg_on_nonneg_images`,
    `Papers.arxiv_2410_23401.ssim_mem_Icc_zero_one_iff_of_nonneg`,
    `Papers.arxiv_2410_23401.ssim_mem_Icc_zero_one_of_cov_nonneg`: explicit nonnegative-image
    counterexample to nonnegativity of SSIM under negative covariance and sharp $[0, 1]$ range
    characterization.
- **Relative error in total variation**:
  - `Papers.arxiv_2410_23401.deltaTVPercent`, `Papers.arxiv_2410_23401.deltaTVPercent_self`,
    `Papers.arxiv_2410_23401.deltaTVPercent_lt_zero_iff`,
    `Papers.arxiv_2410_23401.deltaTVPercent_pos_iff`: relative percentage total-variation error
    $\Delta \mathrm{TV}\%(x, y)$ and its sign characterizations.

## Source correspondence

- `arXiv:2410.23401v2`, Section 3.1:
  - Smoothed 2D discrete total variation (Eq. (15), lines 446–454):
    `Papers.arxiv_2410_23401.smoothedTV`, `Papers.arxiv_2410_23401.smoothedTVEuclid`,
    `Papers.arxiv_2410_23401.isotropicTV`, `Papers.arxiv_2410_23401.contDiff_smoothedTVEuclid`,
    `Papers.arxiv_2410_23401.differentiable_smoothedTVEuclid`,
    `Papers.arxiv_2410_23401.convexOn_smoothedTVEuclid`.
  - Peak signal-to-noise ratio and MSE (Eqs. (17)–(18), lines 461–465):
    `Papers.arxiv_2410_23401.meanSquaredError`, `Papers.arxiv_2410_23401.maxEntry`,
    `Papers.arxiv_2410_23401.psnr`, `Papers.arxiv_2410_23401.psnr_lt_psnr_of_mse_lt`.
  - Structural similarity index (Eq. (19), lines 465–469): `Papers.arxiv_2410_23401.imgMean`,
    `Papers.arxiv_2410_23401.imgVar`, `Papers.arxiv_2410_23401.imgCov`,
    `Papers.arxiv_2410_23401.ssim`, `Papers.arxiv_2410_23401.ssim_mem_Ioc_neg_one_one`,
    `Papers.arxiv_2410_23401.ssim_eq_one_iff`,
    `Papers.arxiv_2410_23401.ssim_neg_on_nonneg_images`,
    `Papers.arxiv_2410_23401.ssim_mem_Icc_zero_one_iff_of_nonneg`.
  - Relative error in total variation (Eq. (20), lines 470–473):
    `Papers.arxiv_2410_23401.deltaTVPercent`, `Papers.arxiv_2410_23401.deltaTVPercent_lt_zero_iff`,
    `Papers.arxiv_2410_23401.deltaTVPercent_pos_iff`.

## Formalization notes

- In `arXiv:2410.23401v2`, Section 3.1 (line 469, immediately following Eq. (19)), the text notes
  that SSIM produces a score between $0$ and $1$. Because the covariance factor
  $2\sigma_{xy} + C_2$ in Eq. (19) can be negative for anti-correlated images even when all pixel
  intensities are nonnegative and $C_1, C_2 > 0$, $\mathrm{SSIM}(x, y)$ can take negative values
  (`Papers.arxiv_2410_23401.ssim_neg_on_nonneg_images` exhibits $x = (1, 0)$, $y = (0, 1)$, and
  $C_1 = C_2 = 1/100$, for which $\mathrm{SSIM}(x, y) = -49/51 < 0$). Unconditionally for
  $C_1, C_2 > 0$, $\mathrm{SSIM}(x, y) \in (-1, 1]$
  (`Papers.arxiv_2410_23401.ssim_mem_Ioc_neg_one_one`), and for pixelwise nonnegative images
  $\mathrm{SSIM}(x, y) \in [0, 1]$ holds if and only if $2\sigma_{xy} + C_2 \ge 0$
  (`Papers.arxiv_2410_23401.ssim_mem_Icc_zero_one_iff_of_nonneg`). Notice also that Eq. (17)
  writes $y_{\max}$ rather than $y_{\max}^2$ inside the logarithm; we formalize
  `Papers.arxiv_2410_23401.psnr` matching Eq. (17) verbatim.
-/

@[expose] public section

namespace Papers.arxiv_2410_23401

/-! ### Smoothed and Isotropic 2D Discrete Total Variation -/

section TotalVariation

/-- Canonical $\mathbb{R}$-linear equivalence identifying the Euclidean image space
`EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1))` with doubly-indexed 2D arrays
`Fin (M + 1) → Fin (N + 1) → ℝ`. -/
noncomputable def imageEuclidLinearEquiv (M N : ℕ) :
    EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1)) ≃ₗ[ℝ] (Fin (M + 1) → Fin (N + 1) → ℝ) where
  toFun x m n := x (m, n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := WithLp.toLp 2 (fun p ↦ y p.1 p.2)
  left_inv x := by
    ext ⟨m, n⟩
    rfl
  right_inv y := by
    ext m n
    rfl

@[simp, grind =]
theorem imageEuclidLinearEquiv_apply {M N : ℕ}
    (x : EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1))) (m : Fin (M + 1)) (n : Fin (N + 1)) :
    imageEuclidLinearEquiv M N x m n = x (m, n) :=
  rfl

@[simp, grind =]
theorem imageEuclidLinearEquiv_symm_apply {M N : ℕ}
    (y : Fin (M + 1) → Fin (N + 1) → ℝ) (p : Fin (M + 1) × Fin (N + 1)) :
    (imageEuclidLinearEquiv M N).symm y p = y p.1 p.2 :=
  rfl

/-- Squared Euclidean norm identity for `imageEuclidLinearEquiv`: the $\ell_2$ norm squared on
`EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1))` equals the sum of squared pixel intensities. -/
theorem norm_imageEuclidLinearEquiv_symm_sq {M N : ℕ} (y : Fin (M + 1) → Fin (N + 1) → ℝ) :
    ‖(imageEuclidLinearEquiv M N).symm y‖ ^ 2 =
      ∑ m : Fin (M + 1), ∑ n : Fin (N + 1), y m n ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  have hnn : 0 ≤ ∑ p : Fin (M + 1) × Fin (N + 1), ‖(imageEuclidLinearEquiv M N).symm y p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sq_sqrt hnn, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [imageEuclidLinearEquiv_symm_apply, Real.norm_eq_abs, sq_abs]

/-- The $\epsilon$-smoothed discrete two-dimensional total variation of an $(M + 1) \times (N + 1)$
image $x$, defined by
$$\phi_\epsilon(x) = \sum_{m=0}^{M-1} \sum_{n=0}^{N-1}
  \sqrt{(x_{m+1,n} - x_{m,n})^2 + (x_{m,n+1} - x_{m,n})^2 + \epsilon^2}.$$ -/
noncomputable def smoothedTV {M N : ℕ} (ϵ : ℝ) (x : Fin (M + 1) → Fin (N + 1) → ℝ) : ℝ :=
  ∑ m : Fin M, ∑ n : Fin N,
    Real.sqrt ((x m.succ n.castSucc - x m.castSucc n.castSucc) ^ 2 +
      (x m.castSucc n.succ - x m.castSucc n.castSucc) ^ 2 + ϵ ^ 2)

theorem smoothedTV_def {M N : ℕ} (ϵ : ℝ) (x : Fin (M + 1) → Fin (N + 1) → ℝ) :
    smoothedTV ϵ x =
      ∑ m : Fin M, ∑ n : Fin N,
        Real.sqrt ((x m.succ n.castSucc - x m.castSucc n.castSucc) ^ 2 +
          (x m.castSucc n.succ - x m.castSucc n.castSucc) ^ 2 + ϵ ^ 2) :=
  rfl

/-- The $\epsilon$-smoothed discrete 2D total variation evaluated on the Euclidean carrier
`EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1))`. -/
noncomputable def smoothedTVEuclid {M N : ℕ} (ϵ : ℝ)
    (x : EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1))) : ℝ :=
  smoothedTV ϵ (fun m n ↦ x (m, n))

theorem smoothedTVEuclid_def {M N : ℕ} (ϵ : ℝ)
    (x : EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1))) :
    smoothedTVEuclid ϵ x = smoothedTV ϵ (fun m n ↦ x (m, n)) :=
  rfl

@[simp, grind =]
theorem smoothedTVEuclid_toLp {M N : ℕ} (ϵ : ℝ) (x : Fin (M + 1) × Fin (N + 1) → ℝ) :
    smoothedTVEuclid ϵ (WithLp.toLp 2 x) = smoothedTV ϵ (fun m n ↦ x (m, n)) :=
  rfl

@[simp, grind =]
theorem smoothedTV_imageEuclidLinearEquiv {M N : ℕ} (ϵ : ℝ)
    (x : EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1))) :
    smoothedTV ϵ (imageEuclidLinearEquiv M N x) = smoothedTVEuclid ϵ x :=
  rfl

@[simp, grind =]
theorem smoothedTVEuclid_imageEuclidLinearEquiv_symm {M N : ℕ} (ϵ : ℝ)
    (y : Fin (M + 1) → Fin (N + 1) → ℝ) :
    smoothedTVEuclid ϵ ((imageEuclidLinearEquiv M N).symm y) = smoothedTV ϵ y :=
  rfl

/-- Unsmoothed isotropic discrete 2D total variation, obtained from `smoothedTV` at $\epsilon = 0$.
-/
noncomputable def isotropicTV {M N : ℕ} (x : Fin (M + 1) → Fin (N + 1) → ℝ) : ℝ :=
  smoothedTV 0 x

theorem isotropicTV_def {M N : ℕ} (x : Fin (M + 1) → Fin (N + 1) → ℝ) :
    isotropicTV x = smoothedTV 0 x :=
  rfl

@[simp, grind =]
theorem smoothedTV_neg_left {M N : ℕ} (ϵ : ℝ) (x : Fin (M + 1) → Fin (N + 1) → ℝ) :
    smoothedTV (-ϵ) x = smoothedTV ϵ x := by
  simp only [smoothedTV_def, neg_sq]

@[simp, grind =]
theorem smoothedTV_abs_left {M N : ℕ} (ϵ : ℝ) (x : Fin (M + 1) → Fin (N + 1) → ℝ) :
    smoothedTV |ϵ| x = smoothedTV ϵ x := by
  simp only [smoothedTV_def, sq_abs]

/-- The $\epsilon$-smoothed discrete 2D total variation is everywhere nonnegative. -/
theorem smoothedTV_nonneg {M N : ℕ} (ϵ : ℝ) (x : Fin (M + 1) → Fin (N + 1) → ℝ) :
    0 ≤ smoothedTV ϵ x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Unsmoothed isotropic 2D total variation is everywhere nonnegative. -/
theorem isotropicTV_nonneg {M N : ℕ} (x : Fin (M + 1) → Fin (N + 1) → ℝ) :
    0 ≤ isotropicTV x :=
  smoothedTV_nonneg 0 x

/-- `smoothedTVEuclid` is everywhere nonnegative. -/
theorem smoothedTVEuclid_nonneg {M N : ℕ} (ϵ : ℝ)
    (x : EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1))) :
    0 ≤ smoothedTVEuclid ϵ x :=
  smoothedTV_nonneg ϵ _

/-- On any $(M + 1) \times (N + 1)$ image $x$, the $\epsilon$-smoothed total variation is bounded
below by $M N |\epsilon|$. -/
theorem mul_abs_le_smoothedTV {M N : ℕ} (ϵ : ℝ) (x : Fin (M + 1) → Fin (N + 1) → ℝ) :
    (M : ℝ) * (N : ℝ) * |ϵ| ≤ smoothedTV ϵ x := by
  have hterm : ∀ (m : Fin M) (n : Fin N),
      |ϵ| ≤ Real.sqrt ((x m.succ n.castSucc - x m.castSucc n.castSucc) ^ 2 +
        (x m.castSucc n.succ - x m.castSucc n.castSucc) ^ 2 + ϵ ^ 2) := by
    intro m n
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have h1 : 0 ≤ (x m.succ n.castSucc - x m.castSucc n.castSucc) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (x m.castSucc n.succ - x m.castSucc n.castSucc) ^ 2 := sq_nonneg _
    linarith
  calc
    (M : ℝ) * (N : ℝ) * |ϵ| = ∑ _m : Fin M, ∑ _n : Fin N, |ϵ| := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ smoothedTV ϵ x :=
      Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ hterm m n

/-- When $M > 0$, $N > 0$, and $\epsilon \neq 0$, `smoothedTV ϵ x` is strictly positive for every
image $x$. -/
theorem smoothedTV_pos {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {ϵ : ℝ} (hϵ : ϵ ≠ 0)
    (x : Fin (M + 1) → Fin (N + 1) → ℝ) :
    0 < smoothedTV ϵ x := by
  have hpos : 0 < (M : ℝ) * (N : ℝ) * |ϵ| :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hN)) (abs_pos.mpr hϵ)
  exact hpos.trans_le (mul_abs_le_smoothedTV ϵ x)

/-- Evaluating `smoothedTV ϵ` on a spatially constant $(M + 1) \times (N + 1)$ image yields
$M N |\epsilon|$. -/
@[simp]
theorem smoothedTV_const {M N : ℕ} (ϵ c : ℝ) :
    smoothedTV (M := M) (N := N) ϵ (fun _ _ ↦ c) = (M : ℝ) * (N : ℝ) * |ϵ| := by
  simp only [smoothedTV_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, zero_add, Real.sqrt_sq_eq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

@[simp]
theorem isotropicTV_const {M N : ℕ} (c : ℝ) :
    isotropicTV (M := M) (N := N) (fun _ _ ↦ c) = 0 := by
  simp only [isotropicTV_def, smoothedTV_const, abs_zero, mul_zero]

/-- Global optimality of spatially constant images: if every pixel of $x$ equals $c$, then
`smoothedTV ϵ x ≤ smoothedTV ϵ y` for every image $y$. -/
theorem smoothedTV_le_of_const {M N : ℕ} {ϵ c : ℝ} {x : Fin (M + 1) → Fin (N + 1) → ℝ}
    (hx : ∀ m n, x m n = c) (y : Fin (M + 1) → Fin (N + 1) → ℝ) :
    smoothedTV ϵ x ≤ smoothedTV ϵ y := by
  have hxeq : x = fun _ _ ↦ c := funext fun m ↦ funext fun n ↦ hx m n
  rw [hxeq, smoothedTV_const]
  exact mul_abs_le_smoothedTV ϵ y

/-- Adding a constant intensity offset $c$ to every pixel leaves `smoothedTV` invariant. -/
@[simp]
theorem smoothedTV_add_const {M N : ℕ} (ϵ : ℝ) (x : Fin (M + 1) → Fin (N + 1) → ℝ) (c : ℝ) :
    smoothedTV ϵ (fun m n ↦ x m n + c) = smoothedTV ϵ x := by
  simp only [smoothedTV_def, add_sub_add_right_eq_sub]

@[simp]
theorem isotropicTV_add_const {M N : ℕ} (x : Fin (M + 1) → Fin (N + 1) → ℝ) (c : ℝ) :
    isotropicTV (fun m n ↦ x m n + c) = isotropicTV x :=
  smoothedTV_add_const 0 x c

/-- Sandwich bounds comparing smoothed total variation with isotropic total variation:
$$\mathrm{isotropicTV}(x) \le \mathrm{smoothedTV}_\epsilon(x)
  \le \mathrm{isotropicTV}(x) + M N |\epsilon|.$$ -/
theorem isotropicTV_le_smoothedTV_le {M N : ℕ} (ϵ : ℝ) (x : Fin (M + 1) → Fin (N + 1) → ℝ) :
    isotropicTV x ≤ smoothedTV ϵ x ∧
      smoothedTV ϵ x ≤ isotropicTV x + (M : ℝ) * (N : ℝ) * |ϵ| := by
  constructor
  · rw [isotropicTV_def, smoothedTV_def, smoothedTV_def]
    refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ Real.sqrt_le_sqrt ?_
    have hε : 0 ≤ ϵ ^ 2 := sq_nonneg ϵ
    linarith
  · have hupper : ∀ (m : Fin M) (n : Fin N),
        Real.sqrt ((x m.succ n.castSucc - x m.castSucc n.castSucc) ^ 2 +
          (x m.castSucc n.succ - x m.castSucc n.castSucc) ^ 2 + ϵ ^ 2) ≤
        Real.sqrt ((x m.succ n.castSucc - x m.castSucc n.castSucc) ^ 2 +
          (x m.castSucc n.succ - x m.castSucc n.castSucc) ^ 2 + 0 ^ 2) + |ϵ| := by
      intro m n
      set A : ℝ := (x m.succ n.castSucc - x m.castSucc n.castSucc) ^ 2 +
        (x m.castSucc n.succ - x m.castSucc n.castSucc) ^ 2
      have hA : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have h0 : A + 0 ^ 2 = A := by ring
      rw [h0]
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg A) (abs_nonneg ϵ), ?_⟩
      have hmul : 0 ≤ 2 * Real.sqrt A * |ϵ| := by positivity
      calc
        A + ϵ ^ 2 ≤ A + 2 * Real.sqrt A * |ϵ| + |ϵ| ^ 2 := by
          rw [sq_abs]
          linarith
        _ = (Real.sqrt A) ^ 2 + 2 * Real.sqrt A * |ϵ| + |ϵ| ^ 2 := by
          rw [Real.sq_sqrt hA]
        _ = (Real.sqrt A + |ϵ|) ^ 2 := by ring
    calc
      smoothedTV ϵ x ≤ ∑ m : Fin M, ∑ n : Fin N,
          (Real.sqrt ((x m.succ n.castSucc - x m.castSucc n.castSucc) ^ 2 +
            (x m.castSucc n.succ - x m.castSucc n.castSucc) ^ 2 + 0 ^ 2) + |ϵ|) :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ hupper m n
      _ = isotropicTV x + (M : ℝ) * (N : ℝ) * |ϵ| := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, isotropicTV_def, smoothedTV_def]
        ring

/-- As the smoothing parameter $\epsilon \to 0$, `smoothedTV ϵ x` converges to `isotropicTV x`. -/
theorem tendsto_smoothedTV_isotropicTV {M N : ℕ} (x : Fin (M + 1) → Fin (N + 1) → ℝ) :
    Filter.Tendsto (fun ϵ ↦ smoothedTV ϵ x) (nhds 0) (nhds (isotropicTV x)) := by
  have hup : Filter.Tendsto (fun ϵ : ℝ ↦ isotropicTV x + (M : ℝ) * (N : ℝ) * |ϵ|)
      (nhds 0) (nhds (isotropicTV x)) := by
    have hcont : Continuous (fun ϵ : ℝ ↦ isotropicTV x + (M : ℝ) * (N : ℝ) * |ϵ|) :=
      continuous_const.add (continuous_const.mul continuous_abs)
    simpa only [abs_zero, mul_zero, add_zero] using hcont.tendsto 0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun ϵ ↦ (isotropicTV_le_smoothedTV_le ϵ x).1)
    (fun ϵ ↦ (isotropicTV_le_smoothedTV_le ϵ x).2)

/-- For every nonzero smoothing parameter $\epsilon \neq 0$, `smoothedTVEuclid ϵ` is $C^\infty$
smooth on `EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1))`. -/
theorem contDiff_smoothedTVEuclid {M N : ℕ} {ϵ : ℝ} (hϵ : ϵ ≠ 0) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (smoothedTVEuclid (M := M) (N := N) ϵ) := by
  have hcoord : ∀ p : Fin (M + 1) × Fin (N + 1),
      ContDiff ℝ (⊤ : WithTop ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1)) ↦ x p) :=
    fun p ↦ (EuclideanSpace.proj (𝕜 := ℝ) p).contDiff
  have hterm : ∀ (m : Fin M) (n : Fin N),
      ContDiff ℝ (⊤ : WithTop ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1)) ↦
          Real.sqrt ((x (m.succ, n.castSucc) - x (m.castSucc, n.castSucc)) ^ 2 +
            (x (m.castSucc, n.succ) - x (m.castSucc, n.castSucc)) ^ 2 + ϵ ^ 2)) := by
    intro m n
    have hquad : ContDiff ℝ (⊤ : WithTop ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1)) ↦
          (x (m.succ, n.castSucc) - x (m.castSucc, n.castSucc)) ^ 2 +
            (x (m.castSucc, n.succ) - x (m.castSucc, n.castSucc)) ^ 2 + ϵ ^ 2) :=
      (((hcoord (m.succ, n.castSucc)).sub (hcoord (m.castSucc, n.castSucc))).pow 2).add
        (((hcoord (m.castSucc, n.succ)).sub (hcoord (m.castSucc, n.castSucc))).pow 2)
        |>.add contDiff_const
    refine hquad.sqrt fun x ↦ ne_of_gt ?_
    have hε2 : 0 < ϵ ^ 2 := sq_pos_of_ne_zero hϵ
    have h1 : 0 ≤ (x (m.succ, n.castSucc) - x (m.castSucc, n.castSucc)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (x (m.castSucc, n.succ) - x (m.castSucc, n.castSucc)) ^ 2 := sq_nonneg _
    linarith
  have hsum : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1)) ↦
        ∑ m : Fin M, ∑ n : Fin N,
          Real.sqrt ((x (m.succ, n.castSucc) - x (m.castSucc, n.castSucc)) ^ 2 +
            (x (m.castSucc, n.succ) - x (m.castSucc, n.castSucc)) ^ 2 + ϵ ^ 2)) :=
    ContDiff.sum fun m _ ↦ ContDiff.sum fun n _ ↦ hterm m n
  exact hsum

/-- For every nonzero smoothing parameter $\epsilon \neq 0$, `smoothedTVEuclid ϵ` is differentiable
everywhere on `EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1))`. -/
theorem differentiable_smoothedTVEuclid {M N : ℕ} {ϵ : ℝ} (hϵ : ϵ ≠ 0) :
    Differentiable ℝ (smoothedTVEuclid (M := M) (N := N) ϵ) :=
  (contDiff_smoothedTVEuclid hϵ).differentiable (by simp)

/-- For every $\epsilon \in \mathbb{R}$ (including $\epsilon = 0$), `smoothedTVEuclid ϵ` is convex
on `Set.univ` in `EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1))`. -/
theorem convexOn_smoothedTVEuclid {M N : ℕ} (ϵ : ℝ) :
    ConvexOn ℝ Set.univ (smoothedTVEuclid (M := M) (N := N) ϵ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, smoothedTVEuclid_def, smoothedTV_def, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
  let v : EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1)) → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ WithLp.toLp 2
      ![z (m.succ, n.castSucc) - z (m.castSucc, n.castSucc),
        z (m.castSucc, n.succ) - z (m.castSucc, n.castSucc),
        ϵ]
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin (M + 1) × Fin (N + 1)),
      Real.sqrt ((z (m.succ, n.castSucc) - z (m.castSucc, n.castSucc)) ^ 2 +
        (z (m.castSucc, n.succ) - z (m.castSucc, n.castSucc)) ^ 2 + ϵ ^ 2) = ‖v z‖ := by
    intro z
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
  have hcomb : v (a • x + b • y) = a • v x + b • v y := by
    ext i
    fin_cases i
    · simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
        Matrix.cons_val_zero]
      ring
    · simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    · simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      linear_combination -ϵ * hab
  rw [hnorm (a • x + b • y), hnorm x, hnorm y, hcomb]
  calc
    ‖a • v x + b • v y‖ ≤ ‖a • v x‖ + ‖b • v y‖ := norm_add_le _ _
    _ = a * ‖v x‖ + b * ‖v y‖ := by
      rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]

end TotalVariation

/-! ### Mean Squared Error and Peak Signal-to-Noise Ratio -/

section MSEAndPSNR

variable {ι : Type*} [Fintype ι]

/-- Sample mean squared error between images $x$ and $y$ indexed by $\iota$:
$$\mathrm{MSE}(x, y) = \frac{1}{|\iota|} \sum_{j \in \iota} (x_j - y_j)^2.$$ -/
noncomputable def meanSquaredError (x y : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (x j - y j) ^ 2

theorem meanSquaredError_def (x y : ι → ℝ) :
    meanSquaredError x y = (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (x j - y j) ^ 2 :=
  rfl

@[simp, grind =]
theorem meanSquaredError_self (x : ι → ℝ) : meanSquaredError x x = 0 := by
  simp only [meanSquaredError_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, mul_zero]

/-- `meanSquaredError` is everywhere nonnegative. -/
theorem meanSquaredError_nonneg (x y : ι → ℝ) : 0 ≤ meanSquaredError x y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `meanSquaredError` is symmetric in its two image arguments. -/
theorem meanSquaredError_comm (x y : ι → ℝ) : meanSquaredError x y = meanSquaredError y x := by
  simp only [meanSquaredError_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Over a nonempty finite index type, `meanSquaredError x y = 0` holds if and only if $x = y$. -/
@[simp, grind =]
theorem meanSquaredError_eq_zero_iff [Nonempty ι] {x y : ι → ℝ} :
    meanSquaredError x y = 0 ↔ x = y := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [meanSquaredError_def, mul_eq_zero, inv_eq_zero, or_iff_right hcard.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j - y j))]
  simp only [Finset.mem_univ, sq_eq_zero_iff, sub_eq_zero, true_implies, funext_iff]

/-- Over a nonempty finite index type, `0 < meanSquaredError x y` holds if and only if $x \neq y$.
-/
theorem meanSquaredError_pos_iff [Nonempty ι] {x y : ι → ℝ} :
    0 < meanSquaredError x y ↔ x ≠ y :=
  (meanSquaredError_nonneg x y).lt_iff_ne'.trans meanSquaredError_eq_zero_iff.not

/-- Maximum pixel entry $y_{\max} = \max_{j \in \iota} y_j$ of an image $y$ over a nonempty finite
index type $\iota$. -/
noncomputable def maxEntry [Nonempty ι] (y : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty y

theorem maxEntry_def [Nonempty ι] (y : ι → ℝ) :
    maxEntry y = Finset.univ.sup' Finset.univ_nonempty y :=
  rfl

/-- Every pixel intensity `y j` is bounded above by `maxEntry y`. -/
theorem le_maxEntry [Nonempty ι] (y : ι → ℝ) (j : ι) : y j ≤ maxEntry y :=
  Finset.le_sup' y (Finset.mem_univ j)

@[simp]
theorem maxEntry_const [Nonempty ι] (c : ℝ) : maxEntry (fun _ : ι ↦ c) = c := by
  simp only [maxEntry_def, Finset.sup'_const]

/-- Peak signal-to-noise ratio of a reconstructed image $x$ relative to a baseline image $y$,
defined by
$$\mathrm{PSNR}(x, y) = 10 \log_{10}\!\left(\frac{y_{\max}}{\mathrm{MSE}(x, y)}\right).$$ -/
noncomputable def psnr [Nonempty ι] (x y : ι → ℝ) : ℝ :=
  10 * Real.logb 10 (maxEntry y / meanSquaredError x y)

theorem psnr_def [Nonempty ι] (x y : ι → ℝ) :
    psnr x y = 10 * Real.logb 10 (maxEntry y / meanSquaredError x y) :=
  rfl

/-- Strict decreasing monotonicity of PSNR with respect to MSE: when $y_{\max} > 0$, $x_1 \neq y$,
and $\mathrm{MSE}(x_1, y) < \mathrm{MSE}(x_2, y)$, the reconstruction $x_1$ achieves a strictly
larger PSNR than $x_2$. -/
theorem psnr_lt_psnr_of_mse_lt [Nonempty ι] {x₁ x₂ y : ι → ℝ} (hy : 0 < maxEntry y)
    (hx₁ : x₁ ≠ y) (hmse : meanSquaredError x₁ y < meanSquaredError x₂ y) :
    psnr x₂ y < psnr x₁ y := by
  have hm₁ : 0 < meanSquaredError x₁ y := meanSquaredError_pos_iff.mpr hx₁
  have hm₂ : 0 < meanSquaredError x₂ y := hm₁.trans hmse
  have hdiv_pos : 0 < maxEntry y / meanSquaredError x₂ y := div_pos hy hm₂
  have hdiv_lt : maxEntry y / meanSquaredError x₂ y < maxEntry y / meanSquaredError x₁ y :=
    div_lt_div_of_pos_left hy hm₁ hmse
  have hlog : Real.logb 10 (maxEntry y / meanSquaredError x₂ y) <
      Real.logb 10 (maxEntry y / meanSquaredError x₁ y) :=
    Real.logb_lt_logb (by norm_num) hdiv_pos hdiv_lt
  rw [psnr_def, psnr_def]
  linarith

end MSEAndPSNR

/-! ### Structural Similarity Index (SSIM), Counterexample, and Sharp Range -/

section SSIM

variable {ι : Type*} [Fintype ι]

/-- Sample mean intensity $\mu_x = \frac{1}{|\iota|} \sum_{j \in \iota} x_j$ of an image $x$. -/
noncomputable def imgMean (x : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, x j

theorem imgMean_def (x : ι → ℝ) :
    imgMean x = (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, x j :=
  rfl

@[simp]
theorem imgMean_const [Nonempty ι] (c : ℝ) : imgMean (fun _ : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [imgMean_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hcard c

/-- The sample mean intensity of a pixelwise nonnegative image is nonnegative. -/
theorem imgMean_nonneg {x : ι → ℝ} (hx : ∀ j, 0 ≤ x j) : 0 ≤ imgMean x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ ↦ hx j)

/-- Sample variance $\sigma_x^2 = \frac{1}{|\iota|} \sum_{j \in \iota} (x_j - \mu_x)^2$ of an image
$x$. -/
noncomputable def imgVar (x : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (x j - imgMean x) ^ 2

theorem imgVar_def (x : ι → ℝ) :
    imgVar x = (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (x j - imgMean x) ^ 2 :=
  rfl

/-- Sample image variance is everywhere nonnegative. -/
theorem imgVar_nonneg (x : ι → ℝ) : 0 ≤ imgVar x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
theorem imgVar_const [Nonempty ι] (c : ℝ) : imgVar (fun _ : ι ↦ c) = 0 := by
  simp only [imgVar_def, imgMean_const, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, mul_zero]

/-- Over a nonempty finite index type, `imgVar x = 0` holds if and only if $x$ is spatially
constant. -/
theorem imgVar_eq_zero_iff_const [Nonempty ι] {x : ι → ℝ} :
    imgVar x = 0 ↔ ∃ c : ℝ, ∀ j, x j = c := by
  constructor
  · intro h
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    rw [imgVar_def, mul_eq_zero, inv_eq_zero, or_iff_right hcard.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j - imgMean x))] at h
    refine ⟨imgMean x, fun j ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j)))⟩
  · rintro ⟨c, hc⟩
    have hx : x = fun _ ↦ c := funext hc
    rw [hx, imgVar_const]

/-- Sample covariance $\sigma_{xy} = \frac{1}{|\iota|} \sum_{j \in \iota} (x_j - \mu_x)(y_j -
\mu_y)$ of two images $x$ and $y$. -/
noncomputable def imgCov (x y : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (x j - imgMean x) * (y j - imgMean y)

theorem imgCov_def (x y : ι → ℝ) :
    imgCov x y = (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (x j - imgMean x) * (y j - imgMean y) :=
  rfl

/-- Sample image covariance is symmetric. -/
theorem imgCov_comm (x y : ι → ℝ) : imgCov x y = imgCov y x := by
  simp only [imgCov_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The sample covariance of an image with itself equals its sample variance. -/
@[simp, grind =]
theorem imgCov_self (x : ι → ℝ) : imgCov x x = imgVar x := by
  simp only [imgCov_def, imgVar_def, sq]

private lemma imgVar_add_imgVar_sub_two_imgCov (x y : ι → ℝ) :
    imgVar x + imgVar y - 2 * imgCov x y =
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ((x j - imgMean x) - (y j - imgMean y)) ^ 2 := by
  simp only [imgVar_def, imgCov_def]
  rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm 2, ← mul_sub,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma imgVar_add_imgVar_add_two_imgCov (x y : ι → ℝ) :
    imgVar x + imgVar y + 2 * imgCov x y =
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ((x j - imgMean x) + (y j - imgMean y)) ^ 2 := by
  simp only [imgVar_def, imgCov_def]
  rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm 2, ← mul_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Twice the absolute sample covariance is bounded above by the sum of the sample variances:
$$2 |\sigma_{xy}| \le \sigma_x^2 + \sigma_y^2.$$ -/
theorem two_mul_abs_imgCov_le (x y : ι → ℝ) :
    2 * |imgCov x y| ≤ imgVar x + imgVar y := by
  have hsub : 0 ≤ imgVar x + imgVar y - 2 * imgCov x y := by
    rw [imgVar_add_imgVar_sub_two_imgCov]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hadd : 0 ≤ imgVar x + imgVar y + 2 * imgCov x y := by
    rw [imgVar_add_imgVar_add_two_imgCov]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases le_or_gt 0 (imgCov x y) with hcov | hcov
  · rw [abs_of_nonneg hcov]
    linarith
  · rw [abs_of_neg hcov]
    linarith

/-- Structural Similarity Index (SSIM) between images $x$ and $y$ with stability constants
$C_1, C_2$:
$$\mathrm{SSIM}(x, y) = \frac{(2\mu_x\mu_y + C_1)(2\sigma_{xy} + C_2)}
  {(\mu_x^2 + \mu_y^2 + C_1)(\sigma_x^2 + \sigma_y^2 + C_2)}.$$ -/
noncomputable def ssim (C₁ C₂ : ℝ) (x y : ι → ℝ) : ℝ :=
  ((2 * imgMean x * imgMean y + C₁) * (2 * imgCov x y + C₂)) /
    ((imgMean x ^ 2 + imgMean y ^ 2 + C₁) * (imgVar x + imgVar y + C₂))

theorem ssim_def (C₁ C₂ : ℝ) (x y : ι → ℝ) :
    ssim C₁ C₂ x y =
      ((2 * imgMean x * imgMean y + C₁) * (2 * imgCov x y + C₂)) /
        ((imgMean x ^ 2 + imgMean y ^ 2 + C₁) * (imgVar x + imgVar y + C₂)) :=
  rfl

/-- For positive stability constants $C_1, C_2 > 0$, the denominator of `ssim C₁ C₂ x y` is
strictly positive. -/
theorem ssim_denom_pos {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (x y : ι → ℝ) :
    0 < (imgMean x ^ 2 + imgMean y ^ 2 + C₁) * (imgVar x + imgVar y + C₂) := by
  refine mul_pos ?_ ?_
  · have hx2 : 0 ≤ imgMean x ^ 2 := sq_nonneg _
    have hy2 : 0 ≤ imgMean y ^ 2 := sq_nonneg _
    linarith
  · have hvx : 0 ≤ imgVar x := imgVar_nonneg x
    have hvy : 0 ≤ imgVar y := imgVar_nonneg y
    linarith

/-- `ssim` is symmetric in its two image arguments. -/
theorem ssim_comm (C₁ C₂ : ℝ) (x y : ι → ℝ) : ssim C₁ C₂ x y = ssim C₁ C₂ y x := by
  simp only [ssim_def, imgCov_comm x y]
  ring

/-- For $C_1, C_2 > 0$, the SSIM of any image with itself is $1$. -/
@[simp, grind =]
theorem ssim_self {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (x : ι → ℝ) :
    ssim C₁ C₂ x x = 1 := by
  have hden : (imgMean x ^ 2 + imgMean x ^ 2 + C₁) * (imgVar x + imgVar x + C₂) ≠ 0 :=
    (ssim_denom_pos hC₁ hC₂ x x).ne'
  rw [ssim_def, imgCov_self]
  have hnum : (2 * imgMean x * imgMean x + C₁) * (2 * imgVar x + C₂) =
      (imgMean x ^ 2 + imgMean x ^ 2 + C₁) * (imgVar x + imgVar x + C₂) := by ring
  rw [hnum, div_self hden]

/-- Unconditional half-open range of SSIM: for every pair of images $x, y$ and stability constants
$C_1 > 0$, $C_2 > 0$, one has $\mathrm{SSIM}(x, y) \in (-1, 1]$. -/
theorem ssim_mem_Ioc_neg_one_one {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (x y : ι → ℝ) :
    ssim C₁ C₂ x y ∈ Set.Ioc (-1 : ℝ) 1 := by
  set A₁ : ℝ := imgMean x ^ 2 + imgMean y ^ 2 + C₁
  set B₁ : ℝ := 2 * imgMean x * imgMean y + C₁
  set A₂ : ℝ := imgVar x + imgVar y + C₂
  set B₂ : ℝ := 2 * imgCov x y + C₂
  have hden : 0 < A₁ * A₂ := ssim_denom_pos hC₁ hC₂ x y
  have hsub₁ : 0 ≤ A₁ - B₁ := by
    have hsq : A₁ - B₁ = (imgMean x - imgMean y) ^ 2 := by dsimp [A₁, B₁]; ring
    rw [hsq]
    exact sq_nonneg _
  have hadd₁ : 0 < A₁ + B₁ := by
    have hsq : A₁ + B₁ = (imgMean x + imgMean y) ^ 2 + 2 * C₁ := by dsimp [A₁, B₁]; ring
    have hnn : 0 ≤ (imgMean x + imgMean y) ^ 2 := sq_nonneg _
    linarith
  have hcov_le : 2 * |imgCov x y| ≤ imgVar x + imgVar y := two_mul_abs_imgCov_le x y
  have hsub₂ : 0 ≤ A₂ - B₂ := by
    have habs := le_abs_self (imgCov x y)
    dsimp [A₂, B₂]
    linarith
  have hadd₂ : 0 < A₂ + B₂ := by
    have habs := neg_le_abs (imgCov x y)
    dsimp [A₂, B₂]
    linarith
  refine ⟨?_, ?_⟩
  · rw [ssim_def, lt_div_iff₀ hden]
    have hid : A₁ * A₂ + B₁ * B₂ = ((A₁ + B₁) * (A₂ + B₂) + (A₁ - B₁) * (A₂ - B₂)) / 2 := by ring
    have hpos1 : 0 < (A₁ + B₁) * (A₂ + B₂) := mul_pos hadd₁ hadd₂
    have hnn2 : 0 ≤ (A₁ - B₁) * (A₂ - B₂) := mul_nonneg hsub₁ hsub₂
    linarith
  · rw [ssim_def, div_le_iff₀ hden]
    have hid : A₁ * A₂ - B₁ * B₂ = ((A₁ - B₁) * (A₂ + B₂) + (A₁ + B₁) * (A₂ - B₂)) / 2 := by ring
    have hnn1 : 0 ≤ (A₁ - B₁) * (A₂ + B₂) := mul_nonneg hsub₁ hadd₂.le
    have hnn2 : 0 ≤ (A₁ + B₁) * (A₂ - B₂) := mul_nonneg hadd₁.le hsub₂
    linarith

/-- Unconditional closed-interval range of SSIM: for $C_1 > 0$ and $C_2 > 0$,
$\mathrm{SSIM}(x, y) \in [-1, 1]$. -/
theorem ssim_mem_Icc_neg_one_one {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (x y : ι → ℝ) :
    ssim C₁ C₂ x y ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioc_subset_Icc_self (ssim_mem_Ioc_neg_one_one hC₁ hC₂ x y)

/-- Identity characterization of SSIM over a nonempty finite index type: for $C_1 > 0$ and
$C_2 > 0$, $\mathrm{SSIM}(x, y) = 1$ holds if and only if $x = y$. -/
theorem ssim_eq_one_iff [Nonempty ι] {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) {x y : ι → ℝ} :
    ssim C₁ C₂ x y = 1 ↔ x = y := by
  refine ⟨?_, fun h ↦ h ▸ ssim_self hC₁ hC₂ x⟩
  intro hssim
  set A₁ : ℝ := imgMean x ^ 2 + imgMean y ^ 2 + C₁
  set B₁ : ℝ := 2 * imgMean x * imgMean y + C₁
  set A₂ : ℝ := imgVar x + imgVar y + C₂
  set B₂ : ℝ := 2 * imgCov x y + C₂
  have hden : 0 < A₁ * A₂ := ssim_denom_pos hC₁ hC₂ x y
  have heq : B₁ * B₂ = A₁ * A₂ := (div_eq_one_iff_eq hden.ne').mp hssim
  have hsub₁_eq : A₁ - B₁ = (imgMean x - imgMean y) ^ 2 := by dsimp [A₁, B₁]; ring
  have hsub₁ : 0 ≤ A₁ - B₁ := hsub₁_eq ▸ sq_nonneg _
  have hadd₁ : 0 < A₁ + B₁ := by
    have hsq : A₁ + B₁ = (imgMean x + imgMean y) ^ 2 + 2 * C₁ := by dsimp [A₁, B₁]; ring
    have hnn : 0 ≤ (imgMean x + imgMean y) ^ 2 := sq_nonneg _
    linarith
  have hsub₂_eq : A₂ - B₂ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ((x j - imgMean x) - (y j - imgMean y)) ^ 2 := by
    have hd : A₂ - B₂ = imgVar x + imgVar y - 2 * imgCov x y := by dsimp [A₂, B₂]; ring
    rw [hd, imgVar_add_imgVar_sub_two_imgCov]
  have hsub₂ : 0 ≤ A₂ - B₂ := by
    rw [hsub₂_eq]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hadd₂ : 0 < A₂ + B₂ := by
    have hcov_le : 2 * |imgCov x y| ≤ imgVar x + imgVar y := two_mul_abs_imgCov_le x y
    have habs := neg_le_abs (imgCov x y)
    dsimp [A₂, B₂]
    linarith
  have hid : (A₁ - B₁) * (A₂ + B₂) + (A₁ + B₁) * (A₂ - B₂) = 2 * (A₁ * A₂ - B₁ * B₂) := by ring
  have hsum_zero : (A₁ - B₁) * (A₂ + B₂) + (A₁ + B₁) * (A₂ - B₂) = 0 := by linarith
  have hnn1 : 0 ≤ (A₁ - B₁) * (A₂ + B₂) := mul_nonneg hsub₁ hadd₂.le
  have hnn2 : 0 ≤ (A₁ + B₁) * (A₂ - B₂) := mul_nonneg hadd₁.le hsub₂
  have ht1 : (A₁ - B₁) * (A₂ + B₂) = 0 := by linarith
  have ht2 : (A₁ + B₁) * (A₂ - B₂) = 0 := by linarith
  have hmean_eq : imgMean x = imgMean y := by
    have hAB1 : A₁ - B₁ = 0 := (mul_eq_zero.mp ht1).resolve_right hadd₂.ne'
    rw [hsub₁_eq, sq_eq_zero_iff, sub_eq_zero] at hAB1
    exact hAB1
  have hAB2 : A₂ - B₂ = 0 := (mul_eq_zero.mp ht2).resolve_left hadd₁.ne'
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [hsub₂_eq, mul_eq_zero, inv_eq_zero, or_iff_right hcard.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at hAB2
  ext j
  have hj := sub_eq_zero.mp (sq_eq_zero_iff.mp (hAB2 j (Finset.mem_univ j)))
  linarith

/-- Explicit counterexample on pixelwise nonnegative two-pixel images $x = (1, 0)$ and $y = (0, 1)$
with $C_1 = C_2 = 1/100$: all pixel entries are nonnegative and $C_1, C_2 > 0$, yet
$\mathrm{SSIM}(x, y) = -49/51 < 0$. -/
theorem ssim_neg_on_nonneg_images :
    let x : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := ![0, 1]
    let C₁ : ℝ := 1 / 100
    let C₂ : ℝ := 1 / 100
    (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ y j) ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ssim C₁ C₂ x y = -49 / 51 ∧ ssim C₁ C₂ x y < 0 := by
  dsimp only
  have hval : ssim (1 / 100) (1 / 100) ![1, 0] ![0, 1] = -49 / 51 := by
    simp only [ssim_def, imgMean_def, imgVar_def, imgCov_def, Fintype.card_fin,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨?_, ?_, by norm_num, by norm_num, hval, by rw [hval]; norm_num⟩
  · intro j
    fin_cases j <;> norm_num
  · intro j
    fin_cases j <;> norm_num

/-- Sharp $[0, 1]$ range characterization on pixelwise nonnegative images: for $x, y \ge 0$ and
$C_1, C_2 > 0$, $\mathrm{SSIM}(x, y) \in [0, 1]$ holds if and only if $2\sigma_{xy} + C_2 \ge 0$.
-/
theorem ssim_mem_Icc_zero_one_iff_of_nonneg {C₁ C₂ : ℝ} {x y : ι → ℝ}
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ssim C₁ C₂ x y ∈ Set.Icc (0 : ℝ) 1 ↔ 0 ≤ 2 * imgCov x y + C₂ := by
  have hupper : ssim C₁ C₂ x y ≤ 1 := (ssim_mem_Ioc_neg_one_one hC₁ hC₂ x y).2
  have hden : 0 < (imgMean x ^ 2 + imgMean y ^ 2 + C₁) * (imgVar x + imgVar y + C₂) :=
    ssim_denom_pos hC₁ hC₂ x y
  have hmean_pos : 0 < 2 * imgMean x * imgMean y + C₁ := by
    have hmx : 0 ≤ imgMean x := imgMean_nonneg hx
    have hmy : 0 ≤ imgMean y := imgMean_nonneg hy
    have hprod : 0 ≤ 2 * imgMean x * imgMean y := by positivity
    linarith
  rw [Set.mem_Icc, and_iff_left hupper, ssim_def, div_nonneg_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden_le⟩)
    · exact nonneg_of_mul_nonneg_right hnum hmean_pos
    · linarith
  · intro hcov
    exact Or.inl ⟨mul_nonneg hmean_pos.le hcov, hden.le⟩

/-- On pixelwise nonnegative images with nonnegative sample covariance $\sigma_{xy} \ge 0$ and
$C_1, C_2 > 0$, $\mathrm{SSIM}(x, y) \in [0, 1]$. -/
theorem ssim_mem_Icc_zero_one_of_cov_nonneg {C₁ C₂ : ℝ} {x y : ι → ℝ}
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hcov : 0 ≤ imgCov x y) :
    ssim C₁ C₂ x y ∈ Set.Icc (0 : ℝ) 1 :=
  (ssim_mem_Icc_zero_one_iff_of_nonneg hx hy hC₁ hC₂).mpr (by linarith)

end SSIM

/-! ### Relative Error in Total Variation -/

section DeltaTV

/-- Percentage relative error in smoothed total variation of a reconstructed image $x$ relative to
a baseline image $y$:
$$\Delta \mathrm{TV}\%(x, y) = \frac{\phi_\epsilon(y) - \phi_\epsilon(x)}{\phi_\epsilon(y)}
  \times 100.$$ -/
noncomputable def deltaTVPercent {M N : ℕ} (ϵ : ℝ) (x y : Fin (M + 1) → Fin (N + 1) → ℝ) : ℝ :=
  ((smoothedTV ϵ y - smoothedTV ϵ x) / smoothedTV ϵ y) * 100

theorem deltaTVPercent_def {M N : ℕ} (ϵ : ℝ) (x y : Fin (M + 1) → Fin (N + 1) → ℝ) :
    deltaTVPercent ϵ x y = ((smoothedTV ϵ y - smoothedTV ϵ x) / smoothedTV ϵ y) * 100 :=
  rfl

@[simp, grind =]
theorem deltaTVPercent_self {M N : ℕ} (ϵ : ℝ) (y : Fin (M + 1) → Fin (N + 1) → ℝ) :
    deltaTVPercent ϵ y y = 0 := by
  simp only [deltaTVPercent_def, sub_self, zero_div, zero_mul]

/-- When $M > 0$, $N > 0$, and $\epsilon \neq 0$, $\Delta \mathrm{TV}\%(x, y) < 0$ holds if and only
if the reconstructed image $x$ has strictly larger smoothed total variation than $y$. -/
theorem deltaTVPercent_lt_zero_iff {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {ϵ : ℝ} (hϵ : ϵ ≠ 0)
    (x y : Fin (M + 1) → Fin (N + 1) → ℝ) :
    deltaTVPercent ϵ x y < 0 ↔ smoothedTV ϵ y < smoothedTV ϵ x := by
  have hy : 0 < smoothedTV ϵ y := smoothedTV_pos hM hN hϵ y
  rw [deltaTVPercent_def]
  constructor
  · intro h
    have hdiv : (smoothedTV ϵ y - smoothedTV ϵ x) / smoothedTV ϵ y < 0 := by linarith
    have hsub : smoothedTV ϵ y - smoothedTV ϵ x < 0 :=
      ((div_neg_iff.mp hdiv).resolve_left (not_and_of_not_right _ (not_lt_of_gt hy))).1
    linarith
  · intro h
    have hdiv : (smoothedTV ϵ y - smoothedTV ϵ x) / smoothedTV ϵ y < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr h) hy
    linarith

/-- When $M > 0$, $N > 0$, and $\epsilon \neq 0$, $0 < \Delta \mathrm{TV}\%(x, y)$ holds if and only
if the reconstructed image $x$ has strictly smaller smoothed total variation than $y$. -/
theorem deltaTVPercent_pos_iff {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {ϵ : ℝ} (hϵ : ϵ ≠ 0)
    (x y : Fin (M + 1) → Fin (N + 1) → ℝ) :
    0 < deltaTVPercent ϵ x y ↔ smoothedTV ϵ x < smoothedTV ϵ y := by
  have hy : 0 < smoothedTV ϵ y := smoothedTV_pos hM hN hϵ y
  rw [deltaTVPercent_def]
  constructor
  · intro h
    have hdiv : 0 < (smoothedTV ϵ y - smoothedTV ϵ x) / smoothedTV ϵ y := by linarith
    have hsub : 0 < smoothedTV ϵ y - smoothedTV ϵ x :=
      ((div_pos_iff.mp hdiv).resolve_right (not_and_of_not_right _ (not_lt_of_gt hy))).1
    linarith
  · intro h
    have hdiv : 0 < (smoothedTV ϵ y - smoothedTV ϵ x) / smoothedTV ϵ y :=
      div_pos (sub_pos.mpr h) hy
    linarith

/-- When $M > 0$, $N > 0$, and $\epsilon \neq 0$, $\Delta \mathrm{TV}\%(x, y) = 0$ holds if and only
if $x$ and $y$ have equal smoothed total variation. -/
theorem deltaTVPercent_eq_zero_iff {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {ϵ : ℝ} (hϵ : ϵ ≠ 0)
    (x y : Fin (M + 1) → Fin (N + 1) → ℝ) :
    deltaTVPercent ϵ x y = 0 ↔ smoothedTV ϵ x = smoothedTV ϵ y := by
  have hy : (smoothedTV ϵ y) ≠ 0 := (smoothedTV_pos hM hN hϵ y).ne'
  rw [deltaTVPercent_def, mul_eq_zero, div_eq_zero_iff, sub_eq_zero]
  simp only [hy, or_false, OfNat.ofNat_ne_zero]
  exact eq_comm

end DeltaTV

end Papers.arxiv_2410_23401

end
