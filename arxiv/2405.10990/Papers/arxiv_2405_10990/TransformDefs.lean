module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Qiao Xu, Bing-Zhao Li, "Linear canonical
   space-time transform and convolution theorems", arXiv:2405.10990 (v1),
   https://arxiv.org/abs/2405.10990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2405_10990.SpaceTimeSplitting
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Space-Time Fourier, Fractional, and Linear Canonical Transforms and Convolutions

This module defines the space-time domain $\mathbb{R}^{3,1} \cong \mathbb{R} \times \mathbb{R}^3$,
the space-time Fourier transform (SFT), fractional SFT (FrSFT), one-sided and two-sided linear
canonical space-time transforms (LCST) parameterized on canonical matrices `SL(2, ℝ)`, space-time
convolutions, and the complex-linear bridge induced by $e_t^2 = -1$ on `STA`.

## Main definitions

* `Papers.arxiv_2405_10990.SpaceTime`: $\mathbb{R} \times \mathbb{R}^3$ modeled as
  `ℝ × EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2405_10990.sft`, `invSft`, `frsft`, `invFrsft`, `lcst`, `invLcst`,
  `twoSidedLcst`, `invTwoSidedLcst`.
* `Papers.arxiv_2405_10990.stConv`, `mustardConv`, `lcstConv`, `lcstProdConv`,
  `twoSidedLcstConv`, `reflectST`.

## Source correspondence

* Section 2.2: Definitions `\ref{df1}`–`\ref{df2}` and equations
  (`\ref{eq21}`)–(`\ref{eq25}`).
* Section 3.1: Definition `\ref{df3}` and equations
  (`\ref{eq26}`)–(`\ref{eq27}`).
* Section 4: equations (`\ref{eq4.1}`)–(`\ref{eq4.2}`) and Definitions
  `\ref{df4.1}`–`\ref{df4.2}`.
* Section 5: Definitions `\ref{df5.1}`–`\ref{df5.2}` and equations
  (`\ref{eq5.1}`)–(`\ref{eq5.7}`).
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Complex
open scoped RealInnerProductSpace FourierTransform MatrixGroups

/-! ### Complex structure on `STA` via left multiplication by $e_t$ ($e_t^2 = -1$) -/

private theorem staNormSq_eₜ_mul (h : STA) : staNormSq (eₜ * h) = staNormSq h := by
  simp only [staNormSq_def, staInner_def, principalReverse_mul, principalReverse_eₜ]
  calc staTrace (eₜ * h * (principalReverse h * -eₜ))
      = staTrace ((eₜ * h * principalReverse h) * (-eₜ)) := by noncomm_ring
    _ = staTrace ((-eₜ) * (eₜ * h * principalReverse h)) := staTrace_mul_comm _ _
    _ = staTrace ((- (eₜ * eₜ)) * h * principalReverse h) := by noncomm_ring
    _ = staTrace (h * principalReverse h) := by rw [eₜ_mul_eₜ]; noncomm_ring

private theorem staInner_self_eₜ_mul (h : STA) : staInner h (eₜ * h) = 0 := by
  have h1 : staInner h (eₜ * h) = -staInner (eₜ * h) h := by
    simp only [staInner_def, principalReverse_mul, principalReverse_eₜ]
    calc staTrace (h * (principalReverse h * -eₜ))
        = staTrace ((h * principalReverse h) * (-eₜ)) := by noncomm_ring
      _ = staTrace ((-eₜ) * (h * principalReverse h)) := staTrace_mul_comm _ _
      _ = staTrace (-(eₜ * h * principalReverse h)) := by noncomm_ring
      _ = -staTrace (eₜ * h * principalReverse h) := map_neg _ _
  have h2 : staInner (eₜ * h) h = staInner h (eₜ * h) := by
    rw [← inner_eq_staInner, ← inner_eq_staInner, real_inner_comm]
  linarith

private theorem staNormSq_complexSMul (z : ℂ) (h : STA) :
    staNormSq (z.re • h + z.im • (eₜ * h)) = Complex.normSq z * staNormSq h := by
  have horth2 : staInner (eₜ * h) h = 0 := by
    have hcomm : staInner (eₜ * h) h = staInner h (eₜ * h) := by
      rw [← inner_eq_staInner, ← inner_eq_staInner, real_inner_comm]
    rw [hcomm, staInner_self_eₜ_mul]
  have hsq : staNormSq (z.re • h + z.im • (eₜ * h)) =
      z.re ^ 2 * staNormSq h + z.im ^ 2 * staNormSq (eₜ * h) := by
    simp only [staNormSq_def, staInner_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      map_add, map_smul, smul_eq_mul]
    have ha : staTrace (h * principalReverse (eₜ * h)) = 0 := by
      simpa [staInner_def] using staInner_self_eₜ_mul h
    have hb : staTrace ((eₜ * h) * principalReverse h) = 0 := by
      simpa [staInner_def] using horth2
    rw [ha, hb]
    ring
  rw [hsq, staNormSq_eₜ_mul, Complex.normSq_apply]
  ring

/-- Scoped `ℂ`-module structure on `STA` induced by left multiplication by $e_t$. -/
noncomputable scoped instance instModuleComplexSTA : Module ℂ STA where
  smul z h := z.re • h + z.im • (eₜ * h)
  one_smul h := by
    change (1 : ℂ).re • h + (1 : ℂ).im • (eₜ * h) = h
    simp only [one_re, one_im, one_smul, zero_smul, add_zero]
  mul_smul z w h := by
    change (z * w).re • h + (z * w).im • (eₜ * h) =
      z.re • (w.re • h + w.im • (eₜ * h)) + z.im • (eₜ * (w.re • h + w.im • (eₜ * h)))
    simp only [mul_re, mul_im, mul_add, mul_smul_comm, smul_add, smul_smul,
      ← mul_assoc, eₜ_mul_eₜ, neg_one_mul, smul_neg]
    module
  smul_zero z := by
    change z.re • (0 : STA) + z.im • (eₜ * 0) = 0
    simp only [smul_zero, mul_zero, add_zero]
  smul_add z h₁ h₂ := by
    change z.re • (h₁ + h₂) + z.im • (eₜ * (h₁ + h₂)) =
      (z.re • h₁ + z.im • (eₜ * h₁)) + (z.re • h₂ + z.im • (eₜ * h₂))
    simp only [smul_add, mul_add]
    abel
  add_smul z w h := by
    change (z + w).re • h + (z + w).im • (eₜ * h) =
      (z.re • h + z.im • (eₜ * h)) + (w.re • h + w.im • (eₜ * h))
    simp only [add_re, add_im, add_smul]
    abel
  zero_smul h := by
    change (0 : ℂ).re • h + (0 : ℂ).im • (eₜ * h) = 0
    simp only [zero_re, zero_im, zero_smul, add_zero]

/-- Scoped scalar-tower compatibility `IsScalarTower ℝ ℂ STA`. -/
scoped instance instIsScalarTowerRealComplexSTA : IsScalarTower ℝ ℂ STA where
  smul_assoc r z h := by
    change ((r : ℂ) * z).re • h + ((r : ℂ) * z).im • (eₜ * h) =
      r • (z.re • h + z.im • (eₜ * h))
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, smul_add,
      smul_smul]

/-- Scoped complex normed-space structure on `STA`. -/
noncomputable scoped instance instNormedSpaceComplexSTA : NormedSpace ℂ STA where
  norm_smul_le z h := by
    have hsq : ‖z • h‖ ^ 2 = (‖z‖ * ‖h‖) ^ 2 := by
      rw [norm_eq_staNorm, norm_eq_staNorm, staNorm_sq, mul_pow, staNorm_sq]
      change staNormSq (z.re • h + z.im • (eₜ * h)) = ‖z‖ ^ 2 * staNormSq h
      rw [staNormSq_complexSMul, Complex.sq_norm]
    have h1 : 0 ≤ ‖z • h‖ := norm_nonneg _
    have h2 : 0 ≤ ‖z‖ * ‖h‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith

theorem complexSMul_apply (z : ℂ) (h : STA) : z • h = z.re • h + z.im • (eₜ * h) := by rfl

/-- Left multiplication by $\exp(\alpha e_t)$ agrees with scalar multiplication by
$\exp(\alpha i) \in \mathbb{C}$. -/
theorem expEt_mul_eq_cexp_smul (α : ℝ) (h : STA) :
    expEt α * h = Complex.exp ((α : ℂ) * Complex.I) • h := by
  rw [complexSMul_apply, Complex.exp_mul_I, Complex.add_re, Complex.add_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
    expEt_def, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
  simp only [mul_zero, sub_zero, add_zero, mul_one, zero_add]

/-! ### Space-time domain $\mathbb{R}^{3,1}$ and normalization -/

/-- Space-time domain $\mathbb{R}^{3,1}$ modeled as $\mathbb{R} \times \mathbb{R}^3$. -/
abbrev SpaceTime : Type := ℝ × EuclideanSpace ℝ (Fin 3)

/-- Positive normalization factor $(2\pi |b|)^{-3/2}$ for the 3D spatial LCST kernel. -/
noncomputable def lcstScale (b : ℝ) : ℝ :=
  (2 * Real.pi * |b|) ^ (-(3 / 2 : ℝ))

theorem lcstScale_def (b : ℝ) :
    lcstScale b = (2 * Real.pi * |b|) ^ (-(3 / 2 : ℝ)) := by rfl

theorem lcstScale_of_pos {b : ℝ} (hb : 0 < b) :
    lcstScale b = (2 * Real.pi * b) ^ (-(3 / 2 : ℝ)) := by
  rw [lcstScale, abs_of_pos hb]

theorem lcstScale_pos {b : ℝ} (hb : b ≠ 0) : 0 < lcstScale b := by
  rw [lcstScale]
  exact Real.rpow_pos_of_pos (mul_pos Real.two_pi_pos (abs_pos.mpr hb)) _

/-! ### Space-Time Fourier Transform (SFT) and Fractional SFT (FrSFT) -/

/-- Space-time Fourier transform $\mathcal{F}_{\mathrm{SFT}}[f](\boldsymbol{w})$
(Definition `\ref{df1}`, eq. `\ref{eq21}`). -/
noncomputable def sft (f : SpaceTime → STA) (w : SpaceTime) : STA :=
  ∫ x : SpaceTime, expEt (-w.1 * x.1) * f x * expI3 (-⟪x.2, w.2⟫)

theorem sft_apply (f : SpaceTime → STA) (w : SpaceTime) :
    sft f w = ∫ x : SpaceTime, expEt (-w.1 * x.1) * f x * expI3 (-⟪x.2, w.2⟫) := by rfl

/-- Inverse space-time Fourier transform $\mathcal{F}_{\mathrm{SFT}}^{-1}[F](\boldsymbol{x})$
(eq. `\ref{eq22}`). -/
noncomputable def invSft (F : SpaceTime → STA) (x : SpaceTime) : STA :=
  ((1 / (2 * Real.pi)) ^ (4 : ℕ)) •
    ∫ w : SpaceTime, expEt (w.1 * x.1) * F w * expI3 (⟪x.2, w.2⟫)

theorem invSft_apply (F : SpaceTime → STA) (x : SpaceTime) :
    invSft F x = ((1 / (2 * Real.pi)) ^ (4 : ℕ)) •
      ∫ w : SpaceTime, expEt (w.1 * x.1) * F w * expI3 (⟪x.2, w.2⟫) := by rfl

/-- Right fractional space-time Fourier kernel
$\mathcal{K}_{i_3}^{\alpha}(\underline{x}, \underline{w})$ for $\sin\alpha \neq 0$
(Definition `\ref{df2}`, eq. `\ref{eq24}`). -/
noncomputable def frKernel (α : ℝ) (x w : EuclideanSpace ℝ (Fin 3)) : STA :=
  (|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ)) •
    expI3 ((‖x‖ ^ 2 + ‖w‖ ^ 2) * ((Real.cos α / Real.sin α) / 2) -
      ⟪x, w⟫ * (Real.sin α)⁻¹ + (2 * α - Real.pi) / 4)

theorem frKernel_apply (α : ℝ) (x w : EuclideanSpace ℝ (Fin 3)) :
    frKernel α x w = (|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ)) •
      expI3 ((‖x‖ ^ 2 + ‖w‖ ^ 2) * ((Real.cos α / Real.sin α) / 2) -
        ⟪x, w⟫ * (Real.sin α)⁻¹ + (2 * α - Real.pi) / 4) := by rfl

/-- Conjugate fractional kernel $\mathcal{K}_{-i_3}^{\alpha}(\underline{x}, \underline{w})$
(eq. `\ref{eq25}`). -/
noncomputable def frKernelNeg (α : ℝ) (x w : EuclideanSpace ℝ (Fin 3)) : STA :=
  (|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ)) •
    expI3 (-((‖x‖ ^ 2 + ‖w‖ ^ 2) * ((Real.cos α / Real.sin α) / 2) -
      ⟪x, w⟫ * (Real.sin α)⁻¹ + (2 * α - Real.pi) / 4))

theorem frKernelNeg_apply (α : ℝ) (x w : EuclideanSpace ℝ (Fin 3)) :
    frKernelNeg α x w = (|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ)) •
      expI3 (-((‖x‖ ^ 2 + ‖w‖ ^ 2) * ((Real.cos α / Real.sin α) / 2) -
        ⟪x, w⟫ * (Real.sin α)⁻¹ + (2 * α - Real.pi) / 4)) := by rfl

/-- Fractional space-time Fourier transform
$\mathcal{F}_{\mathrm{rSFT}}^{\alpha}[f](\boldsymbol{w})$
(Definition `\ref{df2}`, eq. `\ref{eq23}`). -/
noncomputable def frsft (α : ℝ) (f : SpaceTime → STA) (w : SpaceTime) : STA :=
  ∫ x : SpaceTime, expEt (-w.1 * x.1) * f x * frKernel α x.2 w.2

theorem frsft_apply (α : ℝ) (f : SpaceTime → STA) (w : SpaceTime) :
    frsft α f w = ∫ x : SpaceTime, expEt (-w.1 * x.1) * f x * frKernel α x.2 w.2 := by rfl

/-- Inverse fractional space-time Fourier transform $\mathcal{F}_{\mathrm{rSFT}}^{-1,\alpha}$
(eq. `\ref{eq25}` repaired by removing the redundant outer $(\csc\alpha)^{3/2}$ factor since
`frKernelNeg` already carries $|\csc\alpha|^{3/2}$). -/
noncomputable def invFrsft (α : ℝ) (F : SpaceTime → STA) (x : SpaceTime) : STA :=
  ((1 / (2 * Real.pi)) ^ (4 : ℕ)) •
    ∫ w : SpaceTime, expEt (w.1 * x.1) * F w * frKernelNeg α x.2 w.2

theorem invFrsft_apply (α : ℝ) (F : SpaceTime → STA) (x : SpaceTime) :
    invFrsft α F x = ((1 / (2 * Real.pi)) ^ (4 : ℕ)) •
      ∫ w : SpaceTime, expEt (w.1 * x.1) * F w * frKernelNeg α x.2 w.2 := by rfl

/-! ### Linear Canonical Space-Time Transform (LCST) -/

/-- Right linear canonical kernel $\mathcal{K}_{i_3}^{A}(\underline{x}, \underline{w})$ for
$A \in SL(2, \mathbb{R})$ with $b = A_{0,1} \neq 0$ (Definition `\ref{df3}`, eq. `\ref{eq27}`). -/
noncomputable def lcstKernel (A : SL(2, ℝ)) (x w : EuclideanSpace ℝ (Fin 3)) : STA :=
  lcstScale (A 0 1) •
    expI3 (A 0 0 / (2 * A 0 1) * ‖x‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖w‖ ^ 2 - ⟪x, w⟫ / A 0 1)

theorem lcstKernel_apply (A : SL(2, ℝ)) (x w : EuclideanSpace ℝ (Fin 3)) :
    lcstKernel A x w = lcstScale (A 0 1) •
      expI3 (A 0 0 / (2 * A 0 1) * ‖x‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖w‖ ^ 2 -
        ⟪x, w⟫ / A 0 1) := by rfl

/-- Conjugate LCST kernel $\mathcal{K}_{-i_3}^{A}(\underline{x}, \underline{w})$
(Theorem `\ref{thm3}`, eq. `\ref{eq28}`). -/
noncomputable def lcstKernelNeg (A : SL(2, ℝ)) (x w : EuclideanSpace ℝ (Fin 3)) : STA :=
  lcstScale (A 0 1) •
    expI3 (-(A 0 0 / (2 * A 0 1) * ‖x‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖w‖ ^ 2 - ⟪x, w⟫ / A 0 1))

theorem lcstKernelNeg_apply (A : SL(2, ℝ)) (x w : EuclideanSpace ℝ (Fin 3)) :
    lcstKernelNeg A x w = lcstScale (A 0 1) •
      expI3 (-(A 0 0 / (2 * A 0 1) * ‖x‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖w‖ ^ 2 -
        ⟪x, w⟫ / A 0 1)) := by rfl

/-- Linear canonical space-time transform $\mathcal{L}_{A}[f](\boldsymbol{w})$ for
$A \in SL(2, \mathbb{R})$ (Definition `\ref{df3}`, eqs. `\ref{eq26}`–`\ref{eq27}`, using the
unitary 3D spatial scaling $|d|^{3/2}$ in the $b = 0$ branch). -/
noncomputable def lcst (A : SL(2, ℝ)) (f : SpaceTime → STA) (w : SpaceTime) : STA :=
  if A 0 1 = 0 then
    (|A 1 1| ^ (3 / 2 : ℝ)) •
      ∫ t : ℝ, expEt (-w.1 * t) * f (t, A 1 1 • w.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)
  else
    ∫ x : SpaceTime, expEt (-w.1 * x.1) * f x * lcstKernel A x.2 w.2

theorem lcst_apply_of_b_eq_zero {A : SL(2, ℝ)} (hb : A 0 1 = 0) (f : SpaceTime → STA)
    (w : SpaceTime) :
    lcst A f w = (|A 1 1| ^ (3 / 2 : ℝ)) •
      ∫ t : ℝ, expEt (-w.1 * t) * f (t, A 1 1 • w.2) *
        expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) := by
  rw [lcst, ite_eq_left hb]

theorem lcst_apply_of_b_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : SpaceTime → STA)
    (w : SpaceTime) :
    lcst A f w = ∫ x : SpaceTime, expEt (-w.1 * x.1) * f x * lcstKernel A x.2 w.2 := by
  rw [lcst, ite_eq_right hb]

/-- Inverse linear canonical space-time transform $\mathcal{L}_{A}^{-1}[F](\boldsymbol{x})$
(Theorem `\ref{thm3}`, eq. `\ref{eq28}`). -/
noncomputable def invLcst (A : SL(2, ℝ)) (F : SpaceTime → STA) (x : SpaceTime) : STA :=
  (1 / (2 * Real.pi)) •
    ∫ w : SpaceTime, expEt (w.1 * x.1) * F w * lcstKernelNeg A x.2 w.2

theorem invLcst_apply (A : SL(2, ℝ)) (F : SpaceTime → STA) (x : SpaceTime) :
    invLcst A F x = (1 / (2 * Real.pi)) •
      ∫ w : SpaceTime, expEt (w.1 * x.1) * F w * lcstKernelNeg A x.2 w.2 := by rfl

/-! ### Two-sided LCST (Section 5) -/

/-- Left 1D temporal kernel $\mathcal{K}_{e_t}^{M_1}(w_t, t)$ (Definition `\ref{df5.1}`,
eq. `\ref{eq5.2}`). -/
noncomputable def leftKernel (M₁ : SL(2, ℝ)) (wₜ t : ℝ) : STA :=
  (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) •
    expEt ((M₁ 0 0 * t ^ 2 + M₁ 1 1 * wₜ ^ 2 - 2 * t * wₜ) / (2 * M₁ 0 1))

theorem leftKernel_apply (M₁ : SL(2, ℝ)) (wₜ t : ℝ) :
    leftKernel M₁ wₜ t = (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) •
      expEt ((M₁ 0 0 * t ^ 2 + M₁ 1 1 * wₜ ^ 2 - 2 * t * wₜ) / (2 * M₁ 0 1)) := by rfl

/-- Conjugate left kernel $\mathcal{K}_{-e_t}^{M_1}(w_t, t)$ (Theorem `\ref{thm5.1}`,
eq. `\ref{eq5.3}`). -/
noncomputable def leftKernelNeg (M₁ : SL(2, ℝ)) (wₜ t : ℝ) : STA :=
  (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) •
    expEt (-((M₁ 0 0 * t ^ 2 + M₁ 1 1 * wₜ ^ 2 - 2 * t * wₜ) / (2 * M₁ 0 1)))

theorem leftKernelNeg_apply (M₁ : SL(2, ℝ)) (wₜ t : ℝ) :
    leftKernelNeg M₁ wₜ t = (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) •
      expEt (-((M₁ 0 0 * t ^ 2 + M₁ 1 1 * wₜ ^ 2 - 2 * t * wₜ) / (2 * M₁ 0 1))) := by rfl

/-- Right 3D spatial kernel $\mathcal{K}_{i_3}^{M_2}(\underline{x}, \underline{w})$
(Definition `\ref{df5.1}`, eq. `\ref{eq5.2}` with 3D normalization $(2\pi |B_2|)^{-3/2}$; see
Erratum 7). -/
noncomputable def rightKernel (M₂ : SL(2, ℝ)) (x w : EuclideanSpace ℝ (Fin 3)) : STA :=
  lcstKernel M₂ x w

theorem rightKernel_apply (M₂ : SL(2, ℝ)) (x w : EuclideanSpace ℝ (Fin 3)) :
    rightKernel M₂ x w = lcstKernel M₂ x w := by rfl

/-- Conjugate right kernel $\mathcal{K}_{-i_3}^{M_2}(\underline{x}, \underline{w})$
(Theorem `\ref{thm5.1}`, eq. `\ref{eq5.3}`). -/
noncomputable def rightKernelNeg (M₂ : SL(2, ℝ)) (x w : EuclideanSpace ℝ (Fin 3)) : STA :=
  lcstKernelNeg M₂ x w

theorem rightKernelNeg_apply (M₂ : SL(2, ℝ)) (x w : EuclideanSpace ℝ (Fin 3)) :
    rightKernelNeg M₂ x w = lcstKernelNeg M₂ x w := by rfl

/-- Two-sided linear canonical space-time transform $\mathcal{L}_{M_1, M_2}[h](\boldsymbol{w})$
(Definition `\ref{df5.1}`, eq. `\ref{eq5.1}`). -/
noncomputable def twoSidedLcst (M₁ M₂ : SL(2, ℝ)) (h : SpaceTime → STA) (w : SpaceTime) : STA :=
  ∫ x : SpaceTime, leftKernel M₁ w.1 x.1 * h x * rightKernel M₂ x.2 w.2

theorem twoSidedLcst_apply (M₁ M₂ : SL(2, ℝ)) (h : SpaceTime → STA) (w : SpaceTime) :
    twoSidedLcst M₁ M₂ h w =
      ∫ x : SpaceTime, leftKernel M₁ w.1 x.1 * h x * rightKernel M₂ x.2 w.2 := by rfl

/-- Inverse two-sided LCST (Theorem `\ref{thm5.1}`, eq. `\ref{eq5.3}`). -/
noncomputable def invTwoSidedLcst (M₁ M₂ : SL(2, ℝ)) (H : SpaceTime → STA)
    (x : SpaceTime) : STA :=
  ∫ w : SpaceTime, leftKernelNeg M₁ w.1 x.1 * H w * rightKernelNeg M₂ x.2 w.2

theorem invTwoSidedLcst_apply (M₁ M₂ : SL(2, ℝ)) (H : SpaceTime → STA) (x : SpaceTime) :
    invTwoSidedLcst M₁ M₂ H x =
      ∫ w : SpaceTime, leftKernelNeg M₁ w.1 x.1 * H w * rightKernelNeg M₂ x.2 w.2 := by rfl

/-! ### Convolutions and Multi-Index Reflections (Sections 4 & 5) -/

/-- Standard space-time convolution $(a \star b)(\boldsymbol{x})$ (eq. `\ref{eq4.1}`). -/
noncomputable def stConv (a b : SpaceTime → STA) (x : SpaceTime) : STA :=
  ∫ y : SpaceTime, a y * b (x - y)

theorem stConv_apply (a b : SpaceTime → STA) (x : SpaceTime) :
    stConv a b x = ∫ y : SpaceTime, a y * b (x - y) := by rfl

/-- Mustard convolution $(a \star_M b)(\boldsymbol{x})$ defined via
$\mathcal{F}_{\mathrm{SFT}}^{-1}(\mathcal{F}_{\mathrm{SFT}}[a]\,\mathcal{F}_{\mathrm{SFT}}[b])$
(eq. `\ref{eq4.2}`). -/
noncomputable def mustardConv (a b : SpaceTime → STA) (x : SpaceTime) : STA :=
  invSft (fun w ↦ sft a w * sft b w) x

theorem mustardConv_apply (a b : SpaceTime → STA) (x : SpaceTime) :
    mustardConv a b x = invSft (fun w ↦ sft a w * sft b w) x := by rfl

/-- Modified LCST convolution $(f \odot_A g)(\boldsymbol{x})$ (Definition `\ref{df4.1}`,
eq. `\ref{eq4.7}` with right chirp ensuring Theorem `\ref{thm4.2}`). -/
noncomputable def lcstConv (A : SL(2, ℝ)) (f g : SpaceTime → STA) (x : SpaceTime) : STA :=
  mustardConv (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) g x *
    expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))

theorem lcstConv_apply (A : SL(2, ℝ)) (f g : SpaceTime → STA) (x : SpaceTime) :
    lcstConv A f g x =
      mustardConv (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) g x *
        expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) := by rfl

/-- Modified LCST spectral convolution $(F \otimes_A G)(\boldsymbol{w})$ (Definition `\ref{df4.2}`,
eq. `\ref{eq4.12}` with right chirp ensuring Theorem `\ref{thm4.3}`). -/
noncomputable def lcstProdConv (A : SL(2, ℝ)) (F G : SpaceTime → STA) (w : SpaceTime) : STA :=
  stConv (fun u ↦ F u * expI3 (-(A 1 1 / (2 * A 0 1) * ‖u.2‖ ^ 2))) G w *
    expI3 (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2)

theorem lcstProdConv_apply (A : SL(2, ℝ)) (F G : SpaceTime → STA) (w : SpaceTime) :
    lcstProdConv A F G w =
      stConv (fun u ↦ F u * expI3 (-(A 1 1 / (2 * A 0 1) * ‖u.2‖ ^ 2))) G w *
        expI3 (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2) := by rfl

/-- Frequency phase factor $\lambda_{e_t}(\boldsymbol{w})$ for the two-sided LCST convolution
(Definition `\ref{df5.2}`, eq. `\ref{eq5.5}`). -/
noncomputable def lambdaEt (M₁ M₂ : SL(2, ℝ)) (w : SpaceTime) : STA :=
  ((2 * Real.pi) ^ (2 : ℕ) * Real.sqrt |M₁ 0 1| * |M₂ 0 1| ^ (7 / 2 : ℝ)) •
    expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1) + M₂ 1 1 * ‖w.2‖ ^ 2 / (2 * M₂ 0 1))

theorem lambdaEt_apply (M₁ M₂ : SL(2, ℝ)) (w : SpaceTime) :
    lambdaEt M₁ M₂ w =
      ((2 * Real.pi) ^ (2 : ℕ) * Real.sqrt |M₁ 0 1| * |M₂ 0 1| ^ (7 / 2 : ℝ)) •
        expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1) + M₂ 1 1 * ‖w.2‖ ^ 2 / (2 * M₂ 0 1)) := by rfl

/-- Two-sided LCST convolution $(f \star_N g)(\boldsymbol{x})$ (Definition `\ref{df5.2}`,
eq. `\ref{eq5.4}`). -/
noncomputable def twoSidedLcstConv (M₁ M₂ : SL(2, ℝ)) (f g : SpaceTime → STA)
    (x : SpaceTime) : STA :=
  ∫ w : SpaceTime, ∫ y : SpaceTime, ∫ z : SpaceTime,
    lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 * f y *
      rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 * g z * rightKernel M₂ z.2 w.2 *
      rightKernelNeg M₂ x.2 w.2

theorem twoSidedLcstConv_apply (M₁ M₂ : SL(2, ℝ)) (f g : SpaceTime → STA)
    (x : SpaceTime) :
    twoSidedLcstConv M₁ M₂ f g x =
      ∫ w : SpaceTime, ∫ y : SpaceTime, ∫ z : SpaceTime,
        lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 * f y *
          rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 * g z * rightKernel M₂ z.2 w.2 *
          rightKernelNeg M₂ x.2 w.2 := by rfl

/-- Multi-index space-time reflection $h^{(\phi_1, \phi_2)}(t, \underline{x}) =
h((-1)^{\phi_1} t, (-1)^{\phi_2} \underline{x})$ for $\phi_1, \phi_2 \in \mathrm{Fin}\ 2$
(eq. `\ref{eq5.7}`). -/
def reflectST (φ₁ φ₂ : Fin 2) (h : SpaceTime → STA) (x : SpaceTime) : STA :=
  h ((if φ₁ = 0 then x.1 else -x.1), (if φ₂ = 0 then x.2 else -x.2))

theorem reflectST_apply (φ₁ φ₂ : Fin 2) (h : SpaceTime → STA) (x : SpaceTime) :
    reflectST φ₁ φ₂ h x =
      h ((if φ₁ = 0 then x.1 else -x.1), (if φ₂ = 0 then x.2 else -x.2)) := by rfl

/-- Eight-term split and reflected standard-convolution sum appearing in Theorem `\ref{thm4.1}`
(eq. `\ref{eq4.3}`) and Theorem `\ref{thm5.2}` (eq. `\ref{eq5.8}`). -/
noncomputable def eightTermSplitConv (a b : SpaceTime → STA) (x : SpaceTime) : STA :=
  let xRefl : SpaceTime := (x.1, -x.2)
  splitPlus (stConv (fun y ↦ splitPlus (a y)) (fun z ↦ splitPlus (b z)) x) +
    splitMinus (stConv (fun y ↦ splitPlus (a y))
      (reflectST 1 1 (fun z ↦ splitPlus (b z))) xRefl) +
    splitPlus (stConv (fun y ↦ splitPlus (a y))
      (reflectST 1 0 (fun z ↦ splitMinus (b z))) x) +
    splitMinus (stConv (fun y ↦ splitPlus (a y))
      (reflectST 0 1 (fun z ↦ splitMinus (b z))) xRefl) +
    splitPlus (stConv (fun y ↦ splitMinus (a y))
      (reflectST 0 1 (fun z ↦ splitPlus (b z))) xRefl) +
    splitMinus (stConv (fun y ↦ splitMinus (a y))
      (reflectST 1 0 (fun z ↦ splitPlus (b z))) x) +
    splitPlus (stConv (fun y ↦ splitMinus (a y))
      (reflectST 1 1 (fun z ↦ splitMinus (b z))) xRefl) +
    splitMinus (stConv (fun y ↦ splitMinus (a y)) (fun z ↦ splitMinus (b z)) x)

theorem eightTermSplitConv_apply (a b : SpaceTime → STA) (x : SpaceTime) :
    eightTermSplitConv a b x =
      let xRefl : SpaceTime := (x.1, -x.2)
      splitPlus (stConv (fun y ↦ splitPlus (a y)) (fun z ↦ splitPlus (b z)) x) +
        splitMinus (stConv (fun y ↦ splitPlus (a y))
          (reflectST 1 1 (fun z ↦ splitPlus (b z))) xRefl) +
        splitPlus (stConv (fun y ↦ splitPlus (a y))
          (reflectST 1 0 (fun z ↦ splitMinus (b z))) x) +
        splitMinus (stConv (fun y ↦ splitPlus (a y))
          (reflectST 0 1 (fun z ↦ splitMinus (b z))) xRefl) +
        splitPlus (stConv (fun y ↦ splitMinus (a y))
          (reflectST 0 1 (fun z ↦ splitPlus (b z))) xRefl) +
        splitMinus (stConv (fun y ↦ splitMinus (a y))
          (reflectST 1 0 (fun z ↦ splitPlus (b z))) x) +
        splitPlus (stConv (fun y ↦ splitMinus (a y))
          (reflectST 1 1 (fun z ↦ splitMinus (b z))) xRefl) +
        splitMinus (stConv (fun y ↦ splitMinus (a y)) (fun z ↦ splitMinus (b z)) x) := by rfl

/-! ### Fourier Integral Reduction Lemmas via $\pm$-Splitting -/

/-- Euclidean Hilbert space `WithLp 2 SpaceTime` carrying Mathlib's `𝓕` and `𝓕⁻`. -/
abbrev SpaceTimeL2 : Type := WithLp 2 SpaceTime

/-- Exact integrand rewrite for the $h_+$ component of `sft`. -/
theorem sft_integrand_splitPlus (f : SpaceTime → STA) (w x : SpaceTime) :
    expEt (-w.1 * x.1) * splitPlus (f x) * expI3 (-⟪x.2, w.2⟫) =
      𝐞 (-⟪WithLp.toLp 2 x,
        WithLp.toLp 2 (w.1 / (2 * Real.pi), -(1 / (2 * Real.pi)) • w.2)⟫) •
        splitPlus (f x) := by
  have h1 := expEt_mul_splitPlus_mul_expI3 (-w.1 * x.1) (-⟪x.2, w.2⟫) (f x)
  rw [h1.1.trans h1.2, expEt_mul_eq_cexp_smul, Circle.smul_def, Real.fourierChar_apply]
  congr 2
  rw [WithLp.prod_inner_apply, real_inner_smul_right, real_inner_comm]
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Exact integrand rewrite for the $h_-$ component of `sft`. -/
theorem sft_integrand_splitMinus (f : SpaceTime → STA) (w x : SpaceTime) :
    expEt (-w.1 * x.1) * splitMinus (f x) * expI3 (-⟪x.2, w.2⟫) =
      𝐞 (-⟪WithLp.toLp 2 x,
        WithLp.toLp 2 (w.1 / (2 * Real.pi), (1 / (2 * Real.pi)) • w.2)⟫) •
        splitMinus (f x) := by
  have h1 := expEt_mul_splitMinus_mul_expI3 (-w.1 * x.1) (-⟪x.2, w.2⟫) (f x)
  rw [h1.1.trans h1.2, expEt_mul_eq_cexp_smul, Circle.smul_def, Real.fourierChar_apply]
  congr 2
  rw [WithLp.prod_inner_apply, real_inner_smul_right, real_inner_comm]
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Decomposition of `sft` into standard Mathlib Fourier transforms `𝓕` on `SpaceTimeL2`. -/
theorem sft_eq_fourier_split {f : SpaceTime → STA} (hf : Integrable f) (w : SpaceTime) :
    sft f w =
      (𝓕 (fun p : SpaceTimeL2 ↦ splitPlus (f (WithLp.ofLp p)))
        (WithLp.toLp 2 (w.1 / (2 * Real.pi), -(1 / (2 * Real.pi)) • w.2))) +
      (𝓕 (fun p : SpaceTimeL2 ↦ splitMinus (f (WithLp.ofLp p)))
        (WithLp.toLp 2 (w.1 / (2 * Real.pi), (1 / (2 * Real.pi)) • w.2))) := by
  have hmp_to : MeasurePreserving (@WithLp.toLp 2 SpaceTime) := WithLp.volume_preserving_toLp _ _
  have hmp_of : MeasurePreserving (@WithLp.ofLp 2 SpaceTime) := WithLp.volume_preserving_ofLp _ _
  have hplus_int : Integrable (fun p : SpaceTimeL2 ↦ splitPlus (f (WithLp.ofLp p))) :=
    hmp_of.integrable_comp_of_integrable (splitPlus.toContinuousLinearMap.integrable_comp hf)
  have hminus_int : Integrable (fun p : SpaceTimeL2 ↦ splitMinus (f (WithLp.ofLp p))) :=
    hmp_of.integrable_comp_of_integrable (splitMinus.toContinuousLinearMap.integrable_comp hf)
  have h1 : Integrable (fun x : SpaceTime ↦
      expEt (-w.1 * x.1) * splitPlus (f x) * expI3 (-⟪x.2, w.2⟫)) := by
    simp_rw [sft_integrand_splitPlus]
    exact hmp_to.integrable_comp_of_integrable
      ((Real.fourierIntegral_convergent_iff _).mpr hplus_int)
  have h2 : Integrable (fun x : SpaceTime ↦
      expEt (-w.1 * x.1) * splitMinus (f x) * expI3 (-⟪x.2, w.2⟫)) := by
    simp_rw [sft_integrand_splitMinus]
    exact hmp_to.integrable_comp_of_integrable
      ((Real.fourierIntegral_convergent_iff _).mpr hminus_int)
  have hsplit : (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * f x * expI3 (-⟪x.2, w.2⟫)) =
      (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * splitPlus (f x) * expI3 (-⟪x.2, w.2⟫) +
        expEt (-w.1 * x.1) * splitMinus (f x) * expI3 (-⟪x.2, w.2⟫)) := by
    funext x
    conv_lhs => rw [← splitPlus_add_splitMinus (f x)]
    noncomm_ring
  have hns : (NormedSpace.complexToReal : NormedSpace ℝ STA) =
      instInnerProductSpaceSTA.toNormedSpace := by
    ext r x
    exact IsScalarTower.algebraMap_smul ℂ r x
  have hme : MeasurableEmbedding (@WithLp.toLp 2 SpaceTime) :=
    (MeasurableEquiv.toLp 2 SpaceTime).measurableEmbedding
  have hic : ∀ g : SpaceTimeL2 → STA,
      @integral SpaceTime STA _ NormedSpace.complexToReal _ volume (fun x ↦ g (WithLp.toLp 2 x)) =
        @integral SpaceTimeL2 STA _ NormedSpace.complexToReal _ volume g := by
    intro g
    convert hmp_to.integral_comp hme g
  rw [sft, hsplit, integral_add h1 h2]
  simp_rw [sft_integrand_splitPlus, sft_integrand_splitMinus, Real.fourier_eq]
  rw [← hic, ← hic]
  congr 1 <;> convert rfl

end Papers.arxiv_2405_10990
