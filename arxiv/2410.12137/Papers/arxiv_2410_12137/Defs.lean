module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yong Long, "Boundary behavior of
   alppha-harmonic functions and their Riesz-Fejer inequalities", arXiv:2410.12137,
   https://arxiv.org/abs/2410.12137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Complex.Poisson.Integral

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Core Definitions for $\alpha$-Harmonic Functions and Riesz–Fejér Constants

This module defines the fundamental differential operators, Poisson-type kernels, integral means,
Hardy spaces, subharmonic radii, and Riesz–Fejér constants studied in Bo-Yong Long's paper
*Boundary behavior of $\alpha$-harmonic functions and their Riesz-Fejér inequalities*
(`arXiv:2410.12137`).

## Main declarations

* `Papers.arxiv_2410_12137.unitDisk`, `Papers.arxiv_2410_12137.unitCircle`: the open unit
  disk $\mathbb{D}$ and unit circle $\mathbb{T}$ in $\mathbb{C}$.
* `Papers.arxiv_2410_12137.alphaOperator`, `Papers.arxiv_2410_12137.alphaOperatorReal`: the
  second-order elliptic operator $T_\alpha$ on $\mathbb{D}$.
* `Papers.arxiv_2410_12137.IsAlphaHarmonic`, `Papers.arxiv_2410_12137.IsAlphaHarmonicReal`:
  $C^2$ solutions to $T_\alpha(u) = 0$ on $\mathbb{D}$.
* `Papers.arxiv_2410_12137.alphaNormConst`, `Papers.arxiv_2410_12137.alphaPoissonKernel`,
  `Papers.arxiv_2410_12137.alphaPoissonIntegral`,
  `Papers.arxiv_2410_12137.alphaPoissonIntegralReal`: the normalizing constant $c_\alpha$, the
  $\alpha$-Poisson kernel $K_\alpha$, and the Poisson-type extension $P_\alpha[f]$.
* `Papers.arxiv_2410_12137.diskIntegralMean`,
  `Papers.arxiv_2410_12137.InAlphaHardySpace`: the $L^p$ integral means $M_p(r, f)$ and the
  $\alpha$-harmonic Hardy space $h_\alpha^p(\mathbb{D})$.
* `Papers.arxiv_2410_12137.subharmonicRadius`: the subharmonicity radius $r_0(\alpha)$ of
  nonnegative $\alpha$-Poisson integrals.
* `Papers.arxiv_2410_12137.rieszFejerAlphaConst`: the constant $C(\alpha, p)$ in the
  $\alpha$-harmonic Riesz–Fejér inequality and its specialization
  $C(0, p) = \frac{1}{2}\sec^p(\pi/(2p))$.

## Source correspondence

Source: `main.tex` (`arXiv:2410.12137`):
* Section 1.0 (`\label{1.1}`–`\label{1.4}`): `alphaOperator`, `IsAlphaHarmonic`,
  `alphaNormConst`, `alphaPoissonKernel`, `alphaPoissonIntegral`.
* Section 1.3: `subharmonicRadius`.
* Section 1.4 (`\label{1.9}`–`\label{1.10}`): `rieszFejerAlphaConst`.
* Section 2.4: `diskIntegralMean`, `InAlphaHardySpace`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_12137

open Complex Filter InnerProductSpace Metric MeasureTheory Real Set
open scoped Real Topology

/-! ### Unit disk and unit circle -/

/-- The open unit disk $\mathbb{D} = \{z \in \mathbb{C} : \|z\| < 1\}$. -/
abbrev unitDisk : Set ℂ := Metric.ball (0 : ℂ) 1

/-- The unit circle $\mathbb{T} = \{z \in \mathbb{C} : \|z\| = 1\}$. -/
abbrev unitCircle : Set ℂ := Metric.sphere (0 : ℂ) 1

theorem mem_unitDisk_iff {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 := by
  simp [unitDisk]

theorem mem_unitCircle_iff {z : ℂ} : z ∈ unitCircle ↔ ‖z‖ = 1 := by
  simp [unitCircle]

/-! ### The second-order elliptic operator $T_\alpha$ and $\alpha$-harmonicity -/

/-- The second-order elliptic partial differential operator $T_\alpha$ on $\mathbb{D}$ for
complex-valued functions, where
$z\partial_z u + \bar{z}\partial_{\bar{z}} u = D_{\mathbb{R}}u(z)(z)$
and $\Delta = 4\partial_z \partial_{\bar{z}}$ is the Euclidean Laplacian on $\mathbb{C}$. -/
def alphaOperator (α : ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((-(α ^ 2 / 4) * (1 - ‖z‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) * u z +
    ((α / 2 * (1 - ‖z‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) * fderiv ℝ u z z +
    (((1 / 4 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-α) : ℝ) : ℂ) * Laplacian.laplacian u z

/-- Unfolding lemma for `alphaOperator`. -/
theorem alphaOperator_def (α : ℝ) (u : ℂ → ℂ) (z : ℂ) :
    alphaOperator α u z =
      ((-(α ^ 2 / 4) * (1 - ‖z‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) * u z +
        ((α / 2 * (1 - ‖z‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) * fderiv ℝ u z z +
        (((1 / 4 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-α) : ℝ) : ℂ) * Laplacian.laplacian u z :=
  rfl

/-- Real-valued version of the second-order elliptic operator $T_\alpha$ on $\mathbb{D}$. -/
def alphaOperatorReal (α : ℝ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(α ^ 2 / 4) * (1 - ‖z‖ ^ 2) ^ (-α - 1) * u z +
    (α / 2) * (1 - ‖z‖ ^ 2) ^ (-α - 1) * fderiv ℝ u z z +
    (1 / 4 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-α) * Laplacian.laplacian u z

/-- Unfolding lemma for `alphaOperatorReal`. -/
theorem alphaOperatorReal_def (α : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    alphaOperatorReal α u z =
      -(α ^ 2 / 4) * (1 - ‖z‖ ^ 2) ^ (-α - 1) * u z +
        (α / 2) * (1 - ‖z‖ ^ 2) ^ (-α - 1) * fderiv ℝ u z z +
        (1 / 4 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-α) * Laplacian.laplacian u z :=
  rfl

/-- Compatibility between `alphaOperator` on `(u · : ℂ)` and `alphaOperatorReal` for real-valued
functions. -/
theorem alphaOperator_ofReal (α : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    alphaOperator α (fun w ↦ (u w : ℂ)) z = (alphaOperatorReal α u z : ℂ) := by
  have hfderiv : fderiv ℝ (fun w ↦ (u w : ℂ)) z z = (fderiv ℝ u z z : ℂ) := by
    have hcomp : (fun w ↦ (u w : ℂ)) = Complex.ofRealCLM ∘ u := rfl
    by_cases hu : DifferentiableAt ℝ u z
    · rw [hcomp, fderiv_comp z Complex.ofRealCLM.differentiableAt hu]
      simp
    · have hnot : ¬ DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z := by
        intro hd
        have hre : DifferentiableAt ℝ (Complex.reCLM ∘ fun w ↦ (u w : ℂ)) z :=
          Complex.reCLM.differentiableAt.comp z hd
        exact hu hre
      rw [fderiv_zero_of_not_differentiableAt hu, fderiv_zero_of_not_differentiableAt hnot]
      simp
  have hlap : Laplacian.laplacian (fun w ↦ (u w : ℂ)) z = (Laplacian.laplacian u z : ℂ) := by
    have hdiff_iff : ∀ w, DifferentiableAt ℝ (fun y ↦ (u y : ℂ)) w ↔ DifferentiableAt ℝ u w := by
      intro w
      refine ⟨fun hw ↦ ?_, fun hw ↦ Complex.ofRealCLM.differentiableAt.comp w hw⟩
      have hre : (Complex.reCLM ∘ fun y ↦ (u y : ℂ)) = u := by
        ext y
        simp
      rw [← hre]
      exact Complex.reCLM.differentiableAt.comp w hw
    have hfd_re : fderiv ℝ u =
        (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM) ∘ fderiv ℝ (fun y ↦ (u y : ℂ)) := by
      ext w v
      by_cases hw : DifferentiableAt ℝ u w
      · have hwc : DifferentiableAt ℝ (fun y ↦ (u y : ℂ)) w := (hdiff_iff w).mpr hw
        have hre : (Complex.reCLM ∘ fun y ↦ (u y : ℂ)) = u := by
          ext y
          simp
        conv_lhs => rw [← hre]
        rw [fderiv_comp w Complex.reCLM.differentiableAt hwc]
        simp
      · have hwc : ¬ DifferentiableAt ℝ (fun y ↦ (u y : ℂ)) w := fun h ↦ hw ((hdiff_iff w).mp h)
        simp only [Function.comp_apply, fderiv_zero_of_not_differentiableAt hw,
          fderiv_zero_of_not_differentiableAt hwc, map_zero, zero_apply]
    have hfd_ofReal : fderiv ℝ (fun y ↦ (u y : ℂ)) =
        (ContinuousLinearMap.compL ℝ ℂ ℝ ℂ Complex.ofRealCLM) ∘ fderiv ℝ u := by
      ext w v
      by_cases hw : DifferentiableAt ℝ u w
      · have hof : (Complex.ofRealCLM ∘ u) = fun y ↦ (u y : ℂ) := rfl
        rw [← hof, fderiv_comp w Complex.ofRealCLM.differentiableAt hw]
        simp
      · have hwc : ¬ DifferentiableAt ℝ (fun y ↦ (u y : ℂ)) w := fun h ↦ hw ((hdiff_iff w).mp h)
        simp only [Function.comp_apply, fderiv_zero_of_not_differentiableAt hw,
          fderiv_zero_of_not_differentiableAt hwc, map_zero, zero_apply]
    have hfd_diff_iff :
        DifferentiableAt ℝ (fderiv ℝ (fun y ↦ (u y : ℂ))) z ↔
          DifferentiableAt ℝ (fderiv ℝ u) z := by
      refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
      · rw [hfd_re]
        exact (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).differentiableAt.comp z hd
      · rw [hfd_ofReal]
        exact (ContinuousLinearMap.compL ℝ ℂ ℝ ℂ Complex.ofRealCLM).differentiableAt.comp z hd
    have hdir : ∀ d : ℂ, (fun w ↦ fderiv ℝ (fun y ↦ (u y : ℂ)) w d) =
        Complex.ofRealCLM ∘ (fun w ↦ fderiv ℝ u w d) := by
      intro d
      ext w
      rw [hfd_ofReal]
      simp
    by_cases hd : DifferentiableAt ℝ (fderiv ℝ u) z
    · have hdc : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ (u y : ℂ))) z := hfd_diff_iff.mpr hd
      rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdc,
        TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hd,
        hdir 1, hdir Complex.I]
      have hd1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w 1) z :=
        hd.clm_apply (differentiableAt_const 1)
      have hdI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w Complex.I) z :=
        hd.clm_apply (differentiableAt_const Complex.I)
      rw [fderiv_comp z Complex.ofRealCLM.differentiableAt hd1,
        fderiv_comp z Complex.ofRealCLM.differentiableAt hdI]
      simp
    · have hdc : ¬ DifferentiableAt ℝ (fderiv ℝ (fun y ↦ (u y : ℂ))) z :=
        fun h ↦ hd (hfd_diff_iff.mp h)
      rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
        fderiv_zero_of_not_differentiableAt hdc, fderiv_zero_of_not_differentiableAt hd]
      simp
  simp only [alphaOperator_def, alphaOperatorReal_def, hfderiv, hlap, Complex.ofReal_add,
    Complex.ofReal_mul]

/-- A function $u : \mathbb{C} \to \mathbb{C}$ is $\alpha$-harmonic on $\mathbb{D}$ if it is $C^2$
on $\mathbb{D}$ and satisfies $T_\alpha(u) = 0$ on $\mathbb{D}$. -/
def IsAlphaHarmonic (α : ℝ) (u : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ 2 u unitDisk ∧ ∀ z ∈ unitDisk, alphaOperator α u z = 0

/-- Unfolding lemma for `IsAlphaHarmonic`. -/
theorem isAlphaHarmonic_def (α : ℝ) (u : ℂ → ℂ) :
    IsAlphaHarmonic α u =
      (ContDiffOn ℝ 2 u unitDisk ∧ ∀ z ∈ unitDisk, alphaOperator α u z = 0) :=
  rfl

/-- A real-valued function $u : \mathbb{C} \to \mathbb{R}$ is $\alpha$-harmonic on $\mathbb{D}$
if it is $C^2$ on $\mathbb{D}$ and satisfies $T_\alpha(u) = 0$ on $\mathbb{D}$. -/
def IsAlphaHarmonicReal (α : ℝ) (u : ℂ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u unitDisk ∧ ∀ z ∈ unitDisk, alphaOperatorReal α u z = 0

/-- Unfolding lemma for `IsAlphaHarmonicReal`. -/
theorem isAlphaHarmonicReal_def (α : ℝ) (u : ℂ → ℝ) :
    IsAlphaHarmonicReal α u =
      (ContDiffOn ℝ 2 u unitDisk ∧ ∀ z ∈ unitDisk, alphaOperatorReal α u z = 0) :=
  rfl

/-- Clearing the positive factor $\frac{1}{4}(1 - \|z\|^2)^{-\alpha - 1}$ on $\mathbb{D}$:
$T_\alpha(u)(z) = 0$ holds if and only if
$(1 - \|z\|^2)\Delta u(z) = \alpha^2 u(z) - 2\alpha D_{\mathbb{R}} u(z)(z)$. -/
theorem alphaOperatorReal_eq_zero_iff (α : ℝ) (u : ℂ → ℝ) {z : ℂ} (hz : z ∈ unitDisk) :
    alphaOperatorReal α u z = 0 ↔
      (1 - ‖z‖ ^ 2) * Laplacian.laplacian u z = α ^ 2 * u z - 2 * α * fderiv ℝ u z z := by
  have h1r : 0 < 1 - ‖z‖ ^ 2 := by
    rw [mem_unitDisk_iff] at hz
    nlinarith [norm_nonneg z]
  have hpow_pos : 0 < (1 - ‖z‖ ^ 2) ^ (-α - 1) := Real.rpow_pos_of_pos h1r _
  have hpow_split : (1 - ‖z‖ ^ 2) ^ (-α) = (1 - ‖z‖ ^ 2) ^ (-α - 1) * (1 - ‖z‖ ^ 2) := by
    conv_lhs => rw [show -α = (-α - 1) + 1 by ring]
    rw [Real.rpow_add h1r, Real.rpow_one]
  rw [alphaOperatorReal_def, hpow_split]
  have hfac :
      -(α ^ 2 / 4) * (1 - ‖z‖ ^ 2) ^ (-α - 1) * u z +
        (α / 2) * (1 - ‖z‖ ^ 2) ^ (-α - 1) * fderiv ℝ u z z +
        (1 / 4 : ℝ) * ((1 - ‖z‖ ^ 2) ^ (-α - 1) * (1 - ‖z‖ ^ 2)) * Laplacian.laplacian u z =
      ((1 / 4 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-α - 1)) *
        ((1 - ‖z‖ ^ 2) * Laplacian.laplacian u z - (α ^ 2 * u z - 2 * α * fderiv ℝ u z z)) := by
    ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (h0 | h0)
    · linarith
    · exact sub_eq_zero.mp h0
  · intro h
    exact Or.inr (sub_eq_zero.mpr h)

/-- Complex version of `alphaOperatorReal_eq_zero_iff` on $\mathbb{D}$. -/
theorem alphaOperator_eq_zero_iff (α : ℝ) (u : ℂ → ℂ) {z : ℂ} (hz : z ∈ unitDisk) :
    alphaOperator α u z = 0 ↔
      (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * Laplacian.laplacian u z =
        ((α ^ 2 : ℝ) : ℂ) * u z - ((2 * α : ℝ) : ℂ) * fderiv ℝ u z z := by
  have h1r : 0 < 1 - ‖z‖ ^ 2 := by
    rw [mem_unitDisk_iff] at hz
    nlinarith [norm_nonneg z]
  have hpow_pos : 0 < (1 - ‖z‖ ^ 2) ^ (-α - 1) := Real.rpow_pos_of_pos h1r _
  have hpow_split : (1 - ‖z‖ ^ 2) ^ (-α) = (1 - ‖z‖ ^ 2) ^ (-α - 1) * (1 - ‖z‖ ^ 2) := by
    conv_lhs => rw [show -α = (-α - 1) + 1 by ring]
    rw [Real.rpow_add h1r, Real.rpow_one]
  rw [alphaOperator_def, hpow_split]
  have hfac :
      ((-(α ^ 2 / 4) * (1 - ‖z‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) * u z +
        ((α / 2 * (1 - ‖z‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) * fderiv ℝ u z z +
        (((1 / 4 : ℝ) * ((1 - ‖z‖ ^ 2) ^ (-α - 1) * (1 - ‖z‖ ^ 2)) : ℝ) : ℂ) *
          Laplacian.laplacian u z =
      (((1 / 4 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) *
        ((((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * Laplacian.laplacian u z -
          (((α ^ 2 : ℝ) : ℂ) * u z - ((2 * α : ℝ) : ℂ) * fderiv ℝ u z z)) := by
    push_cast
    ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (h0 | h0)
    · have : (1 / 4 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-α - 1) = 0 := Complex.ofReal_eq_zero.mp h0
      linarith
    · exact sub_eq_zero.mp h0
  · intro h
    exact Or.inr (sub_eq_zero.mpr h)

/-! ### The $\alpha$-Poisson kernel $K_\alpha$ and Poisson-type integral $P_\alpha[f]$ -/

/-- The normalization constant $c_\alpha = \Gamma(\alpha/2 + 1)^2 / \Gamma(1 + \alpha)$. -/
def alphaNormConst (α : ℝ) : ℝ :=
  Real.Gamma (α / 2 + 1) ^ 2 / Real.Gamma (1 + α)

/-- Unfolding lemma for `alphaNormConst`. -/
theorem alphaNormConst_def (α : ℝ) :
    alphaNormConst α = Real.Gamma (α / 2 + 1) ^ 2 / Real.Gamma (1 + α) :=
  rfl

/-- For $\alpha > -1$, the normalization constant $c_\alpha$ is strictly positive. -/
theorem alphaNormConst_pos {α : ℝ} (hα : -1 < α) : 0 < alphaNormConst α := by
  rw [alphaNormConst_def]
  have h1 : 0 < α / 2 + 1 := by linarith
  have h2 : 0 < 1 + α := by linarith
  exact div_pos (sq_pos_of_pos (Real.Gamma_pos_of_pos h1)) (Real.Gamma_pos_of_pos h2)

/-- At $\alpha = 0$, $c_0 = 1$. -/
@[simp]
theorem alphaNormConst_zero : alphaNormConst 0 = 1 := by
  simp [alphaNormConst_def]

/-- The real-kernel $\alpha$-Poisson kernel
$K_\alpha(z) = c_\alpha \frac{(1 - \|z\|^2)^{\alpha + 1}}{\|1 - z\|^{\alpha + 2}}$. -/
def alphaPoissonKernel (α : ℝ) (z : ℂ) : ℝ :=
  alphaNormConst α * (1 - ‖z‖ ^ 2) ^ (α + 1) / ‖1 - z‖ ^ (α + 2)

/-- Unfolding lemma for `alphaPoissonKernel`. -/
theorem alphaPoissonKernel_def (α : ℝ) (z : ℂ) :
    alphaPoissonKernel α z = alphaNormConst α * (1 - ‖z‖ ^ 2) ^ (α + 1) / ‖1 - z‖ ^ (α + 2) :=
  rfl

/-- For $\alpha > -1$ and $z \in \mathbb{D}$, $K_\alpha(z) > 0$. -/
theorem alphaPoissonKernel_pos {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : z ∈ unitDisk) :
    0 < alphaPoissonKernel α z := by
  rw [mem_unitDisk_iff] at hz
  have h1r : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1z : 0 < ‖1 - z‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    rw [← h, norm_one] at hz
    linarith
  rw [alphaPoissonKernel_def]
  exact div_pos (mul_pos (alphaNormConst_pos hα) (Real.rpow_pos_of_pos h1r _))
    (Real.rpow_pos_of_pos h1z _)

/-- For $\alpha > -1$ and $z \in \mathbb{D}$, $0 \le K_\alpha(z)$. -/
theorem alphaPoissonKernel_nonneg {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : z ∈ unitDisk) :
    0 ≤ alphaPoissonKernel α z :=
  (alphaPoissonKernel_pos hα hz).le

/-- Rotation invariance of norm on $\mathbb{T}$: $\|z \bar{\zeta}\| = \|z\|$ for
$\zeta \in \mathbb{T}$. -/
theorem norm_mul_star_of_mem_unitCircle (z : ℂ) {ζ : ℂ} (hζ : ζ ∈ unitCircle) :
    ‖z * star ζ‖ = ‖z‖ := by
  rw [mem_unitCircle_iff] at hζ
  rw [norm_mul, norm_star, hζ, mul_one]

/-- At $\alpha = 0$, $K_0(w \bar{\zeta})$ coincides with the classical planar Poisson kernel
`poissonKernel 0 w ζ` for $\zeta \in \mathbb{T}$. -/
theorem alphaPoissonKernel_zero_eq_poissonKernel (w : ℂ) {ζ : ℂ} (hζ : ζ ∈ unitCircle) :
    alphaPoissonKernel 0 (w * star ζ) = poissonKernel 0 w ζ := by
  have hζ1 : ‖ζ‖ = 1 := mem_unitCircle_iff.mp hζ
  have hnorm_prod : ‖w * star ζ‖ = ‖w‖ := norm_mul_star_of_mem_unitCircle w hζ
  have hnorm_sub : ‖1 - w * star ζ‖ = ‖ζ - w‖ := by
    have hmul : ζ * (1 - w * star ζ) = ζ - w := by
      have hζs : ζ * star ζ = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ1]
        norm_num
      calc
        ζ * (1 - w * star ζ) = ζ - w * (ζ * star ζ) := by ring
        _ = ζ - w := by rw [hζs, mul_one]
    calc
      ‖1 - w * star ζ‖ = ‖ζ‖ * ‖1 - w * star ζ‖ := by rw [hζ1, one_mul]
      _ = ‖ζ * (1 - w * star ζ)‖ := (norm_mul _ _).symm
      _ = ‖ζ - w‖ := by rw [hmul]
  rw [alphaPoissonKernel_def, alphaNormConst_zero, one_mul, hnorm_prod, hnorm_sub,
    poissonKernel_def]
  simp [hζ1]

/-- The complex-valued $\alpha$-Poisson integral
$P_\alpha[f](z) = \frac{1}{2\pi}\int_0^{2\pi} K_\alpha(z e^{-it}) f(e^{it})\,dt$. -/
def alphaPoissonIntegral (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  circleAverage (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * f ζ) 0 1

/-- Unfolding lemma for `alphaPoissonIntegral`. -/
theorem alphaPoissonIntegral_def (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    alphaPoissonIntegral α f z =
      circleAverage (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * f ζ) 0 1 :=
  rfl

/-- The real-valued $\alpha$-Poisson integral
$P_\alpha[f](z) = \frac{1}{2\pi}\int_0^{2\pi} K_\alpha(z e^{-it}) f(e^{it})\,dt$. -/
def alphaPoissonIntegralReal (α : ℝ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  circleAverage (fun ζ ↦ alphaPoissonKernel α (z * star ζ) * f ζ) 0 1

/-- Unfolding lemma for `alphaPoissonIntegralReal`. -/
theorem alphaPoissonIntegralReal_def (α : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    alphaPoissonIntegralReal α f z =
      circleAverage (fun ζ ↦ alphaPoissonKernel α (z * star ζ) * f ζ) 0 1 :=
  rfl

/-- For real-valued boundary data, `alphaPoissonIntegral` is the coercion of
`alphaPoissonIntegralReal`. -/
theorem alphaPoissonIntegral_ofReal (α : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    alphaPoissonIntegral α (fun ζ ↦ (f ζ : ℂ)) z = (alphaPoissonIntegralReal α f z : ℂ) := by
  rw [alphaPoissonIntegral_def, alphaPoissonIntegralReal_def, circleAverage_def,
    circleAverage_def, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
  congr 1
  have hfun :
      (fun θ : ℝ ↦ (alphaPoissonKernel α (z * star (circleMap 0 1 θ)) : ℂ) *
        (f (circleMap 0 1 θ) : ℂ)) =
      (fun θ : ℝ ↦ ((alphaPoissonKernel α (z * star (circleMap 0 1 θ)) *
        f (circleMap 0 1 θ) : ℝ) : ℂ)) := by
    ext θ
    push_cast
    rfl
  rw [hfun]
  exact intervalIntegral.integral_ofReal

/-- At $\alpha = 0$, `alphaPoissonIntegralReal 0 f w` agrees with
`TauCeti.planarPoissonIntegral f 0 1 w`. -/
theorem alphaPoissonIntegralReal_zero_eq_planarPoissonIntegral (f : ℂ → ℝ) (w : ℂ) :
    alphaPoissonIntegralReal 0 f w = TauCeti.planarPoissonIntegral f 0 1 w := by
  rw [alphaPoissonIntegralReal_def, TauCeti.planarPoissonIntegral_def]
  refine circleAverage_congr_sphere fun ζ hζ ↦ ?_
  have hζ' : ζ ∈ unitCircle := by simpa [unitCircle] using hζ
  simp only [smul_eq_mul, Pi.mul_apply]
  rw [alphaPoissonKernel_zero_eq_poissonKernel w hζ']

/-- Boundary data agreeing on $\mathbb{T}$ have the same $\alpha$-Poisson integral. -/
theorem alphaPoissonIntegral_congr_unitCircle {α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (h : Set.EqOn f₁ f₂ unitCircle) (z : ℂ) :
    alphaPoissonIntegral α f₁ z = alphaPoissonIntegral α f₂ z := by
  rw [alphaPoissonIntegral_def, alphaPoissonIntegral_def]
  refine circleAverage_congr_sphere fun ζ hζ ↦ ?_
  have hζ' : ζ ∈ unitCircle := by simpa [unitCircle] using hζ
  rw [h hζ']

/-- Real-valued boundary data agreeing on $\mathbb{T}$ have the same $\alpha$-Poisson integral. -/
theorem alphaPoissonIntegralReal_congr_unitCircle {α : ℝ} {f₁ f₂ : ℂ → ℝ}
    (h : Set.EqOn f₁ f₂ unitCircle) (z : ℂ) :
    alphaPoissonIntegralReal α f₁ z = alphaPoissonIntegralReal α f₂ z := by
  rw [alphaPoissonIntegralReal_def, alphaPoissonIntegralReal_def]
  refine circleAverage_congr_sphere fun ζ hζ ↦ ?_
  have hζ' : ζ ∈ unitCircle := by simpa [unitCircle] using hζ
  rw [h hζ']

/-- Additivity of `alphaPoissonIntegralReal` for circle-integrable boundary data on $\mathbb{D}$. -/
theorem alphaPoissonIntegralReal_add {α : ℝ} {f₁ f₂ : ℂ → ℝ}
    (hf₁ : CircleIntegrable f₁ 0 1) (hf₂ : CircleIntegrable f₂ 0 1)
    {z : ℂ} (hz : z ∈ unitDisk) :
    alphaPoissonIntegralReal α (f₁ + f₂) z =
      alphaPoissonIntegralReal α f₁ z + alphaPoissonIntegralReal α f₂ z := by
  rw [mem_unitDisk_iff] at hz
  have hK : ContinuousOn (fun ζ ↦ alphaPoissonKernel α (z * star ζ)) (sphere 0 |1|) := by
    have hfun : (fun ζ ↦ alphaPoissonKernel α (z * star ζ)) =
        fun ζ ↦ alphaNormConst α * (1 - ‖z * star ζ‖ ^ 2) ^ (α + 1) /
          ‖1 - z * star ζ‖ ^ (α + 2) := by
      ext ζ
      exact alphaPoissonKernel_def α (z * star ζ)
    rw [hfun]
    refine ContinuousOn.div ?_ ?_ ?_
    · refine ContinuousOn.mul continuousOn_const ?_
      have hnorm : ∀ ζ ∈ sphere (0 : ℂ) |1|, 1 - ‖z * star ζ‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
        intro ζ hζ
        rw [abs_one] at hζ
        rw [norm_mul_star_of_mem_unitCircle z (by simpa [unitCircle] using hζ)]
      exact continuousOn_const.congr fun ζ hζ ↦ by rw [hnorm ζ hζ]
    · refine ContinuousOn.rpow_const ?_ fun ζ hζ ↦ Or.inl ?_
      · fun_prop
      · rw [abs_one] at hζ
        rw [norm_ne_zero_iff, sub_ne_zero]
        intro h
        have h1 : ‖z * star ζ‖ = 1 := by rw [← h, norm_one]
        rw [norm_mul_star_of_mem_unitCircle z (by simpa [unitCircle] using hζ)] at h1
        linarith
    · intro ζ hζ
      rw [abs_one] at hζ
      apply ne_of_gt
      refine Real.rpow_pos_of_pos ?_ _
      rw [norm_pos_iff, sub_ne_zero]
      intro h
      have h1 : ‖z * star ζ‖ = 1 := by rw [← h, norm_one]
      rw [norm_mul_star_of_mem_unitCircle z (by simpa [unitCircle] using hζ)] at h1
      linarith
  rw [alphaPoissonIntegralReal_def, alphaPoissonIntegralReal_def, alphaPoissonIntegralReal_def]
  have h1 := hf₁.continuousOn_smul hK
  have h2 := hf₂.continuousOn_smul hK
  convert circleAverage_add h1 h2 using 2
  ext ζ
  simp [mul_add]

/-- Scalar multiplication commutes with `alphaPoissonIntegralReal`. -/
theorem alphaPoissonIntegralReal_smul (α c : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    alphaPoissonIntegralReal α (c • f) z = c * alphaPoissonIntegralReal α f z := by
  rw [alphaPoissonIntegralReal_def, alphaPoissonIntegralReal_def]
  have hfun : (fun ζ ↦ alphaPoissonKernel α (z * star ζ) * (c • f) ζ) =
      c • (fun ζ ↦ alphaPoissonKernel α (z * star ζ) * f ζ) := by
    ext ζ
    simp [mul_left_comm]
  rw [hfun, circleAverage_smul, smul_eq_mul]

/-- Additivity of `alphaPoissonIntegral` for circle-integrable complex boundary data on
$\mathbb{D}$. -/
theorem alphaPoissonIntegral_add {α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf₁ : CircleIntegrable f₁ 0 1) (hf₂ : CircleIntegrable f₂ 0 1)
    {z : ℂ} (hz : z ∈ unitDisk) :
    alphaPoissonIntegral α (f₁ + f₂) z =
      alphaPoissonIntegral α f₁ z + alphaPoissonIntegral α f₂ z := by
  rw [mem_unitDisk_iff] at hz
  have hK : ContinuousOn (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) (sphere 0 |1|) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    have hfun : (fun ζ ↦ alphaPoissonKernel α (z * star ζ)) =
        fun ζ ↦ alphaNormConst α * (1 - ‖z * star ζ‖ ^ 2) ^ (α + 1) /
          ‖1 - z * star ζ‖ ^ (α + 2) := by
      ext ζ
      exact alphaPoissonKernel_def α (z * star ζ)
    rw [hfun]
    refine ContinuousOn.div ?_ ?_ ?_
    · refine ContinuousOn.mul continuousOn_const ?_
      have hnorm : ∀ ζ ∈ sphere (0 : ℂ) |1|, 1 - ‖z * star ζ‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
        intro ζ hζ
        rw [abs_one] at hζ
        rw [norm_mul_star_of_mem_unitCircle z (by simpa [unitCircle] using hζ)]
      exact continuousOn_const.congr fun ζ hζ ↦ by rw [hnorm ζ hζ]
    · refine ContinuousOn.rpow_const ?_ fun ζ hζ ↦ Or.inl ?_
      · fun_prop
      · rw [abs_one] at hζ
        rw [norm_ne_zero_iff, sub_ne_zero]
        intro h
        have h1 : ‖z * star ζ‖ = 1 := by rw [← h, norm_one]
        rw [norm_mul_star_of_mem_unitCircle z (by simpa [unitCircle] using hζ)] at h1
        linarith
    · intro ζ hζ
      rw [abs_one] at hζ
      apply ne_of_gt
      refine Real.rpow_pos_of_pos ?_ _
      rw [norm_pos_iff, sub_ne_zero]
      intro h
      have h1 : ‖z * star ζ‖ = 1 := by rw [← h, norm_one]
      rw [norm_mul_star_of_mem_unitCircle z (by simpa [unitCircle] using hζ)] at h1
      linarith
  rw [alphaPoissonIntegral_def, alphaPoissonIntegral_def, alphaPoissonIntegral_def]
  have h1 := hf₁.continuousOn_smul hK
  have h2 := hf₂.continuousOn_smul hK
  convert circleAverage_add h1 h2 using 2
  ext ζ
  simp [mul_add]

/-- Complex scalar multiplication commutes with `alphaPoissonIntegral`. -/
theorem alphaPoissonIntegral_smul (α : ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    alphaPoissonIntegral α (c • f) z = c * alphaPoissonIntegral α f z := by
  rw [alphaPoissonIntegral_def, alphaPoissonIntegral_def]
  have hfun : (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * (c • f) ζ) =
      c • (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * f ζ) := by
    ext ζ
    simp [mul_left_comm]
  rw [hfun, circleAverage_smul, smul_eq_mul]

/-! ### Integral means $M_p(r, f)$ and $\alpha$-harmonic Hardy spaces $h_\alpha^p(\mathbb{D})$ -/

/-- The $L^p$ integral mean on the circle of radius $r$ for $0 < p < \infty$:
$M_p(r, f) = \left(\frac{1}{2\pi} \int_0^{2\pi} \|f(r e^{i\theta})\|^p \, d\theta\right)^{1/p}$. -/
def diskIntegralMean (p : ℝ) (r : ℝ) (f : ℂ → ℂ) : ℝ :=
  (circleAverage (fun ζ ↦ ‖f ((r : ℂ) * ζ)‖ ^ p) 0 1) ^ (1 / p)

/-- Unfolding lemma for `diskIntegralMean`. -/
theorem diskIntegralMean_def (p : ℝ) (r : ℝ) (f : ℂ → ℂ) :
    diskIntegralMean p r f = (circleAverage (fun ζ ↦ ‖f ((r : ℂ) * ζ)‖ ^ p) 0 1) ^ (1 / p) :=
  rfl

/-- An $\alpha$-harmonic function $u$ on $\mathbb{D}$ belongs to the $\alpha$-harmonic Hardy space
$h_\alpha^p(\mathbb{D})$ ($0 < p < \infty$) if its $L^p$ integral means $M_p(r, u)$ are uniformly
bounded for $r \in [0, 1)$. -/
def InAlphaHardySpace (α p : ℝ) (u : ℂ → ℂ) : Prop :=
  IsAlphaHarmonic α u ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ico (0 : ℝ) 1, diskIntegralMean p r u ≤ M

/-- Unfolding lemma for `InAlphaHardySpace`. -/
theorem inAlphaHardySpace_def (α p : ℝ) (u : ℂ → ℂ) :
    InAlphaHardySpace α p u =
      (IsAlphaHarmonic α u ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ico (0 : ℝ) 1, diskIntegralMean p r u ≤ M) :=
  rfl

/-! ### Subharmonicity radius $r_0(\alpha)$ -/

/-- The subharmonicity radius $r_0(\alpha)$ for nonnegative $\alpha$-Poisson integrals:
$$r_0(\alpha) = \begin{cases}
  \frac{\sqrt{1+\alpha} - 1}{\sqrt{1+\alpha} + 1}, & \alpha > 0, \\
  1, & \alpha = 0, \\
  \frac{1 - \sqrt{1+\alpha}}{\sqrt{1+\alpha} + 1}, & \alpha \in (-1, 0).
\end{cases}$$ -/
def subharmonicRadius (α : ℝ) : ℝ :=
  if 0 < α then (Real.sqrt (1 + α) - 1) / (Real.sqrt (1 + α) + 1)
  else if α = 0 then 1
  else (1 - Real.sqrt (1 + α)) / (Real.sqrt (1 + α) + 1)

/-- Unfolding lemma for `subharmonicRadius`. -/
theorem subharmonicRadius_def (α : ℝ) :
    subharmonicRadius α =
      if 0 < α then (Real.sqrt (1 + α) - 1) / (Real.sqrt (1 + α) + 1)
      else if α = 0 then 1
      else (1 - Real.sqrt (1 + α)) / (Real.sqrt (1 + α) + 1) :=
  rfl

/-- At $\alpha = 0$, the subharmonicity radius is $1$. -/
@[simp]
theorem subharmonicRadius_zero : subharmonicRadius 0 = 1 := by
  simp [subharmonicRadius_def]

/-- For $\alpha > 0$, $r_0(\alpha) = \frac{\sqrt{1+\alpha} - 1}{\sqrt{1+\alpha} + 1}$. -/
theorem subharmonicRadius_of_pos {α : ℝ} (hα : 0 < α) :
    subharmonicRadius α = (Real.sqrt (1 + α) - 1) / (Real.sqrt (1 + α) + 1) := by
  simp [subharmonicRadius_def, hα]

/-- For $\alpha < 0$, $r_0(\alpha) = \frac{1 - \sqrt{1+\alpha}}{\sqrt{1+\alpha} + 1}$. -/
theorem subharmonicRadius_of_neg {α : ℝ} (hα : α < 0) :
    subharmonicRadius α = (1 - Real.sqrt (1 + α)) / (Real.sqrt (1 + α) + 1) := by
  simp [subharmonicRadius_def, not_lt.mpr hα.le, hα.ne]

/-- For every $\alpha > -1$, the subharmonicity radius satisfies $0 < r_0(\alpha) \le 1$. -/
theorem subharmonicRadius_pos_and_le_one {α : ℝ} (hα : -1 < α) :
    0 < subharmonicRadius α ∧ subharmonicRadius α ≤ 1 := by
  have h1α : 0 < 1 + α := by linarith
  have hsq_pos : 0 < Real.sqrt (1 + α) := Real.sqrt_pos.mpr h1α
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · rw [subharmonicRadius_of_neg hneg]
    have hsq_lt : Real.sqrt (1 + α) < 1 := by
      have h1 : Real.sqrt (1 + α) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1α.le (by linarith)
      simpa using h1
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith
  · simp
  · rw [subharmonicRadius_of_pos hpos]
    have hsq_gt : 1 < Real.sqrt (1 + α) := by
      have h1 : Real.sqrt 1 < Real.sqrt (1 + α) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
      simpa using h1
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith

/-! ### The $\alpha$-harmonic Riesz–Fejér constant $C(\alpha, p)$ -/

/-- The constant $C(\alpha, p)$ in the $\alpha$-harmonic Riesz–Fejér inequality:
$$C(\alpha, p) = \frac{2^{\alpha - 1} c_\alpha}{\pi}
  B\left(\frac{1}{2}\left(1 + \alpha + \frac{1}{p}\right),
    \frac{1}{2}\left(1 - \frac{1}{p}\right)\right)
  \sec^{p - 1}\left(\frac{\pi}{2p}\right),$$
written using `(Complex.betaIntegral ...).re` and `(Real.cos (π / (2 * p))) ^ (-(p - 1))`. -/
def rieszFejerAlphaConst (α p : ℝ) : ℝ :=
  (2 : ℝ) ^ (α - 1) * alphaNormConst α / π *
    (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + α + 1 / p) : ℝ) : ℂ)
      (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re *
    (Real.cos (π / (2 * p))) ^ (-(p - 1))

/-- Unfolding lemma for `rieszFejerAlphaConst`. -/
theorem rieszFejerAlphaConst_def (α p : ℝ) :
    rieszFejerAlphaConst α p =
      (2 : ℝ) ^ (α - 1) * alphaNormConst α / π *
        (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + α + 1 / p) : ℝ) : ℂ)
          (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re *
        (Real.cos (π / (2 * p))) ^ (-(p - 1)) :=
  rfl

/-- At $\alpha = 0$, $C(0, p) = \frac{1}{2} \sec^p\left(\frac{\pi}{2p}\right)$ for $p > 1$,
recovering the sharp harmonic Riesz–Fejér constant of Melentijević–Božin. -/
theorem rieszFejerAlphaConst_zero {p : ℝ} (hp : 1 < p) :
    rieszFejerAlphaConst 0 p = (1 / 2 : ℝ) * (Real.cos (π / (2 * p))) ^ (-p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ha : 0 < (1 / 2 : ℝ) * (1 + 1 / p) := by positivity
  have hb : 0 < (1 / 2 : ℝ) * (1 - 1 / p) := by
    have : 1 / p < 1 := (div_lt_one hp0).mpr hp
    linarith
  have hab : (1 / 2 : ℝ) * (1 + 1 / p) + (1 / 2 : ℝ) * (1 - 1 / p) = 1 := by ring
  have hbeta :
      (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + 0 + 1 / p) : ℝ) : ℂ)
        (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re =
      Real.Gamma ((1 / 2 : ℝ) * (1 + 1 / p)) * Real.Gamma ((1 / 2 : ℝ) * (1 - 1 / p)) := by
    rw [add_zero, Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha) (by simpa using hb)]
    have hsum_c : (((1 / 2 : ℝ) * (1 + 1 / p) : ℝ) : ℂ) +
        (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ) = 1 := by
      exact_mod_cast hab
    rw [hsum_c, Complex.Gamma_one, div_one, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrefl :
      Real.Gamma ((1 / 2 : ℝ) * (1 + 1 / p)) * Real.Gamma ((1 / 2 : ℝ) * (1 - 1 / p)) =
      π / Real.sin (π * ((1 / 2 : ℝ) * (1 - 1 / p))) := by
    have h1 : (1 / 2 : ℝ) * (1 + 1 / p) = 1 - (1 / 2 : ℝ) * (1 - 1 / p) := by ring
    rw [h1, mul_comm]
    exact Real.Gamma_mul_Gamma_one_sub ((1 / 2 : ℝ) * (1 - 1 / p))
  have hsin_cos : Real.sin (π * ((1 / 2 : ℝ) * (1 - 1 / p))) = Real.cos (π / (2 * p)) := by
    have harg : π * ((1 / 2 : ℝ) * (1 - 1 / p)) = π / 2 - π / (2 * p) := by
      field_simp [hp0.ne']
    rw [harg, Real.sin_pi_div_two_sub]
  have hcos_pos : 0 < Real.cos (π / (2 * p)) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨?_, ?_⟩
    · have hpos1 : 0 < π / (2 * p) := div_pos Real.pi_pos (mul_pos two_pos hp0)
      have hpos2 : 0 < π / 2 := half_pos Real.pi_pos
      linarith
    · rw [div_lt_div_iff₀ (mul_pos two_pos hp0) two_pos]
      nlinarith [Real.pi_pos]
  rw [rieszFejerAlphaConst_def, alphaNormConst_zero, hbeta, hrefl, hsin_cos]
  have h2pow : (2 : ℝ) ^ ((0 : ℝ) - 1) = (1 / 2 : ℝ) := by
    rw [zero_sub, Real.rpow_neg_one]
    norm_num
  rw [h2pow]
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  have hcos_ne : Real.cos (π / (2 * p)) ≠ 0 := hcos_pos.ne'
  have hpow_comb : (Real.cos (π / (2 * p)))⁻¹ * (Real.cos (π / (2 * p))) ^ (-(p - 1)) =
      (Real.cos (π / (2 * p))) ^ (-p) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hcos_pos]
    congr 1
    ring
  calc
    (1 / 2 : ℝ) * 1 / π * (π / Real.cos (π / (2 * p))) *
        (Real.cos (π / (2 * p))) ^ (-(p - 1))
      = (1 / 2 : ℝ) * ((Real.cos (π / (2 * p)))⁻¹ *
          (Real.cos (π / (2 * p))) ^ (-(p - 1))) := by
        field_simp [hpi_ne, hcos_ne]
    _ = (1 / 2 : ℝ) * (Real.cos (π / (2 * p))) ^ (-p) := by rw [hpow_comb]

end Papers.arxiv_2410_12137
