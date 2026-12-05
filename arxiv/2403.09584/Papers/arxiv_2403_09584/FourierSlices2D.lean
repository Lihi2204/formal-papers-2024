module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2403_09584.Defs
public import Papers.arxiv_2403_09584.OscillatoryIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2403_09584.AnalyticAtInfinity
import Papers.arxiv_2403_09584.AnalyticAtInfinityDecay
import Papers.arxiv_2403_09584.OscillatoryZeroBounds

/-!
# Two-Dimensional Fourier Slice Transforms (`\label{normal}`, `\label{quasinormal}`)

Half-line oscillatory tail bounds and one-variable Fourier slice transforms `fourierSliceX2` and
`fourierSliceY2` for 2D normal, quasi-normal, and quasi-split normal functions from Tristram de
Piro, *Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2403.09584».fourierSliceX2`, `Papers.«arxiv-2403.09584».fourierSliceY2`:
  horizontal and vertical 1D Fourier slice transforms.
* `Papers.«arxiv-2403.09584».fourier2D_X`, `Papers.«arxiv-2403.09584».fourier2D_Y`:
  iterated 2D Fourier transforms.
* `Papers.«arxiv-2403.09584».tendsto_fourierSliceX2_of_decay`,
  `Papers.«arxiv-2403.09584».tendsto_fourierSliceY2_of_decay`: improper integral convergence.
* `Papers.«arxiv-2403.09584».isModerateDecrease1DC_fourierSliceX2_of_isNormal2D`,
  `Papers.«arxiv-2403.09584».isModerateDecrease1DC_fourierSliceY2_of_isNormal2D`: Lemma `normal`.
* `Papers.«arxiv-2403.09584».isModerateDecrease1DC_fourierSliceX2_of_isQuasiNormal2D`,
  `Papers.«arxiv-2403.09584».isModerateDecrease1DC_fourierSliceX2_of_isQuasiSplitNormal2D`:
  Lemma `quasinormal`.

## Source correspondence

* `\label{normal}`: `tendsto_fourierSliceX2_of_decay`, `tendsto_fourierSliceY2_of_decay`,
  `continuous_fourierSliceX2_of_decay`, `continuous_fourierSliceY2_of_decay`,
  `isModerateDecrease1DC_fourierSliceX2_of_isNormal2D`,
  `isModerateDecrease1DC_fourierSliceY2_of_isNormal2D`.
* `\label{quasinormal}`: `isModerateDecrease1DC_fourierSliceX2_of_isQuasiNormal2D`,
  `isModerateDecrease1DC_fourierSliceY2_of_isQuasiNormal2D`,
  `isModerateDecrease1DC_fourierSliceX2_of_isQuasiSplitNormal2D`,
  `isModerateDecrease1DC_fourierSliceY2_of_isQuasiSplitNormal2D`.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

public section

namespace Papers.arxiv_2403_09584

/-! ### 1. Half-Line Tail Oscillatory Bounds -/

/-- Upper-tail oscillatory bound on $(a, \infty)$ under finite zero counts of $g$ and $g'$. -/
theorem norm_setIntegral_Ioi_oscKernel_le_of_ncard_zeros
    {g : ℝ → ℝ} {a k M : ℝ} {N₁ N₂ : ℕ} (hk : k ≠ 0) (hM : 0 ≤ M)
    (hg : ContDiffOn ℝ 2 g (Ici a)) (hint : IntegrableOn g (Ioi a))
    (hbnd : ∀ x ∈ Ici a, |g x| ≤ M)
    (hfin₁ : {x ∈ Ioi a | g x = 0}.Finite) (hcard₁ : {x ∈ Ioi a | g x = 0}.ncard ≤ N₁)
    (hfin₂ : {x ∈ Ioi a | deriv g x = 0}.Finite)
    (hcard₂ : {x ∈ Ioi a | deriv g x = 0}.ncard ≤ N₂) :
    ‖∫ x in Ioi a, (g x : ℂ) * oscKernel k x‖ ≤
      ((N₁ + N₂ + 1 : ℕ) : ℝ) * (4 * Real.pi * M / |k|) := by
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi a
    (integrableOn_ofReal_mul_oscKernel hint k) tendsto_id).norm ?_
  filter_upwards [eventually_ge_atTop a] with r hr
  have hs₁ : {x ∈ Ioo a r | g x = 0} ⊆ {x ∈ Ioi a | g x = 0} := fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  have hs₂ : {x ∈ Ioo a r | deriv g x = 0} ⊆ {x ∈ Ioi a | deriv g x = 0} :=
    fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  exact norm_intervalIntegral_oscKernel_le_of_ncard_zeros hk hr hM (hg.mono Icc_subset_Ici_self)
    (fun x hx ↦ hbnd x (Icc_subset_Ici_self hx)) (hfin₁.subset hs₁)
    ((Set.ncard_le_ncard hs₁ hfin₁).trans hcard₁) (hfin₂.subset hs₂)
    ((Set.ncard_le_ncard hs₂ hfin₂).trans hcard₂)

/-- Lower-tail oscillatory bound on $(-\infty, b]$ under finite zero counts of $g$ and $g'$. -/
theorem norm_setIntegral_Iic_oscKernel_le_of_ncard_zeros
    {g : ℝ → ℝ} {b k M : ℝ} {N₁ N₂ : ℕ} (hk : k ≠ 0) (hM : 0 ≤ M)
    (hg : ContDiffOn ℝ 2 g (Iic b)) (hint : IntegrableOn g (Iic b))
    (hbnd : ∀ x ∈ Iic b, |g x| ≤ M)
    (hfin₁ : {x ∈ Iio b | g x = 0}.Finite) (hcard₁ : {x ∈ Iio b | g x = 0}.ncard ≤ N₁)
    (hfin₂ : {x ∈ Iio b | deriv g x = 0}.Finite)
    (hcard₂ : {x ∈ Iio b | deriv g x = 0}.ncard ≤ N₂) :
    ‖∫ x in Iic b, (g x : ℂ) * oscKernel k x‖ ≤
      ((N₁ + N₂ + 1 : ℕ) : ℝ) * (4 * Real.pi * M / |k|) := by
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Iic b
    (integrableOn_ofReal_mul_oscKernel hint k) tendsto_id).norm ?_
  filter_upwards [eventually_le_atBot b] with r hr
  have hs₁ : {x ∈ Ioo r b | g x = 0} ⊆ {x ∈ Iio b | g x = 0} := fun _ hx ↦ ⟨hx.1.2, hx.2⟩
  have hs₂ : {x ∈ Ioo r b | deriv g x = 0} ⊆ {x ∈ Iio b | deriv g x = 0} :=
    fun _ hx ↦ ⟨hx.1.2, hx.2⟩
  exact norm_intervalIntegral_oscKernel_le_of_ncard_zeros hk hr hM (hg.mono Icc_subset_Iic_self)
    (fun x hx ↦ hbnd x (Icc_subset_Iic_self hx)) (hfin₁.subset hs₁)
    ((Set.ncard_le_ncard hs₁ hfin₁).trans hcard₁) (hfin₂.subset hs₂)
    ((Set.ncard_le_ncard hs₂ hfin₂).trans hcard₂)

/-- Upper-tail oscillatory bound on $(a, \infty)$ under bounded zero intervals. -/
theorem norm_setIntegral_Ioi_oscKernel_le_of_inBoundedIntervals
    {g : ℝ → ℝ} {a k M L : ℝ} {S : ℕ} (hk : k ≠ 0) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hg : ContDiffOn ℝ 2 g (Ici a)) (hint : IntegrableOn g (Ioi a))
    (hbnd : ∀ x ∈ Ici a, |g x| ≤ M)
    (hintv : InBoundedIntervals S L ({x ∈ Ioi a | g x = 0} ∪ {x ∈ Ioi a | deriv g x = 0})) :
    ‖∫ x in Ioi a, (g x : ℂ) * oscKernel k x‖ ≤
      (((S + 1 : ℕ) : ℝ) * (4 * Real.pi / |k|) + L) * M := by
  obtain ⟨n, u, v, hnS, huv, hlen_sum, hcov⟩ := hintv
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi a
    (integrableOn_ofReal_mul_oscKernel hint k) tendsto_id).norm ?_
  filter_upwards [eventually_ge_atTop a] with r hr
  exact norm_intervalIntegral_oscKernel_le_of_inBoundedIntervals hk hr hM hL
    (hg.mono Icc_subset_Ici_self) (fun x hx ↦ hbnd x (Icc_subset_Ici_self hx))
    ⟨n, u, v, hnS, huv, hlen_sum, fun x hx ↦ hx.elim (fun h ↦ hcov (Or.inl ⟨h.1.1, h.2⟩))
      (fun h ↦ hcov (Or.inr ⟨h.1.1, h.2⟩))⟩

/-- Lower-tail oscillatory bound on $(-\infty, b]$ under bounded zero intervals. -/
theorem norm_setIntegral_Iic_oscKernel_le_of_inBoundedIntervals
    {g : ℝ → ℝ} {b k M L : ℝ} {S : ℕ} (hk : k ≠ 0) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hg : ContDiffOn ℝ 2 g (Iic b)) (hint : IntegrableOn g (Iic b))
    (hbnd : ∀ x ∈ Iic b, |g x| ≤ M)
    (hintv : InBoundedIntervals S L ({x ∈ Iio b | g x = 0} ∪ {x ∈ Iio b | deriv g x = 0})) :
    ‖∫ x in Iic b, (g x : ℂ) * oscKernel k x‖ ≤
      (((S + 1 : ℕ) : ℝ) * (4 * Real.pi / |k|) + L) * M := by
  obtain ⟨n, u, v, hnS, huv, hlen_sum, hcov⟩ := hintv
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Iic b
    (integrableOn_ofReal_mul_oscKernel hint k) tendsto_id).norm ?_
  filter_upwards [eventually_le_atBot b] with r hr
  exact norm_intervalIntegral_oscKernel_le_of_inBoundedIntervals hk hr hM hL
    (hg.mono Icc_subset_Iic_self) (fun x hx ↦ hbnd x (Icc_subset_Iic_self hx))
    ⟨n, u, v, hnS, huv, hlen_sum, fun x hx ↦ hx.elim (fun h ↦ hcov (Or.inl ⟨h.1.2, h.2⟩))
      (fun h ↦ hcov (Or.inr ⟨h.1.2, h.2⟩))⟩

/-! ### 2. 2D Fourier Slice and Iterated Transform Definitions -/

/-- Horizontal Fourier slice $F(k_1, y) = -\frac{i}{k_1} \int_{\mathbb{R}} \partial_x f(x, y)
e^{-i k_1 x}\,dx$. -/
@[expose] noncomputable def fourierSliceX2 (f : Euclid2 → ℝ) (k₁ y : ℝ) : ℂ :=
  -(Complex.I / (k₁ : ℂ)) * ∫ x : ℝ, ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x

/-- Vertical Fourier slice $G(x, k_2) = -\frac{i}{k_2} \int_{\mathbb{R}} \partial_y f(x, y)
e^{-i k_2 y}\,dy$. -/
@[expose] noncomputable def fourierSliceY2 (f : Euclid2 → ℝ) (x k₂ : ℝ) : ℂ :=
  -(Complex.I / (k₂ : ℂ)) * ∫ y : ℝ, ((fderiv ℝ f (vec2 x y) e21 : ℝ) : ℂ) * oscKernel k₂ y

/-- Iterated 2D Fourier transform integrating $x$ first (`fourierSliceX2`) and then $y$. -/
@[expose] noncomputable def fourier2D_X (f : Euclid2 → ℝ) (k₁ k₂ : ℝ) : ℂ :=
  ∫ y : ℝ, fourierSliceX2 f k₁ y * oscKernel k₂ y

/-- Iterated 2D Fourier transform integrating $y$ first (`fourierSliceY2`) and then $x$. -/
@[expose] noncomputable def fourier2D_Y (f : Euclid2 → ℝ) (k₁ k₂ : ℝ) : ℂ :=
  ∫ x : ℝ, fourierSliceY2 f x k₂ * oscKernel k₁ x

/-- Defining formula for `fourierSliceX2`. -/
theorem fourierSliceX2_def (f : Euclid2 → ℝ) (k₁ y : ℝ) : fourierSliceX2 f k₁ y =
    -(Complex.I / (k₁ : ℂ)) * ∫ x : ℝ, ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x :=
  rfl

/-- Defining formula for `fourierSliceY2`. -/
theorem fourierSliceY2_def (f : Euclid2 → ℝ) (x k₂ : ℝ) : fourierSliceY2 f x k₂ =
    -(Complex.I / (k₂ : ℂ)) * ∫ y : ℝ, ((fderiv ℝ f (vec2 x y) e21 : ℝ) : ℂ) * oscKernel k₂ y :=
  rfl

/-- Defining formula for `fourier2D_X`. -/
theorem fourier2D_X_def (f : Euclid2 → ℝ) (k₁ k₂ : ℝ) :
    fourier2D_X f k₁ k₂ = ∫ y : ℝ, fourierSliceX2 f k₁ y * oscKernel k₂ y := rfl

/-- Defining formula for `fourier2D_Y`. -/
theorem fourier2D_Y_def (f : Euclid2 → ℝ) (k₁ k₂ : ℝ) :
    fourier2D_Y f k₁ k₂ = ∫ x : ℝ, fourierSliceY2 f x k₂ * oscKernel k₁ x := rfl

/-! ### 3. Shared Geometry, Coordinate-Swap, and Integrability Helpers -/

/-- First coordinate bound `|x| ≤ ‖vec2 x y‖`. -/
lemma abs_fst_le_norm_vec2 (x y : ℝ) : |x| ≤ ‖vec2 x y‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_vec2_sq]; linarith [sq_nonneg y]

/-- Second coordinate bound `|y| ≤ ‖vec2 x y‖`. -/
lemma abs_snd_le_norm_vec2 (x y : ℝ) : |y| ≤ ‖vec2 x y‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_vec2_sq]; linarith [sq_nonneg x]

private lemma vec2_eq_smul (x y : ℝ) : vec2 x y = x • e20 + y • e21 := by
  ext i; fin_cases i <;> simp [vec2_def, e20_def, e21_def]

/-- Continuity of `(x, y) ↦ vec2 x y` on `ℝ × ℝ`. -/
lemma continuous_vec2_prod : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) = fun p ↦ p.1 • e20 + p.2 • e21 from
    funext fun p ↦ vec2_eq_smul p.1 p.2]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

/-- Smoothness of `x ↦ vec2 x y`. -/
lemma contDiff_vec2_left (y : ℝ) : ContDiff ℝ ∞ (fun x : ℝ ↦ vec2 x y) := by
  rw [show (fun x : ℝ ↦ vec2 x y) = fun x ↦ x • e20 + y • e21 from
    funext fun x ↦ vec2_eq_smul x y]
  exact (contDiff_id.smul contDiff_const).add contDiff_const

/-- Smoothness of `y ↦ vec2 x y`. -/
lemma contDiff_vec2_right (x : ℝ) : ContDiff ℝ ∞ (fun y : ℝ ↦ vec2 x y) := by
  rw [show (fun y : ℝ ↦ vec2 x y) = fun y ↦ x • e20 + y • e21 from
    funext fun y ↦ vec2_eq_smul x y]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

/-- Derivative of `t ↦ vec2 t y` is `e20`. -/
lemma hasDerivAt_vec2_left (x y : ℝ) : HasDerivAt (fun t : ℝ ↦ vec2 t y) e20 x := by
  rw [show (fun t : ℝ ↦ vec2 t y) = fun t ↦ t • e20 + y • e21 from
    funext fun t ↦ vec2_eq_smul t y]
  simpa using ((hasDerivAt_id x).smul_const e20).add_const (y • e21)

/-- Derivative of `t ↦ vec2 x t` is `e21`. -/
lemma hasDerivAt_vec2_right (x y : ℝ) : HasDerivAt (fun t : ℝ ↦ vec2 x t) e21 y := by
  rw [show (fun t : ℝ ↦ vec2 x t) = fun t ↦ x • e20 + t • e21 from
    funext fun t ↦ vec2_eq_smul x t]
  simpa using ((hasDerivAt_id y).smul_const e21).const_add (x • e20)

/-- Convert `ContDiffOn ℝ ∞ f ∅ᶜ` into global `ContDiff ℝ ∞ f`. -/
lemma contDiff_of_contDiffOn_empty {f : Euclid2 → ℝ} (hf : ContDiffOn ℝ ∞ f ∅ᶜ) :
    ContDiff ℝ ∞ f := by
  rw [compl_empty] at hf; exact contDiffOn_univ.mp hf

/-- Derivative of `sliceY2 f y` along `x` equals `fderiv ℝ f (vec2 x y) e20`. -/
lemma hasDerivAt_sliceY2 {f : Euclid2 → ℝ} {W : Set Euclid2}
    (hW : IsClosed W) (hf : ContDiffOn ℝ ∞ f Wᶜ) {x y : ℝ} (hxy : vec2 x y ∈ Wᶜ) :
    HasDerivAt (sliceY2 f y) (fderiv ℝ f (vec2 x y) e20) x :=
  ((hf.differentiableOn (by simp)).differentiableAt
    (hW.isOpen_compl.mem_nhds hxy)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_vec2_left x y)

/-- First `iteratedDeriv` of `sliceY2 f y` on `Wᶜ`. -/
lemma iteratedDeriv_one_sliceY2_eq {f : Euclid2 → ℝ} {W : Set Euclid2}
    (hW : IsClosed W) (hf : ContDiffOn ℝ ∞ f Wᶜ) {x y : ℝ} (hxy : vec2 x y ∈ Wᶜ) :
    iteratedDeriv 1 (sliceY2 f y) x = fderiv ℝ f (vec2 x y) e20 := by
  rw [iteratedDeriv_one]; exact (hasDerivAt_sliceY2 hW hf hxy).deriv

/-- Second `iteratedDeriv` of `sliceY2 f y` on `Wᶜ`. -/
lemma iteratedDeriv_two_sliceY2_eq {f : Euclid2 → ℝ} {W : Set Euclid2}
    (hW : IsClosed W) (hf : ContDiffOn ℝ ∞ f Wᶜ) {x y : ℝ} (hxy : vec2 x y ∈ Wᶜ) :
    iteratedDeriv 2 (sliceY2 f y) x = deriv (sliceY2 (fun p ↦ fderiv ℝ f p e20) y) x := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(hW.isOpen_compl.preimage (contDiff_vec2_left y).continuous).mem_nhds hxy]
    with t ht
  exact (hasDerivAt_sliceY2 hW hf ht).deriv

/-- Coordinate-swapping linear isometry `(x, y) ↦ (y, x)` on `Euclid2`. -/
noncomputable def swap2 : Euclid2 ≃ₗᵢ[ℝ] Euclid2 where
  toFun p := vec2 (p 1) (p 0)
  invFun p := vec2 (p 1) (p 0)
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [vec2_def]
  map_smul' c p := by ext i; fin_cases i <;> simp [vec2_def]
  norm_map' p := by
    change ‖vec2 (p 1) (p 0)‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_vec2_sq, add_comm, ← norm_vec2_sq,
      vec2_eta]

/-- Evaluation of `swap2` on `vec2 x y`. -/
@[simp]
lemma swap2_vec2 (x y : ℝ) : swap2 (vec2 x y) = vec2 y x := by
  ext i; fin_cases i <;> simp [swap2]

/-- Directional derivative of `f ∘ swap2` along `e20`. -/
lemma fderiv_comp_swap2_e20 {f : Euclid2 → ℝ} {W : Set Euclid2}
    (hW : IsClosed W) (hf : ContDiffOn ℝ ∞ f Wᶜ) {p : Euclid2} (hp : swap2 p ∈ Wᶜ) :
    fderiv ℝ (f ∘ swap2) p e20 = fderiv ℝ f (swap2 p) e21 := by
  have hdiff : DifferentiableAt ℝ f (swap2 p) :=
    (hf.differentiableOn (by simp)).differentiableAt (hW.isOpen_compl.mem_nhds hp)
  rw [(hdiff.hasFDerivAt.comp p swap2.toContinuousLinearEquiv.hasFDerivAt).fderiv]
  simp [show swap2 e20 = e21 by simp [e20_def, e21_def]]

private lemma fderiv_comp_swap2_e21 {f : Euclid2 → ℝ} {W : Set Euclid2}
    (hW : IsClosed W) (hf : ContDiffOn ℝ ∞ f Wᶜ) {p : Euclid2} (hp : swap2 p ∈ Wᶜ) :
    fderiv ℝ (f ∘ swap2) p e21 = fderiv ℝ f (swap2 p) e20 := by
  have hdiff : DifferentiableAt ℝ f (swap2 p) :=
    (hf.differentiableOn (by simp)).differentiableAt (hW.isOpen_compl.mem_nhds hp)
  rw [(hdiff.hasFDerivAt.comp p swap2.toContinuousLinearEquiv.hasFDerivAt).fderiv]
  simp [show swap2 e21 = e20 by simp [e20_def, e21_def]]

private lemma fourierSliceX2_comp_swap2 {f : Euclid2 → ℝ} (hf : ContDiff ℝ ∞ f) (k₂ : ℝ) :
    fourierSliceX2 (f ∘ swap2) k₂ = fun x ↦ fourierSliceY2 f x k₂ := by
  ext x; simp only [fourierSliceX2, fourierSliceY2]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hf_sm : ContDiffOn ℝ ∞ f (∅ : Set Euclid2)ᶜ := by rw [compl_empty]; exact hf.contDiffOn
  dsimp only
  rw [@fderiv_comp_swap2_e20 f ∅ isClosed_empty hf_sm (vec2 y x) (by simp), swap2_vec2]

private lemma isVeryModerateDecrease2D_comp_swap2 {f : Euclid2 → ℝ} {W : Set Euclid2}
    (hW : ∀ p, swap2 p ∈ W ↔ p ∈ W) (hf : IsVeryModerateDecrease2D W f) :
    IsVeryModerateDecrease2D W (f ∘ swap2) := by
  rcases hf with ⟨C, hC, h⟩
  refine ⟨C, hC, fun p hp hp1 ↦ ?_⟩
  have hp' : swap2 p ∈ Wᶜ := by simpa [mem_compl_iff, hW p] using hp
  have hp1' : 1 < ‖swap2 p‖ := by rwa [swap2.norm_map]
  exact (h (swap2 p) hp' hp1').trans_eq (by rw [swap2.norm_map])

/-- Moderate decrease of `∂_x (f ∘ swap2)` from moderate decrease of `∂_y f`. -/
lemma isModerateDecrease2D_comp_swap2_e20 {f : Euclid2 → ℝ} {W : Set Euclid2}
    (hWc : IsClosed W) (hf_sm : ContDiffOn ℝ ∞ f Wᶜ) (hW : ∀ p, swap2 p ∈ W ↔ p ∈ W)
    (hfy : IsModerateDecrease2D W (fun p ↦ fderiv ℝ f p e21)) :
    IsModerateDecrease2D W (fun p ↦ fderiv ℝ (f ∘ swap2) p e20) := by
  rcases hfy with ⟨C, hC, h⟩
  refine ⟨C, hC, fun p hp hp1 ↦ ?_⟩
  have hp' : swap2 p ∈ Wᶜ := by simpa [mem_compl_iff, hW p] using hp
  have hp1' : 1 < ‖swap2 p‖ := by rwa [swap2.norm_map]
  dsimp only; rw [fderiv_comp_swap2_e20 hWc hf_sm hp']
  exact (h (swap2 p) hp' hp1').trans_eq (by rw [swap2.norm_map])

private lemma isModerateDecrease2D_comp_swap2_e21 {f : Euclid2 → ℝ} {W : Set Euclid2}
    (hWc : IsClosed W) (hf_sm : ContDiffOn ℝ ∞ f Wᶜ) (hW : ∀ p, swap2 p ∈ W ↔ p ∈ W)
    (hfx : IsModerateDecrease2D W (fun p ↦ fderiv ℝ f p e20)) :
    IsModerateDecrease2D W (fun p ↦ fderiv ℝ (f ∘ swap2) p e21) := by
  rcases hfx with ⟨C, hC, h⟩
  refine ⟨C, hC, fun p hp hp1 ↦ ?_⟩
  have hp' : swap2 p ∈ Wᶜ := by simpa [mem_compl_iff, hW p] using hp
  have hp1' : 1 < ‖swap2 p‖ := by rwa [swap2.norm_map]
  dsimp only; rw [fderiv_comp_swap2_e21 hWc hf_sm hp']
  exact (h (swap2 p) hp' hp1').trans_eq (by rw [swap2.norm_map])

private lemma sliceSetX2_swap2 {W : Set Euclid2} (hW : ∀ p, swap2 p ∈ W ↔ p ∈ W) (x : ℝ) :
    sliceSetX2 W x = sliceSetY2 W x := by
  ext y; change vec2 x y ∈ W ↔ vec2 y x ∈ W; rw [← swap2_vec2, hW]

private lemma swap2_slice_eq (f : Euclid2 → ℝ) :
    (∀ x, sliceX2 (f ∘ swap2) x = sliceY2 f x) ∧
    (∀ y, sliceY2 (f ∘ swap2) y = sliceX2 f y) :=
  ⟨fun x ↦ funext fun y ↦ by simp [sliceX2_def, sliceY2_def, swap2_vec2],
   fun y ↦ funext fun x ↦ by simp [sliceX2_def, sliceY2_def, swap2_vec2]⟩

private lemma swap2_base_props {f : Euclid2 → ℝ} {W : Set Euclid2}
    (hWc : IsClosed W) (hf_sm : ContDiffOn ℝ ∞ f Wᶜ) (hW : ∀ p, swap2 p ∈ W ↔ p ∈ W)
    (hax : ∀ x, IsAnalyticAtInfinity (sliceSetX2 W x) (sliceX2 f x))
    (hay : ∀ y, IsAnalyticAtInfinity (sliceSetY2 W y) (sliceY2 f y))
    (hvmd : IsVeryModerateDecrease2D W f)
    (hfx : IsModerateDecrease2D W (fun p ↦ fderiv ℝ f p e20))
    (hfy : IsModerateDecrease2D W (fun p ↦ fderiv ℝ f p e21)) :
    ContDiffOn ℝ ∞ (f ∘ swap2) Wᶜ ∧
    (∀ x, IsAnalyticAtInfinity (sliceSetX2 W x) (sliceX2 (f ∘ swap2) x)) ∧
    (∀ y, IsAnalyticAtInfinity (sliceSetY2 W y) (sliceY2 (f ∘ swap2) y)) ∧
    IsVeryModerateDecrease2D W (f ∘ swap2) ∧
    IsModerateDecrease2D W (fun p ↦ fderiv ℝ (f ∘ swap2) p e20) ∧
    IsModerateDecrease2D W (fun p ↦ fderiv ℝ (f ∘ swap2) p e21) := by
  have hsX := sliceSetX2_swap2 hW
  have hsY : ∀ y, sliceSetY2 W y = sliceSetX2 W y := fun y ↦ (hsX y).symm
  obtain ⟨hsfX, hsfY⟩ := swap2_slice_eq f
  exact ⟨hf_sm.comp swap2.toContinuousLinearEquiv.contDiff.contDiffOn
      (fun p hp ↦ by simpa [mem_compl_iff, hW p] using hp),
    fun x ↦ by simpa only [hsX, hsfX] using hay x,
    fun y ↦ by simpa only [hsY, hsfY] using hax y,
    isVeryModerateDecrease2D_comp_swap2 hW hvmd,
    isModerateDecrease2D_comp_swap2_e20 hWc hf_sm hW hfy,
    isModerateDecrease2D_comp_swap2_e21 hWc hf_sm hW hfx⟩

private lemma isQuasiNormal2D_comp_swap2 {f : Euclid2 → ℝ} {W : Set Euclid2}
    (hW : ∀ p, swap2 p ∈ W ↔ p ∈ W) (hf : IsQuasiNormal2D W f) :
    IsQuasiNormal2D W (f ∘ swap2) := by
  rcases hf with ⟨hWc, hWb, hf_sm, hax, hay, hvmd, hfx, hfy, ⟨R₀, hR₀, B, hB, hzX, hzY⟩⟩
  obtain ⟨hsm', haX', haY', hv', hx', hy'⟩ :=
    swap2_base_props hWc hf_sm hW hax hay hvmd hfx hfy
  have hsX := sliceSetX2_swap2 hW
  have hsY : ∀ y, sliceSetY2 W y = sliceSetX2 W y := fun y ↦ (hsX y).symm
  obtain ⟨hsfX, hsfY⟩ := swap2_slice_eq f
  exact ⟨hWc, hWb, hsm', haX', haY', hv', hx', hy',
    ⟨R₀, hR₀, B, hB, fun x hx k hk ↦ by simpa only [hsX, hsfX] using hzY x hx k hk,
      fun y hy k hk ↦ by simpa only [hsY, hsfY] using hzX y hy k hk⟩⟩

private lemma isNormal2D_comp_swap2_empty {f : Euclid2 → ℝ} (hf : IsNormal2D ∅ f) :
    IsNormal2D ∅ (f ∘ swap2) := by
  rcases hf with ⟨hWc, hWb, hf_sm, hax, hay, hvmd, hfx, hfy, ⟨val, hzX, hzY⟩⟩
  have hW : ∀ p, swap2 p ∈ (∅ : Set Euclid2) ↔ p ∈ (∅ : Set Euclid2) := fun _ ↦ Iff.rfl
  obtain ⟨hsm', haX', haY', hv', hx', hy'⟩ :=
    swap2_base_props hWc hf_sm hW hax hay hvmd hfx hfy
  have hsX := sliceSetX2_swap2 hW
  have hsY : ∀ y, sliceSetY2 ∅ y = sliceSetX2 ∅ y := fun y ↦ (hsX y).symm
  obtain ⟨hsfX, hsfY⟩ := swap2_slice_eq f
  exact ⟨hWc, hWb, hsm', haX', haY', hv', hx', hy',
    ⟨val, fun x k hk ↦ by simpa only [hsX, hsfX] using hzY x k hk,
      fun y k hk ↦ by simpa only [hsY, hsfY] using hzX y k hk⟩⟩

private lemma isQuasiSplitNormal2D_comp_swap2_empty {f : Euclid2 → ℝ}
    (hf : IsQuasiSplitNormal2D ∅ f) : IsQuasiSplitNormal2D ∅ (f ∘ swap2) := by
  rcases hf with ⟨hWc, hWb, hf_sm, hax, hay, hvmd, hfx, hfy, ⟨R₀, hR₀, f₁, f₂, hf₁, hf₂, hsp⟩⟩
  have hW : ∀ p, swap2 p ∈ (∅ : Set Euclid2) ↔ p ∈ (∅ : Set Euclid2) := fun _ ↦ Iff.rfl
  have hWB : ∀ p, swap2 p ∈ Metric.closedBall (0 : Euclid2) R₀ ↔
      p ∈ Metric.closedBall (0 : Euclid2) R₀ :=
    fun p ↦ by simp [Metric.mem_closedBall, dist_zero_right, swap2.norm_map]
  obtain ⟨hsm', haX', haY', hv', hx', hy'⟩ :=
    swap2_base_props hWc hf_sm hW hax hay hvmd hfx hfy
  exact ⟨hWc, hWb, hsm', haX', haY', hv', hx', hy',
    ⟨R₀, hR₀, f₁ ∘ swap2, f₂ ∘ swap2, isQuasiNormal2D_comp_swap2 hWB hf₁,
      isQuasiNormal2D_comp_swap2 hWB hf₂, fun p hp ↦ by
        simpa [Function.comp_apply] using hsp (swap2 p) (by simpa [swap2.norm_map] using hp)⟩⟩

private lemma norm_le_inv_one_add_sq {α : Type*} [NormedAddCommGroup α] {g : ℝ → α}
    {M₀ C : ℝ} (hM₀ : 0 ≤ M₀) (hC : 0 ≤ C)
    (h1 : ∀ x : ℝ, |x| ≤ 1 → ‖g x‖ ≤ M₀) (h2 : ∀ x : ℝ, 1 < |x| → ‖g x‖ ≤ C / x ^ 2)
    (x : ℝ) : ‖g x‖ ≤ (max (2 * M₀) (2 * C) + 1) * (1 + x ^ 2)⁻¹ := by
  by_cases hx1 : |x| ≤ 1
  · have h1x : 1 + x ^ 2 ≤ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have hinv : (1 : ℝ) / 2 ≤ (1 + x ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ (by positivity) h1x
    calc ‖g x‖ ≤ 2 * M₀ * (1 / 2) := by linarith [h1 x hx1]
      _ ≤ 2 * M₀ * (1 + x ^ 2)⁻¹ := by gcongr
      _ ≤ (max (2 * M₀) (2 * C) + 1) * (1 + x ^ 2)⁻¹ := by
        gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  · push Not at hx1
    have hx2_pos : 0 < x ^ 2 := by nlinarith [sq_abs x]
    have h1x : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith [one_lt_pow₀ hx1 two_ne_zero, sq_abs x]
    calc ‖g x‖ ≤ C / x ^ 2 := h2 x hx1
      _ = 2 * C * (2 * x ^ 2)⁻¹ := by field_simp
      _ ≤ 2 * C * (1 + x ^ 2)⁻¹ := by gcongr
      _ ≤ (max (2 * M₀) (2 * C) + 1) * (1 + x ^ 2)⁻¹ := by
        gcongr; exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)

/-- Uniform `(1 + x^2)⁻¹` dominating bound on `y ∈ [-R, R]` for a continuous `IsModerateDecrease2D`
function. -/
lemma slice_bound_of_moderate2D {h : Euclid2 → ℝ} (hh_cont : Continuous h)
    (hh_md : IsModerateDecrease2D ∅ h) (R : ℝ) :
    ∃ M > 0, ∀ y ∈ Icc (-R) R, ∀ x : ℝ, |h (vec2 x y)| ≤ M * (1 + x ^ 2)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := hh_md
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-R) R)).exists_bound_of_continuousOn
    (hh_cont.comp continuous_vec2_prod).continuousOn
  refine ⟨max (2 * max M₀ 0) (2 * C) + 1, by positivity, fun y hy x ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  refine norm_le_inv_one_add_sq (g := fun t ↦ h (vec2 t y)) (le_max_right M₀ 0) hC.le
    (fun t ht ↦ (by simpa [Real.norm_eq_abs] using hM₀ (t, y) ⟨abs_le.mp ht, hy⟩ :
      ‖h (vec2 t y)‖ ≤ M₀).trans (le_max_left _ _))
    (fun t ht ↦ ?_) x
  rw [Real.norm_eq_abs]
  exact (hbound (vec2 t y) (by simp) (ht.trans_le (abs_fst_le_norm_vec2 t y))).trans
    (div_le_div_of_nonneg_left hC.le (by nlinarith [sq_abs t])
      (by rw [norm_vec2_sq]; linarith [sq_nonneg y]))

/-- Horizontal slice integrability of a continuous `IsModerateDecrease2D` function. -/
lemma integrable_sliceY2_of_moderate {h : Euclid2 → ℝ} (hh_cont : Continuous h)
    (hh_md : IsModerateDecrease2D ∅ h) (y : ℝ) : Integrable (sliceY2 h y) := by
  obtain ⟨M, _, hM⟩ := slice_bound_of_moderate2D hh_cont hh_md |y|
  refine (Integrable.const_mul integrable_inv_one_add_sq M).mono'
    (hh_cont.comp (contDiff_vec2_left y).continuous).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact hM y (abs_le.mp le_rfl) x

/-- Every continuous complex function of 1D moderate decrease is Bochner integrable on `ℝ`. -/
lemma integrable_of_continuous_isModerateDecrease1DC {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_md : IsModerateDecrease1DC g) : Integrable g := by
  obtain ⟨C, hC, hbound⟩ := hg_md
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn : ContinuousOn g (Icc (-1) 1))
  refine (Integrable.const_mul integrable_inv_one_add_sq (max (2 * max M₀ 0) (2 * C) + 1)).mono'
    hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  exact norm_le_inv_one_add_sq (le_max_right M₀ 0) hC.le
    (fun t ht ↦ (hM₀ t (abs_le.mp ht)).trans (le_max_left _ _))
    (fun t ht ↦ by simpa [sq_abs] using hbound t ht) x

/-- Multiplying a continuous `IsModerateDecrease1DC` function by `oscKernel k` is integrable. -/
lemma integrable_mul_oscKernel_of_continuous_isModerateDecrease1DC {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_md : IsModerateDecrease1DC g) (k : ℝ) :
    Integrable (fun x ↦ g x * oscKernel k x) :=
  (integrable_of_continuous_isModerateDecrease1DC hg_cont hg_md).norm.mono'
    (hg_cont.mul (continuous_oscKernel k)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simp [norm_oscKernel])

/-- Convert two symmetric interval-pair zero covers into `InBoundedIntervals 4 (8 * B)`. -/
lemma inBoundedIntervals_four_of_pair {Z₁ Z₂ : Set ℝ} {B : ℝ}
    (h1 : ∃ a ≥ 0, ∃ L ∈ Ioc 0 B, Z₁ ⊆ Ioo (a - L) (a + L) ∪ Ioo (-a - L) (-a + L))
    (h2 : ∃ a ≥ 0, ∃ L ∈ Ioc 0 B, Z₂ ⊆ Ioo (a - L) (a + L) ∪ Ioo (-a - L) (-a + L)) :
    InBoundedIntervals 4 (8 * B) (Z₁ ∪ Z₂) := by
  obtain ⟨a₁, _, L₁, hL₁, hz₁⟩ := h1; obtain ⟨a₂, _, L₂, hL₂, hz₂⟩ := h2
  refine ⟨4, ![a₁ - L₁, -a₁ - L₁, a₂ - L₂, -a₂ - L₂],
    ![a₁ + L₁, -a₁ + L₁, a₂ + L₂, -a₂ + L₂], le_rfl, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith [hL₁.1, hL₂.1]
  · simp [Fin.sum_univ_four]; linarith [hL₁.2, hL₂.2]
  · rintro x (hx | hx)
    · rcases hz₁ hx with hx' | hx'
      · exact mem_iUnion.mpr ⟨0, by simpa using hx'⟩
      · exact mem_iUnion.mpr ⟨1, by simpa using hx'⟩
    · rcases hz₂ hx with hx' | hx'
      · exact mem_iUnion.mpr ⟨2, by simpa using hx'⟩
      · exact mem_iUnion.mpr ⟨3, by simpa using hx'⟩

/-- Linearity of `fderiv` along `e20` on the exterior `R₀ < ‖p‖` where `f = f₁ + f₂`. -/
lemma fderiv_e20_split_of_ball {f f₁ f₂ : Euclid2 → ℝ} {R₀ : ℝ}
    (hf₁_sm : ContDiffOn ℝ ∞ f₁ (Metric.closedBall 0 R₀)ᶜ)
    (hf₂_sm : ContDiffOn ℝ ∞ f₂ (Metric.closedBall 0 R₀)ᶜ)
    (hsplit : ∀ p : Euclid2, R₀ < ‖p‖ → f p = f₁ p + f₂ p)
    {p : Euclid2} (hp : R₀ < ‖p‖) :
    fderiv ℝ f p e20 = fderiv ℝ f₁ p e20 + fderiv ℝ f₂ p e20 := by
  have hcompl : p ∈ (Metric.closedBall (0 : Euclid2) R₀)ᶜ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hp
  have hev : f =ᶠ[𝓝 p] (fun q ↦ f₁ q + f₂ q) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp] with q hq
    exact hsplit q hq
  have h1 := (hf₁_sm.differentiableOn (by simp)).differentiableAt
    (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hcompl)
  have h2 := (hf₂_sm.differentiableOn (by simp)).differentiableAt
    (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hcompl)
  rw [hev.fderiv_eq, fderiv_fun_add h1 h2]; rfl

/-! ### 4. Lemmas `normal` and `quasinormal` -/

/-- Slices of an `IsVeryModerateDecrease2D ∅` function vanish at `±∞`. -/
lemma tendsto_sliceY2_zero_of_vmd {f : Euclid2 → ℝ} (hf_vmd : IsVeryModerateDecrease2D ∅ f)
    (y : ℝ) : Tendsto (sliceY2 f y) atTop (𝓝 0) ∧ Tendsto (sliceY2 f y) atBot (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hf_vmd
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C)),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [neg_zero, mul_zero] using
        ((tendsto_inv_atBot_zero (𝕜 := ℝ)).neg).const_mul C))⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simpa [sliceY2_def, Real.norm_eq_abs, div_eq_mul_inv] using
      (hbound (vec2 x y) (by simp)
        (hx.trans_le ((le_abs_self x).trans (abs_fst_le_norm_vec2 x y)))).trans
        (div_le_div_of_nonneg_left hC.le (zero_lt_one.trans hx)
          ((le_abs_self x).trans (abs_fst_le_norm_vec2 x y)))
  · filter_upwards [eventually_lt_atBot (-1 : ℝ)] with x hx
    have hxabs : 1 < |x| := by rw [abs_of_neg (by linarith)]; linarith
    calc ‖sliceY2 f y x‖ ≤ C / ‖vec2 x y‖ := by
          simpa [sliceY2_def, Real.norm_eq_abs] using
            hbound (vec2 x y) (by simp) (hxabs.trans_le (abs_fst_le_norm_vec2 x y))
      _ ≤ C / |x| := div_le_div_of_nonneg_left hC.le (zero_lt_one.trans hxabs)
          (abs_fst_le_norm_vec2 x y)
      _ = C * (-x⁻¹) := by rw [abs_of_neg (by linarith), div_eq_mul_inv, neg_inv]

/-- Improper Fourier slice convergence along `x` (`\label{normal}`, part 1): both the doubly
improper integral over `(atBot ×ˢ atTop)` and the symmetric principal-value integral over
`(-r)..r` converge to `fourierSliceX2 f k₁ y`. -/
theorem tendsto_fourierSliceX2_of_decay {f : Euclid2 → ℝ} {k₁ y : ℝ}
    (hk : k₁ ≠ 0) (hf_smooth : ContDiff ℝ ∞ f) (hf_vmd : IsVeryModerateDecrease2D ∅ f)
    (hfx_md : IsModerateDecrease2D ∅ (fun p ↦ fderiv ℝ f p e20)) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, (f (vec2 x y) : ℂ) * oscKernel k₁ x)
      (atBot ×ˢ atTop) (𝓝 (fourierSliceX2 f k₁ y)) ∧
    Tendsto (fun r : ℝ ↦ ∫ x in (-r)..r, (f (vec2 x y) : ℂ) * oscKernel k₁ x)
      atTop (𝓝 (fourierSliceX2 f k₁ y)) := by
  let g : ℝ → ℝ := sliceY2 f y; let g' : ℝ → ℝ := sliceY2 (fun p ↦ fderiv ℝ f p e20) y
  have hfx_cont : Continuous (fun p ↦ fderiv ℝ f p e20) :=
    (ContinuousLinearMap.apply ℝ ℝ e20).continuous.comp (hf_smooth.continuous_fderiv (by simp))
  have hg'_cont : Continuous g' := hfx_cont.comp (contDiff_vec2_left y).continuous
  obtain ⟨htop, hbot⟩ := tendsto_sliceY2_zero_of_vmd hf_vmd y
  have htop_t :
      Tendsto (fun p : ℝ × ℝ ↦ (g p.2 : ℂ) * oscKernel k₁ p.2) (atBot ×ˢ atTop) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (((tendsto_zero_iff_norm_tendsto_zero.mp htop).comp
      tendsto_snd).congr fun p ↦ by simp [g, norm_oscKernel])
  have hbot_t :
      Tendsto (fun p : ℝ × ℝ ↦ (g p.1 : ℂ) * oscKernel k₁ p.1) (atBot ×ˢ atTop) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (((tendsto_zero_iff_norm_tendsto_zero.mp hbot).comp
      tendsto_fst).congr fun p ↦ by simp [g, norm_oscKernel])
  have hint_t := intervalIntegral_tendsto_integral (integrable_ofReal_mul_oscKernel
    (integrable_sliceY2_of_moderate hfx_cont hfx_md y) k₁) tendsto_fst tendsto_snd
  have hlim := ((htop_t.sub hbot_t).const_mul (Complex.I / (k₁ : ℂ))).sub
    (hint_t.const_mul (Complex.I / (k₁ : ℂ)))
  rw [show (Complex.I / (k₁ : ℂ)) * (0 - 0) -
      (Complex.I / (k₁ : ℂ)) * ∫ x : ℝ, (g' x : ℂ) * oscKernel k₁ x =
      fourierSliceX2 f k₁ y by simp [fourierSliceX2, g', sliceY2_def]] at hlim
  have hprod : Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, (g x : ℂ) * oscKernel k₁ x)
      (atBot ×ˢ atTop) (𝓝 (fourierSliceX2 f k₁ y)) := by
    refine hlim.congr' ?_
    filter_upwards [Filter.prod_mem_prod (eventually_le_atBot (0 : ℝ))
      (eventually_ge_atTop (0 : ℝ))] with p hp
    exact (integral_oscKernel_ibp hk (hp.1.trans hp.2)
      (fun x _ ↦ hasDerivAt_sliceY2 isClosed_empty hf_smooth.contDiffOn (by simp))
      hg'_cont.continuousOn).symm
  exact ⟨hprod, hprod.comp (tendsto_neg_atTop_atBot.prodMk tendsto_id)⟩

/-- Improper Fourier slice convergence along `y` (`\label{normal}`, part 1). -/
theorem tendsto_fourierSliceY2_of_decay {f : Euclid2 → ℝ} {x k₂ : ℝ}
    (hk : k₂ ≠ 0) (hf_smooth : ContDiff ℝ ∞ f) (hf_vmd : IsVeryModerateDecrease2D ∅ f)
    (hfy_md : IsModerateDecrease2D ∅ (fun p ↦ fderiv ℝ f p e21)) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ y in p.1..p.2, (f (vec2 x y) : ℂ) * oscKernel k₂ y)
      (atBot ×ˢ atTop) (𝓝 (fourierSliceY2 f x k₂)) ∧
    Tendsto (fun r : ℝ ↦ ∫ y in (-r)..r, (f (vec2 x y) : ℂ) * oscKernel k₂ y)
      atTop (𝓝 (fourierSliceY2 f x k₂)) := by
  have hW : ∀ p, swap2 p ∈ (∅ : Set Euclid2) ↔ p ∈ (∅ : Set Euclid2) := fun _ ↦ Iff.rfl
  have hf_sm : ContDiffOn ℝ ∞ f ∅ᶜ := by rw [compl_empty]; exact hf_smooth.contDiffOn
  have hres := tendsto_fourierSliceX2_of_decay (f := f ∘ swap2) hk
    (hf_smooth.comp swap2.toContinuousLinearEquiv.contDiff)
    (isVeryModerateDecrease2D_comp_swap2 hW hf_vmd)
    (isModerateDecrease2D_comp_swap2_e20 isClosed_empty hf_sm hW hfy_md) (y := x)
  rw [congr_fun (fourierSliceX2_comp_swap2 hf_smooth k₂) x] at hres
  simpa only [Function.comp_apply, swap2_vec2] using hres

/-- Continuity of `y ↦ fourierSliceX2 f k₁ y` via dominated convergence (`\label{normal}`). -/
theorem continuous_fourierSliceX2_of_decay {f : Euclid2 → ℝ} {k₁ : ℝ}
    (hf_smooth : ContDiff ℝ ∞ f)
    (hfx_md : IsModerateDecrease2D ∅ (fun p ↦ fderiv ℝ f p e20)) :
    Continuous (fourierSliceX2 f k₁) := by
  have hfx_cont : Continuous (fun p ↦ fderiv ℝ f p e20) :=
    (ContinuousLinearMap.apply ℝ ℝ e20).continuous.comp (hf_smooth.continuous_fderiv (by simp))
  rw [continuous_iff_continuousAt]; intro y₀
  obtain ⟨M, _, hM⟩ := slice_bound_of_moderate2D hfx_cont hfx_md (|y₀| + 1)
  have hcon : ContinuousOn
      (fun y : ℝ ↦ ∫ x : ℝ, ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x)
      (Icc (-(|y₀| + 1)) (|y₀| + 1)) :=
    continuousOn_of_dominated (bound := fun x ↦ M * (1 + x ^ 2)⁻¹)
      (fun y _ ↦ ((Complex.continuous_ofReal.comp
        (hfx_cont.comp (contDiff_vec2_left y).continuous)).mul
        (continuous_oscKernel k₁)).aestronglyMeasurable)
      (fun y hy ↦ Filter.Eventually.of_forall fun x ↦ by
        simpa [norm_oscKernel, Real.norm_eq_abs] using hM y hy x)
      (Integrable.const_mul integrable_inv_one_add_sq M)
      (Filter.Eventually.of_forall fun x ↦ ((Complex.continuous_ofReal.comp
        (hfx_cont.comp (continuous_vec2_prod.comp (continuous_const.prodMk continuous_id)))).mul
        continuous_const).continuousOn)
  exact continuousAt_const.mul
    (hcon.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le y₀]) (by linarith [le_abs_self y₀])))

/-- Continuity of `x ↦ fourierSliceY2 f x k₂` via dominated convergence (`\label{normal}`). -/
theorem continuous_fourierSliceY2_of_decay {f : Euclid2 → ℝ} {k₂ : ℝ}
    (hf_smooth : ContDiff ℝ ∞ f)
    (hfy_md : IsModerateDecrease2D ∅ (fun p ↦ fderiv ℝ f p e21)) :
    Continuous (fun x ↦ fourierSliceY2 f x k₂) := by
  have hW : ∀ p, swap2 p ∈ (∅ : Set Euclid2) ↔ p ∈ (∅ : Set Euclid2) := fun _ ↦ Iff.rfl
  have hf_sm : ContDiffOn ℝ ∞ f ∅ᶜ := by rw [compl_empty]; exact hf_smooth.contDiffOn
  rw [← fourierSliceX2_comp_swap2 hf_smooth k₂]
  exact continuous_fourierSliceX2_of_decay (hf_smooth.comp swap2.toContinuousLinearEquiv.contDiff)
    (isModerateDecrease2D_comp_swap2_e20 isClosed_empty hf_sm hW hfy_md)

/-- Lemma `\label{normal}`: for `IsNormal2D ∅ f`, `fourierSliceX2 f k₁` is of moderate
decrease (`IsModerateDecrease1DC`). -/
theorem isModerateDecrease1DC_fourierSliceX2_of_isNormal2D {f : Euclid2 → ℝ} {k₁ : ℝ}
    (hk : k₁ ≠ 0) (hf : IsNormal2D ∅ f) : IsModerateDecrease1DC (fourierSliceX2 f k₁) := by
  rcases hf with ⟨_, _, hf_sm, _, _, _, hfx_md, _, ⟨val, _, hzY⟩⟩
  have hf_all : ContDiff ℝ ∞ f := contDiff_of_contDiffOn_empty hf_sm
  have hfx_cont : Continuous (fun p ↦ fderiv ℝ f p e20) :=
    (ContinuousLinearMap.apply ℝ ℝ e20).continuous.comp (hf_all.continuous_fderiv (by simp))
  obtain ⟨C, hC, hbound⟩ := hfx_md
  let D : ℝ := (1 / |k₁|) * (((val + val + 1 : ℕ) : ℝ) * (4 * Real.pi * C / |k₁|))
  refine ⟨D, by positivity, fun y hy ↦ ?_⟩
  let g : ℝ → ℝ := sliceY2 (fun p ↦ fderiv ℝ f p e20) y
  have hz1 :
      {x : ℝ | g x = 0} = {x ∈ (sliceSetY2 ∅ y)ᶜ | iteratedDeriv 1 (sliceY2 f y) x = 0} := by
    ext x
    simp [g, sliceY2_def, sliceSetY2_def,
      iteratedDeriv_one_sliceY2_eq isClosed_empty hf_sm (by simp)]
  have hz2 :
      {x : ℝ | deriv g x = 0} =
        {x ∈ (sliceSetY2 ∅ y)ᶜ | iteratedDeriv 2 (sliceY2 f y) x = 0} := by
    ext x; simp [g, sliceSetY2_def, iteratedDeriv_two_sliceY2_eq isClosed_empty hf_sm (by simp)]
  have hosc := norm_integral_oscKernel_le_of_ncard_zeros (g := g) (M := C / |y| ^ 2) hk
    (by positivity) (((hf_all.fderiv_right (by simp : (2 : ℕ∞ω) + 1 ≤ ∞)).clm_apply
      contDiff_const).comp ((contDiff_vec2_left y).of_le (by simp)))
    (integrable_sliceY2_of_moderate hfx_cont ⟨C, hC, hbound⟩ y)
    (fun x ↦ (hbound (vec2 x y) (by simp) (hy.trans_le (abs_snd_le_norm_vec2 x y))).trans
      (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos (zero_lt_one.trans hy))
        (by rw [sq_abs, norm_vec2_sq]; linarith [sq_nonneg x])))
    (hz1 ▸ (hzY y 1 (by norm_num)).1) (hz1 ▸ (hzY y 1 (by norm_num)).2)
    (hz2 ▸ (hzY y 2 (by norm_num)).1) (hz2 ▸ (hzY y 2 (by norm_num)).2)
  rw [fourierSliceX2_def, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hosc (by positivity)).trans_eq (by dsimp [D]; ring)

/-- Lemma `\label{normal}`: for `IsNormal2D ∅ f`, `fourierSliceY2 f · k₂` is of moderate
decrease (`IsModerateDecrease1DC`). -/
theorem isModerateDecrease1DC_fourierSliceY2_of_isNormal2D {f : Euclid2 → ℝ} {k₂ : ℝ}
    (hk : k₂ ≠ 0) (hf : IsNormal2D ∅ f) :
    IsModerateDecrease1DC (fun x ↦ fourierSliceY2 f x k₂) := by
  rw [← fourierSliceX2_comp_swap2 (contDiff_of_contDiffOn_empty hf.2.2.1) k₂]
  exact isModerateDecrease1DC_fourierSliceX2_of_isNormal2D hk (isNormal2D_comp_swap2_empty hf)

private lemma integrable_sliceY2_fderiv_of_outside {f : Euclid2 → ℝ} {W : Set Euclid2}
    {R_W y : ℝ} (hW_sub : W ⊆ Metric.closedBall 0 R_W) (hWc : IsClosed W)
    (hf_sm : ContDiffOn ℝ ∞ f Wᶜ) (hfx_md : IsModerateDecrease2D W (fun p ↦ fderiv ℝ f p e20))
    (hy : max 1 R_W < |y|) : Integrable (sliceY2 (fun p ↦ fderiv ℝ f p e20) y) := by
  obtain ⟨C, _, hbound⟩ := hfx_md
  have hy1 : 1 < |y| := (le_max_left _ _).trans_lt hy
  have hyRW : R_W < |y| := (le_max_right _ _).trans_lt hy
  have hcompl : ∀ x : ℝ, vec2 x y ∈ Wᶜ := fun x hxW ↦ by
    have h1 : ‖vec2 x y‖ ≤ R_W := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hW_sub hxW
    linarith [abs_snd_le_norm_vec2 x y]
  have hcont : Continuous (sliceY2 (fun p ↦ fderiv ℝ f p e20) y) := by
    rw [← continuousOn_univ]
    exact ((hf_sm.fderiv_of_isOpen hWc.isOpen_compl (m := ∞) (by simp)).clm_apply
      contDiffOn_const).continuousOn.comp (contDiff_vec2_left y).continuous.continuousOn
      (fun x _ ↦ hcompl x)
  refine (Integrable.const_mul integrable_inv_one_add_sq (2 * C)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx2 : 1 + x ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_abs y, sq_nonneg x]
  have hdec := hbound (vec2 x y) (hcompl x) (hy1.trans_le (abs_snd_le_norm_vec2 x y))
  rw [norm_vec2_sq] at hdec; rw [Real.norm_eq_abs]
  calc |sliceY2 (fun p ↦ fderiv ℝ f p e20) y x| ≤ C / (x ^ 2 + y ^ 2) := hdec
    _ = 2 * C * (2 * (x ^ 2 + y ^ 2))⁻¹ := by field_simp
    _ ≤ 2 * C * (1 + x ^ 2)⁻¹ := by gcongr

private lemma fourierSliceX2_decay_outside_of_isQuasiNormal2D {f : Euclid2 → ℝ} {W : Set Euclid2}
    {R_W k₁ : ℝ} (hW_sub : W ⊆ Metric.closedBall 0 R_W) (hk : k₁ ≠ 0) (hf : IsQuasiNormal2D W f) :
    ∃ R ≥ 1, ∃ D > 0, ∀ y : ℝ, R < |y| → ‖fourierSliceX2 f k₁ y‖ ≤ D / |y| ^ 2 := by
  rcases hf with ⟨hWc, _, hf_sm, _, _, _, hfx_md, _, ⟨R₀, _, B, _, _, hzY⟩⟩
  obtain ⟨C, hC, hbound⟩ := hfx_md
  let R : ℝ := max (max 1 R_W) R₀
  let D : ℝ := (1 / |k₁|) * ((((4 + 1 : ℕ) : ℝ) * (4 * Real.pi / |k₁|) + 8 * B) * C)
  refine ⟨R, (le_max_left 1 R_W).trans (le_max_left _ _), D, by positivity, fun y hy ↦ ?_⟩
  have hy1RW : max 1 R_W < |y| := (le_max_left _ _).trans_lt hy
  have hy1 : 1 < |y| := (le_max_left 1 R_W).trans_lt hy1RW
  have hyRW : R_W < |y| := (le_max_right 1 R_W).trans_lt hy1RW
  have hyR₀ : R₀ < |y| := (le_max_right _ _).trans_lt hy
  have hcompl : ∀ x : ℝ, vec2 x y ∈ Wᶜ := fun x hxW ↦ by
    have h1 : ‖vec2 x y‖ ≤ R_W := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hW_sub hxW
    linarith [abs_snd_le_norm_vec2 x y]
  let g : ℝ → ℝ := sliceY2 (fun p ↦ fderiv ℝ f p e20) y
  have hg_cd : ContDiff ℝ 2 g := by
    rw [← contDiffOn_univ]
    exact (((hf_sm.fderiv_of_isOpen hWc.isOpen_compl (m := ∞) (by simp)).clm_apply
      contDiffOn_const).comp (contDiff_vec2_left y).contDiffOn
      (fun x _ ↦ hcompl x)).of_le (by simp)
  obtain ⟨n, u, v, hnS, huv, hlen, hcov⟩ :=
    inBoundedIntervals_four_of_pair (hzY y hyR₀ 1 (by norm_num)) (hzY y hyR₀ 2 (by norm_num))
  have hosc := norm_integral_oscKernel_le_of_inBoundedIntervals (g := g) (M := C / |y| ^ 2)
    (L := 8 * B) hk (by positivity) (by positivity) hg_cd
    (integrable_sliceY2_fderiv_of_outside hW_sub hWc hf_sm ⟨C, hC, hbound⟩ hy1RW)
    (fun x ↦ (hbound (vec2 x y) (hcompl x) (hy1.trans_le (abs_snd_le_norm_vec2 x y))).trans
      (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos (zero_lt_one.trans hy1))
        (by rw [sq_abs, norm_vec2_sq]; linarith [sq_nonneg x])))
    ⟨n, u, v, hnS, huv, hlen, fun x hx ↦ hx.elim
      (fun h ↦ hcov (Or.inl ⟨hcompl x, by
        simpa [g, sliceY2_def, iteratedDeriv_one_sliceY2_eq hWc hf_sm (hcompl x)] using h⟩))
      (fun h ↦ hcov (Or.inr ⟨hcompl x, by
        simpa [g, iteratedDeriv_two_sliceY2_eq hWc hf_sm (hcompl x)] using h⟩))⟩
  rw [fourierSliceX2_def, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hosc (by positivity)).trans_eq (by dsimp [D]; ring)

/-- Lemma `\label{quasinormal}`: for `IsQuasiNormal2D ∅ f`, `fourierSliceX2 f k₁` is of moderate
decrease (`IsModerateDecrease1DC`). -/
theorem isModerateDecrease1DC_fourierSliceX2_of_isQuasiNormal2D {f : Euclid2 → ℝ} {k₁ : ℝ}
    (hk : k₁ ≠ 0) (hf : IsQuasiNormal2D ∅ f) : IsModerateDecrease1DC (fourierSliceX2 f k₁) := by
  have hcont := continuous_fourierSliceX2_of_decay (k₁ := k₁)
    (contDiff_of_contDiffOn_empty hf.2.2.1) hf.2.2.2.2.2.2.1
  obtain ⟨_, _, D₀, hD₀, hdecay⟩ :=
    fourierSliceX2_decay_outside_of_isQuasiNormal2D (R_W := 0) (empty_subset _) hk hf
  obtain ⟨C, hC, hC_dec⟩ := extend_decay_to_gt_one 2 hcont.norm.continuousOn (empty_subset _) hD₀
    (fun y hy ↦ by simpa [Real.norm_eq_abs] using hdecay y hy)
  exact ⟨C, hC, fun y hy ↦ by simpa [Real.norm_eq_abs, abs_norm] using hC_dec y hy⟩

/-- Lemma `\label{quasinormal}`: for `IsQuasiNormal2D ∅ f`, `fourierSliceY2 f · k₂` is of moderate
decrease (`IsModerateDecrease1DC`). -/
theorem isModerateDecrease1DC_fourierSliceY2_of_isQuasiNormal2D {f : Euclid2 → ℝ} {k₂ : ℝ}
    (hk : k₂ ≠ 0) (hf : IsQuasiNormal2D ∅ f) :
    IsModerateDecrease1DC (fun x ↦ fourierSliceY2 f x k₂) := by
  rw [← fourierSliceX2_comp_swap2 (contDiff_of_contDiffOn_empty hf.2.2.1) k₂]
  have hW : ∀ p, swap2 p ∈ (∅ : Set Euclid2) ↔ p ∈ (∅ : Set Euclid2) := fun _ ↦ Iff.rfl
  exact isModerateDecrease1DC_fourierSliceX2_of_isQuasiNormal2D hk
    (isQuasiNormal2D_comp_swap2 hW hf)

/-- Lemma `\label{quasinormal}`: for `IsQuasiSplitNormal2D ∅ f`, `fourierSliceX2 f k₁` is of
moderate decrease (`IsModerateDecrease1DC`). -/
theorem isModerateDecrease1DC_fourierSliceX2_of_isQuasiSplitNormal2D {f : Euclid2 → ℝ} {k₁ : ℝ}
    (hk : k₁ ≠ 0) (hf : IsQuasiSplitNormal2D ∅ f) :
    IsModerateDecrease1DC (fourierSliceX2 f k₁) := by
  rcases hf with ⟨_, _, hf_sm, _, _, _, hfx_md, _, ⟨R₀, _, f₁, f₂, hf₁, hf₂, hsplit⟩⟩
  have hcont := continuous_fourierSliceX2_of_decay (k₁ := k₁)
    (contDiff_of_contDiffOn_empty hf_sm) hfx_md
  obtain ⟨R₁, _, D₁, _, hd₁⟩ := fourierSliceX2_decay_outside_of_isQuasiNormal2D Subset.rfl hk hf₁
  obtain ⟨R₂, _, D₂, _, hd₂⟩ := fourierSliceX2_decay_outside_of_isQuasiNormal2D Subset.rfl hk hf₂
  let R : ℝ := max (max 1 R₀) (max R₁ R₂)
  have hdecay_R : ∀ y : ℝ, R < |y| → |‖fourierSliceX2 f k₁ y‖| ≤ (D₁ + D₂) / |y| ^ 2 := by
    intro y hy
    have hy1R₀ : max 1 R₀ < |y| := (le_max_left _ _).trans_lt hy
    have hyR₀ : R₀ < |y| := (le_max_right 1 R₀).trans_lt hy1R₀
    have hyR₁ : R₁ < |y| := ((le_max_left R₁ R₂).trans (le_max_right _ _)).trans_lt hy
    have hyR₂ : R₂ < |y| := ((le_max_right R₁ R₂).trans (le_max_right _ _)).trans_lt hy
    have hint1 := integrable_ofReal_mul_oscKernel (integrable_sliceY2_fderiv_of_outside Subset.rfl
      Metric.isClosed_closedBall hf₁.2.2.1 hf₁.2.2.2.2.2.2.1 hy1R₀) k₁
    have hint2 := integrable_ofReal_mul_oscKernel (integrable_sliceY2_fderiv_of_outside Subset.rfl
      Metric.isClosed_closedBall hf₂.2.2.1 hf₂.2.2.2.2.2.2.1 hy1R₀) k₁
    dsimp only [sliceY2_def] at hint1 hint2
    have heq : fourierSliceX2 f k₁ y = fourierSliceX2 f₁ k₁ y + fourierSliceX2 f₂ k₁ y := by
      simp only [fourierSliceX2_def]
      have hfun : (fun x : ℝ ↦ ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) =
          fun x : ℝ ↦
            ((fderiv ℝ f₁ (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x +
            ((fderiv ℝ f₂ (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x := by
        ext x
        have hpt := fderiv_e20_split_of_ball hf₁.2.2.1 hf₂.2.2.1 hsplit
          (hyR₀.trans_le (abs_snd_le_norm_vec2 x y))
        simp only [hpt, Complex.ofReal_add]; ring
      rw [hfun, integral_add hint1 hint2, mul_add]
    rw [abs_norm, heq]
    exact (norm_add_le _ _).trans ((add_le_add (hd₁ y hyR₁) (hd₂ y hyR₂)).trans_eq (by ring))
  obtain ⟨C, hC, hC_dec⟩ := extend_decay_to_gt_one 2 hcont.norm.continuousOn (empty_subset _)
    (R := R) (C₀ := D₁ + D₂) (by positivity) hdecay_R
  exact ⟨C, hC, fun y hy ↦ by simpa [Real.norm_eq_abs, abs_norm] using hC_dec y hy⟩

/-- Lemma `\label{quasinormal}`: for `IsQuasiSplitNormal2D ∅ f`, `fourierSliceY2 f · k₂` is of
moderate decrease (`IsModerateDecrease1DC`). -/
theorem isModerateDecrease1DC_fourierSliceY2_of_isQuasiSplitNormal2D {f : Euclid2 → ℝ} {k₂ : ℝ}
    (hk : k₂ ≠ 0) (hf : IsQuasiSplitNormal2D ∅ f) :
    IsModerateDecrease1DC (fun x ↦ fourierSliceY2 f x k₂) := by
  rw [← fourierSliceX2_comp_swap2 (contDiff_of_contDiffOn_empty hf.2.2.1) k₂]
  exact isModerateDecrease1DC_fourierSliceX2_of_isQuasiSplitNormal2D hk
    (isQuasiSplitNormal2D_comp_swap2_empty hf)

end Papers.arxiv_2403_09584
