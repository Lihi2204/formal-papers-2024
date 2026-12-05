module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian,
"An Optimal Control Approach for Inverse Problems with Deep Learnable Regularizers",
arXiv:2409.00498 (v1), https://arxiv.org/abs/2409.00498.
Original paper copyright (c) 2024 Wanyu Bian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Deep Learnable CNN Regularizer with Log-Cosh Sparsity Penalty and SiLU Activation

This module formalizes the deep learnable regularizer architecture introduced in Section 5 of
Wanyu Bian, *An Optimal Control Approach for Inverse Problems with Deep Learnable Regularizers*
(`arXiv:2409.00498v1`), under standard Lean axioms.

The regularizer takes the composite form $\mathcal{R}(\mathbf{x}; \theta) =
\psi(\mathcal{G}(\mathbf{x}; \theta))$, combining:
1. the smooth, strictly convex coordinatewise sparsity penalty
   $\psi(\mathbf{x}) = \sum_i \log \cosh(x_i)$ on `EuclideanSpace ℝ I`, whose scalar density
   `logCosh` approximates $|x| - \log 2$ at $\pm \infty$ and $x^2 / 2$ near $0$;
2. the smooth componentwise sigmoid-weighted linear unit (`silu` / `siluMap`) activation
   $\sigma(x) = x / (1 + e^{-x})$ with globally bounded first and second derivatives; and
3. a bias-free $(m + 2)$-layer 2D discrete $3 \times 3$ convolutional feature extractor
   `cnnFeatureMap` mapping single-channel $H \times W$ images through a $1 \to d$ input layer,
   $m$ hidden $d \to d$ layers separated by `siluMap`, and a final $d \to 1$ output layer.

## Main declarations

- **Scalar `logCosh` sparsity density**:
  `logCosh`, `logCosh_nonneg`, `logCosh_eq_zero_iff`,
  `logCosh_pos_iff`, `hasDerivAt_logCosh`,
  `deriv_logCosh`, `deriv_deriv_logCosh`,
  `contDiff_logCosh`, `contDiff_two_logCosh`,
  `abs_deriv_logCosh_lt_one`, `deriv_deriv_logCosh_pos`,
  `deriv_deriv_logCosh_le_one`, `strictConvexOn_logCosh`,
  `lipschitzWith_one_deriv_logCosh`, `abs_sub_log_two_le_logCosh`,
  `logCosh_le_abs_sub_log_two_add`, `tendsto_logCosh_sub_atTop`,
  `tendsto_logCosh_sub_atBot`, `logCosh_le_half_sq`,
  `half_sq_sub_quartic_le_logCosh`, `isLittleO_logCosh_sub_half_sq`.
- **Vector `logCoshPenalty` on `EuclideanSpace ℝ I`**:
  `logCoshPenalty`, `logCoshPenalty_nonneg`,
  `logCoshPenalty_eq_zero_iff`, `contDiff_logCoshPenalty`,
  `contDiff_two_logCoshPenalty`, `hasGradientAt_logCoshPenalty`,
  `gradient_logCoshPenalty`, `gradient_logCoshPenalty_apply`,
  `strictConvexOn_logCoshPenalty`,
  `norm_gradient_logCoshPenalty_sub_le`,
  `exists_norm_fderiv_logCoshPenalty_le`,
  `exists_norm_iteratedFDeriv_two_logCoshPenalty_le`.
- **SiLU activation (`silu` and `siluMap`)**:
  `silu`, `contDiff_silu`, `contDiff_two_silu`,
  `abs_deriv_silu_le_two`, `abs_deriv_deriv_silu_le_two`,
  `siluMap`, `contDiff_siluMap`,
  `contDiff_two_siluMap`, `exists_norm_fderiv_siluMap_le`,
  `exists_norm_iteratedFDeriv_two_siluMap_le`.
- **2D $3 \times 3$ convolution and $(m + 2)$-layer CNN regularizer**:
  `FeatureMap`, `ConvKernel3x3`, `conv2d3x3`,
  `conv2d3x3LinearRight`, `conv2d3x3LinearLeft`,
  `contDiff_conv2d3x3`, `CnnWeightIndex`,
  `CnnWeights`, `cnnFirstKernel`,
  `cnnHiddenKernel`, `cnnLastKernel`,
  `cnnHiddenStack`, `cnnFeatureMap`,
  `cnnRegularizer`, `cnnRegularizer_nonneg`,
  `cnnRegularizer_zero_left`, `contDiff_cnnFeatureMap`,
  `contDiff_two_cnnFeatureMap`, `contDiff_cnnRegularizer`,
  `contDiff_two_cnnRegularizer`,
  `exists_lipschitz_gradient_cnnRegularizer`,
  `exists_threeLayer_cnnRegularizer_pos`.

## Source correspondence

- Section 5, paragraph 1 (`arXiv:2409.00498v1`, lines 299–301): scalar density $\log \cosh(x)$,
  vector sparsity penalty $\psi(\mathbf{x}) = \sum_{i=1}^n \log \cosh(\mathbf{x}_i)$, twice
  differentiability, large-$|x|$ approximation $|x| - \log(2)$, and small-$x$ approximation
  $x^2 / 2$.
- Section 5, `\label{eq:g}` and paragraphs 2–3 (`arXiv:2409.00498v1`, lines 302–315): SiLU
  activation $\sigma(x) = x / (1 + e^{-x})$, $3 \times 3$ multi-channel discrete convolution
  `*`, $(m + 2)$-layer bias-free CNN feature extractor $\mathcal{G}(\mathbf{x}; \theta)$ (whose
  first-layer weight is denoted $\mathbf{w}_1$ in `\label{eq:g}` and $\mathbf{w}_0$ in line 310),
  and composite regularizer $\mathcal{R}(\mathbf{x}; \theta) = \psi(\mathcal{G}(\mathbf{x};
  \theta))$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff ENNReal Gradient NNReal Topology

namespace Papers.arxiv_2409_00498

/-! ### Private bounded-$C^2$ composition helpers -/

private def HasBoundedC2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) : Prop :=
  ContDiff ℝ 2 f ∧ (∃ M₁ ≥ 0, ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) ∧
    (∃ M₂ ≥ 0, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂)

private lemma norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

private lemma norm_iteratedFDeriv_two_le_of_lipschitz_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : ℝ≥0} (hlip : LipschitzWith L (fderiv ℝ f)) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ ≤ L := by
  rw [norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ hlip

private lemma hasBoundedC2_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) : HasBoundedC2 L := by
  refine ⟨L.contDiff, ⟨‖L‖, norm_nonneg L, fun x ↦ ?_⟩, ⟨0, le_rfl, fun x ↦ ?_⟩⟩
  · rw [L.fderiv]
  · have hfderiv : fderiv ℝ (L : E → F) = fun _ ↦ L := funext fun _ ↦ L.fderiv
    rw [norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv, hfderiv]
    simp

private lemma norm_fderiv_sub_le_of_hasBoundedC2 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : HasBoundedC2 f) :
    ∃ L ≥ 0, ∀ x₁ x₂ : E, ‖fderiv ℝ f x₁ - fderiv ℝ f x₂‖ ≤ L * ‖x₁ - x₂‖ := by
  obtain ⟨M₂, hM₂0, hM₂⟩ := hf.2.2
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.1.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  refine ⟨M₂, hM₂0, fun x₁ x₂ ↦ ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun x _ ↦ hd x)
    (fun x _ ↦ by rw [← norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv]; exact hM₂ x)
    convex_univ (mem_univ x₁) (mem_univ x₂)

private lemma hasBoundedC2_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} (hg : HasBoundedC2 g) (hf : HasBoundedC2 f) :
    HasBoundedC2 (fun x ↦ g (f x)) := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := hf.2.1
  obtain ⟨N₁, hN₁0, hN₁⟩ := hg.2.1
  obtain ⟨M₂, hM₂0, hM₂⟩ := norm_fderiv_sub_le_of_hasBoundedC2 hf
  obtain ⟨N₂, hN₂0, hN₂⟩ := norm_fderiv_sub_le_of_hasBoundedC2 hg
  have hdf : Differentiable ℝ f := hf.1.differentiable (by decide)
  have hdg : Differentiable ℝ g := hg.1.differentiable (by decide)
  have hf_lip : ∀ x₁ x₂ : E, ‖f x₁ - f x₂‖ ≤ M₁ * ‖x₁ - x₂‖ := fun x₁ x₂ ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun x _ ↦ hdf x)
      (fun x _ ↦ hM₁ x) convex_univ (mem_univ x₁) (mem_univ x₂)
  refine ⟨hg.1.comp hf.1, ⟨N₁ * M₁, by positivity, fun x ↦ ?_⟩, ?_⟩
  · change ‖fderiv ℝ (g ∘ f) x‖ ≤ N₁ * M₁
    rw [fderiv_comp x (hdg (f x)) (hdf x)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hN₁ (f x)) (hM₁ x) (norm_nonneg _) hN₁0)
  · set K : ℝ := N₂ * M₁ ^ 2 + N₁ * M₂
    have hK0 : 0 ≤ K := by positivity
    have hlip : LipschitzWith K.toNNReal (fderiv ℝ (fun x ↦ g (f x))) := by
      refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
      change dist (fderiv ℝ (g ∘ f) x₁) (fderiv ℝ (g ∘ f) x₂) ≤ K.toNNReal * dist x₁ x₂
      rw [Real.coe_toNNReal K hK0, dist_eq_norm, dist_eq_norm,
        fderiv_comp x₁ (hdg (f x₁)) (hdf x₁), fderiv_comp x₂ (hdg (f x₂)) (hdf x₂)]
      have hsplit :
          (fderiv ℝ g (f x₁)).comp (fderiv ℝ f x₁) -
              (fderiv ℝ g (f x₂)).comp (fderiv ℝ f x₂) =
            (fderiv ℝ g (f x₁) - fderiv ℝ g (f x₂)).comp (fderiv ℝ f x₁) +
              (fderiv ℝ g (f x₂)).comp (fderiv ℝ f x₁ - fderiv ℝ f x₂) := by
        ext v
        simp [sub_add_sub_cancel]
      rw [hsplit]
      calc
        ‖(fderiv ℝ g (f x₁) - fderiv ℝ g (f x₂)).comp (fderiv ℝ f x₁) +
            (fderiv ℝ g (f x₂)).comp (fderiv ℝ f x₁ - fderiv ℝ f x₂)‖
            ≤ ‖(fderiv ℝ g (f x₁) - fderiv ℝ g (f x₂)).comp (fderiv ℝ f x₁)‖ +
                ‖(fderiv ℝ g (f x₂)).comp (fderiv ℝ f x₁ - fderiv ℝ f x₂)‖ := norm_add_le _ _
        _ ≤ ‖fderiv ℝ g (f x₁) - fderiv ℝ g (f x₂)‖ * ‖fderiv ℝ f x₁‖ +
              ‖fderiv ℝ g (f x₂)‖ * ‖fderiv ℝ f x₁ - fderiv ℝ f x₂‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ (N₂ * ‖f x₁ - f x₂‖) * M₁ + N₁ * (M₂ * ‖x₁ - x₂‖) := by
            gcongr
            · exact hN₂ (f x₁) (f x₂)
            · exact hM₁ x₁
            · exact hN₁ (f x₂)
            · exact hM₂ x₁ x₂
        _ ≤ (N₂ * (M₁ * ‖x₁ - x₂‖)) * M₁ + N₁ * (M₂ * ‖x₁ - x₂‖) := by
            gcongr
            exact hf_lip x₁ x₂
        _ = K * ‖x₁ - x₂‖ := by ring
    exact ⟨K, hK0, fun x ↦ by
      simpa [Real.coe_toNNReal K hK0] using
        norm_iteratedFDeriv_two_le_of_lipschitz_fderiv hlip x⟩

/-! ### 1. Scalar `logCosh` and vector `logCoshPenalty` -/

/-- The smooth scalar sparsity density $\log \cosh(x)$ on `ℝ`. -/
noncomputable def logCosh (x : ℝ) : ℝ :=
  Real.log (Real.cosh x)

theorem logCosh_def (x : ℝ) : logCosh x = Real.log (Real.cosh x) :=
  rfl

@[grind =]
theorem logCosh_apply (x : ℝ) : logCosh x = Real.log (Real.cosh x) :=
  rfl

@[simp, grind =]
theorem logCosh_zero : logCosh 0 = 0 := by
  rw [logCosh_def, Real.cosh_zero, Real.log_one]

/-- `logCosh` is an even function on `ℝ`. -/
@[simp]
theorem logCosh_neg (x : ℝ) : logCosh (-x) = logCosh x := by
  rw [logCosh_def, logCosh_def, Real.cosh_neg]

/-- `logCosh` is nonnegative everywhere on `ℝ`. -/
theorem logCosh_nonneg (x : ℝ) : 0 ≤ logCosh x :=
  Real.log_nonneg (Real.one_le_cosh x)

/-- `logCosh x` vanishes if and only if `x = 0`. -/
@[simp]
theorem logCosh_eq_zero_iff {x : ℝ} : logCosh x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [logCosh_def, Real.log_eq_zero] at h
    have hcosh : Real.cosh x = 1 := by
      rcases h with h0 | h1 | hm1
      · linarith [Real.one_le_cosh x]
      · exact h1
      · linarith [Real.one_le_cosh x]
    have hprod : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : (Real.exp x - 1) ^ 2 = 0 := by
      rw [Real.cosh_eq] at hcosh
      linear_combination 2 * Real.exp x * hcosh - hprod
    have hexp : Real.exp x = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact Real.exp_injective (hexp.trans Real.exp_zero.symm)
  · rintro rfl
    exact logCosh_zero

/-- `logCosh x` is strictly positive if and only if `x ≠ 0`. -/
theorem logCosh_pos_iff {x : ℝ} : 0 < logCosh x ↔ x ≠ 0 := by
  rw [(logCosh_nonneg x).lt_iff_ne', ne_eq, logCosh_eq_zero_iff]

/-- The derivative of `logCosh` at `x` is `Real.tanh x`. -/
theorem hasDerivAt_logCosh (x : ℝ) : HasDerivAt logCosh (Real.tanh x) x :=
  Real.hasDerivAt_log_cosh x

@[simp]
theorem deriv_logCosh (x : ℝ) : deriv logCosh x = Real.tanh x :=
  (hasDerivAt_logCosh x).deriv

/-- The second derivative of `logCosh` at `x` is `(Real.cosh x)⁻¹ ^ 2`. -/
theorem deriv_deriv_logCosh (x : ℝ) : deriv (deriv logCosh) x = (Real.cosh x)⁻¹ ^ 2 := by
  rw [funext deriv_logCosh, Real.deriv_tanh, one_div, inv_pow]

/-- `logCosh` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_logCosh : ContDiff ℝ ∞ logCosh :=
  Real.contDiff_cosh.log fun x ↦ (Real.cosh_pos x).ne'

/-- `logCosh` is twice continuously differentiable (`C^2`) on `ℝ`. -/
theorem contDiff_two_logCosh : ContDiff ℝ 2 logCosh :=
  contDiff_logCosh.of_le (WithTop.coe_le_coe.mpr le_top)

/-- The first derivative of `logCosh` lies strictly in `(-1, 1)`. -/
theorem abs_deriv_logCosh_lt_one (x : ℝ) : |deriv logCosh x| < 1 := by
  rw [deriv_logCosh, abs_lt]
  exact ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩

/-- The second derivative of `logCosh` is strictly positive everywhere. -/
theorem deriv_deriv_logCosh_pos (x : ℝ) : 0 < deriv (deriv logCosh) x := by
  rw [deriv_deriv_logCosh]
  positivity

/-- The second derivative of `logCosh` is at most `1` everywhere. -/
theorem deriv_deriv_logCosh_le_one (x : ℝ) : deriv (deriv logCosh) x ≤ 1 := by
  rw [deriv_deriv_logCosh]
  have hinv : (Real.cosh x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh x)
  nlinarith [inv_nonneg.mpr (Real.cosh_pos x).le]

/-- `logCosh` is strictly convex on `ℝ`. -/
theorem strictConvexOn_logCosh : StrictConvexOn ℝ univ logCosh := by
  refine StrictMono.strictConvexOn_univ_of_deriv contDiff_logCosh.continuous ?_
  rw [funext deriv_logCosh]
  exact Real.tanh_strictMono

/-- The derivative of `logCosh` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_deriv_logCosh : LipschitzWith 1 (deriv logCosh) := by
  refine lipschitzWith_of_nnNorm_deriv_le ?_ fun x ↦ ?_
  · rw [funext deriv_logCosh]
    exact fun x ↦ (Real.hasDerivAt_tanh x).differentiableAt
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      abs_of_pos (deriv_deriv_logCosh_pos x), NNReal.coe_one]
    exact deriv_deriv_logCosh_le_one x

/-- Global lower bound `|x| - log 2 ≤ logCosh x` on `ℝ`. -/
theorem abs_sub_log_two_le_logCosh (x : ℝ) : |x| - Real.log 2 ≤ logCosh x :=
  Real.abs_sub_log_two_le_log_cosh x

private lemma logCosh_sub_abs_sub_log_two (x : ℝ) :
    logCosh x - (|x| - Real.log 2) = Real.log (1 + Real.exp (-(2 * |x|))) := by
  have hexp : Real.exp |x| * Real.exp (-(2 * |x|)) = Real.exp (-|x|) := by
    rw [← Real.exp_add]
    ring_nf
  have hcosh : Real.cosh x = (Real.exp |x| / 2) * (1 + Real.exp (-(2 * |x|))) := by
    have habs : Real.cosh |x| = Real.cosh x := by
      rcases le_total 0 x with hx | hx <;> simp [abs_of_nonneg, abs_of_nonpos, hx]
    rw [← habs, Real.cosh_eq]
    linarith
  rw [logCosh_def, hcosh, Real.log_mul (by positivity) (by positivity),
    Real.log_div (Real.exp_pos |x|).ne' two_ne_zero, Real.log_exp]
  ring

/-- Quantitative large-`|x|` upper bound `logCosh x ≤ |x| - log 2 + exp (-2 |x|)`. -/
theorem logCosh_le_abs_sub_log_two_add (x : ℝ) :
    logCosh x ≤ |x| - Real.log 2 + Real.exp (-(2 * |x|)) := by
  have hlog : Real.log (1 + Real.exp (-(2 * |x|))) ≤ Real.exp (-(2 * |x|)) := by
    have h1 : 1 + Real.exp (-(2 * |x|)) ≤ Real.exp (Real.exp (-(2 * |x|))) := by
      linarith [Real.add_one_le_exp (Real.exp (-(2 * |x|)))]
    simpa only [Real.log_exp] using Real.log_le_log (by positivity) h1
  linarith [logCosh_sub_abs_sub_log_two x]

/-- As `x → +∞`, `logCosh x - (|x| - log 2)` converges to `0`. -/
theorem tendsto_logCosh_sub_atTop :
    Tendsto (fun x ↦ logCosh x - (|x| - Real.log 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ Real.exp (-x) ^ 2) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
    (Eventually.of_forall fun x ↦ sub_nonneg.mpr (abs_sub_log_two_le_logCosh x)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hexp : Real.exp (-(2 * |x|)) = Real.exp (-x) ^ 2 := by
    rw [abs_of_nonneg hx, ← Real.exp_nat_mul]
    ring_nf
  linarith [logCosh_le_abs_sub_log_two_add x]

/-- As `x → -∞`, `logCosh x - (|x| - log 2)` converges to `0`. -/
theorem tendsto_logCosh_sub_atBot :
    Tendsto (fun x ↦ logCosh x - (|x| - Real.log 2)) atBot (𝓝 0) := by
  simpa only [Function.comp_def, logCosh_neg, abs_neg] using
    tendsto_logCosh_sub_atTop.comp tendsto_neg_atBot_atTop

/-- Global quadratic upper bound `logCosh x ≤ x ^ 2 / 2` on `ℝ`. -/
theorem logCosh_le_half_sq (x : ℝ) : logCosh x ≤ x ^ 2 / 2 := by
  simpa only [logCosh_def, Real.log_exp] using
    Real.log_le_log (Real.cosh_pos x) (Real.cosh_le_exp_half_sq x)

/-- Sharp global quartic lower bound `x ^ 2 / 2 - x ^ 4 / 12 ≤ logCosh x` on `ℝ`. -/
theorem half_sq_sub_quartic_le_logCosh (x : ℝ) :
    x ^ 2 / 2 - x ^ 4 / 12 ≤ logCosh x := by
  have htanh_sq : ∀ t : ℝ, Real.tanh t ^ 2 ≤ t ^ 2 := fun t ↦ by
    have hlip := lipschitzWith_one_deriv_logCosh.dist_le_mul t 0
    rw [deriv_logCosh, deriv_logCosh, Real.tanh_zero, NNReal.coe_one, one_mul,
      Real.dist_eq, sub_zero, Real.dist_eq, sub_zero] at hlip
    exact sq_le_sq.mpr hlip
  let h : ℝ → ℝ := fun t ↦ Real.tanh t - t + t ^ 3 / 3
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (t ^ 2 - Real.tanh t ^ 2) t := fun t ↦ by
    have hd : HasDerivAt h (1 / Real.cosh t ^ 2 - 1 + (3 : ℝ) * t ^ (3 - 1) / 3) t :=
      ((Real.hasDerivAt_tanh t).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 3 t).div_const 3)
    refine hd.congr_deriv ?_
    linear_combination -Real.one_sub_tanh_sq t
  have hh_mono : Monotone h := monotone_of_deriv_nonneg
    (fun t ↦ (hh_deriv t).differentiableAt)
    (fun t ↦ by rw [(hh_deriv t).deriv]; linarith [htanh_sq t])
  have hh_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t := fun t ht ↦ by
    have h0 : h 0 = 0 := by simp [h]
    exact h0 ▸ hh_mono ht
  let g : ℝ → ℝ := fun t ↦ logCosh t - (t ^ 2 / 2 - t ^ 4 / 12)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (h t) t := fun t ↦ by
    have hd : HasDerivAt g
        (Real.tanh t - ((2 : ℝ) * t ^ (2 - 1) / 2 - (4 : ℝ) * t ^ (4 - 1) / 12)) t :=
      (hasDerivAt_logCosh t).sub
        (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 4 t).div_const 12))
    refine hd.congr_deriv ?_
    dsimp only [h]
    ring
  have hg_mono : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hg_deriv t).deriv]
      exact hh_nonneg t (interior_subset ht))
  have hg_abs : 0 ≤ g |x| := by
    have hg0 : g 0 = 0 := by simp [g]
    exact hg0 ▸ hg_mono (le_rfl : (0 : ℝ) ∈ Ici 0) (abs_nonneg x) (abs_nonneg x)
  have hg_even : g |x| = g x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]
      simp only [g, logCosh_neg]
      ring
  dsimp only [g] at hg_abs hg_even
  linarith

/-- Near `0`, `logCosh x - x ^ 2 / 2 = o(x ^ 2)`. -/
theorem isLittleO_logCosh_sub_half_sq :
    (fun x ↦ logCosh x - x ^ 2 / 2) =o[𝓝 0] (fun x ↦ x ^ 2) := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ 2 / 12) 0 := by fun_prop
  have hev : ∀ᶠ x : ℝ in 𝓝 0, x ^ 2 / 12 < c :=
    hcont.eventually (gt_mem_nhds (by simpa using hc))
  filter_upwards [hev] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  have hle1 := logCosh_le_half_sq x
  have hle2 := half_sq_sub_quartic_le_logCosh x
  have habs : |logCosh x - x ^ 2 / 2| ≤ (x ^ 2 / 12) * x ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  exact habs.trans (mul_le_mul_of_nonneg_right hx.le (sq_nonneg x))

section VectorLogCoshPenalty

variable {I : Type*} [Fintype I]

/-- The coordinatewise sparsity penalty $\psi(\mathbf{x}) = \sum_i \log \cosh(x_i)$ on
`EuclideanSpace ℝ I`. -/
noncomputable def logCoshPenalty (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i : I, logCosh (x.ofLp i)

theorem logCoshPenalty_def (x : EuclideanSpace ℝ I) :
    logCoshPenalty x = ∑ i : I, logCosh (x.ofLp i) :=
  rfl

@[grind =]
theorem logCoshPenalty_apply (x : EuclideanSpace ℝ I) :
    logCoshPenalty x = ∑ i : I, logCosh (x.ofLp i) :=
  rfl

@[simp, grind =]
theorem logCoshPenalty_zero : logCoshPenalty (0 : EuclideanSpace ℝ I) = 0 := by
  simp [logCoshPenalty_def]

/-- `logCoshPenalty` is nonnegative everywhere on `EuclideanSpace ℝ I`. -/
theorem logCoshPenalty_nonneg (x : EuclideanSpace ℝ I) : 0 ≤ logCoshPenalty x :=
  Finset.sum_nonneg fun i _ ↦ logCosh_nonneg (x.ofLp i)

/-- `logCoshPenalty x` vanishes if and only if `x = 0`. -/
@[simp]
theorem logCoshPenalty_eq_zero_iff {x : EuclideanSpace ℝ I} :
    logCoshPenalty x = 0 ↔ x = 0 := by
  rw [logCoshPenalty_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ logCosh_nonneg (x.ofLp i))]
  simp [PiLp.ext_iff]

/-- `logCoshPenalty` is smooth (`C^∞`) on `EuclideanSpace ℝ I`. -/
theorem contDiff_logCoshPenalty : ContDiff ℝ ∞ (logCoshPenalty (I := I)) :=
  ContDiff.sum fun i _ ↦
    contDiff_logCosh.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : I ↦ ℝ) i).contDiff

/-- `logCoshPenalty` is twice continuously differentiable (`C^2`). -/
theorem contDiff_two_logCoshPenalty : ContDiff ℝ 2 (logCoshPenalty (I := I)) :=
  contDiff_logCoshPenalty.of_le (WithTop.coe_le_coe.mpr le_top)

/-- The gradient of `logCoshPenalty` at `x` is the coordinatewise `Real.tanh`
vector. -/
theorem hasGradientAt_logCoshPenalty (x : EuclideanSpace ℝ I) :
    HasGradientAt logCoshPenalty (WithLp.toLp 2 (fun i ↦ Real.tanh (x.ofLp i))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm (i : I) : HasFDerivAt (fun y : EuclideanSpace ℝ I ↦ logCosh (y.ofLp i))
      (Real.tanh (x.ofLp i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : I ↦ ℝ) i) x := by
    have hcomp := (hasDerivAt_logCosh (x.ofLp i)).comp_hasFDerivAt x
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i)
    exact hcomp
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ I ↦ ∑ i ∈ Finset.univ, logCosh (y.ofLp i))
      (∑ i ∈ Finset.univ, Real.tanh (x.ofLp i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : I ↦ ℝ) i) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  refine hsum.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, mul_comm]

/-- Explicit formula for `gradient logCoshPenalty x`. -/
theorem gradient_logCoshPenalty (x : EuclideanSpace ℝ I) :
    gradient logCoshPenalty x = WithLp.toLp 2 (fun i ↦ Real.tanh (x.ofLp i)) :=
  (hasGradientAt_logCoshPenalty x).gradient

@[simp, grind =]
theorem gradient_logCoshPenalty_apply (x : EuclideanSpace ℝ I) (i : I) :
    (gradient logCoshPenalty x).ofLp i = Real.tanh (x.ofLp i) := by
  rw [gradient_logCoshPenalty]

/-- `logCoshPenalty` is strictly convex on `EuclideanSpace ℝ I`. -/
theorem strictConvexOn_logCoshPenalty : StrictConvexOn ℝ univ (logCoshPenalty (I := I)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hex : ∃ i : I, x.ofLp i ≠ y.ofLp i := by
    by_contra h
    push Not at h
    exact hxy (PiLp.ext h)
  obtain ⟨i₀, hi₀⟩ := hex
  simp only [logCoshPenalty_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · intro i _
    exact strictConvexOn_logCosh.convexOn.2 trivial trivial ha.le hb.le hab
  · exact strictConvexOn_logCosh.2 trivial trivial hi₀ ha hb hab

/-- The gradient of `logCoshPenalty` is globally `1`-Lipschitz in the Euclidean
`L^2` norm. -/
theorem norm_gradient_logCoshPenalty_sub_le (x y : EuclideanSpace ℝ I) :
    ‖gradient logCoshPenalty x - gradient logCoshPenalty y‖ ≤ ‖x - y‖ := by
  rw [gradient_logCoshPenalty, gradient_logCoshPenalty]
  refine PiLp.norm_mono fun i ↦ ?_
  have hlip := lipschitzWith_one_deriv_logCosh.dist_le_mul (x.ofLp i) (y.ofLp i)
  simpa only [deriv_logCosh, NNReal.coe_one, one_mul, Real.dist_eq, Real.norm_eq_abs,
    PiLp.sub_apply] using hlip

/-- The Fréchet derivative of `logCoshPenalty` is globally uniformly bounded. -/
theorem exists_norm_fderiv_logCoshPenalty_le :
    ∃ M₁ ≥ 0, ∀ x : EuclideanSpace ℝ I, ‖fderiv ℝ logCoshPenalty x‖ ≤ M₁ := by
  refine ⟨Real.sqrt (Fintype.card I), Real.sqrt_nonneg _, fun x ↦ ?_⟩
  rw [← TauCeti.norm_gradient_eq_norm_fderiv, gradient_logCoshPenalty]
  have hle : ‖WithLp.toLp 2 (fun i : I ↦ Real.tanh (x.ofLp i))‖ ≤
      ‖WithLp.toLp 2 (fun _ : I ↦ (1 : ℝ))‖ :=
    PiLp.norm_mono fun i ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one]
      exact (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
  refine hle.trans_eq ?_
  rw [PiLp.norm_eq_of_L2]
  simp

/-- The second Fréchet derivative of `logCoshPenalty` is globally uniformly bounded
(with norm at most `1`). -/
theorem exists_norm_iteratedFDeriv_two_logCoshPenalty_le :
    ∃ M₂ ≥ 0, ∀ x : EuclideanSpace ℝ I, ‖iteratedFDeriv ℝ 2 logCoshPenalty x‖ ≤ M₂ := by
  have hlip : LipschitzWith 1 (fderiv ℝ (logCoshPenalty (I := I))) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      ← toDual_gradient (𝕜 := ℝ) (f := logCoshPenalty) (x := x),
      ← toDual_gradient (𝕜 := ℝ) (f := logCoshPenalty) (x := y),
      ← map_sub, LinearIsometryEquiv.norm_map]
    exact norm_gradient_logCoshPenalty_sub_le x y
  exact ⟨1, zero_le_one, fun x ↦ by
    simpa using norm_iteratedFDeriv_two_le_of_lipschitz_fderiv hlip x⟩

private lemma hasBoundedC2_logCoshPenalty : HasBoundedC2 (logCoshPenalty (I := I)) :=
  ⟨contDiff_two_logCoshPenalty, exists_norm_fderiv_logCoshPenalty_le,
    exists_norm_iteratedFDeriv_two_logCoshPenalty_le⟩

end VectorLogCoshPenalty

/-! ### 2. SiLU activation (`silu` and `siluMap`) -/

/-- The scalar sigmoid-weighted linear unit (SiLU) activation $\sigma(x) = x / (1 + e^{-x})$. -/
noncomputable def silu (x : ℝ) : ℝ :=
  x / (1 + Real.exp (-x))

theorem silu_def (x : ℝ) : silu x = x / (1 + Real.exp (-x)) :=
  rfl

@[grind =]
theorem silu_apply (x : ℝ) : silu x = x / (1 + Real.exp (-x)) :=
  rfl

@[simp, grind =]
theorem silu_zero : silu 0 = 0 := by
  simp [silu_def]

private lemma silu_eq_mul_sigmoid (x : ℝ) : silu x = x * Real.sigmoid x := by
  rw [silu_def, Real.sigmoid_def, div_eq_mul_inv]

/-- `silu` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_silu : ContDiff ℝ ∞ silu := by
  rw [funext silu_eq_mul_sigmoid]
  exact contDiff_id.mul (contDiff_sigmoid.of_le le_top)

/-- `silu` is twice continuously differentiable (`C^2`) on `ℝ`. -/
theorem contDiff_two_silu : ContDiff ℝ 2 silu :=
  contDiff_silu.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma hasDerivAt_silu_sigmoid (x : ℝ) :
    HasDerivAt silu (Real.sigmoid x + x * (Real.sigmoid x * (1 - Real.sigmoid x))) x := by
  have heq : silu = id * Real.sigmoid := funext fun y ↦ silu_eq_mul_sigmoid y
  rw [heq]
  exact ((hasDerivAt_id x).mul (Real.hasDerivAt_sigmoid x)).congr_deriv (by simp [id_eq])

private lemma hasDerivAt_deriv_silu_sigmoid (x : ℝ) :
    HasDerivAt (deriv silu)
      (2 * Real.sigmoid x * (1 - Real.sigmoid x) +
        x * Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)) x := by
  let g : ℝ → ℝ := fun y ↦ Real.sigmoid y * (1 - Real.sigmoid y)
  have hderiv : deriv silu = Real.sigmoid + id * g :=
    funext fun y ↦ (hasDerivAt_silu_sigmoid y).deriv
  rw [hderiv]
  have hs := Real.hasDerivAt_sigmoid x
  have h1ms :
      HasDerivAt ((fun _ : ℝ ↦ (1 : ℝ)) - Real.sigmoid)
        (-(Real.sigmoid x * (1 - Real.sigmoid x))) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub hs).congr_deriv (by ring)
  have hg : HasDerivAt g
      (Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)) x := by
    have hmul : HasDerivAt (Real.sigmoid * ((fun _ : ℝ ↦ (1 : ℝ)) - Real.sigmoid)) _ x :=
      hs.mul h1ms
    exact hmul.congr_deriv (by simp only [Pi.sub_apply]; ring)
  exact (hs.add ((hasDerivAt_id x).mul hg)).congr_deriv (by simp only [g, id_eq]; ring)

private lemma abs_mul_sigmoid_mul_one_sub_le_one (x : ℝ) :
    |x| * Real.sigmoid x * (1 - Real.sigmoid x) ≤ 1 := by
  have hs0 : 0 ≤ Real.sigmoid x := Real.sigmoid_nonneg x
  have hs1 : Real.sigmoid x ≤ 1 := Real.sigmoid_le_one x
  rcases le_total 0 x with hx | hx
  · have h1ms_eq : 1 - Real.sigmoid x = (1 + Real.exp x)⁻¹ := by
      rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]
    rw [abs_of_nonneg hx, h1ms_eq]
    have hexp : x ≤ 1 + Real.exp x := by linarith [Real.add_one_le_exp x]
    have hdiv : x * (1 + Real.exp x)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact hexp
    calc
      x * Real.sigmoid x * (1 + Real.exp x)⁻¹ = Real.sigmoid x * (x * (1 + Real.exp x)⁻¹) := by ring
      _ ≤ 1 * 1 := mul_le_mul hs1 hdiv (by positivity) zero_le_one
      _ = 1 := one_mul 1
  · rw [abs_of_nonpos hx]
    have h1ms_nonneg : 0 ≤ 1 - Real.sigmoid x := sub_nonneg.mpr hs1
    have h1ms_le : 1 - Real.sigmoid x ≤ 1 := by linarith
    have hexp : -x ≤ 1 + Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hdiv : (-x) * Real.sigmoid x ≤ 1 := by
      rw [Real.sigmoid_def, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact hexp
    calc
      -x * Real.sigmoid x * (1 - Real.sigmoid x) ≤ 1 * 1 :=
        mul_le_mul hdiv h1ms_le h1ms_nonneg zero_le_one
      _ = 1 := one_mul 1

/-- The first derivative of `silu` is globally bounded in absolute value by `2`. -/
theorem abs_deriv_silu_le_two (x : ℝ) : |deriv silu x| ≤ 2 := by
  rw [(hasDerivAt_silu_sigmoid x).deriv]
  have hs0 : 0 ≤ Real.sigmoid x := Real.sigmoid_nonneg x
  have hs1 : Real.sigmoid x ≤ 1 := Real.sigmoid_le_one x
  have h1ms : 0 ≤ 1 - Real.sigmoid x := sub_nonneg.mpr hs1
  have hterm := abs_mul_sigmoid_mul_one_sub_le_one x
  calc
    |Real.sigmoid x + x * (Real.sigmoid x * (1 - Real.sigmoid x))|
        ≤ |Real.sigmoid x| + |x * (Real.sigmoid x * (1 - Real.sigmoid x))| := abs_add_le _ _
    _ = Real.sigmoid x + |x| * Real.sigmoid x * (1 - Real.sigmoid x) := by
        rw [abs_of_nonneg hs0, abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg h1ms, mul_assoc]
    _ ≤ 1 + 1 := add_le_add hs1 hterm
    _ = 2 := by norm_num

/-- The second derivative of `silu` is globally bounded in absolute value by `2`. -/
theorem abs_deriv_deriv_silu_le_two (x : ℝ) : |deriv (deriv silu) x| ≤ 2 := by
  rw [(hasDerivAt_deriv_silu_sigmoid x).deriv]
  have hs0 : 0 ≤ Real.sigmoid x := Real.sigmoid_nonneg x
  have hs1 : Real.sigmoid x ≤ 1 := Real.sigmoid_le_one x
  have h1ms : 0 ≤ 1 - Real.sigmoid x := sub_nonneg.mpr hs1
  have hquad : 2 * Real.sigmoid x * (1 - Real.sigmoid x) ≤ 1 / 2 := by
    nlinarith [sq_nonneg (2 * Real.sigmoid x - 1)]
  have h2s : |1 - 2 * Real.sigmoid x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm := abs_mul_sigmoid_mul_one_sub_le_one x
  have hprod : |x * Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg h1ms]
    calc
      |x| * Real.sigmoid x * (1 - Real.sigmoid x) * |1 - 2 * Real.sigmoid x|
          ≤ 1 * 1 := mul_le_mul hterm h2s (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc
    |2 * Real.sigmoid x * (1 - Real.sigmoid x) +
        x * Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)|
        ≤ |2 * Real.sigmoid x * (1 - Real.sigmoid x)| +
            |x * Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)| :=
          abs_add_le _ _
    _ = 2 * Real.sigmoid x * (1 - Real.sigmoid x) +
          |x * Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)| := by
        rw [abs_of_nonneg (by positivity)]
    _ ≤ 1 / 2 + 1 := add_le_add hquad hprod
    _ ≤ 2 := by norm_num

private lemma lipschitzWith_two_silu : LipschitzWith 2 silu := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_silu_sigmoid x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact abs_deriv_silu_le_two x

private lemma lipschitzWith_two_deriv_silu : LipschitzWith 2 (deriv silu) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_deriv_silu_sigmoid x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact abs_deriv_deriv_silu_le_two x

section ComponentwiseSilu

/-- Componentwise SiLU activation lifted to `EuclideanSpace ℝ I`. -/
noncomputable def siluMap {I : Type*} (x : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ silu (x.ofLp i))

theorem siluMap_def {I : Type*} (x : EuclideanSpace ℝ I) :
    siluMap x = WithLp.toLp 2 (fun i ↦ silu (x.ofLp i)) :=
  rfl

@[simp, grind =]
theorem siluMap_apply {I : Type*} (x : EuclideanSpace ℝ I) (i : I) :
    (siluMap x).ofLp i = silu (x.ofLp i) :=
  rfl

@[simp]
theorem siluMap_zero {I : Type*} : siluMap (0 : EuclideanSpace ℝ I) = 0 := by
  ext i
  simp

private lemma hasFDerivAt_siluMap_diag {I : Type*} [Finite I] (x : EuclideanSpace ℝ I) :
    have := Fintype.ofFinite I
    HasFDerivAt (siluMap (I := I))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : I ↦
          deriv silu (x.ofLp i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : I ↦ ℝ) i)) x := by
  have := Fintype.ofFinite I
  rw [← hasFDerivWithinAt_univ]
  refine (hasFDerivWithinAt_piLp (𝕜 := ℝ) (ι := I) (E := fun _ ↦ ℝ)
    (H := EuclideanSpace ℝ I) 2).mpr fun i ↦ ?_
  rw [hasFDerivWithinAt_univ]
  have hd : HasDerivAt silu (deriv silu (x.ofLp i)) (x.ofLp i) :=
    (hasDerivAt_silu_sigmoid (x.ofLp i)).differentiableAt.hasDerivAt
  have hcomp := hd.comp_hasFDerivAt x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i)
  refine hcomp.congr_fderiv ?_
  ext v
  simp

variable {I : Type*} [Fintype I]

/-- `siluMap` is smooth (`C^∞`) on `EuclideanSpace ℝ I`. -/
theorem contDiff_siluMap : ContDiff ℝ ∞ (siluMap (I := I)) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm.contDiff.comp ?_
  exact contDiff_pi.mpr fun i ↦
    contDiff_silu.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : I ↦ ℝ) i).contDiff

/-- `siluMap` is twice continuously differentiable (`C^2`). -/
theorem contDiff_two_siluMap : ContDiff ℝ 2 (siluMap (I := I)) :=
  contDiff_siluMap.of_le (WithTop.coe_le_coe.mpr le_top)

/-- The Fréchet derivative of `siluMap` is globally uniformly bounded on
`EuclideanSpace ℝ I` (with operator norm at most `2`). -/
theorem exists_norm_fderiv_siluMap_le :
    ∃ M₁ ≥ 0, ∀ x : EuclideanSpace ℝ I, ‖fderiv ℝ (siluMap (I := I)) x‖ ≤ M₁ := by
  have hlip : LipschitzWith 2 (siluMap (I := I)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    have hsub : siluMap x - siluMap y =
        WithLp.toLp 2 (fun i : I ↦ silu (x.ofLp i) - silu (y.ofLp i)) := rfl
    rw [hsub]
    have hpt : ∀ i : I, ‖silu (x.ofLp i) - silu (y.ofLp i)‖ ≤
        ‖((2 : ℝ) • (x - y)).ofLp i‖ := fun i ↦ by
      have hd := lipschitzWith_two_silu.dist_le_mul (x.ofLp i) (y.ofLp i)
      simpa only [NNReal.coe_ofNat, Real.dist_eq, Real.norm_eq_abs, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, abs_mul, Nat.abs_ofNat] using hd
    exact (PiLp.norm_mono (y := (2 : ℝ) • (x - y)) hpt).trans_eq
      (by rw [norm_smul, Real.norm_ofNat])
  exact ⟨2, by norm_num, fun x ↦ by simpa using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)⟩

/-- The second Fréchet derivative of `siluMap` is globally uniformly bounded on
`EuclideanSpace ℝ I` (with operator norm at most `2`). -/
theorem exists_norm_iteratedFDeriv_two_siluMap_le :
    ∃ M₂ ≥ 0, ∀ x : EuclideanSpace ℝ I, ‖iteratedFDeriv ℝ 2 (siluMap (I := I)) x‖ ≤ M₂ := by
  have hlip : LipschitzWith 2 (fderiv ℝ (siluMap (I := I))) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have happ (z : EuclideanSpace ℝ I) :
        fderiv ℝ (siluMap (I := I)) z v =
          WithLp.toLp 2 (fun i : I ↦ deriv silu (z.ofLp i) * v.ofLp i) := by
      rw [(hasFDerivAt_siluMap_diag z).fderiv]
      ext i
      simp
    have hsub : (fderiv ℝ (siluMap (I := I)) x - fderiv ℝ (siluMap (I := I)) y) v =
        WithLp.toLp 2 (fun i : I ↦
          (deriv silu (x.ofLp i) - deriv silu (y.ofLp i)) * v.ofLp i) := by
      ext i
      simp [happ x, happ y, sub_mul]
    rw [hsub]
    have hpt : ∀ i : I,
        ‖(deriv silu (x.ofLp i) - deriv silu (y.ofLp i)) * v.ofLp i‖ ≤
          ‖((2 * ‖x - y‖) • v).ofLp i‖ := fun i ↦ by
      have hd := lipschitzWith_two_deriv_silu.dist_le_mul (x.ofLp i) (y.ofLp i)
      rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq] at hd
      have hcoord : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
      rw [Real.norm_eq_abs, abs_mul, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖x - y‖)]
      exact mul_le_mul (hd.trans (by linarith)) le_rfl (abs_nonneg _) (by positivity)
    exact (PiLp.norm_mono (y := (2 * ‖x - y‖) • v) hpt).trans_eq
      (by rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖x - y‖)])
  exact ⟨2, by norm_num, fun x ↦ by
    simpa using norm_iteratedFDeriv_two_le_of_lipschitz_fderiv hlip x⟩

private lemma hasBoundedC2_siluMap : HasBoundedC2 (siluMap (I := I)) :=
  ⟨contDiff_two_siluMap, exists_norm_fderiv_siluMap_le, exists_norm_iteratedFDeriv_two_siluMap_le⟩

end ComponentwiseSilu

/-! ### 3. 2D multi-channel `3 × 3` convolution and `(m + 2)`-layer bias-free CNN regularizer -/

/-- Multi-channel 2D spatial feature map of height `H`, width `W`, and `C` channels, equipped
with the Euclidean `L^2` inner product structure. -/
abbrev FeatureMap (H W C : ℕ) : Type :=
  EuclideanSpace ℝ (Fin H × Fin W × Fin C)

/-- Multi-channel `3 × 3` 2D convolution kernel tensor with `C_out` output channels and `C_in`
input channels, equipped with the Euclidean `L^2` inner product structure. -/
abbrev ConvKernel3x3 (C_out C_in : ℕ) : Type :=
  EuclideanSpace ℝ (Fin C_out × Fin C_in × Fin 3 × Fin 3)

/-- Zero-padded discrete 2D `3 × 3` multi-channel convolution centered at `(1, 1)` (spatial
offsets `(dr.val : ℤ) - 1` and `(dc.val : ℤ) - 1`). -/
noncomputable def conv2d3x3 {H W C_out C_in : ℕ} (w : ConvKernel3x3 C_out C_in)
    (x : FeatureMap H W C_in) : FeatureMap H W C_out :=
  WithLp.toLp 2 fun idx ↦
    ∑ c_in : Fin C_in, ∑ dr : Fin 3, ∑ dc : Fin 3,
      w.ofLp (idx.2.2, c_in, dr, dc) *
        if h : (0 ≤ (idx.1.val : ℤ) + (dr.val : ℤ) - 1 ∧
            (idx.1.val : ℤ) + (dr.val : ℤ) - 1 < H) ∧
            (0 ≤ (idx.2.1.val : ℤ) + (dc.val : ℤ) - 1 ∧
            (idx.2.1.val : ℤ) + (dc.val : ℤ) - 1 < W) then
          x.ofLp (⟨((idx.1.val : ℤ) + (dr.val : ℤ) - 1).toNat, (Int.toNat_lt h.1.1).mpr h.1.2⟩,
            ⟨((idx.2.1.val : ℤ) + (dc.val : ℤ) - 1).toNat, (Int.toNat_lt h.2.1).mpr h.2.2⟩, c_in)
        else 0

theorem conv2d3x3_def {H W C_out C_in : ℕ} (w : ConvKernel3x3 C_out C_in)
    (x : FeatureMap H W C_in) :
    conv2d3x3 w x = WithLp.toLp 2 fun idx ↦
      ∑ c_in : Fin C_in, ∑ dr : Fin 3, ∑ dc : Fin 3,
        w.ofLp (idx.2.2, c_in, dr, dc) *
          if h : (0 ≤ (idx.1.val : ℤ) + (dr.val : ℤ) - 1 ∧
              (idx.1.val : ℤ) + (dr.val : ℤ) - 1 < H) ∧
              (0 ≤ (idx.2.1.val : ℤ) + (dc.val : ℤ) - 1 ∧
              (idx.2.1.val : ℤ) + (dc.val : ℤ) - 1 < W) then
            x.ofLp (⟨((idx.1.val : ℤ) + (dr.val : ℤ) - 1).toNat, (Int.toNat_lt h.1.1).mpr h.1.2⟩,
              ⟨((idx.2.1.val : ℤ) + (dc.val : ℤ) - 1).toNat, (Int.toNat_lt h.2.1).mpr h.2.2⟩,
              c_in)
          else 0 :=
  rfl

@[simp, grind =]
theorem conv2d3x3_apply {H W C_out C_in : ℕ} (w : ConvKernel3x3 C_out C_in)
    (x : FeatureMap H W C_in) (idx : Fin H × Fin W × Fin C_out) :
    (conv2d3x3 w x).ofLp idx =
      ∑ c_in : Fin C_in, ∑ dr : Fin 3, ∑ dc : Fin 3,
        w.ofLp (idx.2.2, c_in, dr, dc) *
          if h : (0 ≤ (idx.1.val : ℤ) + (dr.val : ℤ) - 1 ∧
              (idx.1.val : ℤ) + (dr.val : ℤ) - 1 < H) ∧
              (0 ≤ (idx.2.1.val : ℤ) + (dc.val : ℤ) - 1 ∧
              (idx.2.1.val : ℤ) + (dc.val : ℤ) - 1 < W) then
            x.ofLp (⟨((idx.1.val : ℤ) + (dr.val : ℤ) - 1).toNat, (Int.toNat_lt h.1.1).mpr h.1.2⟩,
              ⟨((idx.2.1.val : ℤ) + (dc.val : ℤ) - 1).toNat, (Int.toNat_lt h.2.1).mpr h.2.2⟩,
              c_in)
          else 0 :=
  rfl

@[simp]
theorem conv2d3x3_zero_right {H W C_out C_in : ℕ} (w : ConvKernel3x3 C_out C_in) :
    conv2d3x3 w (0 : FeatureMap H W C_in) = 0 := by
  ext idx
  simp

@[simp]
theorem conv2d3x3_zero_left {H W C_out C_in : ℕ} (x : FeatureMap H W C_in) :
    conv2d3x3 (0 : ConvKernel3x3 C_out C_in) x = 0 := by
  ext idx
  simp

/-- `conv2d3x3` is additive in its feature-map input `x`. -/
theorem conv2d3x3_add_right {H W C_out C_in : ℕ} (w : ConvKernel3x3 C_out C_in)
    (x y : FeatureMap H W C_in) :
    conv2d3x3 w (x + y) = conv2d3x3 w x + conv2d3x3 w y := by
  ext idx
  simp only [PiLp.add_apply, conv2d3x3_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c_in _ ↦ Finset.sum_congr rfl fun dr _ ↦
    Finset.sum_congr rfl fun dc _ ↦ ?_
  split_ifs <;> simp [mul_add]

/-- `conv2d3x3` is homogeneous in its feature-map input `x`. -/
theorem conv2d3x3_smul_right {H W C_out C_in : ℕ} (w : ConvKernel3x3 C_out C_in)
    (c : ℝ) (x : FeatureMap H W C_in) :
    conv2d3x3 w (c • x) = c • conv2d3x3 w x := by
  ext idx
  simp only [PiLp.smul_apply, smul_eq_mul, conv2d3x3_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c_in _ ↦ Finset.sum_congr rfl fun dr _ ↦
    Finset.sum_congr rfl fun dc _ ↦ ?_
  split_ifs <;> ring

/-- `conv2d3x3` is additive in its kernel `w`. -/
theorem conv2d3x3_add_left {H W C_out C_in : ℕ} (w₁ w₂ : ConvKernel3x3 C_out C_in)
    (x : FeatureMap H W C_in) :
    conv2d3x3 (w₁ + w₂) x = conv2d3x3 w₁ x + conv2d3x3 w₂ x := by
  ext idx
  simp only [PiLp.add_apply, conv2d3x3_apply, ← Finset.sum_add_distrib, add_mul]

/-- `conv2d3x3` is homogeneous in its kernel `w`. -/
theorem conv2d3x3_smul_left {H W C_out C_in : ℕ} (c : ℝ) (w : ConvKernel3x3 C_out C_in)
    (x : FeatureMap H W C_in) :
    conv2d3x3 (c • w) x = c • conv2d3x3 w x := by
  ext idx
  simp only [PiLp.smul_apply, smul_eq_mul, conv2d3x3_apply, Finset.mul_sum, mul_assoc]

/-- `conv2d3x3 w` bundled as a continuous linear map in the feature map `x`. -/
noncomputable def conv2d3x3LinearRight {H W C_out C_in : ℕ} (w : ConvKernel3x3 C_out C_in) :
    FeatureMap H W C_in →L[ℝ] FeatureMap H W C_out :=
  LinearMap.toContinuousLinearMap
    { toFun := conv2d3x3 w
      map_add' := conv2d3x3_add_right w
      map_smul' := conv2d3x3_smul_right w }

theorem conv2d3x3LinearRight_def {H W C_out C_in : ℕ} (w : ConvKernel3x3 C_out C_in) :
    conv2d3x3LinearRight (H := H) (W := W) w =
      LinearMap.toContinuousLinearMap
        { toFun := conv2d3x3 w
          map_add' := conv2d3x3_add_right w
          map_smul' := conv2d3x3_smul_right w } :=
  rfl

@[simp, grind =]
theorem conv2d3x3LinearRight_apply {H W C_out C_in : ℕ} (w : ConvKernel3x3 C_out C_in)
    (x : FeatureMap H W C_in) :
    conv2d3x3LinearRight w x = conv2d3x3 w x :=
  rfl

/-- `w ↦ OptimalControl.conv2d3x3 w x` bundled as a continuous linear map in the kernel `w`. -/
noncomputable def conv2d3x3LinearLeft {H W C_out C_in : ℕ} (x : FeatureMap H W C_in) :
    ConvKernel3x3 C_out C_in →L[ℝ] FeatureMap H W C_out :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ conv2d3x3 w x
      map_add' := fun w₁ w₂ ↦ conv2d3x3_add_left w₁ w₂ x
      map_smul' := fun c w ↦ conv2d3x3_smul_left c w x }

theorem conv2d3x3LinearLeft_def {H W C_out C_in : ℕ} (x : FeatureMap H W C_in) :
    conv2d3x3LinearLeft (C_out := C_out) x =
      LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ conv2d3x3 w x
          map_add' := fun w₁ w₂ ↦ conv2d3x3_add_left w₁ w₂ x
          map_smul' := fun c w ↦ conv2d3x3_smul_left c w x } :=
  rfl

@[simp, grind =]
theorem conv2d3x3LinearLeft_apply {H W C_out C_in : ℕ} (x : FeatureMap H W C_in)
    (w : ConvKernel3x3 C_out C_in) :
    conv2d3x3LinearLeft x w = conv2d3x3 w x :=
  rfl

/-- `conv2d3x3` is jointly smooth (`C^∞`) in `(w, x)`. -/
theorem contDiff_conv2d3x3 {H W C_out C_in : ℕ} :
    ContDiff ℝ ∞ (fun p : ConvKernel3x3 C_out C_in × FeatureMap H W C_in ↦ conv2d3x3 p.1 p.2) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin H × Fin W × Fin C_out ↦ ℝ)).symm.contDiff.comp ?_
  refine contDiff_pi.mpr fun idx ↦
    ContDiff.sum fun c_in _ ↦ ContDiff.sum fun dr _ ↦ ContDiff.sum fun dc _ ↦ ?_
  have hw : ContDiff ℝ ∞ (fun p : ConvKernel3x3 C_out C_in × FeatureMap H W C_in ↦
      p.1.ofLp (idx.2.2, c_in, dr, dc)) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin C_out × Fin C_in × Fin 3 × Fin 3 ↦ ℝ)
      (idx.2.2, c_in, dr, dc)).contDiff.comp contDiff_fst
  refine hw.mul ?_
  split_ifs with h
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin H × Fin W × Fin C_in ↦ ℝ)
      (⟨((idx.1.val : ℤ) + (dr.val : ℤ) - 1).toNat, (Int.toNat_lt h.1.1).mpr h.1.2⟩,
        ⟨((idx.2.1.val : ℤ) + (dc.val : ℤ) - 1).toNat, (Int.toNat_lt h.2.1).mpr h.2.2⟩,
        c_in)).contDiff.comp contDiff_snd
  · exact contDiff_const

private lemma hasBoundedC2_conv2d3x3 {H W C_out C_in : ℕ} (w : ConvKernel3x3 C_out C_in) :
    HasBoundedC2 (conv2d3x3 (H := H) (W := W) w) :=
  hasBoundedC2_continuousLinearMap (conv2d3x3LinearRight w)

/-- Finite index set partitioning the parameters of a bias-free `(m + 2)`-layer `3 × 3`
convolutional network into the `1 → d` input kernel, the `m` hidden `d → d` kernels, and the
`d → 1` output kernel. -/
abbrev CnnWeightIndex (d m : ℕ) : Type :=
  (Fin d × Fin 1 × Fin 3 × Fin 3) ⊕
    ((Fin m × Fin d × Fin d × Fin 3 × Fin 3) ⊕ (Fin 1 × Fin d × Fin 3 × Fin 3))

/-- Euclidean Hilbert parameter space for a bias-free `(m + 2)`-layer `3 × 3` convolutional
network with channel width `d` (`1 → d` input layer, `m` hidden `d → d` layers, and `d → 1`
output layer). -/
abbrev CnnWeights (d m : ℕ) : Type :=
  EuclideanSpace ℝ (CnnWeightIndex d m)

/-- First-layer (`1 → d`) `3 × 3` convolution kernel extracted from `θ : CnnWeights d m`. -/
noncomputable def cnnFirstKernel {d m : ℕ} (θ : CnnWeights d m) : ConvKernel3x3 d 1 :=
  WithLp.toLp 2 fun idx ↦ θ.ofLp (Sum.inl idx)

theorem cnnFirstKernel_def {d m : ℕ} (θ : CnnWeights d m) :
    cnnFirstKernel θ = WithLp.toLp 2 fun idx ↦ θ.ofLp (Sum.inl idx) :=
  rfl

@[simp, grind =]
theorem cnnFirstKernel_apply {d m : ℕ} (θ : CnnWeights d m)
    (idx : Fin d × Fin 1 × Fin 3 × Fin 3) :
    (cnnFirstKernel θ).ofLp idx = θ.ofLp (Sum.inl idx) :=
  rfl

/-- `k`-th hidden-layer (`d → d`) `3 × 3` convolution kernel extracted from `θ : CnnWeights d m`. -/
noncomputable def cnnHiddenKernel {d m : ℕ} (θ : CnnWeights d m) (k : Fin m) :
    ConvKernel3x3 d d :=
  WithLp.toLp 2 fun idx ↦
    θ.ofLp (Sum.inr (Sum.inl (k, idx.1, idx.2.1, idx.2.2.1, idx.2.2.2)))

theorem cnnHiddenKernel_def {d m : ℕ} (θ : CnnWeights d m) (k : Fin m) :
    cnnHiddenKernel θ k = WithLp.toLp 2 fun idx ↦
      θ.ofLp (Sum.inr (Sum.inl (k, idx.1, idx.2.1, idx.2.2.1, idx.2.2.2))) :=
  rfl

@[simp, grind =]
theorem cnnHiddenKernel_apply {d m : ℕ} (θ : CnnWeights d m) (k : Fin m)
    (idx : Fin d × Fin d × Fin 3 × Fin 3) :
    (cnnHiddenKernel θ k).ofLp idx =
      θ.ofLp (Sum.inr (Sum.inl (k, idx.1, idx.2.1, idx.2.2.1, idx.2.2.2))) :=
  rfl

/-- Last-layer (`d → 1`) `3 × 3` convolution kernel extracted from `θ : CnnWeights d m`. -/
noncomputable def cnnLastKernel {d m : ℕ} (θ : CnnWeights d m) : ConvKernel3x3 1 d :=
  WithLp.toLp 2 fun idx ↦ θ.ofLp (Sum.inr (Sum.inr idx))

theorem cnnLastKernel_def {d m : ℕ} (θ : CnnWeights d m) :
    cnnLastKernel θ = WithLp.toLp 2 fun idx ↦ θ.ofLp (Sum.inr (Sum.inr idx)) :=
  rfl

@[simp, grind =]
theorem cnnLastKernel_apply {d m : ℕ} (θ : CnnWeights d m)
    (idx : Fin 1 × Fin d × Fin 3 × Fin 3) :
    (cnnLastKernel θ).ofLp idx = θ.ofLp (Sum.inr (Sum.inr idx)) :=
  rfl

private lemma contDiff_cnnFirstKernel {d m : ℕ} :
    ContDiff ℝ ∞ (cnnFirstKernel (d := d) (m := m)) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin d × Fin 1 × Fin 3 × Fin 3 ↦ ℝ)).symm.contDiff.comp ?_
  exact contDiff_pi.mpr fun idx ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : CnnWeightIndex d m ↦ ℝ) (Sum.inl idx)).contDiff

private lemma contDiff_cnnHiddenKernel {d m : ℕ} (k : Fin m) :
    ContDiff ℝ ∞ (fun θ : CnnWeights d m ↦ cnnHiddenKernel θ k) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin d × Fin d × Fin 3 × Fin 3 ↦ ℝ)).symm.contDiff.comp ?_
  exact contDiff_pi.mpr fun idx ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : CnnWeightIndex d m ↦ ℝ)
      (Sum.inr (Sum.inl (k, idx.1, idx.2.1, idx.2.2.1, idx.2.2.2)))).contDiff

private lemma contDiff_cnnLastKernel {d m : ℕ} :
    ContDiff ℝ ∞ (cnnLastKernel (d := d) (m := m)) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 1 × Fin d × Fin 3 × Fin 3 ↦ ℝ)).symm.contDiff.comp ?_
  exact contDiff_pi.mpr fun idx ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : CnnWeightIndex d m ↦ ℝ) (Sum.inr (Sum.inr idx))).contDiff

/-- Sequential composition of `m` hidden `d → d` bias-free `3 × 3` convolutional layers, each
followed by componentwise `siluMap`. -/
noncomputable def cnnHiddenStack {H W d : ℕ} :
    ∀ (m : ℕ), (Fin m → ConvKernel3x3 d d) → FeatureMap H W d → FeatureMap H W d
  | 0, _, z => z
  | m + 1, ws, z =>
      siluMap (conv2d3x3 (ws (Fin.last m)) (cnnHiddenStack m (fun i ↦ ws i.castSucc) z))

theorem cnnHiddenStack_def {H W d m : ℕ} (ws : Fin m → ConvKernel3x3 d d) (z : FeatureMap H W d) :
    cnnHiddenStack m ws z =
      match m, ws with
      | 0, _ => z
      | m + 1, ws =>
          siluMap (conv2d3x3 (ws (Fin.last m)) (cnnHiddenStack m (fun i ↦ ws i.castSucc) z)) := by
  cases m <;> rfl

@[simp, grind =]
theorem cnnHiddenStack_apply_zero {H W d : ℕ} (ws : Fin 0 → ConvKernel3x3 d d)
    (z : FeatureMap H W d) :
    cnnHiddenStack 0 ws z = z :=
  rfl

@[simp, grind =]
theorem cnnHiddenStack_apply_succ {H W d m : ℕ} (ws : Fin (m + 1) → ConvKernel3x3 d d)
    (z : FeatureMap H W d) :
    cnnHiddenStack (m + 1) ws z =
      siluMap (conv2d3x3 (ws (Fin.last m)) (cnnHiddenStack m (fun i ↦ ws i.castSucc) z)) :=
  rfl

@[simp]
theorem cnnHiddenStack_zero_right {H W d m : ℕ} (ws : Fin m → ConvKernel3x3 d d) :
    cnnHiddenStack m ws (0 : FeatureMap H W d) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ih]

private lemma contDiff_cnnHiddenStack_param {H W d m : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ws : P → Fin m → ConvKernel3x3 d d} {g : P → FeatureMap H W d}
    (hws : ∀ k : Fin m, ContDiff ℝ ∞ (fun p ↦ ws p k)) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : P ↦ cnnHiddenStack m (ws p) (g p)) := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    have hprev : ContDiff ℝ ∞ (fun p : P ↦
        cnnHiddenStack m (fun i ↦ ws p i.castSucc) (g p)) :=
      ih (fun i ↦ hws i.castSucc)
    have hlast : ContDiff ℝ ∞ (fun p : P ↦ ws p (Fin.last m)) := hws (Fin.last m)
    have hconv := (contDiff_conv2d3x3 (H := H) (W := W) (C_out := d) (C_in := d)).comp₂ hlast hprev
    have hres := (contDiff_siluMap (I := Fin H × Fin W × Fin d)).comp hconv
    exact hres

private lemma hasBoundedC2_cnnHiddenStack {H W d m : ℕ} (ws : Fin m → ConvKernel3x3 d d) :
    HasBoundedC2 (cnnHiddenStack (H := H) (W := W) m ws) := by
  induction m with
  | zero =>
    exact hasBoundedC2_continuousLinearMap (ContinuousLinearMap.id ℝ (FeatureMap H W d))
  | succ m ih =>
    change HasBoundedC2 (fun z : FeatureMap H W d ↦
      siluMap (conv2d3x3 (ws (Fin.last m)) (cnnHiddenStack m (fun i ↦ ws i.castSucc) z)))
    exact hasBoundedC2_comp hasBoundedC2_siluMap
      (hasBoundedC2_comp (hasBoundedC2_conv2d3x3 (ws (Fin.last m)))
        (ih (fun i ↦ ws i.castSucc)))

/-- The `(m + 2)`-layer bias-free CNN feature extractor
$\mathcal{G}(\mathbf{x}; \theta) = \mathbf{w}_{m+2} * \sigma(\cdots \sigma(\mathbf{w}_1 *
\mathbf{x}))$ mapping single-channel $H \times W$ images to single-channel $H \times W$ feature
maps. -/
noncomputable def cnnFeatureMap {H W d m : ℕ} (x : FeatureMap H W 1) (θ : CnnWeights d m) :
    FeatureMap H W 1 :=
  conv2d3x3 (cnnLastKernel θ)
    (cnnHiddenStack m (cnnHiddenKernel θ) (siluMap (conv2d3x3 (cnnFirstKernel θ) x)))

theorem cnnFeatureMap_def {H W d m : ℕ} (x : FeatureMap H W 1) (θ : CnnWeights d m) :
    cnnFeatureMap x θ =
      conv2d3x3 (cnnLastKernel θ)
        (cnnHiddenStack m (cnnHiddenKernel θ) (siluMap (conv2d3x3 (cnnFirstKernel θ) x))) :=
  rfl

@[simp, grind =]
theorem cnnFeatureMap_apply {H W d m : ℕ} (x : FeatureMap H W 1) (θ : CnnWeights d m)
    (idx : Fin H × Fin W × Fin 1) :
    (cnnFeatureMap x θ).ofLp idx =
      (conv2d3x3 (cnnLastKernel θ)
        (cnnHiddenStack m (cnnHiddenKernel θ)
          (siluMap (conv2d3x3 (cnnFirstKernel θ) x)))).ofLp idx :=
  rfl

@[simp]
theorem cnnFeatureMap_zero_left {H W d m : ℕ} (θ : CnnWeights d m) :
    cnnFeatureMap (0 : FeatureMap H W 1) θ = 0 := by
  rw [cnnFeatureMap_def, conv2d3x3_zero_right, siluMap_zero, cnnHiddenStack_zero_right,
    conv2d3x3_zero_right]

/-- The deep learnable regularizer $\mathcal{R}(\mathbf{x}; \theta) =
\psi(\mathcal{G}(\mathbf{x}; \theta))$ on `FeatureMap H W 1`. -/
noncomputable def cnnRegularizer {H W d m : ℕ} (x : FeatureMap H W 1) (θ : CnnWeights d m) : ℝ :=
  logCoshPenalty (cnnFeatureMap x θ)

theorem cnnRegularizer_def {H W d m : ℕ} (x : FeatureMap H W 1) (θ : CnnWeights d m) :
    cnnRegularizer x θ = logCoshPenalty (cnnFeatureMap x θ) :=
  rfl

@[grind =]
theorem cnnRegularizer_apply {H W d m : ℕ} (x : FeatureMap H W 1) (θ : CnnWeights d m) :
    cnnRegularizer x θ = logCoshPenalty (cnnFeatureMap x θ) :=
  rfl

/-- `cnnRegularizer` is nonnegative everywhere. -/
theorem cnnRegularizer_nonneg {H W d m : ℕ} (x : FeatureMap H W 1) (θ : CnnWeights d m) :
    0 ≤ cnnRegularizer x θ :=
  logCoshPenalty_nonneg (cnnFeatureMap x θ)

/-- At the zero image `x = 0`, `cnnRegularizer 0 θ = 0` for all weights `θ`. -/
@[simp, grind =]
theorem cnnRegularizer_zero_left {H W d m : ℕ} (θ : CnnWeights d m) :
    cnnRegularizer (0 : FeatureMap H W 1) θ = 0 := by
  rw [cnnRegularizer_def, cnnFeatureMap_zero_left, logCoshPenalty_zero]

/-- `cnnFeatureMap` is jointly smooth (`C^∞`) in `(x, θ)`. -/
theorem contDiff_cnnFeatureMap {H W d m : ℕ} :
    ContDiff ℝ ∞ (fun p : FeatureMap H W 1 × CnnWeights d m ↦ cnnFeatureMap p.1 p.2) := by
  have hk₁ : ContDiff ℝ ∞ (fun p : FeatureMap H W 1 × CnnWeights d m ↦ cnnFirstKernel p.2) :=
    contDiff_cnnFirstKernel.comp contDiff_snd
  have hx : ContDiff ℝ ∞ (fun p : FeatureMap H W 1 × CnnWeights d m ↦ p.1) := contDiff_fst
  have hconv₁ := (contDiff_conv2d3x3 (H := H) (W := W) (C_out := d) (C_in := 1)).comp₂ hk₁ hx
  have h1 := (contDiff_siluMap (I := Fin H × Fin W × Fin d)).comp hconv₁
  have hmid : ContDiff ℝ ∞ (fun p : FeatureMap H W 1 × CnnWeights d m ↦
      cnnHiddenStack m (cnnHiddenKernel p.2)
        (siluMap (conv2d3x3 (cnnFirstKernel p.2) p.1))) :=
    contDiff_cnnHiddenStack_param
      (fun k ↦ (contDiff_cnnHiddenKernel k).comp contDiff_snd) h1
  have hkl : ContDiff ℝ ∞ (fun p : FeatureMap H W 1 × CnnWeights d m ↦ cnnLastKernel p.2) :=
    contDiff_cnnLastKernel.comp contDiff_snd
  have hout := (contDiff_conv2d3x3 (H := H) (W := W) (C_out := 1) (C_in := d)).comp₂ hkl hmid
  exact hout

/-- `cnnFeatureMap` is jointly `C^2` in `(x, θ)`. -/
theorem contDiff_two_cnnFeatureMap {H W d m : ℕ} :
    ContDiff ℝ 2 (fun p : FeatureMap H W 1 × CnnWeights d m ↦ cnnFeatureMap p.1 p.2) :=
  contDiff_cnnFeatureMap.of_le (WithTop.coe_le_coe.mpr le_top)

/-- `cnnRegularizer` is jointly smooth (`C^∞`) in `(x, θ)`. -/
theorem contDiff_cnnRegularizer {H W d m : ℕ} :
    ContDiff ℝ ∞ (fun p : FeatureMap H W 1 × CnnWeights d m ↦ cnnRegularizer p.1 p.2) :=
  contDiff_logCoshPenalty.comp contDiff_cnnFeatureMap

/-- `cnnRegularizer` is jointly `C^2` in `(x, θ)`. -/
theorem contDiff_two_cnnRegularizer {H W d m : ℕ} :
    ContDiff ℝ 2 (fun p : FeatureMap H W 1 × CnnWeights d m ↦ cnnRegularizer p.1 p.2) :=
  contDiff_cnnRegularizer.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma hasBoundedC2_cnnFeatureMap_left {H W d m : ℕ} (θ : CnnWeights d m) :
    HasBoundedC2 (fun y : FeatureMap H W 1 ↦ cnnFeatureMap y θ) :=
  hasBoundedC2_comp (hasBoundedC2_conv2d3x3 (cnnLastKernel θ))
    (hasBoundedC2_comp (hasBoundedC2_cnnHiddenStack (cnnHiddenKernel θ))
      (hasBoundedC2_comp hasBoundedC2_siluMap (hasBoundedC2_conv2d3x3 (cnnFirstKernel θ))))

/-- **Global spatial Lipschitz gradient of the deep CNN regularizer**: for every spatial size
`(H, W)`, channel width `d`, hidden depth `m`, and fixed parameter vector `θ : CnnWeights d m`,
the spatial gradient `y ↦ gradient (fun z ↦ cnnRegularizer z θ) y` is globally Lipschitz on
`FeatureMap H W 1`. -/
theorem exists_lipschitz_gradient_cnnRegularizer {H W d m : ℕ} (θ : CnnWeights d m) :
    ∃ L ≥ 0, ∀ x₁ x₂ : FeatureMap H W 1,
      ‖gradient (fun y ↦ cnnRegularizer y θ) x₁ -
          gradient (fun y ↦ cnnRegularizer y θ) x₂‖ ≤ L * ‖x₁ - x₂‖ := by
  have hR : HasBoundedC2 (fun y : FeatureMap H W 1 ↦ cnnRegularizer y θ) :=
    hasBoundedC2_comp hasBoundedC2_logCoshPenalty (hasBoundedC2_cnnFeatureMap_left θ)
  obtain ⟨L, hL0, hL⟩ := norm_fderiv_sub_le_of_hasBoundedC2 hR
  refine ⟨L, hL0, fun x₁ x₂ ↦ ?_⟩
  simpa only [gradient, ← map_sub, LinearIsometryEquiv.norm_map] using hL x₁ x₂

private lemma conv2d3x3_ones_nonneg {H W C_out C_in : ℕ} {u : FeatureMap H W C_in}
    (hu : ∀ idx, 0 ≤ u.ofLp idx) (idx : Fin H × Fin W × Fin C_out) :
    0 ≤ (conv2d3x3 (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) u).ofLp idx := by
  rw [conv2d3x3_apply]
  refine Finset.sum_nonneg fun c_in _ ↦ Finset.sum_nonneg fun dr _ ↦
    Finset.sum_nonneg fun dc _ ↦ ?_
  split_ifs
  · exact mul_nonneg zero_le_one (hu _)
  · simp

private lemma conv2d3x3_ones_center_pos {C_out C_in : ℕ} [NeZero C_in]
    {u : FeatureMap 3 3 C_in} (hu : ∀ idx, 0 ≤ u.ofLp idx) (c_out : Fin C_out)
    (hpos : 0 < u.ofLp ((1 : Fin 3), (1 : Fin 3), (0 : Fin C_in))) :
    0 < (conv2d3x3 (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) u).ofLp ((1 : Fin 3), (1 : Fin 3), c_out) := by
  rw [conv2d3x3_apply]
  let term (c_in : Fin C_in) (dr dc : Fin 3) : ℝ :=
    (WithLp.toLp 2 fun _ : Fin C_out × Fin C_in × Fin 3 × Fin 3 ↦ (1 : ℝ)).ofLp
        (c_out, c_in, dr, dc) *
      if h : (0 ≤ ((1 : Fin 3).val : ℤ) + (dr.val : ℤ) - 1 ∧
          ((1 : Fin 3).val : ℤ) + (dr.val : ℤ) - 1 < 3) ∧
          (0 ≤ ((1 : Fin 3).val : ℤ) + (dc.val : ℤ) - 1 ∧
          ((1 : Fin 3).val : ℤ) + (dc.val : ℤ) - 1 < 3) then
        u.ofLp (⟨(((1 : Fin 3).val : ℤ) + (dr.val : ℤ) - 1).toNat,
            (Int.toNat_lt h.1.1).mpr h.1.2⟩,
          ⟨(((1 : Fin 3).val : ℤ) + (dc.val : ℤ) - 1).toNat,
            (Int.toNat_lt h.2.1).mpr h.2.2⟩, c_in)
      else 0
  change 0 < ∑ c_in ∈ Finset.univ, ∑ dr ∈ Finset.univ, ∑ dc ∈ Finset.univ, term c_in dr dc
  have hterm_nonneg : ∀ (c_in : Fin C_in) (dr dc : Fin 3), 0 ≤ term c_in dr dc :=
    fun c_in dr dc ↦ by
      dsimp only [term]
      split_ifs
      · exact mul_nonneg zero_le_one (hu _)
      · simp
  have hcenter : 0 < term (0 : Fin C_in) (1 : Fin 3) (1 : Fin 3) := by
    dsimp only [term]
    simpa using hpos
  have h1 : term 0 1 1 ≤ ∑ dc ∈ Finset.univ, term 0 1 dc :=
    Finset.single_le_sum (fun dc _ ↦ hterm_nonneg 0 1 dc) (Finset.mem_univ (1 : Fin 3))
  have h2 : ∑ dc ∈ Finset.univ, term 0 1 dc ≤
      ∑ dr ∈ Finset.univ, ∑ dc ∈ Finset.univ, term 0 dr dc :=
    Finset.single_le_sum
      (f := fun dr ↦ ∑ dc ∈ Finset.univ, term 0 dr dc)
      (fun dr _ ↦ Finset.sum_nonneg fun dc _ ↦ hterm_nonneg 0 dr dc)
      (Finset.mem_univ (1 : Fin 3))
  have h3 : ∑ dr ∈ Finset.univ, ∑ dc ∈ Finset.univ, term 0 dr dc ≤
      ∑ c_in ∈ Finset.univ, ∑ dr ∈ Finset.univ, ∑ dc ∈ Finset.univ, term c_in dr dc :=
    Finset.single_le_sum
      (f := fun c_in ↦ ∑ dr ∈ Finset.univ, ∑ dc ∈ Finset.univ, term c_in dr dc)
      (fun c_in _ ↦ Finset.sum_nonneg fun dr _ ↦ Finset.sum_nonneg fun dc _ ↦
        hterm_nonneg c_in dr dc)
      (Finset.mem_univ (0 : Fin C_in))
  exact hcenter.trans_le (h1.trans (h2.trans h3))

/-- **Non-degenerate 3-layer positive benchmark** (`H = 3`, `W = 3`, `d = 2`, `m = 1`): there
exist an explicit spatial feature map `x : FeatureMap 3 3 1` and dense 3-layer weights
`θ : CnnWeights 2 1` such that `0 < cnnRegularizer x θ`. -/
theorem exists_threeLayer_cnnRegularizer_pos :
    ∃ (x : FeatureMap 3 3 1) (θ : CnnWeights 2 1), 0 < cnnRegularizer x θ := by
  let x : FeatureMap 3 3 1 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let θ : CnnWeights 2 1 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  refine ⟨x, θ, ?_⟩
  have hsilu_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ silu t := fun t ht ↦ by
    rw [silu_def]
    positivity
  have hsilu_pos : ∀ t : ℝ, 0 < t → 0 < silu t := fun t ht ↦ by
    rw [silu_def]
    positivity
  have hfirst : cnnFirstKernel θ = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := rfl
  have hhid : cnnHiddenKernel θ 0 = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := rfl
  have hlast : cnnLastKernel θ = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := rfl
  let u₁ : FeatureMap 3 3 2 := siluMap (conv2d3x3 (cnnFirstKernel θ) x)
  have hu₁_nonneg : ∀ idx, 0 ≤ u₁.ofLp idx := fun idx ↦ by
    simp only [u₁, hfirst, siluMap_apply]
    exact hsilu_nonneg _ (conv2d3x3_ones_nonneg (fun _ ↦ zero_le_one) idx)
  have hu₁_pos : 0 < u₁.ofLp ((1 : Fin 3), (1 : Fin 3), (0 : Fin 2)) := by
    simp only [u₁, hfirst, siluMap_apply]
    exact hsilu_pos _ (conv2d3x3_ones_center_pos (fun _ ↦ zero_le_one) 0 zero_lt_one)
  let u₂ : FeatureMap 3 3 2 := cnnHiddenStack 1 (cnnHiddenKernel θ) u₁
  have hu₂_eq : u₂ = siluMap (conv2d3x3 (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) u₁) := by
    rw [← hhid]
    rfl
  have hu₂_nonneg : ∀ idx, 0 ≤ u₂.ofLp idx := fun idx ↦ by
    rw [hu₂_eq, siluMap_apply]
    exact hsilu_nonneg _ (conv2d3x3_ones_nonneg hu₁_nonneg idx)
  have hu₂_pos : 0 < u₂.ofLp ((1 : Fin 3), (1 : Fin 3), (0 : Fin 2)) := by
    rw [hu₂_eq, siluMap_apply]
    exact hsilu_pos _ (conv2d3x3_ones_center_pos hu₁_nonneg 0 hu₁_pos)
  have hout_pos : 0 < (cnnFeatureMap x θ).ofLp ((1 : Fin 3), (1 : Fin 3), (0 : Fin 1)) := by
    change 0 < (conv2d3x3 (cnnLastKernel θ) u₂).ofLp ((1 : Fin 3), (1 : Fin 3), (0 : Fin 1))
    rw [hlast]
    exact conv2d3x3_ones_center_pos hu₂_nonneg 0 hu₂_pos
  have hne : cnnFeatureMap x θ ≠ 0 := fun h0 ↦ by
    have hzero : (cnnFeatureMap x θ).ofLp ((1 : Fin 3), (1 : Fin 3), (0 : Fin 1)) = 0 := by
      simp [h0]
    linarith
  exact (cnnRegularizer_nonneg x θ).lt_of_ne'
    (mt logCoshPenalty_eq_zero_iff.mp hne)

end Papers.arxiv_2409_00498
