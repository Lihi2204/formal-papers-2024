module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Structured
   Fractional Minimization", arXiv:2411.07496, https://arxiv.org/abs/2411.07496. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07496.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# FADMM Majorization Models, Schedule Monotonicity, and Trajectory Existence (`arXiv:2411.07496`)

Smooth coupling gradients, majorization upper bounds, proximal completions of the square, penalty
and smoothing schedule monotonicity, optimal quadratic-transform multiplier characterization, and
constructive existence of `FADMM-D` and `FADMM-Q` trajectories for Ganzhao Yuan, *ADMM for
Structured Fractional Minimization* (`arXiv:2411.07496`).

## Main declarations

* `Papers.arxiv_2411_07496.neg_le_majConcave`, `neg_le_majDenomD`, `neg_sqrt_le_majDenomQ`,
  `hasGradientAt_lagSmooth_x`, `isLSmooth_lagSmooth_x`, `lagSmooth_le_majSmooth`,
  `le_majObjD`, `le_majObjQ`, `isMinOn_majObjD_iff_prox`, `isMinOn_majObjQ_iff_prox`:
  majorization inequalities and proximal subproblem reductions.
* `Papers.arxiv_2411_07496.penaltySeq_pos`, `penaltySeq_ge_initial`, `smoothSeq_pos`,
  `penaltySeq_le_succ`, `penaltySeq_succ_le`, `smoothSeq_succ_le`:
  positivity and growth bounds for `β^t` and `μ^t`.
* `Papers.arxiv_2411_07496.modAugLagQ_sub_min_eq`, `modAugLagQ_min_alpha_eq_neg_inv_modAugLagD`:
  quadratic-transform auxiliary minimization and reciprocity with the Dinkelbach Lagrangian.
* `Papers.arxiv_2411_07496.exists_fadmmD_trajectory_of_compact_dom`,
  `exists_fadmmQ_trajectory_of_compact_dom`, `exists_fadmmD_trajectory`,
  `exists_fadmmQ_trajectory`:
  constructive existence of infinite `FADMM-D` and `FADMM-Q` trajectories.

## Source correspondence

Read against `main.tex` (`arXiv:2411.07496`):
* `\label{eq:L}`, `\label{eq:maj:2}` (`main.tex:327-364`):
  `hasGradientAt_lagSmooth_x`, `isLSmooth_lagSmooth_x`, `lagSmooth_le_majSmooth`, `le_majObjD`,
  `le_majObjQ`, `isMinOn_majObjD_iff_prox`, `isMinOn_majObjQ_iff_prox`.
* `\label{alg:main}` and `main.tex:418-424, 491`:
  `penaltySeq_pos`, `penaltySeq_le_succ`, `penaltySeq_succ_le`, `smoothSeq_succ_le`,
  `modAugLagQ_min_alpha_eq_neg_inv_modAugLagD`, `exists_fadmmD_trajectory`,
  `exists_fadmmQ_trajectory`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07496

open Filter Set Topology
open scoped ENNReal NNReal Pointwise InnerProductSpace Gradient

private lemma continuous_of_lipschitz' {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hlip : ∀ x y : E, |φ x - φ y| ≤ C * ‖x - y‖) : Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ by
    rw [Real.coe_toNNReal C hC, Real.dist_eq, dist_eq_norm]; exact hlip x y).continuous

private lemma isMinOn_add_const_iff {E : Type*} {φ₁ : E → EReal} (k : ℝ) (x : E) :
    IsMinOn (fun u ↦ φ₁ u + (k : EReal)) Set.univ x ↔ IsMinOn φ₁ Set.univ x := by
  simp only [isMinOn_univ_iff]; refine forall_congr' fun u ↦ ?_
  cases φ₁ x using EReal.rec with
  | bot => simp [EReal.bot_add]
  | top => simp
  | coe a =>
    cases φ₁ u using EReal.rec with
    | bot => simp [EReal.bot_add]
    | top => simp
    | coe b => simp only [← EReal.coe_add, EReal.coe_le_coe_iff]; exact add_le_add_iff_right k

/-! ### Smooth Coupling Gradient, Majorizers, and Proximal Reductions -/

section MajorizersBase

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

@[simp]
theorem majConcave_self (g : X → ℝ) (x_t ξ_g : X) :
    majConcave g x_t x_t ξ_g = -g x_t := by
  simp [majConcave_def]

/-- Linear majorization `-g(x) ≤ majConcave g x x_t ξ_g` for convex `g` and `ξ_g ∈ ∂g(x_t)`. -/
theorem neg_le_majConcave {g : X → ℝ} (hg : ConvexOn ℝ Set.univ g) {x_t ξ_g : X}
    (hξ : ξ_g ∈ realSubdiff g x_t) (x : X) : -g x ≤ majConcave g x x_t ξ_g := by
  have h := (mem_realSubdiff_iff_forall_le_of_convexOn hg).1 hξ x
  rw [real_inner_comm] at h; rw [majConcave_def]; linarith

@[simp]
theorem majDenomD_self (d : X → ℝ) (W_d : ℝ) (x_t ξ_d : X) :
    majDenomD d W_d x_t x_t ξ_d = -d x_t := by
  simp [majDenomD_def]

/-- Quadratic majorization `-d(x) ≤ majDenomD d W_d x x_t ξ_d` for `W_d`-weakly convex `d`. -/
theorem neg_le_majDenomD {d : X → ℝ} {C_d W_d : ℝ} (hd : IsDenomRegularD d C_d W_d)
    {x_t ξ_d : X} (hξ : ξ_d ∈ realSubdiff d x_t) (x : X) : -d x ≤ majDenomD d W_d x x_t ξ_d := by
  rw [isDenomRegularD_def] at hd
  have h := (mem_realSubdiff_iff_of_isWeaklyConvex hd.2.2.2).1 hξ x
  rw [real_inner_comm] at h; rw [majDenomD_def]; linarith

@[simp]
theorem majDenomQ_self (d : X → ℝ) (W_d : ℝ) (x_t ξ_sd : X) :
    majDenomQ d W_d x_t x_t ξ_sd = -Real.sqrt (d x_t) := by
  simp [majDenomQ_def]

/-- Quadratic majorization `-√(d x) ≤ majDenomQ d W_d x x_t ξ_sd` for `W_d`-weakly convex `√d`. -/
theorem neg_sqrt_le_majDenomQ {d : X → ℝ} {C_d W_d : ℝ} (hd : IsDenomRegularQ d C_d W_d)
    {x_t ξ_sd : X} (hξ : ξ_sd ∈ realSubdiff (fun u ↦ Real.sqrt (d u)) x_t) (x : X) :
    -Real.sqrt (d x) ≤ majDenomQ d W_d x x_t ξ_sd := by
  rw [isDenomRegularQ_def] at hd
  have h := (mem_realSubdiff_iff_of_isWeaklyConvex hd.2.2.2).1 hξ x
  rw [real_inner_comm] at h; rw [majDenomQ_def]; linarith

private lemma complete_square_ereal_sub {δ : X → EReal} {c : ℝ} (hc : c ≠ 0) (v₀ : ℝ)
    (x_t g_vec x : X) :
    δ x + ((v₀ + ⟪x - x_t, g_vec⟫_ℝ + (c / 2) * ‖x - x_t‖ ^ 2 : ℝ) : EReal) =
      (((1 / (2 * c⁻¹)) * ‖x - (x_t - c⁻¹ • g_vec)‖ ^ 2 : ℝ) : EReal) + δ x +
        ((v₀ - (1 / (2 * c)) * ‖g_vec‖ ^ 2 : ℝ) : EReal) := by
  have hsq : v₀ + ⟪x - x_t, g_vec⟫_ℝ + (c / 2) * ‖x - x_t‖ ^ 2 =
      (1 / (2 * c⁻¹)) * ‖x - (x_t - c⁻¹ • g_vec)‖ ^ 2 + (v₀ - (1 / (2 * c)) * ‖g_vec‖ ^ 2) := by
    rw [show x - (x_t - c⁻¹ • g_vec) = (x - x_t) + c⁻¹ • g_vec by abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hc]; ring
  rw [hsq, EReal.coe_add, ← add_assoc, add_comm (δ x)]

end MajorizersBase

section SmoothAndMajorizers

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Fréchet gradient of `u ↦ lagSmooth f A u y z β` with respect to `x` is `lagSmoothGradX`. -/
theorem hasGradientAt_lagSmooth_x {f : X → ℝ} {A : X →L[ℝ] Y} {x : X}
    (hf : DifferentiableAt ℝ f x) (y z : Y) (β : ℝ) :
    HasGradientAt (fun u ↦ lagSmooth f A u y z β) (lagSmoothGradX f A x y z β) x := by
  have h2 : HasGradientAt (fun u ↦ ⟪A u - y, z⟫_ℝ) (A.adjoint z) x := by
    rw [hasGradientAt_iff_hasFDerivAt,
      show (fun u ↦ ⟪A u - y, z⟫_ℝ) = (innerSL ℝ z) ∘ (fun u ↦ A u - y) from
        funext fun u ↦ by simp [real_inner_comm]]
    refine ((innerSL ℝ z).hasFDerivAt.comp x (A.hasFDerivAt.sub_const y)).congr_fderiv ?_
    ext dx
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      ContinuousLinearMap.adjoint_inner_left]
  have h3 : HasGradientAt (fun u ↦ (β / 2) * ‖A u - y‖ ^ 2) (β • A.adjoint (A x - y)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasStrictFDerivAt_norm_sq (A x - y)).hasFDerivAt.comp x
      (A.hasFDerivAt.sub_const y)).const_mul (β / 2)).congr_fderiv ?_
    ext dx
    simp only [smul_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (((hf.hasGradientAt.hasFDerivAt.add h2.hasFDerivAt).add h3.hasFDerivAt).congr_fderiv
    (by simp [lagSmoothGradX_def, map_add])).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ by simp [lagSmooth_def])

/-- Gradient identity `∇ (u ↦ lagSmooth f A u y z β) x = lagSmoothGradX f A x y z β`. -/
theorem gradient_lagSmooth_x {f : X → ℝ} {A : X →L[ℝ] Y} {x : X}
    (hf : DifferentiableAt ℝ f x) (y z : Y) (β : ℝ) :
    ∇ (fun u ↦ lagSmooth f A u y z β) x = lagSmoothGradX f A x y z β :=
  (hasGradientAt_lagSmooth_x hf y z β).gradient

/-- Smoothness of `u ↦ lagSmooth f A u y z β` with Lipschitz gradient modulus `L_f + β ‖A‖²`. -/
theorem isLSmooth_lagSmooth_x {f : X → ℝ} {L_f : ℝ} (hf : IsLSmooth f L_f) (A : X →L[ℝ] Y)
    (y z : Y) {β : ℝ} (hβ : 0 ≤ β) :
    IsLSmooth (fun u ↦ lagSmooth f A u y z β) (L_f + β * ‖A‖ ^ 2) := by
  rw [isLSmooth_def] at hf ⊢
  rcases hf with ⟨hL, hdiff, hlip⟩
  refine ⟨by positivity, fun u ↦ (hasGradientAt_lagSmooth_x (hdiff u) y z β).differentiableAt,
    fun x x' ↦ ?_⟩
  rw [gradient_lagSmooth_x (hdiff x) y z β, gradient_lagSmooth_x (hdiff x') y z β,
    show lagSmoothGradX f A x y z β - lagSmoothGradX f A x' y z β =
      (∇ f x - ∇ f x') + β • A.adjoint (A (x - x')) by
        simp only [lagSmoothGradX_def, map_sub, smul_sub]; abel]
  have hAdj : ‖A.adjoint (A (x - x'))‖ ≤ ‖A‖ ^ 2 * ‖x - x'‖ := by
    calc ‖A.adjoint (A (x - x'))‖ ≤ ‖A.adjoint‖ * ‖A (x - x')‖ := A.adjoint.le_opNorm _
      _ = ‖A‖ * ‖A (x - x')‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖A‖ * (‖A‖ * ‖x - x'‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ = ‖A‖ ^ 2 * ‖x - x'‖ := by ring
  calc ‖(∇ f x - ∇ f x') + β • A.adjoint (A (x - x'))‖
      ≤ ‖∇ f x - ∇ f x'‖ + ‖β • A.adjoint (A (x - x'))‖ := norm_add_le _ _
    _ = ‖∇ f x - ∇ f x'‖ + β * ‖A.adjoint (A (x - x'))‖ := by
        rw [norm_smul, Real.norm_of_nonneg hβ]
    _ ≤ L_f * ‖x - x'‖ + β * (‖A‖ ^ 2 * ‖x - x'‖) :=
        add_le_add (hlip x x') (mul_le_mul_of_nonneg_left hAdj hβ)
    _ = (L_f + β * ‖A‖ ^ 2) * ‖x - x'‖ := by ring

@[simp]
theorem majSmooth_self (f : X → ℝ) (A : X →L[ℝ] Y) (L_f : ℝ) (y z : Y) (β : ℝ) (x_t : X) :
    majSmooth f A L_f y z β x_t x_t = lagSmooth f A x_t y z β := by
  simp [majSmooth_def]

/-- Quadratic upper bound `lagSmooth f A x y z β ≤ majSmooth f A L_f y z β x x_t`. -/
theorem lagSmooth_le_majSmooth {f : X → ℝ} {L_f : ℝ} (hf : IsLSmooth f L_f) (A : X →L[ℝ] Y)
    (y z : Y) {β : ℝ} (hβ : 0 ≤ β) (x x_t : X) :
    lagSmooth f A x y z β ≤ majSmooth f A L_f y z β x x_t := by
  have hbd := (abs_le.1 (abs_sub_inner_grad_le_of_isLSmooth
    (isLSmooth_lagSmooth_x hf A y z hβ) x x_t)).2
  rw [gradient_lagSmooth_x ((isLSmooth_iff.1 hf).2.1 x_t) y z β, real_inner_comm] at hbd
  rw [majSmooth_def]; linarith

/-- Touching identity for the Dinkelbach majorization model `majObjD` at `x = x_t`. -/
theorem majObjD_self (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (d : X → ℝ)
    (L_f W_d θ : ℝ) (y z : Y) (β lam : ℝ) (x_t ξ_g ξ_d : X) :
    majObjD f δ g A d L_f W_d θ y z β lam x_t ξ_g ξ_d x_t =
      δ x_t + ((lagSmooth f A x_t y z β - g x_t - lam * d x_t : ℝ) : EReal) := by
  simp only [majObjD_def, majSmooth_self, majConcave_self, majDenomD_self, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  congr 2; ring

/-- Global majorization upper bound for `majObjD`. -/
theorem le_majObjD {f : X → ℝ} {L_f : ℝ} (hf : IsLSmooth f L_f) (δ : X → EReal)
    {g : X → ℝ} (hg : ConvexOn ℝ Set.univ g) (A : X →L[ℝ] Y) {d : X → ℝ} {C_d W_d : ℝ}
    (hd : IsDenomRegularD d C_d W_d) {θ : ℝ} (hθ : 1 ≤ θ) (y z : Y) {β lam : ℝ}
    (hβ : 0 ≤ β) (hlam : 0 ≤ lam) {x_t ξ_g ξ_d : X} (hξg : ξ_g ∈ realSubdiff g x_t)
    (hξd : ξ_d ∈ realSubdiff d x_t) (x : X) :
    δ x + ((lagSmooth f A x y z β - g x - lam * d x : ℝ) : EReal) ≤
      majObjD f δ g A d L_f W_d θ y z β lam x_t ξ_g ξ_d x := by
  have hd' := hd; rw [isDenomRegularD_def] at hd'
  have hc : 0 ≤ curvModulusD A L_f W_d β lam := by
    rw [curvModulusD_def]; have := (isLSmooth_iff.1 hf).1; have := hd'.2.1; positivity
  rw [majObjD_def]; refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
  linarith [lagSmooth_le_majSmooth hf A y z hβ x x_t, neg_le_majConcave hg hξg x,
    mul_le_mul_of_nonneg_left (neg_le_majDenomD hd hξd x) hlam,
    mul_nonneg (mul_nonneg (by linarith : 0 ≤ (θ - 1) / 2) hc) (sq_nonneg ‖x - x_t‖)]

/-- Touching identity for the quadratic-transform majorization model `majObjQ` at `x = x_t`. -/
theorem majObjQ_self (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (d : X → ℝ)
    (L_f W_d θ : ℝ) (y z : Y) (β α_next : ℝ) (x_t ξ_g ξ_sd : X) :
    majObjQ f δ g A d L_f W_d θ y z β α_next x_t ξ_g ξ_sd x_t =
      δ x_t + ((lagSmooth f A x_t y z β - g x_t -
        (2 / α_next) * Real.sqrt (d x_t) : ℝ) : EReal) := by
  simp only [majObjQ_def, majSmooth_self, majConcave_self, majDenomQ_self, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  congr 2; ring

/-- Global majorization upper bound for `majObjQ`. -/
theorem le_majObjQ {f : X → ℝ} {L_f : ℝ} (hf : IsLSmooth f L_f) (δ : X → EReal)
    {g : X → ℝ} (hg : ConvexOn ℝ Set.univ g) (A : X →L[ℝ] Y) {d : X → ℝ} {C_d W_d : ℝ}
    (hd : IsDenomRegularQ d C_d W_d) {θ : ℝ} (hθ : 1 ≤ θ) (y z : Y) {β α_next : ℝ}
    (hβ : 0 ≤ β) (hα : 0 < α_next) {x_t ξ_g ξ_sd : X} (hξg : ξ_g ∈ realSubdiff g x_t)
    (hξsd : ξ_sd ∈ realSubdiff (fun u ↦ Real.sqrt (d u)) x_t) (x : X) :
    δ x + ((lagSmooth f A x y z β - g x - (2 / α_next) * Real.sqrt (d x) : ℝ) : EReal) ≤
      majObjQ f δ g A d L_f W_d θ y z β α_next x_t ξ_g ξ_sd x := by
  have hd' := hd; rw [isDenomRegularQ_def] at hd'
  have hc : 0 ≤ curvModulusQ A L_f W_d β α_next := by
    rw [curvModulusQ_def]; have := (isLSmooth_iff.1 hf).1; have := hd'.2.1; positivity
  rw [majObjQ_def]; refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
  linarith [lagSmooth_le_majSmooth hf A y z hβ x x_t, neg_le_majConcave hg hξg x,
    mul_le_mul_of_nonneg_left (neg_sqrt_le_majDenomQ hd hξsd x) (by positivity : 0 ≤ 2 / α_next),
    mul_nonneg (mul_nonneg (by linarith : 0 ≤ (θ - 1) / 2) hc) (sq_nonneg ‖x - x_t‖)]

/-- Completion of the square reducing `majObjD` to a proximal objective for `δ`. -/
theorem majObjD_eq_add_sq (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (d : X → ℝ)
    (L_f W_d θ : ℝ) (y z : Y) (β lam : ℝ) (x_t ξ_g ξ_d x : X)
    (hc : θ * curvModulusD A L_f W_d β lam ≠ 0) :
    let ℓ := curvModulusD A L_f W_d β lam
    let g_vec := lagSmoothGradX f A x_t y z β - ξ_g - lam • ξ_d
    let x' := x_t - (θ * ℓ)⁻¹ • g_vec
    let v₀ := lagSmooth f A x_t y z β - g x_t - lam * d x_t
    majObjD f δ g A d L_f W_d θ y z β lam x_t ξ_g ξ_d x =
      (((1 / (2 * (θ * ℓ)⁻¹)) * ‖x - x'‖ ^ 2 : ℝ) : EReal) + δ x +
        ((v₀ - (1 / (2 * (θ * ℓ))) * ‖g_vec‖ ^ 2 : ℝ) : EReal) := by
  intro ℓ g_vec x' v₀
  rw [majObjD_def, show majSmooth f A L_f y z β x x_t + majConcave g x x_t ξ_g +
        lam * majDenomD d W_d x x_t ξ_d + ((θ - 1) / 2) * ℓ * ‖x - x_t‖ ^ 2 =
      v₀ + ⟪x - x_t, g_vec⟫_ℝ + ((θ * ℓ) / 2) * ‖x - x_t‖ ^ 2 by
        simp only [majSmooth_def, majConcave_def, majDenomD_def, curvModulusD_def, ℓ, g_vec, v₀,
          inner_sub_right, inner_smul_right]; ring]
  exact complete_square_ereal_sub hc v₀ x_t g_vec x

/-- Minimizing `majObjD` over `X` is equivalent to applying the proximal operator of `δ`. -/
theorem isMinOn_majObjD_iff_prox (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y)
    (d : X → ℝ) (L_f W_d θ : ℝ) (y z : Y) (β lam : ℝ) (x_t ξ_g ξ_d x : X)
    (hc : θ * curvModulusD A L_f W_d β lam ≠ 0) :
    let ℓ := curvModulusD A L_f W_d β lam
    let g_vec := lagSmoothGradX f A x_t y z β - ξ_g - lam • ξ_d
    let x' := x_t - (θ * ℓ)⁻¹ • g_vec
    IsMinOn (majObjD f δ g A d L_f W_d θ y z β lam x_t ξ_g ξ_d) Set.univ x ↔
      IsMinOn (fun u ↦ (((1 / (2 * (θ * ℓ)⁻¹)) * ‖u - x'‖ ^ 2 : ℝ) : EReal) + δ u)
        Set.univ x := by
  rw [show majObjD f δ g A d L_f W_d θ y z β lam x_t ξ_g ξ_d = _ from
    funext fun u ↦ majObjD_eq_add_sq f δ g A d L_f W_d θ y z β lam x_t ξ_g ξ_d u hc]
  exact isMinOn_add_const_iff _ x

/-- Completion of the square reducing `majObjQ` to a proximal objective for `δ`. -/
theorem majObjQ_eq_add_sq (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (d : X → ℝ)
    (L_f W_d θ : ℝ) (y z : Y) (β α_next : ℝ) (x_t ξ_g ξ_sd x : X)
    (hc : θ * curvModulusQ A L_f W_d β α_next ≠ 0) :
    let ℓ := curvModulusQ A L_f W_d β α_next
    let g_vec := lagSmoothGradX f A x_t y z β - ξ_g - (2 / α_next) • ξ_sd
    let x' := x_t - (θ * ℓ)⁻¹ • g_vec
    let v₀ := lagSmooth f A x_t y z β - g x_t - (2 / α_next) * Real.sqrt (d x_t)
    majObjQ f δ g A d L_f W_d θ y z β α_next x_t ξ_g ξ_sd x =
      (((1 / (2 * (θ * ℓ)⁻¹)) * ‖x - x'‖ ^ 2 : ℝ) : EReal) + δ x +
        ((v₀ - (1 / (2 * (θ * ℓ))) * ‖g_vec‖ ^ 2 : ℝ) : EReal) := by
  intro ℓ g_vec x' v₀
  rw [majObjQ_def, show majSmooth f A L_f y z β x x_t + majConcave g x x_t ξ_g +
        (2 / α_next) * majDenomQ d W_d x x_t ξ_sd + ((θ - 1) / 2) * ℓ * ‖x - x_t‖ ^ 2 =
      v₀ + ⟪x - x_t, g_vec⟫_ℝ + ((θ * ℓ) / 2) * ‖x - x_t‖ ^ 2 by
        simp only [majSmooth_def, majConcave_def, majDenomQ_def, curvModulusQ_def, ℓ, g_vec, v₀,
          inner_sub_right, inner_smul_right]; ring]
  exact complete_square_ereal_sub hc v₀ x_t g_vec x

/-- Minimizing `majObjQ` over `X` is equivalent to applying the proximal operator of `δ`. -/
theorem isMinOn_majObjQ_iff_prox (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y)
    (d : X → ℝ) (L_f W_d θ : ℝ) (y z : Y) (β α_next : ℝ) (x_t ξ_g ξ_sd x : X)
    (hc : θ * curvModulusQ A L_f W_d β α_next ≠ 0) :
    let ℓ := curvModulusQ A L_f W_d β α_next
    let g_vec := lagSmoothGradX f A x_t y z β - ξ_g - (2 / α_next) • ξ_sd
    let x' := x_t - (θ * ℓ)⁻¹ • g_vec
    IsMinOn (majObjQ f δ g A d L_f W_d θ y z β α_next x_t ξ_g ξ_sd) Set.univ x ↔
      IsMinOn (fun u ↦ (((1 / (2 * (θ * ℓ)⁻¹)) * ‖u - x'‖ ^ 2 : ℝ) : EReal) + δ u)
        Set.univ x := by
  rw [show majObjQ f δ g A d L_f W_d θ y z β α_next x_t ξ_g ξ_sd = _ from
    funext fun u ↦ majObjQ_eq_add_sq f δ g A d L_f W_d θ y z β α_next x_t ξ_g ξ_sd u hc]
  exact isMinOn_add_const_iff _ x

end SmoothAndMajorizers

/-! ### Schedule Positivity and Growth Bounds (`\label{lemma:beta:beta}`(a)) -/

section Schedules

/-- Positivity of `penaltySeq β₀ ξ p t` when `β₀ > 0` and `ξ ≥ 0`. -/
theorem penaltySeq_pos {β₀ ξ : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 ≤ ξ) (p : ℝ) (t : ℕ) :
    0 < penaltySeq β₀ ξ p t := by
  have := Real.rpow_nonneg (Nat.cast_nonneg t) p; rw [penaltySeq_def]; positivity

/-- Lower bound `β₀ ≤ penaltySeq β₀ ξ p t` for `β₀ ≥ 0` and `ξ ≥ 0`. -/
theorem penaltySeq_ge_initial {β₀ ξ : ℝ} (hβ₀ : 0 ≤ β₀) (hξ : 0 ≤ ξ) (p : ℝ) (t : ℕ) :
    β₀ ≤ penaltySeq β₀ ξ p t := by
  have := mul_nonneg hξ (Real.rpow_nonneg (Nat.cast_nonneg t) p)
  rw [penaltySeq_def]; linarith [mul_nonneg hβ₀ this]

/-- Positivity of `smoothSeq β₀ ξ p χ t` under `IsAdmissibleSchedule` and `β₀ > 0`. -/
theorem smoothSeq_pos {β₀ ξ θ p χ : ℝ} (hsched : IsAdmissibleSchedule ξ θ p χ)
    (hβ₀ : 0 < β₀) (t : ℕ) : 0 < smoothSeq β₀ ξ p χ t := by
  rw [isAdmissibleSchedule_def] at hsched; rw [smoothSeq_def]
  exact div_pos (lt_of_le_of_lt (by positivity) hsched.2.2.2) (penaltySeq_pos hβ₀ hsched.1.le p t)

/-- Monotonicity `β^t ≤ β^{t+1}` of `penaltySeq` (`\label{lemma:beta:beta}`(a)). -/
theorem penaltySeq_le_succ {β₀ ξ p : ℝ} (hβ₀ : 0 ≤ β₀) (hξ : 0 ≤ ξ) (hp : 0 ≤ p) (t : ℕ) :
    penaltySeq β₀ ξ p t ≤ penaltySeq β₀ ξ p (t + 1) := by
  rw [penaltySeq_def, penaltySeq_def]
  have h1 : (t : ℝ) ^ p ≤ ((t + 1 : ℕ) : ℝ) ^ p :=
    Real.rpow_le_rpow (Nat.cast_nonneg t) (Nat.cast_le.2 (Nat.le_succ t)) hp
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left h1 hξ]) hβ₀

/-- Step growth bound `β^{t+1} ≤ (1 + ξ) β^t` (`\label{lemma:beta:beta}`(a)). -/
theorem penaltySeq_succ_le {β₀ ξ p : ℝ} (hβ₀ : 0 ≤ β₀) (hξ : 0 ≤ ξ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) :
    penaltySeq β₀ ξ p (t + 1) ≤ (1 + ξ) * penaltySeq β₀ ξ p t := by
  rw [penaltySeq_def, penaltySeq_def]
  have hpow : ((t + 1 : ℕ) : ℝ) ^ p ≤ (t : ℝ) ^ p + 1 := by
    push_cast
    rcases eq_or_lt_of_le (Nat.cast_nonneg t : (0 : ℝ) ≤ t) with ht0 | ht_pos
    · rw [← ht0, zero_add, Real.one_rpow, Real.zero_rpow hp.1.ne']; norm_num
    · have h1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ (t : ℝ) + 1)
        (by linarith [hp.2] : p - 1 ≤ 0)
      have h2 := Real.rpow_le_rpow_of_nonpos ht_pos (by linarith : (t : ℝ) ≤ (t : ℝ) + 1)
        (by linarith [hp.2] : p - 1 ≤ 0)
      have hs : ((t : ℝ) + 1) ^ p = ((t : ℝ) + 1) * ((t : ℝ) + 1) ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add (by linarith), Real.rpow_one]
      have ha : (t : ℝ) * (t : ℝ) ^ (p - 1) = (t : ℝ) ^ p := by
        conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add ht_pos, Real.rpow_one]
      linarith [mul_le_mul_of_nonneg_left h2 ht_pos.le]
  have h1 : 1 + ξ * ((t + 1 : ℕ) : ℝ) ^ p ≤ 1 + ξ * ((t : ℝ) ^ p + 1) := by
    linarith [mul_le_mul_of_nonneg_left hpow hξ]
  have h2 : 1 + ξ * ((t : ℝ) ^ p + 1) ≤ (1 + ξ) * (1 + ξ * (t : ℝ) ^ p) := by
    linarith [mul_nonneg (sq_nonneg ξ) (Real.rpow_nonneg (Nat.cast_nonneg t) p)]
  linarith [mul_le_mul_of_nonneg_left (h1.trans h2) hβ₀]

/-- Antitonicity `μ^{t+1} ≤ μ^t` of `smoothSeq` under `IsAdmissibleSchedule`. -/
theorem smoothSeq_succ_le {β₀ ξ θ p χ : ℝ} (hsched : IsAdmissibleSchedule ξ θ p χ)
    (hβ₀ : 0 < β₀) (t : ℕ) :
    smoothSeq β₀ ξ p χ (t + 1) ≤ smoothSeq β₀ ξ p χ t := by
  rw [isAdmissibleSchedule_def] at hsched; rw [smoothSeq_def, smoothSeq_def]
  exact div_le_div_of_nonneg_left (lt_of_le_of_lt (by positivity) hsched.2.2.2).le
    (penaltySeq_pos hβ₀ hsched.1.le p t)
    (penaltySeq_le_succ hβ₀.le hsched.1.le hsched.2.2.1.1.le t)

end Schedules

/-! ### Quadratic-Transform Reciprocity and Constructive Trajectory Existence -/

/-- Any global minimizer of `φ + ψ` with finite-valued `ψ` lies in `effDom φ` whenever `effDom φ`
is nonempty. -/
theorem mem_effDom_of_isMinOn_add_coe {E : Type*} {φ : E → EReal} {ψ : E → ℝ} {x₀ x_bar : E}
    (hx₀ : x₀ ∈ effDom φ) (hmin : IsMinOn (fun x ↦ φ x + (ψ x : EReal)) Set.univ x_bar) :
    x_bar ∈ effDom φ := by
  rw [mem_effDom_iff] at hx₀ ⊢
  have hlt : φ x_bar + (ψ x_bar : EReal) < ⊤ :=
    (hmin (Set.mem_univ x₀)).trans_lt (EReal.add_lt_top hx₀.ne (EReal.coe_ne_top _))
  by_contra hnot; rw [not_lt, top_le_iff] at hnot; rw [hnot, EReal.top_add_coe] at hlt
  exact lt_irrefl ⊤ hlt

private lemma exists_isMinOn_add_coe_of_compact_dom {E : Type*} [TopologicalSpace E]
    {δ : E → EReal} (hcomp : IsCompact (effDom δ)) (hne : (effDom δ).Nonempty)
    (hδ_bot : ∀ x, δ x ≠ ⊥) (hδ_lsc : LowerSemicontinuousOn δ (effDom δ))
    {ψ : E → ℝ} (hψ_cont : Continuous ψ) :
    ∃ x_bar : E, IsMinOn (fun x ↦ δ x + (ψ x : EReal)) Set.univ x_bar := by
  have hlsc : LowerSemicontinuousOn (fun x ↦ δ x + (ψ x : EReal)) (effDom δ) := by
    intro x hx a ha
    induction a with
    | bot =>
      filter_upwards with y
      exact bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨hδ_bot y, EReal.coe_ne_bot _⟩)
    | top => exact False.elim (not_top_lt ha)
    | coe t =>
      change ((t : ℝ) : EReal) < δ x + (ψ x : EReal) at ha
      have hδ_lt : ((t - ψ x : ℝ) : EReal) < δ x := by
        cases hv : δ x using EReal.rec with
        | bot => exact False.elim (hδ_bot x hv)
        | top => exact EReal.coe_lt_top _
        | coe r =>
          rw [hv, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
          exact EReal.coe_lt_coe_iff.2 (by linarith)
      obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 hδ_lt
      have hs' := EReal.coe_lt_coe_iff.1 hs1
      set ε := (s - (t - ψ x)) / 2
      filter_upwards [hδ_lsc x hx ((t - ψ x + ε : ℝ) : EReal)
        ((EReal.coe_lt_coe_iff.2 (by dsimp [ε]; linarith)).trans hs2),
        nhdsWithin_le_nhds ((isOpen_Ioi.preimage hψ_cont).mem_nhds
          (show ψ x - ε < ψ x by dsimp [ε]; linarith))] with y hδy hψy
      have hψy' : ψ x - ε < ψ y := hψy
      change ((t - ψ x + ε : ℝ) : EReal) < δ y at hδy
      change ((t : ℝ) : EReal) < δ y + (ψ y : EReal)
      cases hv : δ y using EReal.rec with
      | bot => exact False.elim (hδ_bot y hv)
      | top => simp
      | coe r =>
        rw [hv, EReal.coe_lt_coe_iff] at hδy
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨x_bar, _, hx_min⟩ := hlsc.exists_isMinOn hne hcomp
  refine ⟨x_bar, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ effDom δ
  · exact hx_min hx
  · rw [mem_effDom_iff_ne_top, not_not] at hx
    change δ x_bar + (ψ x_bar : EReal) ≤ δ x + (ψ x : EReal)
    rw [hx, EReal.top_add_coe]; exact le_top

section RemarkAndExistence

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Exact quadratic completion of `modAugLagQ` in the auxiliary multiplier `α`. -/
theorem modAugLagQ_sub_min_eq (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y)
    (h : Y → ℝ) (d : X → ℝ) (α : ℝ) (x : X) (y z : Y) (β μ : ℝ)
    (hd : 0 ≤ d x) (hU : modAugNumReal f δ g A h x y z β μ ≠ 0) :
    let U := modAugNumReal f δ g A h x y z β μ
    modAugLagQ f δ g A h d α x y z β μ - (-d x / U) =
      U * (α - Real.sqrt (d x) / U) ^ 2 := by
  intro U; rw [modAugLagQ_def]
  change -2 * α * Real.sqrt (d x) + α ^ 2 * U - (-d x / U) = U * (α - Real.sqrt (d x) / U) ^ 2
  have hsq : Real.sqrt (d x) ^ 2 = d x := Real.sq_sqrt hd
  have hU0 : U ≠ 0 := hU
  calc -2 * α * Real.sqrt (d x) + α ^ 2 * U - (-d x / U)
      = -2 * α * Real.sqrt (d x) + α ^ 2 * U + Real.sqrt (d x) ^ 2 / U := by rw [hsq]; ring
    _ = U * (α - Real.sqrt (d x) / U) ^ 2 := by field_simp [hU0]; ring

/-- Unique minimization of `α ↦ modAugLagQ` at `α* = √(d x) / U` and reciprocity
`modAugLagD = -1 / modAugLagQ α*` when `d x > 0` and `U > 0` (`main.tex:421`). -/
theorem modAugLagQ_min_alpha_eq_neg_inv_modAugLagD (f : X → ℝ) (δ : X → EReal) (g : X → ℝ)
    (A : X →L[ℝ] Y) (h : Y → ℝ) (d : X → ℝ) (x : X) (y z : Y) (β μ : ℝ)
    (hd : 0 < d x) (hU : 0 < modAugNumReal f δ g A h x y z β μ) :
    let U := modAugNumReal f δ g A h x y z β μ
    let α_star := Real.sqrt (d x) / U
    (∀ α : ℝ, modAugLagQ f δ g A h d α_star x y z β μ ≤
        modAugLagQ f δ g A h d α x y z β μ) ∧
      (∀ α : ℝ, (∀ α' : ℝ, modAugLagQ f δ g A h d α x y z β μ ≤
        modAugLagQ f δ g A h d α' x y z β μ) → α = α_star) ∧
      modAugLagD f δ g A h d x y z β μ = -1 / modAugLagQ f δ g A h d α_star x y z β μ := by
  intro U α_star
  have hαs : modAugLagQ f δ g A h d α_star x y z β μ = -d x / U := by
    have hsub := modAugLagQ_sub_min_eq f δ g A h d α_star x y z β μ hd.le hU.ne'
    change modAugLagQ f δ g A h d α_star x y z β μ - (-d x / U) = U * (α_star - α_star) ^ 2 at hsub
    rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hsub; exact hsub
  refine ⟨fun α ↦ ?_, fun α hα ↦ ?_, ?_⟩
  · have hsub := modAugLagQ_sub_min_eq f δ g A h d α x y z β μ hd.le hU.ne'
    change modAugLagQ f δ g A h d α x y z β μ - (-d x / U) = U * (α - α_star) ^ 2 at hsub
    linarith [mul_nonneg hU.le (sq_nonneg (α - α_star))]
  · have hsub := modAugLagQ_sub_min_eq f δ g A h d α x y z β μ hd.le hU.ne'
    change modAugLagQ f δ g A h d α x y z β μ - (-d x / U) = U * (α - α_star) ^ 2 at hsub
    have h0 : U * (α - α_star) ^ 2 ≤ 0 := by linarith [hα α_star]
    exact sub_eq_zero.1 (sq_eq_zero_iff.1
      (le_antisymm (nonpos_of_mul_nonpos_right h0 hU) (sq_nonneg _)))
  · rw [hαs, modAugLagD_def]; change U / d x = -1 / (-d x / U); field_simp [hd.ne', hU.ne']

variable [CompleteSpace X] [CompleteSpace Y]

private lemma exists_y_step {h : Y → ℝ} (hconv_h : ConvexOn ℝ Set.univ h) (hcont_h : Continuous h)
    {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (b : Y) :
    ∃ y_bar : Y, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h μ y' +
      (β / 2) * ‖y' - b‖ ^ 2) Set.univ y_bar := by
  let ψ : Y → EReal := fun y' ↦ (Optimization.nesterovSmooth h μ y' : EReal)
  have hconv_epi : Convex ℝ {p : Y × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
    have hs : {p : Y × ℝ | ψ p.1 ≤ (p.2 : EReal)} =
        {p : Y × ℝ | p.1 ∈ Set.univ ∧ Optimization.nesterovSmooth h μ p.1 ≤ p.2} := by
      ext; simp [ψ]
    rw [hs]
    exact convexOn_iff_convex_epigraph.1 (Optimization.convexOn_nesterovSmooth hconv_h hcont_h hμ)
  have hlsc : LowerSemicontinuous ψ :=
    (continuous_coe_real_ereal.comp
      (Optimization.differentiable_nesterovSmooth hconv_h hcont_h
        hμ).continuous).lowerSemicontinuous
  have hτ : 0 < (β⁻¹).toNNReal := Real.toNNReal_pos.2 (inv_pos.2 hβ)
  have hmem := TauCeti.proximalMap_mem_moreauYosidaResolvent (TauCeti.isProper_coe _)
    hconv_epi hlsc hτ b
  refine ⟨TauCeti.proximalMap ψ (β⁻¹).toNNReal b, fun y' _ ↦ ?_⟩
  have hle := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hmem y'
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    Real.coe_toNNReal β⁻¹ (inv_pos.2 hβ).le] at hle
  have hdiv : ∀ u : Y, dist b u ^ 2 / (2 * β⁻¹) = (β / 2) * ‖u - b‖ ^ 2 := fun u ↦ by
    rw [dist_comm, dist_eq_norm]; field_simp [hβ.ne']
  simpa [ψ, hdiv] using hle

omit [CompleteSpace X] in
private lemma exists_seq_of_xstep {A : X →L[ℝ] Y} {h : Y → ℝ} {β₀ ξ θ p χ : ℝ}
    {P : X → Y → Y → ℕ → X → Prop} (hh : ConvexOn ℝ Set.univ h) (hh_cont : Continuous h)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    (hx : ∀ (xt : X) (yt zt : Y) (t : ℕ), ∃ xn : X, P xt yt zt t xn)
    (x₀ : X) (y₀ z₀ : Y) :
    ∃ (x : ℕ → X) (y z : ℕ → Y), x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = z₀ ∧
      ∀ t : ℕ, P (x t) (y t) (z t) t (x (t + 1)) ∧
        IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
          (penaltySeq β₀ ξ p t / 2) *
            ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2)
          Set.univ (y (t + 1)) ∧
        z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1)) := by
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  choose fx hfx using hx
  have hy : ∀ (xn : X) (yt zt : Y) (t : ℕ), ∃ yn : Y,
      IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
        (penaltySeq β₀ ξ p t / 2) *
          ‖y' - yCenter A xn yt zt (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ yn :=
    fun xn yt zt t ↦ exists_y_step hh hh_cont (penaltySeq_pos hβ₀ hsc.1.le p t)
      (smoothSeq_pos hsched hβ₀ t) _
  choose fy hfy using hy
  let S : ℕ → X × Y × Y := fun t ↦ Nat.rec (x₀, y₀, z₀)
    (fun k st ↦ let xn := fx st.1 st.2.1 st.2.2 k; let yn := fy xn st.2.1 st.2.2 k
      (xn, yn, st.2.2 + penaltySeq β₀ ξ p k • (A xn - yn))) t
  exact ⟨fun t ↦ (S t).1, fun t ↦ (S t).2.1, fun t ↦ (S t).2.2, rfl, rfl, rfl,
    fun t ↦ ⟨hfx _ _ _ t, hfy _ _ _ t, rfl⟩⟩

/-- Constructive existence of an `FADMM-D` trajectory from any initial `(x₀, y₀, z₀)` when
`effDom δ` is nonempty and compact and `δ` is lower semicontinuous on `effDom δ`. -/
theorem exists_fadmmD_trajectory_of_compact_dom {f : X → ℝ} {δ : X → EReal} {g : X → ℝ}
    {A : X →L[ℝ] Y} {h : Y → ℝ} {d : X → ℝ} {L_f C_d W_d β₀ ξ θ p χ : ℝ}
    (hcomp : IsCompact (effDom δ)) (hne : (effDom δ).Nonempty)
    (hδ_bot : ∀ x, δ x ≠ ⊥) (hδ_lsc : LowerSemicontinuousOn δ (effDom δ))
    (hg : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hh : ConvexOn ℝ Set.univ h) {C_h : ℝ} (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularD d C_d W_d) (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    (x₀ : X) (y₀ z₀ : Y) :
    ∃ (x : ℕ → X) (y z : ℕ → Y) (lam : ℕ → ℝ), x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = z₀ ∧
      IsFADMMDTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ x y z lam := by
  rw [isDenomRegularD_def] at hd
  obtain ⟨x, y, z, hx0, hy0, hz0, hS⟩ := exists_seq_of_xstep hh (continuous_of_lipschitz' hC hlip)
    hsched hβ₀ (P := fun xt yt zt t xn ↦ ∃ ξg ∈ realSubdiff g xt, ∃ ξd ∈ realSubdiff d xt,
      IsMinOn (majObjD f δ g A d L_f W_d θ yt zt (penaltySeq β₀ ξ p t)
        (modAugLagD f δ g A h d xt yt zt (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t))
        xt ξg ξd) Set.univ xn) (fun xt yt zt t ↦ by
      obtain ⟨ξg, hξg⟩ := nonempty_realSubdiff_of_convexOn hg hg_cont xt
      obtain ⟨ξd, hξd⟩ := nonempty_realSubdiff_of_isWeaklyConvex hd.2.2.2
        (continuous_of_lipschitz' hd.1 hd.2.2.1) xt
      set lt := modAugLagD f δ g A h d xt yt zt (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t)
      have hcont : Continuous (fun u ↦ majSmooth f A L_f yt zt (penaltySeq β₀ ξ p t) u xt +
          majConcave g u xt ξg + lt * majDenomD d W_d u xt ξd +
          ((θ - 1) / 2) * curvModulusD A L_f W_d (penaltySeq β₀ ξ p t) lt * ‖u - xt‖ ^ 2) := by
        simp only [majSmooth_def, majConcave_def, majDenomD_def]; fun_prop
      obtain ⟨xn, hmin⟩ := exists_isMinOn_add_coe_of_compact_dom hcomp hne hδ_bot hδ_lsc hcont
      exact ⟨xn, ξg, hξg, ξd, hξd, by
        rwa [show majObjD f δ g A d L_f W_d θ yt zt (penaltySeq β₀ ξ p t) lt xt ξg ξd = _ from
          funext fun u ↦ majObjD_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u]⟩) x₀ y₀ z₀
  refine ⟨x, y, z, fun t ↦ modAugLagD f δ g A h d (x t) (y t) (z t) (penaltySeq β₀ ξ p t)
    (smoothSeq β₀ ξ p χ t), hx0, hy0, hz0, ?_⟩
  rw [isFADMMDTrajectory_def]; exact fun t ↦ ⟨rfl, (hS t).1, (hS t).2.1, (hS t).2.2⟩

/-- Constructive existence of an `FADMM-Q` trajectory from any initial `(x₀, y₀, z₀)` when
`effDom δ` is nonempty and compact and `δ` is lower semicontinuous on `effDom δ`. -/
theorem exists_fadmmQ_trajectory_of_compact_dom {f : X → ℝ} {δ : X → EReal} {g : X → ℝ}
    {A : X →L[ℝ] Y} {h : Y → ℝ} {d : X → ℝ} {L_f C_d W_d β₀ ξ θ p χ : ℝ}
    (hcomp : IsCompact (effDom δ)) (hne : (effDom δ).Nonempty)
    (hδ_bot : ∀ x, δ x ≠ ⊥) (hδ_lsc : LowerSemicontinuousOn δ (effDom δ))
    (hg : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hh : ConvexOn ℝ Set.univ h) {C_h : ℝ} (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularQ d C_d W_d) (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    (x₀ : X) (y₀ z₀ : Y) :
    ∃ (α : ℕ → ℝ) (x : ℕ → X) (y z : ℕ → Y), x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = z₀ ∧
      IsFADMMQTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ α x y z := by
  rw [isDenomRegularQ_def] at hd
  obtain ⟨x, y, z, hx0, hy0, hz0, hS⟩ := exists_seq_of_xstep hh (continuous_of_lipschitz' hC hlip)
    hsched hβ₀ (P := fun xt yt zt t xn ↦ ∃ ξg ∈ realSubdiff g xt,
      ∃ ξsd ∈ realSubdiff (fun u ↦ Real.sqrt (d u)) xt,
      IsMinOn (majObjQ f δ g A d L_f W_d θ yt zt (penaltySeq β₀ ξ p t)
        (Real.sqrt (d xt) / modAugNumReal f δ g A h xt yt zt
          (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t)) xt ξg ξsd) Set.univ xn)
    (fun xt yt zt t ↦ by
      obtain ⟨ξg, hξg⟩ := nonempty_realSubdiff_of_convexOn hg hg_cont xt
      obtain ⟨ξsd, hξsd⟩ := nonempty_realSubdiff_of_isWeaklyConvex hd.2.2.2
        (continuous_of_lipschitz' hd.1 hd.2.2.1).sqrt xt
      set αn := Real.sqrt (d xt) / modAugNumReal f δ g A h xt yt zt
        (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t)
      have hcont : Continuous (fun u ↦ majSmooth f A L_f yt zt (penaltySeq β₀ ξ p t) u xt +
          majConcave g u xt ξg + (2 / αn) * majDenomQ d W_d u xt ξsd +
          ((θ - 1) / 2) * curvModulusQ A L_f W_d (penaltySeq β₀ ξ p t) αn * ‖u - xt‖ ^ 2) := by
        simp only [majSmooth_def, majConcave_def, majDenomQ_def]; fun_prop
      obtain ⟨xn, hmin⟩ := exists_isMinOn_add_coe_of_compact_dom hcomp hne hδ_bot hδ_lsc hcont
      exact ⟨xn, ξg, hξg, ξsd, hξsd, by
        rwa [show majObjQ f δ g A d L_f W_d θ yt zt (penaltySeq β₀ ξ p t) αn xt ξg ξsd = _ from
          funext fun u ↦ majObjQ_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u]⟩) x₀ y₀ z₀
  refine ⟨Nat.rec 0 (fun t _ ↦ Real.sqrt (d (x t)) / modAugNumReal f δ g A h (x t) (y t) (z t)
    (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t)), x, y, z, hx0, hy0, hz0, ?_⟩
  rw [isFADMMQTrajectory_def]; exact fun t ↦ ⟨rfl, (hS t).1, (hS t).2.1, (hS t).2.2⟩

/-- Constructive existence of an `FADMM-D` trajectory on arbitrary complete real inner product
spaces via `HasExactProximalOperators` when `W_d = 0` and `L_f > 0 ∨ A ≠ 0`. -/
theorem exists_fadmmD_trajectory {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_d β₀ ξ θ p χ : ℝ}
    (hf : IsLSmooth f L_f) (hg : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hh : ConvexOn ℝ Set.univ h) {C_h : ℝ} (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularD d C_d 0) (hprox : HasExactProximalOperators δ h)
    (hcurv : 0 < L_f ∨ A ≠ 0) (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    (x₀ : X) (y₀ z₀ : Y) :
    ∃ (x : ℕ → X) (y z : ℕ → Y) (lam : ℕ → ℝ), x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = z₀ ∧
      IsFADMMDTrajectory f δ g A h d L_f 0 β₀ ξ θ p χ x y z lam := by
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  rw [isDenomRegularD_def] at hd; rw [hasExactProximalOperators_def] at hprox
  obtain ⟨x, y, z, hx0, hy0, hz0, hS⟩ := exists_seq_of_xstep hh (continuous_of_lipschitz' hC hlip)
    hsched hβ₀ (P := fun xt yt zt t xn ↦ ∃ ξg ∈ realSubdiff g xt, ∃ ξd ∈ realSubdiff d xt,
      IsMinOn (majObjD f δ g A d L_f 0 θ yt zt (penaltySeq β₀ ξ p t)
        (modAugLagD f δ g A h d xt yt zt (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t))
        xt ξg ξd) Set.univ xn) (fun xt yt zt t ↦ by
      have hβ := penaltySeq_pos hβ₀ hsc.1.le p t
      have hℓ : 0 < curvModulusD A L_f 0 (penaltySeq β₀ ξ p t)
          (modAugLagD f δ g A h d xt yt zt (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t)) := by
        rw [curvModulusD_def, mul_zero, add_zero]
        rcases hcurv with hL | hA
        · linarith [mul_nonneg hβ.le (sq_nonneg ‖A‖)]
        · have := (isLSmooth_iff.1 hf).1; have := norm_pos_iff.2 hA; positivity
      have hc := mul_pos (lt_trans zero_lt_one hsc.2.1) hℓ
      obtain ⟨ξg, hξg⟩ := nonempty_realSubdiff_of_convexOn hg hg_cont xt
      obtain ⟨ξd, hξd⟩ := nonempty_realSubdiff_of_isWeaklyConvex hd.2.2.2
        (continuous_of_lipschitz' hd.1 hd.2.2.1) xt
      obtain ⟨xn, hx⟩ := hprox.2 _ (inv_pos.2 hc) _
      exact ⟨xn, ξg, hξg, ξd, hξd, (isMinOn_majObjD_iff_prox _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hc.ne').2 hx⟩) x₀ y₀ z₀
  refine ⟨x, y, z, fun t ↦ modAugLagD f δ g A h d (x t) (y t) (z t) (penaltySeq β₀ ξ p t)
    (smoothSeq β₀ ξ p χ t), hx0, hy0, hz0, ?_⟩
  rw [isFADMMDTrajectory_def]; exact fun t ↦ ⟨rfl, (hS t).1, (hS t).2.1, (hS t).2.2⟩

/-- Constructive existence of an `FADMM-Q` trajectory on arbitrary complete real inner product
spaces via `HasExactProximalOperators` when `W_d = 0` and `L_f > 0 ∨ A ≠ 0`. -/
theorem exists_fadmmQ_trajectory {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_d β₀ ξ θ p χ : ℝ}
    (hf : IsLSmooth f L_f) (hg : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hh : ConvexOn ℝ Set.univ h) {C_h : ℝ} (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularQ d C_d 0) (hprox : HasExactProximalOperators δ h)
    (hcurv : 0 < L_f ∨ A ≠ 0) (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    (x₀ : X) (y₀ z₀ : Y) :
    ∃ (α : ℕ → ℝ) (x : ℕ → X) (y z : ℕ → Y), x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = z₀ ∧
      IsFADMMQTrajectory f δ g A h d L_f 0 β₀ ξ θ p χ α x y z := by
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  rw [isDenomRegularQ_def] at hd; rw [hasExactProximalOperators_def] at hprox
  obtain ⟨x, y, z, hx0, hy0, hz0, hS⟩ := exists_seq_of_xstep hh (continuous_of_lipschitz' hC hlip)
    hsched hβ₀ (P := fun xt yt zt t xn ↦ ∃ ξg ∈ realSubdiff g xt,
      ∃ ξsd ∈ realSubdiff (fun u ↦ Real.sqrt (d u)) xt,
      IsMinOn (majObjQ f δ g A d L_f 0 θ yt zt (penaltySeq β₀ ξ p t)
        (Real.sqrt (d xt) / modAugNumReal f δ g A h xt yt zt
          (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t)) xt ξg ξsd) Set.univ xn)
    (fun xt yt zt t ↦ by
      have hβ := penaltySeq_pos hβ₀ hsc.1.le p t
      have hℓ : 0 < curvModulusQ A L_f 0 (penaltySeq β₀ ξ p t)
          (Real.sqrt (d xt) / modAugNumReal f δ g A h xt yt zt
            (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t)) := by
        rw [curvModulusQ_def, mul_zero, add_zero]
        rcases hcurv with hL | hA
        · linarith [mul_nonneg hβ.le (sq_nonneg ‖A‖)]
        · have := (isLSmooth_iff.1 hf).1; have := norm_pos_iff.2 hA; positivity
      have hc := mul_pos (lt_trans zero_lt_one hsc.2.1) hℓ
      obtain ⟨ξg, hξg⟩ := nonempty_realSubdiff_of_convexOn hg hg_cont xt
      obtain ⟨ξsd, hξsd⟩ := nonempty_realSubdiff_of_isWeaklyConvex hd.2.2.2
        (continuous_of_lipschitz' hd.1 hd.2.2.1).sqrt xt
      obtain ⟨xn, hx⟩ := hprox.2 _ (inv_pos.2 hc) _
      exact ⟨xn, ξg, hξg, ξsd, hξsd, (isMinOn_majObjQ_iff_prox _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hc.ne').2 hx⟩) x₀ y₀ z₀
  refine ⟨Nat.rec 0 (fun t _ ↦ Real.sqrt (d (x t)) / modAugNumReal f δ g A h (x t) (y t) (z t)
    (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t)), x, y, z, hx0, hy0, hz0, ?_⟩
  rw [isFADMMQTrajectory_def]; exact fun t ↦ ⟨rfl, (hS t).1, (hS t).2.1, (hS t).2.2⟩

end RemarkAndExistence

end Papers.arxiv_2411_07496

end
