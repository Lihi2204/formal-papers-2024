/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Issa, "Weak-strong uniqueness
   principle for Hamilton-Jacobi equations", arXiv:2410.00628v1, https://arxiv.org/abs/2410.00628v1,
   DOI: https://doi.org/10.1090/proc/17426. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import TauCeti.Analysis.Convex.SchauderFixedPoint
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
public import Papers.arxiv_2410_00628.SemiConcaveGrad

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Characteristic Curves of Hamilton–Jacobi Equations

Complete formalization of Section 4 (*Characteristic curves*) of Victor Issa,
*Weak-Strong Uniqueness Principle for Hamilton-Jacobi Equations* (`arXiv:2410.00628`), together
with a formal disproof of the sign typo in the characteristic ODE on line 466 of the source.

1. **Characteristic velocity field and forward/backward flows**: definitions `charField`,
   `charFlow`, and `charFlowInv` for `b(t, x) = -∇ H (∇ g(t, x))`, joint continuity of
   `(t, x) ↦ ∇ g(t, x)` on `[0, T) × ℝ^D` via quadratic paraboloid bounds, global spatial
   Lipschitz and uniform bounds on `charField`, differential and integral characterizations of
   `charFlow`, and forward/backward inverse identities.
2. **Exponential bi-Lipschitz flow and spatial null-set preservation**: global bijectivity and
   `exp(c * t)` bi-Lipschitz estimates (`charFlow_bijective_and_bilipschitz`, via Grönwall
   estimates and Schauder's fixed-point theorem on closed balls), and preservation of
   Lebesgue-null sets under `charFlow H g t` and `charFlowInv H g t`
   (`charFlow_image_ae_null`, `charFlowInv_image_ae_null`).
3. **Space-time flow absolute continuity and straight-line characteristics**: preservation of
   space-time Lebesgue-null sets on `[0, T) × ℝ^D` under `spaceTimeCharInv` and `spaceTimeChar`
   (`spaceTimeCharInv_image_ae_null`, `spaceTimeChar_image_ae_null`), constancy of `∇ g` along
   characteristics when `∇ g` is locally jointly Lipschitz
   (`gradient_charFlow_eq_gradient_initial`),
   and the straight-line formula `charFlow H g t x = x - t • ∇ H (∇ g(0, x))`
   (`charFlow_eq_sub_smul_of_locally_lipschitz`).
4. **Source erratum counterexample**: explicit smooth `1`-dimensional counterexample
   (`erratum_line_466_sign_counterexample`) showing that the reversed ODE sign
   `φ'(t) = -charField H g t (φ t)` written on line 466 of `main.tex` violates both the
   straight-line characteristic identity and the energy-growth inequality along characteristics.

## Main declarations

* `Papers.«arxiv-2410.00628».charField`, `Papers.«arxiv-2410.00628».charField_def`: characteristic
  velocity field `-∇ H (∇ (g t) x)`.
* `Papers.«arxiv-2410.00628».charFlow`, `Papers.«arxiv-2410.00628».charFlow_def`,
  `Papers.«arxiv-2410.00628».charFlow_zero`, `Papers.«arxiv-2410.00628».charFlowInv`,
  `Papers.«arxiv-2410.00628».charFlowInv_def`, `Papers.«arxiv-2410.00628».charFlowInv_zero`:
  forward and backward characteristic flows on `[0, T)`.
* `Papers.«arxiv-2410.00628».continuousOn_gradient_of_lipschitz_grad`,
  `Papers.«arxiv-2410.00628».exists_lipschitz_bound_charField`,
  `Papers.«arxiv-2410.00628».hasDerivAt_charFlow_curve`,
  `Papers.«arxiv-2410.00628».charFlow_eq_integral`,
  `Papers.«arxiv-2410.00628».charFlowInv_charFlow`,
  `Papers.«arxiv-2410.00628».charFlow_charFlowInv`: regularity, ODE characterization, and
  inverse laws for characteristic curves.
* `Papers.«arxiv-2410.00628».charFlow_bijective_and_bilipschitz`: bijectivity and `exp(c * t)`
  bi-Lipschitz bounds for `charFlow H g t` and `charFlowInv H g t`.
* `Papers.«arxiv-2410.00628».charFlow_image_ae_null`,
  `Papers.«arxiv-2410.00628».charFlowInv_image_ae_null`: preservation of Lebesgue-null sets in
  `ℝ^D`.
* `Papers.«arxiv-2410.00628».spaceTimeCharInv`, `Papers.«arxiv-2410.00628».spaceTimeChar`,
  `Papers.«arxiv-2410.00628».spaceTimeCharInv_image_ae_null`,
  `Papers.«arxiv-2410.00628».spaceTimeChar_image_ae_null`: space-time characteristic maps and
  preservation of space-time Lebesgue-null sets on `[0, T) × ℝ^D`.
* `Papers.«arxiv-2410.00628».gradient_charFlow_eq_gradient_initial`,
  `Papers.«arxiv-2410.00628».charFlow_eq_sub_smul_of_locally_lipschitz`: invariance of `∇ g`
  along characteristics and straight-line trajectory formula under local Lipschitz regularity of
  `∇ g`.
* `Papers.«arxiv-2410.00628».erratum_line_466_sign_counterexample`: formal counterexample to the
  sign typo on line 466 of `main.tex`.

## Source correspondence

* `main.tex`, Section 4 (`\label{s.char}`):
  `charField`, `charFlow`, `charFlowInv`; Proposition `\label{p.bilipschitz flow}`
  (`charFlow_bijective_and_bilipschitz`); spatial null-set preservation (`charFlow_image_ae_null`,
  `charFlowInv_image_ae_null`); Proposition `\label{p. space-time flow is absolutely continuous}`
  (`spaceTimeCharInv`, `spaceTimeChar`, `spaceTimeCharInv_image_ae_null`,
  `spaceTimeChar_image_ae_null`); Proposition `\label{p.constant gradient along char}`
  (`gradient_charFlow_eq_gradient_initial`, `charFlow_eq_sub_smul_of_locally_lipschitz`).

## Formalization notes

* Line 466 of `main.tex` defines `b = -∇ H(∇ g)` (line 462) and
  then writes `φ'(t) = -b(t, φ(t))` instead of `φ'(t) = b(t, φ(t)) = -∇ H(∇ g(t, φ(t)))`.
  Every subsequent formula in the paper (line 495, line 671, line 681, and line 736) uses
  `φ'(t) = b(t, φ(t)) = -∇ H(∇ g(t, φ(t)))`. Formalized with the corrected sign and refuted for
  the line-466 sign in `erratum_line_466_sign_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_00628

/-! ### Characteristic field and forward/backward flows -/

/-- Characteristic velocity field `b(t, x) = -∇ H (∇ (g t) x)` on `EuclideanSpace ℝ (Fin D)`. -/
def charField {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  -∇ H (∇ (g t) x)

/-- Definitional unfolding of `charField`. -/
theorem charField_def {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    charField H g t x = -∇ H (∇ (g t) x) := rfl

/-- Forward characteristic flow `X(t, x)` starting at `x` at time `0`, solving
`φ'(s) = charField H g s (φ s)` on `[0, t]`. -/
def charFlow {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  ODE.nonautFlow (charField H g) 0 t 0 x t

/-- Definitional unfolding of `charFlow`. -/
theorem charFlow_def {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    charFlow H g t x = ODE.nonautFlow (charField H g) 0 t 0 x t := rfl

/-- At time `t = 0`, the forward characteristic flow is the identity map. -/
@[simp, grind =]
theorem charFlow_zero {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    charFlow H g 0 x = x :=
  ODE.nonautFlow_init (charField H g) (left_mem_Icc.2 le_rfl) x

/-- Backward characteristic flow `(X^t)⁻¹(y)` flowing backward from time `t` at `y` to time `0`. -/
def charFlowInv {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  ODE.nonautFlow (charField H g) 0 t t y 0

/-- Definitional unfolding of `charFlowInv`. -/
theorem charFlowInv_def {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin D)) :
    charFlowInv H g t y = ODE.nonautFlow (charField H g) 0 t t y 0 := rfl

/-- At time `t = 0`, the backward characteristic flow is the identity map. -/
@[simp, grind =]
theorem charFlowInv_zero {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin D)) :
    charFlowInv H g 0 y = y :=
  ODE.nonautFlow_init (charField H g) (left_mem_Icc.2 le_rfl) y

/-! ### Joint continuity of `∇ g`, Lipschitz bounds for `charField`, and ODE laws -/

private lemma paraboloid_abs_sub_le_of_differentiable_lipschitz_grad {D : ℕ} {L : ℝ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} (hL : 0 ≤ L)
    (hdiff : ∀ x, DifferentiableAt ℝ h x)
    (hlip : ∀ x y, ‖∇ h x - ∇ h y‖ ≤ L * ‖x - y‖)
    (x y : EuclideanSpace ℝ (Fin D)) :
    |h y - h x - ⟪∇ h x, y - x⟫| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  have hlipW : LipschitzWith L.toNNReal (∇ h) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm]
    exact hlip u v
  have hsemi := isSemiConcaveOn_and_isSemiConvexOn_of_lipschitzWith_gradient hdiff hlipW
  rw [Real.coe_toNNReal L hL] at hsemi
  obtain ⟨p₁, hp₁⟩ := TauCeti.isSemiConcaveOn_iff.1 hsemi.1 x (mem_univ x)
  have hp₁_eq : p₁ = ∇ h x :=
    TauCeti.eq_gradient_of_paraboloid (hdiff x) (Eventually.of_forall fun z ↦ hp₁ z (mem_univ z))
  have hupper := hp₁ y (mem_univ y)
  rw [hp₁_eq] at hupper
  obtain ⟨p₂, hp₂⟩ := TauCeti.isSemiConvexOn_iff_exists.1 hsemi.2 x (mem_univ x)
  have hp₂_neg : ∀ z ∈ univ, (-h) z ≤ (-h) x + ⟪-p₂, z - x⟫ + (L / 2) * ‖z - x‖ ^ 2 := by
    intro z hz
    have hz' := hp₂ z hz
    simp only [Pi.neg_apply, inner_neg_left]
    linarith
  have hp₂_eq : -p₂ = ∇ (-h) x :=
    TauCeti.eq_gradient_of_paraboloid (hdiff x).neg
      (Eventually.of_forall fun z ↦ hp₂_neg z (mem_univ z))
  rw [TauCeti.gradient_neg, neg_inj] at hp₂_eq
  have hlower := hp₂ y (mem_univ y)
  rw [hp₂_eq] at hlower
  rw [abs_le]
  constructor <;> linarith

private lemma norm_grad_sub_le_of_paraboloids {D : ℕ} {Kg : ℝ≥0} {L T : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ} (hL : 0 ≤ L)
    (hg_lip : LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    {x : EuclideanSpace ℝ (Fin D)} {p₁ p₂ : EuclideanSpace ℝ (Fin D)}
    (hp₁ : ∀ y, |g t₁ y - g t₁ x - ⟪p₁, y - x⟫| ≤ (L / 2) * ‖y - x‖ ^ 2)
    (hp₂ : ∀ y, |g t₂ y - g t₂ x - ⟪p₂, y - x⟫| ≤ (L / 2) * ‖y - x‖ ^ 2) :
    ‖p₁ - p₂‖ ≤ (2 * (Kg : ℝ) + L) * Real.sqrt |t₁ - t₂| := by
  set v := p₁ - p₂
  rcases eq_or_ne v 0 with hv0 | hv
  · rw [hv0, norm_zero]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  rcases eq_or_ne t₁ t₂ with rfl | htne
  · exfalso
    have hstep : ∀ r : ℝ, 0 < r → r * ‖v‖ ≤ L * r ^ 2 := by
      intro r hr
      set y := x + (r / ‖v‖) • v
      have hyx : y - x = (r / ‖v‖) • v := add_sub_cancel_left x _
      have hyx_norm : ‖y - x‖ = r := by
        rw [hyx, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
      have hyx_inner : ⟪v, y - x⟫ = r * ‖v‖ := by
        rw [hyx, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.2 hv]
      have h1 := (abs_le.1 (hp₁ y)).1
      have h2 := (abs_le.1 (hp₂ y)).2
      have hsub : ⟪v, y - x⟫ = ⟪p₁, y - x⟫ - ⟪p₂, y - x⟫ := inner_sub_left p₁ p₂ (y - x)
      rw [hyx_norm] at h1 h2
      linarith
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    by_cases hL0 : L = 0
    · have h1 := hstep 1 zero_lt_one
      rw [hL0, zero_mul, one_mul] at h1
      linarith
    · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
      have h1 := hstep (‖v‖ / (2 * L)) (by positivity)
      have hcalc : L * (‖v‖ / (2 * L)) ^ 2 = (‖v‖ / (2 * L)) * (‖v‖ / 2) := by
        field_simp
      rw [hcalc] at h1
      have hle := le_of_mul_le_mul_left h1 (by positivity : 0 < ‖v‖ / (2 * L))
      linarith
  · have hdt_pos : 0 < |t₁ - t₂| := abs_pos.2 (sub_ne_zero.2 htne)
    set r := Real.sqrt |t₁ - t₂|
    have hr_pos : 0 < r := Real.sqrt_pos.2 hdt_pos
    have hr_sq : r ^ 2 = |t₁ - t₂| := Real.sq_sqrt hdt_pos.le
    set y := x + (r / ‖v‖) • v
    have hyx : y - x = (r / ‖v‖) • v := add_sub_cancel_left x _
    have hyx_norm : ‖y - x‖ = r := by
      rw [hyx, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
    have hyx_inner : ⟪v, y - x⟫ = r * ‖v‖ := by
      rw [hyx, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.2 hv]
    have h1 := (abs_le.1 (hp₁ y)).1
    have h2 := (abs_le.1 (hp₂ y)).2
    have hsub : ⟪v, y - x⟫ = ⟪p₁, y - x⟫ - ⟪p₂, y - x⟫ := inner_sub_left p₁ p₂ (y - x)
    have hlip_y : |g t₁ y - g t₂ y| ≤ (Kg : ℝ) * |t₁ - t₂| := by
      have hd := hg_lip.dist_le_mul (x := (t₁, y)) (y := (t₂, y))
        ⟨ht₁, mem_univ y⟩ ⟨ht₂, mem_univ y⟩
      simpa [Real.dist_eq, Prod.dist_eq, max_eq_left (dist_nonneg : 0 ≤ dist t₁ t₂)] using hd
    have hlip_x : |g t₁ x - g t₂ x| ≤ (Kg : ℝ) * |t₁ - t₂| := by
      have hd := hg_lip.dist_le_mul (x := (t₁, x)) (y := (t₂, x))
        ⟨ht₁, mem_univ x⟩ ⟨ht₂, mem_univ x⟩
      simpa [Real.dist_eq, Prod.dist_eq, max_eq_left (dist_nonneg : 0 ≤ dist t₁ t₂)] using hd
    have hy_ub : g t₁ y - g t₂ y ≤ (Kg : ℝ) * |t₁ - t₂| := (le_abs_self _).trans hlip_y
    have hx_lb : -((Kg : ℝ) * |t₁ - t₂|) ≤ g t₁ x - g t₂ x :=
      (neg_le_neg hlip_x).trans (neg_abs_le _)
    rw [hyx_norm] at h1 h2
    have hmul : r * ‖v‖ ≤ r * ((2 * (Kg : ℝ) + L) * r) := by
      calc r * ‖v‖ = ⟪v, y - x⟫ := hyx_inner.symm
        _ ≤ (g t₁ y - g t₂ y) - (g t₁ x - g t₂ x) + L * r ^ 2 := by linarith
        _ ≤ 2 * (Kg : ℝ) * |t₁ - t₂| + L * r ^ 2 := by linarith
        _ = 2 * (Kg : ℝ) * r ^ 2 + L * r ^ 2 := by rw [hr_sq]
        _ = r * ((2 * (Kg : ℝ) + L) * r) := by ring
    exact le_of_mul_le_mul_left hmul hr_pos

private lemma paraboloid_Ico_of_lipschitz_grad {D : ℕ} {T : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ} (hT : 0 < T)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖) :
    ∃ (Kg : ℝ≥0) (L : ℝ), 0 ≤ L ∧
      LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ (g t) x) ∧
      (∀ t ∈ Set.Ico 0 T, ∀ x y,
        |g t y - g t x - ⟪∇ (g t) x, y - x⟫| ≤ (L / 2) * ‖y - x‖ ^ 2) := by
  obtain ⟨Kg, hKg⟩ := hg_lip
  obtain ⟨L, hL, hLgrad⟩ := hg_grad_lip
  have hdiff_Ioo : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (g t) x := fun t ht x ↦
    (hg_diff t ht x).comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hpar_Ioo : ∀ t ∈ Set.Ioo 0 T, ∀ x y,
      |g t y - g t x - ⟪∇ (g t) x, y - x⟫| ≤ (L / 2) * ‖y - x‖ ^ 2 := fun t ht x y ↦
    paraboloid_abs_sub_le_of_differentiable_lipschitz_grad hL (hdiff_Ioo t ht)
      (hLgrad t (Ioo_subset_Ico_self ht)) x y
  have hzero : ∀ x, DifferentiableAt ℝ (g 0) x ∧
      ∀ y, |g 0 y - g 0 x - ⟪∇ (g 0) x, y - x⟫| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
    intro x
    let τ : ℕ → ℝ := fun n ↦ T / ((n : ℝ) + 2)
    have hτ_mem : ∀ n : ℕ, τ n ∈ Set.Ioo 0 T := fun n ↦ by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨div_pos hT (by positivity), div_lt_self hT (by linarith)⟩
    have hτ_tendsto : Tendsto τ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcauchy : CauchySeq (fun n ↦ ∇ (g (τ n)) x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hlim_zero : Tendsto (fun n : ℕ ↦ (2 * (Kg : ℝ) + L) * Real.sqrt |τ n - 0|)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt |τ n - 0|) atTop (𝓝 0) := by
          have hcont : Continuous (fun r : ℝ ↦ Real.sqrt |r - 0|) :=
            Real.continuous_sqrt.comp (continuous_abs.comp (continuous_id.sub continuous_const))
          have hcomp : Tendsto (fun n : ℕ ↦ Real.sqrt |τ n - 0|) atTop
              (𝓝 (Real.sqrt |0 - 0|)) := (hcont.tendsto 0).comp hτ_tendsto
          simpa [sub_zero, abs_zero, Real.sqrt_zero] using hcomp
        simpa using h1.const_mul (2 * (Kg : ℝ) + L)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim_zero (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn := norm_grad_sub_le_of_paraboloids hL hKg (Ioo_subset_Icc_self (hτ_mem m))
        (Ioo_subset_Icc_self (hτ_mem n)) (hpar_Ioo (τ m) (hτ_mem m) x)
        (hpar_Ioo (τ n) (hτ_mem n) x)
      have htri : |τ m - τ n| ≤ |τ m - 0| + |τ n - 0| := by
        simpa using abs_sub_le (τ m) 0 (τ n)
      have hsqrt : Real.sqrt |τ m - τ n| ≤ Real.sqrt |τ m - 0| + Real.sqrt |τ n - 0| := by
        nlinarith [Real.sq_sqrt (abs_nonneg (τ m - τ n)), Real.sq_sqrt (abs_nonneg (τ m - 0)),
          Real.sq_sqrt (abs_nonneg (τ n - 0)), Real.sqrt_nonneg |τ m - τ n|,
          Real.sqrt_nonneg |τ m - 0|, Real.sqrt_nonneg |τ n - 0|, htri]
      have hm_lt : (2 * (Kg : ℝ) + L) * Real.sqrt |τ m - 0| < ε / 2 := by
        have := hN m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact this
      have hn_lt : (2 * (Kg : ℝ) + L) * Real.sqrt |τ n - 0| < ε / 2 := by
        have := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact this
      rw [dist_eq_norm]
      calc ‖∇ (g (τ m)) x - ∇ (g (τ n)) x‖
        _ ≤ (2 * (Kg : ℝ) + L) * Real.sqrt |τ m - τ n| := hmn
        _ ≤ (2 * (Kg : ℝ) + L) * (Real.sqrt |τ m - 0| + Real.sqrt |τ n - 0|) :=
            mul_le_mul_of_nonneg_left hsqrt (by positivity)
        _ = (2 * (Kg : ℝ) + L) * Real.sqrt |τ m - 0| +
            (2 * (Kg : ℝ) + L) * Real.sqrt |τ n - 0| := by ring
        _ < ε := by linarith
    obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hp_par : ∀ y, |g 0 y - g 0 x - ⟪p, y - x⟫| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
      intro y
      have hcont_g : ∀ z, Tendsto (fun n ↦ g (τ n) z) atTop (𝓝 (g 0 z)) := fun z ↦ by
        have hc : ContinuousOn (fun t ↦ g t z) (Set.Icc 0 T) :=
          hKg.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            fun t ht ↦ ⟨ht, mem_univ z⟩
        exact (hc 0 (left_mem_Icc.2 hT.le)).tendsto.comp
          (tendsto_nhdsWithin_iff.2
            ⟨hτ_tendsto, Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hτ_mem n)⟩)
      have hlim_lhs : Tendsto (fun n ↦ |g (τ n) y - g (τ n) x - ⟪∇ (g (τ n)) x, y - x⟫|)
          atTop (𝓝 |g 0 y - g 0 x - ⟪p, y - x⟫|) :=
        (((hcont_g y).sub (hcont_g x)).sub (hp_lim.inner tendsto_const_nhds)).abs
      exact le_of_tendsto' hlim_lhs fun n ↦ hpar_Ioo (τ n) (hτ_mem n) x y
    have hgrad0 : HasGradientAt (g 0) p x := by
      rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      by_cases hL0 : L = 0
      · filter_upwards with h
        have h0 := hp_par (x + h)
        rw [add_sub_cancel_left, hL0, zero_div, zero_mul] at h0
        have h0' : g 0 (x + h) - g 0 x - ⟪p, h⟫ = 0 := abs_nonpos_iff.1 h0
        simp only [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply, h0', abs_zero]
        exact mul_nonneg hc.le (norm_nonneg h)
      · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin D))
          (by positivity : 0 < 2 * c / L)] with h hh
        rw [mem_ball_zero_iff] at hh
        have h0 := hp_par (x + h)
        rw [add_sub_cancel_left] at h0
        simp only [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply]
        calc |g 0 (x + h) - g 0 x - ⟪p, h⟫|
          _ ≤ (L / 2) * ‖h‖ ^ 2 := h0
          _ = ((L / 2) * ‖h‖) * ‖h‖ := by ring
          _ ≤ c * ‖h‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
              have : ‖h‖ < 2 * c / L := hh
              rw [lt_div_iff₀ hL_pos] at this
              linarith
    have hp_eq : p = ∇ (g 0) x := hgrad0.gradient.symm
    refine ⟨hgrad0.differentiableAt, fun y ↦ ?_⟩
    rw [← hp_eq]
    exact hp_par y
  refine ⟨Kg, L, hL, hKg, fun t ht x ↦ ?_, fun t ht x y ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact (hzero x).1
    · exact hdiff_Ioo t ⟨ht0, ht.2⟩ x
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact (hzero x).2 y
    · exact hpar_Ioo t ⟨ht0, ht.2⟩ x y

/-- Joint continuity of `(t, x) ↦ ∇ (g t) x` on `[0, T) × ℝ^D` for a jointly Lipschitz
function `g` that is differentiable on `(0, T) × ℝ^D` with uniformly spatial-Lipschitz
gradient on `[0, T)`. -/
theorem continuousOn_gradient_of_lipschitz_grad {D : ℕ} {T : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ} (hT : 0 < T)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin D) ↦ ∇ (g p.1) p.2)
      (Set.Ico 0 T ×ˢ Set.univ) := by
  obtain ⟨Kg, L, hL, hKg, _, hpar⟩ := paraboloid_Ico_of_lipschitz_grad hT hg_lip hg_diff hg_grad_lip
  obtain ⟨L', _, hLgrad⟩ := hg_grad_lip
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  set C₁ : ℝ := 2 * (Kg : ℝ) + L + 1
  have hC₁ : 0 < C₁ := by positivity
  set δ₁ : ℝ := ε / (2 * (L' + 1))
  set δ₂ : ℝ := (ε / (2 * C₁)) ^ 2
  refine ⟨min δ₁ δ₂, lt_min (by positivity) (by positivity), fun q hq hdist ↦ ?_⟩
  have hq_t : |q.1 - p.1| < δ₂ := by
    have h1 : dist q.1 p.1 ≤ dist q p := le_max_left _ _
    rw [Real.dist_eq] at h1
    exact h1.trans_lt (hdist.trans_le (min_le_right _ _))
  have hq_x : ‖q.2 - p.2‖ < δ₁ := by
    have h2 : dist q.2 p.2 ≤ dist q p := le_max_right _ _
    rw [dist_eq_norm] at h2
    exact h2.trans_lt (hdist.trans_le (min_le_left _ _))
  have ht_bound : ‖∇ (g q.1) p.2 - ∇ (g p.1) p.2‖ ≤
      (2 * (Kg : ℝ) + L) * Real.sqrt |q.1 - p.1| :=
    norm_grad_sub_le_of_paraboloids hL hKg (Ico_subset_Icc_self hq.1) (Ico_subset_Icc_self hp.1)
      (hpar q.1 hq.1 p.2) (hpar p.1 hp.1 p.2)
  have hx_bound : ‖∇ (g q.1) q.2 - ∇ (g q.1) p.2‖ ≤ L' * ‖q.2 - p.2‖ :=
    hLgrad q.1 hq.1 q.2 p.2
  have hsqrt_lt : Real.sqrt |q.1 - p.1| < ε / (2 * C₁) := by
    calc Real.sqrt |q.1 - p.1| < Real.sqrt δ₂ := Real.sqrt_lt_sqrt (abs_nonneg _) hq_t
      _ = ε / (2 * C₁) := Real.sqrt_sq (by positivity)
  rw [dist_eq_norm]
  calc ‖∇ (g q.1) q.2 - ∇ (g p.1) p.2‖
    _ ≤ ‖∇ (g q.1) q.2 - ∇ (g q.1) p.2‖ + ‖∇ (g q.1) p.2 - ∇ (g p.1) p.2‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L' * ‖q.2 - p.2‖ + (2 * (Kg : ℝ) + L) * Real.sqrt |q.1 - p.1| :=
        add_le_add hx_bound ht_bound
    _ ≤ (L' + 1) * ‖q.2 - p.2‖ + C₁ * Real.sqrt |q.1 - p.1| := by
        gcongr <;> linarith
    _ < (L' + 1) * δ₁ + C₁ * (ε / (2 * C₁)) := by
        gcongr
    _ = ε := by
        dsimp [δ₁]
        field_simp
        ring

/-- Existence of a positive spatial Lipschitz constant `C` and a uniform norm bound `M ≥ 0`
for `charField H g` on `[0, T) × ℝ^D`. -/
theorem exists_lipschitz_bound_charField {D : ℕ} {T : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖) :
    ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧
      (∀ t ∈ Set.Ico 0 T, ∀ x y, ‖charField H g t x - charField H g t y‖ ≤ C * ‖x - y‖) ∧
      (∀ t ∈ Set.Ico 0 T, ∀ x, ‖charField H g t x‖ ≤ M) := by
  obtain ⟨Kg, _, _, hKg, _, _⟩ :=
    paraboloid_Ico_of_lipschitz_grad hT hg_lip hg_diff hg_grad_lip
  obtain ⟨L, _, hLgrad⟩ := hg_grad_lip
  have hgrad_mem : ∀ t ∈ Set.Ico 0 T, ∀ x,
      ∇ (g t) x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) (Kg : ℝ) := by
    intro t ht x
    rw [mem_closedBall_zero_iff, TauCeti.norm_gradient_eq_norm_fderiv]
    have hgt_lip : LipschitzWith Kg (g t) := by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      have hd := hKg.dist_le_mul (x := (t, u)) (y := (t, v))
        ⟨Ico_subset_Icc_self ht, mem_univ u⟩ ⟨Ico_subset_Icc_self ht, mem_univ v⟩
      simpa [Prod.dist_eq] using hd
    exact norm_fderiv_le_of_lipschitz ℝ hgt_lip
  set K₀ : Set (EuclideanSpace ℝ (Fin D)) := Metric.closedBall 0 (Kg : ℝ)
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall 0 (Kg : ℝ)
  have hK₀_ne : K₀.Nonempty := nonempty_closedBall.2 Kg.coe_nonneg
  have hgradH_cont : Continuous (∇ H) := hH.continuous_gradient (by decide)
  obtain ⟨pM, _, hpM_max⟩ := hK₀_comp.exists_isMaxOn hK₀_ne hgradH_cont.norm.continuousOn
  have hgradH_c1 : ContDiff ℝ 1 (∇ H) := hH.gradient_right (m := 1) le_rfl
  have hfderiv_cont : Continuous (fderiv ℝ (∇ H)) := hgradH_c1.continuous_fderiv one_ne_zero
  obtain ⟨pC, _, hpC_max⟩ :=
    hK₀_comp.exists_isMaxOn hK₀_ne hfderiv_cont.norm.continuousOn
  set M : ℝ := ‖∇ H pM‖
  set CH : ℝ := ‖fderiv ℝ (∇ H) pC‖
  set C : ℝ := CH * L + 1
  refine ⟨C, M, by positivity, norm_nonneg _, fun t ht x y ↦ ?_, fun t ht x ↦ ?_⟩
  · have hlipH : ∀ p ∈ K₀, ∀ q ∈ K₀, ‖∇ H p - ∇ H q‖ ≤ CH * ‖p - q‖ := fun p hp q hq ↦
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin D))
        (Kg : ℝ)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hgradH_c1.differentiable one_ne_zero z)) (fun z hz ↦ hpC_max hz) hq hp
    calc ‖charField H g t x - charField H g t y‖
      _ = ‖∇ H (∇ (g t) x) - ∇ H (∇ (g t) y)‖ := by
          rw [charField_def, charField_def, neg_sub_neg, norm_sub_rev]
      _ ≤ CH * ‖∇ (g t) x - ∇ (g t) y‖ :=
          hlipH _ (hgrad_mem t ht x) _ (hgrad_mem t ht y)
      _ ≤ CH * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hLgrad t ht x y) (norm_nonneg _)
      _ ≤ C * ‖x - y‖ := by
          dsimp [C]
          nlinarith [norm_nonneg (x - y)]
  · rw [charField_def, norm_neg]
    exact hpM_max (hgrad_mem t ht x)

private lemma continuousOn_charField_Icc {D : ℕ} {T b : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (hb : b < T) :
    ContinuousOn (Function.uncurry (charField H g)) (Set.Icc 0 b ×ˢ Set.univ) := by
  have hsub : Set.Icc 0 b ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin D))) ⊆
      Set.Ico 0 T ×ˢ Set.univ := fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans_lt hb⟩, mem_univ _⟩
  have hgrad_cont :=
    (continuousOn_gradient_of_lipschitz_grad hT hg_lip hg_diff hg_grad_lip).mono hsub
  have hgradH_cont : Continuous (fun v : EuclideanSpace ℝ (Fin D) ↦ -∇ H v) :=
    (hH.continuous_gradient (by decide)).neg
  exact hgradH_cont.comp_continuousOn hgrad_cont

private lemma exists_charField_Icc_regularity {D : ℕ} {T b : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (hb : b < T) :
    ∃ C : ℝ,
      ContinuousOn (Function.uncurry (charField H g)) (Set.Icc 0 b ×ˢ Set.univ) ∧
      ∀ r ∈ Set.Icc 0 b, ∀ u v, ‖charField H g r u - charField H g r v‖ ≤ C * ‖u - v‖ := by
  obtain ⟨C, _, _, _, hClip, _⟩ :=
    exists_lipschitz_bound_charField hT hH hg_lip hg_diff hg_grad_lip
  exact ⟨C, continuousOn_charField_Icc hT hH hg_lip hg_diff hg_grad_lip hb,
    fun r hr ↦ hClip r ⟨hr.1, hr.2.trans_lt hb⟩⟩

private lemma charFlow_eq_nonautFlow_of_le {D : ℕ} {T t₀ τ : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (ht₀ : t₀ ∈ Set.Ico 0 T) (hτ : τ ∈ Set.Icc 0 t₀) (x : EuclideanSpace ℝ (Fin D)) :
    charFlow H g τ x = ODE.nonautFlow (charField H g) 0 t₀ 0 x τ := by
  obtain ⟨C, hcont_t₀, hlip_t₀⟩ :=
    exists_charField_Icc_regularity hT hH hg_lip hg_diff hg_grad_lip ht₀.2
  have hsub : Set.Icc 0 τ ⊆ Set.Icc 0 t₀ := Icc_subset_Icc_right hτ.2
  have hcont_τ := hcont_t₀.mono (prod_mono_left hsub)
  have hlip_τ : ∀ s ∈ Set.Icc 0 τ, ∀ u v,
      ‖charField H g s u - charField H g s v‖ ≤ C * ‖u - v‖ := fun s hs ↦ hlip_t₀ s (hsub hs)
  rw [charFlow_def]
  exact (ODE.eq_nonautFlow_of_hasDerivAt (left_mem_Icc.2 hτ.1) hcont_τ hlip_τ
    ((ODE.continuousOn_nonautFlow (left_mem_Icc.2 ht₀.1) hcont_t₀ hlip_t₀ x).mono hsub)
    (ODE.nonautFlow_init (charField H g) (left_mem_Icc.2 ht₀.1) x)
    (fun s hs ↦ ODE.hasDerivAt_nonautFlow (left_mem_Icc.2 ht₀.1) hcont_t₀ hlip_t₀ x
      ⟨hs.1, hs.2.trans_le hτ.2⟩)
    (right_mem_Icc.2 hτ.1)).symm

/-- Interior time differentiability of the characteristic curve `τ ↦ charFlow H g τ x` on
`(0, t₀)` for `t₀ ∈ [0, T)`. -/
theorem hasDerivAt_charFlow_curve {D : ℕ} {T t₀ s : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (ht₀ : t₀ ∈ Set.Ico 0 T) (hs : s ∈ Set.Ioo 0 t₀) (x : EuclideanSpace ℝ (Fin D)) :
    HasDerivAt (fun τ ↦ charFlow H g τ x) (charField H g s (charFlow H g s x)) s := by
  obtain ⟨_, hcont_t₀, hlip_t₀⟩ :=
    exists_charField_Icc_regularity hT hH hg_lip hg_diff hg_grad_lip ht₀.2
  have hderiv := ODE.hasDerivAt_nonautFlow (left_mem_Icc.2 ht₀.1) hcont_t₀ hlip_t₀ x hs
  rw [← charFlow_eq_nonautFlow_of_le hT hH hg_lip hg_diff hg_grad_lip ht₀
    (Ioo_subset_Icc_self hs) x] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with τ hτ
  exact charFlow_eq_nonautFlow_of_le hT hH hg_lip hg_diff hg_grad_lip ht₀ (Ioo_subset_Icc_self hτ) x

/-- Picard integral representation of `charFlow H g t x` for `t ∈ [0, T)`. -/
theorem charFlow_eq_integral {D : ℕ} {T t : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (ht : t ∈ Set.Ico 0 T) (x : EuclideanSpace ℝ (Fin D)) :
    charFlow H g t x = x + ∫ s in (0 : ℝ)..t, charField H g s (charFlow H g s x) := by
  obtain ⟨_, hcont_t, hlip_t⟩ :=
    exists_charField_Icc_regularity hT hH hg_lip hg_diff hg_grad_lip ht.2
  rw [charFlow_def, ODE.nonautFlow_eq_integral (left_mem_Icc.2 ht.1) hcont_t hlip_t x
    (right_mem_Icc.2 ht.1)]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  rw [charFlow_eq_nonautFlow_of_le hT hH hg_lip hg_diff hg_grad_lip ht hs x]

/-- Left inverse property `charFlowInv H g t (charFlow H g t x) = x` for `t ∈ [0, T)`. -/
theorem charFlowInv_charFlow {D : ℕ} {T t : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (ht : t ∈ Set.Ico 0 T) (x : EuclideanSpace ℝ (Fin D)) :
    charFlowInv H g t (charFlow H g t x) = x := by
  obtain ⟨_, hcont_t, hlip_t⟩ :=
    exists_charField_Icc_regularity hT hH hg_lip hg_diff hg_grad_lip ht.2
  rw [charFlowInv_def, charFlow_def]
  exact ODE.nonautFlow_inv (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) hcont_t hlip_t x

/-- Right inverse property `charFlow H g t (charFlowInv H g t y) = y` for `t ∈ [0, T)`. -/
theorem charFlow_charFlowInv {D : ℕ} {T t : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (ht : t ∈ Set.Ico 0 T) (y : EuclideanSpace ℝ (Fin D)) :
    charFlow H g t (charFlowInv H g t y) = y := by
  obtain ⟨_, hcont_t, hlip_t⟩ :=
    exists_charField_Icc_regularity hT hH hg_lip hg_diff hg_grad_lip ht.2
  rw [charFlow_def, charFlowInv_def]
  exact ODE.nonautFlow_inv (right_mem_Icc.2 ht.1) (left_mem_Icc.2 ht.1) hcont_t hlip_t y

/-! ### Joint continuity of forward/backward flows and exponential bi-Lipschitz estimates -/

private lemma continuousOn_charFlow_and_inv {D : ℕ} {T : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin D) ↦ charFlow H g p.1 p.2)
      (Set.Ico 0 T ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin D) ↦ charFlowInv H g p.1 p.2)
      (Set.Ico 0 T ×ˢ Set.univ) := by
  obtain ⟨C, _, hC, _, hClip, _⟩ :=
    exists_lipschitz_bound_charField hT hH hg_lip hg_diff hg_grad_lip
  have hfwd : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin D) ↦ charFlow H g p.1 p.2)
      (Set.Ico 0 T ×ˢ Set.univ) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    set b : ℝ := (p.1 + T) / 2
    have hpb : p.1 < b := by dsimp [b]; linarith [hp.1.2]
    have hbT : b < T := by dsimp [b]; linarith [hp.1.2]
    have hb_mem : b ∈ Set.Ico 0 T := ⟨by dsimp [b]; linarith [hp.1.1, hT], hbT⟩
    have hcont_b := continuousOn_charField_Icc hT hH hg_lip hg_diff hg_grad_lip hbT
    have hlip_b : ∀ r ∈ Set.Icc 0 b, ∀ u v,
        ‖charField H g r u - charField H g r v‖ ≤ C * ‖u - v‖ := fun r hr ↦
      hClip r ⟨hr.1, hr.2.trans_lt hbT⟩
    have hcurve : ContinuousOn (fun t ↦ ODE.nonautFlow (charField H g) 0 b 0 p.2 t) (Set.Icc 0 b) :=
      ODE.continuousOn_nonautFlow (left_mem_Icc.2 (by linarith [hp.1.1])) hcont_b hlip_b p.2
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousOn_iff.1 hcurve p.1 ⟨hp.1.1, hpb.le⟩
      (ε / 2) (half_pos hε)
    set δ₂ : ℝ := (ε / 2) / Real.exp (C * b)
    refine ⟨min (min (b - p.1) δ₁) δ₂,
      lt_min (lt_min (sub_pos.2 hpb) hδ₁) (by positivity), fun q hq hdist ↦ ?_⟩
    have hqt_lt_b : q.1 < b := by
      have h1 : |q.1 - p.1| < b - p.1 :=
        (le_max_left _ _).trans_lt (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      linarith [(abs_lt.1 h1).2]
    have hq_Icc : q.1 ∈ Set.Icc 0 b := ⟨hq.1.1, hqt_lt_b.le⟩
    have h1 : dist (ODE.nonautFlow (charField H g) 0 b 0 p.2 q.1)
        (ODE.nonautFlow (charField H g) 0 b 0 p.2 p.1) < ε / 2 :=
      hδ₁_spec q.1 hq_Icc ((le_max_left _ _).trans_lt
        (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
    have h2 : dist (ODE.nonautFlow (charField H g) 0 b 0 q.2 q.1)
        (ODE.nonautFlow (charField H g) 0 b 0 p.2 q.1) < ε / 2 := by
      have hd := ODE.dist_nonautFlow_self_le (left_mem_Icc.2 (by linarith [hp.1.1])) hq_Icc
        hcont_b hlip_b q.2 p.2
      rw [sub_zero, abs_of_nonneg hq.1.1] at hd
      have hexp_le : Real.exp (C * q.1) ≤ Real.exp (C * b) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hqt_lt_b.le hC.le)
      have hdist_x : dist q.2 p.2 < δ₂ :=
        (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
      calc dist (ODE.nonautFlow (charField H g) 0 b 0 q.2 q.1)
            (ODE.nonautFlow (charField H g) 0 b 0 p.2 q.1)
        _ ≤ dist q.2 p.2 * Real.exp (C * q.1) := hd
        _ ≤ dist q.2 p.2 * Real.exp (C * b) :=
            mul_le_mul_of_nonneg_left hexp_le dist_nonneg
        _ < δ₂ * Real.exp (C * b) :=
            mul_lt_mul_of_pos_right hdist_x (Real.exp_pos _)
        _ = ε / 2 := div_mul_cancel₀ _ (Real.exp_pos _).ne'
    rw [charFlow_eq_nonautFlow_of_le hT hH hg_lip hg_diff hg_grad_lip hb_mem hq_Icc q.2,
      charFlow_eq_nonautFlow_of_le hT hH hg_lip hg_diff hg_grad_lip hb_mem ⟨hp.1.1, hpb.le⟩ p.2]
    exact (dist_triangle _ (ODE.nonautFlow (charField H g) 0 b 0 p.2 q.1) _).trans_lt
      ((add_lt_add h2 h1).trans_eq (add_halves ε))
  refine ⟨hfwd, ?_⟩
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  set z : EuclideanSpace ℝ (Fin D) := charFlowInv H g p.1 p.2
  have hcont_z : ContinuousOn (fun t ↦ charFlow H g t z) (Set.Ico 0 T) :=
    hfwd.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, mem_univ z⟩
  have hbound : Real.exp (C * T) > 0 := Real.exp_pos _
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousOn_iff.1 hcont_z p.1 hp.1
    (ε / (2 * Real.exp (C * T))) (by positivity)
  set δ₂ : ℝ := ε / (2 * Real.exp (C * T))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun q hq hdist ↦ ?_⟩
  have hqt : dist q.1 p.1 < δ₁ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hqx : dist q.2 p.2 < δ₂ := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hflow_z : dist (charFlow H g q.1 z) p.2 < ε / (2 * Real.exp (C * T)) := by
    have hz_eq : charFlow H g p.1 z = p.2 :=
      charFlow_charFlowInv hT hH hg_lip hg_diff hg_grad_lip hp.1 p.2
    simpa only [hz_eq] using hδ₁_spec q.1 hq.1 hqt
  have hcont_q := continuousOn_charField_Icc hT hH hg_lip hg_diff hg_grad_lip hq.1.2
  have hlip_q : ∀ r ∈ Set.Icc 0 q.1, ∀ u v,
      ‖charField H g r u - charField H g r v‖ ≤ C * ‖u - v‖ := fun r hr ↦
    hClip r ⟨hr.1, hr.2.trans_lt hq.1.2⟩
  have hback := ODE.dist_nonautFlow_self_le (right_mem_Icc.2 hq.1.1) (left_mem_Icc.2 hq.1.1)
    hcont_q hlip_q q.2 (charFlow H g q.1 z)
  rw [zero_sub, abs_neg, abs_of_nonneg hq.1.1] at hback
  rw [← charFlowInv_def, ← charFlowInv_def,
    charFlowInv_charFlow hT hH hg_lip hg_diff hg_grad_lip hq.1 z] at hback
  have hexp_le : Real.exp (C * q.1) ≤ Real.exp (C * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hq.1.2.le hC.le)
  have htri : dist q.2 (charFlow H g q.1 z) < ε / Real.exp (C * T) := by
    calc dist q.2 (charFlow H g q.1 z)
      _ ≤ dist q.2 p.2 + dist p.2 (charFlow H g q.1 z) := dist_triangle _ _ _
      _ = dist q.2 p.2 + dist (charFlow H g q.1 z) p.2 := by rw [dist_comm p.2]
      _ < δ₂ + ε / (2 * Real.exp (C * T)) := add_lt_add hqx hflow_z
      _ = ε / Real.exp (C * T) := by dsimp [δ₂]; ring
  calc dist (charFlowInv H g q.1 q.2) z
    _ ≤ dist q.2 (charFlow H g q.1 z) * Real.exp (C * q.1) := hback
    _ ≤ dist q.2 (charFlow H g q.1 z) * Real.exp (C * T) :=
        mul_le_mul_of_nonneg_left hexp_le dist_nonneg
    _ < (ε / Real.exp (C * T)) * Real.exp (C * T) :=
        mul_lt_mul_of_pos_right htri hbound
    _ = ε := div_mul_cancel₀ _ hbound.ne'

private lemma surjective_of_continuous_dist_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {f : E → E} {R : ℝ} (hR : 0 ≤ R)
    (hf : Continuous f) (hdist : ∀ x, dist (f x) x ≤ R) :
    Function.Surjective f := by
  intro y
  set B : Set E := Metric.closedBall y R
  have hmaps : MapsTo (fun x ↦ y + x - f x) B B := by
    intro x _
    rw [mem_closedBall, dist_eq_norm,
      show y + x - f x - y = -(f x - x) by module, norm_neg, ← dist_eq_norm]
    exact hdist x
  have hφ_cont : Continuous (fun x ↦ y + x - f x) :=
    (continuous_const.add continuous_id).sub hf
  let Φ : C(B, B) := ⟨fun x ↦ ⟨y + (x : E) - f x, hmaps x.2⟩,
    (hφ_cont.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨x_star, hx_fix⟩ := TauCeti.schauderFixedPoint_compactConvex
    (isCompact_closedBall y R) (convex_closedBall y R) (nonempty_closedBall.2 hR) Φ
  have hx_eq : y + (x_star : E) - f x_star = x_star := congrArg Subtype.val hx_fix
  refine ⟨x_star, ?_⟩
  calc f x_star = (x_star : E) + f x_star - (x_star : E) := by module
    _ = (y + (x_star : E) - f x_star) + f x_star - (x_star : E) := by rw [hx_eq]
    _ = y := by module

private lemma norm_nonautFlow_sub_le_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b : ℝ → E → E} {t s₁ s₂ M C : ℝ}
    (ht : 0 ≤ t)
    (hcont : ContinuousOn (Function.uncurry b) (Set.Icc 0 t ×ˢ Set.univ))
    (hlip : ∀ r ∈ Set.Icc 0 t, ∀ u v, ‖b r u - b r v‖ ≤ C * ‖u - v‖)
    (hMbdd : ∀ r ∈ Set.Icc 0 t, ∀ z, ‖b r z‖ ≤ M)
    (hs₁ : s₁ ∈ Set.Icc 0 t) (hs₂ : s₂ ∈ Set.Icc 0 t) (hle : s₁ ≤ s₂) (x : E) :
    ‖ODE.nonautFlow b 0 t 0 x s₂ - ODE.nonautFlow b 0 t 0 x s₁‖ ≤ M * |s₂ - s₁| := by
  have hφ_cont : ContinuousOn (ODE.nonautFlow b 0 t 0 x) (Set.Icc s₁ s₂) :=
    (ODE.continuousOn_nonautFlow (left_mem_Icc.2 ht) hcont hlip x).mono
      (Icc_subset_Icc hs₁.1 hs₂.2)
  have hint_cont : ContinuousOn (fun s ↦ b s (ODE.nonautFlow b 0 t 0 x s)) (Set.Icc s₁ s₂) :=
    hcont.comp (continuousOn_id.prodMk hφ_cont)
      fun s hs ↦ ⟨Icc_subset_Icc hs₁.1 hs₂.2 hs, mem_univ _⟩
  have hint_int : IntervalIntegrable (fun s ↦ b s (ODE.nonautFlow b 0 t 0 x s)) volume s₁ s₂ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    exact hint_cont.integrableOn_Icc
  have hftc : ∫ s in s₁..s₂, b s (ODE.nonautFlow b 0 t 0 x s) =
      ODE.nonautFlow b 0 t 0 x s₂ - ODE.nonautFlow b 0 t 0 x s₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hφ_cont
      (fun s hs ↦ ODE.hasDerivAt_nonautFlow (left_mem_Icc.2 ht) hcont hlip x
        ⟨lt_of_le_of_lt hs₁.1 hs.1, lt_of_lt_of_le hs.2 hs₂.2⟩)
      hint_int
  rw [← hftc]
  calc ‖∫ s in s₁..s₂, b s (ODE.nonautFlow b 0 t 0 x s)‖
    _ ≤ ∫ _s in s₁..s₂, M :=
        intervalIntegral.norm_integral_le_of_norm_le hle
          (Eventually.of_forall fun s hs ↦
            hMbdd s ⟨hs₁.1.trans hs.1.le, hs.2.trans hs₂.2⟩ _)
          intervalIntegrable_const
    _ = M * |s₂ - s₁| := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          abs_of_nonneg (sub_nonneg.2 hle), mul_comm]

private lemma norm_charFlow_sub_le_of_le {D : ℕ} {T t s₁ s₂ M : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ τ ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (τ, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ τ ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g τ) x - ∇ (g τ) y‖ ≤ L * ‖x - y‖)
    (hMbdd : ∀ τ ∈ Set.Ico 0 T, ∀ z, ‖charField H g τ z‖ ≤ M)
    (ht : t ∈ Set.Ico 0 T) (hs₁ : s₁ ∈ Set.Icc 0 t) (hs₂ : s₂ ∈ Set.Icc 0 t)
    (hle : s₁ ≤ s₂) (x : EuclideanSpace ℝ (Fin D)) :
    ‖charFlow H g s₂ x - charFlow H g s₁ x‖ ≤ M * |s₂ - s₁| := by
  obtain ⟨_, hcont_t, hlip_t⟩ :=
    exists_charField_Icc_regularity hT hH hg_lip hg_diff hg_grad_lip ht.2
  rw [charFlow_eq_nonautFlow_of_le hT hH hg_lip hg_diff hg_grad_lip ht hs₂ x,
    charFlow_eq_nonautFlow_of_le hT hH hg_lip hg_diff hg_grad_lip ht hs₁ x]
  exact norm_nonautFlow_sub_le_of_le ht.1 hcont_t hlip_t
    (fun r hr ↦ hMbdd r ⟨hr.1, hr.2.trans_lt ht.2⟩) hs₁ hs₂ hle x

/-- Time-Lipschitz estimate along characteristic trajectories `s ↦ charFlow H g s x` on
`[0, t]`. -/
theorem norm_charFlow_sub_le {D : ℕ} {T t s₁ s₂ M : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ τ ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (τ, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ τ ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g τ) x - ∇ (g τ) y‖ ≤ L * ‖x - y‖)
    (hMbdd : ∀ τ ∈ Set.Ico 0 T, ∀ z, ‖charField H g τ z‖ ≤ M)
    (ht : t ∈ Set.Ico 0 T) (hs₁ : s₁ ∈ Set.Icc 0 t) (hs₂ : s₂ ∈ Set.Icc 0 t)
    (x : EuclideanSpace ℝ (Fin D)) :
    ‖charFlow H g s₂ x - charFlow H g s₁ x‖ ≤ M * |s₂ - s₁| := by
  rcases le_total s₁ s₂ with hle | hle
  · exact norm_charFlow_sub_le_of_le hT hH hg_lip hg_diff hg_grad_lip hMbdd ht hs₁ hs₂ hle x
  · rw [norm_sub_rev, abs_sub_comm]
    exact norm_charFlow_sub_le_of_le hT hH hg_lip hg_diff hg_grad_lip hMbdd ht hs₂ hs₁ hle x

/-- **Exponential bi-Lipschitz regularity of the characteristic flow**: there exists `c > 0`
such that for every `t ∈ [0, T)`, `charFlow H g t` is bijective and both `charFlow H g t` and
`charFlowInv H g t` are globally `exp(c * t)`-Lipschitz on `EuclideanSpace ℝ (Fin D)`. -/
theorem charFlow_bijective_and_bilipschitz {D : ℕ} {T : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Ico 0 T,
      Function.Bijective (charFlow H g t) ∧
      LipschitzWith (Real.exp (c * t)).toNNReal (charFlow H g t) ∧
      LipschitzWith (Real.exp (c * t)).toNNReal (charFlowInv H g t) := by
  obtain ⟨C, M, hC, hM, hClip, hMbdd⟩ :=
    exists_lipschitz_bound_charField hT hH hg_lip hg_diff hg_grad_lip
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hcont_t := continuousOn_charField_Icc hT hH hg_lip hg_diff hg_grad_lip ht.2
  have hlip_t : ∀ r ∈ Set.Icc 0 t, ∀ u v,
      ‖charField H g r u - charField H g r v‖ ≤ C * ‖u - v‖ := fun r hr ↦
    hClip r ⟨hr.1, hr.2.trans_lt ht.2⟩
  have hfwd_lip : LipschitzWith (Real.exp (C * t)).toNNReal (charFlow H g t) := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, charFlow_def, charFlow_def]
    have hd := ODE.dist_nonautFlow_self_le (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
      hcont_t hlip_t x₁ x₂
    rw [sub_zero, abs_of_nonneg ht.1, mul_comm] at hd
    exact hd
  have hinv_lip : LipschitzWith (Real.exp (C * t)).toNNReal (charFlowInv H g t) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, charFlowInv_def, charFlowInv_def]
    have hd := ODE.dist_nonautFlow_self_le (right_mem_Icc.2 ht.1) (left_mem_Icc.2 ht.1)
      hcont_t hlip_t y₁ y₂
    rw [zero_sub, abs_neg, abs_of_nonneg ht.1, mul_comm] at hd
    exact hd
  have hinj : Function.Injective (charFlow H g t) := fun x₁ x₂ heq ↦ by
    have h1 := congrArg (charFlowInv H g t) heq
    rwa [charFlowInv_charFlow hT hH hg_lip hg_diff hg_grad_lip ht x₁,
      charFlowInv_charFlow hT hH hg_lip hg_diff hg_grad_lip ht x₂] at h1
  have hsurj : Function.Surjective (charFlow H g t) := by
    refine surjective_of_continuous_dist_le (mul_nonneg ht.1 hM) hfwd_lip.continuous fun x ↦ ?_
    rw [dist_eq_norm]
    have hd := norm_charFlow_sub_le hT hH hg_lip hg_diff hg_grad_lip hMbdd ht
      (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) x
    rw [charFlow_zero, sub_zero, abs_of_nonneg ht.1, mul_comm] at hd
    exact hd
  exact ⟨⟨hinj, hsurj⟩, hfwd_lip, hinv_lip⟩

/-- The forward characteristic flow `charFlow H g t` maps Lebesgue-null subsets of
`EuclideanSpace ℝ (Fin D)` to Lebesgue-null sets for every `t ∈ [0, T)`. -/
theorem charFlow_image_ae_null {D : ℕ} {T t : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (ht : t ∈ Set.Ico 0 T) {A : Set (EuclideanSpace ℝ (Fin D))}
    (hA : MeasureTheory.volume A = 0) :
    MeasureTheory.volume (charFlow H g t '' A) = 0 := by
  obtain ⟨c, _, hflow⟩ := charFlow_bijective_and_bilipschitz hT hH hg_lip hg_diff hg_grad_lip
  exact (hflow t ht).2.1.lipschitzOnWith.addHaar_image_eq_zero
    MeasureTheory.volume MeasureTheory.volume le_rfl hA

/-- The backward characteristic flow `charFlowInv H g t` maps Lebesgue-null subsets of
`EuclideanSpace ℝ (Fin D)` to Lebesgue-null sets for every `t ∈ [0, T)`. -/
theorem charFlowInv_image_ae_null {D : ℕ} {T t : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (ht : t ∈ Set.Ico 0 T) {A : Set (EuclideanSpace ℝ (Fin D))}
    (hA : MeasureTheory.volume A = 0) :
    MeasureTheory.volume (charFlowInv H g t '' A) = 0 := by
  obtain ⟨c, _, hflow⟩ := charFlow_bijective_and_bilipschitz hT hH hg_lip hg_diff hg_grad_lip
  exact (hflow t ht).2.2.lipschitzOnWith.addHaar_image_eq_zero
    MeasureTheory.volume MeasureTheory.volume le_rfl hA

/-! ### Space-time characteristic maps and space-time null-set preservation -/

/-- Space-time inverse characteristic map `Y(t, x) = (t, charFlowInv H g t x)`. -/
def spaceTimeCharInv {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin D)) : ℝ × EuclideanSpace ℝ (Fin D) :=
  (p.1, charFlowInv H g p.1 p.2)

/-- Definitional unfolding of `spaceTimeCharInv`. -/
theorem spaceTimeCharInv_def {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin D)) :
    spaceTimeCharInv H g p = (p.1, charFlowInv H g p.1 p.2) := rfl

/-- Evaluation of `spaceTimeCharInv` on a pair `(t, x)`. -/
@[simp, grind =]
theorem spaceTimeCharInv_apply {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    spaceTimeCharInv H g (t, x) = (t, charFlowInv H g t x) := rfl

/-- Space-time forward characteristic map `Y⁻¹(t, x) = (t, charFlow H g t x)`. -/
def spaceTimeChar {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin D)) : ℝ × EuclideanSpace ℝ (Fin D) :=
  (p.1, charFlow H g p.1 p.2)

/-- Definitional unfolding of `spaceTimeChar`. -/
theorem spaceTimeChar_def {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin D)) :
    spaceTimeChar H g p = (p.1, charFlow H g p.1 p.2) := rfl

/-- Evaluation of `spaceTimeChar` on a pair `(t, x)`. -/
@[simp, grind =]
theorem spaceTimeChar_apply {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    spaceTimeChar H g (t, x) = (t, charFlow H g t x) := rfl

private lemma spaceTimeMap_image_ae_null {D : ℕ} {T : ℝ}
    {Φ Ψ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hΨ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin D) ↦ Ψ p.1 p.2)
      (Set.Ico 0 T ×ˢ Set.univ))
    (hΦΨ : ∀ t ∈ Set.Ico 0 T, ∀ y, Φ t (Ψ t y) = y)
    (hΨΦ : ∀ t ∈ Set.Ico 0 T, ∀ x, Ψ t (Φ t x) = x)
    (hΦ_null : ∀ t ∈ Set.Ico 0 T, ∀ A : Set (EuclideanSpace ℝ (Fin D)),
      MeasureTheory.volume A = 0 → MeasureTheory.volume (Φ t '' A) = 0)
    {N : Set (ℝ × EuclideanSpace ℝ (Fin D))} (hN_sub : N ⊆ Set.Ico 0 T ×ˢ Set.univ)
    (hN : MeasureTheory.volume N = 0) :
    MeasureTheory.volume ((fun p : ℝ × EuclideanSpace ℝ (Fin D) ↦ (p.1, Φ p.1 p.2)) '' N) = 0 := by
  let dom : Set (ℝ × EuclideanSpace ℝ (Fin D)) := Set.Ico 0 T ×ˢ Set.univ
  have hdom : MeasurableSet dom := measurableSet_Ico.prod MeasurableSet.univ
  let M : Set (ℝ × EuclideanSpace ℝ (Fin D)) := toMeasurable volume N ∩ dom
  have hM_meas : MeasurableSet M := (measurableSet_toMeasurable volume N).inter hdom
  have hNM : N ⊆ M := subset_inter (subset_toMeasurable volume N) hN_sub
  have hM_null : volume M = 0 :=
    measure_mono_null inter_subset_left (by simp [measure_toMeasurable, hN])
  let F : ℝ × EuclideanSpace ℝ (Fin D) → ℝ × EuclideanSpace ℝ (Fin D) := fun p ↦ (p.1, Φ p.1 p.2)
  let G : ℝ × EuclideanSpace ℝ (Fin D) → ℝ × EuclideanSpace ℝ (Fin D) := fun p ↦ (p.1, Ψ p.1 p.2)
  have himg_eq : F '' M = Subtype.val '' (dom.domRestrict G ⁻¹' M) := by
    ext p
    simp only [mem_image, mem_preimage, Subtype.exists, Set.domRestrict_apply,
      exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨⟨t, x⟩, htxM, rfl⟩
      have ht : t ∈ Set.Ico 0 T := (htxM.2).1
      refine ⟨⟨ht, mem_univ _⟩, ?_⟩
      simpa only [F, G, hΨΦ t ht x] using htxM
    · rintro ⟨hp_dom, hp_pre⟩
      have ht : p.1 ∈ Set.Ico 0 T := hp_dom.1
      refine ⟨G p, hp_pre, ?_⟩
      simp only [F, G, hΦΨ p.1 ht p.2]
  have hG_cont : Continuous (dom.domRestrict G) :=
    (continuousOn_fst.prodMk hΨ_cont).domRestrict
  have himg_meas : MeasurableSet (F '' M) := by
    rw [himg_eq]
    exact (MeasurableEmbedding.subtype_coe hdom).measurableSet_image.2 (hG_cont.measurable hM_meas)
  have hM_prod : (volume.prod volume) M = 0 := by
    rwa [← Measure.volume_eq_prod]
  rw [Measure.measure_prod_null hM_meas] at hM_prod
  have himg_zero : volume (F '' M) = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null himg_meas]
    filter_upwards [hM_prod] with t htM
    by_cases ht : t ∈ Set.Ico 0 T
    · have hslice : Prod.mk t ⁻¹' (F '' M) = Φ t '' (Prod.mk t ⁻¹' M) := by
        ext y
        simp only [mem_preimage, mem_image, F]
        constructor
        · rintro ⟨⟨s, x⟩, hsxM, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨x, hsxM, rfl⟩
        · rintro ⟨x, hxM, rfl⟩
          exact ⟨(t, x), hxM, rfl⟩
      rw [hslice]
      exact hΦ_null t ht _ htM
    · have hslice : Prod.mk t ⁻¹' (F '' M) = ∅ := by
        ext y
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and, F]
        rintro ⟨s, x⟩ hsxM heq
        obtain ⟨rfl, _⟩ := Prod.mk.inj heq
        exact ht hsxM.2.1
      rw [hslice, measure_empty, Pi.zero_apply]
  exact measure_mono_null (image_mono hNM) himg_zero

/-- **Absolute continuity of the space-time inverse flow**: for any space-time Lebesgue-null
subset `N ⊆ [0, T) × ℝ^D`, the image `spaceTimeCharInv H g '' N` is Lebesgue-null. -/
theorem spaceTimeCharInv_image_ae_null {D : ℕ} {T : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    {N : Set (ℝ × EuclideanSpace ℝ (Fin D))} (hN_sub : N ⊆ Set.Ico 0 T ×ˢ Set.univ)
    (hN : MeasureTheory.volume N = 0) :
    MeasureTheory.volume (spaceTimeCharInv H g '' N) = 0 := by
  obtain ⟨hfwd, _⟩ := continuousOn_charFlow_and_inv hT hH hg_lip hg_diff hg_grad_lip
  exact spaceTimeMap_image_ae_null hfwd
    (fun t ht y ↦ charFlowInv_charFlow hT hH hg_lip hg_diff hg_grad_lip ht y)
    (fun t ht x ↦ charFlow_charFlowInv hT hH hg_lip hg_diff hg_grad_lip ht x)
    (fun t ht _ hA ↦ charFlowInv_image_ae_null hT hH hg_lip hg_diff hg_grad_lip ht hA)
    hN_sub hN

/-- **Absolute continuity of the space-time forward flow**: for any space-time Lebesgue-null
subset `N ⊆ [0, T) × ℝ^D`, the image `spaceTimeChar H g '' N` is Lebesgue-null. -/
theorem spaceTimeChar_image_ae_null {D : ℕ} {T : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    {N : Set (ℝ × EuclideanSpace ℝ (Fin D))} (hN_sub : N ⊆ Set.Ico 0 T ×ˢ Set.univ)
    (hN : MeasureTheory.volume N = 0) :
    MeasureTheory.volume (spaceTimeChar H g '' N) = 0 := by
  obtain ⟨_, hinv⟩ := continuousOn_charFlow_and_inv hT hH hg_lip hg_diff hg_grad_lip
  exact spaceTimeMap_image_ae_null hinv
    (fun t ht y ↦ charFlow_charFlowInv hT hH hg_lip hg_diff hg_grad_lip ht y)
    (fun t ht x ↦ charFlowInv_charFlow hT hH hg_lip hg_diff hg_grad_lip ht x)
    (fun t ht _ hA ↦ charFlow_image_ae_null hT hH hg_lip hg_diff hg_grad_lip ht hA)
    hN_sub hN

/-! ### Constancy of `∇ g` along characteristics and straight-line trajectories -/

private lemma fderiv_grad_charFlow_eq_zero {D : ℕ} {T s : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hH : ContDiff ℝ 2 H)
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_pde : ∀ t ∈ Set.Ioo 0 T, ∀ x, deriv (fun r ↦ g r x) t - H (∇ (g t) x) = 0)
    (hs : s ∈ Set.Ioo 0 T) (y : EuclideanSpace ℝ (Fin D))
    (hG_diff : DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin D) ↦ ∇ (g p.1) p.2) (s, y)) :
    fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin D) ↦ ∇ (g p.1) p.2) (s, y)
      (1, charField H g s y) = 0 := by
  let G : ℝ × EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
    fun p ↦ ∇ (g p.1) p.2
  set DG := fderiv ℝ G (s, y)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_zero_left]
  let Φ : ℝ × ℝ → ℝ := fun q ↦ g q.1 (y + q.2 • v)
  let A : ℝ × ℝ → EuclideanSpace ℝ (Fin D) := fun q ↦ G (q.1, y + q.2 • v)
  let Φ' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun q ↦
    (H (A q)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (innerSL ℝ v (A q)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let L₀ : ℝ × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin D) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v)
  have hψ_at : ∀ q : ℝ × ℝ, HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1, y + w.2 • v)) L₀ q := fun q ↦ by
    have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      hasFDerivAt_snd
    have h2v : HasFDerivAt (fun w : ℝ × ℝ ↦ y + w.2 • v)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) q := by
      convert (hasFDerivAt_const y q).add (h2.smul_const v) using 1
      simp
    exact h1.prodMk h2v
  have hΦ_deriv : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), HasFDerivAt Φ (Φ' q) q := by
    have hnhds : Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 (s, (0 : ℝ)) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩
    filter_upwards [hnhds] with q hq
    obtain ⟨r, ε⟩ := q
    have hr : r ∈ Set.Ioo 0 T := hq.1
    set z : EuclideanSpace ℝ (Fin D) := y + ε • v
    have hgu : DifferentiableAt ℝ (Function.uncurry g) (r, z) := hg_diff r hr z
    have hcomp : HasFDerivAt (Function.uncurry g ∘ fun w : ℝ × ℝ ↦ (w.1, y + w.2 • v))
        ((fderiv ℝ (Function.uncurry g) (r, z)).comp L₀) (r, ε) :=
      hgu.hasFDerivAt.comp (r, ε) (hψ_at (r, ε))
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun ⟨δr, δε⟩ ↦ ?_)
    simp only [Φ', L₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd', add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
    have hsplit : (δr, δε • v) = δr • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin D))) +
        ((0 : ℝ), δε • v) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    have ht_part : fderiv ℝ (Function.uncurry g) (r, z) (1, 0) = H (G (r, z)) := by
      have ht_curve : HasDerivAt (fun τ ↦ g τ z)
          (fderiv ℝ (Function.uncurry g) (r, z) (1, 0)) r := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ (τ, z)) (1, (0 : EuclideanSpace ℝ (Fin D))) r :=
          (hasDerivAt_id r).prodMk (hasDerivAt_const r z)
        exact hgu.hasFDerivAt.comp_hasDerivAt r h1
      rw [← ht_curve.deriv]
      exact sub_eq_zero.1 (hg_pde r hr z)
    have hx_part : fderiv ℝ (Function.uncurry g) (r, z) (0, δε • v) = δε * ⟪v, G (r, z)⟫ := by
      have hx_curve : HasFDerivAt (g r)
          ((fderiv ℝ (Function.uncurry g) (r, z)).comp (ContinuousLinearMap.inr ℝ ℝ _)) z :=
        hgu.hasFDerivAt.comp z ((hasFDerivAt_const r z).prodMk (hasFDerivAt_id z))
      have happ : fderiv ℝ (Function.uncurry g) (r, z) (0, δε • v) = fderiv ℝ (g r) z (δε • v) := by
        rw [hx_curve.fderiv]
        rfl
      rw [happ, ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_right, real_inner_comm]
    rw [ht_part, hx_part]
    dsimp only [A, z]
    ring
  have hA0 : A (s, (0 : ℝ)) = G (s, y) := by simp [A]
  have hA_deriv : HasFDerivAt A (DG.comp L₀) (s, (0 : ℝ)) := by
    have hG' : HasFDerivAt G DG (s, y + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hG_diff.hasFDerivAt
    exact hG'.comp (s, (0 : ℝ)) (hψ_at (s, (0 : ℝ)))
  have hH_diff : DifferentiableAt ℝ H (G (s, y)) :=
    (hH.differentiable (by decide)).differentiableAt
  have hHA_deriv : HasFDerivAt (fun q ↦ H (A q))
      ((fderiv ℝ H (G (s, y))).comp (DG.comp L₀)) (s, (0 : ℝ)) := by
    have hH' : HasFDerivAt H (fderiv ℝ H (G (s, y))) (A (s, (0 : ℝ))) := by
      rw [hA0]
      exact hH_diff.hasFDerivAt
    exact hH'.comp (s, (0 : ℝ)) hA_deriv
  have hinner_deriv : HasFDerivAt (fun q ↦ innerSL ℝ v (A q))
      ((innerSL ℝ v).comp (DG.comp L₀)) (s, (0 : ℝ)) :=
    (innerSL ℝ v).hasFDerivAt.comp (s, (0 : ℝ)) hA_deriv
  let Φ'' : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
    ((fderiv ℝ H (G (s, y))).comp (DG.comp L₀)).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((innerSL ℝ v).comp (DG.comp L₀)).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hΦ'_deriv : HasFDerivAt Φ' Φ'' (s, (0 : ℝ)) :=
    (hHA_deriv.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (hinner_deriv.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hsymm := second_derivative_symmetric_of_eventually_of_real hΦ_deriv hΦ'_deriv (1, 0) (0, 1)
  have h10 : Φ'' (1, 0) (0, 1) = ⟪DG (1, 0), v⟫ := by
    simp only [Φ'', L₀, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      zero_smul, smul_eq_mul, mul_zero, mul_one, zero_add, innerSL_apply_apply, real_inner_comm]
  have h01 : Φ'' (0, 1) (1, 0) = ⟪∇ H (G (s, y)), DG (0, v)⟫ := by
    simp only [Φ'', L₀, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      one_smul, smul_eq_mul, mul_zero, mul_one, add_zero, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply]
  have hpde_inner : ⟪DG (1, 0), v⟫ = ⟪∇ H (G (s, y)), DG (0, v)⟫ := by
    rw [← h10, ← h01, hsymm]
  have hgs_diff : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (g s) z :=
    Eventually.of_forall fun z ↦
      (hg_diff s hs z).comp z ((differentiableAt_const s).prodMk differentiableAt_id)
  have hgs_grad_deriv : HasFDerivAt (∇ (g s))
      (DG.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin D)))) y :=
    hG_diff.hasFDerivAt.comp y ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
  have hhess_symm := TauCeti.isSymmetric_of_hasFDerivAt_gradient hgs_diff hgs_grad_deriv
  have hsymm_apply : ⟪DG (0, charField H g s y), v⟫ = ⟪charField H g s y, DG (0, v)⟫ :=
    hhess_symm (charField H g s y) v
  have hsplit_v : (1, charField H g s y) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin D))) + ((0 : ℝ), charField H g s y) := by
    ext <;> simp
  rw [hsplit_v, map_add, inner_add_left, hpde_inner, hsymm_apply, charField_def,
    inner_neg_left, add_neg_cancel]

/-- **Constancy of the spatial gradient along characteristics**: when `g` solves
`∂_t g - H(∇ g) = 0` on `(0, T) × ℝ^D` and `(t, x) ↦ ∇ (g t) x` is Lipschitz on every compact
subset of `[0, T) × ℝ^D`, the spatial gradient `∇ (g t) (charFlow H g t x)` equals `∇ (g 0) x`
for all `t ∈ [0, T)` and `x`. -/
theorem gradient_charFlow_eq_gradient_initial {D : ℕ} {T : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (hg_pde : ∀ t ∈ Set.Ioo 0 T, ∀ x, deriv (fun s ↦ g s x) t - H (∇ (g t) x) = 0)
    (hg_grad_loc_lip : ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin D)),
      IsCompact K → K ⊆ Set.Ico 0 T ×ˢ Set.univ →
        ∃ LK : ℝ≥0, LipschitzOnWith LK (fun p : ℝ × EuclideanSpace ℝ (Fin D) ↦ ∇ (g p.1) p.2) K)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (x : EuclideanSpace ℝ (Fin D)) :
    ∇ (g t) (charFlow H g t x) = ∇ (g 0) x := by
  let G : ℝ × EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
    fun p ↦ ∇ (g p.1) p.2
  have hG_loc : LocallyLipschitzOn (Set.Ioo 0 T ×ˢ Set.univ) G := by
    intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.prod isOpen_univ) p hp
    have hcb_sub : Metric.closedBall p (r / 2) ⊆ Set.Ico 0 T ×ˢ Set.univ := by
      intro q hq
      have hq_ball : q ∈ Metric.ball p r := by
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hq
        linarith
      have hq_mem := hball hq_ball
      exact ⟨Ioo_subset_Ico_self hq_mem.1, mem_univ _⟩
    obtain ⟨LK, hLK⟩ := hg_grad_loc_lip _ (isCompact_closedBall p (r / 2)) hcb_sub
    exact ⟨LK, Metric.closedBall p (r / 2),
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds p (half_pos hr)), hLK⟩
  have hae_G : ∀ᵐ p ∂(volume.prod volume),
      p ∈ Set.Ioo 0 T ×ˢ Set.univ → DifferentiableAt ℝ G p :=
    hG_loc.ae_differentiableAt_of_mem (isOpen_Ioo.prod isOpen_univ)
  rw [← Measure.volume_eq_prod] at hae_G
  let B_bad : Set (ℝ × EuclideanSpace ℝ (Fin D)) :=
    {p ∈ Set.Ioo 0 T ×ˢ Set.univ | ¬ DifferentiableAt ℝ G p}
  have hB_bad_sub : B_bad ⊆ Set.Ico 0 T ×ˢ Set.univ := fun p hp ↦
    ⟨Ioo_subset_Ico_self hp.1.1, mem_univ _⟩
  have hB_bad_null : volume B_bad = 0 := by
    rw [ae_iff] at hae_G
    convert hae_G using 2
    ext p
    simp [B_bad, and_assoc]
  let B_pull : Set (ℝ × EuclideanSpace ℝ (Fin D)) :=
    {p ∈ Set.Ioo 0 T ×ˢ Set.univ | ¬ DifferentiableAt ℝ G (spaceTimeChar H g p)}
  have hB_pull_sub : B_pull ⊆ spaceTimeCharInv H g '' B_bad := by
    rintro ⟨s, y⟩ ⟨hsy, hndiff⟩
    have hs : s ∈ Set.Ico 0 T := Ioo_subset_Ico_self hsy.1
    refine ⟨(s, charFlow H g s y), ⟨⟨hsy.1, mem_univ _⟩, hndiff⟩, ?_⟩
    rw [spaceTimeCharInv_apply, charFlowInv_charFlow hT hH hg_lip hg_diff hg_grad_lip hs y]
  have hB_pull_null : volume B_pull = 0 :=
    measure_mono_null hB_pull_sub
      (spaceTimeCharInv_image_ae_null hT hH hg_lip hg_diff hg_grad_lip hB_bad_sub hB_bad_null)
  let M_pull : Set (ℝ × EuclideanSpace ℝ (Fin D)) := toMeasurable volume B_pull
  have hM_pull_meas : MeasurableSet M_pull := measurableSet_toMeasurable volume B_pull
  have hM_pull_null : (volume.prod volume) (Prod.swap ⁻¹' M_pull) = 0 := by
    rw [← Measure.map_apply measurable_swap hM_pull_meas,
      Measure.prod_swap, ← Measure.volume_eq_prod, measure_toMeasurable]
    exact hB_pull_null
  rw [Measure.measure_prod_null (measurable_swap hM_pull_meas)] at hM_pull_null
  obtain ⟨_, M, _, hM, _, hMbdd⟩ :=
    exists_lipschitz_bound_charField hT hH hg_lip hg_diff hg_grad_lip
  have hae_x : ∀ᵐ y ∂volume, ∇ (g t) (charFlow H g t y) = ∇ (g 0) y := by
    filter_upwards [hM_pull_null] with y hy
    simp only [Pi.zero_apply] at hy
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [charFlow_zero]
    · have hae_s : ∀ᵐ s ∂volume, s ∈ Set.Ioo 0 T → DifferentiableAt ℝ G (s, charFlow H g s y) := by
        rw [ae_iff]
        refine measure_mono_null (fun s hs ↦ ?_) hy
        simp only [Set.mem_ofPred_eq, not_imp] at hs
        exact subset_toMeasurable volume B_pull ⟨⟨hs.1, mem_univ y⟩, hs.2⟩
      let γ : ℝ → EuclideanSpace ℝ (Fin D) := fun s ↦ G (s, charFlow H g s y)
      have hcurve_lip : LipschitzOnWith (max 1 M.toNNReal)
          (fun s ↦ (s, charFlow H g s y)) (Set.uIcc 0 t) := by
        rw [uIcc_of_le ht.1]
        refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
        rw [Prod.dist_eq, Real.dist_eq]
        have hflow_dist : dist (charFlow H g s₁ y) (charFlow H g s₂ y) ≤ M * |s₁ - s₂| := by
          rw [dist_comm, dist_eq_norm, abs_sub_comm]
          exact norm_charFlow_sub_le hT hH hg_lip hg_diff hg_grad_lip hMbdd ht hs₁ hs₂ y
        have hmax1 : |s₁ - s₂| ≤ (max (1 : ℝ≥0) M.toNNReal : ℝ) * |s₁ - s₂| := by
          have h1 : (1 : ℝ) ≤ (max (1 : ℝ≥0) M.toNNReal : ℝ) := by
            exact_mod_cast le_max_left (1 : ℝ≥0) M.toNNReal
          nlinarith [abs_nonneg (s₁ - s₂)]
        have hmax2 : M * |s₁ - s₂| ≤ (max (1 : ℝ≥0) M.toNNReal : ℝ) * |s₁ - s₂| := by
          have h2 : M ≤ (max (1 : ℝ≥0) M.toNNReal : ℝ) := by
            calc M = (M.toNNReal : ℝ) := (Real.coe_toNNReal M hM).symm
              _ ≤ (max (1 : ℝ≥0) M.toNNReal : ℝ) := by
                  exact_mod_cast le_max_right (1 : ℝ≥0) M.toNNReal
          nlinarith [abs_nonneg (s₁ - s₂)]
        exact max_le hmax1 (hflow_dist.trans hmax2)
      let K : Set (ℝ × EuclideanSpace ℝ (Fin D)) :=
        (fun s ↦ (s, charFlow H g s y)) '' Set.Icc 0 t
      have hK_comp : IsCompact K :=
        isCompact_Icc.image_of_continuousOn
          (hcurve_lip.continuousOn.mono (by rw [uIcc_of_le ht.1]))
      have hK_sub : K ⊆ Set.Ico 0 T ×ˢ Set.univ := by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨⟨hs.1, hs.2.trans_lt ht.2⟩, mem_univ _⟩
      obtain ⟨LK, hLK⟩ := hg_grad_loc_lip K hK_comp hK_sub
      have hγ_lip : LipschitzOnWith (LK * max 1 M.toNNReal) γ (Set.uIcc 0 t) := by
        have hmaps : MapsTo (fun s ↦ (s, charFlow H g s y)) (Set.uIcc 0 t) K := by
          rw [uIcc_of_le ht.1]
          exact mapsTo_image _ _
        exact hLK.comp hcurve_lip hmaps
      have hγ_ac : AbsolutelyContinuousOnInterval γ 0 t :=
        hγ_lip.absolutelyContinuousOnInterval
      have hγ_ae_zero : ∀ᵐ s ∂volume, s ∈ Set.uIcc 0 t → HasDerivAt γ 0 s := by
        have h0_ne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := ae_iff.2 (by simp)
        have ht_ne : ∀ᵐ s ∂volume, s ≠ t := ae_iff.2 (by simp)
        filter_upwards [hae_s, h0_ne, ht_ne] with s hs hs0 hst hs_uIcc
        rw [uIcc_of_le ht.1] at hs_uIcc
        have hs_Ioo : s ∈ Set.Ioo 0 t :=
          ⟨lt_of_le_of_ne hs_uIcc.1 (Ne.symm hs0), lt_of_le_of_ne hs_uIcc.2 hst⟩
        have hs_IooT : s ∈ Set.Ioo 0 T := ⟨hs_Ioo.1, hs_Ioo.2.trans ht.2⟩
        have hG_s := hs hs_IooT
        have hcurve_deriv : HasDerivAt (fun τ ↦ (τ, charFlow H g τ y))
            ((1 : ℝ), charField H g s (charFlow H g s y)) s :=
          (hasDerivAt_id s).prodMk
            (hasDerivAt_charFlow_curve hT hH hg_lip hg_diff hg_grad_lip ht hs_Ioo y)
        have hchain := hG_s.hasFDerivAt.comp_hasDerivAt s hcurve_deriv
        rwa [fderiv_grad_charFlow_eq_zero hH hg_diff hg_pde hs_IooT (charFlow H g s y) hG_s]
          at hchain
      obtain ⟨C₀, hC₀⟩ := hγ_ac.const_of_ae_hasDerivAt_zero hγ_ae_zero
      have h0_eq := hC₀ 0 (left_mem_uIcc)
      have ht_eq := hC₀ t (right_mem_uIcc)
      simpa only [γ, G, charFlow_zero] using ht_eq.trans h0_eq.symm
  obtain ⟨hflow_cont, _⟩ := continuousOn_charFlow_and_inv hT hH hg_lip hg_diff hg_grad_lip
  have hgrad_cont := continuousOn_gradient_of_lipschitz_grad hT hg_lip hg_diff hg_grad_lip
  have hlhs_cont : Continuous (fun y : EuclideanSpace ℝ (Fin D) ↦ ∇ (g t) (charFlow H g t y)) := by
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin D) ↦ (t, charFlow H g t y)) :=
      continuous_const.prodMk
        (hflow_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun y ↦ ⟨ht, mem_univ y⟩)
    exact hgrad_cont.comp_continuous h1 fun y ↦ ⟨ht, mem_univ _⟩
  have hrhs_cont : Continuous (fun y : EuclideanSpace ℝ (Fin D) ↦ ∇ (g 0) y) :=
    hgrad_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨left_mem_Ico.2 hT, mem_univ y⟩
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin D) |
      ∇ (g t) (charFlow H g t y) = ∇ (g 0) y} :=
    isClosed_eq hlhs_cont hrhs_cont
  have hdense := Measure.dense_of_ae hae_x x
  rwa [hclosed.closure_eq] at hdense

/-- **Straight-line characteristic trajectories**: under the hypotheses of
`gradient_charFlow_eq_gradient_initial`, every characteristic curve is an affine straight line
`charFlow H g t x = x - t • ∇ H (∇ (g 0) x)` for all `t ∈ [0, T)` and `x`. -/
theorem charFlow_eq_sub_smul_of_locally_lipschitz {D : ℕ} {T : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (hg_pde : ∀ t ∈ Set.Ioo 0 T, ∀ x, deriv (fun s ↦ g s x) t - H (∇ (g t) x) = 0)
    (hg_grad_loc_lip : ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin D)),
      IsCompact K → K ⊆ Set.Ico 0 T ×ˢ Set.univ →
        ∃ LK : ℝ≥0, LipschitzOnWith LK (fun p : ℝ × EuclideanSpace ℝ (Fin D) ↦ ∇ (g p.1) p.2) K)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (x : EuclideanSpace ℝ (Fin D)) :
    charFlow H g t x = x - t • ∇ H (∇ (g 0) x) := by
  rw [charFlow_eq_integral hT hH hg_lip hg_diff hg_grad_lip ht x]
  have hcongr : ∫ s in (0 : ℝ)..t, charField H g s (charFlow H g s x) =
      ∫ _s in (0 : ℝ)..t, (-∇ H (∇ (g 0) x)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_ico : s ∈ Set.Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
    rw [charField_def,
      gradient_charFlow_eq_gradient_initial hT hH hg_lip hg_diff hg_grad_lip
        hg_pde hg_grad_loc_lip hs_ico x]
  rw [hcongr, intervalIntegral.integral_const, smul_neg, sub_zero, ← sub_eq_add_neg]

/-! ### Source erratum: sign typo in the characteristic ODE on line 466 -/

/-- **Counterexample to the sign typo on line 466 of `main.tex` (`\label{s.char}`).**
On smooth Hamilton–Jacobi data in dimension `D = 1` with `T = 1`, `H(p) = ‖p‖ ^ 2`,
`ψ(x) = ⟪e₀, x⟫`, and `g(t, x) = ⟪e₀, x⟫ + t` (where `e₀ = EuclideanSpace.single 0 1`),
the reversed-sign ODE `φ'(t) = -charField H g t (φ t)` with `φ(0) = x` is uniquely solved by
`X_bad(t, x) = x + (2 * t) • e₀`, which violates both the straight-line characteristic formula
`x - t • ∇ H (∇ ψ x)` at `(t, x) = (1 / 2, 0)` and the energy-growth inequality along
characteristics for every constant `c < 5` (including the Hessian bound `c = 1`) on the smooth
Hamilton–Jacobi solution `f(t, x) = 2 * ⟪e₀, x⟫ + 4 * t` (`u = f - g`). -/
theorem erratum_line_466_sign_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let H : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ ‖p‖ ^ 2
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ⟪e₀, x⟫
    let g : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ ⟪e₀, x⟫ + t
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ 2 * ⟪e₀, x⟫ + 4 * t
    let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ f t x - g t x
    let X_bad : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t x ↦ x + (2 * t) • e₀
    (ContDiff ℝ 2 H ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x,
        deriv (fun s ↦ g s x) t - H (∇ (g t) x) = 0) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x,
        deriv (fun s ↦ f s x) t - H (∇ (f t) x) = 0) ∧
      (∀ x, X_bad 0 x = x) ∧
      (∀ t x, HasDerivAt (fun τ ↦ X_bad τ x) (-charField H g t (X_bad t x)) t)) ∧
    X_bad (1 / 2) 0 ≠ (0 : EuclideanSpace ℝ (Fin 1)) - (1 / 2 : ℝ) • ∇ H (∇ ψ 0) ∧
    ∀ c : ℝ, c < 5 → ¬ ∀ t ∈ Set.Ico (0 : ℝ) 1,
      |u t (X_bad t 0)| ≤ c * ∫ s in (0 : ℝ)..t, ‖∇ (u s) (X_bad s 0)‖ ^ 2 := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    simp [h0] at he₀_norm
  let H : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ ‖p‖ ^ 2
  have hH_c2 : ContDiff ℝ 2 H := contDiff_norm_sq ℝ
  have hgrad_H : ∀ p, ∇ H p = (2 : ℝ) • p := fun p ↦ by
    simpa [H] using TauCeti.gradient_mul_norm_sq_add (2 : ℝ) 0 p
  have hgrad_linear : ∀ (a : ℝ) (c : ℝ),
      ∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * ⟪e₀, x⟫ + c) = fun _ ↦ a • e₀ := by
    intro a c
    funext x
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ⟪e₀, y⟫) (innerSL ℝ e₀) x :=
      (innerSL ℝ e₀).hasFDerivAt
    have h2 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ a * ⟪e₀, y⟫ + c) (a • e₀) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((h1.const_mul a).add_const c).congr_fderiv ?_
      ext v
      simp
    exact h2.gradient
  have hgrad_ψ : ∀ x, ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ⟪e₀, y⟫) x = e₀ := fun x ↦ by
    simp
  have hgrad_g : ∀ t x, ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ⟪e₀, y⟫ + t) x = e₀ := fun t x ↦ by
    simp
  have hgrad_f : ∀ t x, ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ 2 * ⟪e₀, y⟫ + 4 * t) x =
      (2 : ℝ) • e₀ := fun t x ↦
    congrFun (hgrad_linear 2 (4 * t)) x
  have hgrad_u : ∀ t x,
      ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (2 * ⟪e₀, y⟫ + 4 * t) - (⟪e₀, y⟫ + t)) x = e₀ := by
    intro t x
    have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (2 * ⟪e₀, y⟫ + 4 * t) - (⟪e₀, y⟫ + t)) =
        fun y ↦ 1 * ⟪e₀, y⟫ + 3 * t := by
      ext y
      ring
    rw [heq]
    simp
  refine ⟨⟨hH_c2, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t _ x
    have hd : HasDerivAt (fun s : ℝ ↦ ⟪e₀, x⟫ + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add ⟪e₀, x⟫
    rw [hd.deriv, hgrad_g t x]
    simp [he₀_norm]
  · intro t _ x
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * ⟪e₀, x⟫ + 4 * s) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul (4 : ℝ)).const_add (2 * ⟪e₀, x⟫)
    rw [hd.deriv, hgrad_f t x]
    simp [norm_smul, he₀_norm]
    norm_num
  · intro x
    simp
  · intro t x
    have hfield : -charField H (fun s y ↦ ⟪e₀, y⟫ + s) t (x + (2 * t) • e₀) = (2 : ℝ) • e₀ := by
      rw [charField_def, neg_neg, hgrad_g, hgrad_H]
    rw [hfield]
    have hd : HasDerivAt (fun τ : ℝ ↦ x + (2 * τ) • e₀) ((2 : ℝ) • e₀) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (2 * τ) • e₀) ((2 : ℝ) • e₀) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).smul_const e₀
      simpa using h1.const_add x
    exact hd
  · rw [hgrad_ψ 0, hgrad_H e₀]
    have hlhs : (0 : EuclideanSpace ℝ (Fin 1)) + (2 * (1 / 2 : ℝ)) • e₀ = e₀ := by
      simp
    have hrhs : (0 : EuclideanSpace ℝ (Fin 1)) - (1 / 2 : ℝ) • ((2 : ℝ) • e₀) = -e₀ := by
      rw [zero_sub, smul_smul]
      norm_num
    rw [hlhs, hrhs]
    intro heq
    have h2 : (2 : ℝ) • e₀ = 0 := by
      calc (2 : ℝ) • e₀ = e₀ - (-e₀) := by module
        _ = e₀ - e₀ := by rw [← heq]
        _ = 0 := sub_self e₀
    exact he₀_ne ((smul_eq_zero.1 h2).resolve_left (by norm_num))
  · intro c hc5 hc
    have ht_mem : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hineq := hc (1 / 2) ht_mem
    have hlhs : |(2 * ⟪e₀, (0 : EuclideanSpace ℝ (Fin 1)) + (2 * (1 / 2 : ℝ)) • e₀⟫ +
        4 * (1 / 2 : ℝ)) -
        (⟪e₀, (0 : EuclideanSpace ℝ (Fin 1)) + (2 * (1 / 2 : ℝ)) • e₀⟫ + (1 / 2 : ℝ))| =
        5 * (1 / 2 : ℝ) := by
      simp only [zero_add, real_inner_smul_right, he₀_inner, mul_one]
      norm_num
    have hrhs : c * ∫ s in (0 : ℝ)..(1 / 2 : ℝ),
        ‖∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (2 * ⟪e₀, y⟫ + 4 * s) - (⟪e₀, y⟫ + s))
          ((0 : EuclideanSpace ℝ (Fin 1)) + (2 * s) • e₀)‖ ^ 2 = c * (1 / 2 : ℝ) := by
      have hcongr : ∫ s in (0 : ℝ)..(1 / 2 : ℝ),
          ‖∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (2 * ⟪e₀, y⟫ + 4 * s) - (⟪e₀, y⟫ + s))
            ((0 : EuclideanSpace ℝ (Fin 1)) + (2 * s) • e₀)‖ ^ 2 =
          ∫ _s in (0 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [hgrad_u, he₀_norm, one_pow]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    rw [hlhs, hrhs] at hineq
    linarith

end Papers.arxiv_2410_00628
