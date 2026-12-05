/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuanghua Liu, Bryan Kian Hsiang Low,
   "Decentralized Sum-of-Nonconvex Optimization", arXiv:2402.02356v1,
   https://arxiv.org/abs/2402.02356v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.LinearAlgebra.Matrix.ChebyshevGossip
public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StronglyConvexAPG
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Analysis.Convex.FiniteMean

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Uniform
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Definitions and Analytic Preliminaries for PMGT-KatyushaX (`arXiv:2402.02356v1`)

Shared problem specification, `(\ell_1, \ell_2)`-smoothness and its gradient-difference bound
(`smooth_bound`), mirror-descent and separable proximal lemmas (`mirror_desc`, `prox_lemma`),
geometric sequence identities, `FastMix` multi-consensus operators, and uniform minibatch
gradient expectations on `PiLp 2`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

@[expose] public section

namespace Papers.arxiv_2402_02356

section SmoothnessAndProx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A function `f : H → ℝ` with gradient field `g : H → H` is `(ℓ₁, ℓ₂)`-smooth
(Definition 1(3), `main.tex:394`) if `0 ≤ ℓ₁`, `0 ≤ ℓ₂`, `f` is Fréchet differentiable with
gradient `g`, and `- (ℓ₂ / 2) ‖x - y‖² ≤ f x - f y - ⟪g y, x - y⟫ ≤ (ℓ₁ / 2) ‖x - y‖²`. -/
def IsLowerUpperSmooth (ℓ₁ ℓ₂ : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  0 ≤ ℓ₁ ∧ 0 ≤ ℓ₂ ∧ (∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x y : H, -(ℓ₂ / 2) * ‖x - y‖ ^ 2 ≤ f x - f y - ⟪g y, x - y⟫ ∧
      f x - f y - ⟪g y, x - y⟫ ≤ (ℓ₁ / 2) * ‖x - y‖ ^ 2

theorem isLowerUpperSmooth_def (ℓ₁ ℓ₂ : ℝ) (f : H → ℝ) (g : H → H) :
    IsLowerUpperSmooth ℓ₁ ℓ₂ f g =
      (0 ≤ ℓ₁ ∧ 0 ≤ ℓ₂ ∧ (∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x y : H, -(ℓ₂ / 2) * ‖x - y‖ ^ 2 ≤ f x - f y - ⟪g y, x - y⟫ ∧
          f x - f y - ⟪g y, x - y⟫ ≤ (ℓ₁ / 2) * ‖x - y‖ ^ 2) := rfl

@[simp] theorem isLowerUpperSmooth_iff {ℓ₁ ℓ₂ : ℝ} {f : H → ℝ} {g : H → H} :
    IsLowerUpperSmooth ℓ₁ ℓ₂ f g ↔
      0 ≤ ℓ₁ ∧ 0 ≤ ℓ₂ ∧ (∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x y : H, -(ℓ₂ / 2) * ‖x - y‖ ^ 2 ≤ f x - f y - ⟪g y, x - y⟫ ∧
          f x - f y - ⟪g y, x - y⟫ ≤ (ℓ₁ / 2) * ‖x - y‖ ^ 2 := Iff.rfl

theorem IsLowerUpperSmooth.mono {ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ} {f : H → ℝ} {g : H → H}
    (h : IsLowerUpperSmooth ℓ₁ ℓ₂ f g) (h₁ : ℓ₁ ≤ ℓ₁') (h₂ : ℓ₂ ≤ ℓ₂') :
    IsLowerUpperSmooth ℓ₁' ℓ₂' f g := by
  refine ⟨h.1.trans h₁, h.2.1.trans h₂, h.2.2.1, fun x y ↦ ?_⟩
  have hxy := h.2.2.2 x y
  have hsq : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Auxiliary function `φ(z) = -f z + ⟪g x, z⟫ + (ℓ₁ / 2) ‖x - z‖²` used to prove
`smooth_bound`. Convexity and `(ℓ₁ + ℓ₂)`-smoothness follow from `IsLowerUpperSmooth`. -/
private lemma aux_convex_smooth {ℓ₁ ℓ₂ : ℝ} {f : H → ℝ} {g : H → H}
    (hf : IsLowerUpperSmooth ℓ₁ ℓ₂ f g) (x : H) :
    let φ : H → ℝ := fun z ↦ -f z + ⟪g x, z⟫ + (ℓ₁ / 2) * ‖x - z‖ ^ 2
    let dφ : H → H := fun z ↦ g x - g z - ℓ₁ • (x - z)
    (∀ z, HasFDerivAt φ (innerSL ℝ (dφ z)) z) ∧
      (∀ z w, φ z - φ w - ⟪dφ w, z - w⟫ ≥ 0) ∧
      (∀ z w, φ z ≤ φ w + ⟪dφ w, z - w⟫ + ((ℓ₁ + ℓ₂) / 2) * ‖z - w‖ ^ 2) := by
  intro φ dφ
  have hd : ∀ z : H, HasFDerivAt φ (innerSL ℝ (dφ z)) z := fun z ↦ by
    have h1 := (hf.2.2.1 z).neg
    have h2 : HasFDerivAt (fun u : H ↦ ⟪g x, u⟫) (innerSL ℝ (g x)) z :=
      (innerSL ℝ (g x)).hasFDerivAt
    have h3norm : HasFDerivAt (fun u : H ↦ ‖x - u‖ ^ 2 / 2) (innerSL ℝ (-(x - z))) z := by
      have hhalf := (TauCeti.hasLipschitzGrad_half_norm_sq (E := H)).hasFDerivAt (x - z)
      have hsub : HasFDerivAt (fun u : H ↦ x - u) (-ContinuousLinearMap.id ℝ H) z :=
        (hasFDerivAt_id z).const_sub x
      have hcomp := hhalf.comp z hsub
      refine hcomp.congr_fderiv ?_
      ext v
      simp
    have h3 : HasFDerivAt (fun u : H ↦ (ℓ₁ / 2) * ‖x - u‖ ^ 2)
        (innerSL ℝ (-ℓ₁ • (x - z))) z := by
      have hf_eq : (fun u : H ↦ (ℓ₁ / 2) * ‖x - u‖ ^ 2) =
          fun u : H ↦ ℓ₁ * (‖x - u‖ ^ 2 / 2) := by
        ext u; ring
      rw [hf_eq]
      refine (h3norm.const_mul ℓ₁).congr_fderiv ?_
      ext v
      simp
      ring
    have hall := (h1.add h2).add h3
    refine hall.congr_fderiv ?_
    ext v
    simp [dφ]; ring
  refine ⟨hd, fun z w ↦ ?_, fun z w ↦ ?_⟩
  · have hupp := (hf.2.2.2 z w).2
    have hquad : ‖x - z‖ ^ 2 - ‖x - w‖ ^ 2 + 2 * ⟪x - w, z - w⟫ = ‖z - w‖ ^ 2 := by
      have hid : x - z = (x - w) - (z - w) := by abel
      rw [hid, norm_sub_sq_real (x - w) (z - w)]
      ring
    have hmul_quad : (ℓ₁ / 2) * ‖z - w‖ ^ 2 =
        (ℓ₁ / 2) * ‖x - z‖ ^ 2 - (ℓ₁ / 2) * ‖x - w‖ ^ 2 + ℓ₁ * ⟪x - w, z - w⟫ := by
      rw [← hquad]; ring
    have hlin : ⟪g x - g w - ℓ₁ • (x - w), z - w⟫ =
        ⟪g x, z⟫ - ⟪g x, w⟫ - ⟪g w, z - w⟫ - ℓ₁ * ⟪x - w, z - w⟫ := by
      simp only [inner_sub_left, real_inner_smul_left, inner_sub_right]
      ring
    dsimp only [φ, dφ]
    rw [hlin]
    linarith [hupp, hmul_quad]
  · have hlow := (hf.2.2.2 z w).1
    have hquad : ‖x - z‖ ^ 2 - ‖x - w‖ ^ 2 + 2 * ⟪x - w, z - w⟫ = ‖z - w‖ ^ 2 := by
      have hid : x - z = (x - w) - (z - w) := by abel
      rw [hid, norm_sub_sq_real (x - w) (z - w)]
      ring
    have hmul_quad : (ℓ₁ / 2) * ‖z - w‖ ^ 2 =
        (ℓ₁ / 2) * ‖x - z‖ ^ 2 - (ℓ₁ / 2) * ‖x - w‖ ^ 2 + ℓ₁ * ⟪x - w, z - w⟫ := by
      rw [← hquad]; ring
    have hlin : ⟪g x - g w - ℓ₁ • (x - w), z - w⟫ =
        ⟪g x, z⟫ - ⟪g x, w⟫ - ⟪g w, z - w⟫ - ℓ₁ * ⟪x - w, z - w⟫ := by
      simp only [inner_sub_left, real_inner_smul_left, inner_sub_right]
      ring
    dsimp only [φ, dφ]
    rw [hlin]
    linarith [hlow, hmul_quad]

/-- **Lemma 2 (`appendix.tex:24`, `smooth_bound`)**: If `f` is `(ℓ₁, ℓ₂)`-smooth with gradient `g`,
then `‖g x - g y‖² ≤ (ℓ₁ - ℓ₂) ⟪g x - g y, x - y⟫ + ℓ₁ ℓ₂ ‖x - y‖²`. -/
theorem smooth_bound {ℓ₁ ℓ₂ : ℝ} {f : H → ℝ} {g : H → H}
    (hf : IsLowerUpperSmooth ℓ₁ ℓ₂ f g) (x y : H) :
    ‖g x - g y‖ ^ 2 ≤ (ℓ₁ - ℓ₂) * ⟪g x - g y, x - y⟫ + ℓ₁ * ℓ₂ * ‖x - y‖ ^ 2 := by
  rcases eq_or_lt_of_le (add_nonneg hf.1 hf.2.1) with hsum0 | hsum_pos
  · have h10 : ℓ₁ = 0 := by linarith [hf.1, hf.2.1]
    have h20 : ℓ₂ = 0 := by linarith [hf.1, hf.2.1]
    subst h10 h20
    have hquad : ∀ u v : H, f u - f v - ⟪g v, u - v⟫ = 0 := fun u v ↦ by
      have h := hf.2.2.2 u v
      simp only [zero_div, neg_zero, zero_mul] at h
      exact le_antisymm h.2 h.1
    have h0 : ⟪g x - g y, x - y⟫ = 0 := by
      have ha := hquad x y
      have hb := hquad y x
      rw [show y - x = -(x - y) by abel, inner_neg_right] at hb
      rw [inner_sub_left]
      linarith
    have hdφ : ∀ z, ‖g x - g z‖ ^ 2 = 0 := fun z ↦ by
      have ha := aux_convex_smooth hf x
      set φ : H → ℝ := fun z ↦ -f z + ⟪g x, z⟫ + (0 / 2) * ‖x - z‖ ^ 2
      set dφ : H → H := fun z ↦ g x - g z - (0 : ℝ) • (x - z)
      have hmin : φ x ≤ φ (z - dφ z) := by
        have h1 := ha.2.1 (z - dφ z) x
        have h2 : dφ x = 0 := by simp [dφ]
        rw [h2, inner_zero_left, sub_zero, ge_iff_le, sub_nonneg] at h1
        exact h1
      have hstep := ha.2.2 (z - dφ z) z
      simp only [zero_div, zero_mul, add_zero, sub_sub_cancel_left, inner_neg_right,
        real_inner_self_eq_norm_sq] at hstep
      have hxz : φ z ≤ φ x := by
        have hax := ha.2.2 z x
        have h2 : dφ x = 0 := by simp [dφ]
        rw [h2, inner_zero_left, add_zero, zero_add, zero_div, zero_mul, add_zero] at hax
        exact hax
      have h1 : ‖dφ z‖ ^ 2 ≤ 0 := by linarith
      have hle : ‖g x - g z‖ ^ 2 ≤ 0 := by simpa [dφ] using h1
      exact le_antisymm hle (sq_nonneg _)
    rw [hdφ y, h0]
    simp
  · have step (a b : H) :
        -(ℓ₂ / 2) * ‖a - b‖ ^ 2 ≤ f a - f b - ⟪g b, a - b⟫ ∧
        ‖g a - g b + ℓ₁ • (b - a)‖ ^ 2 / (2 * (ℓ₁ + ℓ₂)) ≤
          -f b + ⟪g a, b⟫ + (ℓ₁ / 2) * ‖a - b‖ ^ 2 - (-f a + ⟪g a, a⟫) := by
      refine ⟨(hf.2.2.2 a b).1, ?_⟩
      have ha := aux_convex_smooth hf a
      set φ : H → ℝ := fun z ↦ -f z + ⟪g a, z⟫ + (ℓ₁ / 2) * ‖a - z‖ ^ 2
      set dφ : H → H := fun z ↦ g a - g z - ℓ₁ • (a - z)
      have hmin : φ a ≤ φ (b - (ℓ₁ + ℓ₂)⁻¹ • dφ b) := by
        have h1 := ha.2.1 (b - (ℓ₁ + ℓ₂)⁻¹ • dφ b) a
        have hd_a : dφ a = 0 := by simp [dφ]
        rw [hd_a, inner_zero_left, sub_zero, ge_iff_le, sub_nonneg] at h1
        exact h1
      have hdec := ha.2.2 (b - (ℓ₁ + ℓ₂)⁻¹ • dφ b) b
      have hdiff : b - (ℓ₁ + ℓ₂)⁻¹ • dφ b - b = -((ℓ₁ + ℓ₂)⁻¹ • dφ b) := by abel
      rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsum_pos), mul_pow] at hdec
      have halg : (ℓ₁ + ℓ₂)⁻¹ * ‖dφ b‖ ^ 2 -
          (ℓ₁ + ℓ₂) / 2 * (((ℓ₁ + ℓ₂)⁻¹) ^ 2 * ‖dφ b‖ ^ 2) =
          ‖dφ b‖ ^ 2 / (2 * (ℓ₁ + ℓ₂)) := by
        have hne : ℓ₁ + ℓ₂ ≠ 0 := hsum_pos.ne'
        field_simp [hne]
        ring
      have hdb : dφ b = g a - g b + ℓ₁ • (b - a) := by
        dsimp only [dφ]
        rw [show a - b = -(b - a) by abel, smul_neg, sub_neg_eq_add]
      rw [← hdb]
      have hfa : φ a = -f a + ⟪g a, a⟫ := by simp [φ]
      have hfb : φ b = -f b + ⟪g a, b⟫ + (ℓ₁ / 2) * ‖a - b‖ ^ 2 := rfl
      linarith [hmin, hdec, halg]
    have hxy := (step x y).2
    have hyx := (step y x).2
    rw [norm_sub_rev y x] at hyx
    have hadd : (‖g x - g y + ℓ₁ • (y - x)‖ ^ 2 + ‖g y - g x + ℓ₁ • (x - y)‖ ^ 2) /
        (2 * (ℓ₁ + ℓ₂)) ≤
        ⟪g x - g y, y - x⟫ + ℓ₁ * ‖x - y‖ ^ 2 := by
      have hin1 : (-f y + ⟪g x, y⟫ + ℓ₁ / 2 * ‖x - y‖ ^ 2 - (-f x + ⟪g x, x⟫)) +
          (-f x + ⟪g y, x⟫ + ℓ₁ / 2 * ‖x - y‖ ^ 2 - (-f y + ⟪g y, y⟫)) =
          ⟪g x - g y, y - x⟫ + ℓ₁ * ‖x - y‖ ^ 2 := by
        have he1 : ⟪g x, y⟫ - ⟪g x, x⟫ = ⟪g x, y - x⟫ := (inner_sub_right _ _ _).symm
        have he2 : ⟪g y, x⟫ - ⟪g y, y⟫ = -⟪g y, y - x⟫ := by
          rw [← inner_sub_right, show x - y = -(y - x) by abel, inner_neg_right]
        rw [inner_sub_left]
        linarith
      have hsum_le := add_le_add hxy hyx
      have hdiv_add : ‖g x - g y + ℓ₁ • (y - x)‖ ^ 2 / (2 * (ℓ₁ + ℓ₂)) +
          ‖g y - g x + ℓ₁ • (x - y)‖ ^ 2 / (2 * (ℓ₁ + ℓ₂)) =
          (‖g x - g y + ℓ₁ • (y - x)‖ ^ 2 + ‖g y - g x + ℓ₁ • (x - y)‖ ^ 2) /
            (2 * (ℓ₁ + ℓ₂)) := by ring
      linarith
    have hsame : g y - g x + ℓ₁ • (x - y) = -(g x - g y + ℓ₁ • (y - x)) := by
      rw [show x - y = -(y - x) by abel, smul_neg]; abel
    rw [hsame, norm_neg] at hadd
    have hhalf : (‖g x - g y + ℓ₁ • (y - x)‖ ^ 2 + ‖g x - g y + ℓ₁ • (y - x)‖ ^ 2) /
        (2 * (ℓ₁ + ℓ₂)) = ‖g x - g y + ℓ₁ • (y - x)‖ ^ 2 / (ℓ₁ + ℓ₂) := by
      have hne : ℓ₁ + ℓ₂ ≠ 0 := hsum_pos.ne'
      field_simp [hne]
      ring
    rw [hhalf] at hadd
    have hmul : ‖g x - g y + ℓ₁ • (y - x)‖ ^ 2 ≤
        (ℓ₁ + ℓ₂) * (⟪g x - g y, y - x⟫ + ℓ₁ * ‖x - y‖ ^ 2) := by
      rwa [div_le_iff₀ hsum_pos, mul_comm _ (ℓ₁ + ℓ₂)] at hadd
    have hexp : ‖g x - g y + ℓ₁ • (y - x)‖ ^ 2 =
        ‖g x - g y‖ ^ 2 + 2 * ℓ₁ * ⟪g x - g y, y - x⟫ + ℓ₁ ^ 2 * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev y x,
        real_inner_smul_right]
      ring
    have hyx_neg : ⟪g x - g y, y - x⟫ = -⟪g x - g y, x - y⟫ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right]
    rw [hexp, hyx_neg] at hmul
    nlinarith [hmul, mul_add (ℓ₁ + ℓ₂) (-⟪g x - g y, x - y⟫) (ℓ₁ * ‖x - y‖ ^ 2)]

/-- Every `(ℓ₁, ℓ₂)`-smooth function with `0 ≤ ℓ₁ ≤ ℓ₂` automatically has `ℓ₂`-Lipschitz gradient
(`‖g x - g y‖ ≤ ℓ₂ ‖x - y‖`), i.e., `TauCeti.HasLipschitzGrad ℓ₂ f g`, without requiring
an extra Lipschitz hypothesis. -/
theorem IsLowerUpperSmooth.norm_grad_sub_le {ℓ₁ ℓ₂ : ℝ} {f : H → ℝ} {g : H → H}
    (hf : IsLowerUpperSmooth ℓ₁ ℓ₂ f g) (hle : ℓ₁ ≤ ℓ₂) (x y : H) :
    ‖g x - g y‖ ≤ ℓ₂ * ‖x - y‖ := by
  have hsb := smooth_bound hf x y
  have hcs : -⟪g x - g y, x - y⟫ ≤ ‖g x - g y‖ * ‖x - y‖ := by
    have := abs_real_inner_le_norm (g x - g y) (x - y)
    linarith [neg_le_abs (⟪g x - g y, x - y⟫)]
  have h21 : 0 ≤ ℓ₂ - ℓ₁ := sub_nonneg.mpr hle
  have hpoly : (‖g x - g y‖ - ℓ₂ * ‖x - y‖) * (‖g x - g y‖ + ℓ₁ * ‖x - y‖) ≤ 0 := by
    nlinarith [hsb, mul_le_mul_of_nonneg_left hcs h21]
  by_contra hlt
  push Not at hlt
  have hpos1 : 0 < ‖g x - g y‖ - ℓ₂ * ‖x - y‖ := sub_pos.mpr hlt
  have hpos2 : 0 < ‖g x - g y‖ + ℓ₁ * ‖x - y‖ := by
    have hnn1 : 0 ≤ ℓ₂ * ‖x - y‖ := mul_nonneg hf.2.1 (norm_nonneg _)
    have hnn2 : 0 ≤ ℓ₁ * ‖x - y‖ := mul_nonneg hf.1 (norm_nonneg _)
    linarith
  linarith [mul_pos hpos1 hpos2]

theorem IsLowerUpperSmooth.hasLipschitzGrad {ℓ₁ ℓ₂ : ℝ} {f : H → ℝ} {g : H → H}
    (hf : IsLowerUpperSmooth ℓ₁ ℓ₂ f g) (hle : ℓ₁ ≤ ℓ₂) :
    TauCeti.HasLipschitzGrad ℓ₂ f g :=
  ⟨hf.2.1, hf.2.2.1, hf.norm_grad_sub_le hle⟩

/-- **Mirror Descent Lemma (`appendix.tex:48`, `mirror_desc`)** for real-valued strongly convex
regularizers `ψ : H → ℝ` using `TauCeti.proximalMap`:
if `ψ` is convex, continuous, and `σ`-strongly convex, and
`wHat = TauCeti.proximalMap (fun w ↦ (ψ w : EReal)) ⟨η, hη.le⟩ (wTilde - η • s)`
(i.e. `argmin_w { 1/(2η) ‖w - wTilde‖² + ⟪s, w⟫ + ψ w }`), then for every `u : H`:
`⟪s, wTilde - u⟫ + ψ wHat - ψ u ≤ ⟪s, wTilde - wHat⟫ + ‖u - wTilde‖²/(2η) -`
`(1 + σ η)‖u - wHat‖²/(2η) - ‖wTilde - wHat‖²/(2η)`. -/
theorem mirror_desc [CompleteSpace H] {ψ : H → ℝ} {σ η : ℝ} (hψ_strong : StrongConvexOn univ σ ψ)
    (hψ_cont : Continuous ψ) (hη : 0 < η) (hσ : 0 ≤ σ) (s wTilde u : H) :
    let wHat := TauCeti.proximalMap (fun w ↦ (ψ w : EReal)) ⟨η, hη.le⟩ (wTilde - η • s)
    ⟪s, wTilde - u⟫ + ψ wHat - ψ u ≤
      ⟪s, wTilde - wHat⟫ + ‖u - wTilde‖ ^ 2 / (2 * η) -
        (1 + σ * η) * ‖u - wHat‖ ^ 2 / (2 * η) - ‖wTilde - wHat‖ ^ 2 / (2 * η) ∧
    ⟪s, wTilde - u⟫ + ψ wHat - ψ u ≤
      (η / 2) * ‖s‖ ^ 2 + ‖u - wTilde‖ ^ 2 / (2 * η) -
        (1 + σ * η) * ‖u - wHat‖ ^ 2 / (2 * η) := by
  intro wHat
  let γ : ℝ≥0 := ⟨η, hη.le⟩
  have hγ_pos : 0 < γ := NNReal.coe_pos.mp hη
  let φ : H → EReal := fun w ↦ (ψ w : EReal)
  have hφ_prop : TauCeti.IsProper φ := TauCeti.isProper_coe ψ
  have hψ_conv : ConvexOn ℝ univ ψ := strongConvexOn_zero.mp (hψ_strong.mono hσ)
  have hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := by
    have heq : {p : H × ℝ | φ p.1 ≤ p.2} =
        {p | (if p.1 ∈ univ then (ψ p.1 : EReal) else ⊤) ≤ p.2} := by
      ext p; simp [φ]
    rw [heq]
    exact TauCeti.convexOn_iff_convex_epigraph_ite.mp hψ_conv
  have hφ_lsc : LowerSemicontinuous φ :=
    Continuous.lowerSemicontinuous (continuous_coe_real_ereal.comp hψ_cont)
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ_prop hφ_conv hφ_lsc hγ_pos
    (wTilde - η • s)
  change (η⁻¹ • (wTilde - η • s - wHat)) ∈ TauCeti.subdifferential (innerₗ H) φ wHat at hsub
  have hmem := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) ψ).mp hsub
  have hstrong_sub : ψ wHat + ⟪η⁻¹ • (wTilde - η • s - wHat), u - wHat⟫ +
      (σ / 2) * ‖u - wHat‖ ^ 2 ≤ ψ u := by
    have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ⟪η⁻¹ • (wTilde - η • s - wHat), u - wHat⟫ +
          (1 - t) * ((σ / 2) * ‖u - wHat‖ ^ 2) ≤ ψ u - ψ wHat := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      set z : H := (1 - t) • wHat + t • u
      have hz_diff : z - wHat = t • (u - wHat) := by
        dsimp only [z]; rw [smul_sub, sub_smul, one_smul]; abel
      have hsc := hψ_strong.2 (mem_univ wHat) (mem_univ u) (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
      have hm := hmem z
      simp only [innerₗ_apply_apply] at hm
      rw [hz_diff, real_inner_smul_left, real_inner_comm _ (u - wHat)] at hm
      rw [norm_sub_rev wHat u] at hsc
      simp only [smul_eq_mul] at hsc
      have hmul : t * (⟪η⁻¹ • (wTilde - η • s - wHat), u - wHat⟫ +
          (1 - t) * ((σ / 2) * ‖u - wHat‖ ^ 2)) ≤ t * (ψ u - ψ wHat) := by
        linarith
      exact le_of_mul_le_mul_left hmul ht.1
    have hlim : Tendsto (fun t : ℝ ↦ ⟪η⁻¹ • (wTilde - η • s - wHat), u - wHat⟫ +
          (1 - t) * ((σ / 2) * ‖u - wHat‖ ^ 2)) (𝓝[>] 0)
        (𝓝 (⟪η⁻¹ • (wTilde - η • s - wHat), u - wHat⟫ +
          (1 - (0 : ℝ)) * ((σ / 2) * ‖u - wHat‖ ^ 2))) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have hle := le_of_tendsto hlim hev2
    linarith
  have hstep1 : ⟪s, wTilde - u⟫ + ψ wHat - ψ u ≤
      ⟪s, wTilde - wHat⟫ + ‖u - wTilde‖ ^ 2 / (2 * η) -
        (1 + σ * η) * ‖u - wHat‖ ^ 2 / (2 * η) - ‖wTilde - wHat‖ ^ 2 / (2 * η) := by
    have hsplit : ⟪η⁻¹ • (wTilde - η • s - wHat), u - wHat⟫ =
        η⁻¹ * ⟪wTilde - wHat, u - wHat⟫ - ⟪s, u - wHat⟫ := by
      rw [real_inner_smul_left, show wTilde - η • s - wHat = (wTilde - wHat) - η • s by abel,
        inner_sub_left, real_inner_smul_left, mul_sub, ← mul_assoc, inv_mul_cancel₀ hη.ne',
        one_mul]
    have hid : 2 * ⟪wTilde - wHat, u - wHat⟫ =
        ‖wTilde - wHat‖ ^ 2 + ‖u - wHat‖ ^ 2 - ‖u - wTilde‖ ^ 2 := by
      have hu : u - wTilde = (u - wHat) - (wTilde - wHat) := by abel
      rw [hu, norm_sub_sq_real (u - wHat) (wTilde - wHat),
        real_inner_comm (u - wHat) (wTilde - wHat)]
      ring
    have hin_s : ⟪s, wTilde - u⟫ + ⟪s, u - wHat⟫ = ⟪s, wTilde - wHat⟫ := by
      rw [← inner_add_right, show (wTilde - u) + (u - wHat) = wTilde - wHat by abel]
    rw [hsplit] at hstrong_sub
    have h1 : ⟪s, wTilde - u⟫ + ψ wHat - ψ u ≤
        ⟪s, wTilde - wHat⟫ - η⁻¹ * ⟪wTilde - wHat, u - wHat⟫ - (σ / 2) * ‖u - wHat‖ ^ 2 := by
      linarith [hstrong_sub, hin_s]
    have h2 : -η⁻¹ * ⟪wTilde - wHat, u - wHat⟫ =
        ‖u - wTilde‖ ^ 2 / (2 * η) - ‖u - wHat‖ ^ 2 / (2 * η) -
          ‖wTilde - wHat‖ ^ 2 / (2 * η) := by
      field_simp [hη.ne']
      linarith [hid]
    have h3 : ‖u - wHat‖ ^ 2 / (2 * η) + (σ / 2) * ‖u - wHat‖ ^ 2 =
        (1 + σ * η) * ‖u - wHat‖ ^ 2 / (2 * η) := by
      field_simp [hη.ne']
    linarith [h1, h2, h3]
  refine ⟨hstep1, hstep1.trans ?_⟩
  have hyoung : ⟪s, wTilde - wHat⟫ ≤ (η / 2) * ‖s‖ ^ 2 + ‖wTilde - wHat‖ ^ 2 / (2 * η) := by
    have hcs : ⟪s, wTilde - wHat⟫ ≤ ‖s‖ * ‖wTilde - wHat‖ := real_inner_le_norm _ _
    have hsq : 0 ≤ (Real.sqrt η * ‖s‖ - (Real.sqrt η)⁻¹ * ‖wTilde - wHat‖) ^ 2 := sq_nonneg _
    have hsη : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt hη.le
    have hsi : ((Real.sqrt η)⁻¹) ^ 2 = η⁻¹ := by rw [inv_pow, hsη]
    have hmul : Real.sqrt η * (Real.sqrt η)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hη).ne'
    have hq : 2 * (‖s‖ * ‖wTilde - wHat‖) ≤ η * ‖s‖ ^ 2 + η⁻¹ * ‖wTilde - wHat‖ ^ 2 := by
      rw [sub_sq, mul_pow, mul_pow, hsη, hsi] at hsq
      have hmid : 2 * (Real.sqrt η * ‖s‖) * ((Real.sqrt η)⁻¹ * ‖wTilde - wHat‖) =
          2 * (‖s‖ * ‖wTilde - wHat‖) := by
        calc 2 * (Real.sqrt η * ‖s‖) * ((Real.sqrt η)⁻¹ * ‖wTilde - wHat‖)
            = 2 * (Real.sqrt η * (Real.sqrt η)⁻¹) * (‖s‖ * ‖wTilde - wHat‖) := by ring
          _ = 2 * (‖s‖ * ‖wTilde - wHat‖) := by rw [hmul, mul_one]
      linarith
    have hdiv : 2 * ⟪s, wTilde - wHat⟫ ≤ η * ‖s‖ ^ 2 + ‖wTilde - wHat‖ ^ 2 / η := by
      have h1 : η⁻¹ * ‖wTilde - wHat‖ ^ 2 = ‖wTilde - wHat‖ ^ 2 / η := by ring
      linarith [hcs, hq, h1]
    have heq2 : ‖wTilde - wHat‖ ^ 2 / η = 2 * (‖wTilde - wHat‖ ^ 2 / (2 * η)) := by ring
    have heq3 : η * ‖s‖ ^ 2 = 2 * ((η / 2) * ‖s‖ ^ 2) := by ring
    linarith [hdiv, heq2, heq3]
  linarith [hyoung]

/-- Componentwise characterization of the separable aggregated proximal operator
`argmin_z { m⁻¹ ∑ i, ψ(z_i) + ‖z - w‖² / (2 m η) }`: in `PiLp 2 (fun _ : Fin m ↦ H)`,
the separable proximal map equals coordinatewise `prox_{η, ψ}(w_i)`. -/
def aggProx {m : ℕ} (ψ : H → ℝ) (η : ℝ) (hη : 0 ≤ η) (w : PiLp 2 fun _ : Fin m ↦ H) :
    PiLp 2 fun _ : Fin m ↦ H :=
  WithLp.toLp 2 fun i ↦ TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) ⟨η, hη⟩ (w i)

omit [InnerProductSpace ℝ H] in
theorem aggProx_apply {m : ℕ} (ψ : H → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (w : PiLp 2 fun _ : Fin m ↦ H) (i : Fin m) :
    aggProx ψ η hη w i = TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) ⟨η, hη⟩ (w i) := rfl

theorem aggProx_eq_proximalMap_Psi [CompleteSpace H] {m : ℕ} (hm : 0 < m) {ψ : H → ℝ}
    (hψ_conv : ConvexOn ℝ univ ψ) (hψ_cont : Continuous ψ)
    {η : ℝ} (hη : 0 < η) (w : PiLp 2 fun _ : Fin m ↦ H) :
    aggProx ψ η hη.le w =
      TauCeti.proximalMap (fun z : PiLp 2 fun _ : Fin m ↦ H ↦
        (((m : ℝ)⁻¹ * ∑ i : Fin m, ψ (z i)) : EReal))
        ⟨m * η, mul_nonneg (Nat.cast_nonneg m) hη.le⟩ w := by
  let γm : ℝ≥0 := ⟨m * η, mul_nonneg (Nat.cast_nonneg m) hη.le⟩
  let γ : ℝ≥0 := ⟨η, hη.le⟩
  have hγm_pos : 0 < γm := mul_pos (Nat.cast_pos.mpr hm) hη
  have hγ_pos : 0 < γ := hη
  let Ψreal : (PiLp 2 fun _ : Fin m ↦ H) → ℝ :=
    fun z ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ψ (z i)
  let Ψ : (PiLp 2 fun _ : Fin m ↦ H) → EReal := fun z ↦ (Ψreal z : EReal)
  have hΨ_eq : (fun z : PiLp 2 fun _ : Fin m ↦ H ↦
      (((m : ℝ)⁻¹ * ∑ i : Fin m, ψ (z i)) : EReal)) = Ψ := rfl
  have hΨ_prop : TauCeti.IsProper Ψ := TauCeti.isProper_coe _
  have hΨ_real_conv : ConvexOn ℝ univ Ψreal := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsum : ∑ i : Fin m, ψ ((a • x + b • y) i) ≤
        ∑ i : Fin m, (a * ψ (x i) + b * ψ (y i)) :=
      Finset.sum_le_sum fun i _ ↦ hψ_conv.2 (mem_univ _) (mem_univ _) ha hb hab
    simp only [smul_eq_mul] at hsum ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hm_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
    nlinarith [mul_le_mul_of_nonneg_left hsum hm_nn]
  have hΨ_conv : Convex ℝ {p : (PiLp 2 fun _ : Fin m ↦ H) × ℝ | Ψ p.1 ≤ p.2} := by
    have heq : {p : (PiLp 2 fun _ : Fin m ↦ H) × ℝ | Ψ p.1 ≤ p.2} =
        {p | (if p.1 ∈ univ then (Ψreal p.1 : EReal) else ⊤) ≤ p.2} := by
      ext p; simp [Ψ]
    rw [heq]
    exact TauCeti.convexOn_iff_convex_epigraph_ite.mp hΨ_real_conv
  have hΨ_cont : Continuous Ψreal :=
    continuous_const.mul (by fun_prop)
  have hΨ_lsc : LowerSemicontinuous Ψ :=
    Continuous.lowerSemicontinuous (continuous_coe_real_ereal.comp hΨ_cont)
  change aggProx ψ η hη.le w = TauCeti.proximalMap Ψ γm w
  symm
  rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hΨ_prop hΨ_conv hΨ_lsc hγm_pos,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hΨ_prop hΨ_conv hγm_pos,
    show Ψ = fun z ↦ (Ψreal z : EReal) from rfl, TauCeti.mem_subdifferential_coe_iff]
  intro z
  have φ_prop : TauCeti.IsProper (fun w : H ↦ (ψ w : EReal)) := TauCeti.isProper_coe ψ
  have φ_conv : Convex ℝ {p : H × ℝ | (ψ p.1 : EReal) ≤ p.2} := by
    have heq : {p : H × ℝ | (ψ p.1 : EReal) ≤ p.2} =
        {p | (if p.1 ∈ univ then (ψ p.1 : EReal) else ⊤) ≤ p.2} := by
      ext p; simp
    rw [heq]; exact TauCeti.convexOn_iff_convex_epigraph_ite.mp hψ_conv
  have φ_lsc : LowerSemicontinuous (fun w : H ↦ (ψ w : EReal)) :=
    Continuous.lowerSemicontinuous (continuous_coe_real_ereal.comp hψ_cont)
  have hcoord : ∀ i : Fin m, ψ (aggProx ψ η hη.le w i) +
      η⁻¹ * ⟪w i - aggProx ψ η hη.le w i, z i - aggProx ψ η hη.le w i⟫ ≤ ψ (z i) := fun i ↦ by
    have hm := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) ψ).mp
      (TauCeti.smul_sub_proximalMap_mem_subdifferential φ_prop φ_conv φ_lsc hγ_pos (w i)) (z i)
    simp only [innerₗ_apply_apply, real_inner_smul_right] at hm
    rw [← aggProx_apply ψ η hη.le w i] at hm
    have hγ_coe : (γ : ℝ) = η := rfl
    rw [hγ_coe, real_inner_comm] at hm
    exact hm
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
  simp only [innerₗ_apply_apply, PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply,
    real_inner_smul_right, ← Finset.mul_sum]
  have hcoeff : ((γm : ℝ)⁻¹ * ∑ i : Fin m,
        ⟪z i - aggProx ψ η hη.le w i, w i - aggProx ψ η hη.le w i⟫) =
      (m : ℝ)⁻¹ * (η⁻¹ * ∑ i : Fin m,
        ⟪w i - aggProx ψ η hη.le w i, z i - aggProx ψ η hη.le w i⟫) := by
    have hγm_val : (γm : ℝ) = m * η := rfl
    rw [hγm_val]
    have hcomm : ∑ i : Fin m, ⟪z i - aggProx ψ η hη.le w i, w i - aggProx ψ η hη.le w i⟫ =
        ∑ i : Fin m, ⟪w i - aggProx ψ η hη.le w i, z i - aggProx ψ η hη.le w i⟫ :=
      Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
    rw [hcomm]
    field_simp [hm_pos.ne', hη.ne']
  rw [hcoeff]
  simpa [mul_add] using hmul

/-- **Lemma 5 (`appendix.tex:92`, `prox_lemma`)**:
Comparing `prox_{η, ψ}(w̄)` with the average of `prox_{η, ψ}(w_i)`:
`m ‖prox_{η, ψ}(w̄) - m⁻¹ ∑ i, prox_{η, ψ}(w_i)‖² ≤ ‖w - 1 w̄‖²`. -/
theorem prox_lemma [CompleteSpace H] {m : ℕ} (hm : 0 < m) {ψ : H → ℝ} (hψ_conv : ConvexOn ℝ univ ψ)
    (hψ_cont : Continuous ψ) {η : ℝ} (hη : 0 < η) (w : PiLp 2 fun _ : Fin m ↦ H) :
    let wBar : H := TauCeti.finiteMean ℝ w
    let p : PiLp 2 fun _ : Fin m ↦ H := aggProx ψ η hη.le w
    (m : ℝ) * ‖TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) ⟨η, hη.le⟩ wBar -
        TauCeti.finiteMean ℝ p‖ ^ 2 ≤
      ∑ i : Fin m, ‖w i - wBar‖ ^ 2 := by
  intro wBar p
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let γ : ℝ≥0 := ⟨η, hη.le⟩
  have hγ_pos : 0 < γ := hη
  have φ_prop : TauCeti.IsProper (fun z ↦ (ψ z : EReal)) := TauCeti.isProper_coe ψ
  have φ_conv : Convex ℝ {q : H × ℝ | (ψ q.1 : EReal) ≤ q.2} := by
    have heq : {q : H × ℝ | (ψ q.1 : EReal) ≤ q.2} =
        {q | (if q.1 ∈ univ then (ψ q.1 : EReal) else ⊤) ≤ q.2} := by ext q; simp
    rw [heq]; exact TauCeti.convexOn_iff_convex_epigraph_ite.mp hψ_conv
  have φ_lsc : LowerSemicontinuous (fun z ↦ (ψ z : EReal)) :=
    Continuous.lowerSemicontinuous (continuous_coe_real_ereal.comp hψ_cont)
  have hlip := TauCeti.lipschitzWith_proximalMap φ_prop φ_conv φ_lsc hγ_pos
  have hsum_diff : TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ wBar -
      TauCeti.finiteMean ℝ p =
      (m : ℝ)⁻¹ • ∑ i : Fin m,
        (TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ wBar - p i) := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
  have hnorm_sum : ‖∑ i : Fin m,
      (TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ wBar - p i)‖ ≤
      ∑ i : Fin m, ‖wBar - w i‖ := by
    calc ‖∑ i : Fin m, (TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ wBar - p i)‖
        ≤ ∑ i : Fin m, ‖TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ wBar - p i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ‖wBar - w i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hd := hlip.dist_le_mul wBar (w i)
          have hpi : p i = TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ (w i) := rfl
          rw [hpi]
          simpa [dist_eq_norm] using hd
  have hsq : (∑ i : Fin m, ‖wBar - w i‖) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ‖w i - wBar‖ ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin m ↦ ‖wBar - w i‖)
    simpa [Fintype.card_fin, norm_sub_rev] using hcs
  have h1 : ‖TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ wBar -
      TauCeti.finiteMean ℝ p‖ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wBar - w i‖ := by
    rw [hsum_diff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    exact mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hm_pos.le)
  have h1sq : ‖TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ wBar -
      TauCeti.finiteMean ℝ p‖ ^ 2 ≤
      ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * ∑ i : Fin m, ‖w i - wBar‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
  calc (m : ℝ) * ‖TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ wBar -
        TauCeti.finiteMean ℝ p‖ ^ 2
      ≤ (m : ℝ) * (((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * ∑ i : Fin m, ‖w i - wBar‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1sq hm_pos.le
    _ = ∑ i : Fin m, ‖w i - wBar‖ ^ 2 := by field_simp [hm_pos.ne']

end SmoothnessAndProx

section GeometricExpectations

private lemma integrable_geometricMeasure_iff {p : unitInterval} (hp : p ≠ 0) {D : ℕ → ℝ} :
    Integrable D (geometricMeasure p) ↔
      Summable fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * (p : ℝ) * ‖D n‖ := by
  have hmu : geometricMeasure p =
      Measure.sum fun n : ℕ ↦ geometricMeasure p {n} • Measure.dirac n :=
    (Measure.sum_smul_dirac (geometricMeasure p)).symm
  rw [hmu, integrable_sum_dirac_iff (fun n ↦ measure_ne_top _ _)]
  refine summable_congr fun n ↦ ?_
  have hnn : 0 ≤ (1 - (p : ℝ)) ^ n * (p : ℝ) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) p.2.1
  rw [geometricMeasure_singleton hp n, ENNReal.toReal_ofReal hnn]

/-- **Lemma 1 (`appendix.tex:14`, `geom`)**, non-singular probability identity:
for any `p : unitInterval` and any integrable sequence `D : ℕ → ℝ` with respect to
`geometricMeasure p`,
`∫ n, D n ∂geometricMeasure p = (1 - p) * ∫ n, D (n + 1) ∂geometricMeasure p + p * D 0`.
Avoids dividing by `1 - p` so it also holds cleanly at `p = 1`. -/
theorem geometricMeasure_integral_eq {p : unitInterval} (hp : p ≠ 0) {D : ℕ → ℝ}
    (hD : Integrable D (geometricMeasure p)) :
    ∫ n : ℕ, D n ∂(geometricMeasure p) =
      (1 - (p : ℝ)) * ∫ n : ℕ, D (n + 1) ∂(geometricMeasure p) + (p : ℝ) * D 0 := by
  have hsum_D : Summable fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * (p : ℝ) * ‖D n‖ :=
    (integrable_geometricMeasure_iff hp).mp hD
  have hsum_D1 : Summable fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * (p : ℝ) * ‖D (n + 1)‖ := by
    have hshift : Summable fun n : ℕ ↦ (1 - (p : ℝ)) ^ (n + 1) * (p : ℝ) * ‖D (n + 1)‖ :=
      (summable_nat_add_iff 1).mpr hsum_D
    by_cases hp1 : (p : ℝ) = 1
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by simpa using hn
      simp [hp1, hn0]
    · have hpos : 0 < 1 - (p : ℝ) := sub_pos.mpr (lt_of_le_of_ne p.2.2 hp1)
      have hmul := hshift.mul_left (1 - (p : ℝ))⁻¹
      refine hmul.congr fun n ↦ ?_
      rw [pow_succ']
      field_simp [hpos.ne']
  have hInt1 : Integrable (fun n : ℕ ↦ D (n + 1)) (geometricMeasure p) :=
    (integrable_geometricMeasure_iff hp).mpr hsum_D1
  rw [integral_countable hD, integral_countable hInt1]
  have htsum_eq : ∀ f : ℕ → ℝ,
      Summable (fun n ↦ (1 - (p : ℝ)) ^ n * (p : ℝ) * ‖f n‖) →
      (∑' n : ℕ, (geometricMeasure p).real {n} • f n) =
        ∑' n : ℕ, (1 - (p : ℝ)) ^ n * (p : ℝ) * f n := fun f _ ↦ by
    refine tsum_congr fun n ↦ ?_
    have hnn : 0 ≤ (1 - (p : ℝ)) ^ n * (p : ℝ) :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) p.2.1
    rw [measureReal_def, geometricMeasure_singleton hp n, ENNReal.toReal_ofReal hnn, smul_eq_mul]
  rw [htsum_eq D hsum_D, htsum_eq (fun n ↦ D (n + 1)) hsum_D1]
  have hsm_signed : Summable fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * (p : ℝ) * D n := by
    refine Summable.of_norm_bounded hsum_D fun n ↦ ?_
    have hnn : 0 ≤ (1 - (p : ℝ)) ^ n * (p : ℝ) :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) p.2.1
    rw [norm_mul, Real.norm_of_nonneg hnn]
  rw [hsm_signed.tsum_eq_zero_add]
  have h0 : (1 - (p : ℝ)) ^ 0 * (p : ℝ) * D 0 = (p : ℝ) * D 0 := by simp
  have hrest : (∑' n : ℕ, (1 - (p : ℝ)) ^ (n + 1) * (p : ℝ) * D (n + 1)) =
      (1 - (p : ℝ)) * ∑' n : ℕ, (1 - (p : ℝ)) ^ n * (p : ℝ) * D (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ']
    ring
  rw [h0, hrest, add_comm]

theorem geometricMeasure_integral_sub_succ {p : unitInterval} (hp : p ≠ 0) {D : ℕ → ℝ}
    (hD : Integrable D (geometricMeasure p))
    (hD1 : Integrable (fun n : ℕ ↦ D (n + 1)) (geometricMeasure p)) :
    (1 - (p : ℝ)) * ∫ n : ℕ, (D n - D (n + 1)) ∂(geometricMeasure p) =
      (p : ℝ) * (D 0 - ∫ n : ℕ, D n ∂(geometricMeasure p)) := by
  have heq := geometricMeasure_integral_eq hp hD
  rw [integral_sub hD hD1]
  linarith [heq]

end GeometricExpectations

section FastMixDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m : ℕ}

/-- Optimal parameter `η = (1 + √(1 - λ₂(W)²))⁻¹` used in Algorithm 2 (`FastMix`, `main.tex:561`).
Note `Matrix.chebyshevGossipParam` uses `(1 - √(1 - λ₂²)) / (1 + √(1 - λ₂²))`, whereas
Algorithm 2 directly uses `(1 + √(1 - λ₂²))⁻¹`; the resulting two-step recurrence and
contracted spectral norm match via `accGossipState`. -/
def fastMixParam {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsHermitian) : ℝ :=
  (1 + Real.sqrt (1 - Matrix.secondLargestEigenvalue hW ^ 2))⁻¹

theorem fastMixParam_def {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsHermitian) :
    fastMixParam hW = (1 + Real.sqrt (1 - Matrix.secondLargestEigenvalue hW ^ 2))⁻¹ := rfl

theorem fastMixParam_pos {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsHermitian) :
    0 < fastMixParam hW :=
  inv_pos.mpr (by linarith [Real.sqrt_nonneg (1 - Matrix.secondLargestEigenvalue hW ^ 2)])

theorem fastMixParam_le_one {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsHermitian) :
    fastMixParam hW ≤ 1 := by
  rw [fastMixParam_def]
  exact inv_le_one_of_one_le₀
    (by linarith [Real.sqrt_nonneg (1 - Matrix.secondLargestEigenvalue hW ^ 2)])

/-- `FastMix(w₀, M, W)` (`main.tex:560`), iterating `M` times from `x^{-1} = x^0 = w₀` via
`Matrix.accGossipState W (fastMixParam hW) w₀ M`. For `M + 1` iterations as literally written in
`for k = 0..M` (`main.tex:564`), both `fastMix W hW w₀ M` and `fastMix W hW w₀ (M + 1)` enjoy the
contraction guarantee in `FastMix.lean`. -/
def fastMix (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.IsHermitian)
    (w₀ : PiLp 2 fun _ : Fin m ↦ H) (M : ℕ) : PiLp 2 fun _ : Fin m ↦ H :=
  (Matrix.accGossipState W (fastMixParam hW) w₀ M).2

theorem fastMix_def (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.IsHermitian)
    (w₀ : PiLp 2 fun _ : Fin m ↦ H) (M : ℕ) :
    fastMix W hW w₀ M = (Matrix.accGossipState W (fastMixParam hW) w₀ M).2 := rfl

@[simp] theorem fastMix_zero (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.IsHermitian)
    (w₀ : PiLp 2 fun _ : Fin m ↦ H) :
    fastMix W hW w₀ 0 = w₀ := rfl

end FastMixDef

section DecentralizedProblem

/-- Problem specification for decentralized composite sum-of-nonconvex optimization
(`main.tex:217, 383`): `m` agents (`m > 0`), `n` nonconvex component functions per agent (`n > 0`),
global smooth objective `f(x) = (m n)⁻¹ ∑ i j f_{i,j}(x)`, regularizer `ψ`, with `f` `L`-smooth
& `σ_f`-strongly convex, `ψ` `σ_ψ`-strongly convex and continuous, each `f_{i,j}` `(ℓ₁, ℓ₂)`-smooth
with `0 ≤ ℓ₁ ≤ ℓ₂`, and `W` gossip-mixing (`Matrix.IsGossipMixing W`). -/
structure ProblemSpec (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m n : ℕ) where
  hm : 0 < m
  hn : 0 < n
  /-- Local nonconvex component objectives `f_{i,j} : H → ℝ` for agent `i` and sample `j`. -/
  fComp : Fin m → Fin n → H → ℝ
  /-- Gradient fields `∇f_{i,j} : H → H` for each component function `f_{i,j}`. -/
  gComp : Fin m → Fin n → H → H
  /-- Shared convex regularizer `ψ : H → ℝ`. -/
  ψ : H → ℝ
  /-- Global smoothness constant `L > 0` of `f`. -/
  L : ℝ
  /-- Upper smoothness constant `ℓ₁ ≥ 0` of each component `f_{i,j}`. -/
  ℓ₁ : ℝ
  /-- Lower smoothness constant `ℓ₂ > 0` of each component `f_{i,j}` (`ℓ₁ ≤ ℓ₂`). -/
  ℓ₂ : ℝ
  /-- Strong convexity parameter `σ_f ≥ 0` of global smooth objective `f`. -/
  σf : ℝ
  /-- Strong convexity parameter `σ_ψ ≥ 0` of regularizer `ψ`. -/
  σψ : ℝ
  hL_pos : 0 < L
  hℓ₁_nonneg : 0 ≤ ℓ₁
  hℓ₁_le_ℓ₂ : ℓ₁ ≤ ℓ₂
  hℓ₂_pos : 0 < ℓ₂
  hσf_nonneg : 0 ≤ σf
  hσψ_nonneg : 0 ≤ σψ
  hσ_pos : 0 < σf + σψ
  hcomp_smooth : ∀ i j, IsLowerUpperSmooth ℓ₁ ℓ₂ (fComp i j) (gComp i j)
  hf_smooth : TauCeti.HasLipschitzGrad L
    (fun x ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, fComp i j x)
    (fun x ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, (n : ℝ)⁻¹ • ∑ j : Fin n, gComp i j x)
  hf_strong : StrongConvexOn univ σf
    (fun x ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, fComp i j x)
  hψ_strong : StrongConvexOn univ σψ ψ
  hψ_cont : Continuous ψ
  /-- Symmetric doubly-stochastic gossip mixing matrix `W` across the `m` agents. -/
  W : Matrix (Fin m) (Fin m) ℝ
  hW_gm : Matrix.IsGossipMixing W

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

/-- Local finite-sum objective `f_i(x) = n⁻¹ ∑ j, f_{i,j}(x)`. -/
def localObj (P : ProblemSpec H m n) (i : Fin m) (x : H) : ℝ :=
  TauCeti.finiteSumObj (P.fComp i) x

theorem localObj_def (P : ProblemSpec H m n) (i : Fin m) (x : H) :
    localObj P i x = (n : ℝ)⁻¹ * ∑ j : Fin n, P.fComp i j x :=
  TauCeti.finiteSumObj_def (P.fComp i) x

/-- Local gradient `∇f_i(x) = n⁻¹ ∑ j, ∇f_{i,j}(x)`. -/
def localGrad (P : ProblemSpec H m n) (i : Fin m) (x : H) : H :=
  TauCeti.finiteSumGrad (P.gComp i) x

theorem localGrad_def (P : ProblemSpec H m n) (i : Fin m) (x : H) :
    localGrad P i x = (n : ℝ)⁻¹ • ∑ j : Fin n, P.gComp i j x :=
  TauCeti.finiteSumGrad_def (P.gComp i) x

/-- Global smooth part `f(x) = m⁻¹ ∑ i, f_i(x)`. -/
def globalSmooth (P : ProblemSpec H m n) (x : H) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, localObj P i x

theorem globalSmooth_def (P : ProblemSpec H m n) (x : H) :
    globalSmooth P x = (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, P.fComp i j x := rfl

/-- Global smooth gradient `∇f(x) = m⁻¹ ∑ i, ∇f_i(x)`. -/
def globalGrad (P : ProblemSpec H m n) (x : H) : H :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i x

theorem globalGrad_def (P : ProblemSpec H m n) (x : H) :
    globalGrad P x = (m : ℝ)⁻¹ • ∑ i : Fin m, (n : ℝ)⁻¹ • ∑ j : Fin n, P.gComp i j x := rfl

/-- Global composite objective `F(x) = f(x) + ψ(x)` (`main.tex:218`, Eq. `(1)`). -/
def compObj (P : ProblemSpec H m n) (x : H) : ℝ :=
  globalSmooth P x + P.ψ x

theorem compObj_def (P : ProblemSpec H m n) (x : H) :
    compObj P x = globalSmooth P x + P.ψ x := rfl

/-- Total strong convexity parameter `σ = σ_f + σ_ψ > 0` (`main.tex:406`). -/
def totalStrong (P : ProblemSpec H m n) : ℝ := P.σf + P.σψ

theorem totalStrong_def (P : ProblemSpec H m n) : totalStrong P = P.σf + P.σψ := rfl

theorem totalStrong_pos (P : ProblemSpec H m n) : 0 < totalStrong P := P.hσ_pos

theorem globalSmooth_convex (P : ProblemSpec H m n) : ConvexOn ℝ univ (globalSmooth P) :=
  strongConvexOn_zero.mp (P.hf_strong.mono P.hσf_nonneg)

theorem ψ_convex (P : ProblemSpec H m n) : ConvexOn ℝ univ P.ψ :=
  strongConvexOn_zero.mp (P.hψ_strong.mono P.hσψ_nonneg)

theorem compObj_strongConvex (P : ProblemSpec H m n) :
    StrongConvexOn univ (totalStrong P) (compObj P) := by
  have hf := P.hf_strong
  have hψ := P.hψ_strong
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 hx hy ha hb hab
  have h2 := hψ.2 hx hy ha hb hab
  simp only [compObj_def, totalStrong_def, smul_eq_mul] at *
  have hg1 : globalSmooth P (a • x + b • y) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, P.fComp i j (a • x + b • y) := rfl
  have hgx : globalSmooth P x =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, P.fComp i j x := rfl
  have hgy : globalSmooth P y =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, P.fComp i j y := rfl
  rw [hg1, hgx, hgy]
  linarith

theorem localGrad_isLowerUpperSmooth (P : ProblemSpec H m n) (i : Fin m) :
    IsLowerUpperSmooth P.ℓ₁ P.ℓ₂ (localObj P i) (localGrad P i) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.hn
  refine ⟨P.hℓ₁_nonneg, P.hℓ₂_pos.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun u ↦ ∑ j : Fin n, P.fComp i j u)
        (∑ j : Fin n, innerSL ℝ (P.gComp i j x)) x :=
      HasFDerivAt.fun_sum fun j _ ↦ (P.hcomp_smooth i j).2.2.1 x
    have hmul := hsum.const_mul (n : ℝ)⁻¹
    refine hmul.congr_fderiv ?_
    ext v
    simp [localGrad_def]
  · have hsum_low : ∑ j : Fin n, (-(P.ℓ₂ / 2) * ‖x - y‖ ^ 2) ≤
        ∑ j : Fin n, (P.fComp i j x - P.fComp i j y - ⟪P.gComp i j y, x - y⟫) :=
      Finset.sum_le_sum fun j _ ↦ ((P.hcomp_smooth i j).2.2.2 x y).1
    have hsum_upp : ∑ j : Fin n, (P.fComp i j x - P.fComp i j y - ⟪P.gComp i j y, x - y⟫) ≤
        ∑ j : Fin n, ((P.ℓ₁ / 2) * ‖x - y‖ ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ ((P.hcomp_smooth i j).2.2.2 x y).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_sub_distrib] at hsum_low hsum_upp
    have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
    have h1 := mul_le_mul_of_nonneg_left hsum_low hinv
    have h2 := mul_le_mul_of_nonneg_left hsum_upp hinv
    have heq : (n : ℝ)⁻¹ * (∑ j : Fin n, P.fComp i j x - ∑ j : Fin n, P.fComp i j y -
        ∑ j : Fin n, ⟪P.gComp i j y, x - y⟫) =
        localObj P i x - localObj P i y - ⟪localGrad P i y, x - y⟫ := by
      simp only [localObj_def, localGrad_def, real_inner_smul_left, sum_inner]
      ring
    have hc1 : (n : ℝ)⁻¹ * ((n : ℝ) * (-(P.ℓ₂ / 2) * ‖x - y‖ ^ 2)) =
        -(P.ℓ₂ / 2) * ‖x - y‖ ^ 2 := by field_simp [hn_pos.ne']
    have hc2 : (n : ℝ)⁻¹ * ((n : ℝ) * ((P.ℓ₁ / 2) * ‖x - y‖ ^ 2)) =
        (P.ℓ₁ / 2) * ‖x - y‖ ^ 2 := by field_simp [hn_pos.ne']
    rw [heq, hc1] at h1
    rw [heq, hc2] at h2
    exact ⟨h1, h2⟩

theorem localGrad_norm_sub_le (P : ProblemSpec H m n) (i : Fin m) (x y : H) :
    ‖localGrad P i x - localGrad P i y‖ ≤ P.ℓ₂ * ‖x - y‖ :=
  (localGrad_isLowerUpperSmooth P i).norm_grad_sub_le P.hℓ₁_le_ℓ₂ x y

theorem globalSmooth_hasLipschitzGrad (P : ProblemSpec H m n) :
    TauCeti.HasLipschitzGrad P.L (globalSmooth P) (globalGrad P) := P.hf_smooth

theorem globalSmooth_isLowerUpperSmooth (P : ProblemSpec H m n) :
    IsLowerUpperSmooth P.ℓ₁ P.ℓ₂ (globalSmooth P) (globalGrad P) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
  refine ⟨P.hℓ₁_nonneg, P.hℓ₂_pos.le, P.hf_smooth.hasFDerivAt, fun x y ↦ ?_⟩
  have hsum_low : ∑ i : Fin m, (-(P.ℓ₂ / 2) * ‖x - y‖ ^ 2) ≤
      ∑ i : Fin m, (localObj P i x - localObj P i y - ⟪localGrad P i y, x - y⟫) :=
    Finset.sum_le_sum fun i _ ↦ ((localGrad_isLowerUpperSmooth P i).2.2.2 x y).1
  have hsum_upp : ∑ i : Fin m, (localObj P i x - localObj P i y - ⟪localGrad P i y, x - y⟫) ≤
      ∑ i : Fin m, ((P.ℓ₁ / 2) * ‖x - y‖ ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ ((localGrad_isLowerUpperSmooth P i).2.2.2 x y).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_sub_distrib] at hsum_low hsum_upp
  have hinv : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
  have h1 := mul_le_mul_of_nonneg_left hsum_low hinv
  have h2 := mul_le_mul_of_nonneg_left hsum_upp hinv
  have heq : (m : ℝ)⁻¹ * (∑ i : Fin m, localObj P i x - ∑ i : Fin m, localObj P i y -
      ∑ i : Fin m, ⟪localGrad P i y, x - y⟫) =
      globalSmooth P x - globalSmooth P y - ⟪globalGrad P y, x - y⟫ := by
    simp only [globalSmooth, globalGrad, real_inner_smul_left, sum_inner]
    ring
  have hc1 : (m : ℝ)⁻¹ * ((m : ℝ) * (-(P.ℓ₂ / 2) * ‖x - y‖ ^ 2)) =
      -(P.ℓ₂ / 2) * ‖x - y‖ ^ 2 := by field_simp [hm_pos.ne']
  have hc2 : (m : ℝ)⁻¹ * ((m : ℝ) * ((P.ℓ₁ / 2) * ‖x - y‖ ^ 2)) =
      (P.ℓ₁ / 2) * ‖x - y‖ ^ 2 := by field_simp [hm_pos.ne']
  rw [heq, hc1] at h1
  rw [heq, hc2] at h2
  exact ⟨h1, h2⟩

/-- Convexity of `f` turns `smooth_bound` into
`∑_{i,j} ‖g_{i,j}(x) - g_{i,j}(y)‖² / (m n) ≤ ℓ₁ ℓ₂ ‖x - y‖²`, which holds **at consensus** even
though individual nonconvex `f_{i,j}` fail `√(ℓ₁ ℓ₂)`-Lipschitzness! -/
theorem avg_sq_norm_compGrad_sub_le (P : ProblemSpec H m n) (x y : H) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
        ‖P.gComp i j x - P.gComp i j y‖ ^ 2 ≤
      P.ℓ₁ * P.ℓ₂ * ‖x - y‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.hn
  have hcomp : ∀ i j, ‖P.gComp i j x - P.gComp i j y‖ ^ 2 ≤
      (P.ℓ₁ - P.ℓ₂) * ⟪P.gComp i j x - P.gComp i j y, x - y⟫ +
        P.ℓ₁ * P.ℓ₂ * ‖x - y‖ ^ 2 :=
    fun i j ↦ smooth_bound (P.hcomp_smooth i j) x y
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcomp i j)
      (inv_nonneg.mpr hn_pos.le)
  have hsm := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hm_pos.le)
  have hrhs : (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
      ((P.ℓ₁ - P.ℓ₂) * ⟪P.gComp i j x - P.gComp i j y, x - y⟫ + P.ℓ₁ * P.ℓ₂ * ‖x - y‖ ^ 2) =
      (P.ℓ₁ - P.ℓ₂) * ⟪globalGrad P x - globalGrad P y, x - y⟫ + P.ℓ₁ * P.ℓ₂ * ‖x - y‖ ^ 2 := by
    have hinner : (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
        ⟪P.gComp i j x - P.gComp i j y, x - y⟫ =
        ⟪globalGrad P x - globalGrad P y, x - y⟫ := by
      simp only [globalGrad_def, inner_sub_left, real_inner_smul_left, sum_inner]
      simp only [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
    have hconst : (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ _j : Fin n,
        (P.ℓ₁ * P.ℓ₂ * ‖x - y‖ ^ 2) = P.ℓ₁ * P.ℓ₂ * ‖x - y‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne', hn_pos.ne']
    calc (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
          ((P.ℓ₁ - P.ℓ₂) * ⟪P.gComp i j x - P.gComp i j y, x - y⟫ + P.ℓ₁ * P.ℓ₂ * ‖x - y‖ ^ 2)
        = (P.ℓ₁ - P.ℓ₂) * ((m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
            ⟪P.gComp i j x - P.gComp i j y, x - y⟫) +
          (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ _j : Fin n, (P.ℓ₁ * P.ℓ₂ * ‖x - y‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
          ring
      _ = (P.ℓ₁ - P.ℓ₂) * ⟪globalGrad P x - globalGrad P y, x - y⟫ +
            P.ℓ₁ * P.ℓ₂ * ‖x - y‖ ^ 2 := by rw [hinner, hconst]
  have hsum : (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
        ‖P.gComp i j x - P.gComp i j y‖ ^ 2 ≤
      (P.ℓ₁ - P.ℓ₂) * ⟪globalGrad P x - globalGrad P y, x - y⟫ +
        P.ℓ₁ * P.ℓ₂ * ‖x - y‖ ^ 2 := by linarith [hsm, hrhs]
  have hmono : 0 ≤ ⟪globalGrad P x - globalGrad P y, x - y⟫ := by
    have h1 := (globalSmooth_convex P).add_inner_le_of_hasFDerivAt
      ((globalSmooth_hasLipschitzGrad P).hasFDerivAt x) y
    have h2 := (globalSmooth_convex P).add_inner_le_of_hasFDerivAt
      ((globalSmooth_hasLipschitzGrad P).hasFDerivAt y) x
    rw [show y - x = -(x - y) by abel, inner_neg_right] at h1
    rw [inner_sub_left]
    linarith
  have hneg : (P.ℓ₁ - P.ℓ₂) * ⟪globalGrad P x - globalGrad P y, x - y⟫ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr P.hℓ₁_le_ℓ₂) hmono
  linarith

/-- On a Hilbert space `H`, `compObj P` admits a unique global minimizer `xStar`. -/
theorem existsUnique_minimizer [CompleteSpace H] (P : ProblemSpec H m n) :
    ∃! xStar : H, IsMinOn (compObj P) univ xStar := by
  let ψE : H → EReal := fun x ↦ (P.ψ x : EReal)
  have hψ_prop : TauCeti.IsProper ψE := TauCeti.isProper_coe P.ψ
  have hψ_lsc : LowerSemicontinuous ψE :=
    Continuous.lowerSemicontinuous (continuous_coe_real_ereal.comp P.hψ_cont)
  have hψ_conv : Convex ℝ {p : H × ℝ | ψE p.1 ≤ p.2} := by
    have heq : {p : H × ℝ | ψE p.1 ≤ p.2} =
        {p | (if p.1 ∈ univ then (P.ψ p.1 : EReal) else ⊤) ≤ p.2} := by ext p; simp [ψE]
    rw [heq]; exact TauCeti.convexOn_iff_convex_epigraph_ite.mp (ψ_convex P)
  have hcomp_lsc : LowerSemicontinuousOn (compObj P) univ :=
    (P.hf_smooth.continuous.add P.hψ_cont).continuousOn.lowerSemicontinuousOn
  let zeroE : H → EReal := fun _ ↦ (0 : EReal)
  have hz_prop : TauCeti.IsProper zeroE := TauCeti.isProper_coe (0 : H → ℝ)
  have hz_lsc : LowerSemicontinuous zeroE := lowerSemicontinuous_const
  have hz_conv : Convex ℝ {p : H × ℝ | zeroE p.1 ≤ p.2} := by
    have heq : {p : H × ℝ | zeroE p.1 ≤ p.2} =
        {p | (if p.1 ∈ univ then ((0 : H → ℝ) p.1 : EReal) else ⊤) ≤ p.2} := by ext p; simp [zeroE]
    rw [heq]; exact TauCeti.convexOn_iff_convex_epigraph_ite.mp (convexOn_const (0 : ℝ) convex_univ)
  obtain ⟨xStar, ⟨_, hmin⟩, huniq⟩ := TauCeti.existsUnique_isMinOn_compositeObj_of_strongConvexOn
    (G := compObj P) (ψ := zeroE) isClosed_univ (subset_univ _) hz_prop hz_lsc hz_conv
    P.hσ_pos (compObj_strongConvex P) hcomp_lsc
  have hdom : {x : H | zeroE x ≠ ⊤} = univ := by ext x; simp [zeroE]
  have hobj : TauCeti.compositeObj (compObj P) zeroE = compObj P := by
    ext x; simp [TauCeti.compositeObj_def, zeroE]
  rw [hdom, hobj] at hmin
  exact ⟨xStar, hmin, fun y hy ↦ huniq y ⟨EReal.coe_ne_top _, by rwa [hdom, hobj]⟩⟩

end DecentralizedProblem

end Papers.arxiv_2402_02356

end
