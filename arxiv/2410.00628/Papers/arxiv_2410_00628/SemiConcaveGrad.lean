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

public import PaperLib.Analysis.Convex.SemiConcave
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Gradient Control on Semi-Concave and Semi-Convex Functions

Complete formalization of Section 2 (*Control on the gradient of semi-concave functions*) of
Victor Issa, *Weak-Strong Uniqueness Principle for Hamilton-Jacobi Equations*
(`arXiv:2410.00628`), on canonical finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin D)`
for arbitrary `D : ℕ` (including `D = 0`).

1. **Convex-combination characterizations and `C^{1,1}` criterion**: equivalences between
   paraboloid semi-convexity/semi-concavity (`TauCeti.IsSemiConvexOn` and
   `TauCeti.IsSemiConcaveOn` on `Set.univ`) and the `λ ∈ [0, 1]` midpoint-type quadratic
   deviation inequalities via the Hilbert-space convex-combination norm identity, together with
   simultaneous `L`-semi-concavity and `L`-semi-convexity of differentiable functions with
   `L`-Lipschitz gradient.
2. **Continuity, `L^∞` membership, and paraboloid slope bound**: continuity of globally
   semi-concave or semi-convex functions on `EuclideanSpace ℝ (Fin D)`, upgrade of a.e. essential
   supremum bounds to pointwise bounds via open-positivity of Lebesgue/Haar `volume` (valid for
   every `D : ℕ` including `D = 0`), and the sharp `4 c M` squared-norm bound on any upper
   paraboloid slope of a function bounded by `M`.
3. **Quantitative gradient and Lipschitz control**: pointwise gradient squared-norm bound
   `‖∇ h x‖ ^ 2 ≤ 4 * c * ‖h‖_∞` at every differentiability point, global Lipschitz continuity
   with constant `√(4 c ‖h‖_∞)`, `L^∞` membership and essential supremum bound for `∇ h`, and
   uniform-bound corollaries for downstream Hamilton-Jacobi uniqueness estimates.

## Main declarations

* `Papers.«arxiv-2410.00628».isSemiConvexOn_univ_iff_combo`,
  `Papers.«arxiv-2410.00628».isSemiConcaveOn_univ_iff_combo`: convex-combination characterizations
  of `TauCeti.IsSemiConvexOn` and `TauCeti.IsSemiConcaveOn` on `EuclideanSpace ℝ (Fin D)`.
* `Papers.«arxiv-2410.00628».isSemiConcaveOn_and_isSemiConvexOn_of_lipschitzWith_gradient`: a
  differentiable function with `L`-Lipschitz gradient is both `L`-semi-concave and `L`-semi-convex.
* `Papers.«arxiv-2410.00628».continuous_of_isSemiConcaveOn_or_isSemiConvexOn`,
  `Papers.«arxiv-2410.00628».memLp_top_of_continuous_of_isBounded`: continuity of
  semi-concave/semi-convex functions and pointwise bound by `(eLpNorm h ⊤ volume).toReal` for
  bounded continuous functions.
* `Papers.«arxiv-2410.00628».norm_sq_le_four_mul_of_paraboloid`: sharp `4 c M` squared-norm bound
  for any upper paraboloid touching a function bounded in absolute value by `M`.
* `Papers.«arxiv-2410.00628».norm_gradient_sq_le_four_mul_bound`,
  `Papers.«arxiv-2410.00628».lipschitzWith_of_forall_abs_le`: pointwise gradient bound and global
  Lipschitz bound under an explicit uniform bound `∀ y, |h y| ≤ B`.
* `Papers.«arxiv-2410.00628».norm_gradient_sq_le_four_mul_eLpNorm_top`,
  `Papers.«arxiv-2410.00628».lipschitzWith_of_isSemiConcaveOn_or_isSemiConvexOn`,
  `Papers.«arxiv-2410.00628».memLp_top_gradient_of_isSemiConcaveOn_or_isSemiConvexOn`,
  `Papers.«arxiv-2410.00628».eLpNorm_top_gradient_sq_le`,
  `Papers.«arxiv-2410.00628».grad_control`: `L^∞` gradient and Lipschitz control for bounded
  semi-concave or semi-convex functions.
* `Papers.«arxiv-2410.00628».exists_nonconstant_isSemiConcaveOn_and_isBounded`: non-constant smooth
  witness satisfying the hypotheses of `grad_control` in every positive dimension `D + 1`.

## Source correspondence

* `main.tex`, Section 2: Definition 2.1
  (`isSemiConvexOn_univ_iff_combo`, `isSemiConcaveOn_univ_iff_combo`), `C^{1,1}` remark
  (`isSemiConcaveOn_and_isSemiConvexOn_of_lipschitzWith_gradient`), and `\label{p.grad control}`
  (`grad_control`, `norm_gradient_sq_le_four_mul_eLpNorm_top`,
  `lipschitzWith_of_isSemiConcaveOn_or_isSemiConvexOn`,
  `memLp_top_gradient_of_isSemiConcaveOn_or_isSemiConvexOn`, `eLpNorm_top_gradient_sq_le`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_00628

/-! ### Convex-combination characterizations and `C^{1,1}` semi-concavity/semi-convexity -/

private lemma norm_combo_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t : ℝ) :
    ‖(1 - t) • x + t • y‖ ^ 2 =
      (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
  have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by module
  have hy : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖y - x‖ ^ 2 := by
    have h := norm_add_sq_real x (y - x)
    rw [add_sub_cancel] at h
    linarith
  have ht : ‖x + t • (y - x)‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * t * ⟪x, y - x⟫ + t ^ 2 * ‖y - x‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [norm_sub_rev y x] at hy ht
  rw [hcomb, ht]
  linear_combination -t * hy

/-- On `EuclideanSpace ℝ (Fin D)`, `c`-semi-convexity on `Set.univ` is equivalent to the quadratic
convex-combination inequality along every segment for `t ∈ [0, 1]`. -/
theorem isSemiConvexOn_univ_iff_combo {D : ℕ} {c : ℝ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} :
    TauCeti.IsSemiConvexOn c univ h ↔
      ∀ (x y : EuclideanSpace ℝ (Fin D)) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        h ((1 - t) • x + t • y) ≤
          (1 - t) * h x + t * h y + c * (t * (1 - t) / 2) * ‖x - y‖ ^ 2 := by
  rw [TauCeti.isSemiConvexOn_iff_convexOn isOpen_univ convex_univ]
  refine ⟨fun hconv x y t ht ↦ ?_, fun hcombo ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · have hle := hconv.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hle
    rw [norm_combo_sq] at hle
    have hring : (c / 2) * ((1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2) =
        (1 - t) * ((c / 2) * ‖x‖ ^ 2) + t * ((c / 2) * ‖y‖ ^ 2) -
          c * (t * (1 - t) / 2) * ‖x - y‖ ^ 2 := by ring
    linarith
  · have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hle := hcombo x y b hb_mem
    have hn := norm_combo_sq x y b
    rw [← ha_eq] at hle hn
    simp only [smul_eq_mul]
    rw [hn]
    have hring : (c / 2) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - b * a * ‖x - y‖ ^ 2) =
        a * ((c / 2) * ‖x‖ ^ 2) + b * ((c / 2) * ‖y‖ ^ 2) -
          c * (b * a / 2) * ‖x - y‖ ^ 2 := by ring
    linarith

/-- On `EuclideanSpace ℝ (Fin D)`, `c`-semi-concavity on `Set.univ` is equivalent to the reverse
quadratic convex-combination inequality along every segment for `t ∈ [0, 1]`. -/
theorem isSemiConcaveOn_univ_iff_combo {D : ℕ} {c : ℝ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} :
    TauCeti.IsSemiConcaveOn c univ h ↔
      ∀ (x y : EuclideanSpace ℝ (Fin D)) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        (1 - t) * h x + t * h y - c * (t * (1 - t) / 2) * ‖x - y‖ ^ 2 ≤
          h ((1 - t) • x + t • y) := by
  have hneg : TauCeti.IsSemiConcaveOn c univ h ↔ TauCeti.IsSemiConvexOn c univ (-h) := by
    rw [TauCeti.isSemiConvexOn_iff, neg_neg]
  rw [hneg, isSemiConvexOn_univ_iff_combo]
  refine forall₃_congr fun x y t ↦ imp_congr_right fun _ ↦ ?_
  simp only [Pi.neg_apply]
  constructor <;> intro hle <;> linarith

/-- Every differentiable function `h : EuclideanSpace ℝ (Fin D) → ℝ` whose gradient is
`L`-Lipschitz is simultaneously `L`-semi-concave and `L`-semi-convex on `Set.univ`. -/
theorem isSemiConcaveOn_and_isSemiConvexOn_of_lipschitzWith_gradient {D : ℕ} {L : ℝ≥0}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} (hdiff : Differentiable ℝ h)
    (hlip : LipschitzWith L (∇ h)) :
    TauCeti.IsSemiConcaveOn (L : ℝ) univ h ∧ TauCeti.IsSemiConvexOn (L : ℝ) univ h := by
  refine ⟨TauCeti.isSemiConcaveOn_of_lipschitzOnWith_gradient convex_univ
    (fun x _ ↦ hdiff x) hlip.lipschitzOnWith, ?_⟩
  rw [TauCeti.isSemiConvexOn_iff]
  refine TauCeti.isSemiConcaveOn_of_lipschitzOnWith_gradient convex_univ
    (fun x _ ↦ (hdiff x).neg) ?_
  have hgrad_neg : ∇ (-h) = -∇ h := funext fun x ↦ TauCeti.gradient_neg
  rw [hgrad_neg]
  exact (LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [Pi.neg_apply, dist_neg_neg] using hlip.dist_le_mul x y).lipschitzOnWith

/-! ### Continuity, `L^∞` membership, and paraboloid slope bound -/

/-- Any function on `EuclideanSpace ℝ (Fin D)` that is globally `c`-semi-concave or
`c`-semi-convex is continuous. -/
theorem continuous_of_isSemiConcaveOn_or_isSemiConvexOn {D : ℕ} {c : ℝ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ}
    (hsemi : TauCeti.IsSemiConcaveOn c univ h ∨ TauCeti.IsSemiConvexOn c univ h) :
    Continuous h := by
  have hquad : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦ (c / 2) * ‖x‖ ^ 2) := by fun_prop
  rcases hsemi with hsc | hsx
  · have hconv := hsc.convexOn_half_mul_norm_sq_sub convex_univ
    have hcont : Continuous (fun x ↦ (c / 2) * ‖x‖ ^ 2 - h x) :=
      continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
    have heq : h = fun x ↦ (c / 2) * ‖x‖ ^ 2 - ((c / 2) * ‖x‖ ^ 2 - h x) :=
      funext fun x ↦ (sub_sub_cancel _ _).symm
    rw [heq]
    exact hquad.sub hcont
  · have hconv := hsx.convexOn_add_half_mul_norm_sq convex_univ
    have hcont : Continuous (fun x ↦ h x + (c / 2) * ‖x‖ ^ 2) :=
      continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
    have heq : h = fun x ↦ (h x + (c / 2) * ‖x‖ ^ 2) - (c / 2) * ‖x‖ ^ 2 :=
      funext fun x ↦ (add_sub_cancel_right _ _).symm
    rw [heq]
    exact hcont.sub hquad

/-- A bounded continuous real-valued function on `EuclideanSpace ℝ (Fin D)` belongs to `L^∞`
with respect to Lebesgue `volume` and is bounded everywhere in absolute value by its `L^∞` norm
(for every `D : ℕ`, including `D = 0`). -/
theorem memLp_top_of_continuous_of_isBounded {D : ℕ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} (hcont : Continuous h)
    (hbdd : Bornology.IsBounded (Set.range h)) :
    MeasureTheory.MemLp h ⊤ MeasureTheory.volume ∧
      ∀ x, |h x| ≤ (MeasureTheory.eLpNorm h ⊤ MeasureTheory.volume).toReal := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hbdd
  have hmem : MeasureTheory.MemLp h ⊤ MeasureTheory.volume :=
    MeasureTheory.memLp_top_of_bound hcont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hC (h x) (mem_range_self x))
  refine ⟨hmem, fun x ↦ ?_⟩
  have hne : MeasureTheory.eLpNorm h ⊤ MeasureTheory.volume ≠ ⊤ := hmem.eLpNorm_lt_top.ne
  have hae : ∀ᵐ y ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))),
      |h y| ≤ (MeasureTheory.eLpNorm h ⊤ MeasureTheory.volume).toReal := by
    filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := h)
      (μ := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))))] with y hy
    rw [← MeasureTheory.eLpNorm_exponent_top hcont.aestronglyMeasurable] at hy
    have h1 : (‖h y‖ₑ).toReal ≤ (MeasureTheory.eLpNorm h ⊤ MeasureTheory.volume).toReal :=
      ENNReal.toReal_mono hne hy
    simpa [Real.norm_eq_abs] using h1
  have hclosed : IsClosed
      {y : EuclideanSpace ℝ (Fin D) |
        |h y| ≤ (MeasureTheory.eLpNorm h ⊤ MeasureTheory.volume).toReal} :=
    isClosed_le hcont.abs continuous_const
  have hdense := Measure.dense_of_ae hae x
  rwa [hclosed.closure_eq] at hdense

/-- If `h : EuclideanSpace ℝ (Fin D) → ℝ` is bounded in absolute value by `M ≥ 0` and an upper
paraboloid with opening `c > 0` and slope `p` touches `h` from above at `x`, then
`‖p‖ ^ 2 ≤ 4 * c * M`. -/
theorem norm_sq_le_four_mul_of_paraboloid {D : ℕ} {c M : ℝ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} {x p : EuclideanSpace ℝ (Fin D)}
    (hc : 0 < c) (hM : 0 ≤ M) (hbdd : ∀ y, |h y| ≤ M)
    (hpar : ∀ y, h y ≤ h x + ⟪p, y - x⟫ + (c / 2) * ‖y - x‖ ^ 2) :
    ‖p‖ ^ 2 ≤ 4 * c * M := by
  have hstep : ∀ t : ℝ, 0 ≤ t → t * ‖p‖ ^ 2 ≤ 2 * M + (c / 2) * (t ^ 2 * ‖p‖ ^ 2) := by
    intro t ht
    have hy := hpar (x - t • p)
    have hdiff : x - t • p - x = -(t • p) := sub_sub_cancel_left x (t • p)
    rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg ht, mul_pow] at hy
    have hlow : -M ≤ h (x - t • p) := (neg_le_neg (hbdd (x - t • p))).trans (neg_abs_le _)
    have hhigh : h x ≤ M := (le_abs_self _).trans (hbdd x)
    linarith
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hp2_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos hp_pos
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have h1 := hstep (1 / c) (by positivity)
    have hsimp : (c / 2) * ((1 / c) ^ 2 * ‖p‖ ^ 2) = (1 / (2 * c)) * ‖p‖ ^ 2 := by
      field_simp
    rw [mul_zero, zero_add, hsimp] at h1
    have hpos : 0 < (1 / c) * ‖p‖ ^ 2 := by positivity
    have hhalf : (1 / (2 * c)) * ‖p‖ ^ 2 = ((1 / c) * ‖p‖ ^ 2) / 2 := by ring
    linarith
  · set s := Real.sqrt (M / c)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = M / c := Real.sq_sqrt (div_nonneg hM_pos.le hc.le)
    have ht_nonneg : 0 ≤ (2 / ‖p‖) * s := by positivity
    have ht := hstep ((2 / ‖p‖) * s) ht_nonneg
    have hlhs : ((2 / ‖p‖) * s) * ‖p‖ ^ 2 = 2 * (s * ‖p‖) := by
      field_simp
    have hrhs : (c / 2) * (((2 / ‖p‖) * s) ^ 2 * ‖p‖ ^ 2) = 2 * M := by
      have hsq : ((2 / ‖p‖) * s) ^ 2 * ‖p‖ ^ 2 = 4 * s ^ 2 := by
        field_simp
        ring
      rw [hsq, hs_sq]
      field_simp
      ring
    rw [hlhs, hrhs] at ht
    have hsp_le : s * ‖p‖ ≤ 2 * M := by linarith
    have hsp_nonneg : 0 ≤ s * ‖p‖ := by positivity
    have hsq_le : (s * ‖p‖) ^ 2 ≤ (2 * M) ^ 2 :=
      pow_le_pow_left₀ hsp_nonneg hsp_le 2
    have hmul_c : c * ((s * ‖p‖) ^ 2) = M * ‖p‖ ^ 2 := by
      rw [mul_pow, hs_sq]
      field_simp
    have hc_le : M * ‖p‖ ^ 2 ≤ M * (4 * c * M) := by
      nlinarith [mul_le_mul_of_nonneg_left hsq_le hc.le]
    exact le_of_mul_le_mul_left hc_le hM_pos

/-! ### Quantitative gradient and Lipschitz bounds -/

/-- At any differentiability point `x` of a globally `c`-semi-concave or `c`-semi-convex function
`h` satisfying `∀ y, |h y| ≤ B` (with `c > 0` and `B ≥ 0`), the gradient satisfies
`‖∇ h x‖ ^ 2 ≤ 4 * c * B`. -/
theorem norm_gradient_sq_le_four_mul_bound {D : ℕ} {c B : ℝ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hc : 0 < c) (hB : 0 ≤ B)
    (hsemi : TauCeti.IsSemiConcaveOn c univ h ∨ TauCeti.IsSemiConvexOn c univ h)
    (hbdd : ∀ y, |h y| ≤ B) (hx : DifferentiableAt ℝ h x) :
    ‖∇ h x‖ ^ 2 ≤ 4 * c * B := by
  rcases hsemi with hsc | hsx
  · obtain ⟨p, hp⟩ := TauCeti.isSemiConcaveOn_iff.1 hsc x (mem_univ x)
    have hp_eq : p = ∇ h x :=
      TauCeti.eq_gradient_of_paraboloid hx (Filter.Eventually.of_forall fun y ↦ hp y (mem_univ y))
    rw [← hp_eq]
    exact norm_sq_le_four_mul_of_paraboloid hc hB hbdd fun y ↦ hp y (mem_univ y)
  · obtain ⟨p, hp⟩ := TauCeti.isSemiConcaveOn_iff.1 hsx.neg x (mem_univ x)
    have hp_eq : p = ∇ (-h) x :=
      TauCeti.eq_gradient_of_paraboloid hx.neg
        (Filter.Eventually.of_forall fun y ↦ hp y (mem_univ y))
    have hbdd_neg : ∀ y, |(-h) y| ≤ B := fun y ↦ by simpa only [Pi.neg_apply, abs_neg] using hbdd y
    have hle := norm_sq_le_four_mul_of_paraboloid hc hB hbdd_neg fun y ↦ hp y (mem_univ y)
    rwa [hp_eq, TauCeti.gradient_neg, norm_neg] at hle

private lemma sub_le_sqrt_four_mul_norm_of_isSemiConcaveOn {D : ℕ} {c B : ℝ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hsc : TauCeti.IsSemiConcaveOn c univ h) (hbdd : ∀ y, |h y| ≤ B)
    (x y : EuclideanSpace ℝ (Fin D)) :
    h y - h x ≤ Real.sqrt (4 * c * B) * ‖y - x‖ := by
  set L := Real.sqrt (4 * c * B)
  have hstepN : ∀ N : ℕ, 1 ≤ N →
      h y - h x ≤ L * ‖y - x‖ + (c * ‖y - x‖ ^ 2 / 2) / (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
    set z : ℕ → EuclideanSpace ℝ (Fin D) := fun k ↦ x + ((k : ℝ) / (N : ℝ)) • (y - x)
    have hz_diff : ∀ k : ℕ, z (k + 1) - z k = ((N : ℝ)⁻¹) • (y - x) := fun k ↦ by
      simp only [z, add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      field_simp
      ring
    have hz_norm : ∀ k : ℕ, ‖z (k + 1) - z k‖ = ‖y - x‖ / (N : ℝ) := fun k ↦ by
      rw [hz_diff k, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNpos.le), inv_mul_eq_div]
    have hseg : ∀ k : ℕ,
        h (z (k + 1)) - h (z k) ≤
          L * (‖y - x‖ / (N : ℝ)) + (c / 2) * (‖y - x‖ / (N : ℝ)) ^ 2 := by
      intro k
      obtain ⟨p, hp⟩ := TauCeti.isSemiConcaveOn_iff.1 hsc (z k) (mem_univ _)
      have hp_norm : ‖p‖ ≤ L :=
        Real.le_sqrt_of_sq_le
          (norm_sq_le_four_mul_of_paraboloid hc hB hbdd fun w ↦ hp w (mem_univ w))
      have hzk := hp (z (k + 1)) (mem_univ _)
      have hin : ⟪p, z (k + 1) - z k⟫ ≤ L * (‖y - x‖ / (N : ℝ)) :=
        (real_inner_le_norm p (z (k + 1) - z k)).trans
          (by rw [hz_norm k]; exact mul_le_mul_of_nonneg_right hp_norm (by positivity))
      rw [hz_norm k] at hzk
      linarith
    have htele : h y - h x = ∑ k ∈ Finset.range N, (h (z (k + 1)) - h (z k)) := by
      simpa only [z, Nat.cast_zero, zero_div, zero_smul, add_zero, div_self hNpos.ne', one_smul,
        add_sub_cancel] using (Finset.sum_range_sub (fun k ↦ h (z k)) N).symm
    calc h y - h x
      _ = ∑ k ∈ Finset.range N, (h (z (k + 1)) - h (z k)) := htele
      _ ≤ ∑ _k ∈ Finset.range N,
            (L * (‖y - x‖ / (N : ℝ)) + (c / 2) * (‖y - x‖ / (N : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hseg k
      _ = L * ‖y - x‖ + (c * ‖y - x‖ ^ 2 / 2) / (N : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  by_contra! hlt
  set ε := (h y - h x) - L * ‖y - x‖
  have hε : 0 < ε := sub_pos.2 hlt
  set A := c * ‖y - x‖ ^ 2 / 2
  have hA : 0 ≤ A := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (A / ε)
  have hN1 : 1 ≤ N := by
    by_contra! hN0
    have h0 : N = 0 := by omega
    rw [h0, Nat.cast_zero] at hN
    linarith [div_nonneg hA hε.le]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hAN : A / (N : ℝ) < ε :=
    (div_lt_iff₀ hNpos).2 (((div_lt_iff₀ hε).1 hN).trans_eq (mul_comm _ _))
  linarith [hstepN N hN1]

/-- Any globally `c`-semi-concave or `c`-semi-convex function `h : EuclideanSpace ℝ (Fin D) → ℝ`
bounded in absolute value by `B ≥ 0` (with `c > 0`) is globally Lipschitz with constant
`(Real.sqrt (4 * c * B)).toNNReal`. -/
theorem lipschitzWith_of_forall_abs_le {D : ℕ} {c B : ℝ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hsemi : TauCeti.IsSemiConcaveOn c univ h ∨ TauCeti.IsSemiConvexOn c univ h)
    (hbdd : ∀ y, |h y| ≤ B) :
    LipschitzWith (Real.sqrt (4 * c * B)).toNNReal h := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  rcases hsemi with hsc | hsx
  · refine ⟨?_, ?_⟩
    · exact sub_le_sqrt_four_mul_norm_of_isSemiConcaveOn hc hB hsc hbdd y x
    · have h2 := sub_le_sqrt_four_mul_norm_of_isSemiConcaveOn hc hB hsc hbdd x y
      rwa [norm_sub_rev] at h2
  · have hbdd_neg : ∀ z, |(-h) z| ≤ B := fun z ↦ by
      simpa only [Pi.neg_apply, abs_neg] using hbdd z
    refine ⟨?_, ?_⟩
    · have h1 := sub_le_sqrt_four_mul_norm_of_isSemiConcaveOn hc hB hsx.neg hbdd_neg x y
      simp only [Pi.neg_apply] at h1
      rw [norm_sub_rev] at h1
      linarith
    · have h2 := sub_le_sqrt_four_mul_norm_of_isSemiConcaveOn hc hB hsx.neg hbdd_neg y x
      simp only [Pi.neg_apply] at h2
      linarith

/-- At every differentiability point `x` of a bounded `c`-semi-concave or `c`-semi-convex
function `h : EuclideanSpace ℝ (Fin D) → ℝ` (with `c > 0`), the gradient satisfies
`‖∇ h x‖ ^ 2 ≤ 4 * c * (eLpNorm h ⊤ volume).toReal`. -/
theorem norm_gradient_sq_le_four_mul_eLpNorm_top {D : ℕ} {c : ℝ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hc : 0 < c)
    (hsemi : TauCeti.IsSemiConcaveOn c univ h ∨ TauCeti.IsSemiConvexOn c univ h)
    (hbdd : Bornology.IsBounded (Set.range h)) (hx : DifferentiableAt ℝ h x) :
    ‖∇ h x‖ ^ 2 ≤ 4 * c * (MeasureTheory.eLpNorm h ⊤ MeasureTheory.volume).toReal := by
  have hcont := continuous_of_isSemiConcaveOn_or_isSemiConvexOn hsemi
  obtain ⟨_, habs⟩ := memLp_top_of_continuous_of_isBounded hcont hbdd
  exact norm_gradient_sq_le_four_mul_bound hc ENNReal.toReal_nonneg hsemi habs hx

/-- Every bounded `c`-semi-concave or `c`-semi-convex function `h : EuclideanSpace ℝ (Fin D) → ℝ`
(with `c > 0`) is globally Lipschitz with constant
`(Real.sqrt (4 * c * (eLpNorm h ⊤ volume).toReal)).toNNReal`. -/
theorem lipschitzWith_of_isSemiConcaveOn_or_isSemiConvexOn {D : ℕ} {c : ℝ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} (hc : 0 < c)
    (hsemi : TauCeti.IsSemiConcaveOn c univ h ∨ TauCeti.IsSemiConvexOn c univ h)
    (hbdd : Bornology.IsBounded (Set.range h)) :
    LipschitzWith
      (Real.sqrt (4 * c * (MeasureTheory.eLpNorm h ⊤ MeasureTheory.volume).toReal)).toNNReal h := by
  have hcont := continuous_of_isSemiConcaveOn_or_isSemiConvexOn hsemi
  obtain ⟨_, habs⟩ := memLp_top_of_continuous_of_isBounded hcont hbdd
  exact lipschitzWith_of_forall_abs_le hc ENNReal.toReal_nonneg hsemi habs

private lemma norm_gradient_le_sqrt_four_mul_eLpNorm_top {D : ℕ} {c : ℝ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} (hc : 0 < c)
    (hsemi : TauCeti.IsSemiConcaveOn c univ h ∨ TauCeti.IsSemiConvexOn c univ h)
    (hbdd : Bornology.IsBounded (Set.range h)) (x : EuclideanSpace ℝ (Fin D)) :
    ‖∇ h x‖ ≤ Real.sqrt (4 * c * (MeasureTheory.eLpNorm h ⊤ MeasureTheory.volume).toReal) := by
  by_cases hx : DifferentiableAt ℝ h x
  · exact Real.le_sqrt_of_sq_le (norm_gradient_sq_le_four_mul_eLpNorm_top hc hsemi hbdd hx)
  · rw [gradient_eq_zero_of_not_differentiableAt hx, norm_zero]
    exact Real.sqrt_nonneg _

/-- The gradient `∇ h` of any bounded `c`-semi-concave or `c`-semi-convex function
`h : EuclideanSpace ℝ (Fin D) → ℝ` (with `c > 0`) belongs to `L^∞` with respect to Lebesgue
`volume`. -/
theorem memLp_top_gradient_of_isSemiConcaveOn_or_isSemiConvexOn {D : ℕ} {c : ℝ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} (hc : 0 < c)
    (hsemi : TauCeti.IsSemiConcaveOn c univ h ∨ TauCeti.IsSemiConvexOn c univ h)
    (hbdd : Bornology.IsBounded (Set.range h)) :
    MeasureTheory.MemLp (∇ h) ⊤ MeasureTheory.volume :=
  MeasureTheory.memLp_top_of_bound (TauCeti.measurable_gradient h).aestronglyMeasurable
    (Real.sqrt (4 * c * (MeasureTheory.eLpNorm h ⊤ MeasureTheory.volume).toReal))
    (Filter.Eventually.of_forall
      (norm_gradient_le_sqrt_four_mul_eLpNorm_top hc hsemi hbdd))

/-- For any bounded `c`-semi-concave or `c`-semi-convex function
`h : EuclideanSpace ℝ (Fin D) → ℝ` (with `c > 0`), the squared `L^∞` norm of `∇ h` is at most
`4 * c` times the `L^∞` norm of `h`. -/
theorem eLpNorm_top_gradient_sq_le {D : ℕ} {c : ℝ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} (hc : 0 < c)
    (hsemi : TauCeti.IsSemiConcaveOn c univ h ∨ TauCeti.IsSemiConvexOn c univ h)
    (hbdd : Bornology.IsBounded (Set.range h)) :
    ((MeasureTheory.eLpNorm (∇ h) ⊤ MeasureTheory.volume).toReal) ^ 2 ≤
      4 * c * (MeasureTheory.eLpNorm h ⊤ MeasureTheory.volume).toReal := by
  set M := (MeasureTheory.eLpNorm h ⊤ MeasureTheory.volume).toReal
  have hM_nonneg : 0 ≤ 4 * c * M := by positivity
  have hle_enn : MeasureTheory.eLpNorm (∇ h) ⊤ MeasureTheory.volume ≤
      ENNReal.ofReal (Real.sqrt (4 * c * M)) := by
    rw [MeasureTheory.eLpNorm_exponent_top (TauCeti.measurable_gradient h).aestronglyMeasurable]
    exact MeasureTheory.eLpNormEssSup_le_of_ae_bound
      (Filter.Eventually.of_forall
        (norm_gradient_le_sqrt_four_mul_eLpNorm_top hc hsemi hbdd))
  have hle_real : (MeasureTheory.eLpNorm (∇ h) ⊤ MeasureTheory.volume).toReal ≤
      Real.sqrt (4 * c * M) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hle_real 2).trans_eq (Real.sq_sqrt hM_nonneg)

/-- **Gradient control for bounded semi-concave or semi-convex functions.** If
`h : EuclideanSpace ℝ (Fin D) → ℝ` is bounded and either `c`-semi-concave or `c`-semi-convex
for some `c > 0`, then `h` is globally Lipschitz, `∇ h` belongs to `L^∞(ℝ^D)` with
`‖∇ h‖_∞ ^ 2 ≤ 4 * c * ‖h‖_∞`, and at every differentiability point `x` of `h` one has
`‖∇ h x‖ ^ 2 ≤ 4 * c * ‖h‖_∞`. -/
theorem grad_control {D : ℕ} {c : ℝ} {h : EuclideanSpace ℝ (Fin D) → ℝ}
    (hc : 0 < c)
    (hsemi : TauCeti.IsSemiConcaveOn c univ h ∨ TauCeti.IsSemiConvexOn c univ h)
    (hbdd : Bornology.IsBounded (Set.range h)) :
    (∃ K : ℝ≥0, LipschitzWith K h) ∧
      MeasureTheory.MemLp (∇ h) ⊤ MeasureTheory.volume ∧
      ((MeasureTheory.eLpNorm (∇ h) ⊤ MeasureTheory.volume).toReal) ^ 2 ≤
        4 * c * (MeasureTheory.eLpNorm h ⊤ MeasureTheory.volume).toReal ∧
      ∀ x : EuclideanSpace ℝ (Fin D), DifferentiableAt ℝ h x →
        ‖∇ h x‖ ^ 2 ≤ 4 * c * (MeasureTheory.eLpNorm h ⊤ MeasureTheory.volume).toReal :=
  ⟨⟨_, lipschitzWith_of_isSemiConcaveOn_or_isSemiConvexOn hc hsemi hbdd⟩,
    memLp_top_gradient_of_isSemiConcaveOn_or_isSemiConvexOn hc hsemi hbdd,
    eLpNorm_top_gradient_sq_le hc hsemi hbdd,
    fun _ hx ↦ norm_gradient_sq_le_four_mul_eLpNorm_top hc hsemi hbdd hx⟩

/-! ### Non-vacuity witness on positive-dimensional Euclidean space -/

/-- In every positive dimension `D + 1`, there exists a smooth non-constant bounded function
`h : EuclideanSpace ℝ (Fin (D + 1)) → ℝ` that is both `1`-semi-concave and `1`-semi-convex,
demonstrating joint non-vacuity of the hypotheses of `grad_control`. -/
theorem exists_nonconstant_isSemiConcaveOn_and_isBounded (D : ℕ) :
    ∃ h : EuclideanSpace ℝ (Fin (D + 1)) → ℝ,
      h 0 ≠ h (Real.pi • EuclideanSpace.single 0 1) ∧
        TauCeti.IsSemiConcaveOn 1 univ h ∧
        TauCeti.IsSemiConvexOn 1 univ h ∧
        Bornology.IsBounded (Set.range h) := by
  set e₀ : EuclideanSpace ℝ (Fin (D + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  set h : EuclideanSpace ℝ (Fin (D + 1)) → ℝ := fun x ↦ Real.cos ⟪e₀, x⟫
  have hgrad_at : ∀ x, HasGradientAt h (-Real.sin ⟪e₀, x⟫ • e₀) x := fun x ↦ by
    have hinner : HasGradientAt (fun y : EuclideanSpace ℝ (Fin (D + 1)) ↦ ⟪e₀, y⟫) e₀ x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (innerSL ℝ e₀).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    simpa only [h, Function.comp_def, neg_smul] using
      (Real.hasDerivAt_cos ⟪e₀, x⟫).comp_hasGradientAt hinner
  have hdiff : Differentiable ℝ h := fun x ↦ (hgrad_at x).differentiableAt
  have hgrad_eq : ∇ h = fun x ↦ -Real.sin ⟪e₀, x⟫ • e₀ :=
    funext fun x ↦ (hgrad_at x).gradient
  have hlip : LipschitzWith 1 (∇ h) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [hgrad_eq, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      show -Real.sin ⟪e₀, x⟫ • e₀ - -Real.sin ⟪e₀, y⟫ • e₀ =
        (Real.sin ⟪e₀, y⟫ - Real.sin ⟪e₀, x⟫) • e₀ by module,
      norm_smul, he₀, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
    exact (Real.lipschitzWith_sin.dist_le_mul ⟪e₀, y⟫ ⟪e₀, x⟫).trans <| by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← inner_sub_right, ← Real.norm_eq_abs]
      exact (norm_inner_le_norm e₀ (y - x)).trans_eq (by rw [he₀, one_mul, norm_sub_rev])
  have hsemi := isSemiConcaveOn_and_isSemiConvexOn_of_lipschitzWith_gradient hdiff hlip
  rw [NNReal.coe_one] at hsemi
  have hbdd : Bornology.IsBounded (Set.range h) :=
    isBounded_iff_forall_norm_le.2 ⟨1, by
      rintro _ ⟨x, rfl⟩
      simpa only [h, Real.norm_eq_abs] using Real.abs_cos_le_one ⟪e₀, x⟫⟩
  have hne : h 0 ≠ h (Real.pi • e₀) := by
    have h0 : h 0 = 1 := by simp [h]
    have hpi : h (Real.pi • e₀) = -1 := by
      simp only [h, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one,
        Real.cos_pi]
    linarith
  exact ⟨h, hne, hsemi.1, hsemi.2, hbdd⟩

end Papers.arxiv_2410_00628
