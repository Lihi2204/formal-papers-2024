module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v1), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.LocalNorms

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Symmetric Bregman Distance, Relative Size Characteristics, and Suboptimality Bounds

Symmetric Bregman distance `bregmanSymm`, sublevel-set Bregman bound `bregmanMax` /
`HasBoundedBregman`, `s`-relative size `relativeSize` and
`HasBoundedRelativeSize`, log-convexity in `s`, Remarks 1 & 2, Lemma 9,
and the gradient-norm suboptimality bound on
`EuclideanSpace ℝ (Fin d)` (`UN.tex`, `arXiv:2405.18926v1`).

## Main declarations

- `bregmanSymm`, `HasPosDefHessian.bregmanSymm_nonneg`, `HasPosDefHessian.bregmanSymm_pos_iff`,
  `bregmanMaxSet`, `bregmanMax`, `HasBoundedBregman`,
  `HasPosDefHessian.hasBoundedBregman_bregmanMax`.
- `relativeSizeSet`, `relativeSize`, `HasBoundedRelativeSize`,
  `HasBoundedRelativeSize.bregmanSymm_ge`,
  `HasPosDefHessian.relativeSize_le_of_hasBoundedRelativeSize`,
  `HasPosDefHessian.hasBoundedRelativeSize_relativeSize`,
  `HasPosDefHessian.relativeSize_log_convex`.
- `hasBoundedRelativeSize_of_sq_le`, `HasPosDefHessian.relativeSize_le_of_sq_le`,
  `hasBoundedRelativeSize_of_rpow_le`, `HasPosDefHessian.relativeSize_le_of_rpow_le`,
  `HasPosDefHessian.relativeSize_two_le_sqrt`.
- `HasPosDefHessian.relativeSize_rpow_le_diam_mul`,
  `HasPosDefHessian.levelSetDiam_rpow_mul_relativeSize_le`,
  `HasPosDefHessian.relativeSize_div_diam_rpow_le`, `HasPosDefHessian.convex_initialLevelSet`,
  `HasPosDefHessian.sub_add_inner_ge_of_hasBoundedRelativeSize`,
  `HasPosDefHessian.sub_min_le_of_hasBoundedRelativeSize`,
  `HasPosDefHessian.div_bregman_sub_min_le_of_hasBoundedRelativeSize`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v1`):
  Section 6 & Section G (`\label{def:relsize}`, lines 659–669, 1175–1231;
  `\label{le:dsd_decrease}`, lines 1243–1252; `\label{eq:strictly_gnorm_bound}`, 1254–1264).

## Formalization notes

None.
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Symmetric Bregman distance and sublevel-set Bregman diameter -/

section BregmanSymm

variable {d : ℕ}

/-- Symmetric Bregman distance `β_f(x, y) = ⟪∇f(x) - ∇f(y), x - y⟫_ℝ`. -/
noncomputable def bregmanSymm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪gradient f x - gradient f y, x - y⟫_ℝ

lemma bregmanSymm_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    bregmanSymm f x y = ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
  unfold bregmanSymm; rfl

@[simp, grind =]
lemma bregmanSymm_self (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bregmanSymm f x x = 0 := by simp [bregmanSymm_def]

/-- Symmetry `bregmanSymm f x y = bregmanSymm f y x`. -/
theorem bregmanSymm_comm (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    bregmanSymm f x y = bregmanSymm f y x := by
  rw [bregmanSymm_def, bregmanSymm_def, ← neg_sub (gradient f y) (gradient f x),
    ← neg_sub y x, inner_neg_neg]

private lemma differentiable_gradient_rs {f : EuclideanSpace ℝ (Fin d) → ℝ} (hc : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) := fun x ↦
  differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
    ((hc.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)

private lemma hasDerivAt_inner_gradient_rs {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContDiff ℝ 2 f) (y w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ⟪gradient f (y + τ • w), w⟫_ℝ)
      ⟪gradHessian f (y + t • w) w, w⟫_ℝ t := by
  have hline : HasDerivAt (fun τ : ℝ ↦ y + τ • w) w t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add y
  have hg : HasDerivAt (fun τ : ℝ ↦ gradient f (y + τ • w))
      (gradHessian f (y + t • w) w) t := by
    simpa only [Function.comp_def] using
      (hasFDerivAt_gradHessian (differentiable_gradient_rs hc (y + t • w))).comp_hasDerivAt t
        hline
  simpa using hg.inner ℝ (hasDerivAt_const t w)

/-- Under `HasPosDefHessian f`, `0 < bregmanSymm f x y` if and only if `x ≠ y`. -/
theorem HasPosDefHessian.bregmanSymm_pos_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x y : EuclideanSpace ℝ (Fin d)} :
    0 < bregmanSymm f x y ↔ x ≠ y := by
  refine ⟨fun hpos hxy ↦ by subst hxy; simp at hpos, fun hxy ↦ ?_⟩
  let w := x - y
  have hmono : StrictMono (fun τ : ℝ ↦ ⟪gradient f (y + τ • w), w⟫_ℝ) :=
    strictMono_of_deriv_pos fun t ↦ by
      rw [(hasDerivAt_inner_gradient_rs hf.contDiff y w t).deriv]
      exact (hf.isPosDefCLM (y + t • w)).inner_pos (sub_ne_zero.mpr hxy)
  have h01 := hmono zero_lt_one
  simp only [zero_smul, add_zero, one_smul] at h01
  rw [bregmanSymm_def, inner_sub_left]
  simpa [w] using h01

/-- Under `HasPosDefHessian f`, `bregmanSymm f x y` is nonnegative for all `x, y`. -/
theorem HasPosDefHessian.bregmanSymm_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ bregmanSymm f x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (hf.bregmanSymm_pos_iff.mpr hxy).le

/-- Set of pairwise symmetric Bregman distances on `initialLevelSet f x₀`. -/
def bregmanMaxSet (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : Set ℝ :=
  {r : ℝ | ∃ x ∈ initialLevelSet f x₀, ∃ y ∈ initialLevelSet f x₀, r = bregmanSymm f x y}

lemma bregmanMaxSet_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    bregmanMaxSet f x₀ = {r : ℝ | ∃ x ∈ initialLevelSet f x₀,
      ∃ y ∈ initialLevelSet f x₀, r = bregmanSymm f x y} := by unfold bregmanMaxSet; rfl

/-- Sublevel-set symmetric Bregman supremum `V_f = sSup (bregmanMaxSet f x₀)`. -/
noncomputable def bregmanMax (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ := sSup (bregmanMaxSet f x₀)

lemma bregmanMax_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    bregmanMax f x₀ = sSup (bregmanMaxSet f x₀) := by unfold bregmanMax; rfl

/-- Predicate stating that `0 ≤ V` bounds `bregmanSymm f x y` on `initialLevelSet f x₀`. -/
def HasBoundedBregman (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (V : ℝ) : Prop :=
  0 ≤ V ∧ ∀ x ∈ initialLevelSet f x₀, ∀ y ∈ initialLevelSet f x₀, bregmanSymm f x y ≤ V

lemma hasBoundedBregman_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (V : ℝ) :
    HasBoundedBregman f x₀ V = (0 ≤ V ∧ ∀ x ∈ initialLevelSet f x₀,
      ∀ y ∈ initialLevelSet f x₀, bregmanSymm f x y ≤ V) := by unfold HasBoundedBregman; rfl

@[grind =]
lemma hasBoundedBregman_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {V : ℝ} :
    HasBoundedBregman f x₀ V ↔ 0 ≤ V ∧ ∀ x ∈ initialLevelSet f x₀,
      ∀ y ∈ initialLevelSet f x₀, bregmanSymm f x y ≤ V := by rw [hasBoundedBregman_def]

/-- Nonnegativity `0 ≤ V` from `HasBoundedBregman f x₀ V`. -/
theorem HasBoundedBregman.nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {V : ℝ} (hV : HasBoundedBregman f x₀ V) : 0 ≤ V := hV.1

/-- Pairwise Bregman bound `bregmanSymm f x y ≤ V` from `HasBoundedBregman f x₀ V`. -/
theorem HasBoundedBregman.bregmanSymm_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x y : EuclideanSpace ℝ (Fin d)} {V : ℝ} (hV : HasBoundedBregman f x₀ V)
    (hx : x ∈ initialLevelSet f x₀) (hy : y ∈ initialLevelSet f x₀) :
    bregmanSymm f x y ≤ V := hV.2 x hx y hy

/-- `bregmanMax f x₀` is unconditionally nonnegative under `HasPosDefHessian f`. -/
theorem HasPosDefHessian.bregmanMax_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x₀ : EuclideanSpace ℝ (Fin d)) : 0 ≤ bregmanMax f x₀ := by
  rw [bregmanMax_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, -, y, -, rfl⟩; exact hf.bregmanSymm_nonneg x y)

/-- `HasBoundedBregman f x₀ V` implies `BddAbove (bregmanMaxSet f x₀)`. -/
theorem HasBoundedBregman.bddAbove_bregmanMaxSet {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {V : ℝ} (hV : HasBoundedBregman f x₀ V) :
    BddAbove (bregmanMaxSet f x₀) :=
  ⟨V, by rintro _ ⟨x, hx, y, hy, rfl⟩; exact hV.bregmanSymm_le hx hy⟩

/-- Any valid Bregman bound `V` dominates `bregmanMax f x₀`. -/
theorem HasBoundedBregman.bregmanMax_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {V : ℝ} (hV : HasBoundedBregman f x₀ V) :
    bregmanMax f x₀ ≤ V := by
  rw [bregmanMax_def]
  exact csSup_le ⟨0, x₀, self_mem_initialLevelSet f x₀, x₀, self_mem_initialLevelSet f x₀,
    by simp⟩ (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact hV.bregmanSymm_le hx hy)

/-- Under `HasPosDefHessian f` and `BddAbove (bregmanMaxSet f x₀)`, `bregmanMax f x₀` satisfies
`HasBoundedBregman f x₀ (bregmanMax f x₀)`. -/
theorem HasPosDefHessian.hasBoundedBregman_bregmanMax {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hbdd : BddAbove (bregmanMaxSet f x₀)) :
    HasBoundedBregman f x₀ (bregmanMax f x₀) :=
  hasBoundedBregman_iff.mpr
    ⟨hf.bregmanMax_nonneg x₀, fun x hx y hy ↦ le_csSup hbdd ⟨x, hx, y, hy, rfl⟩⟩

/-- When `BddAbove (bregmanMaxSet f x₀)`, `bregmanSymm f x y ≤ bregmanMax f x₀` on
`initialLevelSet f x₀`. -/
theorem bregmanSymm_le_bregmanMax {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x y : EuclideanSpace ℝ (Fin d)} (hbdd : BddAbove (bregmanMaxSet f x₀))
    (hx : x ∈ initialLevelSet f x₀) (hy : y ∈ initialLevelSet f x₀) :
    bregmanSymm f x y ≤ bregmanMax f x₀ := le_csSup hbdd ⟨x, hx, y, hy, rfl⟩

end BregmanSymm

/-! ### Relative size characteristic, log-convexity, and Remarks 1–2 -/

section RelativeSize

variable {d : ℕ}

/-- Set of pairwise `s`-relative size values
`‖x - y‖_x * (bregmanMax f x₀ / bregmanSymm f x y) ^ (1 / s)` for `x ≠ y` in
`initialLevelSet f x₀`. -/
def relativeSizeSet (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (s : ℝ) : Set ℝ :=
  {r : ℝ | ∃ x ∈ initialLevelSet f x₀, ∃ y ∈ initialLevelSet f x₀,
    x ≠ y ∧ r = localNorm f x (x - y) * (bregmanMax f x₀ / bregmanSymm f x y) ^ (1 / s)}

lemma relativeSizeSet_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    relativeSizeSet f x₀ s = {r : ℝ | ∃ x ∈ initialLevelSet f x₀, ∃ y ∈ initialLevelSet f x₀,
      x ≠ y ∧ r = localNorm f x (x - y) * (bregmanMax f x₀ / bregmanSymm f x y) ^ (1 / s)} := by
  unfold relativeSizeSet; rfl

/-- Doikov–Nesterov `s`-relative size characteristic `D_s = sSup (relativeSizeSet f x₀ s)`. -/
noncomputable def relativeSize (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ := sSup (relativeSizeSet f x₀ s)

lemma relativeSize_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (s : ℝ) : relativeSize f x₀ s = sSup (relativeSizeSet f x₀ s) := by unfold relativeSize; rfl

/-- Totalization-safe predicate expressing that `D_s` bounds the `s`-relative size of `f` on
`initialLevelSet f x₀` with Bregman bound `V`. -/
def HasBoundedRelativeSize (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (s V D_s : ℝ) : Prop :=
  2 ≤ s ∧ 0 ≤ D_s ∧ HasBoundedBregman f x₀ V ∧
    ∀ x ∈ initialLevelSet f x₀, ∀ y ∈ initialLevelSet f x₀,
      V * localNorm f x (x - y) ^ s ≤ D_s ^ s * bregmanSymm f x y

lemma hasBoundedRelativeSize_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (s V D_s : ℝ) :
    HasBoundedRelativeSize f x₀ s V D_s = (2 ≤ s ∧ 0 ≤ D_s ∧ HasBoundedBregman f x₀ V ∧
      ∀ x ∈ initialLevelSet f x₀, ∀ y ∈ initialLevelSet f x₀,
        V * localNorm f x (x - y) ^ s ≤ D_s ^ s * bregmanSymm f x y) := by
  unfold HasBoundedRelativeSize; rfl

@[grind =]
lemma hasBoundedRelativeSize_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {s V D_s : ℝ} :
    HasBoundedRelativeSize f x₀ s V D_s ↔ 2 ≤ s ∧ 0 ≤ D_s ∧ HasBoundedBregman f x₀ V ∧
      ∀ x ∈ initialLevelSet f x₀, ∀ y ∈ initialLevelSet f x₀,
        V * localNorm f x (x - y) ^ s ≤ D_s ^ s * bregmanSymm f x y := by
  rw [hasBoundedRelativeSize_def]

/-- Lower bound `2 ≤ s` from `HasBoundedRelativeSize`. -/
theorem HasBoundedRelativeSize.s_ge_two {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {s V D_s : ℝ}
    (hD : HasBoundedRelativeSize f x₀ s V D_s) : 2 ≤ s := hD.1

/-- Nonnegativity `0 ≤ D_s` from `HasBoundedRelativeSize`. -/
theorem HasBoundedRelativeSize.nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {s V D_s : ℝ}
    (hD : HasBoundedRelativeSize f x₀ s V D_s) : 0 ≤ D_s := hD.2.1

/-- Bregman bound projection from `HasBoundedRelativeSize`. -/
theorem HasBoundedRelativeSize.hasBoundedBregman {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {s V D_s : ℝ}
    (hD : HasBoundedRelativeSize f x₀ s V D_s) : HasBoundedBregman f x₀ V := hD.2.2.1

/-- Cross-multiplied relative-size inequality from `HasBoundedRelativeSize`. -/
theorem HasBoundedRelativeSize.mul_localNorm_rpow_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x y : EuclideanSpace ℝ (Fin d)} {s V D_s : ℝ}
    (hD : HasBoundedRelativeSize f x₀ s V D_s)
    (hx : x ∈ initialLevelSet f x₀) (hy : y ∈ initialLevelSet f x₀) :
    V * localNorm f x (x - y) ^ s ≤ D_s ^ s * bregmanSymm f x y := hD.2.2.2 x hx y hy

/-- Quotient Bregman lower bound `V * (‖x - y‖_x / D_s) ^ s ≤ bregmanSymm f x y` when `0 < D_s`. -/
theorem HasBoundedRelativeSize.bregmanSymm_ge {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x y : EuclideanSpace ℝ (Fin d)} {s V D_s : ℝ}
    (hD : HasBoundedRelativeSize f x₀ s V D_s) (hDs : 0 < D_s)
    (hx : x ∈ initialLevelSet f x₀) (hy : y ∈ initialLevelSet f x₀) :
    V * (localNorm f x (x - y) / D_s) ^ s ≤ bregmanSymm f x y := by
  rw [Real.div_rpow (localNorm_nonneg f x (x - y)) hDs.le, mul_div_assoc']
  exact (div_le_iff₀' (Real.rpow_pos_of_pos hDs s)).mpr (hD.mul_localNorm_rpow_le hx hy)

/-- `relativeSize f x₀ s` is unconditionally nonnegative under `HasPosDefHessian f`. -/
theorem HasPosDefHessian.relativeSize_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    0 ≤ relativeSize f x₀ s := by
  rw [relativeSize_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, -, y, -, -, rfl⟩
  exact mul_nonneg (localNorm_nonneg f x (x - y))
    (Real.rpow_nonneg (div_nonneg (hf.bregmanMax_nonneg x₀) (hf.bregmanSymm_nonneg x y)) _)

/-- Any `HasBoundedRelativeSize f x₀ s V D_s` dominates `relativeSize f x₀ s` under
`HasPosDefHessian f`. -/
theorem HasPosDefHessian.relativeSize_le_of_hasBoundedRelativeSize
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x₀ : EuclideanSpace ℝ (Fin d)} {s V D_s : ℝ}
    (hD : HasBoundedRelativeSize f x₀ s V D_s) :
    relativeSize f x₀ s ≤ D_s := by
  rw [relativeSize_def]
  by_cases hne : (relativeSizeSet f x₀ s).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    have hβ_pos : 0 < bregmanSymm f x y := hf.bregmanSymm_pos_iff.mpr hxy
    have hs_pos : 0 < s := by linarith [hD.s_ge_two]
    have h2 : localNorm f x (x - y) * (bregmanMax f x₀ / bregmanSymm f x y) ^ (1 / s) ≤
        localNorm f x (x - y) * (V / bregmanSymm f x y) ^ (1 / s) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (div_nonneg (hf.bregmanMax_nonneg x₀) hβ_pos.le)
        (div_le_div_of_nonneg_right hD.hasBoundedBregman.bregmanMax_le hβ_pos.le)
        (by positivity)) (localNorm_nonneg f x (x - y))
    have hlhs_nn : 0 ≤ localNorm f x (x - y) * (bregmanMax f x₀ / bregmanSymm f x y) ^ (1 / s) :=
      mul_nonneg (localNorm_nonneg f x (x - y))
        (Real.rpow_nonneg (div_nonneg (hf.bregmanMax_nonneg x₀) hβ_pos.le) _)
    have hpow2 : (localNorm f x (x - y) * (V / bregmanSymm f x y) ^ (1 / s)) ^ s =
        V * localNorm f x (x - y) ^ s / bregmanSymm f x y := by
      rw [Real.mul_rpow (localNorm_nonneg f x (x - y))
          (Real.rpow_nonneg (div_nonneg hD.hasBoundedBregman.nonneg hβ_pos.le) _),
        ← Real.rpow_mul (div_nonneg hD.hasBoundedBregman.nonneg hβ_pos.le),
        one_div_mul_cancel hs_pos.ne', Real.rpow_one]; ring
    have h_le_s : (localNorm f x (x - y) *
        (bregmanMax f x₀ / bregmanSymm f x y) ^ (1 / s)) ^ s ≤ D_s ^ s :=
      (Real.rpow_le_rpow hlhs_nn h2 hs_pos.le).trans
        (hpow2 ▸ (div_le_iff₀ hβ_pos).mpr (by linarith [hD.mul_localNorm_rpow_le hx hy]))
    calc localNorm f x (x - y) * (bregmanMax f x₀ / bregmanSymm f x y) ^ (1 / s)
        = ((localNorm f x (x - y) * (bregmanMax f x₀ / bregmanSymm f x y) ^ (1 / s)) ^ s) ^
            (1 / s) := by
          rw [← Real.rpow_mul hlhs_nn, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
      _ ≤ (D_s ^ s) ^ (1 / s) := Real.rpow_le_rpow (Real.rpow_nonneg hlhs_nn s) h_le_s
          (by positivity)
      _ = D_s := by rw [← Real.rpow_mul hD.nonneg, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  · rw [not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hD.nonneg

/-- When `bregmanMaxSet f x₀` and `relativeSizeSet f x₀ s` are bounded above and `2 ≤ s`,
`relativeSize f x₀ s` satisfies `HasBoundedRelativeSize`. -/
theorem HasPosDefHessian.hasBoundedRelativeSize_relativeSize {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hs : 2 ≤ s) (hbddV : BddAbove (bregmanMaxSet f x₀))
    (hbddD : BddAbove (relativeSizeSet f x₀ s)) :
    HasBoundedRelativeSize f x₀ s (bregmanMax f x₀) (relativeSize f x₀ s) := by
  refine hasBoundedRelativeSize_iff.mpr
    ⟨hs, hf.relativeSize_nonneg x₀ s, hf.hasBoundedBregman_bregmanMax hbddV, fun x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp [localNorm_zero, Real.zero_rpow (by linarith : s ≠ 0)]
  · have hβ_pos : 0 < bregmanSymm f x y := hf.bregmanSymm_pos_iff.mpr hxy
    have hV_nn : 0 ≤ bregmanMax f x₀ := hf.bregmanMax_nonneg x₀
    have hs_pos : 0 < s := by linarith
    have hR_nn : 0 ≤ (bregmanMax f x₀ / bregmanSymm f x y) ^ (1 / s) :=
      Real.rpow_nonneg (div_nonneg hV_nn hβ_pos.le) _
    have hpow := Real.rpow_le_rpow (mul_nonneg (localNorm_nonneg f x (x - y)) hR_nn)
      (le_csSup hbddD ⟨x, hx, y, hy, hxy, rfl⟩) hs_pos.le
    rw [Real.mul_rpow (localNorm_nonneg f x (x - y)) hR_nn,
      ← Real.rpow_mul (div_nonneg hV_nn hβ_pos.le),
      one_div_mul_cancel hs_pos.ne', Real.rpow_one] at hpow
    have hdiv := (div_le_iff₀ hβ_pos).mp (by
      calc localNorm f x (x - y) ^ s * bregmanMax f x₀ / bregmanSymm f x y
          = localNorm f x (x - y) ^ s * (bregmanMax f x₀ / bregmanSymm f x y) := by ring
        _ ≤ relativeSize f x₀ s ^ s := hpow)
    linarith

/-- Log-convexity of `relativeSize f x₀ s` in `s` (`UN.tex`, lines 1219–1222). -/
theorem HasPosDefHessian.relativeSize_log_convex {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ : EuclideanSpace ℝ (Fin d)} {s₁ s s₂ : ℝ}
    (hs₁ : 2 ≤ s₁) (h1 : s₁ ≤ s) (h2 : s ≤ s₂) (h12 : s₁ < s₂)
    (hbddV : BddAbove (bregmanMaxSet f x₀))
    (hbdd₁ : BddAbove (relativeSizeSet f x₀ s₁))
    (hbdd₂ : BddAbove (relativeSizeSet f x₀ s₂)) :
    BddAbove (relativeSizeSet f x₀ s) ∧
      relativeSize f x₀ s ≤
        relativeSize f x₀ s₁ ^ ((s₂ - s) / (s₂ - s₁)) *
          relativeSize f x₀ s₂ ^ ((s - s₁) / (s₂ - s₁)) := by
  let lam := (s₂ - s) / (s₂ - s₁)
  let μ := (s - s₁) / (s₂ - s₁)
  have hden : 0 < s₂ - s₁ := sub_pos.mpr h12
  have hlam : 0 ≤ lam := div_nonneg (sub_nonneg.mpr h2) hden.le
  have hμ : 0 ≤ μ := div_nonneg (sub_nonneg.mpr h1) hden.le
  have hsum : lam + μ = 1 := by dsimp [lam, μ]; field_simp [hden.ne']; ring
  have hinv_le : 1 / s ≤ lam * (1 / s₁) + μ * (1 / s₂) := by
    have hnum : 0 ≤ (s₂ - s₁) * (s - s₁) * (s₂ - s) :=
      mul_nonneg (mul_nonneg hden.le (sub_nonneg.mpr h1)) (sub_nonneg.mpr h2)
    have hdiff : lam * (1 / s₁) + μ * (1 / s₂) - 1 / s =
        (s₂ - s₁) * (s - s₁) * (s₂ - s) / (s * s₁ * s₂ * (s₂ - s₁)) := by
      dsimp [lam, μ]
      field_simp [(by linarith : 0 < s).ne', (by linarith : 0 < s₁).ne',
        (by linarith : 0 < s₂).ne', hden.ne']; ring
    linarith [div_nonneg hnum (mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ s)
      (by linarith : 0 ≤ s₁)) (by linarith : 0 ≤ s₂)) hden.le)]
  have hbound : ∀ r ∈ relativeSizeSet f x₀ s,
      r ≤ relativeSize f x₀ s₁ ^ lam * relativeSize f x₀ s₂ ^ μ := by
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    have hβ_pos : 0 < bregmanSymm f x y := hf.bregmanSymm_pos_iff.mpr hxy
    have hR_ge : 1 ≤ bregmanMax f x₀ / bregmanSymm f x y :=
      (one_le_div hβ_pos).mpr (bregmanSymm_le_bregmanMax hbddV hx hy)
    have hR_pos : 0 < bregmanMax f x₀ / bregmanSymm f x y := lt_of_lt_of_le one_pos hR_ge
    let R := bregmanMax f x₀ / bregmanSymm f x y
    let dxy := localNorm f x (x - y)
    have hdxy_nn : 0 ≤ dxy := localNorm_nonneg f x (x - y)
    have hR_pow : R ^ (1 / s) ≤ (R ^ (1 / s₁)) ^ lam * (R ^ (1 / s₂)) ^ μ :=
      (Real.rpow_le_rpow_of_exponent_le hR_ge hinv_le).trans_eq <| by
        rw [Real.rpow_add hR_pos, ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hR_pos.le,
          mul_comm lam, mul_comm μ]
    have hd_pow : dxy = dxy ^ lam * dxy ^ μ := by
      rcases eq_or_lt_of_le hdxy_nn with hd0 | hd_pos
      · rw [← hd0]; by_cases hlam0 : lam = 0
        · rw [hlam0, show μ = 1 by linarith, Real.rpow_zero, Real.rpow_one, mul_zero]
        · rw [Real.zero_rpow hlam0, zero_mul]
      · rw [← Real.rpow_add hd_pos, hsum, Real.rpow_one]
    have hR1_nn : 0 ≤ R ^ (1 / s₁) := Real.rpow_nonneg hR_pos.le _
    have hR2_nn : 0 ≤ R ^ (1 / s₂) := Real.rpow_nonneg hR_pos.le _
    have hpow₁ := Real.rpow_le_rpow (mul_nonneg hdxy_nn hR1_nn)
      (le_csSup hbdd₁ ⟨x, hx, y, hy, hxy, rfl⟩) hlam
    have hpow₂ := Real.rpow_le_rpow (mul_nonneg hdxy_nn hR2_nn)
      (le_csSup hbdd₂ ⟨x, hx, y, hy, hxy, rfl⟩) hμ
    rw [Real.mul_rpow hdxy_nn hR1_nn] at hpow₁; rw [Real.mul_rpow hdxy_nn hR2_nn] at hpow₂
    calc dxy * R ^ (1 / s)
        ≤ (dxy ^ lam * dxy ^ μ) * ((R ^ (1 / s₁)) ^ lam * (R ^ (1 / s₂)) ^ μ) := by
          rw [← hd_pow]; exact mul_le_mul_of_nonneg_left hR_pow hdxy_nn
      _ = (dxy ^ lam * (R ^ (1 / s₁)) ^ lam) * (dxy ^ μ * (R ^ (1 / s₂)) ^ μ) := by ring
      _ ≤ relativeSize f x₀ s₁ ^ lam * relativeSize f x₀ s₂ ^ μ := mul_le_mul hpow₁ hpow₂
          (mul_nonneg (Real.rpow_nonneg hdxy_nn _) (Real.rpow_nonneg hR2_nn _))
          (Real.rpow_nonneg (hf.relativeSize_nonneg x₀ s₁) _)
  refine ⟨⟨_, hbound⟩, ?_⟩
  by_cases hne : (relativeSizeSet f x₀ s).Nonempty
  · exact csSup_le hne hbound
  · rw [relativeSize_def, not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact mul_nonneg (Real.rpow_nonneg (hf.relativeSize_nonneg x₀ s₁) lam)
      (Real.rpow_nonneg (hf.relativeSize_nonneg x₀ s₂) μ)

/-- Remark 1 (`UN.tex`, lines 1225–1227): if `‖y - x‖_x^2 ≤ bregmanSymm f x y` on
`initialLevelSet f x₀`, then `D ^ (1 - 2 / s) * V ^ (1 / s)` is a valid `s`-relative size bound
for `2 ≤ s`. -/
theorem hasBoundedRelativeSize_of_sq_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {D V s : ℝ}
    (hs : 2 ≤ s) (hD : HasBoundedLevelSet f x₀ D) (hV : HasBoundedBregman f x₀ V)
    (hself : ∀ x ∈ initialLevelSet f x₀, ∀ y ∈ initialLevelSet f x₀,
      localNorm f x (y - x) ^ 2 ≤ bregmanSymm f x y) :
    HasBoundedRelativeSize f x₀ s V (D ^ (1 - 2 / s) * V ^ (1 / s)) := by
  have hs_pos : 0 < s := by linarith
  refine hasBoundedRelativeSize_iff.mpr ⟨hs, mul_nonneg (Real.rpow_nonneg hD.nonneg _)
    (Real.rpow_nonneg hV.nonneg _), hV, fun x hx y hy ↦ ?_⟩
  have hsq : localNorm f x (x - y) ^ 2 ≤ bregmanSymm f x y := by
    rw [← neg_sub y x, localNorm_neg]; exact hself x hx y hy
  have hpow_split : localNorm f x (x - y) ^ s =
      localNorm f x (x - y) ^ (s - 2) * localNorm f x (x - y) ^ 2 := by
    rcases eq_or_lt_of_le (localNorm_nonneg f x (x - y)) with hd0 | hd_pos
    · rw [← hd0, Real.zero_rpow hs_pos.ne', zero_pow two_ne_zero, mul_zero]
    · rw [← Real.rpow_two (localNorm f x (x - y)), ← Real.rpow_add hd_pos, sub_add_cancel]
  rw [Real.mul_rpow (Real.rpow_nonneg hD.nonneg _) (Real.rpow_nonneg hV.nonneg _),
    ← Real.rpow_mul hD.nonneg, ← Real.rpow_mul hV.nonneg, one_div_mul_cancel hs_pos.ne',
    Real.rpow_one, show (1 - 2 / s) * s = s - 2 by field_simp [hs_pos.ne']]
  have hpow_le := Real.rpow_le_rpow (localNorm_nonneg f x (x - y))
    (hD.localNorm_sub_le hx hy) (by linarith : 0 ≤ s - 2)
  calc V * localNorm f x (x - y) ^ s
      = V * (localNorm f x (x - y) ^ (s - 2) * localNorm f x (x - y) ^ 2) := by rw [hpow_split]
    _ ≤ V * (D ^ (s - 2) * bregmanSymm f x y) := mul_le_mul_of_nonneg_left
        (mul_le_mul hpow_le hsq (sq_nonneg _) (Real.rpow_nonneg hD.nonneg _)) hV.nonneg
    _ = D ^ (s - 2) * V * bregmanSymm f x y := by ring

/-- Corollary of Remark 1 (`UN.tex`, lines 1225–1227). -/
theorem HasPosDefHessian.relativeSize_le_of_sq_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ : EuclideanSpace ℝ (Fin d)} {D V s : ℝ}
    (hs : 2 ≤ s) (hD : HasBoundedLevelSet f x₀ D) (hV : HasBoundedBregman f x₀ V)
    (hself : ∀ x ∈ initialLevelSet f x₀, ∀ y ∈ initialLevelSet f x₀,
      localNorm f x (y - x) ^ 2 ≤ bregmanSymm f x y) :
    relativeSize f x₀ s ≤ D ^ (1 - 2 / s) * V ^ (1 / s) :=
  hf.relativeSize_le_of_hasBoundedRelativeSize (hasBoundedRelativeSize_of_sq_le hs hD hV hself)

/-- Remark 2 (`UN.tex`, lines 1228–1231): if `μ_s * ‖x - y‖_x^s ≤ bregmanSymm f x y` (`0 < μ_s`)
on `initialLevelSet f x₀`, then `(V / μ_s) ^ (1 / s)` is a valid `s`-relative size bound. -/
theorem hasBoundedRelativeSize_of_rpow_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {V s μ_s : ℝ}
    (hs : 2 ≤ s) (hμ : 0 < μ_s) (hV : HasBoundedBregman f x₀ V)
    (huni : ∀ x ∈ initialLevelSet f x₀, ∀ y ∈ initialLevelSet f x₀,
      μ_s * localNorm f x (x - y) ^ s ≤ bregmanSymm f x y) :
    HasBoundedRelativeSize f x₀ s V ((V / μ_s) ^ (1 / s)) := by
  refine hasBoundedRelativeSize_iff.mpr
    ⟨hs, Real.rpow_nonneg (div_nonneg hV.nonneg hμ.le) _, hV, fun x hx y hy ↦ ?_⟩
  rw [← Real.rpow_mul (div_nonneg hV.nonneg hμ.le),
    one_div_mul_cancel (by linarith : s ≠ 0), Real.rpow_one]
  calc V * localNorm f x (x - y) ^ s
      = (V / μ_s) * (μ_s * localNorm f x (x - y) ^ s) := by field_simp [hμ.ne']
    _ ≤ (V / μ_s) * bregmanSymm f x y :=
        mul_le_mul_of_nonneg_left (huni x hx y hy) (div_nonneg hV.nonneg hμ.le)

/-- Corollary of Remark 2 (`UN.tex`, lines 1228–1231):
`relativeSize f x₀ s ≤ (V / μ_s) ^ (1 / s)`. -/
theorem HasPosDefHessian.relativeSize_le_of_rpow_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ : EuclideanSpace ℝ (Fin d)} {V s μ_s : ℝ}
    (hs : 2 ≤ s) (hμ : 0 < μ_s) (hV : HasBoundedBregman f x₀ V)
    (huni : ∀ x ∈ initialLevelSet f x₀, ∀ y ∈ initialLevelSet f x₀,
      μ_s * localNorm f x (x - y) ^ s ≤ bregmanSymm f x y) :
    relativeSize f x₀ s ≤ (V / μ_s) ^ (1 / s) :=
  hf.relativeSize_le_of_hasBoundedRelativeSize (hasBoundedRelativeSize_of_rpow_le hs hμ hV huni)

/-- Self-concordant specialization of Remark 2 (`UN.tex`, line 1230):
`relativeSize f x₀ 2 ≤ √V`. -/
theorem HasPosDefHessian.relativeSize_two_le_sqrt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ : EuclideanSpace ℝ (Fin d)} {V : ℝ}
    (hV : HasBoundedBregman f x₀ V)
    (hself : ∀ x ∈ initialLevelSet f x₀, ∀ y ∈ initialLevelSet f x₀,
      localNorm f x (y - x) ^ 2 ≤ bregmanSymm f x y) :
    relativeSize f x₀ 2 ≤ Real.sqrt V := by
  have h := hf.relativeSize_le_of_rpow_le le_rfl one_pos hV fun x hx y hy ↦ by
    rw [one_mul, Real.rpow_two, ← neg_sub y x, localNorm_neg]; exact hself x hx y hy
  rwa [div_one, ← Real.sqrt_eq_rpow] at h

end RelativeSize

/-! ### Lemma 9 and `\label{eq:strictly_gnorm_bound}` -/

section LemmaEightAndSuboptimality

variable {d : ℕ}

/-- Auxiliary domination lemma for Lemma 9: for `2 ≤ s ≤ q`,
`relativeSize f x₀ q ≤ relativeSize f x₀ s ^ (s / q) * D ^ (1 - s / q)`. -/
theorem HasPosDefHessian.relativeSize_le_rpow_mul_diam_rpow {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ : EuclideanSpace ℝ (Fin d)} {s q D : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ q) (hD : HasBoundedLevelSet f x₀ D)
    (hbddS : BddAbove (relativeSizeSet f x₀ s)) :
    BddAbove (relativeSizeSet f x₀ q) ∧
      relativeSize f x₀ q ≤ relativeSize f x₀ s ^ (s / q) * D ^ (1 - s / q) := by
  have hs_pos : 0 < s := by linarith
  have hq_pos : 0 < q := by linarith
  have hbound : ∀ r ∈ relativeSizeSet f x₀ q,
      r ≤ relativeSize f x₀ s ^ (s / q) * D ^ (1 - s / q) := by
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    have hβ_pos : 0 < bregmanSymm f x y := hf.bregmanSymm_pos_iff.mpr hxy
    let R := bregmanMax f x₀ / bregmanSymm f x y
    let dxy := localNorm f x (x - y)
    have hdxy_nn : 0 ≤ dxy := localNorm_nonneg f x (x - y)
    have hR_nn : 0 ≤ R := div_nonneg (hf.bregmanMax_nonneg x₀) hβ_pos.le
    have h1 := Real.rpow_le_rpow (mul_nonneg hdxy_nn (Real.rpow_nonneg hR_nn _))
      (le_csSup hbddS ⟨x, hx, y, hy, hxy, rfl⟩) (div_nonneg hs_pos.le hq_pos.le)
    have h2 := Real.rpow_le_rpow hdxy_nn (hD.localNorm_sub_le hx hy)
      (sub_nonneg.mpr ((div_le_one hq_pos).mpr hsq))
    have heq : dxy * R ^ (1 / q) = (dxy * R ^ (1 / s)) ^ (s / q) * dxy ^ (1 - s / q) := by
      rw [Real.mul_rpow hdxy_nn (Real.rpow_nonneg hR_nn _), ← Real.rpow_mul hR_nn,
        show (1 / s) * (s / q) = 1 / q by field_simp [hs_pos.ne', hq_pos.ne']]
      rcases eq_or_lt_of_le hdxy_nn with hd0 | hd_pos
      · rw [← hd0, Real.zero_rpow (div_pos hs_pos hq_pos).ne']; ring
      · conv_lhs => rw [show dxy = dxy ^ (s / q) * dxy ^ (1 - s / q) by
          rw [← Real.rpow_add hd_pos, add_sub_cancel, Real.rpow_one]]
        ring
    rw [heq]
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hdxy_nn _)
      (Real.rpow_nonneg (hf.relativeSize_nonneg x₀ s) _)
  refine ⟨⟨_, hbound⟩, ?_⟩
  by_cases hne : (relativeSizeSet f x₀ q).Nonempty
  · exact csSup_le hne hbound
  · rw [relativeSize_def, not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact mul_nonneg (Real.rpow_nonneg (hf.relativeSize_nonneg x₀ s) _)
      (Real.rpow_nonneg hD.nonneg _)

/-- Lemma 9 (`\label{le:dsd_decrease}`, power form):
`relativeSize f x₀ q ^ q ≤ relativeSize f x₀ s ^ s * D ^ (q - s)` for `2 ≤ s ≤ q`. -/
theorem HasPosDefHessian.relativeSize_rpow_le_diam_mul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ : EuclideanSpace ℝ (Fin d)} {s q D : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ q) (hD : HasBoundedLevelSet f x₀ D)
    (hbddS : BddAbove (relativeSizeSet f x₀ s)) :
    relativeSize f x₀ q ^ q ≤ relativeSize f x₀ s ^ s * D ^ (q - s) := by
  have hq_pos : 0 < q := by linarith
  have hDs_nn : 0 ≤ relativeSize f x₀ s := hf.relativeSize_nonneg x₀ s
  have hpow := Real.rpow_le_rpow (hf.relativeSize_nonneg x₀ q)
    (hf.relativeSize_le_rpow_mul_diam_rpow hs hsq hD hbddS).2 hq_pos.le
  rwa [Real.mul_rpow (Real.rpow_nonneg hDs_nn _) (Real.rpow_nonneg hD.nonneg _),
    ← Real.rpow_mul hDs_nn, ← Real.rpow_mul hD.nonneg, div_mul_cancel₀ s hq_pos.ne',
    sub_mul, one_mul, div_mul_cancel₀ s hq_pos.ne'] at hpow

/-- Lemma 9 (`\label{le:dsd_decrease}`, product form with `levelSetDiam`). -/
theorem HasPosDefHessian.levelSetDiam_rpow_mul_relativeSize_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ : EuclideanSpace ℝ (Fin d)} {s q : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ q) (hbddD : BddAbove (localLevelDiamSet f x₀))
    (hbddS : BddAbove (relativeSizeSet f x₀ s)) :
    levelSetDiam f x₀ ^ s * relativeSize f x₀ q ^ q ≤
      levelSetDiam f x₀ ^ q * relativeSize f x₀ s ^ s := by
  have hr := hf.relativeSize_rpow_le_diam_mul hs hsq (hasBoundedLevelSet_levelSetDiam hbddD) hbddS
  have hD_nn : 0 ≤ levelSetDiam f x₀ := levelSetDiam_nonneg f x₀
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · rw [← hD0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul, zero_mul]
  · calc levelSetDiam f x₀ ^ s * relativeSize f x₀ q ^ q
        ≤ levelSetDiam f x₀ ^ s * (relativeSize f x₀ s ^ s * levelSetDiam f x₀ ^ (q - s)) :=
          mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hD_nn s)
      _ = levelSetDiam f x₀ ^ q * relativeSize f x₀ s ^ s := by
          rw [mul_left_comm, ← Real.rpow_add hD_pos, add_sub_cancel]; ring

/-- Lemma 9 (`\label{le:dsd_decrease}`, quotient form): for `2 ≤ s ≤ q` and `0 < D`,
`(relativeSize f x₀ q / D) ^ q ≤ (relativeSize f x₀ s / D) ^ s`. -/
theorem HasPosDefHessian.relativeSize_div_diam_rpow_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ : EuclideanSpace ℝ (Fin d)} {s q D : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ q) (hD_pos : 0 < D) (hD : HasBoundedLevelSet f x₀ D)
    (hbddS : BddAbove (relativeSizeSet f x₀ s)) :
    (relativeSize f x₀ q / D) ^ q ≤ (relativeSize f x₀ s / D) ^ s := by
  have hr := hf.relativeSize_rpow_le_diam_mul hs hsq hD hbddS
  rw [Real.div_rpow (hf.relativeSize_nonneg x₀ q) hD_pos.le,
    Real.div_rpow (hf.relativeSize_nonneg x₀ s) hD_pos.le,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hD_pos q) (Real.rpow_pos_of_pos hD_pos s)]
  calc relativeSize f x₀ q ^ q * D ^ s
      ≤ (relativeSize f x₀ s ^ s * D ^ (q - s)) * D ^ s :=
        mul_le_mul_of_nonneg_right hr (Real.rpow_pos_of_pos hD_pos s).le
    _ = relativeSize f x₀ s ^ s * D ^ q := by
        rw [mul_assoc, ← Real.rpow_add hD_pos, sub_add_cancel]

/-- Convexity of the initial sublevel set `initialLevelSet f x₀` under `HasPosDefHessian f`. -/
theorem HasPosDefHessian.convex_initialLevelSet {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (initialLevelSet f x₀) := by
  simpa [initialLevelSet_def] using hf.convexOn.convex_le (f x₀)

private lemma hasDerivAt_line_grad_rs {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (x w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ f (x + τ • w)) ⟪gradient f (x + t • w), w⟫_ℝ t := by
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • w) w t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    (hf (x + t • w)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline

/-- Integral lower bound from `HasBoundedRelativeSize` (`UN.tex`, lines 1255–1259). -/
theorem HasPosDefHessian.sub_add_inner_ge_of_hasBoundedRelativeSize
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x₀ x y : EuclideanSpace ℝ (Fin d)} {s V D_s : ℝ}
    (hD : HasBoundedRelativeSize f x₀ s V D_s) (hDs : 0 < D_s)
    (hx : x ∈ initialLevelSet f x₀) (hy : y ∈ initialLevelSet f x₀) :
    f x + ⟪gradient f x, y - x⟫_ℝ + (V / s) * (localNorm f x (x - y) / D_s) ^ s ≤ f y := by
  let w := y - x
  let φ : ℝ → ℝ := fun τ ↦ f (x + τ • w) - τ * ⟪gradient f x, w⟫_ℝ
  let φ' : ℝ → ℝ := fun τ ↦ ⟪gradient f (x + τ • w) - gradient f x, w⟫_ℝ
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ ↦ by
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * ⟪gradient f x, w⟫_ℝ) ⟪gradient f x, w⟫_ℝ t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const ⟪gradient f x, w⟫_ℝ
    exact ((hasDerivAt_line_grad_rs hf.differentiable x w t).sub h2).congr_deriv
      (by simp only [φ', inner_sub_left])
  have hcont : Continuous φ' :=
    (((differentiable_gradient_rs hf.contDiff).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).inner
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hdiff_eq : φ 1 - φ 0 = f y - f x - ⟪gradient f x, y - x⟫_ℝ := by
    dsimp [φ, w]; simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero,
      add_sub_cancel]; ring
  have hs1_pos : 0 < s - 1 := by linarith [hD.s_ge_two]
  let c : ℝ := V * (localNorm f x (x - y) / D_s) ^ s
  have hptwise : ∀ τ ∈ Icc (0 : ℝ) 1, c * τ ^ (s - 1) ≤ φ' τ := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.1 with hτ0 | hτ_pos
    · rw [← hτ0, Real.zero_rpow hs1_pos.ne', mul_zero]; dsimp [φ']; simp
    · have hz : x + τ • w ∈ initialLevelSet f x₀ := by
        rw [show x + τ • w = (1 - τ) • x + τ • y by
          dsimp [w]; simp only [sub_smul, one_smul, smul_sub]; abel]
        exact hf.convex_initialLevelSet x₀ hx hy (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
      have hbr := hD.bregmanSymm_ge hDs hx hz
      rw [bregmanSymm_comm, bregmanSymm_def, show (x + τ • w) - x = τ • w by abel,
        show localNorm f x (x - (x + τ • w)) = τ * localNorm f x (x - y) by
          rw [sub_add_cancel_left, localNorm_neg, localNorm_smul, abs_of_pos hτ_pos,
            show w = -(x - y) by simp [w], localNorm_neg],
        mul_div_assoc, Real.mul_rpow hτ_pos.le (div_nonneg (localNorm_nonneg _ _ _) hDs.le),
        inner_smul_right] at hbr
      have hτ_split : τ ^ s / τ = τ ^ (s - 1) := div_eq_of_eq_mul hτ_pos.ne' (by
        rw [show τ ^ s = τ ^ ((s - 1) + 1) by congr 1; ring, Real.rpow_add hτ_pos, Real.rpow_one])
      calc c * τ ^ (s - 1) = (V * (τ ^ s * (localNorm f x (x - y) / D_s) ^ s)) / τ := by
            rw [← hτ_split]; dsimp [c]; ring
        _ ≤ τ * φ' τ / τ := div_le_div_of_nonneg_right hbr hτ_pos.le
        _ = φ' τ := mul_div_cancel_left₀ (φ' τ) hτ_pos.ne'
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegral.intervalIntegrable_rpow (μ := MeasureTheory.volume)
      (Or.inl hs1_pos.le)).const_mul c)
    (hcont.intervalIntegrable 0 1) hptwise
  have hval : ∫ τ in (0 : ℝ)..1, c * τ ^ (s - 1) =
      (V / s) * (localNorm f x (x - y) / D_s) ^ s := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.one_rpow, Real.zero_rpow (by linarith : s - 1 + 1 ≠ 0), sub_zero,
      show s - 1 + 1 = s by ring]
    dsimp [c]; ring
  rw [hval, hftc, hdiff_eq] at hmono; linarith

/-- Gradient-norm suboptimality bound (`\label{eq:strictly_gnorm_bound}`, `UN.tex`, lines
1261–1264). -/
theorem HasPosDefHessian.sub_min_le_of_hasBoundedRelativeSize
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x₀ x_star x : EuclideanSpace ℝ (Fin d)} {s V D_s : ℝ}
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedRelativeSize f x₀ s V D_s)
    (hV : 0 < V) (hx : x ∈ initialLevelSet f x₀) :
    f x - f x_star ≤
      V * ((s - 1) / s) * (D_s * localDualNorm f x (gradient f x) / V) ^ (s / (s - 1)) := by
  have hx_star : x_star ∈ initialLevelSet f x₀ := isMinOn_mem_initialLevelSet hmin
  have hs_pos : 0 < s := by linarith [hD.s_ge_two]
  have hs1_pos : 0 < s - 1 := by linarith [hD.s_ge_two]
  rcases eq_or_lt_of_le hD.nonneg with hDs0 | hDs_pos
  · have hmul := hD.mul_localNorm_rpow_le hx hx_star
    rw [← hDs0, Real.zero_rpow hs_pos.ne', zero_mul] at hmul
    have hr0 : localNorm f x (x - x_star) = 0 := by
      by_contra hne
      have := Real.rpow_pos_of_pos
        (lt_of_le_of_ne (localNorm_nonneg f x (x - x_star)) (Ne.symm hne)) s
      nlinarith
    rw [sub_eq_zero.mp ((hf.localNorm_eq_zero_iff x).mp hr0), sub_self]
    positivity [localDualNorm_nonneg f x_star (gradient f x_star)]
  · have hint := hf.sub_add_inner_ge_of_hasBoundedRelativeSize hD hDs_pos hx hx_star
    have hcs := hf.inner_le_localDualNorm_mul_localNorm x (gradient f x) (x - x_star)
    have hinner_neg : -⟪gradient f x, x_star - x⟫_ℝ = ⟪gradient f x, x - x_star⟫_ℝ := by
      rw [show x_star - x = -(x - x_star) by abel, inner_neg_right, neg_neg]
    let a : ℝ := (D_s * localDualNorm f x (gradient f x) / V) ^ (s / (s - 1))
    let b : ℝ := (localNorm f x (x - x_star) / D_s) ^ s
    have hyoung := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hs1_pos.le hs_pos.le)
      (div_nonneg zero_le_one hs_pos.le)
      (Real.rpow_nonneg
        (div_nonneg (mul_nonneg hDs_pos.le (localDualNorm_nonneg f x (gradient f x))) hV.le)
        (s / (s - 1)))
      (Real.rpow_nonneg (div_nonneg (localNorm_nonneg f x (x - x_star)) hDs_pos.le) s)
      (by field_simp [hs_pos.ne']; ring : (s - 1) / s + 1 / s = 1)
    change a ^ ((s - 1) / s) * b ^ (1 / s) ≤ (s - 1) / s * a + 1 / s * b at hyoung
    rw [show a ^ ((s - 1) / s) = D_s * localDualNorm f x (gradient f x) / V by
      dsimp [a]; rw [← Real.rpow_mul (div_nonneg (mul_nonneg hDs_pos.le
        (localDualNorm_nonneg f x _)) hV.le), show (s / (s - 1)) * ((s - 1) / s) = 1 by
          field_simp [hs_pos.ne', hs1_pos.ne'], Real.rpow_one],
      show b ^ (1 / s) = localNorm f x (x - x_star) / D_s by
        dsimp [b]; rw [← Real.rpow_mul (div_nonneg (localNorm_nonneg f x _) hDs_pos.le),
          mul_one_div_cancel hs_pos.ne', Real.rpow_one]] at hyoung
    have hmul := mul_le_mul_of_nonneg_left hyoung hV.le
    rw [show V * ((D_s * localDualNorm f x (gradient f x) / V) *
        (localNorm f x (x - x_star) / D_s)) =
        localDualNorm f x (gradient f x) * localNorm f x (x - x_star) by
      field_simp [hV.ne', hDs_pos.ne']] at hmul
    have hrhs : V * ((s - 1) / s * a + 1 / s * b) = V * ((s - 1) / s) * a + (V / s) * b := by
      ring
    dsimp only [a, b] at hrhs hmul; linarith

/-- Quotient form of `\label{eq:strictly_gnorm_bound}` (`UN.tex`, lines 1261–1264). -/
theorem HasPosDefHessian.div_bregman_sub_min_le_of_hasBoundedRelativeSize
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x₀ x_star x : EuclideanSpace ℝ (Fin d)} {s V D_s : ℝ}
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedRelativeSize f x₀ s V D_s)
    (hV : 0 < V) (hx : x ∈ initialLevelSet f x₀) :
    (f x - f x_star) / V ≤
      ((s - 1) / s) * (D_s * localDualNorm f x (gradient f x) / V) ^ (s / (s - 1)) := by
  rw [div_le_iff₀ hV]
  linarith [hf.sub_min_le_of_hasBoundedRelativeSize hmin hD hV hx]

end LemmaEightAndSuboptimality

end Papers.arxiv_2405_18926
