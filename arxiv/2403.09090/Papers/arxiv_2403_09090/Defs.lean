module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Zheng, Nicolas Loizou, Pengcheng
   You, Enrique Mallada, "Dissipative Gradient Descent Ascent Method: A Control Theory Inspired
   Algorithm for Min-max Optimization", arXiv:2403.09090, https://arxiv.org/abs/2403.09090.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.SaddlePoint
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Convex.Strong

/-!
# Core Definitions, Algorithms, and Structural Properties for DGDA

Formalization of Sections 2 and 3 of Zheng, Loizou, You, and Mallada, *Dissipative Gradient
Descent Ascent Method: A Control Theory Inspired Algorithm for Min-max Optimization*
(`arXiv:2403.09090`).

## Main declarations

- **Problem formulation & assumptions**: `IsSaddlePoint`, `isSaddlePoint_iff_isSaddlePointOn`,
  `IsLipschitzOp`, `isLipschitzOp_iff_lipschitzWith`, `IsStronglyConvexConcaveSmooth`,
  `IsFullRankBilinear`, `bilinObj`, `bilinCondNum`, `scscCondNum`.
- **First-order algorithms**: `gdaStep`, `gdaIter`, `dgdaStep`, `dgdaIter`, `egStep`, `egIter`,
  `ogdaStep`, `IsProximalPointStep`, `smoothedGdaStep`, `dgdaLyapunov`.
- **2D motivating bilinear system**: `simpleBilin`, `simpleBilinMatrix`,
  `controlledSimpleGdaStep`, `controlledSimpleGda_energy`, `dissipationFilter_energy`,
  `dissipationFilter_energy_contract`, `gda_simpleBilin_energy_growth`.
- **Equilibrium, augmented surrogate & Lemma 1**: `dgdaStep_fixed_iff`, `augmentedSaddle`,
  `hasFDerivAt_augmentedSaddle_left`, `hasFDerivAt_augmentedSaddle_right`,
  `dgdaStep_eq_gdaStep_augmentedSaddle`, `isSaddlePoint_augmentedSaddle_iff`,
  `not_strongConvexOn_augmentedSaddle`, `not_strongConcaveOn_augmentedSaddle`,
  `augmentedSaddle_diag_eq`.

## Source correspondence

- `\label{eq: min-max optimization problem}`, Definition 1 (`Saddle Point`):
  `IsSaddlePoint`, `isSaddlePoint_iff_isSaddlePointOn`, `isSaddlePoint_iff_grad_eq_zero`.
- Definition 2 (`\label{def: strongly convex concave}`, repaired basepoint):
  `strongConvex_firstOrder_iff`, `strongConcave_firstOrder_iff`.
- Definition 3: `IsLipschitzOp`, `isLipschitzOp_iff_lipschitzWith`.
- Assumption 1: `IsStronglyConvexConcaveSmooth`.
- Assumption 2: `IsFullRankBilinear`, `bilinObj`.
- `\label{eq: GD}`, `\label{eq: SGDA}`: `gdaStep`, `dgdaStep`, `egStep`, `ogdaStep`,
  `IsProximalPointStep`, `smoothedGdaStep`.
- `\label{eq: Bilinear Simple}`,
  `\label{eq:V-controlled}` (repaired), `\label{eq:u selection}`:
  `simpleBilin`, `controlledSimpleGdaStep`, `controlledSimpleGda_energy`,
  `dissipationFilter_energy`, `dissipationFilter_energy_contract`.
- `\label{eq:augmented saddle flow}` and Lemma 1 (`Saddle Point Invariance`):
  `augmentedSaddle`, `isSaddlePoint_augmentedSaddle_iff`,
  `not_strongConvexOn_augmentedSaddle`, `not_strongConcaveOn_augmentedSaddle`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2403_09090

section SaddleAndDefinitions

variable {X Y : Type*}

/-- **Saddle point** (Definition 1): `(xStar, yStar)` is a saddle point of `f : X → Y → ℝ` if
`f xStar y ≤ f xStar yStar ≤ f x yStar` for all `x : X` and `y : Y`. -/
def IsSaddlePoint (f : X → Y → ℝ) (xStar : X) (yStar : Y) : Prop :=
  ∀ x y, f xStar y ≤ f xStar yStar ∧ f xStar yStar ≤ f x yStar

/-- Definitional unfolding of `IsSaddlePoint`. -/
theorem isSaddlePoint_def (f : X → Y → ℝ) (xStar : X) (yStar : Y) :
    IsSaddlePoint f xStar yStar ↔ ∀ x y, f xStar y ≤ f xStar yStar ∧ f xStar yStar ≤ f x yStar :=
  Iff.rfl

/-- Bridge between `IsSaddlePoint` and Mathlib's `IsSaddlePointOn Set.univ Set.univ`. -/
theorem isSaddlePoint_iff_isSaddlePointOn (f : X → Y → ℝ) (xStar : X) (yStar : Y) :
    IsSaddlePoint f xStar yStar ↔ IsSaddlePointOn Set.univ Set.univ f xStar yStar := by
  constructor
  · intro h x _ y _
    exact (h x y).1.trans (h x y).2
  · intro h x y
    exact ⟨h xStar (Set.mem_univ _) y (Set.mem_univ _),
      h x (Set.mem_univ _) yStar (Set.mem_univ _)⟩

/-- **$L$-Lipschitz continuity** (Definition 3): `‖op w - op w'‖ ≤ L * ‖w - w'‖` for all
`w, w'`. -/
def IsLipschitzOp {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (L : ℝ) (op : E → F) : Prop :=
  ∀ w w' : E, ‖op w - op w'‖ ≤ L * ‖w - w'‖

/-- Definitional unfolding of `IsLipschitzOp`. -/
theorem isLipschitzOp_def {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (L : ℝ) (op : E → F) :
    IsLipschitzOp L op ↔ ∀ w w' : E, ‖op w - op w'‖ ≤ L * ‖w - w'‖ :=
  Iff.rfl

/-- Bridge between `IsLipschitzOp L op` (for `0 ≤ L`) and Mathlib's `LipschitzWith`. -/
theorem isLipschitzOp_iff_lipschitzWith {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {L : ℝ} (hL : 0 ≤ L) (op : E → F) :
    IsLipschitzOp L op ↔ LipschitzWith ⟨L, hL⟩ op := by
  rw [isLipschitzOp_def, lipschitzWith_iff_dist_le_mul (K := ⟨L, hL⟩)]
  simp only [dist_eq_norm]
  rfl

end SaddleAndDefinitions

section FirstOrderConvexConcave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Repaired Definition 2 (`def: strongly convex concave`, convex side)**: for a differentiable
function `f : E → ℝ` with gradient `g : E → E`, `f` is `μ`-strongly convex on `Set.univ` if and
only if `f w' + ⟪g w', w - w'⟫_ℝ + (μ / 2) * ‖w - w'‖ ^ 2 ≤ f w` for all `w, w' : E`. -/
theorem strongConvex_firstOrder_iff {f : E → ℝ} {g : E → E} {μ : ℝ}
    (hd : ∀ w, HasFDerivAt f (innerSL ℝ (g w)) w) :
    StrongConvexOn Set.univ μ f ↔
      ∀ w w', f w' + ⟪g w', w - w'⟫_ℝ + (μ / 2) * ‖w - w'‖ ^ 2 ≤ f w := by
  constructor
  · intro hf w w'
    have hle := hf.add_add_le_of_hasFDerivWithinAt (Set.mem_univ w') (Set.mem_univ w)
      (hd w').hasFDerivWithinAt
    simpa only [innerSL_apply_apply] using hle
  · intro hfo
    rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set z : E := a • x + b • y
    have hx := hfo x z
    have hy := hfo y z
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      simp only [z]
      calc
        a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
            = (a + b) • (x - (a • x + b • y)) + b • (y - x) := by module
        _ = (1 : ℝ) • (x - (a • x + b • y)) + b • (y - x) := by rw [hab]
        _ = (1 - a - b) • x + (b - b) • y := by module
        _ = (0 : ℝ) • x + (0 : ℝ) • y := by rw [show 1 - a - b = 0 by linarith, sub_self]
        _ = 0 := by simp
    have hinner : a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ = 0 := by
      calc
        a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ
            = ⟪g z, a • (x - z) + b • (y - z)⟫_ℝ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        _ = 0 := by rw [hcomb, inner_zero_right]
    have hxz : x - z = b • (x - y) := by
      simp only [z]
      calc
        x - (a • x + b • y) = (1 - a) • x - b • y := by rw [sub_smul, one_smul]; abel
        _ = b • x - b • y := by rw [show 1 - a = b by linarith]
        _ = b • (x - y) := by rw [smul_sub]
    have hyz : y - z = (-a) • (x - y) := by
      simp only [z]
      calc
        y - (a • x + b • y) = (1 - b) • y - a • x := by rw [sub_smul, one_smul]; abel
        _ = a • y - a • x := by rw [show 1 - b = a by linarith]
        _ = (-a) • (x - y) := by rw [neg_smul, smul_sub]; abel
    have hnx : ‖x - z‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 := by
      rw [hxz, norm_smul, Real.norm_of_nonneg hb, mul_pow]
    have hny : ‖y - z‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
      rw [hyz, norm_smul, norm_neg, Real.norm_of_nonneg ha, mul_pow]
    have hlin : a * (f z + ⟪g z, x - z⟫_ℝ + μ / 2 * ‖x - z‖ ^ 2) +
        b * (f z + ⟪g z, y - z⟫_ℝ + μ / 2 * ‖y - z‖ ^ 2) ≤ a * f x + b * f y :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    have hid : a * (f z + ⟪g z, x - z⟫_ℝ + μ / 2 * ‖x - z‖ ^ 2) +
        b * (f z + ⟪g z, y - z⟫_ℝ + μ / 2 * ‖y - z‖ ^ 2) =
        f z + a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
      rw [hnx, hny]
      calc
        a * (f z + ⟪g z, x - z⟫_ℝ + μ / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) +
            b * (f z + ⟪g z, y - z⟫_ℝ + μ / 2 * (a ^ 2 * ‖x - y‖ ^ 2))
            = (a + b) * f z + (a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ) +
              (a * b) * (b + a) * (μ / 2 * ‖x - y‖ ^ 2) := by ring
        _ = f z + a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
          rw [hab, hinner, add_comm b a, hab]; ring
    have hnorm_ab : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖z‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
      have hsq : ‖z‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
        simp only [z, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_comm y x]
        ring
      have hxy_sq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
        simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
          real_inner_comm y x]
        ring
      rw [hsq, hxy_sq]
      calc
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2)
            = a * (1 - a) * ‖x‖ ^ 2 + b * (1 - b) * ‖y‖ ^ 2 - 2 * a * b * ⟪x, y⟫_ℝ := by ring
        _ = a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by
          rw [show 1 - a = b by linarith, show 1 - b = a by linarith]; ring
    have hmain : f z + μ / 2 * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖z‖ ^ 2) ≤ a * f x + b * f y := by
      calc
        f z + μ / 2 * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖z‖ ^ 2)
            = f z + a * b * (μ / 2 * ‖x - y‖ ^ 2) := by rw [hnorm_ab]; ring
        _ ≤ a * f x + b * f y := by linarith [hlin, hid]
    simp only [smul_eq_mul]
    linarith

/-- First-order characterization of `StrongConcaveOn Set.univ μ f` in terms of the gradient
`g`: `f w ≤ f w' + ⟪g w', w - w'⟫_ℝ - (μ / 2) * ‖w - w'‖ ^ 2` for all `w, w' : E`. -/
theorem strongConcave_firstOrder_iff {f : E → ℝ} {g : E → E} {μ : ℝ}
    (hd : ∀ w, HasFDerivAt f (innerSL ℝ (g w)) w) :
    StrongConcaveOn Set.univ μ f ↔
      ∀ w w', f w ≤ f w' + ⟪g w', w - w'⟫_ℝ - (μ / 2) * ‖w - w'‖ ^ 2 := by
  rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg]
  have hd' : ∀ w, HasFDerivAt (-f) (innerSL ℝ (-g w)) w := fun w ↦ by
    simpa only [map_neg] using (hd w).neg
  rw [strongConvex_firstOrder_iff hd']
  constructor <;> intro h w w' <;> have hw := h w w' <;>
    simp only [Pi.neg_apply, inner_neg_left] at hw ⊢ <;> linarith

end FirstOrderConvexConcave

section SaddleGradientChar

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **First-order saddle-point characterization**: if `f : X → Y → ℝ` is convex in `x` with
partial gradient `gradX` and concave in `y` with partial gradient `gradY`, then `(xStar, yStar)`
is a saddle point of `f` if and only if both partial gradients vanish at `(xStar, yStar)` (i.e.,
`MonotoneEquation.saddleOperator gradX gradY (WithLp.toLp 2 (xStar, yStar)) = 0`). -/
theorem isSaddlePoint_iff_grad_eq_zero {f : X → Y → ℝ} {gradX : X → Y → X}
    {gradY : X → Y → Y}
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gradX x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gradY x y)) y)
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (xStar : X) (yStar : Y) :
    IsSaddlePoint f xStar yStar ↔ gradX xStar yStar = 0 ∧ gradY xStar yStar = 0 := by
  constructor
  · intro hsp
    have hmin : IsMinOn (fun x ↦ f x yStar) Set.univ xStar :=
      fun x _ ↦ (hsp x yStar).2
    have hmax : IsMaxOn (fun y ↦ f xStar y) Set.univ yStar :=
      fun y _ ↦ (hsp xStar y).1
    refine ⟨?_, (Optimization.isMaxOn_univ_iff_grad_eq_zero_of_concaveOn
      (hconc xStar) (hdy xStar yStar)).1 hmax⟩
    have hconc_neg : ConcaveOn ℝ Set.univ (fun x ↦ -f x yStar) :=
      (hconv yStar).neg
    have hmax_neg : IsMaxOn (fun x ↦ -f x yStar) Set.univ xStar :=
      fun x hx ↦ neg_le_neg (hmin hx)
    have hd_neg : HasFDerivAt (fun x ↦ -f x yStar) (innerSL ℝ (-gradX xStar yStar)) xStar := by
      rw [show -(gradX xStar yStar) = (-1 : ℝ) • gradX xStar yStar by simp, map_smul, neg_one_smul]
      exact (hdx xStar yStar).neg
    have h0 := (Optimization.isMaxOn_univ_iff_grad_eq_zero_of_concaveOn hconc_neg hd_neg).1 hmax_neg
    exact neg_eq_zero.1 h0
  · rintro ⟨hx0, hy0⟩ x y
    have hsc_x : StrongConvexOn Set.univ 0 (fun x' ↦ f x' yStar) :=
      strongConvexOn_zero.2 (hconv yStar)
    have hsc_y : StrongConcaveOn Set.univ 0 (fun y' ↦ f xStar y') :=
      strongConcaveOn_zero.2 (hconc xStar)
    have hy_le : f xStar y ≤ f xStar yStar := by
      have h := Optimization.le_add_inner_sub_half_of_strongConcaveOn hsc_y
        (Set.mem_univ yStar) (Set.mem_univ y) (hdy xStar yStar)
      simp only [hy0, inner_zero_left, zero_div, zero_mul, add_zero, sub_zero] at h
      exact h
    have hx_le : f xStar yStar ≤ f x yStar := by
      have h := hsc_x.add_add_le_of_hasFDerivWithinAt
        (Set.mem_univ xStar) (Set.mem_univ x) (hdx xStar yStar).hasFDerivWithinAt
      simp only [innerSL_apply_apply, hx0, inner_zero_left, zero_div, zero_mul, add_zero] at h
      exact h
    exact ⟨hy_le, hx_le⟩

end SaddleGradientChar

section Assumptions

/-- **Assumption 1 (`ass: Str`)**: `f : X → Y → ℝ` has partial gradients `gradX`, `gradY`
everywhere, is `μ`-strongly convex in `x` on `Set.univ`, `μ`-strongly concave in `y` on
`Set.univ`, and has `L`-Lipschitz saddle operator `(x, y) ↦ (gradX x y, -gradY x y)` on
`WithLp 2 (X × Y)`. -/
structure IsStronglyConvexConcaveSmooth {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : X → Y → ℝ) (gradX : X → Y → X) (gradY : X → Y → Y) (μ L : ℝ) : Prop where
  /-- `gradX x y` is the Fréchet gradient of `x' ↦ f x' y` at `x`. -/
  hasFDeriv_left : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gradX x y)) x
  /-- `gradY x y` is the Fréchet gradient of `y' ↦ f x y'` at `y`. -/
  hasFDeriv_right : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gradY x y)) y
  /-- `x ↦ f x y` is `μ`-strongly convex for every `y`. -/
  strongConvex_left : ∀ y, StrongConvexOn Set.univ μ (fun x ↦ f x y)
  /-- `y ↦ f x y` is `μ`-strongly concave for every `x`. -/
  strongConcave_right : ∀ x, StrongConcaveOn Set.univ μ (fun y ↦ f x y)
  /-- `(gradX, -gradY)` is `L`-Lipschitz on `WithLp 2 (X × Y)`. -/
  lipschitz_saddleOp : IsLipschitzOp L (MonotoneEquation.saddleOperator gradX gradY)

/-- Condition number `κ = L / μ` in the strongly convex–strongly concave case. -/
noncomputable def scscCondNum (μ L : ℝ) : ℝ := L / μ

/-- Definitional unfolding of `scscCondNum`. -/
theorem scscCondNum_def (μ L : ℝ) : scscCondNum μ L = L / μ := by unfold scscCondNum; rfl

/-- Evaluation of `scscCondNum`. -/
@[simp]
theorem scscCondNum_apply (μ L : ℝ) : scscCondNum μ L = L / μ := by unfold scscCondNum; rfl

/-- **Bilinear objective** (Assumption 2): `f(x, y) = ⟪x, A.toEuclideanLin y⟫_ℝ` for
`A : Matrix (Fin n) (Fin m) ℝ`. (Note: the paper writes `A ∈ ℝ^{m × n}` for `x^T A y` with
`x ∈ ℝ^n, y ∈ ℝ^m`, which requires `n × m`.) -/
noncomputable def bilinObj {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪x, A.toEuclideanLin y⟫_ℝ

/-- Definitional unfolding of `bilinObj`. -/
theorem bilinObj_def {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    bilinObj A x y = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  unfold bilinObj; rfl

/-- Evaluation of `bilinObj`. -/
@[simp]
theorem bilinObj_apply {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    bilinObj A x y = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  unfold bilinObj; rfl

/-- **Assumption 2 (`ass: Bilinear`)**: `A : Matrix (Fin n) (Fin m) ℝ` satisfies `0 < m`, `m ≤ n`,
and full column rank `A.rank = m`. -/
structure IsFullRankBilinear {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Prop where
  /-- Positive dual dimension so singular values and `κ` are well-defined. -/
  m_pos : 0 < m
  /-- Dimension order `m ≤ n`. -/
  m_le_n : m ≤ n
  /-- Full column rank `rank A = m`. -/
  full_rank : A.rank = m

/-- Condition number `κ = σ_max(A)^2 / σ_min(A)^2`. -/
noncomputable def bilinCondNum (sigmaMin sigmaMax : ℝ) : ℝ := sigmaMax ^ 2 / sigmaMin ^ 2

/-- Definitional unfolding of `bilinCondNum`. -/
theorem bilinCondNum_def (sigmaMin sigmaMax : ℝ) :
    bilinCondNum sigmaMin sigmaMax = sigmaMax ^ 2 / sigmaMin ^ 2 := by
  unfold bilinCondNum; rfl

/-- Evaluation of `bilinCondNum`. -/
@[simp]
theorem bilinCondNum_apply (sigmaMin sigmaMax : ℝ) :
    bilinCondNum sigmaMin sigmaMax = sigmaMax ^ 2 / sigmaMin ^ 2 := by
  unfold bilinCondNum; rfl

end Assumptions

section Algorithms

section ModuleOps

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- **GDA update** (`eq: GD`): `(x - η gradX x y, y + η gradY x y)`. -/
def gdaStep (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ) (p : X × Y) : X × Y :=
  (p.1 - η • gradX p.1 p.2, p.2 + η • gradY p.1 p.2)

/-- Evaluation of `gdaStep` on a pair `(x, y)`. -/
@[simp]
theorem gdaStep_apply (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ) (x : X) (y : Y) :
    gdaStep gradX gradY η (x, y) = (x - η • gradX x y, y + η • gradY x y) := by
  unfold gdaStep; rfl

/-- GDA iteration sequence. -/
def gdaIter (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ)
    (x₀ : X) (y₀ : Y) : ℕ → X × Y
  | 0 => (x₀, y₀)
  | k + 1 => gdaStep gradX gradY η (gdaIter gradX gradY η x₀ y₀ k)

/-- Zero-th iterate of `gdaIter`. -/
@[simp]
theorem gdaIter_zero (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ) (x₀ : X) (y₀ : Y) :
    gdaIter gradX gradY η x₀ y₀ 0 = (x₀, y₀) := by
  simp [gdaIter]

/-- Step recurrence of `gdaIter`. -/
@[simp]
theorem gdaIter_succ (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ)
    (x₀ : X) (y₀ : Y) (k : ℕ) :
    gdaIter gradX gradY η x₀ y₀ (k + 1) =
      gdaStep gradX gradY η (gdaIter gradX gradY η x₀ y₀ k) := by
  simp [gdaIter]

/-- **DGDA update** (`eq: Dissipative`) on `(x, xhat, y, yhat) : X × X × Y × Y`. -/
def dgdaStep (gradX : X → Y → X) (gradY : X → Y → Y) (η ρ : ℝ)
    (s : X × X × Y × Y) : X × X × Y × Y :=
  ( s.1 - η • gradX s.1 s.2.2.1 - ρ • (s.1 - s.2.1)
  , s.2.1 - ρ • (s.2.1 - s.1)
  , s.2.2.1 + η • gradY s.1 s.2.2.1 - ρ • (s.2.2.1 - s.2.2.2)
  , s.2.2.2 - ρ • (s.2.2.2 - s.2.2.1) )

/-- Definitional unfolding of `dgdaStep`. -/
theorem dgdaStep_def (gradX : X → Y → X) (gradY : X → Y → Y) (η ρ : ℝ)
    (x xhat : X) (y yhat : Y) :
    dgdaStep gradX gradY η ρ (x, xhat, y, yhat) =
      ( x - η • gradX x y - ρ • (x - xhat)
      , xhat - ρ • (xhat - x)
      , y + η • gradY x y - ρ • (y - yhat)
      , yhat - ρ • (yhat - y) ) := by
  unfold dgdaStep; rfl

/-- Evaluation of `dgdaStep` on `(x, xhat, y, yhat)`. -/
@[simp]
theorem dgdaStep_apply (gradX : X → Y → X) (gradY : X → Y → Y) (η ρ : ℝ)
    (x xhat : X) (y yhat : Y) :
    dgdaStep gradX gradY η ρ (x, xhat, y, yhat) =
      ( x - η • gradX x y - ρ • (x - xhat)
      , xhat - ρ • (xhat - x)
      , y + η • gradY x y - ρ • (y - yhat)
      , yhat - ρ • (yhat - y) ) := by
  unfold dgdaStep; rfl

/-- DGDA iteration sequence from initial state `(x₀, xhat₀, y₀, yhat₀)`. -/
def dgdaIter (gradX : X → Y → X) (gradY : X → Y → Y) (η ρ : ℝ)
    (x₀ xhat₀ : X) (y₀ yhat₀ : Y) : ℕ → X × X × Y × Y
  | 0 => (x₀, xhat₀, y₀, yhat₀)
  | k + 1 => dgdaStep gradX gradY η ρ (dgdaIter gradX gradY η ρ x₀ xhat₀ y₀ yhat₀ k)

/-- Zero-th iterate of `dgdaIter`. -/
@[simp]
theorem dgdaIter_zero (gradX : X → Y → X) (gradY : X → Y → Y) (η ρ : ℝ)
    (x₀ xhat₀ : X) (y₀ yhat₀ : Y) :
    dgdaIter gradX gradY η ρ x₀ xhat₀ y₀ yhat₀ 0 = (x₀, xhat₀, y₀, yhat₀) := by
  simp [dgdaIter]

/-- Step recurrence of `dgdaIter`. -/
@[simp]
theorem dgdaIter_succ (gradX : X → Y → X) (gradY : X → Y → Y) (η ρ : ℝ)
    (x₀ xhat₀ : X) (y₀ yhat₀ : Y) (k : ℕ) :
    dgdaIter gradX gradY η ρ x₀ xhat₀ y₀ yhat₀ (k + 1) =
      dgdaStep gradX gradY η ρ (dgdaIter gradX gradY η ρ x₀ xhat₀ y₀ yhat₀ k) := by
  simp [dgdaIter]

/-- **Extra-Gradient (EG) update** (`eq: EG`). -/
def egStep (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ) (p : X × Y) : X × Y :=
  let xMid := p.1 - η • gradX p.1 p.2
  let yMid := p.2 + η • gradY p.1 p.2
  (p.1 - η • gradX xMid yMid, p.2 + η • gradY xMid yMid)

/-- Evaluation of `egStep` on `(x, y)`. -/
@[simp]
theorem egStep_apply (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ) (x : X) (y : Y) :
    egStep gradX gradY η (x, y) =
      (x - η • gradX (x - η • gradX x y) (y + η • gradY x y),
       y + η • gradY (x - η • gradX x y) (y + η • gradY x y)) := by
  unfold egStep; rfl

/-- Extra-Gradient iteration sequence. -/
def egIter (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ) (x₀ : X) (y₀ : Y) : ℕ → X × Y
  | 0 => (x₀, y₀)
  | k + 1 => egStep gradX gradY η (egIter gradX gradY η x₀ y₀ k)

/-- Zero-th iterate of `egIter`. -/
@[simp]
theorem egIter_zero (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ) (x₀ : X) (y₀ : Y) :
    egIter gradX gradY η x₀ y₀ 0 = (x₀, y₀) := by
  simp [egIter]

/-- Step recurrence of `egIter`. -/
@[simp]
theorem egIter_succ (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ)
    (x₀ : X) (y₀ : Y) (k : ℕ) :
    egIter gradX gradY η x₀ y₀ (k + 1) =
      egStep gradX gradY η (egIter gradX gradY η x₀ y₀ k) := by
  simp [egIter]

/-- **Optimistic GDA (OGDA) update** (`eq: OGDA`) taking current `(x_k, y_k)` and previous
`(x_{k-1}, y_{k-1})`. -/
def ogdaStep (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ)
    (curr prev : X × Y) : X × Y :=
  ( curr.1 - (2 * η) • gradX curr.1 curr.2 + η • gradX prev.1 prev.2
  , curr.2 + (2 * η) • gradY curr.1 curr.2 - η • gradY prev.1 prev.2 )

/-- Evaluation of `ogdaStep` on pairs `(x, y)` and `(xPrev, yPrev)`. -/
@[simp]
theorem ogdaStep_apply (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ)
    (x xPrev : X) (y yPrev : Y) :
    ogdaStep gradX gradY η (x, y) (xPrev, yPrev) =
      (x - (2 * η) • gradX x y + η • gradX xPrev yPrev,
       y + (2 * η) • gradY x y - η • gradY xPrev yPrev) := by
  unfold ogdaStep; rfl

/-- **Proximal Point Method (PPM) step relation** (`eq: PPM`). -/
def IsProximalPointStep (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ)
    (curr next : X × Y) : Prop :=
  next.1 = curr.1 - η • gradX next.1 next.2 ∧
    next.2 = curr.2 + η • gradY next.1 next.2

/-- Definitional unfolding of `IsProximalPointStep`. -/
theorem isProximalPointStep_def (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ)
    (curr next : X × Y) :
    IsProximalPointStep gradX gradY η curr next ↔
      next.1 = curr.1 - η • gradX next.1 next.2 ∧
        next.2 = curr.2 + η • gradY next.1 next.2 :=
  Iff.rfl

/-- Logical equivalence unfolding `IsProximalPointStep` on pairs. -/
@[simp]
theorem isProximalPointStep_iff (gradX : X → Y → X) (gradY : X → Y → Y) (η : ℝ)
    (x xNext : X) (y yNext : Y) :
    IsProximalPointStep gradX gradY η (x, y) (xNext, yNext) ↔
      xNext = x - η • gradX xNext yNext ∧
        yNext = y + η • gradY xNext yNext :=
  Iff.rfl

/-- **Smoothed-GDA update** (`eq: SGDA`) with surrogate `K(x, z; y) = f(x, y) + (p/2)‖x - z‖²`. -/
def smoothedGdaStep (gradX : X → Y → X) (gradY : X → Y → Y) (c α β p : ℝ)
    (s : X × Y × X) : X × Y × X :=
  let xNext := s.1 - c • (gradX s.1 s.2.1 + p • (s.1 - s.2.2))
  let yNext := s.2.1 + α • gradY xNext s.2.1
  let zNext := s.2.2 + β • (xNext - s.2.2)
  (xNext, yNext, zNext)

/-- Evaluation of `smoothedGdaStep` on `(x, y, z)`. -/
@[simp]
theorem smoothedGdaStep_apply (gradX : X → Y → X) (gradY : X → Y → Y) (c α β p : ℝ)
    (x : X) (y : Y) (z : X) :
    smoothedGdaStep gradX gradY c α β p (x, y, z) =
      let xNext := x - c • (gradX x y + p • (x - z))
      (xNext, y + α • gradY xNext y, z + β • (xNext - z)) := by
  unfold smoothedGdaStep; rfl

end ModuleOps

section LyapunovEnergy

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- **Quadratic Lyapunov energy** (`Sec: Convergence`):
`V_k = ‖x_k - x*‖² + ‖y_k - y*‖² + ‖xhat_k - xhat*‖² + ‖yhat_k - yhat*‖²`. -/
def dgdaLyapunov (s : X × X × Y × Y) (xStar : X) (yStar : Y) : ℝ :=
  ‖s.1 - xStar‖ ^ 2 + ‖s.2.2.1 - yStar‖ ^ 2 + ‖s.2.1 - xStar‖ ^ 2 + ‖s.2.2.2 - yStar‖ ^ 2

/-- Definitional unfolding of `dgdaLyapunov`. -/
theorem dgdaLyapunov_def (x xhat xStar : X) (y yhat yStar : Y) :
    dgdaLyapunov (x, xhat, y, yhat) xStar yStar =
      ‖x - xStar‖ ^ 2 + ‖y - yStar‖ ^ 2 + ‖xhat - xStar‖ ^ 2 + ‖yhat - yStar‖ ^ 2 := by
  unfold dgdaLyapunov; rfl

/-- Evaluation of `dgdaLyapunov` on a 4-tuple `(x, xhat, y, yhat)`. -/
@[simp]
theorem dgdaLyapunov_apply (x xhat xStar : X) (y yhat yStar : Y) :
    dgdaLyapunov (x, xhat, y, yhat) xStar yStar =
      ‖x - xStar‖ ^ 2 + ‖y - yStar‖ ^ 2 + ‖xhat - xStar‖ ^ 2 + ‖yhat - yStar‖ ^ 2 := by
  unfold dgdaLyapunov; rfl

/-- Equivalence between `dgdaLyapunov` and squared `WithLp 2` product norm distance. -/
theorem dgdaLyapunov_eq_withLp (x xhat xStar : X) (y yhat yStar : Y) :
    dgdaLyapunov (x, xhat, y, yhat) xStar yStar =
      ‖WithLp.toLp 2 (x, y) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 +
        ‖WithLp.toLp 2 (xhat, yhat) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 := by
  have h1 : ‖WithLp.toLp 2 (x, y) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 =
      ‖x - xStar‖ ^ 2 + ‖y - yStar‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have h2 : ‖WithLp.toLp 2 (xhat, yhat) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 =
      ‖xhat - xStar‖ ^ 2 + ‖yhat - yStar‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  rw [dgdaLyapunov, h1, h2]
  ring

/-- Nonnegativity of `dgdaLyapunov`. -/
theorem dgdaLyapunov_nonneg (s : X × X × Y × Y) (xStar : X) (yStar : Y) :
    0 ≤ dgdaLyapunov s xStar yStar := by
  unfold dgdaLyapunov
  positivity

end LyapunovEnergy

end Algorithms

section Motivating2DBilinear

/-- 2D motivating bilinear objective `f(x, y) = x * y` (`eq: Bilinear Simple`). -/
def simpleBilin (x y : ℝ) : ℝ := x * y

/-- Definitional unfolding of `simpleBilin`. -/
theorem simpleBilin_def (x y : ℝ) : simpleBilin x y = x * y := by unfold simpleBilin; rfl

/-- Evaluation of `simpleBilin`. -/
@[simp]
theorem simpleBilin_apply (x y : ℝ) : simpleBilin x y = x * y := by unfold simpleBilin; rfl

/-- Skew matrix `M = [[0, 1], [-1, 0]]` in `eq: controlled simple GDA`. -/
def simpleBilinMatrix (z : ℝ × ℝ) : ℝ × ℝ := (z.2, -z.1)

/-- Definitional unfolding of `simpleBilinMatrix`. -/
theorem simpleBilinMatrix_def (z : ℝ × ℝ) : simpleBilinMatrix z = (z.2, -z.1) := by
  unfold simpleBilinMatrix; rfl

/-- Evaluation of `simpleBilinMatrix` on `(x, y)`. -/
@[simp]
theorem simpleBilinMatrix_apply (x y : ℝ) : simpleBilinMatrix (x, y) = (y, -x) := by
  unfold simpleBilinMatrix; rfl

/-- Controlled GDA update `z_{k+1} = (I - η M) z_k + u_k` (`eq: controlled simple GDA`). -/
def controlledSimpleGdaStep (η : ℝ) (z u : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 - η * z.2 + u.1, z.2 + η * z.1 + u.2)

/-- Definitional unfolding of `controlledSimpleGdaStep`. -/
theorem controlledSimpleGdaStep_def (η : ℝ) (z u : ℝ × ℝ) :
    controlledSimpleGdaStep η z u = (z.1 - η * z.2 + u.1, z.2 + η * z.1 + u.2) := by
  unfold controlledSimpleGdaStep; rfl

/-- Evaluation of `controlledSimpleGdaStep` on pairs `(x, y)` and `(u₁, u₂)`. -/
@[simp]
theorem controlledSimpleGdaStep_apply (η x y u₁ u₂ : ℝ) :
    controlledSimpleGdaStep η (x, y) (u₁, u₂) = (x - η * y + u₁, y + η * x + u₂) := by
  unfold controlledSimpleGdaStep; rfl

/-- Energy `V(z) = z₁² + z₂²`. -/
def simpleEnergy (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2

/-- Definitional unfolding of `simpleEnergy`. -/
theorem simpleEnergy_def (z : ℝ × ℝ) : simpleEnergy z = z.1 ^ 2 + z.2 ^ 2 := by
  unfold simpleEnergy; rfl

/-- Evaluation of `simpleEnergy` on `(x, y)`. -/
@[simp]
theorem simpleEnergy_apply (x y : ℝ) : simpleEnergy (x, y) = x ^ 2 + y ^ 2 := by
  unfold simpleEnergy; rfl

/-- **Repaired `eq:V-controlled`**: for `z_{k+1} = (I - η M) z_k + u_k`, the energy satisfies
`V(z_{k+1}) = (1 + η^2) V(z_k) + 2 ⟨u_k, z_k⟩ - 2 η ⟨u_k, M z_k⟩ + ‖u_k‖^2`. -/
theorem controlledSimpleGda_energy (η : ℝ) (z u : ℝ × ℝ) :
    simpleEnergy (controlledSimpleGdaStep η z u) =
      (1 + η ^ 2) * simpleEnergy z + 2 * (u.1 * z.1 + u.2 * z.2) -
        2 * η * (u.1 * (simpleBilinMatrix z).1 + u.2 * (simpleBilinMatrix z).2) +
        simpleEnergy u := by
  simp only [simpleEnergy, controlledSimpleGdaStep, simpleBilinMatrix]
  ring

/-- For uncontrolled GDA (`u = 0`), energy grows strictly by factor `1 + η^2` per step. -/
theorem gda_simpleBilin_energy_growth (η : ℝ) (z : ℝ × ℝ) :
    simpleEnergy (controlledSimpleGdaStep η z (0, 0)) = (1 + η ^ 2) * simpleEnergy z := by
  simp only [simpleEnergy, controlledSimpleGdaStep, add_zero]
  ring

/-- **Dissipation filter energy (`eq:V hat z`)**: for `zhat_{k+1} = (1 - ρ) zhat_k + ρ uhat_k`,
`V(zhat_{k+1}) = (1 - ρ)^2 V(zhat_k) + 2 ρ (1 - ρ) ⟨zhat_k, uhat_k⟩ + ρ^2 ‖uhat_k‖^2`. -/
theorem dissipationFilter_energy (ρ : ℝ) (zhat uhat : ℝ × ℝ) :
    simpleEnergy ((1 - ρ) * zhat.1 + ρ * uhat.1, (1 - ρ) * zhat.2 + ρ * uhat.2) =
      (1 - ρ) ^ 2 * simpleEnergy zhat + 2 * ρ * (1 - ρ) * (zhat.1 * uhat.1 + zhat.2 * uhat.2) +
        ρ ^ 2 * simpleEnergy uhat := by
  simp only [simpleEnergy]
  ring

/-- When `uhat = 0` and `|1 - ρ| < 1`, the dissipation filter strictly contracts energy. -/
theorem dissipationFilter_energy_contract {ρ : ℝ} (hρ : |1 - ρ| < 1) (zhat : ℝ × ℝ) :
    simpleEnergy ((1 - ρ) * zhat.1 + ρ * 0, (1 - ρ) * zhat.2 + ρ * 0) =
        (1 - ρ) ^ 2 * simpleEnergy zhat ∧
      (1 - ρ) ^ 2 < 1 := by
  refine ⟨?_, ?_⟩
  · simpa [simpleEnergy] using dissipationFilter_energy ρ zhat (0, 0)
  · rw [← sq_abs]
    have hsq : |1 - ρ| ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hρ (abs_nonneg _) (by decide : 2 ≠ 0)
    simpa using hsq

/-- Choosing `u = -ρ (z - zhat)` and `uhat = z` (`eq:u selection`) recovers 2D DGDA on `xy`. -/
theorem controlledSimpleGda_eq_dgda (η ρ : ℝ) (z zhat : ℝ × ℝ) :
    let u : ℝ × ℝ := (-ρ * (z.1 - zhat.1), -ρ * (z.2 - zhat.2))
    let zNext := controlledSimpleGdaStep η z u
    let zhatNext : ℝ × ℝ := ((1 - ρ) * zhat.1 + ρ * z.1, (1 - ρ) * zhat.2 + ρ * z.2)
    let res := dgdaStep (fun (_ : ℝ) y ↦ y) (fun x (_ : ℝ) ↦ x) η ρ (z.1, zhat.1, z.2, zhat.2)
    zNext.1 = res.1 ∧ zhatNext.1 = res.2.1 ∧ zNext.2 = res.2.2.1 ∧ zhatNext.2 = res.2.2.2 := by
  simp only [controlledSimpleGdaStep, dgdaStep, smul_eq_mul]
  refine ⟨by ring, by ring, by ring, by ring⟩

end Motivating2DBilinear

section EquilibriumAndAugmentedSaddle

section EquilibriumFixed

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- **Equilibrium fixed-point characterization** (Section 3.2): when `ρ ≠ 0` and `η ≠ 0`,
`(x, xhat, y, yhat)` is a fixed point of `dgdaStep gradX gradY η ρ` if and only if
`xhat = x`, `yhat = y`, `gradX x y = 0`, and `gradY x y = 0`. -/
theorem dgdaStep_fixed_iff {gradX : X → Y → X} {gradY : X → Y → Y}
    {η ρ : ℝ} (hη : η ≠ 0) (hρ : ρ ≠ 0) (x xhat : X) (y yhat : Y) :
    dgdaStep gradX gradY η ρ (x, xhat, y, yhat) = (x, xhat, y, yhat) ↔
      xhat = x ∧ yhat = y ∧ gradX x y = 0 ∧ gradY x y = 0 := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun s ↦ s.2.1) h
    have h3 := congrArg (fun s ↦ s.2.2.1) h
    have h4 := congrArg (fun s ↦ s.2.2.2) h
    simp only [dgdaStep] at h1 h2 h3 h4
    have hxhat : xhat = x := by
      have hs : ρ • (xhat - x) = 0 := by
        have h' : xhat - ρ • (xhat - x) - xhat = 0 := by rw [h2, sub_self]
        simpa [sub_sub_cancel_left] using h'
      rcases smul_eq_zero.1 hs with h0 | h0
      · exact absurd h0 hρ
      · exact sub_eq_zero.1 h0
    have hyhat : yhat = y := by
      have hs : ρ • (yhat - y) = 0 := by
        have h' : yhat - ρ • (yhat - y) - yhat = 0 := by rw [h4, sub_self]
        simpa [sub_sub_cancel_left] using h'
      rcases smul_eq_zero.1 hs with h0 | h0
      · exact absurd h0 hρ
      · exact sub_eq_zero.1 h0
    have hgx : gradX x y = 0 := by
      rw [hxhat, sub_self, smul_zero, sub_zero] at h1
      have hs : η • gradX x y = 0 := by
        have h' : x - η • gradX x y - x = 0 := by rw [h1, sub_self]
        simpa [sub_sub_cancel_left] using h'
      exact (smul_eq_zero.1 hs).resolve_left hη
    have hgy : gradY x y = 0 := by
      rw [hyhat, sub_self, smul_zero, sub_zero] at h3
      have hs : η • gradY x y = 0 := by
        have h' : y + η • gradY x y - y = 0 := by rw [h3, sub_self]
        simpa [add_sub_cancel_left] using h'
      exact (smul_eq_zero.1 hs).resolve_left hη
    exact ⟨hxhat, hyhat, hgx, hgy⟩
  · rintro ⟨rfl, rfl, hgx, hgy⟩
    simp [dgdaStep, hgx, hgy]

end EquilibriumFixed

section AugmentedSaddleSection

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- **Augmented saddle surrogate** (`eq:augmented saddle flow`):
`f_aug(x, xhat, y, yhat) = f(x, y) + (ρ / 2) * ‖x - xhat‖² - (ρ / 2) * ‖y - yhat‖²`. -/
noncomputable def augmentedSaddle (f : X → Y → ℝ) (ρ : ℝ) (p : X × X) (q : Y × Y) : ℝ :=
  f p.1 q.1 + (ρ / 2) * ‖p.1 - p.2‖ ^ 2 - (ρ / 2) * ‖q.1 - q.2‖ ^ 2

/-- Definitional unfolding of `augmentedSaddle`. -/
theorem augmentedSaddle_def (f : X → Y → ℝ) (ρ : ℝ) (x xhat : X) (y yhat : Y) :
    augmentedSaddle f ρ (x, xhat) (y, yhat) =
      f x y + (ρ / 2) * ‖x - xhat‖ ^ 2 - (ρ / 2) * ‖y - yhat‖ ^ 2 := by
  unfold augmentedSaddle; rfl

/-- On the diagonal `x = xhat` and `y = yhat`, `augmentedSaddle` equals `f`. -/
theorem augmentedSaddle_diag_eq (f : X → Y → ℝ) (ρ : ℝ) (x : X) (y : Y) :
    augmentedSaddle f ρ (x, x) (y, y) = f x y := by
  simp [augmentedSaddle]

/-- **Lemma 1 (`Saddle Point Invariance`)**: for `ρ > 0`, `(xStar, yStar)` is a saddle point of
`f` and `(xhatStar, yhatStar) = (xStar, yStar)` if and only if `((xStar, xhatStar), (yStar,
yhatStar))` is a saddle point of `augmentedSaddle f ρ`. -/
theorem isSaddlePoint_augmentedSaddle_iff (f : X → Y → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (xStar xhatStar : X) (yStar yhatStar : Y) :
    (IsSaddlePoint f xStar yStar ∧ xhatStar = xStar ∧ yhatStar = yStar) ↔
      IsSaddlePoint (augmentedSaddle f ρ) (xStar, xhatStar) (yStar, yhatStar) := by
  constructor
  · rintro ⟨hsp, rfl, rfl⟩ ⟨x, xhat⟩ ⟨y, yhat⟩
    have hxy := hsp x y
    simp only [augmentedSaddle, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, sub_zero]
    have hxnn : 0 ≤ (ρ / 2) * ‖x - xhat‖ ^ 2 := by positivity
    have hynn : 0 ≤ (ρ / 2) * ‖y - yhat‖ ^ 2 := by positivity
    exact ⟨by linarith [hxy.1], by linarith [hxy.2]⟩
  · intro haug
    have hxhat : xhatStar = xStar := by
      have h := (haug (xStar, xStar) (yStar, yhatStar)).2
      simp only [augmentedSaddle, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero] at h
      have hle : (ρ / 2) * ‖xStar - xhatStar‖ ^ 2 ≤ 0 := by linarith
      have hsq : ‖xStar - xhatStar‖ ^ 2 ≤ 0 := by nlinarith [hle, hρ]
      have h0 : ‖xStar - xhatStar‖ = 0 := by nlinarith [norm_nonneg (xStar - xhatStar)]
      exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
    have hyhat : yhatStar = yStar := by
      have h := (haug (xStar, xhatStar) (yStar, yStar)).1
      simp only [augmentedSaddle, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, sub_zero] at h
      have hle : (ρ / 2) * ‖yStar - yhatStar‖ ^ 2 ≤ 0 := by linarith
      have hsq : ‖yStar - yhatStar‖ ^ 2 ≤ 0 := by nlinarith [hle, hρ]
      have h0 : ‖yStar - yhatStar‖ = 0 := by nlinarith [norm_nonneg (yStar - yhatStar)]
      exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
    refine ⟨fun x y ↦ ?_, hxhat, hyhat⟩
    have h := haug (x, x) (y, y)
    simp only [augmentedSaddle, hxhat, hyhat, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero] at h
    exact h

end AugmentedSaddleSection

section AugmentedSaddleGradients

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

omit [InnerProductSpace ℝ Y] in
/-- Partial Fréchet gradient of `augmentedSaddle f c` on `WithLp 2 (X × X)` with respect to
`(x, xhat)`. -/
theorem hasFDerivAt_augmentedSaddle_left {f : X → Y → ℝ} {gradX : X → Y → X}
    (hfx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gradX x y)) x)
    (c : ℝ) (p : WithLp 2 (X × X)) (q : WithLp 2 (Y × Y)) :
    HasFDerivAt (fun p' : WithLp 2 (X × X) ↦ augmentedSaddle f c p'.ofLp q.ofLp)
      (innerSL ℝ (WithLp.toLp 2 (gradX p.fst q.fst + c • (p.fst - p.snd),
        c • (p.snd - p.fst)))) p := by
  let π₁ : WithLp 2 (X × X) →L[ℝ] X :=
    (ContinuousLinearMap.fst ℝ X X).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X X : WithLp 2 (X × X) →L[ℝ] X × X)
  let π₂ : WithLp 2 (X × X) →L[ℝ] X :=
    (ContinuousLinearMap.snd ℝ X X).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X X : WithLp 2 (X × X) →L[ℝ] X × X)
  have hf1 : HasFDerivAt (fun p' : WithLp 2 (X × X) ↦ f p'.fst q.fst)
      ((innerSL ℝ (gradX p.fst q.fst)).comp π₁) p :=
    (hfx p.fst q.fst).comp p π₁.hasFDerivAt
  have hsub : HasFDerivAt (fun p' : WithLp 2 (X × X) ↦ p'.fst - p'.snd) (π₁ - π₂) p :=
    π₁.hasFDerivAt.sub π₂.hasFDerivAt
  have hreg := hsub.norm_sq.const_mul (c / 2)
  have hconst : HasFDerivAt (fun _ : WithLp 2 (X × X) ↦ (c / 2) * ‖q.fst - q.snd‖ ^ 2)
      (0 : WithLp 2 (X × X) →L[ℝ] ℝ) p := hasFDerivAt_const _ _
  have htot := (hf1.add hreg).sub hconst
  refine htot.congr_fderiv ?_
  ext ⟨u₁, u₂⟩
  simp only [map_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, sub_zero,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_apply, ContinuousLinearMap.coe_fst', coe_innerSL_apply,
    smul_apply, sub_apply, ContinuousLinearMap.coe_snd', nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, WithLp.prod_inner_apply, inner_add_left, real_inner_smul_left, inner_sub_left,
    π₁, π₂]
  ring

omit [InnerProductSpace ℝ X] in
/-- Partial Fréchet gradient of `augmentedSaddle f c` on `WithLp 2 (Y × Y)` with respect to
`(y, yhat)`. -/
theorem hasFDerivAt_augmentedSaddle_right {f : X → Y → ℝ} {gradY : X → Y → Y}
    (hfy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gradY x y)) y)
    (c : ℝ) (p : WithLp 2 (X × X)) (q : WithLp 2 (Y × Y)) :
    HasFDerivAt (fun q' : WithLp 2 (Y × Y) ↦ augmentedSaddle f c p.ofLp q'.ofLp)
      (innerSL ℝ (WithLp.toLp 2 (gradY p.fst q.fst - c • (q.fst - q.snd),
        -c • (q.snd - q.fst)))) q := by
  let π₁ : WithLp 2 (Y × Y) →L[ℝ] Y :=
    (ContinuousLinearMap.fst ℝ Y Y).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ Y Y : WithLp 2 (Y × Y) →L[ℝ] Y × Y)
  let π₂ : WithLp 2 (Y × Y) →L[ℝ] Y :=
    (ContinuousLinearMap.snd ℝ Y Y).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ Y Y : WithLp 2 (Y × Y) →L[ℝ] Y × Y)
  have hf1 : HasFDerivAt (fun q' : WithLp 2 (Y × Y) ↦ f p.fst q'.fst)
      ((innerSL ℝ (gradY p.fst q.fst)).comp π₁) q :=
    (hfy p.fst q.fst).comp q π₁.hasFDerivAt
  have hconst : HasFDerivAt (fun _ : WithLp 2 (Y × Y) ↦ (c / 2) * ‖p.fst - p.snd‖ ^ 2)
      (0 : WithLp 2 (Y × Y) →L[ℝ] ℝ) q := hasFDerivAt_const _ _
  have hsub : HasFDerivAt (fun q' : WithLp 2 (Y × Y) ↦ q'.fst - q'.snd) (π₁ - π₂) q :=
    π₁.hasFDerivAt.sub π₂.hasFDerivAt
  have hreg := hsub.norm_sq.const_mul (c / 2)
  have htot := (hf1.add hconst).sub hreg
  refine htot.congr_fderiv ?_
  ext ⟨v₁, v₂⟩
  simp only [add_zero, map_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_apply, ContinuousLinearMap.coe_fst', coe_innerSL_apply,
    smul_apply, ContinuousLinearMap.coe_snd', nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    neg_smul, WithLp.prod_inner_apply, inner_sub_left, real_inner_smul_left, inner_neg_left,
    π₁, π₂]
  ring

/-- **Repaired GDA-on-augmented-surrogate equivalence (`eq:augmented saddle flow`)**:
for any differentiable `f : X → Y → ℝ` and `η ≠ 0`, `augmentedSaddle f (ρ / η)` has partial
Fréchet gradients `gradAugX` and `gradAugY` on `WithLp 2 (X × X)` and `WithLp 2 (Y × Y)` whose
vanilla GDA step `gdaStep gradAugX gradAugY η` recovers `dgdaStep gradX gradY η ρ` (repairing
the regularization weight `ρ` in Eq. (9) to `ρ / η`). -/
theorem dgdaStep_eq_gdaStep_augmentedSaddle {f : X → Y → ℝ}
    {gradX : X → Y → X} {gradY : X → Y → Y}
    (hfx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gradX x y)) x)
    (hfy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gradY x y)) y)
    {η ρ : ℝ} (hη : η ≠ 0) (x xhat : X) (y yhat : Y) :
    let gradAugX : WithLp 2 (X × X) → WithLp 2 (Y × Y) → WithLp 2 (X × X) :=
      fun p q ↦ WithLp.toLp 2 (gradX p.fst q.fst + (ρ / η) • (p.fst - p.snd),
        (ρ / η) • (p.snd - p.fst))
    let gradAugY : WithLp 2 (X × X) → WithLp 2 (Y × Y) → WithLp 2 (Y × Y) :=
      fun p q ↦ WithLp.toLp 2 (gradY p.fst q.fst - (ρ / η) • (q.fst - q.snd),
        -(ρ / η) • (q.snd - q.fst))
    (∀ p q, HasFDerivAt (fun p' : WithLp 2 (X × X) ↦ augmentedSaddle f (ρ / η) p'.ofLp q.ofLp)
      (innerSL ℝ (gradAugX p q)) p) ∧
    (∀ p q, HasFDerivAt (fun q' : WithLp 2 (Y × Y) ↦ augmentedSaddle f (ρ / η) p.ofLp q'.ofLp)
      (innerSL ℝ (gradAugY p q)) q) ∧
    (let res := gdaStep gradAugX gradAugY η (WithLp.toLp 2 (x, xhat), WithLp.toLp 2 (y, yhat))
     (res.1.fst, res.1.snd, res.2.fst, res.2.snd) =
       dgdaStep gradX gradY η ρ (x, xhat, y, yhat)) := by
  refine ⟨fun p q ↦ hasFDerivAt_augmentedSaddle_left hfx (ρ / η) p q,
    fun p q ↦ hasFDerivAt_augmentedSaddle_right hfy (ρ / η) p q, ?_⟩
  dsimp only
  have hmul : η * (ρ / η) = ρ := mul_div_cancel₀ ρ hη
  have hmul_x : ∀ v : X, η • ((ρ / η) • v) = ρ • v := fun v ↦ by rw [smul_smul, hmul]
  have hmul_y : ∀ v : Y, η • ((ρ / η) • v) = ρ • v := fun v ↦ by rw [smul_smul, hmul]
  have hmul_y' : ∀ v : Y, η • (-(ρ / η) • v) = (-ρ) • v := fun v ↦ by
    rw [smul_smul, mul_neg, hmul]
  simp only [gdaStep_apply, dgdaStep_apply, WithLp.sub_fst, WithLp.sub_snd, WithLp.add_fst,
    WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
    smul_add, smul_sub, hmul_x, hmul_y, hmul_y']
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> module

end AugmentedSaddleGradients

/-- **Lack of strong convexity of the augmented surrogate** (Section 3.3): for `f(x, y) = x * y`
on `ℝ`, `augmentedSaddle simpleBilin ρ (·, ·) (y, y)` is not `μ`-strongly convex on `WithLp 2 (ℝ
× ℝ)` for any `μ > 0`, because it is affine along the diagonal `(t, t)`. -/
theorem not_strongConvexOn_augmentedSaddle (ρ μ : ℝ) (hμ : 0 < μ) (y yhat : ℝ) :
    ¬ StrongConvexOn Set.univ μ
      (fun p : WithLp 2 (ℝ × ℝ) ↦ augmentedSaddle simpleBilin ρ (p.fst, p.snd) (y, yhat)) := by
  intro hsc
  set p₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 0)
  set p₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
  have hconv := hsc.2 (Set.mem_univ p₀) (Set.mem_univ p₁)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hnorm : ‖p₀ - p₁‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    norm_num [p₀, p₁]
  have hval : ∀ t : ℝ, augmentedSaddle simpleBilin ρ (t, t) (y, yhat) =
      t * y - (ρ / 2) * ‖y - yhat‖ ^ 2 := fun t ↦ by
    simp [augmentedSaddle, simpleBilin]
  have hp0 : augmentedSaddle simpleBilin ρ (p₀.fst, p₀.snd) (y, yhat) =
      -(ρ / 2) * ‖y - yhat‖ ^ 2 := by
    simpa [p₀] using hval 0
  have hp1 : augmentedSaddle simpleBilin ρ (p₁.fst, p₁.snd) (y, yhat) =
      y - (ρ / 2) * ‖y - yhat‖ ^ 2 := by
    simpa [p₁] using hval 1
  have hpmid : augmentedSaddle simpleBilin ρ
      (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁).fst, ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁).snd)
      (y, yhat) = (1 / 2 : ℝ) * y - (ρ / 2) * ‖y - yhat‖ ^ 2 := by
    have h1 : ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁).fst = 1 / 2 := by norm_num [p₀, p₁]
    have h2 : ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁).snd = 1 / 2 := by norm_num [p₀, p₁]
    rw [h1, h2]
    simpa using hval (1 / 2)
  simp only [smul_eq_mul, hp0, hp1, hpmid, hnorm] at hconv
  linarith

/-- **Lack of strong concavity of the augmented surrogate** (Section 3.3): for `f(x, y) = x * y`
on `ℝ`, `augmentedSaddle simpleBilin ρ (x, xhat) (·, ·)` is not `μ`-strongly concave on
`WithLp 2 (ℝ × ℝ)` for any `μ > 0`, because it is affine along the diagonal `(t, t)`. -/
theorem not_strongConcaveOn_augmentedSaddle (ρ μ : ℝ) (hμ : 0 < μ) (x xhat : ℝ) :
    ¬ StrongConcaveOn Set.univ μ
      (fun q : WithLp 2 (ℝ × ℝ) ↦ augmentedSaddle simpleBilin ρ (x, xhat) (q.fst, q.snd)) := by
  intro hsc
  set q₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 0)
  set q₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
  have hconc := hsc.2 (Set.mem_univ q₀) (Set.mem_univ q₁)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hnorm : ‖q₀ - q₁‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    norm_num [q₀, q₁]
  have hval : ∀ t : ℝ, augmentedSaddle simpleBilin ρ (x, xhat) (t, t) =
      x * t + (ρ / 2) * ‖x - xhat‖ ^ 2 := fun t ↦ by
    simp [augmentedSaddle, simpleBilin]
  have hq0 : augmentedSaddle simpleBilin ρ (x, xhat) (q₀.fst, q₀.snd) =
      (ρ / 2) * ‖x - xhat‖ ^ 2 := by
    simpa [q₀] using hval 0
  have hq1 : augmentedSaddle simpleBilin ρ (x, xhat) (q₁.fst, q₁.snd) =
      x + (ρ / 2) * ‖x - xhat‖ ^ 2 := by
    simpa [q₁] using hval 1
  have hqmid : augmentedSaddle simpleBilin ρ (x, xhat)
      (((1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁).fst, ((1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁).snd) =
      x * (1 / 2 : ℝ) + (ρ / 2) * ‖x - xhat‖ ^ 2 := by
    have h1 : ((1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁).fst = 1 / 2 := by norm_num [q₀, q₁]
    have h2 : ((1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁).snd = 1 / 2 := by norm_num [q₀, q₁]
    rw [h1, h2]
    simpa using hval (1 / 2)
  simp only [smul_eq_mul, hq0, hq1, hqmid, hnorm] at hconc
  linarith

end EquilibriumAndAugmentedSaddle

end Papers.arxiv_2403_09090
