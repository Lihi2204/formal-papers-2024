/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang Liu, "The Distance Between the
   Perturbation of a Convex Function and its $\Gamma$-regularization", arXiv:2410.19805 (v1),
   https://arxiv.org/abs/2410.19805v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2410_19805.GammaRegularization

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tent Perturbation and Almost-Everywhere Local Convexity Locus

Formalizes the one-dimensional and two-dimensional tent perturbations
$g(x) = \max(0, \frac{1}{2} - |x|)$ and $h(x_1, x_2) = g(\max\{|x_1|, |x_2|\})$ in Section 2
of Zichang Liu, *The Distance Between the Perturbation of a Convex Function and its
$\Gamma$-regularization* (`arXiv:2410.19805v1`), proving:

1. One-dimensional symmetry and $\Gamma$-regularization upper bound at the origin for
   $v_t = v + t g$ (`gammaRegularization_perturb1D_zero_le` and
   `perturb1D_sub_gammaRegularization_div_ge`).
2. Lipschitz continuity (`lipschitzWith_tentFun2D`) and compact support in the open unit disk
   $B_0(1) \subset \R^2$ (`hasCompactSupport_tentFun2D`, `tsupport_tentFun2D_subset_ball`).
3. Null Lebesgue measure of $\Omega \setminus \Omega_c$ (`volume_ball_diff_convexLocus_tentFun2D`),
   where $\Omega_c$ is the union of all open subsets of $\Omega$ on which $h$ is convex: $h$ is
   locally constant outside $[-\frac{1}{2}, \frac{1}{2}]^2$ and affine on each of the four open
   triangles obtained by removing the two diagonals $\{x_1 = \pm x_2\}$ inside
   $(-\frac{1}{2}, \frac{1}{2})^2$.

## Main declarations

* `Papers.arxiv_2410_19805.tentFun1D`: one-dimensional tent function $g$.
* `Papers.arxiv_2410_19805.perturb1D`: perturbed function $v_t = v + t g$.
* `Papers.arxiv_2410_19805.perturb1D_sub_gammaRegularization_div_ge`: lower bound on
  $(v_t(0) - v_t^{**}(0)) / (t s)$.
* `Papers.arxiv_2410_19805.Vec2`: abbreviation for `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2410_19805.tentFun2D`: two-dimensional tent perturbation $h$.
* `Papers.arxiv_2410_19805.convexLocus`: union $\Omega_c$ of open subsets of $\Omega$ where
  a function is convex.
* `Papers.arxiv_2410_19805.volume_ball_diff_convexLocus_tentFun2D`:
  `MeasureTheory.volume (Metric.ball (0 : Vec2) 1 \ convexLocus (Metric.ball 0 1) tentFun2D) = 0`.

## Source correspondence

* `main.tex` (lines 203–204, Theorem 2.1): `convexLocus`.
* `main.tex` (lines 216–225, Section 2): `tentFun1D`,
  `perturb1D`, `gammaRegularization_perturb1D_zero_le`,
  `perturb1D_sub_gammaRegularization_div_ge`.
* `main.tex` (lines 226–228, Section 2): `tentFun2D`,
  `lipschitzWith_tentFun2D`, `hasCompactSupport_tentFun2D`, `tsupport_tentFun2D_subset_ball`,
  `volume_ball_diff_convexLocus_tentFun2D`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_19805

open Set MeasureTheory

section OneDimTent

/-- The one-dimensional tent function $g(x) = \max(0, \frac{1}{2} - |x|)$. -/
noncomputable def tentFun1D (x : ℝ) : ℝ := max 0 (1 / 2 - |x|)

/-- Definitional expansion of `tentFun1D`. -/
theorem tentFun1D_def (x : ℝ) : tentFun1D x = max 0 (1 / 2 - |x|) := rfl

/-- Value of `tentFun1D` at `0`. -/
@[simp]
theorem tentFun1D_zero : tentFun1D 0 = 1 / 2 := by
  simp [tentFun1D]

/-- Evenness of `tentFun1D`. -/
@[simp]
theorem tentFun1D_neg (x : ℝ) : tentFun1D (-x) = tentFun1D x := by
  simp [tentFun1D]

/-- Nonnegativity of `tentFun1D`. -/
theorem tentFun1D_nonneg (x : ℝ) : 0 ≤ tentFun1D x := le_max_left 0 _

/-- Explicit formula for `tentFun1D` when `|x| ≤ 1 / 2`. -/
theorem tentFun1D_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : tentFun1D x = 1 / 2 - |x| :=
  max_eq_right (sub_nonneg.mpr hx)

/-- Vanishing of `tentFun1D` when `1 / 2 ≤ |x|`. -/
theorem tentFun1D_of_abs_ge {x : ℝ} (hx : 1 / 2 ≤ |x|) : tentFun1D x = 0 :=
  max_eq_left (sub_nonpos.mpr hx)

/-- `tentFun1D` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tentFun1D : LipschitzWith 1 tentFun1D := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, tentFun1D_def, tentFun1D_def]
  have hxy : |y| - |x| ≤ |x - y| := by
    simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub y x
  have hyx : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : max 0 (1 / 2 - |y|) ≤ max 0 (1 / 2 - |x|) + |x - y| :=
      max_le (by positivity) (by linarith [le_max_right (0 : ℝ) (1 / 2 - |x|)])
    linarith
  · have h2 : max 0 (1 / 2 - |x|) ≤ max 0 (1 / 2 - |y|) + |x - y| :=
      max_le (by positivity) (by linarith [le_max_right (0 : ℝ) (1 / 2 - |y|)])
    linarith

/-- Continuity of `tentFun1D`. -/
theorem continuous_tentFun1D : Continuous tentFun1D := lipschitzWith_tentFun1D.continuous

/-- The one-dimensional perturbed function $v_t(x) = v(x) + t g(x)$. -/
noncomputable def perturb1D (v : ℝ → ℝ) (t : ℝ) (x : ℝ) : ℝ := v x + t * tentFun1D x

/-- Definitional expansion of `perturb1D`. -/
theorem perturb1D_def (v : ℝ → ℝ) (t : ℝ) (x : ℝ) : perturb1D v t x = v x + t * tentFun1D x := rfl

/-- Value of `perturb1D v t` at `0` when `v 0 = 0`. -/
theorem perturb1D_zero {v : ℝ → ℝ} (hv0 : v 0 = 0) (t : ℝ) : perturb1D v t 0 = t / 2 := by
  simp [perturb1D, hv0]
  ring

/-- Evenness of `perturb1D v t` when `v` is even. -/
theorem perturb1D_neg {v : ℝ → ℝ} (hveven : ∀ x, v (-x) = v x) (t x : ℝ) :
    perturb1D v t (-x) = perturb1D v t x := by
  simp [perturb1D, hveven x]

/-- Boundedness below of `perturb1D v t` on `Metric.ball (0 : ℝ) 1` when `v` is continuous. -/
theorem bddBelow_perturb1D_ball {v : ℝ → ℝ} (hv : Continuous v) (t : ℝ) :
    BddBelow (perturb1D v t '' Metric.ball (0 : ℝ) 1) := by
  have hcont : Continuous (perturb1D v t) := hv.add (continuous_const.mul continuous_tentFun1D)
  exact ((isCompact_closedBall (0 : ℝ) 1).bddBelow_image hcont.continuousOn).mono
    (image_mono Metric.ball_subset_closedBall)

/-- For any even continuous `v` and any `y ∈ Metric.ball (0 : ℝ) 1`, the $\Gamma$-regularization
of `perturb1D v t` on `Metric.ball (0 : ℝ) 1` satisfies `(v_t)^{**}(0) ≤ v_t(y)`. -/
theorem gammaRegularization_perturb1D_zero_le {v : ℝ → ℝ} (hv : Continuous v)
    (hveven : ∀ x, v (-x) = v x) (t : ℝ) {y : ℝ} (hy : y ∈ Metric.ball (0 : ℝ) 1) :
    gammaRegularization (Metric.ball (0 : ℝ) 1) (perturb1D v t) 0 ≤ perturb1D v t y := by
  have hny : -y ∈ Metric.ball (0 : ℝ) 1 := by simpa using hy
  refine gammaRegularization_le_of_forall (bddBelow_perturb1D_ball hv t) fun ℓ c hle ↦ ?_
  have h1 : ℓ y + c ≤ perturb1D v t y := hle.le hy
  have h2 : ℓ (-y) + c ≤ perturb1D v t y := by
    simpa [perturb1D_neg hveven t y] using hle.le hny
  have hmid : ℓ 0 + c = ((ℓ y + c) + (ℓ (-y) + c)) / 2 := by
    simp only [map_zero, map_neg]
    ring
  linarith

/-- Quantitative lower bound for `(v_t(0) - v_t^{**}(0)) / (t * s)` when `0 < s ≤ 1 / 2`. -/
theorem perturb1D_sub_gammaRegularization_div_ge {v : ℝ → ℝ} (hv : Continuous v)
    (hveven : ∀ x, v (-x) = v x) (hv0 : v 0 = 0) {t s : ℝ} (ht : 0 < t) (hs0 : 0 < s)
    (hs1 : s ≤ 1 / 2) :
    1 - v s / (t * s) ≤
      (perturb1D v t 0 - gammaRegularization (Metric.ball (0 : ℝ) 1) (perturb1D v t) 0) /
        (t * s) := by
  have hsball : s ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
    linarith
  have hreg : gammaRegularization (Metric.ball (0 : ℝ) 1) (perturb1D v t) 0 ≤ perturb1D v t s :=
    gammaRegularization_perturb1D_zero_le hv hveven t hsball
  have hval0 : perturb1D v t 0 = t / 2 := perturb1D_zero hv0 t
  have hvals : perturb1D v t s = v s + t * (1 / 2 - s) := by
    rw [perturb1D_def, tentFun1D_of_abs_le (by rwa [abs_of_pos hs0]), abs_of_pos hs0]
  have hts : 0 < t * s := mul_pos ht hs0
  have hnum : t * s - v s ≤
      perturb1D v t 0 - gammaRegularization (Metric.ball (0 : ℝ) 1) (perturb1D v t) 0 := by
    linarith
  calc
    1 - v s / (t * s) = (t * s - v s) / (t * s) := by
      rw [sub_div, div_self hts.ne']
    _ ≤ (perturb1D v t 0 - gammaRegularization (Metric.ball (0 : ℝ) 1) (perturb1D v t) 0) /
          (t * s) :=
      div_le_div_of_nonneg_right hnum hts.le

end OneDimTent

section TwoDimTent

/-- Two-dimensional Euclidean space `ℝ²`. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- The $\ell^\infty$ coordinate norm $\max\{|x_1|, |x_2|\}$ on `Vec2`. -/
noncomputable def maxAbsCoord (x : Vec2) : ℝ := max |x 0| |x 1|

/-- Definitional expansion of `maxAbsCoord`. -/
theorem maxAbsCoord_def (x : Vec2) : maxAbsCoord x = max |x 0| |x 1| := rfl

/-- Nonnegativity of `maxAbsCoord`. -/
theorem maxAbsCoord_nonneg (x : Vec2) : 0 ≤ maxAbsCoord x :=
  (abs_nonneg (x 0)).trans (le_max_left _ _)

/-- `maxAbsCoord` is `1`-Lipschitz on `Vec2`. -/
theorem lipschitzWith_maxAbsCoord : LipschitzWith 1 maxAbsCoord := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, maxAbsCoord, maxAbsCoord]
  have h0 : |x 0 - y 0| ≤ dist x y := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (x - y) 0
  have h1 : |x 1 - y 1| ≤ dist x y := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (x - y) 1
  have hxy0 : |x 0| - |y 0| ≤ dist x y := (abs_sub_abs_le_abs_sub _ _).trans h0
  have hxy1 : |x 1| - |y 1| ≤ dist x y := (abs_sub_abs_le_abs_sub _ _).trans h1
  have hyx0 : |y 0| - |x 0| ≤ dist x y :=
    (show |y 0| - |x 0| ≤ |x 0 - y 0| from by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (y 0) (x 0)).trans h0
  have hyx1 : |y 1| - |x 1| ≤ dist x y :=
    (show |y 1| - |x 1| ≤ |x 1 - y 1| from by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (y 1) (x 1)).trans h1
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hle : max |y 0| |y 1| ≤ max |x 0| |x 1| + dist x y :=
      max_le (by linarith [le_max_left |x 0| |x 1|]) (by linarith [le_max_right |x 0| |x 1|])
    linarith
  · have hle : max |x 0| |x 1| ≤ max |y 0| |y 1| + dist x y :=
      max_le (by linarith [le_max_left |y 0| |y 1|]) (by linarith [le_max_right |y 0| |y 1|])
    linarith

/-- The two-dimensional tent perturbation $h(x_1, x_2) = g(\max\{|x_1|, |x_2|\})$. -/
noncomputable def tentFun2D (x : Vec2) : ℝ := tentFun1D (maxAbsCoord x)

/-- Definitional expansion of `tentFun2D`. -/
theorem tentFun2D_def (x : Vec2) : tentFun2D x = tentFun1D (maxAbsCoord x) := rfl

/-- `tentFun2D` is `1`-Lipschitz on `Vec2`. -/
theorem lipschitzWith_tentFun2D : LipschitzWith 1 tentFun2D := by
  rw [show (1 : NNReal) = 1 * 1 from (one_mul 1).symm]
  exact lipschitzWith_tentFun1D.comp lipschitzWith_maxAbsCoord

/-- Continuity of `tentFun2D`. -/
theorem continuous_tentFun2D : Continuous tentFun2D := lipschitzWith_tentFun2D.continuous

/-- Nonnegativity of `tentFun2D`. -/
theorem tentFun2D_nonneg (x : Vec2) : 0 ≤ tentFun2D x := tentFun1D_nonneg _

/-- Vanishing of `tentFun2D` outside the square $\{x : \max\{|x_1|, |x_2|\} < 1/2\}$. -/
theorem tentFun2D_eq_zero_of_le_maxAbsCoord {x : Vec2} (hx : 1 / 2 ≤ maxAbsCoord x) :
    tentFun2D x = 0 :=
  tentFun1D_of_abs_ge (by rwa [abs_of_nonneg (maxAbsCoord_nonneg x)])

/-- The closed square $\{x \in \R^2 : \max\{|x_1|, |x_2|\} \le 1/2\}$ lies strictly inside the open
unit disk $B_0(1)$. -/
theorem closedBoxHalf_subset_ball_one :
    {x : Vec2 | maxAbsCoord x ≤ 1 / 2} ⊆ Metric.ball (0 : Vec2) 1 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have h0 : |x 0| ≤ 1 / 2 := (le_max_left _ _).trans hx
  have h1 : |x 1| ≤ 1 / 2 := (le_max_right _ _).trans hx
  have hsq0 : (x 0) ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_nonneg (x 0), sq_abs (x 0)]
  have hsq1 : (x 1) ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_nonneg (x 1), sq_abs (x 1)]
  have hnorm_sq : ‖x‖ ^ 2 < 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  nlinarith [norm_nonneg x]

/-- The closed square $\{x \in \R^2 : \max\{|x_1|, |x_2|\} \le 1/2\}$ is compact. -/
theorem isCompact_closedBoxHalf : IsCompact {x : Vec2 | maxAbsCoord x ≤ 1 / 2} :=
  (isCompact_closedBall (0 : Vec2) 1).of_isClosed_subset
    (isClosed_le lipschitzWith_maxAbsCoord.continuous continuous_const)
    (closedBoxHalf_subset_ball_one.trans Metric.ball_subset_closedBall)

/-- `tentFun2D` has compact support in `Vec2`. -/
theorem hasCompactSupport_tentFun2D : HasCompactSupport tentFun2D := by
  refine HasCompactSupport.of_support_subset_isCompact isCompact_closedBoxHalf ?_
  intro x hx
  by_contra hnot
  exact hx (tentFun2D_eq_zero_of_le_maxAbsCoord (not_le.mp hnot).le)

/-- The topological support of `tentFun2D` is contained in the open unit disk $B_0(1)$. -/
theorem tsupport_tentFun2D_subset_ball : tsupport tentFun2D ⊆ Metric.ball (0 : Vec2) 1 := by
  have hsub : Function.support tentFun2D ⊆ {x : Vec2 | maxAbsCoord x ≤ 1 / 2} := by
    intro x hx
    by_contra hnot
    exact hx (tentFun2D_eq_zero_of_le_maxAbsCoord (not_le.mp hnot).le)
  exact (isCompact_closedBoxHalf.isClosed.closure_subset_iff.mpr hsub).trans
    closedBoxHalf_subset_ball_one

/-- Continuous linear embedding $x \mapsto (x, 0)$ of `ℝ` into `Vec2`. -/
noncomputable def axisEmbedding0 : ℝ →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ EuclideanSpace.single 0 x
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

/-- Evaluation of `axisEmbedding0 x` at coordinate `0`. -/
@[simp]
theorem axisEmbedding0_apply_zero (x : ℝ) : axisEmbedding0 x 0 = x := by
  simp [axisEmbedding0]

/-- Evaluation of `axisEmbedding0 x` at coordinate `1`. -/
@[simp]
theorem axisEmbedding0_apply_one (x : ℝ) : axisEmbedding0 x 1 = 0 := by
  simp [axisEmbedding0]

/-- Norm of `axisEmbedding0 x` equals `|x|`. -/
@[simp]
theorem norm_axisEmbedding0 (x : ℝ) : ‖axisEmbedding0 x‖ = |x| := by
  have hsq : ‖axisEmbedding0 x‖ ^ 2 = |x| ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg (axisEmbedding0 x), abs_nonneg x]

/-- `axisEmbedding0` maps `Metric.ball (0 : ℝ) 1` into `Metric.ball (0 : Vec2) 1`. -/
theorem axisEmbedding0_mapsTo_ball :
    MapsTo axisEmbedding0 (Metric.ball (0 : ℝ) 1) (Metric.ball (0 : Vec2) 1) := by
  intro x hx
  simpa [Metric.mem_ball] using hx

/-- Restriction of `tentFun2D` along `axisEmbedding0` equals `tentFun1D`. -/
@[simp]
theorem tentFun2D_axisEmbedding0 (x : ℝ) : tentFun2D (axisEmbedding0 x) = tentFun1D x := by
  simp [tentFun2D, maxAbsCoord, tentFun1D_def]

end TwoDimTent

section ConvexityLocus

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- The union $\Omega_c$ of all open subsets of $\Omega$ on which $h$ is convex. -/
def convexLocus (Ω : Set E) (h : E → ℝ) : Set E :=
  ⋃₀ {U : Set E | IsOpen U ∧ U ⊆ Ω ∧ ConvexOn ℝ U h}

/-- Definitional expansion of `convexLocus`. -/
theorem convexLocus_def (Ω : Set E) (h : E → ℝ) :
    convexLocus Ω h = ⋃₀ {U : Set E | IsOpen U ∧ U ⊆ Ω ∧ ConvexOn ℝ U h} := rfl

/-- Membership characterization for `convexLocus`. -/
theorem mem_convexLocus_iff {Ω : Set E} {h : E → ℝ} {x : E} :
    x ∈ convexLocus Ω h ↔ ∃ U : Set E, IsOpen U ∧ U ⊆ Ω ∧ ConvexOn ℝ U h ∧ x ∈ U := by
  simp [convexLocus, mem_sUnion, and_assoc]

/-- Any open subset `U ⊆ Ω` on which `h` is convex is contained in `convexLocus Ω h`. -/
theorem subset_convexLocus {Ω U : Set E} {h : E → ℝ} (hUopen : IsOpen U) (hUsub : U ⊆ Ω)
    (hUconv : ConvexOn ℝ U h) : U ⊆ convexLocus Ω h :=
  subset_sUnion_of_mem ⟨hUopen, hUsub, hUconv⟩

/-- `convexLocus Ω h` is open. -/
theorem isOpen_convexLocus (Ω : Set E) (h : E → ℝ) : IsOpen (convexLocus Ω h) :=
  isOpen_sUnion fun _ hU ↦ hU.1

/-- `convexLocus Ω h` is contained in `Ω`. -/
theorem convexLocus_subset (Ω : Set E) (h : E → ℝ) : convexLocus Ω h ⊆ Ω :=
  sUnion_subset fun _ hU ↦ hU.2.1

/-- `convexLocus Ω h` coincides with the union of all open subsets `V ⊆ Ω` (not necessarily
connected or convex) on which `h` is convex on every convex subset of `V`. -/
theorem convexLocus_eq_sUnion_locallyConvex {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Ω : Set F) (h : F → ℝ) :
    convexLocus Ω h =
      ⋃₀ {V : Set F | IsOpen V ∧ V ⊆ Ω ∧ ∀ C, C ⊆ V → Convex ℝ C → ConvexOn ℝ C h} := by
  refine le_antisymm ?_ ?_
  · refine sUnion_subset fun U hU ↦ subset_sUnion_of_mem
      ⟨hU.1, hU.2.1, fun C hCU hCconv ↦ hU.2.2.subset hCU hCconv⟩
  · refine sUnion_subset fun V hV x hxV ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV.1 x hxV
    exact subset_convexLocus Metric.isOpen_ball (hball.trans hV.2.1)
      (hV.2.2 (Metric.ball x r) hball (convex_ball x r)) (Metric.mem_ball_self hr)

private noncomputable def coord0L : Vec2 →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

private noncomputable def coord1L : Vec2 →L[ℝ] ℝ :=
  EuclideanSpace.proj 1

@[simp]
private theorem coord0L_apply (x : Vec2) : coord0L x = x 0 := rfl

@[simp]
private theorem coord1L_apply (x : Vec2) : coord1L x = x 1 := rfl

private theorem volume_hyperplane_eq_zero (L : Vec2 →L[ℝ] ℝ) (hL : L ≠ 0) (c : ℝ) :
    volume {x : Vec2 | L x = c} = 0 := by
  rcases isEmpty_or_nonempty {x : Vec2 | L x = c} with hemp | hne
  · rw [eq_empty_of_isEmpty {x : Vec2 | L x = c}, measure_empty]
  · obtain ⟨x₀, hx₀⟩ := hne
    let A : AffineSubspace ℝ Vec2 := AffineSubspace.mk' x₀ (LinearMap.ker L.toLinearMap)
    have hA_coe : (A : Set Vec2) = {x : Vec2 | L x = c} := by
      ext x
      change x -ᵥ x₀ ∈ LinearMap.ker L.toLinearMap ↔ L x = c
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub, map_sub, sub_eq_zero, hx₀]
    have hA_ne : A ≠ ⊤ := by
      intro htop
      apply hL
      ext v
      have hv : v ∈ LinearMap.ker L.toLinearMap := by
        have hdir : A.direction = ⊤ := (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x₀,
          AffineSubspace.self_mem_mk' x₀ _⟩).mpr htop
        rw [AffineSubspace.direction_mk'] at hdir
        rw [hdir]
        trivial
      simpa using hv
    rw [← hA_coe]
    exact Measure.addHaar_affineSubspace volume A hA_ne

private theorem mem_convexLocus_of_half_lt_maxAbsCoord {x : Vec2}
    (hxΩ : x ∈ Metric.ball (0 : Vec2) 1) (hx : 1 / 2 < maxAbsCoord x) :
    x ∈ convexLocus (Metric.ball (0 : Vec2) 1) tentFun2D := by
  have hopen : IsOpen (Metric.ball (0 : Vec2) 1 ∩ {y : Vec2 | 1 / 2 < maxAbsCoord y}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const lipschitzWith_maxAbsCoord.continuous)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hxΩ, hx⟩
  refine subset_convexLocus Metric.isOpen_ball (fun y hy ↦ (hball hy).1) ?_
    (Metric.mem_ball_self hr)
  refine (convexOn_const (0 : ℝ) (convex_ball x r)).congr fun y hy ↦ ?_
  exact (tentFun2D_eq_zero_of_le_maxAbsCoord (hball hy).2.le).symm

private theorem mem_convexLocus_of_open_sector (L₁ L₂ L₃ L : Vec2 →L[ℝ] ℝ)
    (hL : ∀ y, L₁ y < 1 / 2 → L₂ y < 0 → L₃ y < 0 → tentFun2D y = 1 / 2 + L y)
    {x : Vec2} (hxΩ : x ∈ Metric.ball (0 : Vec2) 1) (h1 : L₁ x < 1 / 2) (h2 : L₂ x < 0)
    (h3 : L₃ x < 0) : x ∈ convexLocus (Metric.ball (0 : Vec2) 1) tentFun2D := by
  let U : Set Vec2 := Metric.ball (0 : Vec2) 1 ∩
    (({y : Vec2 | L₁ y < 1 / 2} ∩ {y : Vec2 | L₂ y < 0}) ∩ {y : Vec2 | L₃ y < 0})
  have hopen : IsOpen U :=
    Metric.isOpen_ball.inter (((isOpen_lt L₁.continuous continuous_const).inter
      (isOpen_lt L₂.continuous continuous_const)).inter
      (isOpen_lt L₃.continuous continuous_const))
  have hconvU : Convex ℝ U :=
    (convex_ball (0 : Vec2) 1).inter
      (((convex_halfSpace_lt (LinearMap.isLinear L₁.toLinearMap) (1 / 2)).inter
        (convex_halfSpace_lt (LinearMap.isLinear L₂.toLinearMap) 0)).inter
        (convex_halfSpace_lt (LinearMap.isLinear L₃.toLinearMap) 0))
  have hconvFun : ConvexOn ℝ U tentFun2D := by
    refine ((convexOn_const (1 / 2 : ℝ) hconvU).add (L.toLinearMap.convexOn hconvU)).congr ?_
    intro y ⟨_, ⟨hy1, hy2⟩, hy3⟩
    exact (hL y hy1 hy2 hy3).symm
  exact subset_convexLocus hopen inter_subset_left hconvFun ⟨hxΩ, ⟨h1, h2⟩, h3⟩

private theorem mem_convexLocus_of_sector0_pos {x : Vec2}
    (hxΩ : x ∈ Metric.ball (0 : Vec2) 1) (hbox : maxAbsCoord x < 1 / 2) (hsec : |x 1| < x 0) :
    x ∈ convexLocus (Metric.ball (0 : Vec2) 1) tentFun2D := by
  refine mem_convexLocus_of_open_sector coord0L (coord1L - coord0L) (-coord1L - coord0L) (-coord0L)
    (fun y hy0 hy1a hy1b ↦ ?_) hxΩ
    (lt_of_le_of_lt ((le_abs_self _).trans (le_max_left _ _)) hbox)
    (sub_lt_zero.mpr ((le_abs_self _).trans_lt hsec))
    (by change -x 1 - x 0 < 0; linarith [(neg_le_abs (x 1)).trans_lt hsec])
  have hyabs : |y 1| < y 0 := abs_lt.mpr ⟨by change -y 1 - y 0 < 0 at hy1b; linarith,
    sub_lt_zero.mp hy1a⟩
  have hy0pos : 0 < y 0 := lt_of_le_of_lt (abs_nonneg _) hyabs
  have hmax : maxAbsCoord y = y 0 := by
    rw [maxAbsCoord, abs_of_pos hy0pos]
    exact max_eq_left hyabs.le
  rw [tentFun2D_def, hmax, tentFun1D_of_abs_le (by rw [abs_of_pos hy0pos]; exact hy0.le),
    abs_of_pos hy0pos]
  change 1 / 2 - y 0 = 1 / 2 + -y 0
  ring

private theorem mem_convexLocus_of_sector0_neg {x : Vec2}
    (hxΩ : x ∈ Metric.ball (0 : Vec2) 1) (hbox : maxAbsCoord x < 1 / 2) (hsec : |x 1| < -x 0) :
    x ∈ convexLocus (Metric.ball (0 : Vec2) 1) tentFun2D := by
  refine mem_convexLocus_of_open_sector (-coord0L) (coord1L + coord0L) (-coord1L + coord0L) coord0L
    (fun y hy0 hy1a hy1b ↦ ?_) hxΩ
    (lt_of_le_of_lt ((neg_le_abs _).trans (le_max_left _ _)) hbox)
    (by change x 1 + x 0 < 0; linarith [(le_abs_self (x 1)).trans_lt hsec])
    (by change -x 1 + x 0 < 0; linarith [(neg_le_abs (x 1)).trans_lt hsec])
  have hyabs : |y 1| < -y 0 := abs_lt.mpr ⟨by change -y 1 + y 0 < 0 at hy1b; linarith,
    by change y 1 + y 0 < 0 at hy1a; linarith⟩
  have hy0neg : y 0 < 0 := by linarith [abs_nonneg (y 1)]
  have hmax : maxAbsCoord y = -y 0 := by
    rw [maxAbsCoord, abs_of_neg hy0neg]
    exact max_eq_left hyabs.le
  rw [tentFun2D_def, hmax,
    tentFun1D_of_abs_le (by rw [abs_of_pos (neg_pos.mpr hy0neg)]; exact hy0.le),
    abs_of_pos (neg_pos.mpr hy0neg)]
  change 1 / 2 - -y 0 = 1 / 2 + y 0
  ring

private theorem mem_convexLocus_of_sector1_pos {x : Vec2}
    (hxΩ : x ∈ Metric.ball (0 : Vec2) 1) (hbox : maxAbsCoord x < 1 / 2) (hsec : |x 0| < x 1) :
    x ∈ convexLocus (Metric.ball (0 : Vec2) 1) tentFun2D := by
  refine mem_convexLocus_of_open_sector coord1L (coord0L - coord1L) (-coord0L - coord1L) (-coord1L)
    (fun y hy1 hy0a hy0b ↦ ?_) hxΩ
    (lt_of_le_of_lt ((le_abs_self _).trans (le_max_right _ _)) hbox)
    (sub_lt_zero.mpr ((le_abs_self _).trans_lt hsec))
    (by change -x 0 - x 1 < 0; linarith [(neg_le_abs (x 0)).trans_lt hsec])
  have hyabs : |y 0| < y 1 := abs_lt.mpr ⟨by change -y 0 - y 1 < 0 at hy0b; linarith,
    sub_lt_zero.mp hy0a⟩
  have hy1pos : 0 < y 1 := lt_of_le_of_lt (abs_nonneg _) hyabs
  have hmax : maxAbsCoord y = y 1 := by
    rw [maxAbsCoord, abs_of_pos hy1pos]
    exact max_eq_right hyabs.le
  rw [tentFun2D_def, hmax, tentFun1D_of_abs_le (by rw [abs_of_pos hy1pos]; exact hy1.le),
    abs_of_pos hy1pos]
  change 1 / 2 - y 1 = 1 / 2 + -y 1
  ring

private theorem mem_convexLocus_of_sector1_neg {x : Vec2}
    (hxΩ : x ∈ Metric.ball (0 : Vec2) 1) (hbox : maxAbsCoord x < 1 / 2) (hsec : |x 0| < -x 1) :
    x ∈ convexLocus (Metric.ball (0 : Vec2) 1) tentFun2D := by
  refine mem_convexLocus_of_open_sector (-coord1L) (coord0L + coord1L) (-coord0L + coord1L) coord1L
    (fun y hy1 hy0a hy0b ↦ ?_) hxΩ
    (lt_of_le_of_lt ((neg_le_abs _).trans (le_max_right _ _)) hbox)
    (by change x 0 + x 1 < 0; linarith [(le_abs_self (x 0)).trans_lt hsec])
    (by change -x 0 + x 1 < 0; linarith [(neg_le_abs (x 0)).trans_lt hsec])
  have hyabs : |y 0| < -y 1 := abs_lt.mpr ⟨by change -y 0 + y 1 < 0 at hy0b; linarith,
    by change y 0 + y 1 < 0 at hy0a; linarith⟩
  have hy1neg : y 1 < 0 := by linarith [abs_nonneg (y 0)]
  have hmax : maxAbsCoord y = -y 1 := by
    rw [maxAbsCoord, abs_of_neg hy1neg]
    exact max_eq_right hyabs.le
  rw [tentFun2D_def, hmax,
    tentFun1D_of_abs_le (by rw [abs_of_pos (neg_pos.mpr hy1neg)]; exact hy1.le),
    abs_of_pos (neg_pos.mpr hy1neg)]
  change 1 / 2 - -y 1 = 1 / 2 + y 1
  ring

/-- The complement $\Omega \setminus \Omega_c$ of the open-convexity locus of `tentFun2D` in
$\Omega = B_0(1)$ has zero two-dimensional Lebesgue measure. -/
theorem volume_ball_diff_convexLocus_tentFun2D :
    volume (Metric.ball (0 : Vec2) 1 \ convexLocus (Metric.ball 0 1) tentFun2D) = 0 := by
  let S : Set Vec2 :=
    {x | coord0L x = 1 / 2} ∪ {x | coord0L x = -(1 / 2)} ∪
    {x | coord1L x = 1 / 2} ∪ {x | coord1L x = -(1 / 2)} ∪
    {x | (coord0L - coord1L) x = 0} ∪ {x | (coord0L + coord1L) x = 0}
  have hsub : Metric.ball (0 : Vec2) 1 \ convexLocus (Metric.ball 0 1) tentFun2D ⊆ S := by
    rintro x ⟨hxΩ, hnot⟩
    by_cases hgt : 1 / 2 < maxAbsCoord x
    · exact False.elim (hnot (mem_convexLocus_of_half_lt_maxAbsCoord hxΩ hgt))
    have hle : maxAbsCoord x ≤ 1 / 2 := not_lt.mp hgt
    by_cases heq : maxAbsCoord x = 1 / 2
    · rw [maxAbsCoord, max_eq_iff] at heq
      rcases heq with ⟨h0, _⟩ | ⟨h1, _⟩
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp h0 with h0p | h0n
        · left; left; left; left; left; exact h0p
        · left; left; left; left; right; exact h0n
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp h1 with h1p | h1n
        · left; left; left; right; exact h1p
        · left; left; right; exact h1n
    have hlt : maxAbsCoord x < 1 / 2 := lt_of_le_of_ne hle heq
    rcases lt_trichotomy |x 1| (x 0) with h0p | h0eq | h0gt
    · exact False.elim (hnot (mem_convexLocus_of_sector0_pos hxΩ hlt h0p))
    · rcases abs_cases (x 1) with ⟨h1, _⟩ | ⟨h1, _⟩
      · left; right; change x 0 - x 1 = 0; linarith
      · right; change x 0 + x 1 = 0; linarith
    · rcases lt_trichotomy |x 1| (-x 0) with h0n | h0neq | h0ngt
      · exact False.elim (hnot (mem_convexLocus_of_sector0_neg hxΩ hlt h0n))
      · rcases abs_cases (x 1) with ⟨h1, _⟩ | ⟨h1, _⟩
        · right; change x 0 + x 1 = 0; linarith
        · left; right; change x 0 - x 1 = 0; linarith
      · have hx1 : |x 0| < |x 1| := by
          rcases abs_cases (x 0) with ⟨_, h0⟩ | ⟨_, h0⟩ <;> linarith
        rcases abs_cases (x 1) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim (hnot (mem_convexLocus_of_sector1_pos hxΩ hlt (h1 ▸ hx1)))
        · exact False.elim (hnot (mem_convexLocus_of_sector1_neg hxΩ hlt (h1 ▸ hx1)))
  have hcoord0_ne : coord0L ≠ 0 := by
    intro h
    have := congr_arg (fun L ↦ L (axisEmbedding0 1)) h
    simp at this
  have hcoord1_ne : coord1L ≠ 0 := by
    intro h
    have := congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h
    simp at this
  have hsub_ne : coord0L - coord1L ≠ 0 := by
    intro h
    have := congr_arg (fun L ↦ L (axisEmbedding0 1)) h
    simp at this
  have hadd_ne : coord0L + coord1L ≠ 0 := by
    intro h
    have := congr_arg (fun L ↦ L (axisEmbedding0 1)) h
    simp at this
  refine measure_mono_null hsub ?_
  refine measure_union_null (measure_union_null (measure_union_null
    (measure_union_null (measure_union_null
      (volume_hyperplane_eq_zero coord0L hcoord0_ne (1 / 2))
      (volume_hyperplane_eq_zero coord0L hcoord0_ne (-(1 / 2))))
      (volume_hyperplane_eq_zero coord1L hcoord1_ne (1 / 2)))
      (volume_hyperplane_eq_zero coord1L hcoord1_ne (-(1 / 2))))
      (volume_hyperplane_eq_zero (coord0L - coord1L) hsub_ne 0))
      (volume_hyperplane_eq_zero (coord0L + coord1L) hadd_ne 0)

end ConvexityLocus

end Papers.arxiv_2410_19805
