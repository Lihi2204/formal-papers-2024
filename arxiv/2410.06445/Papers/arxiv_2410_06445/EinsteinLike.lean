module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Issa Allassane Kaboye, Mamadou Ciss, Abdoul
   Salam Diallo, "On a family of Einstein like Walker metrics", arXiv:2410.06445v1
   (arXiv:2410.06445), https://arxiv.org/abs/2410.06445v1,
   DOI: https://doi.org/10.22098/jfga.2025.16924.1150. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06445.CovariantRicci
public import Papers.arxiv_2410_06445.RicciOperator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Einstein-Like Affine Walker Metrics and Gray Class Characterizations

This module formalizes under standard Lean axioms the geometry and PDE classifications of the
affine-in-$(x_1, x_2)$ four-dimensional Walker metric family

$$g_a = 2(dx_1 \circ dx_3 + dx_2 \circ dx_4) + a(x_1, x_2, x_3, x_4)(dx_3 \circ dx_3 +
  dx_4 \circ dx_4),$$
$$a(x_1, x_2, x_3, x_4) = x_1 b(x_3, x_4) + x_2 c(x_3, x_4) + d(x_3, x_4),$$

with smooth coefficient functions $b, c, d \in C^\infty(U)$ on open subsets
$U \subseteq \mathbb{R}^2$ (as well as globally on $\mathbb{R}^2$).

## Main declarations

- `Papers.arxiv_2410_06445.planeDeriv3`, `planeDeriv4`, `planeDeriv33`, `planeDeriv34`,
  `planeDeriv43`, `planeDeriv44`, `planeDeriv34_eq_planeDeriv43`, `planeDeriv3_eq_deriv`, and
  `planeDeriv4_eq_deriv`: partial derivative operators on $\mathbb{R} \times \mathbb{R} \to
  \mathbb{R}$ matching the $(x_3, x_4)$ subscript notation $b_3, b_4, b_{33}, b_{34}, b_{43},
  b_{44}$, with smoothness preservation, Schwarz symmetry, algebraic rules, and one-dimensional
  `deriv` bridges.
- `Papers.arxiv_2410_06445.affineWalkerOpen`, `affineWalkerFun`, `contDiffOn_affineWalkerFun`,
  `contDiff_affineWalkerFun`, `affineWalkerMetric`, `affineWalkerMetricUniv`,
  `isWalkerMetric_affineWalkerMetric`, `isWalkerMetric_affineWalkerMetricUniv`,
  `scalarCurvature_affineWalkerMetric`, `isScalarFlat_affineWalkerMetric`, and
  `hasConstScalarCurvature_affineWalkerMetric`: the affine Walker metric family, its Walker
  structure, and vanishing scalar curvature (membership in class $\mathcal{C}$).
- `Papers.arxiv_2410_06445.walkerRicciEntry_affineWalkerFun_of_lt`,
  `walkerDerivRicciEntry_affineWalkerFun_of_lt`, and component formulas
  `walkerDerivRicciEntry_affineWalkerFun_2_2_2` through
  `walkerDerivRicciEntry_affineWalkerFun_3_3_3`: simplified Ricci and $\nabla \rho$ entries for
  the affine Walker family, depending only on $b$ and $c$ and vanishing whenever any index lies in
  $\{0, 1\}$.
- `Papers.arxiv_2410_06445.isEinsteinMetric_affineWalkerMetric_iff` and
  `isEinsteinMetric_affineWalkerMetricUniv_iff`: three-PDE characterization of Einstein affine
  Walker metrics (class $\mathcal{E}$).
- `Papers.arxiv_2410_06445.rationalEinsteinOpen`, `rationalEinsteinCoeff`,
  `contDiffOn_rationalEinsteinCoeff`, `isWalkerMetric_rationalEinstein`,
  `isEinsteinMetric_rationalEinstein`, `zero_mem_affineWalkerOpen_rationalEinsteinOpen`, and
  `riemannFour_rationalEinstein_at_zero`: explicit non-flat Einstein Walker four-manifolds with
  $b = c = (-\frac{1}{2} x_3 - \frac{1}{2} x_4 + 2)^{-1}$ and arbitrary smooth $\xi(x_3, x_4)$.
- `Papers.arxiv_2410_06445.isRicciParallelMetric_affineWalkerMetric_iff`,
  `isRicciParallelMetric_affineWalkerMetricUniv_iff_smooth`,
  `isRicciParallelMetric_affineWalkerMetricUniv_iff`, and
  `isRicciParallelMetric_affineWalkerMetricUniv_iff_exists`: local six-PDE and global integrated
  PDE characterizations of Ricci-parallel affine Walker metrics (class $\mathcal{P}$).

## Source correspondence

`main.tex` (`arXiv:2410.06445v1`, Section 3, lines 313–385):
- `\label{eq31}` and lines 320–326: the affine defining function $a = x_1 b + x_2 c + d$ and
  vanishing scalar curvature.
- Proposition 3.1 (lines 328–336): Einstein characterization $b_3 = \frac{1}{2} b^2$,
  $c_4 = \frac{1}{2} c^2$, $b_4 + c_3 = b c$.
- Example 3.2 (lines 338–346): explicit Einstein family with
  $b = c = (-\frac{1}{2} x_3 - \frac{1}{2} x_4 + 2)^{-1}$ and arbitrary smooth $\xi(x_3, x_4)$.
- Theorem 3.3 and `\label{eq32}` (lines 348–385): parallel Ricci characterization ($\mathcal{P}$)
  both as the six-equation local PDE system and in integrated global form with $k(x_4)$ and
  $l(x_3)$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TopologicalSpace
  VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2410_06445

private theorem forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro i; rcases i with ⟨_ | _ | _ | _ | i, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

/-! ### 1. Two-dimensional partial derivatives on `ℝ × ℝ` -/

/-- First partial derivative $\partial_{x_3} f(u)$ of $f : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ along $(1, 0)$. -/
def planeDeriv3 (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ :=
  fderiv ℝ f u (1, 0)

/-- First partial derivative $\partial_{x_4} f(u)$ of $f : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ along $(0, 1)$. -/
def planeDeriv4 (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ :=
  fderiv ℝ f u (0, 1)

/-- Second partial derivative $f_{33} = \partial_{x_3}(\partial_{x_3} f)$ on
$\mathbb{R} \times \mathbb{R}$. -/
def planeDeriv33 (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  planeDeriv3 (planeDeriv3 f)

/-- Mixed second partial derivative $f_{34} = \partial_{x_4}(\partial_{x_3} f)$ on
$\mathbb{R} \times \mathbb{R}$. -/
def planeDeriv34 (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  planeDeriv4 (planeDeriv3 f)

/-- Mixed second partial derivative $f_{43} = \partial_{x_3}(\partial_{x_4} f)$ on
$\mathbb{R} \times \mathbb{R}$. -/
def planeDeriv43 (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  planeDeriv3 (planeDeriv4 f)

/-- Second partial derivative $f_{44} = \partial_{x_4}(\partial_{x_4} f)$ on
$\mathbb{R} \times \mathbb{R}$. -/
def planeDeriv44 (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  planeDeriv4 (planeDeriv4 f)

/-- Definitional unfolding of `planeDeriv3`. -/
theorem planeDeriv3_def (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    planeDeriv3 f u = fderiv ℝ f u (1, 0) := by rfl

/-- Definitional unfolding of `planeDeriv4`. -/
theorem planeDeriv4_def (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    planeDeriv4 f u = fderiv ℝ f u (0, 1) := by rfl

/-- Definitional unfolding of `planeDeriv33`. -/
theorem planeDeriv33_def (f : ℝ × ℝ → ℝ) :
    planeDeriv33 f = planeDeriv3 (planeDeriv3 f) := by rfl

@[simp, grind =]
theorem planeDeriv33_apply (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    planeDeriv33 f u = planeDeriv3 (planeDeriv3 f) u := by rfl

/-- Definitional unfolding of `planeDeriv34`. -/
theorem planeDeriv34_def (f : ℝ × ℝ → ℝ) :
    planeDeriv34 f = planeDeriv4 (planeDeriv3 f) := by rfl

@[simp, grind =]
theorem planeDeriv34_apply (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    planeDeriv34 f u = planeDeriv4 (planeDeriv3 f) u := by rfl

/-- Definitional unfolding of `planeDeriv43`. -/
theorem planeDeriv43_def (f : ℝ × ℝ → ℝ) :
    planeDeriv43 f = planeDeriv3 (planeDeriv4 f) := by rfl

@[simp, grind =]
theorem planeDeriv43_apply (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    planeDeriv43 f u = planeDeriv3 (planeDeriv4 f) u := by rfl

/-- Definitional unfolding of `planeDeriv44`. -/
theorem planeDeriv44_def (f : ℝ × ℝ → ℝ) :
    planeDeriv44 f = planeDeriv4 (planeDeriv4 f) := by rfl

@[simp, grind =]
theorem planeDeriv44_apply (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    planeDeriv44 f u = planeDeriv4 (planeDeriv4 f) u := by rfl

/-- Local congruence of `planeDeriv3` under `EventuallyEq`. -/
theorem planeDeriv3_congr_of_eventuallyEq {f g : ℝ × ℝ → ℝ} {u : ℝ × ℝ} (h : f =ᶠ[𝓝 u] g) :
    planeDeriv3 f u = planeDeriv3 g u := by
  rw [planeDeriv3_def, planeDeriv3_def, h.fderiv_eq]

/-- Local congruence of `planeDeriv4` under `EventuallyEq`. -/
theorem planeDeriv4_congr_of_eventuallyEq {f g : ℝ × ℝ → ℝ} {u : ℝ × ℝ} (h : f =ᶠ[𝓝 u] g) :
    planeDeriv4 f u = planeDeriv4 g u := by
  rw [planeDeriv4_def, planeDeriv4_def, h.fderiv_eq]

/-- Smoothness on an open set $s \subseteq \mathbb{R} \times \mathbb{R}$ is preserved by
`planeDeriv3`. -/
theorem ContDiffOn.planeDeriv3 {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (planeDeriv3 f) s := by
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ f s) s :=
    hf.fderivWithin hs.uniqueDiffOn (m := ∞) (by simp)
  have happ : ContDiffOn ℝ ∞ (fun y ↦ fderivWithin ℝ f s y (1, 0)) s :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hd
  refine happ.congr fun y hy ↦ ?_
  rw [planeDeriv3_def, fderivWithin_of_isOpen hs hy]

/-- Smoothness on an open set $s \subseteq \mathbb{R} \times \mathbb{R}$ is preserved by
`planeDeriv4`. -/
theorem ContDiffOn.planeDeriv4 {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (planeDeriv4 f) s := by
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ f s) s :=
    hf.fderivWithin hs.uniqueDiffOn (m := ∞) (by simp)
  have happ : ContDiffOn ℝ ∞ (fun y ↦ fderivWithin ℝ f s y (0, 1)) s :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hd
  refine happ.congr fun y hy ↦ ?_
  rw [planeDeriv4_def, fderivWithin_of_isOpen hs hy]

/-- Smoothness on an open set $s$ is preserved by `planeDeriv33`. -/
theorem ContDiffOn.planeDeriv33 {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (planeDeriv33 f) s :=
  ContDiffOn.planeDeriv3 hs (ContDiffOn.planeDeriv3 hs hf)

/-- Smoothness on an open set $s$ is preserved by `planeDeriv34`. -/
theorem ContDiffOn.planeDeriv34 {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (planeDeriv34 f) s :=
  ContDiffOn.planeDeriv4 hs (ContDiffOn.planeDeriv3 hs hf)

/-- Smoothness on an open set $s$ is preserved by `planeDeriv43`. -/
theorem ContDiffOn.planeDeriv43 {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (planeDeriv43 f) s :=
  ContDiffOn.planeDeriv3 hs (ContDiffOn.planeDeriv4 hs hf)

/-- Smoothness on an open set $s$ is preserved by `planeDeriv44`. -/
theorem ContDiffOn.planeDeriv44 {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (planeDeriv44 f) s :=
  ContDiffOn.planeDeriv4 hs (ContDiffOn.planeDeriv4 hs hf)

/-- Global smoothness is preserved by `planeDeriv3`. -/
theorem ContDiff.planeDeriv3 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (planeDeriv3 f) :=
  contDiffOn_univ.mp (ContDiffOn.planeDeriv3 isOpen_univ hf.contDiffOn)

/-- Global smoothness is preserved by `planeDeriv4`. -/
theorem ContDiff.planeDeriv4 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (planeDeriv4 f) :=
  contDiffOn_univ.mp (ContDiffOn.planeDeriv4 isOpen_univ hf.contDiffOn)

/-- Global smoothness is preserved by `planeDeriv33`. -/
theorem ContDiff.planeDeriv33 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (planeDeriv33 f) :=
  ContDiff.planeDeriv3 (ContDiff.planeDeriv3 hf)

/-- Global smoothness is preserved by `planeDeriv34`. -/
theorem ContDiff.planeDeriv34 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (planeDeriv34 f) :=
  ContDiff.planeDeriv4 (ContDiff.planeDeriv3 hf)

/-- Global smoothness is preserved by `planeDeriv43`. -/
theorem ContDiff.planeDeriv43 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (planeDeriv43 f) :=
  ContDiff.planeDeriv3 (ContDiff.planeDeriv4 hf)

/-- Global smoothness is preserved by `planeDeriv44`. -/
theorem ContDiff.planeDeriv44 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (planeDeriv44 f) :=
  ContDiff.planeDeriv4 (ContDiff.planeDeriv4 hf)

private theorem differentiableAt_plane_of_contDiffOn {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {u : ℝ × ℝ} (hu : u ∈ s) :
    DifferentiableAt ℝ f u :=
  (hf.contDiffAt (hs.mem_nhds hu)).differentiableAt (by simp)

/-- **Schwarz's theorem on $\mathbb{R} \times \mathbb{R}$**: mixed second partials commute at every
point of an open set where $f$ is smooth. -/
theorem planeDeriv34_eq_planeDeriv43 {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {u : ℝ × ℝ} (hu : u ∈ s) :
    planeDeriv34 f u = planeDeriv43 f u := by
  have hfu : ContDiffAt ℝ ∞ f u := hf.contDiffAt (hs.mem_nhds hu)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) u :=
    (hfu.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hcomp (v w : ℝ × ℝ) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y v) u w = fderiv ℝ (fderiv ℝ f) u w v := by
    have hL := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp u hdf.hasFDerivAt
    exact DFunLike.congr_fun hL.fderiv w
  rw [planeDeriv34_apply, planeDeriv4_def, planeDeriv43_apply, planeDeriv3_def]
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (1, 0)) u (0, 1) =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (0, 1)) u (1, 0)
  rw [hcomp, hcomp]
  exact (hfu.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).isSymmSndFDerivAt (by simp) _ _

/-- Global Schwarz symmetry for smooth functions on $\mathbb{R} \times \mathbb{R}$. -/
theorem planeDeriv34_eq_planeDeriv43_univ {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (u : ℝ × ℝ) :
    planeDeriv34 f u = planeDeriv43 f u :=
  planeDeriv34_eq_planeDeriv43 isOpen_univ hf.contDiffOn (mem_univ u)

@[simp] theorem planeDeriv3_const (c : ℝ) (u : ℝ × ℝ) : planeDeriv3 (fun _ ↦ c) u = 0 := by
  simp [planeDeriv3_def]
@[simp] theorem planeDeriv4_const (c : ℝ) (u : ℝ × ℝ) : planeDeriv4 (fun _ ↦ c) u = 0 := by
  simp [planeDeriv4_def]
@[simp, grind =] theorem planeDeriv3_zero (u : ℝ × ℝ) : planeDeriv3 0 u = 0 := by
  simp [planeDeriv3_def]
@[simp, grind =] theorem planeDeriv4_zero (u : ℝ × ℝ) : planeDeriv4 0 u = 0 := by
  simp [planeDeriv4_def]

@[simp, grind =]
theorem planeDeriv3_fst (u : ℝ × ℝ) : planeDeriv3 Prod.fst u = 1 := by
  rw [planeDeriv3_def]
  change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) u (1, 0) = 1
  rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv]; rfl

@[simp, grind =]
theorem planeDeriv3_snd (u : ℝ × ℝ) : planeDeriv3 Prod.snd u = 0 := by
  rw [planeDeriv3_def]
  change fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) u (1, 0) = 0
  rw [(ContinuousLinearMap.snd ℝ ℝ ℝ).fderiv]; rfl

@[simp, grind =]
theorem planeDeriv4_fst (u : ℝ × ℝ) : planeDeriv4 Prod.fst u = 0 := by
  rw [planeDeriv4_def]
  change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) u (0, 1) = 0
  rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv]; rfl

@[simp, grind =]
theorem planeDeriv4_snd (u : ℝ × ℝ) : planeDeriv4 Prod.snd u = 1 := by
  rw [planeDeriv4_def]
  change fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) u (0, 1) = 1
  rw [(ContinuousLinearMap.snd ℝ ℝ ℝ).fderiv]; rfl

@[simp] theorem planeDeriv3_neg (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    planeDeriv3 (fun v ↦ -f v) u = -planeDeriv3 f u := by
  change fderiv ℝ (-f) u (1, 0) = -fderiv ℝ f u (1, 0); rw [fderiv_neg, neg_apply]
@[simp] theorem planeDeriv4_neg (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    planeDeriv4 (fun v ↦ -f v) u = -planeDeriv4 f u := by
  change fderiv ℝ (-f) u (0, 1) = -fderiv ℝ f u (0, 1); rw [fderiv_neg, neg_apply]
@[simp] theorem planeDeriv3_smul (c : ℝ) (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    planeDeriv3 (fun v ↦ c * f v) u = c * planeDeriv3 f u := by
  change fderiv ℝ (c • f) u (1, 0) = c * fderiv ℝ f u (1, 0); rw [fderiv_const_smul_field]; rfl
@[simp] theorem planeDeriv4_smul (c : ℝ) (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    planeDeriv4 (fun v ↦ c * f v) u = c * planeDeriv4 f u := by
  change fderiv ℝ (c • f) u (0, 1) = c * fderiv ℝ f u (0, 1); rw [fderiv_const_smul_field]; rfl

theorem planeDeriv3_add {f g : ℝ × ℝ → ℝ} {u : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    planeDeriv3 (fun v ↦ f v + g v) u = planeDeriv3 f u + planeDeriv3 g u := by
  change fderiv ℝ (f + g) u (1, 0) = _; rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]; rfl
theorem planeDeriv4_add {f g : ℝ × ℝ → ℝ} {u : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    planeDeriv4 (fun v ↦ f v + g v) u = planeDeriv4 f u + planeDeriv4 g u := by
  change fderiv ℝ (f + g) u (0, 1) = _; rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]; rfl
theorem planeDeriv3_sub {f g : ℝ × ℝ → ℝ} {u : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    planeDeriv3 (fun v ↦ f v - g v) u = planeDeriv3 f u - planeDeriv3 g u := by
  change fderiv ℝ (f - g) u (1, 0) = _; rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]; rfl
theorem planeDeriv4_sub {f g : ℝ × ℝ → ℝ} {u : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    planeDeriv4 (fun v ↦ f v - g v) u = planeDeriv4 f u - planeDeriv4 g u := by
  change fderiv ℝ (f - g) u (0, 1) = _; rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]; rfl

theorem planeDeriv3_mul {f g : ℝ × ℝ → ℝ} {u : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    planeDeriv3 (fun v ↦ f v * g v) u = planeDeriv3 f u * g u + f u * planeDeriv3 g u := by
  change fderiv ℝ (f * g) u (1, 0) = _; rw [fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, planeDeriv3_def]; ring

theorem planeDeriv4_mul {f g : ℝ × ℝ → ℝ} {u : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    planeDeriv4 (fun v ↦ f v * g v) u = planeDeriv4 f u * g u + f u * planeDeriv4 g u := by
  change fderiv ℝ (f * g) u (0, 1) = _; rw [fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, planeDeriv4_def]; ring

/-- One-dimensional `HasDerivAt` along the first coordinate $s \mapsto f(s, u_2)$. -/
theorem hasDerivAt_plane_fst {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ} (hf : DifferentiableAt ℝ f u) :
    HasDerivAt (fun s ↦ f (s, u.2)) (planeDeriv3 f u) u.1 :=
  hf.hasFDerivAt.comp_hasDerivAt u.1 ((hasDerivAt_id u.1).prodMk (hasDerivAt_const u.1 u.2))

/-- One-dimensional `HasDerivAt` along the second coordinate $t \mapsto f(u_1, t)$. -/
theorem hasDerivAt_plane_snd {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ} (hf : DifferentiableAt ℝ f u) :
    HasDerivAt (fun t ↦ f (u.1, t)) (planeDeriv4 f u) u.2 :=
  hf.hasFDerivAt.comp_hasDerivAt u.2 ((hasDerivAt_const u.2 u.1).prodMk (hasDerivAt_id u.2))

/-- Bridge between `planeDeriv3` and one-dimensional `deriv` in the first variable. -/
theorem planeDeriv3_eq_deriv {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ} (hf : DifferentiableAt ℝ f u) :
    planeDeriv3 f u = deriv (fun s ↦ f (s, u.2)) u.1 :=
  (hasDerivAt_plane_fst hf).deriv.symm

/-- Bridge between `planeDeriv4` and one-dimensional `deriv` in the second variable. -/
theorem planeDeriv4_eq_deriv {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ} (hf : DifferentiableAt ℝ f u) :
    planeDeriv4 f u = deriv (fun t ↦ f (u.1, t)) u.2 :=
  (hasDerivAt_plane_snd hf).deriv.symm

/-! ### 2. Affine Walker metric family, scalar flatness, and simplified curvature tables -/

private def planeProjCLM : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3)

@[simp]
private theorem planeProjCLM_apply (x : Fin 4 → ℝ) : planeProjCLM x = (x 2, x 3) := rfl

/-- The cylinder open set $\{x \in \mathbb{R}^4 \mid (x_3, x_4) \in U\}$ over an open subset
$U \subseteq \mathbb{R} \times \mathbb{R}$. -/
@[expose]
def affineWalkerOpen (U : Opens (ℝ × ℝ)) : Opens (Fin 4 → ℝ) :=
  ⟨{x : Fin 4 → ℝ | (x 2, x 3) ∈ U},
    U.isOpen.preimage ((continuous_apply 2).prodMk (continuous_apply 3))⟩

/-- Definitional unfolding of `affineWalkerOpen`. -/
theorem affineWalkerOpen_def (U : Opens (ℝ × ℝ)) :
    affineWalkerOpen U =
      ⟨{x : Fin 4 → ℝ | (x 2, x 3) ∈ U},
        U.isOpen.preimage ((continuous_apply 2).prodMk (continuous_apply 3))⟩ := by rfl

@[simp, grind =]
theorem mem_affineWalkerOpen_iff (U : Opens (ℝ × ℝ)) (x : Fin 4 → ℝ) :
    x ∈ affineWalkerOpen U ↔ (x 2, x 3) ∈ U := Iff.rfl

@[simp]
theorem affineWalkerOpen_top : affineWalkerOpen ⊤ = ⊤ := by
  ext x; simp

private theorem mem_affineWalkerOpen_lift {U : Opens (ℝ × ℝ)} {u : ℝ × ℝ} (hu : u ∈ U) :
    (![0, 0, u.1, u.2] : Fin 4 → ℝ) ∈ affineWalkerOpen U := by
  simpa [mem_affineWalkerOpen_iff] using hu

/-- The affine-in-$(x_1, x_2)$ Walker defining function
$a(x_1, x_2, x_3, x_4) = x_1 b(x_3, x_4) + x_2 c(x_3, x_4) + d(x_3, x_4)$. -/
def affineWalkerFun (b c d : ℝ × ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  x 0 * b (x 2, x 3) + x 1 * c (x 2, x 3) + d (x 2, x 3)

/-- Definitional unfolding of `affineWalkerFun`. -/
theorem affineWalkerFun_def (b c d : ℝ × ℝ → ℝ) :
    affineWalkerFun b c d =
      fun x : Fin 4 → ℝ ↦ x 0 * b (x 2, x 3) + x 1 * c (x 2, x 3) + d (x 2, x 3) := by rfl

@[simp, grind =]
theorem affineWalkerFun_apply (b c d : ℝ × ℝ → ℝ) (x : Fin 4 → ℝ) :
    affineWalkerFun b c d x = x 0 * b (x 2, x 3) + x 1 * c (x 2, x 3) + d (x 2, x 3) := by rfl

/-- Smoothness of `affineWalkerFun b c d` on `affineWalkerOpen U` when $b, c, d \in
C^\infty(U)$. -/
theorem contDiffOn_affineWalkerFun (U : Opens (ℝ × ℝ)) {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U) :
    ContDiffOn ℝ ∞ (affineWalkerFun b c d) (affineWalkerOpen U) := by
  have hx0 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 0) (affineWalkerOpen U) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.contDiffOn
  have hx1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1) (affineWalkerOpen U) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff.contDiffOn
  have hb' : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ b (x 2, x 3)) (affineWalkerOpen U) :=
    hb.comp planeProjCLM.contDiff.contDiffOn fun _ hx ↦ hx
  have hc' : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ c (x 2, x 3)) (affineWalkerOpen U) :=
    hc.comp planeProjCLM.contDiff.contDiffOn fun _ hx ↦ hx
  have hd' : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ d (x 2, x 3)) (affineWalkerOpen U) :=
    hd.comp planeProjCLM.contDiff.contDiffOn fun _ hx ↦ hx
  exact ((hx0.mul hb').add (hx1.mul hc')).add hd'

/-- Global smoothness of `affineWalkerFun b c d` on $\mathbb{R}^4$ when $b, c, d \in
C^\infty(\mathbb{R}^2)$. -/
theorem contDiff_affineWalkerFun {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (affineWalkerFun b c d) :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.mul
      (hb.comp planeProjCLM.contDiff)).add
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff.mul
      (hc.comp planeProjCLM.contDiff))).add
    (hd.comp planeProjCLM.contDiff)

/-- The affine Walker metric $g_a$ on `affineWalkerOpen U` associated with smooth coefficient
functions $b, c, d \in C^\infty(U)$. -/
def affineWalkerMetric (U : Opens (ℝ × ℝ)) (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := affineWalkerOpen U) :=
  walkerMetric (affineWalkerOpen U) (affineWalkerFun b c d)
    (contDiffOn_affineWalkerFun U hb hc hd)

/-- Definitional unfolding of `affineWalkerMetric`. -/
theorem affineWalkerMetric_def (U : Opens (ℝ × ℝ)) (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U) :
    affineWalkerMetric U b c d hb hc hd =
      walkerMetric (affineWalkerOpen U) (affineWalkerFun b c d)
        (contDiffOn_affineWalkerFun U hb hc hd) := by rfl

/-- The global affine Walker metric $g_a$ on $\top : \mathrm{Opens}(\mathrm{Fin}\,4 \to
\mathbb{R})$ associated with globally smooth coefficient functions $b, c, d \in
C^\infty(\mathbb{R}^2)$. -/
def affineWalkerMetricUniv (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := (⊤ : Opens (Fin 4 → ℝ))) :=
  walkerMetricUniv (affineWalkerFun b c d) (contDiff_affineWalkerFun hb hc hd)

/-- Definitional unfolding of `affineWalkerMetricUniv`. -/
theorem affineWalkerMetricUniv_def (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    affineWalkerMetricUniv b c d hb hc hd =
      walkerMetricUniv (affineWalkerFun b c d) (contDiff_affineWalkerFun hb hc hd) := by rfl

/-- Every `affineWalkerMetric` is a genuine four-dimensional Walker metric of neutral signature
$(2, 2)$ admitting the parallel null two-plane distribution `walkerNullDist`. -/
theorem isWalkerMetric_affineWalkerMetric (U : Opens (ℝ × ℝ)) (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U) :
    IsWalkerMetric (affineWalkerMetric U b c d hb hc hd) :=
  isWalkerMetric_walkerMetric (affineWalkerOpen U) (affineWalkerFun b c d)
    (contDiffOn_affineWalkerFun U hb hc hd)

/-- Every global `affineWalkerMetricUniv` is a four-dimensional Walker metric. -/
theorem isWalkerMetric_affineWalkerMetricUniv (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    IsWalkerMetric (affineWalkerMetricUniv b c d hb hc hd) :=
  isWalkerMetric_walkerMetricUniv (affineWalkerFun b c d) (contDiff_affineWalkerFun hb hc hd)

private theorem pderiv1_plane_comp {f : ℝ × ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f (x 2, x 3)) (i : Fin 4) :
    pderiv1 (fun y : Fin 4 → ℝ ↦ f (y 2, y 3)) i x =
      match i.val with
      | 2 => planeDeriv3 f (x 2, x 3)
      | 3 => planeDeriv4 f (x 2, x 3)
      | _ => 0 := by
  rw [pderiv1_def]
  change fderiv ℝ (f ∘ planeProjCLM) x (Pi.single i 1) = _
  rw [(hf.hasFDerivAt.comp x planeProjCLM.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_
  · have h0 : planeProjCLM (Pi.single 0 1) = 0 := by ext <;> simp [planeProjCLM]
    rw [h0, map_zero]; rfl
  · have h1 : planeProjCLM (Pi.single 1 1) = 0 := by ext <;> simp [planeProjCLM]
    rw [h1, map_zero]; rfl
  · have h2 : planeProjCLM (Pi.single 2 1) = (1, 0) := by ext <;> simp [planeProjCLM]
    rw [h2]; rfl
  · have h3 : planeProjCLM (Pi.single 3 1) = (0, 1) := by ext <;> simp [planeProjCLM]
    rw [h3]; rfl

private theorem diffAt_add {f g : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ f y + g y) x := hf.add hg

private theorem diffAt_mul {f g : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ f y * g y) x := hf.mul hg

/-- First partial derivatives of `affineWalkerFun b c d` at any point $x \in
\mathrm{affineWalkerOpen}\,U$. -/
theorem pderiv1_affineWalkerFun {U : Opens (ℝ × ℝ)} {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    {x : Fin 4 → ℝ} (hx : x ∈ affineWalkerOpen U) :
    pderiv1 (affineWalkerFun b c d) 0 x = b (x 2, x 3) ∧
      pderiv1 (affineWalkerFun b c d) 1 x = c (x 2, x 3) ∧
      pderiv1 (affineWalkerFun b c d) 2 x =
        affineWalkerFun (planeDeriv3 b) (planeDeriv3 c) (planeDeriv3 d) x ∧
      pderiv1 (affineWalkerFun b c d) 3 x =
        affineWalkerFun (planeDeriv4 b) (planeDeriv4 c) (planeDeriv4 d) x := by
  have hbu := differentiableAt_plane_of_contDiffOn U.isOpen hb hx
  have hcu := differentiableAt_plane_of_contDiffOn U.isOpen hc hx
  have hdu := differentiableAt_plane_of_contDiffOn U.isOpen hd hx
  have hdb : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ b (y 2, y 3)) x :=
    hbu.comp x planeProjCLM.differentiableAt
  have hdc : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ c (y 2, y 3)) x :=
    hcu.comp x planeProjCLM.differentiableAt
  have hdd : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ d (y 2, y 3)) x :=
    hdu.comp x planeProjCLM.differentiableAt
  have hx0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt
  have hx1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt
  have step (i : Fin 4) :
      pderiv1 (affineWalkerFun b c d) i x =
        pderiv1 (fun y : Fin 4 → ℝ ↦ y 0) i x * b (x 2, x 3) +
          x 0 * pderiv1 (fun y : Fin 4 → ℝ ↦ b (y 2, y 3)) i x +
          (pderiv1 (fun y : Fin 4 → ℝ ↦ y 1) i x * c (x 2, x 3) +
            x 1 * pderiv1 (fun y : Fin 4 → ℝ ↦ c (y 2, y 3)) i x) +
          pderiv1 (fun y : Fin 4 → ℝ ↦ d (y 2, y 3)) i x := by
    change pderiv1 (fun y ↦ (y 0 * b (y 2, y 3) + y 1 * c (y 2, y 3)) + d (y 2, y 3)) i x = _
    rw [pderiv1_add (diffAt_add (diffAt_mul hx0 hdb) (diffAt_mul hx1 hdc)) hdd i,
      pderiv1_add (diffAt_mul hx0 hdb) (diffAt_mul hx1 hdc) i,
      pderiv1_mul hx0 hdb i, pderiv1_mul hx1 hdc i]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [step 0, pderiv1_coord_self, pderiv1_coord_ne (by decide),
      pderiv1_plane_comp hbu 0, pderiv1_plane_comp hcu 0, pderiv1_plane_comp hdu 0]
    change (1 : ℝ) * b (x 2, x 3) + x 0 * 0 + (0 * c (x 2, x 3) + x 1 * 0) + 0 = _; ring
  · rw [step 1, pderiv1_coord_ne (by decide), pderiv1_coord_self,
      pderiv1_plane_comp hbu 1, pderiv1_plane_comp hcu 1, pderiv1_plane_comp hdu 1]
    change (0 : ℝ) * b (x 2, x 3) + x 0 * 0 + (1 * c (x 2, x 3) + x 1 * 0) + 0 = _; ring
  · rw [step 2, pderiv1_coord_ne (by decide), pderiv1_coord_ne (by decide),
      pderiv1_plane_comp hbu 2, pderiv1_plane_comp hcu 2, pderiv1_plane_comp hdu 2,
      affineWalkerFun_apply]
    change (0 : ℝ) * b (x 2, x 3) + x 0 * planeDeriv3 b (x 2, x 3) +
        (0 * c (x 2, x 3) + x 1 * planeDeriv3 c (x 2, x 3)) + planeDeriv3 d (x 2, x 3) = _
    ring
  · rw [step 3, pderiv1_coord_ne (by decide), pderiv1_coord_ne (by decide),
      pderiv1_plane_comp hbu 3, pderiv1_plane_comp hcu 3, pderiv1_plane_comp hdu 3,
      affineWalkerFun_apply]
    change (0 : ℝ) * b (x 2, x 3) + x 0 * planeDeriv4 b (x 2, x 3) +
        (0 * c (x 2, x 3) + x 1 * planeDeriv4 c (x 2, x 3)) + planeDeriv4 d (x 2, x 3) = _
    ring

/-- Second partial derivatives of `affineWalkerFun b c d` at any $x \in \mathrm{affineWalkerOpen}\,
U$. -/
theorem pderiv2_affineWalkerFun {U : Opens (ℝ × ℝ)} {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    {x : Fin 4 → ℝ} (hx : x ∈ affineWalkerOpen U) :
    pderiv2 (affineWalkerFun b c d) 0 0 x = 0 ∧
      pderiv2 (affineWalkerFun b c d) 0 1 x = 0 ∧
      pderiv2 (affineWalkerFun b c d) 1 1 x = 0 ∧
      pderiv2 (affineWalkerFun b c d) 0 2 x = planeDeriv3 b (x 2, x 3) ∧
      pderiv2 (affineWalkerFun b c d) 0 3 x = planeDeriv4 b (x 2, x 3) ∧
      pderiv2 (affineWalkerFun b c d) 1 2 x = planeDeriv3 c (x 2, x 3) ∧
      pderiv2 (affineWalkerFun b c d) 1 3 x = planeDeriv4 c (x 2, x 3) ∧
      pderiv2 (affineWalkerFun b c d) 2 2 x =
        affineWalkerFun (planeDeriv33 b) (planeDeriv33 c) (planeDeriv33 d) x ∧
      pderiv2 (affineWalkerFun b c d) 2 3 x =
        affineWalkerFun (planeDeriv34 b) (planeDeriv34 c) (planeDeriv34 d) x ∧
      pderiv2 (affineWalkerFun b c d) 3 3 x =
        affineWalkerFun (planeDeriv44 b) (planeDeriv44 c) (planeDeriv44 d) x := by
  have hnhds := (affineWalkerOpen U).isOpen.mem_nhds hx
  have hev0 : pderiv1 (affineWalkerFun b c d) 0 =ᶠ[𝓝 x] fun y ↦ b (y 2, y 3) := by
    filter_upwards [hnhds] with y hy using (pderiv1_affineWalkerFun hb hc hd hy).1
  have hev1 : pderiv1 (affineWalkerFun b c d) 1 =ᶠ[𝓝 x] fun y ↦ c (y 2, y 3) := by
    filter_upwards [hnhds] with y hy using (pderiv1_affineWalkerFun hb hc hd hy).2.1
  have hev2 : pderiv1 (affineWalkerFun b c d) 2 =ᶠ[𝓝 x]
      affineWalkerFun (planeDeriv3 b) (planeDeriv3 c) (planeDeriv3 d) := by
    filter_upwards [hnhds] with y hy using (pderiv1_affineWalkerFun hb hc hd hy).2.2.1
  have hev3 : pderiv1 (affineWalkerFun b c d) 3 =ᶠ[𝓝 x]
      affineWalkerFun (planeDeriv4 b) (planeDeriv4 c) (planeDeriv4 d) := by
    filter_upwards [hnhds] with y hy using (pderiv1_affineWalkerFun hb hc hd hy).2.2.2
  have hbu := differentiableAt_plane_of_contDiffOn U.isOpen hb hx
  have hcu := differentiableAt_plane_of_contDiffOn U.isOpen hc hx
  have hd3 := pderiv1_affineWalkerFun (ContDiffOn.planeDeriv3 U.isOpen hb)
    (ContDiffOn.planeDeriv3 U.isOpen hc) (ContDiffOn.planeDeriv3 U.isOpen hd) hx
  have hd4 := pderiv1_affineWalkerFun (ContDiffOn.planeDeriv4 U.isOpen hb)
    (ContDiffOn.planeDeriv4 U.isOpen hc) (ContDiffOn.planeDeriv4 U.isOpen hd) hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pderiv2_apply, pderiv1_congr_of_eventuallyEq hev0, pderiv1_plane_comp hbu 0]; rfl
  · rw [pderiv2_apply, pderiv1_congr_of_eventuallyEq hev0, pderiv1_plane_comp hbu 1]; rfl
  · rw [pderiv2_apply, pderiv1_congr_of_eventuallyEq hev1, pderiv1_plane_comp hcu 1]; rfl
  · rw [pderiv2_apply, pderiv1_congr_of_eventuallyEq hev0, pderiv1_plane_comp hbu 2]; rfl
  · rw [pderiv2_apply, pderiv1_congr_of_eventuallyEq hev0, pderiv1_plane_comp hbu 3]; rfl
  · rw [pderiv2_apply, pderiv1_congr_of_eventuallyEq hev1, pderiv1_plane_comp hcu 2]; rfl
  · rw [pderiv2_apply, pderiv1_congr_of_eventuallyEq hev1, pderiv1_plane_comp hcu 3]; rfl
  · rw [pderiv2_apply, pderiv1_congr_of_eventuallyEq hev2, hd3.2.2.1]; rfl
  · rw [pderiv2_apply, pderiv1_congr_of_eventuallyEq hev2, hd3.2.2.2]; rfl
  · rw [pderiv2_apply, pderiv1_congr_of_eventuallyEq hev3, hd4.2.2.2]; rfl

private theorem pderiv3_affineWalkerFun_aux {U : Opens (ℝ × ℝ)} {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    {x : Fin 4 → ℝ} (hx : x ∈ affineWalkerOpen U) :
    (∀ k : Fin 4, pderiv3 (affineWalkerFun b c d) 0 0 k x = 0) ∧
      (∀ k : Fin 4, pderiv3 (affineWalkerFun b c d) 0 1 k x = 0) ∧
      (∀ k : Fin 4, pderiv3 (affineWalkerFun b c d) 1 1 k x = 0) ∧
      pderiv3 (affineWalkerFun b c d) 0 2 0 x = 0 ∧
      pderiv3 (affineWalkerFun b c d) 0 2 1 x = 0 ∧
      pderiv3 (affineWalkerFun b c d) 0 2 2 x = planeDeriv33 b (x 2, x 3) ∧
      pderiv3 (affineWalkerFun b c d) 0 2 3 x = planeDeriv34 b (x 2, x 3) ∧
      pderiv3 (affineWalkerFun b c d) 0 3 0 x = 0 ∧
      pderiv3 (affineWalkerFun b c d) 0 3 1 x = 0 ∧
      pderiv3 (affineWalkerFun b c d) 0 3 2 x = planeDeriv34 b (x 2, x 3) ∧
      pderiv3 (affineWalkerFun b c d) 0 3 3 x = planeDeriv44 b (x 2, x 3) ∧
      pderiv3 (affineWalkerFun b c d) 1 2 0 x = 0 ∧
      pderiv3 (affineWalkerFun b c d) 1 2 1 x = 0 ∧
      pderiv3 (affineWalkerFun b c d) 1 2 2 x = planeDeriv33 c (x 2, x 3) ∧
      pderiv3 (affineWalkerFun b c d) 1 2 3 x = planeDeriv34 c (x 2, x 3) ∧
      pderiv3 (affineWalkerFun b c d) 1 3 0 x = 0 ∧
      pderiv3 (affineWalkerFun b c d) 1 3 1 x = 0 ∧
      pderiv3 (affineWalkerFun b c d) 1 3 2 x = planeDeriv34 c (x 2, x 3) ∧
      pderiv3 (affineWalkerFun b c d) 1 3 3 x = planeDeriv44 c (x 2, x 3) := by
  have hnhds := (affineWalkerOpen U).isOpen.mem_nhds hx
  have hev00 : pderiv2 (affineWalkerFun b c d) 0 0 =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hnhds] with y hy using (pderiv2_affineWalkerFun hb hc hd hy).1
  have hev01 : pderiv2 (affineWalkerFun b c d) 0 1 =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hnhds] with y hy using (pderiv2_affineWalkerFun hb hc hd hy).2.1
  have hev11 : pderiv2 (affineWalkerFun b c d) 1 1 =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hnhds] with y hy using (pderiv2_affineWalkerFun hb hc hd hy).2.2.1
  have hev02 : pderiv2 (affineWalkerFun b c d) 0 2 =ᶠ[𝓝 x] fun y ↦ planeDeriv3 b (y 2, y 3) := by
    filter_upwards [hnhds] with y hy using (pderiv2_affineWalkerFun hb hc hd hy).2.2.2.1
  have hev03 : pderiv2 (affineWalkerFun b c d) 0 3 =ᶠ[𝓝 x] fun y ↦ planeDeriv4 b (y 2, y 3) := by
    filter_upwards [hnhds] with y hy using (pderiv2_affineWalkerFun hb hc hd hy).2.2.2.2.1
  have hev12 : pderiv2 (affineWalkerFun b c d) 1 2 =ᶠ[𝓝 x] fun y ↦ planeDeriv3 c (y 2, y 3) := by
    filter_upwards [hnhds] with y hy using (pderiv2_affineWalkerFun hb hc hd hy).2.2.2.2.2.1
  have hev13 : pderiv2 (affineWalkerFun b c d) 1 3 =ᶠ[𝓝 x] fun y ↦ planeDeriv4 c (y 2, y 3) := by
    filter_upwards [hnhds] with y hy using (pderiv2_affineWalkerFun hb hc hd hy).2.2.2.2.2.2.1
  have hdb3 := differentiableAt_plane_of_contDiffOn U.isOpen (ContDiffOn.planeDeriv3 U.isOpen hb) hx
  have hdb4 := differentiableAt_plane_of_contDiffOn U.isOpen (ContDiffOn.planeDeriv4 U.isOpen hb) hx
  have hdc3 := differentiableAt_plane_of_contDiffOn U.isOpen (ContDiffOn.planeDeriv3 U.isOpen hc) hx
  have hdc4 := differentiableAt_plane_of_contDiffOn U.isOpen (ContDiffOn.planeDeriv4 U.isOpen hc) hx
  refine ⟨fun k ↦ by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev00, pderiv1_const],
    fun k ↦ by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev01, pderiv1_const],
    fun k ↦ by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev11, pderiv1_const],
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev02, pderiv1_plane_comp hdb3 0]; rfl,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev02, pderiv1_plane_comp hdb3 1]; rfl,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev02, pderiv1_plane_comp hdb3 2]; rfl,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev02, pderiv1_plane_comp hdb3 3]; rfl,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev03, pderiv1_plane_comp hdb4 0]; rfl,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev03, pderiv1_plane_comp hdb4 1]; rfl,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev03, pderiv1_plane_comp hdb4 2]
       exact (planeDeriv34_eq_planeDeriv43 U.isOpen hb hx).symm,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev03, pderiv1_plane_comp hdb4 3]; rfl,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev12, pderiv1_plane_comp hdc3 0]; rfl,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev12, pderiv1_plane_comp hdc3 1]; rfl,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev12, pderiv1_plane_comp hdc3 2]; rfl,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev12, pderiv1_plane_comp hdc3 3]; rfl,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev13, pderiv1_plane_comp hdc4 0]; rfl,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev13, pderiv1_plane_comp hdc4 1]; rfl,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev13, pderiv1_plane_comp hdc4 2]
       exact (planeDeriv34_eq_planeDeriv43 U.isOpen hc hx).symm,
    by rw [pderiv3_apply, pderiv1_congr_of_eventuallyEq hev13, pderiv1_plane_comp hdc4 3]; rfl⟩

/-- **Vanishing scalar curvature of `affineWalkerMetric`**: $\tau = 0$ identically on
`affineWalkerOpen U`. -/
@[simp]
theorem scalarCurvature_affineWalkerMetric (U : Opens (ℝ × ℝ)) (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    (x : affineWalkerOpen U) :
    (affineWalkerMetric U b c d hb hc hd).scalarCurvature
        (affineWalkerMetric U b c d hb hc hd).leviCivitaConnection x = 0 := by
  rw [affineWalkerMetric_def, scalarCurvature_walkerMetric,
    (pderiv2_affineWalkerFun hb hc hd x.2).1, (pderiv2_affineWalkerFun hb hc hd x.2).2.2.1,
    add_zero]

/-- **Vanishing scalar curvature of `affineWalkerMetricUniv`**. -/
@[simp]
theorem scalarCurvature_affineWalkerMetricUniv (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (x : (⊤ : Opens (Fin 4 → ℝ))) :
    (affineWalkerMetricUniv b c d hb hc hd).scalarCurvature
        (affineWalkerMetricUniv b c d hb hc hd).leviCivitaConnection x = 0 := by
  have hx : x.1 ∈ affineWalkerOpen ⊤ := mem_affineWalkerOpen_iff ⊤ x.1 |>.mpr trivial
  rw [affineWalkerMetricUniv_def, walkerMetricUniv_def, scalarCurvature_walkerMetric,
    (pderiv2_affineWalkerFun hb.contDiffOn hc.contDiffOn hd.contDiffOn hx).1,
    (pderiv2_affineWalkerFun hb.contDiffOn hc.contDiffOn hd.contDiffOn hx).2.2.1,
    add_zero]

/-- Every `affineWalkerMetric` is scalar-flat. -/
theorem isScalarFlat_affineWalkerMetric (U : Opens (ℝ × ℝ)) (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U) :
    (affineWalkerMetric U b c d hb hc hd).IsScalarFlat
      (affineWalkerMetric U b c d hb hc hd).leviCivitaConnection :=
  ((affineWalkerMetric U b c d hb hc hd).isScalarFlat_iff _).mpr
    (scalarCurvature_affineWalkerMetric U b c d hb hc hd)

/-- Every global `affineWalkerMetricUniv` is scalar-flat. -/
theorem isScalarFlat_affineWalkerMetricUniv (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    (affineWalkerMetricUniv b c d hb hc hd).IsScalarFlat
      (affineWalkerMetricUniv b c d hb hc hd).leviCivitaConnection :=
  ((affineWalkerMetricUniv b c d hb hc hd).isScalarFlat_iff _).mpr
    (scalarCurvature_affineWalkerMetricUniv b c d hb hc hd)

/-- **Class $\mathcal{C}$ membership**: every `affineWalkerMetric` has constant (zero) scalar
curvature. -/
theorem hasConstScalarCurvature_affineWalkerMetric (U : Opens (ℝ × ℝ)) (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U) :
    HasConstScalarCurvature (affineWalkerMetric U b c d hb hc hd) :=
  hasConstScalarCurvature_of_isScalarFlat (isScalarFlat_affineWalkerMetric U b c d hb hc hd)

/-- Every global `affineWalkerMetricUniv` belongs to Gray's class $\mathcal{C}$. -/
theorem hasConstScalarCurvature_affineWalkerMetricUniv (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    HasConstScalarCurvature (affineWalkerMetricUniv b c d hb hc hd) :=
  hasConstScalarCurvature_of_isScalarFlat (isScalarFlat_affineWalkerMetricUniv b c d hb hc hd)

/-- Vanishing of `walkerRicciEntry` for `affineWalkerFun b c d` whenever either index lies in
$\{0, 1\}$. -/
theorem walkerRicciEntry_affineWalkerFun_of_lt {U : Opens (ℝ × ℝ)} {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    {x : Fin 4 → ℝ} (hx : x ∈ affineWalkerOpen U) {i j : Fin 4}
    (h : i.val < 2 ∨ j.val < 2) :
    walkerRicciEntry (affineWalkerFun b c d) x i j = 0 := by
  let p : affineWalkerOpen U := ⟨x, hx⟩
  let ha := contDiffOn_affineWalkerFun U hb hc hd
  obtain ⟨h00, h01, h11, _⟩ := pderiv2_affineWalkerFun hb hc hd hx
  have hlt : ∀ a0 a1 : Fin 4, a0.val < 2 ∨ a1.val < 2 →
      walkerRicciEntry (affineWalkerFun b c d) x a0 a1 = 0 := by
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> intro h <;> (try omega)
    · rw [← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p, ricciTensor_0_0]
    · rw [← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p, ricciTensor_0_1]
    · rw [← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p, ricciTensor_0_2]
      change (1 / 2) * pderiv2 (affineWalkerFun b c d) 0 0 x = 0; rw [h00, mul_zero]
    · rw [← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p, ricciTensor_0_3]
      change (1 / 2) * pderiv2 (affineWalkerFun b c d) 0 1 x = 0; rw [h01, mul_zero]
    · rw [walkerRicciEntry_comm, ← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p,
        ricciTensor_0_1]
    · rw [← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p, ricciTensor_1_1]
    · rw [← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p, ricciTensor_1_2]
      change (1 / 2) * pderiv2 (affineWalkerFun b c d) 0 1 x = 0; rw [h01, mul_zero]
    · rw [← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p, ricciTensor_1_3]
      change (1 / 2) * pderiv2 (affineWalkerFun b c d) 1 1 x = 0; rw [h11, mul_zero]
    · rw [walkerRicciEntry_comm, ← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p,
        ricciTensor_0_2]
      change (1 / 2) * pderiv2 (affineWalkerFun b c d) 0 0 x = 0; rw [h00, mul_zero]
    · rw [walkerRicciEntry_comm, ← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p,
        ricciTensor_1_2]
      change (1 / 2) * pderiv2 (affineWalkerFun b c d) 0 1 x = 0; rw [h01, mul_zero]
    · rw [walkerRicciEntry_comm, ← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p,
        ricciTensor_0_3]
      change (1 / 2) * pderiv2 (affineWalkerFun b c d) 0 1 x = 0; rw [h01, mul_zero]
    · rw [walkerRicciEntry_comm, ← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p,
        ricciTensor_1_3]
      change (1 / 2) * pderiv2 (affineWalkerFun b c d) 1 1 x = 0; rw [h11, mul_zero]
  exact hlt i j h

/-- Simplified non-vanishing block $\rho_{33}, \rho_{34}, \rho_{44}$ of `walkerRicciEntry` for
`affineWalkerFun b c d` on `affineWalkerOpen U`. -/
theorem walkerRicciEntry_affineWalkerFun_block {U : Opens (ℝ × ℝ)} {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    {x : Fin 4 → ℝ} (hx : x ∈ affineWalkerOpen U) :
    walkerRicciEntry (affineWalkerFun b c d) x 2 2 =
        (1 / 2) * (c (x 2, x 3) ^ 2 - 2 * planeDeriv4 c (x 2, x 3)) ∧
      walkerRicciEntry (affineWalkerFun b c d) x 2 3 =
        (1 / 2) * (-b (x 2, x 3) * c (x 2, x 3) + planeDeriv4 b (x 2, x 3) +
          planeDeriv3 c (x 2, x 3)) ∧
      walkerRicciEntry (affineWalkerFun b c d) x 3 3 =
        (1 / 2) * (b (x 2, x 3) ^ 2 - 2 * planeDeriv3 b (x 2, x 3)) := by
  let p : affineWalkerOpen U := ⟨x, hx⟩
  let ha := contDiffOn_affineWalkerFun U hb hc hd
  obtain ⟨hp0, hp1, _⟩ := pderiv1_affineWalkerFun hb hc hd hx
  obtain ⟨h00, _, h11, h02, h03, h12, h13, _⟩ := pderiv2_affineWalkerFun hb hc hd hx
  refine ⟨?_, ?_, ?_⟩
  · rw [← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p, ricciTensor_2_2]
    change (1 / 2) * (pderiv1 (affineWalkerFun b c d) 1 x ^ 2 +
        affineWalkerFun b c d x * pderiv2 (affineWalkerFun b c d) 0 0 x +
        affineWalkerFun b c d x * pderiv2 (affineWalkerFun b c d) 1 1 x -
        2 * pderiv2 (affineWalkerFun b c d) 1 3 x) = _
    rw [hp1, h00, h11, h13]; ring
  · rw [← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p, ricciTensor_2_3]
    change (1 / 2) * (-pderiv1 (affineWalkerFun b c d) 0 x * pderiv1 (affineWalkerFun b c d) 1 x +
        pderiv2 (affineWalkerFun b c d) 0 3 x + pderiv2 (affineWalkerFun b c d) 1 2 x) = _
    rw [hp0, hp1, h03, h12]
  · rw [← ricciTensor_walkerMetric_coordField (affineWalkerOpen U) _ ha p, ricciTensor_3_3]
    change (1 / 2) * (pderiv1 (affineWalkerFun b c d) 0 x ^ 2 +
        affineWalkerFun b c d x * pderiv2 (affineWalkerFun b c d) 0 0 x -
        2 * pderiv2 (affineWalkerFun b c d) 0 2 x +
        affineWalkerFun b c d x * pderiv2 (affineWalkerFun b c d) 1 1 x) = _
    rw [hp0, h00, h02, h11]; ring

private theorem val_0 : (0 : Fin 4).val = 0 := rfl
private theorem val_1 : (1 : Fin 4).val = 1 := rfl
private theorem val_2 : (2 : Fin 4).val = 2 := rfl
private theorem val_3 : (3 : Fin 4).val = 3 := rfl

/-- **Vanishing of `walkerDerivRicciEntry` outside $\{2, 3\}^3$**: for the affine Walker family,
$(\nabla_{\partial_i} \rho)_{jk} = 0$ whenever $i < 2$, $j < 2$, or $k < 2$. -/
theorem walkerDerivRicciEntry_affineWalkerFun_of_lt {U : Opens (ℝ × ℝ)} {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    {x : Fin 4 → ℝ} (hx : x ∈ affineWalkerOpen U) {i j k : Fin 4}
    (h : i.val < 2 ∨ j.val < 2 ∨ k.val < 2) :
    walkerDerivRicciEntry (affineWalkerFun b c d) x i j k = 0 := by
  obtain ⟨h00, h01, h11, _⟩ := pderiv2_affineWalkerFun hb hc hd hx
  obtain ⟨h3_00, h3_01, h3_11, h020, h021, _, _, h030, h031, _, _, h120, h121, _, _, h130, h131,
    _, _⟩ := pderiv3_affineWalkerFun_aux hb hc hd hx
  have hlt : ∀ a0 a1 a2 : Fin 4, a0.val < 2 ∨ a1.val < 2 ∨ a2.val < 2 →
      walkerDerivRicciEntry (affineWalkerFun b c d) x a0 a1 a2 = 0 := by
    (refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> intro h' <;> (try omega)) <;>
    simp only [walkerDerivRicciEntry_def, walkerEvalSym7_def, val_0, val_1, val_2, val_3,
      h00, h01, h11, h3_00, h3_01, h3_11, h020, h021, h030, h031, h120, h121, h130, h131,
      mul_zero, add_zero, sub_zero]
  exact hlt i j k h

/-- Simplified formula for $(\nabla_{\partial_3} \rho)_{33}$ on the affine Walker family. -/
theorem walkerDerivRicciEntry_affineWalkerFun_2_2_2 {U : Opens (ℝ × ℝ)} {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    {x : Fin 4 → ℝ} (hx : x ∈ affineWalkerOpen U) :
    walkerDerivRicciEntry (affineWalkerFun b c d) x 2 2 2 =
      (1 / 2) * (3 * c (x 2, x 3) * planeDeriv3 c (x 2, x 3) -
        2 * planeDeriv34 c (x 2, x 3) -
        2 * b (x 2, x 3) * planeDeriv4 c (x 2, x 3) +
        planeDeriv4 b (x 2, x 3) * c (x 2, x 3)) := by
  obtain ⟨hp0, hp1, _⟩ := pderiv1_affineWalkerFun hb hc hd hx
  obtain ⟨_, h01, h11, _, h03, h12, h13, _⟩ := pderiv2_affineWalkerFun hb hc hd hx
  obtain ⟨h3_00, _, h3_11, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h132, _⟩ :=
    pderiv3_affineWalkerFun_aux hb hc hd hx
  simp only [walkerDerivRicciEntry_def, walkerEvalSym7_def, val_2,
    hp0, hp1, h01, h11, h03, h12, h13, h3_00 2, h3_11 2, h132]
  ring

/-- Simplified formula for $(\nabla_{\partial_3} \rho)_{34}$ on the affine Walker family. -/
theorem walkerDerivRicciEntry_affineWalkerFun_2_2_3 {U : Opens (ℝ × ℝ)} {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    {x : Fin 4 → ℝ} (hx : x ∈ affineWalkerOpen U) :
    walkerDerivRicciEntry (affineWalkerFun b c d) x 2 2 3 =
      -(1 / 4) * (4 * c (x 2, x 3) * planeDeriv3 b (x 2, x 3) +
        b (x 2, x 3) * planeDeriv3 c (x 2, x 3) -
        2 * planeDeriv34 b (x 2, x 3) -
        2 * planeDeriv33 c (x 2, x 3) -
        b (x 2, x 3) * planeDeriv4 b (x 2, x 3)) := by
  obtain ⟨hp0, hp1, _⟩ := pderiv1_affineWalkerFun hb hc hd hx
  obtain ⟨h00, h01, h11, h02, h03, h12, _⟩ := pderiv2_affineWalkerFun hb hc hd hx
  obtain ⟨_, _, _, _, _, _, _, _, _, h032, _, _, _, h122, _⟩ :=
    pderiv3_affineWalkerFun_aux hb hc hd hx
  simp only [walkerDerivRicciEntry_def, walkerEvalSym7_def, val_2, val_3,
    hp0, hp1, h00, h01, h11, h02, h03, h12, h032, h122]
  ring

/-- Simplified formula for $(\nabla_{\partial_3} \rho)_{44}$ on the affine Walker family. -/
theorem walkerDerivRicciEntry_affineWalkerFun_2_3_3 {U : Opens (ℝ × ℝ)} {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    {x : Fin 4 → ℝ} (hx : x ∈ affineWalkerOpen U) :
    walkerDerivRicciEntry (affineWalkerFun b c d) x 2 3 3 =
      b (x 2, x 3) * planeDeriv3 b (x 2, x 3) - planeDeriv33 b (x 2, x 3) := by
  obtain ⟨hp0, _⟩ := pderiv1_affineWalkerFun hb hc hd hx
  obtain ⟨h00, h01, _, h02, _⟩ := pderiv2_affineWalkerFun hb hc hd hx
  obtain ⟨h3_00, _, h3_11, _, _, h022, _⟩ := pderiv3_affineWalkerFun_aux hb hc hd hx
  simp only [walkerDerivRicciEntry_def, walkerEvalSym7_def, val_2, val_3,
    hp0, h00, h01, h02, h3_00 2, h3_11 2, h022]
  ring

/-- Simplified formula for $(\nabla_{\partial_4} \rho)_{33}$ on the affine Walker family. -/
theorem walkerDerivRicciEntry_affineWalkerFun_3_2_2 {U : Opens (ℝ × ℝ)} {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    {x : Fin 4 → ℝ} (hx : x ∈ affineWalkerOpen U) :
    walkerDerivRicciEntry (affineWalkerFun b c d) x 3 2 2 =
      c (x 2, x 3) * planeDeriv4 c (x 2, x 3) - planeDeriv44 c (x 2, x 3) := by
  obtain ⟨_, hp1, _⟩ := pderiv1_affineWalkerFun hb hc hd hx
  obtain ⟨_, h01, h11, _, _, _, h13, _⟩ := pderiv2_affineWalkerFun hb hc hd hx
  obtain ⟨h3_00, _, h3_11, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h133⟩ :=
    pderiv3_affineWalkerFun_aux hb hc hd hx
  simp only [walkerDerivRicciEntry_def, walkerEvalSym7_def, val_2, val_3,
    hp1, h01, h11, h13, h3_00 3, h3_11 3, h133]
  ring

/-- Simplified formula for $(\nabla_{\partial_4} \rho)_{34}$ on the affine Walker family. -/
theorem walkerDerivRicciEntry_affineWalkerFun_3_2_3 {U : Opens (ℝ × ℝ)} {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    {x : Fin 4 → ℝ} (hx : x ∈ affineWalkerOpen U) :
    walkerDerivRicciEntry (affineWalkerFun b c d) x 3 2 3 =
      -(1 / 4) * (c (x 2, x 3) * planeDeriv4 b (x 2, x 3) +
        4 * b (x 2, x 3) * planeDeriv4 c (x 2, x 3) -
        2 * planeDeriv44 b (x 2, x 3) -
        2 * planeDeriv34 c (x 2, x 3) -
        c (x 2, x 3) * planeDeriv3 c (x 2, x 3)) := by
  obtain ⟨hp0, hp1, _⟩ := pderiv1_affineWalkerFun hb hc hd hx
  obtain ⟨h00, h01, h11, _, h03, h12, h13, _⟩ := pderiv2_affineWalkerFun hb hc hd hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h033, _, _, _, h123, _⟩ :=
    pderiv3_affineWalkerFun_aux hb hc hd hx
  simp only [walkerDerivRicciEntry_def, walkerEvalSym7_def, val_2, val_3,
    hp0, hp1, h00, h01, h11, h03, h12, h13, h033, h123]
  ring

/-- Simplified formula for $(\nabla_{\partial_4} \rho)_{44}$ on the affine Walker family. -/
theorem walkerDerivRicciEntry_affineWalkerFun_3_3_3 {U : Opens (ℝ × ℝ)} {b c d : ℝ × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    {x : Fin 4 → ℝ} (hx : x ∈ affineWalkerOpen U) :
    walkerDerivRicciEntry (affineWalkerFun b c d) x 3 3 3 =
      (1 / 2) * (3 * b (x 2, x 3) * planeDeriv4 b (x 2, x 3) -
        2 * planeDeriv34 b (x 2, x 3) +
        b (x 2, x 3) * planeDeriv3 c (x 2, x 3) -
        2 * c (x 2, x 3) * planeDeriv3 b (x 2, x 3)) := by
  obtain ⟨hp0, hp1, _⟩ := pderiv1_affineWalkerFun hb hc hd hx
  obtain ⟨h00, h01, _, h02, h03, h12, _⟩ := pderiv2_affineWalkerFun hb hc hd hx
  obtain ⟨h3_00, _, h3_11, _, _, _, h023, _⟩ := pderiv3_affineWalkerFun_aux hb hc hd hx
  simp only [walkerDerivRicciEntry_def, walkerEvalSym7_def, val_3,
    hp0, hp1, h00, h01, h02, h03, h12, h3_00 3, h3_11 3, h023]
  ring

/-! ### 3. Einstein affine Walker metrics and rational Einstein family -/

/-- **Einstein characterization of affine Walker metrics (Class $\mathcal{E}$)**:
`affineWalkerMetric U b c d hb hc hd` is Einstein if and only if on $U$ the coefficient functions
$b$ and $c$ satisfy $b_3 = \frac{1}{2} b^2$, $c_4 = \frac{1}{2} c^2$, and $b_4 + c_3 = b c$. -/
theorem isEinsteinMetric_affineWalkerMetric_iff (U : Opens (ℝ × ℝ)) (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U) :
    IsEinsteinMetric (affineWalkerMetric U b c d hb hc hd) ↔
      ∀ u ∈ U,
        planeDeriv3 b u = (1 / 2) * b u ^ 2 ∧
        planeDeriv4 c u = (1 / 2) * c u ^ 2 ∧
        planeDeriv4 b u + planeDeriv3 c u = b u * c u := by
  rw [affineWalkerMetric_def, isEinsteinMetric_walkerMetric_iff]
  constructor
  · intro h u hu
    obtain ⟨_, _, h22, h23, h33⟩ := h ![0, 0, u.1, u.2] (mem_affineWalkerOpen_lift hu)
    obtain ⟨hp0, hp1, _⟩ := pderiv1_affineWalkerFun hb hc hd (mem_affineWalkerOpen_lift hu)
    obtain ⟨h00, _, h11, h02, h03, h12, h13, _⟩ :=
      pderiv2_affineWalkerFun hb hc hd (mem_affineWalkerOpen_lift hu)
    have hx2 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 2 = u.1 := rfl
    have hx3 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 3 = u.2 := rfl
    rw [hp1, h00, h11, h13, hx2, hx3] at h22
    rw [hp0, hp1, h03, h12, hx2, hx3] at h23
    rw [hp0, h00, h11, h02, hx2, hx3] at h33
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro h x hx
    obtain ⟨hb3, hc4, hbc⟩ := h (x 2, x 3) hx
    obtain ⟨hp0, hp1, _⟩ := pderiv1_affineWalkerFun hb hc hd hx
    obtain ⟨h00, h01, h11, h02, h03, h12, h13, _⟩ := pderiv2_affineWalkerFun hb hc hd hx
    rw [hp0, hp1, h00, h01, h11, h02, h03, h12, h13]
    exact ⟨by ring, rfl, by linarith, by linarith, by linarith⟩

/-- **Global Einstein characterization of `affineWalkerMetricUniv`**. -/
theorem isEinsteinMetric_affineWalkerMetricUniv_iff (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    IsEinsteinMetric (affineWalkerMetricUniv b c d hb hc hd) ↔
      ∀ u : ℝ × ℝ,
        planeDeriv3 b u = (1 / 2) * b u ^ 2 ∧
        planeDeriv4 c u = (1 / 2) * c u ^ 2 ∧
        planeDeriv4 b u + planeDeriv3 c u = b u * c u := by
  rw [affineWalkerMetricUniv_def, walkerMetricUniv_def, isEinsteinMetric_walkerMetric_iff]
  constructor
  · intro h u
    have hu : u ∈ (⊤ : Opens (ℝ × ℝ)) := trivial
    obtain ⟨_, _, h22, h23, h33⟩ := h ![0, 0, u.1, u.2] (mem_univ _)
    obtain ⟨hp0, hp1, _⟩ := pderiv1_affineWalkerFun hb.contDiffOn hc.contDiffOn hd.contDiffOn
      (mem_affineWalkerOpen_lift hu)
    obtain ⟨h00, _, h11, h02, h03, h12, h13, _⟩ := pderiv2_affineWalkerFun hb.contDiffOn
      hc.contDiffOn hd.contDiffOn (mem_affineWalkerOpen_lift hu)
    have hx2 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 2 = u.1 := rfl
    have hx3 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 3 = u.2 := rfl
    rw [hp1, h00, h11, h13, hx2, hx3] at h22
    rw [hp0, hp1, h03, h12, hx2, hx3] at h23
    rw [hp0, h00, h11, h02, hx2, hx3] at h33
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro h x _
    have hx : x ∈ affineWalkerOpen ⊤ := mem_affineWalkerOpen_iff ⊤ x |>.mpr trivial
    obtain ⟨hb3, hc4, hbc⟩ := h (x 2, x 3)
    obtain ⟨hp0, hp1, _⟩ :=
      pderiv1_affineWalkerFun hb.contDiffOn hc.contDiffOn hd.contDiffOn hx
    obtain ⟨h00, h01, h11, h02, h03, h12, h13, _⟩ :=
      pderiv2_affineWalkerFun hb.contDiffOn hc.contDiffOn hd.contDiffOn hx
    rw [hp0, hp1, h00, h01, h11, h02, h03, h12, h13]
    exact ⟨by ring, rfl, by linarith, by linarith, by linarith⟩

/-- Open domain $U = \{(x_3, x_4) \in \mathbb{R}^2 \mid -\frac{1}{2} x_3 - \frac{1}{2} x_4 + 2
\neq 0\}$ on which the explicit rational Einstein coefficient is smooth. -/
@[expose]
def rationalEinsteinOpen : Opens (ℝ × ℝ) :=
  ⟨{u : ℝ × ℝ | -(1 / 2 : ℝ) * u.1 - (1 / 2) * u.2 + 2 ≠ 0},
    isOpen_ne.preimage <| by fun_prop⟩

/-- Definitional unfolding of `rationalEinsteinOpen`. -/
theorem rationalEinsteinOpen_def :
    rationalEinsteinOpen =
      ⟨{u : ℝ × ℝ | -(1 / 2 : ℝ) * u.1 - (1 / 2) * u.2 + 2 ≠ 0},
        isOpen_ne.preimage <| by fun_prop⟩ := by rfl

@[simp, grind =]
theorem mem_rationalEinsteinOpen_iff (u : ℝ × ℝ) :
    u ∈ rationalEinsteinOpen ↔ -(1 / 2 : ℝ) * u.1 - (1 / 2) * u.2 + 2 ≠ 0 := Iff.rfl

/-- Explicit rational Einstein coefficient
$b(x_3, x_4) = c(x_3, x_4) = \left(-\frac{1}{2} x_3 - \frac{1}{2} x_4 + 2\right)^{-1}$. -/
def rationalEinsteinCoeff (u : ℝ × ℝ) : ℝ :=
  (-(1 / 2 : ℝ) * u.1 - (1 / 2) * u.2 + 2)⁻¹

/-- Definitional unfolding of `rationalEinsteinCoeff`. -/
theorem rationalEinsteinCoeff_def (u : ℝ × ℝ) :
    rationalEinsteinCoeff u = (-(1 / 2 : ℝ) * u.1 - (1 / 2) * u.2 + 2)⁻¹ := by rfl

/-- Smoothness of `rationalEinsteinCoeff` on `rationalEinsteinOpen`. -/
theorem contDiffOn_rationalEinsteinCoeff :
    ContDiffOn ℝ ∞ rationalEinsteinCoeff rationalEinsteinOpen := by
  have hd : ContDiffOn ℝ ∞ (fun u : ℝ × ℝ ↦ -(1 / 2 : ℝ) * u.1 - (1 / 2) * u.2 + 2)
      rationalEinsteinOpen := by
    exact (((contDiffOn_const.mul (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffOn).sub
      (contDiffOn_const.mul (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffOn)).add
      contDiffOn_const)
  exact hd.inv fun u hu ↦ hu

private theorem fderiv_rationalEinsteinCoeff {u : ℝ × ℝ} (hu : u ∈ rationalEinsteinOpen) :
    HasFDerivAt rationalEinsteinCoeff
      ((-(rationalEinsteinCoeff u ^ 2)) •
        (-(1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) u := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    -(1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let g : ℝ × ℝ → ℝ := fun v ↦ L v + 2
  have hg_eq : g = fun v ↦ -(1 / 2 : ℝ) * v.1 - (1 / 2) * v.2 + 2 :=
    funext fun v ↦ by
      change ((-(1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) v) + 2 = _
      simp only [FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hg_deriv : HasFDerivAt g L u := L.hasFDerivAt.add_const (2 : ℝ)
  have hgu_ne : g u ≠ 0 := by simpa [hg_eq] using hu
  have hinv : HasFDerivAt (fun x ↦ (g x)⁻¹) ((-(g u ^ 2)⁻¹) • L) u :=
    (hasDerivAt_inv hgu_ne).comp_hasFDerivAt u hg_deriv
  have hinv_eq : (fun x ↦ (g x)⁻¹) = rationalEinsteinCoeff := by
    ext v; simp only [rationalEinsteinCoeff_def, hg_eq]
  rw [hinv_eq] at hinv
  have hsq : -((g u ^ 2)⁻¹) = -(rationalEinsteinCoeff u ^ 2) := by
    rw [hg_eq, rationalEinsteinCoeff_def, inv_pow]
  simpa only [L, hsq] using hinv

/-- Every metric in the rational Einstein affine family (for any smooth
$\xi \in C^\infty(\mathrm{rationalEinsteinOpen})$) is a four-dimensional Walker metric. -/
theorem isWalkerMetric_rationalEinstein (ξ : ℝ × ℝ → ℝ)
    (hξ : ContDiffOn ℝ ∞ ξ rationalEinsteinOpen) :
    IsWalkerMetric
      (affineWalkerMetric rationalEinsteinOpen rationalEinsteinCoeff rationalEinsteinCoeff ξ
        contDiffOn_rationalEinsteinCoeff contDiffOn_rationalEinsteinCoeff hξ) :=
  isWalkerMetric_affineWalkerMetric rationalEinsteinOpen rationalEinsteinCoeff
    rationalEinsteinCoeff ξ contDiffOn_rationalEinsteinCoeff contDiffOn_rationalEinsteinCoeff hξ

/-- **Explicit rational Einstein Walker family**: for every smooth
$\xi \in C^\infty(\mathrm{rationalEinsteinOpen})$, the affine Walker metric with
$b = c = (-\frac{1}{2} x_3 - \frac{1}{2} x_4 + 2)^{-1}$ and $d = \xi$ is an Einstein Walker
four-manifold. -/
theorem isEinsteinMetric_rationalEinstein (ξ : ℝ × ℝ → ℝ)
    (hξ : ContDiffOn ℝ ∞ ξ rationalEinsteinOpen) :
    IsEinsteinMetric
      (affineWalkerMetric rationalEinsteinOpen rationalEinsteinCoeff rationalEinsteinCoeff ξ
        contDiffOn_rationalEinsteinCoeff contDiffOn_rationalEinsteinCoeff hξ) := by
  rw [isEinsteinMetric_affineWalkerMetric_iff]
  intro u hu
  have hf := (fderiv_rationalEinsteinCoeff hu).fderiv
  have hd3 : planeDeriv3 rationalEinsteinCoeff u = (1 / 2) * rationalEinsteinCoeff u ^ 2 := by
    rw [planeDeriv3_def, hf]; simp; ring
  have hd4 : planeDeriv4 rationalEinsteinCoeff u = (1 / 2) * rationalEinsteinCoeff u ^ 2 := by
    rw [planeDeriv4_def, hf]; simp; ring
  exact ⟨hd3, hd4, by rw [hd3, hd4]; ring⟩

/-- Membership of $0 \in \mathbb{R}^4$ in `affineWalkerOpen rationalEinsteinOpen`. -/
theorem zero_mem_affineWalkerOpen_rationalEinsteinOpen :
    ((0 : Fin 4 → ℝ) ∈ affineWalkerOpen rationalEinsteinOpen) := by
  change -(1 / 2 : ℝ) * 0 - (1 / 2) * 0 + 2 ≠ 0; norm_num

/-- **Non-flatness of the rational Einstein Walker family**: with $\xi(x_3, x_4) = x_3^2$, the
$(0, 4)$ curvature component at the origin evaluates to $R_{3434}(0) = 1 \neq 0$, witnessing
genuinely non-flat Einstein Walker four-manifolds. -/
theorem riemannFour_rationalEinstein_at_zero :
    let ξ : ℝ × ℝ → ℝ := fun u ↦ u.1 ^ 2
    have hξ : ContDiffOn ℝ ∞ ξ rationalEinsteinOpen :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.pow 2).contDiffOn
    let g := affineWalkerMetric rationalEinsteinOpen rationalEinsteinCoeff rationalEinsteinCoeff ξ
      contDiffOn_rationalEinsteinCoeff contDiffOn_rationalEinsteinCoeff hξ
    let x0 : affineWalkerOpen rationalEinsteinOpen :=
      ⟨0, zero_mem_affineWalkerOpen_rationalEinsteinOpen⟩
    riemannFour g x0 (coordField _ 2 x0) (coordField _ 3 x0)
        (coordField _ 2 x0) (coordField _ 3 x0) = 1 ∧
      riemannFour g x0 (coordField _ 2 x0) (coordField _ 3 x0)
        (coordField _ 2 x0) (coordField _ 3 x0) ≠ 0 := by
  intro ξ hξ g x0
  have ha0 : affineWalkerFun rationalEinsteinCoeff rationalEinsteinCoeff ξ 0 = 0 := by
    simp [affineWalkerFun_apply, ξ]
  have hd_eq : ξ = fun u : ℝ × ℝ ↦ u.1 * u.1 := funext fun u ↦ sq u.1
  have hfst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
  have hd3_fun : planeDeriv3 ξ = fun u ↦ 2 * u.1 := by
    ext u
    have h1 := hfst.differentiable (by simp) u
    rw [hd_eq, planeDeriv3_mul h1 h1, planeDeriv3_fst]; ring
  have hd33 : planeDeriv33 ξ (0, 0) = 2 := by
    rw [planeDeriv33_apply, hd3_fun, planeDeriv3_smul, planeDeriv3_fst, mul_one]
  have hd4_fun : planeDeriv4 ξ = fun _ ↦ 0 := by
    ext u
    have h1 := hfst.differentiable (by simp) u
    rw [hd_eq, planeDeriv4_mul h1 h1, planeDeriv4_fst]; ring
  have hd44 : planeDeriv44 ξ (0, 0) = 0 := by
    rw [planeDeriv44_apply, hd4_fun, planeDeriv4_const]
  have hp2 := pderiv2_affineWalkerFun contDiffOn_rationalEinsteinCoeff
    contDiffOn_rationalEinsteinCoeff hξ zero_mem_affineWalkerOpen_rationalEinsteinOpen
  have ha22 :
      pderiv2 (affineWalkerFun rationalEinsteinCoeff rationalEinsteinCoeff ξ) 2 2 0 = 2 := by
    have h := hp2.2.2.2.2.2.2.2.1
    change pderiv2 (affineWalkerFun rationalEinsteinCoeff rationalEinsteinCoeff ξ) 2 2 0 =
      affineWalkerFun (planeDeriv33 rationalEinsteinCoeff) (planeDeriv33 rationalEinsteinCoeff)
        (planeDeriv33 ξ) 0 at h
    rw [h, affineWalkerFun_apply]
    change (0 : ℝ) * _ + (0 : ℝ) * _ + planeDeriv33 ξ (0, 0) = 2
    rw [hd33]; ring
  have ha33 :
      pderiv2 (affineWalkerFun rationalEinsteinCoeff rationalEinsteinCoeff ξ) 3 3 0 = 0 := by
    have h := hp2.2.2.2.2.2.2.2.2.2
    change pderiv2 (affineWalkerFun rationalEinsteinCoeff rationalEinsteinCoeff ξ) 3 3 0 =
      affineWalkerFun (planeDeriv44 rationalEinsteinCoeff) (planeDeriv44 rationalEinsteinCoeff)
        (planeDeriv44 ξ) 0 at h
    rw [h, affineWalkerFun_apply]
    change (0 : ℝ) * _ + (0 : ℝ) * _ + planeDeriv44 ξ (0, 0) = 0
    rw [hd44]; ring
  have hr : riemannFour g x0 (coordField _ 2 x0) (coordField _ 3 x0)
      (coordField _ 2 x0) (coordField _ 3 x0) = 1 := by
    dsimp only [g]; rw [affineWalkerMetric_def, riemannFour_2_3_2_3]
    change (1 / 4 : ℝ) *
        (2 * pderiv2 (affineWalkerFun rationalEinsteinCoeff rationalEinsteinCoeff ξ) 2 2 0 +
          2 * pderiv2 (affineWalkerFun rationalEinsteinCoeff rationalEinsteinCoeff ξ) 3 3 0 -
          affineWalkerFun rationalEinsteinCoeff rationalEinsteinCoeff ξ 0 *
            pderiv1 (affineWalkerFun rationalEinsteinCoeff rationalEinsteinCoeff ξ) 0 0 ^ 2 -
          affineWalkerFun rationalEinsteinCoeff rationalEinsteinCoeff ξ 0 *
            pderiv1 (affineWalkerFun rationalEinsteinCoeff rationalEinsteinCoeff ξ) 1 0 ^ 2) = 1
    rw [ha22, ha33, ha0]; ring
  exact ⟨hr, by rw [hr]; norm_num⟩

/-! ### 4. Ricci-parallel affine Walker metrics (Class $\mathcal{P}$) -/

/-- **Local six-PDE characterization of Ricci-parallel affine Walker metrics (Class
$\mathcal{P}$)**: `affineWalkerMetric U b c d hb hc hd` has parallel Ricci tensor if and only if
the six simplified second-order PDEs vanish on $U$. -/
theorem isRicciParallelMetric_affineWalkerMetric_iff (U : Opens (ℝ × ℝ)) (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U) :
    IsRicciParallelMetric (affineWalkerMetric U b c d hb hc hd) ↔
      ∀ u ∈ U,
        3 * c u * planeDeriv3 c u - 2 * planeDeriv34 c u -
          2 * b u * planeDeriv4 c u + planeDeriv4 b u * c u = 0 ∧
        4 * c u * planeDeriv3 b u + b u * planeDeriv3 c u -
          2 * planeDeriv34 b u - 2 * planeDeriv33 c u - b u * planeDeriv4 b u = 0 ∧
        b u * planeDeriv3 b u - planeDeriv33 b u = 0 ∧
        c u * planeDeriv4 c u - planeDeriv44 c u = 0 ∧
        c u * planeDeriv4 b u + 4 * b u * planeDeriv4 c u -
          2 * planeDeriv44 b u - 2 * planeDeriv34 c u - c u * planeDeriv3 c u = 0 ∧
        3 * b u * planeDeriv4 b u - 2 * planeDeriv34 b u +
          b u * planeDeriv3 c u - 2 * c u * planeDeriv3 b u = 0 := by
  rw [affineWalkerMetric_def, isRicciParallelMetric_walkerMetric_iff]
  constructor
  · intro h u hu
    have hx := mem_affineWalkerOpen_lift hu
    have h222 := h ![0, 0, u.1, u.2] hx 2 2 2
    have h223 := h ![0, 0, u.1, u.2] hx 2 2 3
    have h233 := h ![0, 0, u.1, u.2] hx 2 3 3
    have h322 := h ![0, 0, u.1, u.2] hx 3 2 2
    have h323 := h ![0, 0, u.1, u.2] hx 3 2 3
    have h333 := h ![0, 0, u.1, u.2] hx 3 3 3
    rw [walkerDerivRicciEntry_affineWalkerFun_2_2_2 hb hc hd hx] at h222
    rw [walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb hc hd hx] at h223
    rw [walkerDerivRicciEntry_affineWalkerFun_2_3_3 hb hc hd hx] at h233
    rw [walkerDerivRicciEntry_affineWalkerFun_3_2_2 hb hc hd hx] at h322
    rw [walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb hc hd hx] at h323
    rw [walkerDerivRicciEntry_affineWalkerFun_3_3_3 hb hc hd hx] at h333
    have hx2 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 2 = u.1 := rfl
    have hx3 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 3 = u.2 := rfl
    rw [hx2, hx3] at h222 h223 h233 h322 h323 h333
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro h x hx i j k
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h (x 2, x 3) hx
    have hall : ∀ a0 a1 a2 : Fin 4,
        walkerDerivRicciEntry (affineWalkerFun b c d) x a0 a1 a2 = 0 := by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_
      all_goals
        first
        | exact walkerDerivRicciEntry_affineWalkerFun_of_lt hb hc hd hx (by decide)
        | (rw [walkerDerivRicciEntry_affineWalkerFun_2_2_2 hb hc hd hx]; linarith)
        | (rw [walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb hc hd hx]; linarith)
        | (rw [walkerDerivRicciEntry_comm,
            walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb hc hd hx]; linarith)
        | (rw [walkerDerivRicciEntry_affineWalkerFun_2_3_3 hb hc hd hx]; linarith)
        | (rw [walkerDerivRicciEntry_affineWalkerFun_3_2_2 hb hc hd hx]; linarith)
        | (rw [walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb hc hd hx]; linarith)
        | (rw [walkerDerivRicciEntry_comm,
            walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb hc hd hx]; linarith)
        | (rw [walkerDerivRicciEntry_affineWalkerFun_3_3_3 hb hc hd hx]; linarith)
    exact hall i j k

/-- **Global six-PDE characterization of Ricci-parallel `affineWalkerMetricUniv`**. -/
theorem isRicciParallelMetric_affineWalkerMetricUniv_iff_smooth (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    IsRicciParallelMetric (affineWalkerMetricUniv b c d hb hc hd) ↔
      ∀ u : ℝ × ℝ,
        3 * c u * planeDeriv3 c u - 2 * planeDeriv34 c u -
          2 * b u * planeDeriv4 c u + planeDeriv4 b u * c u = 0 ∧
        4 * c u * planeDeriv3 b u + b u * planeDeriv3 c u -
          2 * planeDeriv34 b u - 2 * planeDeriv33 c u - b u * planeDeriv4 b u = 0 ∧
        b u * planeDeriv3 b u - planeDeriv33 b u = 0 ∧
        c u * planeDeriv4 c u - planeDeriv44 c u = 0 ∧
        c u * planeDeriv4 b u + 4 * b u * planeDeriv4 c u -
          2 * planeDeriv44 b u - 2 * planeDeriv34 c u - c u * planeDeriv3 c u = 0 ∧
        3 * b u * planeDeriv4 b u - 2 * planeDeriv34 b u +
          b u * planeDeriv3 c u - 2 * c u * planeDeriv3 b u = 0 := by
  rw [affineWalkerMetricUniv_def, walkerMetricUniv_def, isRicciParallelMetric_walkerMetric_iff]
  constructor
  · intro h u
    have hu : u ∈ (⊤ : Opens (ℝ × ℝ)) := trivial
    have hx := mem_affineWalkerOpen_lift hu
    have h222 := h ![0, 0, u.1, u.2] (mem_univ _) 2 2 2
    have h223 := h ![0, 0, u.1, u.2] (mem_univ _) 2 2 3
    have h233 := h ![0, 0, u.1, u.2] (mem_univ _) 2 3 3
    have h322 := h ![0, 0, u.1, u.2] (mem_univ _) 3 2 2
    have h323 := h ![0, 0, u.1, u.2] (mem_univ _) 3 2 3
    have h333 := h ![0, 0, u.1, u.2] (mem_univ _) 3 3 3
    rw [walkerDerivRicciEntry_affineWalkerFun_2_2_2 hb.contDiffOn hc.contDiffOn
      hd.contDiffOn hx] at h222
    rw [walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb.contDiffOn hc.contDiffOn
      hd.contDiffOn hx] at h223
    rw [walkerDerivRicciEntry_affineWalkerFun_2_3_3 hb.contDiffOn hc.contDiffOn
      hd.contDiffOn hx] at h233
    rw [walkerDerivRicciEntry_affineWalkerFun_3_2_2 hb.contDiffOn hc.contDiffOn
      hd.contDiffOn hx] at h322
    rw [walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb.contDiffOn hc.contDiffOn
      hd.contDiffOn hx] at h323
    rw [walkerDerivRicciEntry_affineWalkerFun_3_3_3 hb.contDiffOn hc.contDiffOn
      hd.contDiffOn hx] at h333
    have hx2 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 2 = u.1 := rfl
    have hx3 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 3 = u.2 := rfl
    rw [hx2, hx3] at h222 h223 h233 h322 h323 h333
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro h x _ i j k
    have hx : x ∈ affineWalkerOpen ⊤ := mem_affineWalkerOpen_iff ⊤ x |>.mpr trivial
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h (x 2, x 3)
    have hall : ∀ a0 a1 a2 : Fin 4,
        walkerDerivRicciEntry (affineWalkerFun b c d) x a0 a1 a2 = 0 := by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_
      all_goals
        first
        | exact walkerDerivRicciEntry_affineWalkerFun_of_lt hb.contDiffOn hc.contDiffOn
            hd.contDiffOn hx (by decide)
        | (rw [walkerDerivRicciEntry_affineWalkerFun_2_2_2 hb.contDiffOn hc.contDiffOn
            hd.contDiffOn hx]; linarith)
        | (rw [walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb.contDiffOn hc.contDiffOn
            hd.contDiffOn hx]; linarith)
        | (rw [walkerDerivRicciEntry_comm, walkerDerivRicciEntry_affineWalkerFun_2_2_3
            hb.contDiffOn hc.contDiffOn hd.contDiffOn hx]; linarith)
        | (rw [walkerDerivRicciEntry_affineWalkerFun_2_3_3 hb.contDiffOn hc.contDiffOn
            hd.contDiffOn hx]; linarith)
        | (rw [walkerDerivRicciEntry_affineWalkerFun_3_2_2 hb.contDiffOn hc.contDiffOn
            hd.contDiffOn hx]; linarith)
        | (rw [walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb.contDiffOn hc.contDiffOn
            hd.contDiffOn hx]; linarith)
        | (rw [walkerDerivRicciEntry_comm, walkerDerivRicciEntry_affineWalkerFun_3_2_3
            hb.contDiffOn hc.contDiffOn hd.contDiffOn hx]; linarith)
        | (rw [walkerDerivRicciEntry_affineWalkerFun_3_3_3 hb.contDiffOn hc.contDiffOn
            hd.contDiffOn hx]; linarith)
    exact hall i j k

private theorem eq_const_of_deriv_plane_fst_zero {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h : ∀ u : ℝ × ℝ, planeDeriv3 f u = 0) (s t : ℝ) :
    f (s, t) = f (0, t) := by
  have hd : ∀ r ∈ Set.univ, HasDerivAt (fun x ↦ f (x, t)) 0 r := fun r _ ↦ by
    simpa [h (r, t)] using hasDerivAt_plane_fst (hf.differentiable (by simp) (r, t))
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r (mem_univ r)).differentiableAt)
    (fun r ↦ (hd r (mem_univ r)).deriv) s 0

private theorem eq_const_of_deriv_plane_snd_zero {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h : ∀ u : ℝ × ℝ, planeDeriv4 f u = 0) (s t : ℝ) :
    f (s, t) = f (s, 0) := by
  have hd : ∀ r ∈ Set.univ, HasDerivAt (fun y ↦ f (s, y)) 0 r := fun r _ ↦ by
    simpa [h (s, r)] using hasDerivAt_plane_snd (hf.differentiable (by simp) (s, r))
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r (mem_univ r)).differentiableAt)
    (fun r ↦ (hd r (mem_univ r)).deriv) t 0

/-- **Global integrated Ricci-parallel characterization (Class $\mathcal{P}$, smooth auxiliary
functions)**: on $\mathbb{R}^4$, `affineWalkerMetricUniv b c d hb hc hd` is Ricci-parallel if and
only if there exist smooth single-variable functions $k(x_4)$ and $l(x_3)$ such that
$b^2 = 2 b_3 + k(x_4)$ and $c^2 = 2 c_4 + l(x_3)$, together with the four third-order
compatibility PDEs. -/
theorem isRicciParallelMetric_affineWalkerMetricUniv_iff (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    IsRicciParallelMetric (affineWalkerMetricUniv b c d hb hc hd) ↔
      (∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧
        ∀ u : ℝ × ℝ, b u ^ 2 = 2 * planeDeriv3 b u + k u.2) ∧
      (∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧
        ∀ u : ℝ × ℝ, c u ^ 2 = 2 * planeDeriv4 c u + l u.1) ∧
      (∀ u : ℝ × ℝ,
        3 * c u * planeDeriv3 c u - 2 * planeDeriv34 c u -
          2 * b u * planeDeriv4 c u + planeDeriv4 b u * c u = 0 ∧
        4 * c u * planeDeriv3 b u + b u * planeDeriv3 c u -
          2 * planeDeriv34 b u - 2 * planeDeriv33 c u - b u * planeDeriv4 b u = 0 ∧
        c u * planeDeriv4 b u + 4 * b u * planeDeriv4 c u -
          2 * planeDeriv44 b u - 2 * planeDeriv34 c u - c u * planeDeriv3 c u = 0 ∧
        3 * b u * planeDeriv4 b u - 2 * planeDeriv34 b u +
          b u * planeDeriv3 c u - 2 * c u * planeDeriv3 b u = 0) := by
  rw [isRicciParallelMetric_affineWalkerMetricUniv_iff_smooth]
  constructor
  · intro h
    let F : ℝ × ℝ → ℝ := fun u ↦ b u ^ 2 - 2 * planeDeriv3 b u
    let G : ℝ × ℝ → ℝ := fun u ↦ c u ^ 2 - 2 * planeDeriv4 c u
    have hF_smooth : ContDiff ℝ ∞ F := (hb.pow 2).sub (contDiff_const.mul (ContDiff.planeDeriv3 hb))
    have hG_smooth : ContDiff ℝ ∞ G := (hc.pow 2).sub (contDiff_const.mul (ContDiff.planeDeriv4 hc))
    have hF_deriv : ∀ u : ℝ × ℝ, planeDeriv3 F u = 0 := fun u ↦ by
      have hsq : (fun v : ℝ × ℝ ↦ b v ^ 2) = fun v ↦ b v * b v := funext fun v ↦ sq (b v)
      have hb_diff := hb.differentiable (by simp) u
      change planeDeriv3 (fun v ↦ (fun w ↦ b w ^ 2) v - (fun w ↦ 2 * planeDeriv3 b w) v) u = 0
      rw [planeDeriv3_sub ((hb.pow 2).differentiable (by simp) u)
          ((contDiff_const.mul (ContDiff.planeDeriv3 hb)).differentiable (by simp) u),
        hsq, planeDeriv3_mul hb_diff hb_diff, planeDeriv3_smul]
      change (planeDeriv3 b u * b u + b u * planeDeriv3 b u) - 2 * planeDeriv33 b u = 0
      linarith [(h u).2.2.1]
    have hG_deriv : ∀ u : ℝ × ℝ, planeDeriv4 G u = 0 := fun u ↦ by
      have hsq : (fun v : ℝ × ℝ ↦ c v ^ 2) = fun v ↦ c v * c v := funext fun v ↦ sq (c v)
      have hc_diff := hc.differentiable (by simp) u
      change planeDeriv4 (fun v ↦ (fun w ↦ c w ^ 2) v - (fun w ↦ 2 * planeDeriv4 c w) v) u = 0
      rw [planeDeriv4_sub ((hc.pow 2).differentiable (by simp) u)
          ((contDiff_const.mul (ContDiff.planeDeriv4 hc)).differentiable (by simp) u),
        hsq, planeDeriv4_mul hc_diff hc_diff, planeDeriv4_smul]
      change (planeDeriv4 c u * c u + c u * planeDeriv4 c u) - 2 * planeDeriv44 c u = 0
      linarith [(h u).2.2.2.1]
    refine ⟨⟨fun t ↦ F (0, t), hF_smooth.comp (contDiff_const.prodMk contDiff_id), fun u ↦ ?_⟩,
      ⟨fun s ↦ G (s, 0), hG_smooth.comp (contDiff_id.prodMk contDiff_const), fun u ↦ ?_⟩,
      fun u ↦ ⟨(h u).1, (h u).2.1, (h u).2.2.2.2.1, (h u).2.2.2.2.2⟩⟩
    · have hc_eq := eq_const_of_deriv_plane_fst_zero hF_smooth hF_deriv u.1 u.2
      change F u = F (0, u.2) at hc_eq; dsimp only [F] at hc_eq; linarith
    · have hc_eq := eq_const_of_deriv_plane_snd_zero hG_smooth hG_deriv u.1 u.2
      change G u = G (u.1, 0) at hc_eq; dsimp only [G] at hc_eq; linarith
  · rintro ⟨⟨k, hk, hk_eq⟩, ⟨l, hl, hl_eq⟩, hcompat⟩ u
    have hF_eq : (fun v : ℝ × ℝ ↦ b v ^ 2 - 2 * planeDeriv3 b v) = fun v ↦ k v.2 :=
      funext fun v ↦ by linarith [hk_eq v]
    have hG_eq : (fun v : ℝ × ℝ ↦ c v ^ 2 - 2 * planeDeriv4 c v) = fun v ↦ l v.1 :=
      funext fun v ↦ by linarith [hl_eq v]
    have hk_fst : planeDeriv3 (fun v : ℝ × ℝ ↦ k v.2) u = 0 := by
      have hk_diff : DifferentiableAt ℝ (fun v : ℝ × ℝ ↦ k v.2) u :=
        (hk.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff).differentiable (by simp) u
      rw [planeDeriv3_eq_deriv hk_diff]; simp
    have hl_snd : planeDeriv4 (fun v : ℝ × ℝ ↦ l v.1) u = 0 := by
      have hl_diff : DifferentiableAt ℝ (fun v : ℝ × ℝ ↦ l v.1) u :=
        (hl.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff).differentiable (by simp) u
      rw [planeDeriv4_eq_deriv hl_diff]; simp
    have hF_d : planeDeriv3 (fun v : ℝ × ℝ ↦ b v ^ 2 - 2 * planeDeriv3 b v) u = 0 :=
      by rw [hF_eq]; exact hk_fst
    have hG_d : planeDeriv4 (fun v : ℝ × ℝ ↦ c v ^ 2 - 2 * planeDeriv4 c v) u = 0 :=
      by rw [hG_eq]; exact hl_snd
    have h3 : b u * planeDeriv3 b u - planeDeriv33 b u = 0 := by
      have hsq : (fun v : ℝ × ℝ ↦ b v ^ 2) = fun v ↦ b v * b v := funext fun v ↦ sq (b v)
      have hb_diff := hb.differentiable (by simp) u
      change planeDeriv3 (fun v ↦ (fun w ↦ b w ^ 2) v - (fun w ↦ 2 * planeDeriv3 b w) v) u = 0
        at hF_d
      rw [planeDeriv3_sub ((hb.pow 2).differentiable (by simp) u)
          ((contDiff_const.mul (ContDiff.planeDeriv3 hb)).differentiable (by simp) u),
        hsq, planeDeriv3_mul hb_diff hb_diff, planeDeriv3_smul] at hF_d
      change (planeDeriv3 b u * b u + b u * planeDeriv3 b u) - 2 * planeDeriv33 b u = 0 at hF_d
      linarith
    have h4 : c u * planeDeriv4 c u - planeDeriv44 c u = 0 := by
      have hsq : (fun v : ℝ × ℝ ↦ c v ^ 2) = fun v ↦ c v * c v := funext fun v ↦ sq (c v)
      have hc_diff := hc.differentiable (by simp) u
      change planeDeriv4 (fun v ↦ (fun w ↦ c w ^ 2) v - (fun w ↦ 2 * planeDeriv4 c w) v) u = 0
        at hG_d
      rw [planeDeriv4_sub ((hc.pow 2).differentiable (by simp) u)
          ((contDiff_const.mul (ContDiff.planeDeriv4 hc)).differentiable (by simp) u),
        hsq, planeDeriv4_mul hc_diff hc_diff, planeDeriv4_smul] at hG_d
      change (planeDeriv4 c u * c u + c u * planeDeriv4 c u) - 2 * planeDeriv44 c u = 0 at hG_d
      linarith
    exact ⟨(hcompat u).1, (hcompat u).2.1, h3, h4, (hcompat u).2.2.1, (hcompat u).2.2.2⟩

/-- **Global integrated Ricci-parallel characterization (Class $\mathcal{P}$, unconstrained
single-variable functions)**: on $\mathbb{R}^4$, `affineWalkerMetricUniv b c d hb hc hd` is
Ricci-parallel if and only if there exist functions $k, l : \mathbb{R} \to \mathbb{R}$ (with no
prior regularity assumed on $k, l$, as smoothness is forced by $b, c \in C^\infty$) satisfying
$b^2 = 2 b_3 + k(x_4)$, $c^2 = 2 c_4 + l(x_3)$, and the four compatibility PDEs. -/
theorem isRicciParallelMetric_affineWalkerMetricUniv_iff_exists (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    IsRicciParallelMetric (affineWalkerMetricUniv b c d hb hc hd) ↔
      (∃ k : ℝ → ℝ, ∀ u : ℝ × ℝ, b u ^ 2 = 2 * planeDeriv3 b u + k u.2) ∧
      (∃ l : ℝ → ℝ, ∀ u : ℝ × ℝ, c u ^ 2 = 2 * planeDeriv4 c u + l u.1) ∧
      (∀ u : ℝ × ℝ,
        3 * c u * planeDeriv3 c u - 2 * planeDeriv34 c u -
          2 * b u * planeDeriv4 c u + planeDeriv4 b u * c u = 0 ∧
        4 * c u * planeDeriv3 b u + b u * planeDeriv3 c u -
          2 * planeDeriv34 b u - 2 * planeDeriv33 c u - b u * planeDeriv4 b u = 0 ∧
        c u * planeDeriv4 b u + 4 * b u * planeDeriv4 c u -
          2 * planeDeriv44 b u - 2 * planeDeriv34 c u - c u * planeDeriv3 c u = 0 ∧
        3 * b u * planeDeriv4 b u - 2 * planeDeriv34 b u +
          b u * planeDeriv3 c u - 2 * c u * planeDeriv3 b u = 0) := by
  rw [isRicciParallelMetric_affineWalkerMetricUniv_iff]
  refine ⟨fun ⟨⟨k, _, hk⟩, ⟨l, _, hl⟩, hcpt⟩ ↦ ⟨⟨k, hk⟩, ⟨l, hl⟩, hcpt⟩,
    fun ⟨⟨k, hk⟩, ⟨l, hl⟩, hcpt⟩ ↦ ⟨?_, ?_, hcpt⟩⟩
  · have hkeq : k = fun t : ℝ ↦ b (0, t) ^ 2 - 2 * planeDeriv3 b (0, t) :=
      funext fun t ↦ by linarith [hk (0, t)]
    have hks : ContDiff ℝ ∞ k := by
      rw [hkeq]
      exact ((hb.pow 2).sub (contDiff_const.mul (ContDiff.planeDeriv3 hb))).comp
        (contDiff_const.prodMk contDiff_id)
    exact ⟨k, hks, hk⟩
  · have hleq : l = fun s : ℝ ↦ c (s, 0) ^ 2 - 2 * planeDeriv4 c (s, 0) :=
      funext fun s ↦ by linarith [hl (s, 0)]
    have hls : ContDiff ℝ ∞ l := by
      rw [hleq]
      exact ((hc.pow 2).sub (contDiff_const.mul (ContDiff.planeDeriv4 hc))).comp
        (contDiff_id.prodMk contDiff_const)
    exact ⟨l, hls, hl⟩

end Papers.arxiv_2410_06445

end
