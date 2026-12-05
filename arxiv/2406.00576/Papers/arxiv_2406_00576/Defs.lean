module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phillip Kerger, Marco Molinaro, Hongyi
   Jiang, Amitabh Basu, "A Universal Transfer Theorem for Convex Optimization Algorithms Using
   Inexact First-order Oracles", arXiv:2406.00576, https://arxiv.org/abs/2406.00576v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Core Oracles, Problem Classes, Extensions, and Black-Box Algorithms (`arXiv:2406.00576v1`)

Foundational carriers, oracle models, optimization instance families, online extension predicates,
adaptive `T`-step black-box algorithms, and the raw approximate-information non-extensibility
example for Phillip Kerger, Marco Molinaro, Hongyi Jiang, and Amitabh Basu,
*A Universal Transfer Theorem for Convex Optimization Algorithms Using Inexact First-order Oracles*
(`arXiv:2406.00576v1`), formalized under standard Lean axioms.

## Main declarations

- **Lipschitzness, smoothness, and randomized smoothing bridges**: `IsMLipschitz`,
  `IsMLipschitzOn`, `isMLipschitz_iff_lipschitzWith`,
  `norm_le_of_mem_hilbertSubdiff_of_isMLipschitz`, `IsAlphaSmooth`, `IsAlphaSmoothOn`,
  `apply_le_add_inner_add_half_sq_of_isAlphaSmoothOn`,
  `apply_le_add_inner_add_half_sq_of_isAlphaSmooth`, `gradient_mem_hilbertSubdiff`,
  `hilbertSubdiff_eq_singleton_gradient`, `IsMLipschitz.ballSmoothedFun`,
  `abs_ballSmoothedFun_sub_le_of_isMLipschitz`, `ConvexOn.ballSmoothedFun_univ`.
- **First-order oracles**: `FirstOrderPair`, `IsExactFirstOrderPair`, `IsExactFirstOrderPairOn`,
  `IsExactFirstOrderOracle`, `IsApproxFirstOrderPair`, `IsApproxFirstOrderOracle`,
  `IsApproxFirstOrderOracleOn`, `isApproxFirstOrderOracle_zero_iff`, `IsDevolderPairOn`,
  `IsDevolderPair`, `IsDevolderOracleOn`.
- **Separation oracles and deep interior**: `SepFlag`, `SepResponse`, `sepHalfspace`,
  `deepInterior`, `closedBall_subset_deepInterior`, `IsExactSepResponse`, `IsExactSepOracle`,
  `IsApproxSepResponse`, `IsApproxSepOracle`, `isApproxSepResponse_zero_iff`.
- **Optimal values and instance classes**: `optVal`, `bddBelow_image_of_isMinOn`,
  `bddBelow_image_of_isCompact`, `InClassF0`, `InClassF1`, `InClassI`, `InClassIStar`,
  `InClassIDeepFeas`, `InClassIStar.inClassIDeepFeas`.
- **Convex/smooth extensions and black-box algorithms**: `IsLipschitzExtension`,
  `IsLipschitzExtensionOnBall`, `IsSmoothExtensionOnBall`, `IsSmoothExtension`,
  `IsConvexSepExtension`, `FirstOrderAlg`, `QueriesInBall`, `HasExactGuaranteeF0`,
  `HasExactGuaranteeF1`, `ConstrainedFirstOrderAlg`, `ConstrainedQueriesInBall`,
  `HasExactGuaranteeI`, `HasExactGuaranteeIStar`, `HasExactGuaranteeIDeepFeas`.
- **Non-extensibility of raw approximate information**:
  `figure1_approx_info_not_convex_extensible`.

## Source correspondence

Read against `arXiv:2406.00576v1`:
- `main.tex`: `\mathcal{F}^0(M, R)` (`InClassF0`),
  `\label{def:approxFOO}` (`IsApproxFirstOrderPair`, `IsApproxFirstOrderOracle`),
  `\mathcal{F}^1(M, \alpha, R)` (`InClassF1`), `\label{def:approxSep}` (`IsApproxSepResponse`,
  `IsApproxSepOracle`), `\mathcal{I}(M, R, \rho)` (`InClassI`),
  `\mathcal{I}^\star(M, R, \rho)` (`InClassIStar`, `InClassIDeepFeas`).
- `main.tex`: `\label{fig:approx-info-nonconvex}`
  (`figure1_approx_info_not_convex_extensible`), `M'`-extensions (`IsLipschitzExtension`,
  `IsLipschitzExtensionOnBall`), `\label{proc:optimization}` (`FirstOrderAlg.wrapOnline`).
- `main.tex` & `smooth_ext_app.tex`: `\alpha`-smoothness and
  quadratic upper bound eq. `(A.1)` (`IsAlphaSmooth`, `IsAlphaSmoothOn`,
  `apply_le_add_inner_add_half_sq_of_isAlphaSmooth`), smooth extensions (`IsSmoothExtensionOnBall`,
  `IsSmoothExtension`).
- `supplementals_ext.tex`: `\label{def:delta-deep-feasible}`
  (`deepInterior`), convex separation extensions (`IsConvexSepExtension`),
  `\label{proc:constrained optimization}` (`ConstrainedFirstOrderAlg.wrapOnline`),
  `\label{def: devolder inexact oracle}` (`IsDevolderPairOn`, `IsDevolderOracleOn`).

## Formalization Notes

None in this module; boundary hypotheses and counterexamples for the main transfer theorems are
documented in `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section

open Metric Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_00576

local notation "Euc " d:arg => EuclideanSpace ℝ (Fin d)

/-! ### 1. Euclidean Lipschitzness, Smoothness, and Randomized Ball Smoothing Bridges -/

section LipschitzAndSmooth
variable {d : ℕ} {s t : Set (Euc d)} {M M' α α' : ℝ} {f g : Euc d → ℝ} {x y : Euc d}

/-- Global `M`-Lipschitz continuity of `f : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def IsMLipschitz (M : ℝ) (f : Euc d → ℝ) : Prop := ∀ x y, |f x - f y| ≤ M * ‖x - y‖
theorem isMLipschitz_def (M : ℝ) (f : Euc d → ℝ) :
    IsMLipschitz M f = ∀ x y, |f x - f y| ≤ M * ‖x - y‖ := rfl
@[simp, grind =] theorem isMLipschitz_iff : IsMLipschitz M f ↔ ∀ x y, |f x - f y| ≤ M * ‖x - y‖ :=
  Iff.rfl

/-- Domain-restricted `M`-Lipschitz continuity of `f` on `s`. -/
def IsMLipschitzOn (s : Set (Euc d)) (M : ℝ) (f : Euc d → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M * ‖x - y‖
theorem isMLipschitzOn_def (s : Set (Euc d)) (M : ℝ) (f : Euc d → ℝ) :
    IsMLipschitzOn s M f = ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M * ‖x - y‖ := rfl
@[simp, grind =] theorem isMLipschitzOn_iff :
    IsMLipschitzOn s M f ↔ ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M * ‖x - y‖ := Iff.rfl
theorem isMLipschitzOn_univ_iff : IsMLipschitzOn Set.univ M f ↔ IsMLipschitz M f :=
  by simp [IsMLipschitzOn, IsMLipschitz]

/-- For `0 ≤ M`, `IsMLipschitz M f` is equivalent to `LipschitzWith (Real.toNNReal M) f`. -/
theorem isMLipschitz_iff_lipschitzWith (hM : 0 ≤ M) :
    IsMLipschitz M f ↔ LipschitzWith (Real.toNNReal M) f := by
  rw [lipschitzWith_iff_dist_le_mul]
  exact forall_congr' fun x ↦ forall_congr' fun y ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM]

theorem IsMLipschitz.mono (hf : IsMLipschitz M f) (hMM' : M ≤ M') : IsMLipschitz M' f :=
  fun x y ↦ (hf x y).trans (mul_le_mul_of_nonneg_right hMM' (norm_nonneg _))
theorem IsMLipschitz.isMLipschitzOn (hf : IsMLipschitz M f) (s : Set (Euc d)) :
    IsMLipschitzOn s M f := fun x _ y _ ↦ hf x y
theorem IsMLipschitzOn.mono (hf : IsMLipschitzOn s M f) (hMM' : M ≤ M') : IsMLipschitzOn s M' f :=
  fun x hx y hy ↦ (hf x hx y hy).trans (mul_le_mul_of_nonneg_right hMM' (norm_nonneg _))
theorem IsMLipschitzOn.mono_set (hst : s ⊆ t) (hf : IsMLipschitzOn t M f) : IsMLipschitzOn s M f :=
  fun x hx y hy ↦ hf x (hst hx) y (hst hy)

/-- Every globally `M`-Lipschitz function on `EuclideanSpace ℝ (Fin d)` is continuous. -/
theorem IsMLipschitz.continuous (hf : IsMLipschitz M f) : Continuous f := by
  rcases le_or_gt 0 M with hM | hM
  · exact ((isMLipschitz_iff_lipschitzWith hM).mp hf).continuous
  · have hconst : f = fun _ ↦ f 0 := funext fun z ↦ by
      have h0 := (hf z 0).trans (mul_nonpos_of_nonpos_of_nonneg hM.le (norm_nonneg _))
      linarith [abs_nonneg (f z - f 0), abs_le.mp h0]
    exact hconst ▸ continuous_const

theorem IsMLipschitz.sub_const (hf : IsMLipschitz M f) (c : ℝ) : IsMLipschitz M (fun x ↦ f x - c) :=
  fun x y ↦ by simpa only [sub_sub_sub_cancel_right] using hf x y

/-- Pointwise maximum of two `M`-Lipschitz functions is `M`-Lipschitz. -/
theorem IsMLipschitz.max (hf : IsMLipschitz M f) (hg : IsMLipschitz M g) :
    IsMLipschitz M (fun x ↦ max (f x) (g x)) := by
  intro x y; dsimp only; rw [abs_le]
  have hfx := abs_le.mp (hf x y); have hgx := abs_le.mp (hg x y)
  constructor
  · rcases le_total (f y) (g y) with h | h <;> simp only [h, max_eq_right, max_eq_left]
    · exact le_trans (by linarith) (sub_le_sub_right (le_max_right (f x) (g x)) _)
    · exact le_trans (by linarith) (sub_le_sub_right (le_max_left (f x) (g x)) _)
  · rcases le_total (f x) (g x) with h | h <;> simp only [h, max_eq_right, max_eq_left]
    · exact le_trans (sub_le_sub_left (le_max_right (f y) (g y)) _) (by linarith)
    · exact le_trans (sub_le_sub_left (le_max_left (f y) (g y)) _) (by linarith)

/-- Every Hilbert subgradient of an `M`-Lipschitz function (`0 ≤ M`) has norm at most `M`. -/
theorem norm_le_of_mem_hilbertSubdiff_of_isMLipschitz {v : Euc d} (hf : IsMLipschitz M f)
    (hM : 0 ≤ M) (hv : v ∈ Optimization.hilbertSubdiff f x) : ‖v‖ ≤ M := by
  have hb := Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith
    ((isMLipschitz_iff_lipschitzWith hM).mp hf) x (mem_univ x) v hv
  rwa [Real.coe_toNNReal M hM] at hb

/-- Randomized ball smoothing preserves `IsMLipschitz` for `0 ≤ M`. -/
theorem IsMLipschitz.ballSmoothedFun (hf : IsMLipschitz M f) (hM : 0 ≤ M) (r : ℝ) :
    IsMLipschitz M (NonsmoothOptimization.ballSmoothedFun r f) :=
  (isMLipschitz_iff_lipschitzWith hM).mpr (NonsmoothOptimization.lipschitzWith_ballSmoothedFun
    ((isMLipschitz_iff_lipschitzWith hM).mp hf) r)

/-- Uniform approximation bound `|ballSmoothedFun r f x - f x| ≤ r * M` for `M`-Lipschitz `f`. -/
theorem abs_ballSmoothedFun_sub_le_of_isMLipschitz (hf : IsMLipschitz M f) (hM : 0 ≤ M) {r : ℝ}
    (hr : 0 ≤ r) (x : Euc d) : |NonsmoothOptimization.ballSmoothedFun r f x - f x| ≤ r * M := by
  simpa [Real.coe_toNNReal M hM] using NonsmoothOptimization.abs_ballSmoothedFun_sub_le
    ((isMLipschitz_iff_lipschitzWith hM).mp hf) hr x

/-- Randomized ball smoothing preserves global convexity of continuous functions. -/
theorem ConvexOn.ballSmoothedFun_univ (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f)
    (r : ℝ) : ConvexOn ℝ Set.univ (NonsmoothOptimization.ballSmoothedFun r f) := by
  simpa using NonsmoothOptimization.convexOn_ballSmoothedFun_add_half_norm_sq hf_cont
    (ρ := 0) (by simpa using hf_conv) r

/-- Global `α`-smoothness of `f`: differentiability with `α`-Lipschitz `gradient f`. -/
def IsAlphaSmooth (α : ℝ) (f : Euc d → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ α * ‖x - y‖
theorem isAlphaSmooth_def (α : ℝ) (f : Euc d → ℝ) :
    IsAlphaSmooth α f = (Differentiable ℝ f ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ α * ‖x - y‖) :=
  rfl
@[simp, grind =] theorem isAlphaSmooth_iff :
    IsAlphaSmooth α f ↔ Differentiable ℝ f ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ α * ‖x - y‖ :=
  Iff.rfl

/-- Domain-restricted `α`-smoothness of `f` on `s`. -/
def IsAlphaSmoothOn (s : Set (Euc d)) (α : ℝ) (f : Euc d → ℝ) : Prop :=
  (∀ x ∈ s, DifferentiableAt ℝ f x) ∧ ∀ x ∈ s, ∀ y ∈ s, ‖gradient f x - gradient f y‖ ≤ α * ‖x - y‖
theorem isAlphaSmoothOn_def (s : Set (Euc d)) (α : ℝ) (f : Euc d → ℝ) :
    IsAlphaSmoothOn s α f = ((∀ x ∈ s, DifferentiableAt ℝ f x) ∧
      ∀ x ∈ s, ∀ y ∈ s, ‖gradient f x - gradient f y‖ ≤ α * ‖x - y‖) := rfl
@[simp, grind =] theorem isAlphaSmoothOn_iff :
    IsAlphaSmoothOn s α f ↔ (∀ x ∈ s, DifferentiableAt ℝ f x) ∧
      ∀ x ∈ s, ∀ y ∈ s, ‖gradient f x - gradient f y‖ ≤ α * ‖x - y‖ := Iff.rfl
theorem isAlphaSmoothOn_univ_iff :
    IsAlphaSmoothOn Set.univ α f ↔ IsAlphaSmooth α f := by
  simp [IsAlphaSmoothOn, IsAlphaSmooth, Differentiable]

theorem IsAlphaSmooth.isAlphaSmoothOn (hf : IsAlphaSmooth α f) (s : Set (Euc d)) :
    IsAlphaSmoothOn s α f := ⟨fun x _ ↦ hf.1 x, fun x _ y _ ↦ hf.2 x y⟩
theorem IsAlphaSmooth.mono (hf : IsAlphaSmooth α f) (hα : α ≤ α') : IsAlphaSmooth α' f :=
  ⟨hf.1, fun x y ↦ (hf.2 x y).trans (mul_le_mul_of_nonneg_right hα (norm_nonneg _))⟩
theorem IsAlphaSmoothOn.mono (hf : IsAlphaSmoothOn s α f) (hα : α ≤ α') : IsAlphaSmoothOn s α' f :=
  ⟨hf.1, fun x hx y hy ↦ (hf.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hα (norm_nonneg _))⟩
theorem IsAlphaSmoothOn.mono_set (hst : s ⊆ t) (hf : IsAlphaSmoothOn t α f) :
    IsAlphaSmoothOn s α f :=
  ⟨fun x hx ↦ hf.1 x (hst hx), fun x hx y hy ↦ hf.2 x (hst hx) y (hst hy)⟩

private lemma gradient_neg_at (hd : DifferentiableAt ℝ f x) : gradient (-f) x = -gradient f x := by
  have hg : HasGradientAt (-f) (-gradient f x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [map_neg] using (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt).neg
  exact hg.gradient

theorem IsAlphaSmoothOn.neg (hf : IsAlphaSmoothOn s α f) : IsAlphaSmoothOn s α (-f) := by
  refine ⟨fun x hx ↦ (hf.1 x hx).neg, fun x hx y hy ↦ ?_⟩
  rw [gradient_neg_at (hf.1 x hx), gradient_neg_at (hf.1 y hy), neg_sub_neg, norm_sub_rev]
  exact hf.2 x hx y hy

theorem IsAlphaSmooth.neg (hf : IsAlphaSmooth α f) : IsAlphaSmooth α (-f) :=
  isAlphaSmoothOn_univ_iff.mp (hf.isAlphaSmoothOn Set.univ).neg

/-- Quadratic descent upper bound on a convex set `s`: if `f` is `α`-smooth on `s`, then
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (α / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ s`. -/
theorem apply_le_add_inner_add_half_sq_of_isAlphaSmoothOn (hs : Convex ℝ s)
    (hf : IsAlphaSmoothOn s α f) (hx : x ∈ s) (hy : y ∈ s) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (α / 2) * ‖y - x‖ ^ 2 := by
  let ψ : ℝ → ℝ := fun r ↦
    f (x + r • (y - x)) - r * ⟪gradient f x, y - x⟫_ℝ - (α / 2) * ‖y - x‖ ^ 2 * r ^ 2
  have hderiv : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt ψ
      (⟪gradient f (x + r • (y - x)) - gradient f x, y - x⟫_ℝ - α * ‖y - x‖ ^ 2 * r) r := by
    intro r hr
    have hmem : x + r • (y - x) ∈ s := hs.add_smul_sub_mem hx hy hr
    have hline : HasDerivAt (fun u : ℝ ↦ x + u • (y - x)) (y - x) r := by
      simpa using ((hasDerivAt_id r).smul_const (y - x)).const_add x
    have hf_r : HasDerivAt (fun u : ℝ ↦ f (x + u • (y - x)))
        ⟪gradient f (x + r • (y - x)), y - x⟫_ℝ r := by
      have hg := hasGradientAt_iff_hasFDerivAt.mp (hf.1 _ hmem).hasGradientAt
      simpa [Function.comp_def] using hg.comp_hasDerivAt r hline
    have hlin : HasDerivAt (fun u : ℝ ↦ u * ⟪gradient f x, y - x⟫_ℝ) ⟪gradient f x, y - x⟫_ℝ r := by
      simpa using (hasDerivAt_id r).mul_const ⟪gradient f x, y - x⟫_ℝ
    have hquad : HasDerivAt (fun u : ℝ ↦ (α / 2) * ‖y - x‖ ^ 2 * u ^ 2)
        (α * ‖y - x‖ ^ 2 * r) r := by
      convert (hasDerivAt_pow 2 r).const_mul ((α / 2) * ‖y - x‖ ^ 2) using 1; ring
    simpa only [ψ, inner_sub_left] using (hf_r.fun_sub hlin).fun_sub hquad
  have hanti : AntitoneOn ψ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    have hr' : r ∈ Icc (0 : ℝ) 1 := interior_subset hr
    rw [(hderiv r hr').deriv]
    have hcs := real_inner_le_norm (gradient f (x + r • (y - x)) - gradient f x) (y - x)
    have hlip := hf.2 (x + r • (y - x)) (hs.add_smul_sub_mem hx hy hr') x hx
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr'.1] at hlip
    have hmul : ‖gradient f (x + r • (y - x)) - gradient f x‖ * ‖y - x‖ ≤
        α * ‖y - x‖ ^ 2 * r := by
      calc ‖gradient f (x + r • (y - x)) - gradient f x‖ * ‖y - x‖
          ≤ (α * (r * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = α * ‖y - x‖ ^ 2 * r := by ring
    linarith
  have h10 := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only [ψ] at h10
  simp only [one_smul, add_sub_cancel, one_mul, one_pow, mul_one, zero_smul, add_zero, zero_mul,
    sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h10
  linarith

/-- Global quadratic descent upper bound for an `α`-smooth function `f`. -/
theorem apply_le_add_inner_add_half_sq_of_isAlphaSmooth (hf : IsAlphaSmooth α f) (x y : Euc d) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (α / 2) * ‖y - x‖ ^ 2 :=
  apply_le_add_inner_add_half_sq_of_isAlphaSmoothOn convex_univ (hf.isAlphaSmoothOn Set.univ)
    (mem_univ x) (mem_univ y)

/-- Two-sided quadratic Taylor bound on a convex set `s` for an `α`-smooth function. -/
theorem abs_sub_sub_inner_le_of_isAlphaSmoothOn (hs : Convex ℝ s) (hf : IsAlphaSmoothOn s α f)
    (hx : x ∈ s) (hy : y ∈ s) : |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ (α / 2) * ‖y - x‖ ^ 2 := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hneg := apply_le_add_inner_add_half_sq_of_isAlphaSmoothOn hs hf.neg hx hy
    simp only [Pi.neg_apply, gradient_neg_at (hf.1 x hx), inner_neg_left] at hneg; linarith
  · linarith [apply_le_add_inner_add_half_sq_of_isAlphaSmoothOn hs hf hx hy]

/-- At any point of differentiability of a globally convex `f`, `gradient f x ∈ ∂f(x)`. -/
theorem gradient_mem_hilbertSubdiff (hconv : ConvexOn ℝ Set.univ f) (hd : DifferentiableAt ℝ f x) :
    gradient f x ∈ Optimization.hilbertSubdiff f x :=
  Optimization.mem_hilbertSubdiff_iff.mpr fun z ↦ by linarith [hconv.inner_gradient_sub_le hd z]

/-- At any point of differentiability, any Hilbert subgradient equals `gradient f x`. -/
theorem eq_gradient_of_mem_hilbertSubdiff {v : Euc d} (hd : DifferentiableAt ℝ f x)
    (hv : v ∈ Optimization.hilbertSubdiff f x) : v = gradient f x := by
  have hd' : DifferentiableAt ℝ (fun z ↦ (f z : EReal).toReal) x := by
    simpa only [EReal.toReal_coe] using hd
  have heq := TauCeti.gradient_toReal_eq_of_mem_subdifferential hv
    (Filter.Eventually.of_forall fun z ↦ EReal.coe_ne_top (f z)) hd'
  simpa only [EReal.toReal_coe] using heq.symm

/-- For globally convex `f` differentiable at `x`, `hilbertSubdiff f x = {gradient f x}`. -/
theorem hilbertSubdiff_eq_singleton_gradient (hconv : ConvexOn ℝ Set.univ f)
    (hd : DifferentiableAt ℝ f x) : Optimization.hilbertSubdiff f x = {gradient f x} := by
  ext v; simp only [Set.mem_singleton_iff]
  exact ⟨eq_gradient_of_mem_hilbertSubdiff hd, fun h ↦ h ▸ gradient_mem_hilbertSubdiff hconv hd⟩

/-- Every globally convex real-valued function on `EuclideanSpace ℝ (Fin d)` has a nonempty Hilbert
subdifferential at every point. -/
theorem nonempty_hilbertSubdiff_of_convexOn (hconv : ConvexOn ℝ Set.univ f) (x : Euc d) :
    (Optimization.hilbertSubdiff f x).Nonempty := by
  obtain ⟨v, hv⟩ := hconv.exists_forall_add_inner_le isOpen_univ (mem_univ x)
  exact ⟨v, Optimization.mem_hilbertSubdiff_iff.mpr fun z ↦ by
    simpa only [real_inner_comm] using hv z (mem_univ z)⟩

end LipschitzAndSmooth

/-! ### 2. Exact, `η`-Approximate, and `(δ, L)`-Inexact First-Order Oracles -/

/-- A first-order value-and-vector pair `(f̃, g̃) ∈ ℝ × ℝ^d`. -/
abbrev FirstOrderPair (d : ℕ) : Type := ℝ × Euc d

section FirstOrderOracles
variable {d : ℕ} {s : Set (Euc d)} {f : Euc d → ℝ} {R η η' δ L : ℝ} {x y : Euc d}
  {p : ℝ × Euc d} {oracle : Euc d → ℝ × Euc d}

/-- Exact first-order pair `(f x, g)` with `g ∈ ∂f(x)` at query point `x`. -/
def IsExactFirstOrderPair (f : Euc d → ℝ) (x : Euc d) (p : ℝ × Euc d) : Prop :=
  p.1 = f x ∧ p.2 ∈ Optimization.hilbertSubdiff f x
theorem isExactFirstOrderPair_def (f : Euc d → ℝ) (x : Euc d) (p : ℝ × Euc d) :
    IsExactFirstOrderPair f x p = (p.1 = f x ∧ p.2 ∈ Optimization.hilbertSubdiff f x) := rfl
@[simp, grind =] theorem isExactFirstOrderPair_iff :
    IsExactFirstOrderPair f x p ↔ p.1 = f x ∧ p.2 ∈ Optimization.hilbertSubdiff f x := Iff.rfl

/-- Domain-restricted exact first-order pair `(f x, g)` with `g ∈ ∂_s f(x)`. -/
def IsExactFirstOrderPairOn (s : Set (Euc d)) (f : Euc d → ℝ) (x : Euc d) (p : ℝ × Euc d) : Prop :=
  p.1 = f x ∧ p.2 ∈ Optimization.subdiffOn s f x
theorem isExactFirstOrderPairOn_def (s : Set (Euc d)) (f : Euc d → ℝ) (x : Euc d) (p : ℝ × Euc d) :
    IsExactFirstOrderPairOn s f x p = (p.1 = f x ∧ p.2 ∈ Optimization.subdiffOn s f x) := rfl
@[simp, grind =] theorem isExactFirstOrderPairOn_iff :
    IsExactFirstOrderPairOn s f x p ↔ p.1 = f x ∧ p.2 ∈ Optimization.subdiffOn s f x := Iff.rfl
theorem isExactFirstOrderPairOn_univ_iff :
    IsExactFirstOrderPairOn Set.univ f x p ↔ IsExactFirstOrderPair f x p := by
  simp [IsExactFirstOrderPairOn, IsExactFirstOrderPair]

theorem IsExactFirstOrderPair.isExactFirstOrderPairOn (hx : x ∈ s)
    (hp : IsExactFirstOrderPair f x p) : IsExactFirstOrderPairOn s f x p :=
  ⟨hp.1, Optimization.hilbertSubdiff_subset_subdiffOn hx hp.2⟩

/-- Global exact first-order oracle returning `(f x, g)` with `g ∈ ∂f(x)` at every `x`. -/
def IsExactFirstOrderOracle (f : Euc d → ℝ) (oracle : Euc d → ℝ × Euc d) : Prop :=
  ∀ x, IsExactFirstOrderPair f x (oracle x)
theorem isExactFirstOrderOracle_def (f : Euc d → ℝ) (oracle : Euc d → ℝ × Euc d) :
    IsExactFirstOrderOracle f oracle = ∀ x, IsExactFirstOrderPair f x (oracle x) := rfl
@[simp, grind =] theorem isExactFirstOrderOracle_iff :
    IsExactFirstOrderOracle f oracle ↔ ∀ x, IsExactFirstOrderPair f x (oracle x) := Iff.rfl

/-- `η`-approximate first-order pair `(f̃, g̃)` for `f` at `x` with radius scale `R`. -/
def IsApproxFirstOrderPair (f : Euc d → ℝ) (R η : ℝ) (x : Euc d) (p : ℝ × Euc d) : Prop :=
  |p.1 - f x| ≤ η ∧ ∃ g ∈ Optimization.hilbertSubdiff f x, ‖p.2 - g‖ ≤ η / (2 * R)
theorem isApproxFirstOrderPair_def (f : Euc d → ℝ) (R η : ℝ) (x : Euc d) (p : ℝ × Euc d) :
    IsApproxFirstOrderPair f R η x p =
      (|p.1 - f x| ≤ η ∧ ∃ g ∈ Optimization.hilbertSubdiff f x, ‖p.2 - g‖ ≤ η / (2 * R)) := rfl
@[simp, grind =] theorem isApproxFirstOrderPair_iff :
    IsApproxFirstOrderPair f R η x p ↔
      |p.1 - f x| ≤ η ∧ ∃ g ∈ Optimization.hilbertSubdiff f x, ‖p.2 - g‖ ≤ η / (2 * R) := Iff.rfl

theorem IsApproxFirstOrderPair.mono_eta (hR : 0 < R) (hη : η ≤ η')
    (hp : IsApproxFirstOrderPair f R η x p) : IsApproxFirstOrderPair f R η' x p := by
  obtain ⟨hv, g, hg, hgn⟩ := hp
  exact ⟨hv.trans hη, g, hg, hgn.trans (div_le_div_of_nonneg_right hη (by positivity))⟩

theorem IsExactFirstOrderPair.isApproxFirstOrderPair (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hp : IsExactFirstOrderPair f x p) : IsApproxFirstOrderPair f R η x p :=
  ⟨by simp [hp.1, hη], p.2, hp.2, by simp [div_nonneg hη (mul_nonneg zero_le_two hR)]⟩

/-- At `η = 0` and `R > 0`, `0`-approximate first-order pairs coincide with exact pairs. -/
theorem isApproxFirstOrderPair_zero_iff (hR : 0 < R) :
    IsApproxFirstOrderPair f R 0 x p ↔ IsExactFirstOrderPair f x p := by
  refine ⟨fun ⟨hv, g, hg, hgn⟩ ↦ ?_, fun hp ↦ hp.isApproxFirstOrderPair hR.le le_rfl⟩
  rw [zero_div, norm_le_zero_iff, sub_eq_zero] at hgn
  exact ⟨by linarith [abs_nonneg (p.1 - f x), abs_le.mp hv], hgn ▸ hg⟩

/-- Global `η`-approximate first-order oracle for `f` with radius scale `R`. -/
def IsApproxFirstOrderOracle (f : Euc d → ℝ) (R η : ℝ) (oracle : Euc d → ℝ × Euc d) : Prop :=
  ∀ x, IsApproxFirstOrderPair f R η x (oracle x)
theorem isApproxFirstOrderOracle_def (f : Euc d → ℝ) (R η : ℝ) (oracle : Euc d → ℝ × Euc d) :
    IsApproxFirstOrderOracle f R η oracle = ∀ x, IsApproxFirstOrderPair f R η x (oracle x) := rfl
@[simp, grind =] theorem isApproxFirstOrderOracle_iff :
    IsApproxFirstOrderOracle f R η oracle ↔ ∀ x, IsApproxFirstOrderPair f R η x (oracle x) :=
  Iff.rfl

/-- Domain-restricted `η`-approximate first-order oracle for `f` on `s`. -/
def IsApproxFirstOrderOracleOn (s : Set (Euc d)) (f : Euc d → ℝ) (R η : ℝ)
    (oracle : Euc d → ℝ × Euc d) : Prop := ∀ x ∈ s, IsApproxFirstOrderPair f R η x (oracle x)
theorem isApproxFirstOrderOracleOn_def (s : Set (Euc d)) (f : Euc d → ℝ) (R η : ℝ)
    (oracle : Euc d → ℝ × Euc d) :
    IsApproxFirstOrderOracleOn s f R η oracle =
      ∀ x ∈ s, IsApproxFirstOrderPair f R η x (oracle x) := rfl
@[simp, grind =] theorem isApproxFirstOrderOracleOn_iff :
    IsApproxFirstOrderOracleOn s f R η oracle ↔
      ∀ x ∈ s, IsApproxFirstOrderPair f R η x (oracle x) := Iff.rfl
theorem isApproxFirstOrderOracleOn_univ_iff :
    IsApproxFirstOrderOracleOn Set.univ f R η oracle ↔ IsApproxFirstOrderOracle f R η oracle := by
  simp [IsApproxFirstOrderOracleOn, IsApproxFirstOrderOracle]

theorem IsApproxFirstOrderOracle.isApproxFirstOrderOracleOn
    (ho : IsApproxFirstOrderOracle f R η oracle) (s : Set (Euc d)) :
    IsApproxFirstOrderOracleOn s f R η oracle := fun x _ ↦ ho x

/-- At `η = 0` and `R > 0`, an `η`-approximate first-order oracle is an exact oracle. -/
theorem isApproxFirstOrderOracle_zero_iff (hR : 0 < R) :
    IsApproxFirstOrderOracle f R 0 oracle ↔ IsExactFirstOrderOracle f oracle :=
  forall_congr' fun _ ↦ isApproxFirstOrderPair_zero_iff hR

/-- Devolder–Glineur–Nesterov `(δ, L)`-inexact first-order pair on `s` at query point `y`. -/
def IsDevolderPairOn (s : Set (Euc d)) (f : Euc d → ℝ) (δ L : ℝ) (y : Euc d)
    (p : ℝ × Euc d) : Prop :=
  ∀ x ∈ s, p.1 + ⟪p.2, x - y⟫_ℝ ≤ f x ∧ f x ≤ p.1 + ⟪p.2, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 + δ
theorem isDevolderPairOn_def (s : Set (Euc d)) (f : Euc d → ℝ) (δ L : ℝ) (y : Euc d)
    (p : ℝ × Euc d) : IsDevolderPairOn s f δ L y p = ∀ x ∈ s, p.1 + ⟪p.2, x - y⟫_ℝ ≤ f x ∧
      f x ≤ p.1 + ⟪p.2, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 + δ := rfl
@[simp, grind =] theorem isDevolderPairOn_iff : IsDevolderPairOn s f δ L y p ↔
    ∀ x ∈ s, p.1 + ⟪p.2, x - y⟫_ℝ ≤ f x ∧ f x ≤ p.1 + ⟪p.2, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 + δ :=
  Iff.rfl

/-- Global Devolder–Glineur–Nesterov `(δ, L)`-inexact first-order pair on `ℝ^d`. -/
def IsDevolderPair (f : Euc d → ℝ) (δ L : ℝ) (y : Euc d) (p : ℝ × Euc d) : Prop :=
  ∀ x, p.1 + ⟪p.2, x - y⟫_ℝ ≤ f x ∧ f x ≤ p.1 + ⟪p.2, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 + δ
theorem isDevolderPair_def (f : Euc d → ℝ) (δ L : ℝ) (y : Euc d) (p : ℝ × Euc d) :
    IsDevolderPair f δ L y p = ∀ x, p.1 + ⟪p.2, x - y⟫_ℝ ≤ f x ∧
      f x ≤ p.1 + ⟪p.2, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 + δ := rfl
@[simp, grind =] theorem isDevolderPair_iff : IsDevolderPair f δ L y p ↔
    ∀ x, p.1 + ⟪p.2, x - y⟫_ℝ ≤ f x ∧ f x ≤ p.1 + ⟪p.2, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 + δ :=
  Iff.rfl
theorem isDevolderPairOn_univ_iff :
    IsDevolderPairOn Set.univ f δ L y p ↔ IsDevolderPair f δ L y p := by
  simp [IsDevolderPairOn, IsDevolderPair]

/-- Devolder–Glineur–Nesterov `(δ, L)`-oracle on `s`. -/
def IsDevolderOracleOn (s : Set (Euc d)) (f : Euc d → ℝ) (δ L : ℝ)
    (oracle : Euc d → ℝ × Euc d) : Prop := ∀ y ∈ s, IsDevolderPairOn s f δ L y (oracle y)
theorem isDevolderOracleOn_def (s : Set (Euc d)) (f : Euc d → ℝ) (δ L : ℝ)
    (oracle : Euc d → ℝ × Euc d) :
    IsDevolderOracleOn s f δ L oracle = ∀ y ∈ s, IsDevolderPairOn s f δ L y (oracle y) := rfl
@[simp, grind =] theorem isDevolderOracleOn_iff :
    IsDevolderOracleOn s f δ L oracle ↔ ∀ y ∈ s, IsDevolderPairOn s f δ L y (oracle y) := Iff.rfl

end FirstOrderOracles

/-! ### 3. Separation Oracles and Deep Interior (`C_{-δ}`) -/

/-- Feasibility flag returned by a separation oracle. -/
inductive SepFlag : Type
  /-- The queried point lies in the constraint set. -/
  | feasible
  /-- The queried point lies outside the constraint set and is accompanied by a normal vector. -/
  | infeasible
  deriving DecidableEq, Repr

/-- A separation oracle response `(flag, g̃) ∈ {feasible, infeasible} × ℝ^d`. -/
abbrev SepResponse (d : ℕ) : Type := SepFlag × Euc d

section SeparationOracles
variable {d : ℕ} {C K : Set (Euc d)} {R η δ δ₁ δ₂ ρ : ℝ} {g x₀ x : Euc d} {r : SepResponse d}
  {sep : Euc d → SepResponse d}

/-- Closed halfspace `H(g, x₀) = {x | ⟪g, x⟫_ℝ ≤ ⟪g, x₀⟫_ℝ}` with outer normal `g` through `x₀`. -/
def sepHalfspace (g x₀ : Euc d) : Set (Euc d) := {x | ⟪g, x⟫_ℝ ≤ ⟪g, x₀⟫_ℝ}
theorem sepHalfspace_def (g x₀ : Euc d) : sepHalfspace g x₀ = {x | ⟪g, x⟫_ℝ ≤ ⟪g, x₀⟫_ℝ} := rfl
@[simp, grind =] theorem mem_sepHalfspace_iff : x ∈ sepHalfspace g x₀ ↔ ⟪g, x⟫_ℝ ≤ ⟪g, x₀⟫_ℝ :=
  Iff.rfl
theorem self_mem_sepHalfspace (g x₀ : Euc d) : x₀ ∈ sepHalfspace g x₀ := by
  rw [mem_sepHalfspace_iff]

/-- Every closed halfspace `sepHalfspace g x₀` is convex. -/
theorem convex_sepHalfspace (g x₀ : Euc d) : Convex ℝ (sepHalfspace g x₀) := by
  intro x hx y hy a b ha hb hab
  rw [mem_sepHalfspace_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc a * ⟪g, x⟫_ℝ + b * ⟪g, y⟫_ℝ
      ≤ a * ⟪g, x₀⟫_ℝ + b * ⟪g, x₀⟫_ℝ :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * ⟪g, x₀⟫_ℝ := by ring
    _ = ⟪g, x₀⟫_ℝ := by rw [hab, one_mul]

/-- Every halfspace `sepHalfspace g x₀` is topologically closed. -/
theorem isClosed_sepHalfspace (g x₀ : Euc d) : IsClosed (sepHalfspace g x₀) :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- The set `C_{-δ} = {x ∈ C | closedBall x δ ⊆ C}` of `δ`-deep points of `C`. -/
def deepInterior (C : Set (Euc d)) (δ : ℝ) : Set (Euc d) := {x ∈ C | Metric.closedBall x δ ⊆ C}
theorem deepInterior_def (C : Set (Euc d)) (δ : ℝ) :
    deepInterior C δ = {x ∈ C | Metric.closedBall x δ ⊆ C} := rfl
@[simp, grind =] theorem mem_deepInterior_iff :
    x ∈ deepInterior C δ ↔ x ∈ C ∧ Metric.closedBall x δ ⊆ C := Iff.rfl
theorem deepInterior_subset (C : Set (Euc d)) (δ : ℝ) : deepInterior C δ ⊆ C := fun _ hx ↦ hx.1
@[simp] theorem deepInterior_zero (C : Set (Euc d)) : deepInterior C 0 = C := by
  ext x; simp [deepInterior]

/-- Antitonicity of `deepInterior C δ` in the depth parameter `δ`. -/
theorem deepInterior_anti (C : Set (Euc d)) (hδ : δ₁ ≤ δ₂) :
    deepInterior C δ₂ ⊆ deepInterior C δ₁ :=
  fun _ hx ↦ ⟨hx.1, (Metric.closedBall_subset_closedBall hδ).trans hx.2⟩

/-- If `C` is convex, then `deepInterior C δ` is convex for every `δ : ℝ`. -/
theorem convex_deepInterior (hC : Convex ℝ C) (δ : ℝ) : Convex ℝ (deepInterior C δ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hC hx.1 hy.1 ha hb hab, fun z hz ↦ ?_⟩
  let u := z - (a • x + b • y)
  have hu : ‖u‖ ≤ δ := by simpa [u, dist_eq_norm] using hz
  have heq : a • (x + u) + b • (y + u) = z := by
    calc a • (x + u) + b • (y + u)
        = (a • x + b • y) + (a + b) • u := by rw [smul_add, smul_add, add_smul]; abel
      _ = z := by rw [hab, one_smul]; dsimp [u]; abel
  exact heq ▸ hC (hx.2 (by simpa [dist_eq_norm] using hu))
    (hy.2 (by simpa [dist_eq_norm] using hu)) ha hb hab

/-- If `C` is closed, then `deepInterior C δ` is closed for every `δ : ℝ`. -/
theorem isClosed_deepInterior (hC : IsClosed C) (δ : ℝ) : IsClosed (deepInterior C δ) := by
  have heq : deepInterior C δ = C ∩ ⋂ u : {v : Euc d // ‖v‖ ≤ δ}, {x | x + u.1 ∈ C} := by
    ext x
    simp only [mem_deepInterior_iff, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
    refine and_congr_right fun _ ↦ ⟨fun h u hu ↦ h (by simpa [dist_eq_norm] using hu),
      fun h z hz ↦ by
        simpa only [add_sub_cancel] using h (z - x) (by simpa [dist_eq_norm] using hz)⟩
  exact heq ▸ hC.inter (isClosed_iInter fun _ ↦ hC.preimage (continuous_id.add continuous_const))

/-- If `closedBall c₀ ρ ⊆ C` and `0 ≤ δ`, then `closedBall c₀ (ρ - δ) ⊆ deepInterior C δ`. -/
theorem closedBall_subset_deepInterior {c₀ : Euc d} (hδ : 0 ≤ δ)
    (hball : Metric.closedBall c₀ ρ ⊆ C) : Metric.closedBall c₀ (ρ - δ) ⊆ deepInterior C δ := by
  intro x hx
  refine ⟨hball (Metric.closedBall_subset_closedBall (by linarith) hx), fun z hz ↦ hball ?_⟩
  rw [Metric.mem_closedBall] at hx hz ⊢
  linarith [dist_triangle z x c₀]

/-- Exact (`0`-approximate) separation response for `K` at `x`. -/
def IsExactSepResponse (K : Set (Euc d)) (x : Euc d) (r : SepResponse d) : Prop :=
  (x ∈ K → r.1 = .feasible) ∧ (x ∉ K → r.1 = .infeasible ∧ ‖r.2‖ = 1 ∧ K ⊆ sepHalfspace r.2 x)
theorem isExactSepResponse_def (K : Set (Euc d)) (x : Euc d) (r : SepResponse d) :
    IsExactSepResponse K x r = ((x ∈ K → r.1 = .feasible) ∧
      (x ∉ K → r.1 = .infeasible ∧ ‖r.2‖ = 1 ∧ K ⊆ sepHalfspace r.2 x)) := rfl
@[simp, grind =] theorem isExactSepResponse_iff :
    IsExactSepResponse K x r ↔ (x ∈ K → r.1 = .feasible) ∧
      (x ∉ K → r.1 = .infeasible ∧ ‖r.2‖ = 1 ∧ K ⊆ sepHalfspace r.2 x) := Iff.rfl

theorem IsExactSepResponse.feasible_iff (hr : IsExactSepResponse K x r) :
    r.1 = .feasible ↔ x ∈ K := by
  refine ⟨fun hf ↦ by_contra fun hx ↦ ?_, hr.1⟩
  have hi := (hr.2 hx).1; rw [hf] at hi; exact SepFlag.noConfusion hi

theorem IsExactSepResponse.infeasible_iff (hr : IsExactSepResponse K x r) :
    r.1 = .infeasible ↔ x ∉ K := by
  refine ⟨fun hi hx ↦ ?_, fun hx ↦ (hr.2 hx).1⟩
  have hf := hr.1 hx; rw [hi] at hf; exact SepFlag.noConfusion hf

/-- Global exact separation oracle for `K`. -/
def IsExactSepOracle (K : Set (Euc d)) (sep : Euc d → SepResponse d) : Prop :=
  ∀ x, IsExactSepResponse K x (sep x)
theorem isExactSepOracle_def (K : Set (Euc d)) (sep : Euc d → SepResponse d) :
    IsExactSepOracle K sep = ∀ x, IsExactSepResponse K x (sep x) := rfl
@[simp, grind =] theorem isExactSepOracle_iff :
    IsExactSepOracle K sep ↔ ∀ x, IsExactSepResponse K x (sep x) := Iff.rfl

/-- Every point outside a nonempty closed convex set `K` admits a unit vector `g` with
`K ⊆ sepHalfspace g x`. -/
theorem exists_unit_sepHalfspace_of_notMem (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hx : x ∉ K) : ∃ g : Euc d, ‖g‖ = 1 ∧ K ⊆ sepHalfspace g x := by
  let p := Optimization.metricProj K x
  have hp_mem : p ∈ K := Optimization.metricProj_mem hne hclosed hconv x
  have hnorm_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx (h ▸ hp_mem))
  refine ⟨‖x - p‖⁻¹ • (x - p), ?_, fun y hy ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  · rw [mem_sepHalfspace_iff, real_inner_smul_left, real_inner_smul_left]
    have hvar := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hy
    have hid : ⟪x - p, y⟫_ℝ - ⟪x - p, x⟫_ℝ = ⟪x - p, y - p⟫_ℝ - ‖x - p‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_right, ← inner_sub_right]; congr 1; abel
    have hdiff : ⟪x - p, y⟫_ℝ - ⟪x - p, x⟫_ℝ ≤ 0 := by nlinarith [sq_nonneg ‖x - p‖]
    nlinarith [inv_nonneg.mpr hnorm_pos.le]

/-- `η`-approximate separation response for `C` at `x` with radius scale `R`. -/
def IsApproxSepResponse (C : Set (Euc d)) (R η : ℝ) (x : Euc d) (r : SepResponse d) : Prop :=
  (x ∈ C → r.1 = .feasible) ∧ (x ∉ C → r.1 = .infeasible ∧ ‖r.2‖ = 1 ∧
    ∃ g : Euc d, ‖g‖ = 1 ∧ C ⊆ sepHalfspace g x ∧ ‖r.2 - g‖ ≤ η / (4 * R))
theorem isApproxSepResponse_def (C : Set (Euc d)) (R η : ℝ) (x : Euc d) (r : SepResponse d) :
    IsApproxSepResponse C R η x r = ((x ∈ C → r.1 = .feasible) ∧
      (x ∉ C → r.1 = .infeasible ∧ ‖r.2‖ = 1 ∧
        ∃ g : Euc d, ‖g‖ = 1 ∧ C ⊆ sepHalfspace g x ∧ ‖r.2 - g‖ ≤ η / (4 * R))) := rfl
@[simp, grind =] theorem isApproxSepResponse_iff :
    IsApproxSepResponse C R η x r ↔ (x ∈ C → r.1 = .feasible) ∧
      (x ∉ C → r.1 = .infeasible ∧ ‖r.2‖ = 1 ∧
        ∃ g : Euc d, ‖g‖ = 1 ∧ C ⊆ sepHalfspace g x ∧ ‖r.2 - g‖ ≤ η / (4 * R)) := Iff.rfl

theorem IsApproxSepResponse.feasible_iff (hr : IsApproxSepResponse C R η x r) :
    r.1 = .feasible ↔ x ∈ C := by
  refine ⟨fun hf ↦ by_contra fun hx ↦ ?_, hr.1⟩
  have hi := (hr.2 hx).1; rw [hf] at hi; exact SepFlag.noConfusion hi

theorem IsApproxSepResponse.infeasible_iff (hr : IsApproxSepResponse C R η x r) :
    r.1 = .infeasible ↔ x ∉ C := by
  refine ⟨fun hi hx ↦ ?_, fun hx ↦ (hr.2 hx).1⟩
  have hf := hr.1 hx; rw [hi] at hf; exact SepFlag.noConfusion hf

theorem IsExactSepResponse.isApproxSepResponse (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hr : IsExactSepResponse C x r) : IsApproxSepResponse C R η x r :=
  ⟨hr.1, fun hx ↦ ⟨(hr.2 hx).1, (hr.2 hx).2.1, r.2, (hr.2 hx).2.1, (hr.2 hx).2.2,
    by rw [sub_self, norm_zero]; exact div_nonneg hη (mul_nonneg (by norm_num) hR)⟩⟩

/-- At `η = 0` and `R > 0`, `IsApproxSepResponse` reduces to `IsExactSepResponse`. -/
theorem isApproxSepResponse_zero_iff (hR : 0 < R) :
    IsApproxSepResponse C R 0 x r ↔ IsExactSepResponse C x r := by
  refine ⟨fun hr ↦ ⟨hr.1, fun hx ↦ ?_⟩, fun hr ↦ hr.isApproxSepResponse hR.le le_rfl⟩
  obtain ⟨hi, hu, g, -, hsub, hdist⟩ := hr.2 hx
  rw [zero_div, norm_le_zero_iff, sub_eq_zero] at hdist
  exact ⟨hi, hu, hdist.symm ▸ hsub⟩

/-- `η`-approximate separation oracle for `C` over query points in `closedBall 0 R`. -/
def IsApproxSepOracle (C : Set (Euc d)) (R η : ℝ) (sep : Euc d → SepResponse d) : Prop :=
  ∀ x ∈ Metric.closedBall 0 R, IsApproxSepResponse C R η x (sep x)
theorem isApproxSepOracle_def (C : Set (Euc d)) (R η : ℝ) (sep : Euc d → SepResponse d) :
    IsApproxSepOracle C R η sep =
      ∀ x ∈ Metric.closedBall 0 R, IsApproxSepResponse C R η x (sep x) := rfl
@[simp, grind =] theorem isApproxSepOracle_iff :
    IsApproxSepOracle C R η sep ↔
      ∀ x ∈ Metric.closedBall 0 R, IsApproxSepResponse C R η x (sep x) := Iff.rfl

end SeparationOracles

/-! ### 4. Optimal Values and Optimization Instance Families -/

section ProblemClasses
variable {d : ℕ} {X Y C Z : Set (Euc d)} {f g : Euc d → ℝ} {M α R ρ δ : ℝ}

/-- Optimal objective value `inf_{x ∈ X} f(x)` over a constraint set `X`. -/
def optVal (X : Set (Euc d)) (f : Euc d → ℝ) : ℝ := sInf (f '' X)
theorem optVal_def (X : Set (Euc d)) (f : Euc d → ℝ) : optVal X f = sInf (f '' X) := rfl
theorem optVal_le_of_mem (hbdd : BddBelow (f '' X)) {x : Euc d} (hx : x ∈ X) : optVal X f ≤ f x :=
  csInf_le hbdd ⟨x, hx, rfl⟩
theorem le_optVal_iff (hne : X.Nonempty) (hbdd : BddBelow (f '' X)) {c : ℝ} :
    c ≤ optVal X f ↔ ∀ x ∈ X, c ≤ f x := by
  rw [optVal_def, le_csInf_iff hbdd (hne.image f), Set.forall_mem_image]
theorem bddBelow_image_of_isMinOn {xStar : Euc d} (hmin : IsMinOn f X xStar) : BddBelow (f '' X) :=
  ⟨f xStar, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
theorem optVal_eq_of_isMinOn {xStar : Euc d} (hx : xStar ∈ X) (hmin : IsMinOn f X xStar) :
    optVal X f = f xStar := by
  have hbdd := bddBelow_image_of_isMinOn hmin
  exact le_antisymm (optVal_le_of_mem hbdd hx) ((le_optVal_iff ⟨xStar, hx⟩ hbdd).mpr hmin)
theorem optVal_mono_set (hXY : X ⊆ Y) (hne : X.Nonempty) (hbdd : BddBelow (f '' Y)) :
    optVal Y f ≤ optVal X f :=
  (le_optVal_iff hne (hbdd.mono (Set.image_mono hXY))).mpr fun _ hx ↦
    optVal_le_of_mem hbdd (hXY hx)

/-- Uniform pointwise closeness `|f x - g x| ≤ δ` on nonempty `X` implies
`|optVal X f - optVal X g| ≤ δ`. -/
theorem abs_optVal_sub_le_of_forall_abs_sub_le (hne : X.Nonempty) (hf : BddBelow (f '' X))
    (hg : BddBelow (g '' X)) (hclose : ∀ x ∈ X, |f x - g x| ≤ δ) :
    |optVal X f - optVal X g| ≤ δ := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hle := (le_optVal_iff hne hf).mpr fun x hx ↦
      show optVal X g - δ ≤ f x by linarith [optVal_le_of_mem hg hx, (abs_le.mp (hclose x hx)).1]
    linarith
  · have hle := (le_optVal_iff hne hg).mpr fun x hx ↦
      show optVal X f - δ ≤ g x by linarith [optVal_le_of_mem hf hx, (abs_le.mp (hclose x hx)).2]
    linarith

/-- Any continuous real-valued function is bounded below on any compact subset `C`. -/
theorem bddBelow_image_of_isCompact (hC : IsCompact C) (hf : Continuous f) : BddBelow (f '' C) :=
  (hC.image hf).bddBelow

/-- Nonsmooth Lipschitz convex instance family `ℱ⁰(M, R)` over ground set `X`. -/
def InClassF0 (X : Set (Euc d)) (M R : ℝ) (f : Euc d → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ IsMLipschitz M f ∧ ∃ xStar ∈ X ∩ Metric.closedBall 0 R, IsMinOn f X xStar
theorem inClassF0_def (X : Set (Euc d)) (M R : ℝ) (f : Euc d → ℝ) :
    InClassF0 X M R f = (ConvexOn ℝ Set.univ f ∧ IsMLipschitz M f ∧
      ∃ xStar ∈ X ∩ Metric.closedBall 0 R, IsMinOn f X xStar) := rfl
@[simp, grind =] theorem inClassF0_iff : InClassF0 X M R f ↔ ConvexOn ℝ Set.univ f ∧
    IsMLipschitz M f ∧ ∃ xStar ∈ X ∩ Metric.closedBall 0 R, IsMinOn f X xStar := Iff.rfl
theorem InClassF0.bddBelow_image (hf : InClassF0 X M R f) : BddBelow (f '' X) := by
  obtain ⟨_, _, _, _, hmin⟩ := hf; exact bddBelow_image_of_isMinOn hmin

/-- Smooth Lipschitz convex instance family `ℱ¹(M, α, R)` over ground set `X`. -/
def InClassF1 (X : Set (Euc d)) (M α R : ℝ) (f : Euc d → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ IsMLipschitz M f ∧ IsAlphaSmooth α f ∧
    ∃ xStar ∈ X ∩ Metric.closedBall 0 R, IsMinOn f X xStar
theorem inClassF1_def (X : Set (Euc d)) (M α R : ℝ) (f : Euc d → ℝ) :
    InClassF1 X M α R f = (ConvexOn ℝ Set.univ f ∧ IsMLipschitz M f ∧ IsAlphaSmooth α f ∧
      ∃ xStar ∈ X ∩ Metric.closedBall 0 R, IsMinOn f X xStar) := rfl
@[simp, grind =] theorem inClassF1_iff : InClassF1 X M α R f ↔ ConvexOn ℝ Set.univ f ∧
    IsMLipschitz M f ∧ IsAlphaSmooth α f ∧ ∃ xStar ∈ X ∩ Metric.closedBall 0 R, IsMinOn f X xStar :=
  Iff.rfl
theorem InClassF1.inClassF0 (hf : InClassF1 X M α R f) : InClassF0 X M R f :=
  ⟨hf.1, hf.2.1, hf.2.2.2⟩

/-- Constrained convex instance family `ℐ(M, R, ρ)`. -/
def InClassI (M R ρ : ℝ) (f : Euc d → ℝ) (C : Set (Euc d)) : Prop :=
  ConvexOn ℝ Set.univ f ∧ IsMLipschitz M f ∧ IsCompact C ∧ Convex ℝ C ∧
    C ⊆ Metric.closedBall 0 R ∧ ∃ c₀, Metric.closedBall c₀ ρ ⊆ C
theorem inClassI_def (M R ρ : ℝ) (f : Euc d → ℝ) (C : Set (Euc d)) :
    InClassI M R ρ f C = (ConvexOn ℝ Set.univ f ∧ IsMLipschitz M f ∧ IsCompact C ∧
      Convex ℝ C ∧ C ⊆ Metric.closedBall 0 R ∧ ∃ c₀, Metric.closedBall c₀ ρ ⊆ C) := rfl
@[simp, grind =] theorem inClassI_iff : InClassI M R ρ f C ↔ ConvexOn ℝ Set.univ f ∧
    IsMLipschitz M f ∧ IsCompact C ∧ Convex ℝ C ∧ C ⊆ Metric.closedBall 0 R ∧
      ∃ c₀, Metric.closedBall c₀ ρ ⊆ C := Iff.rfl

theorem InClassI.bddBelow_image (h : InClassI M R ρ f C) : BddBelow (f '' C) :=
  bddBelow_image_of_isCompact h.2.2.1 h.2.1.continuous
theorem InClassI.bddBelow_image_inter (h : InClassI M R ρ f C) (Z : Set (Euc d)) :
    BddBelow (f '' (C ∩ Z)) := h.bddBelow_image.mono (Set.image_mono Set.inter_subset_left)
theorem InClassI.nonempty_of_nonneg (h : InClassI M R ρ f C) (hρ : 0 ≤ ρ) : C.Nonempty := by
  obtain ⟨c₀, hc₀⟩ := h.2.2.2.2.2; exact ⟨c₀, hc₀ (Metric.mem_closedBall_self hρ)⟩
theorem InClassI.exists_isMinOn (h : InClassI M R ρ f C) (hρ : 0 ≤ ρ) :
    ∃ xStar ∈ C, IsMinOn f C xStar :=
  h.2.2.1.exists_isMinOn (h.nonempty_of_nonneg hρ) h.2.1.continuous.continuousOn

/-- Deep-minimizer constrained instance family `ℐ⋆(M, R, ρ)` with ground constraint `Z`. -/
def InClassIStar (Z : Set (Euc d)) (M R ρ : ℝ) (f : Euc d → ℝ) (C : Set (Euc d)) : Prop :=
  InClassI M R ρ f C ∧ ∃ xStar ∈ deepInterior C ρ ∩ Z, IsMinOn f (C ∩ Z) xStar
theorem inClassIStar_def (Z : Set (Euc d)) (M R ρ : ℝ) (f : Euc d → ℝ) (C : Set (Euc d)) :
    InClassIStar Z M R ρ f C =
      (InClassI M R ρ f C ∧ ∃ xStar ∈ deepInterior C ρ ∩ Z, IsMinOn f (C ∩ Z) xStar) := rfl
@[simp, grind =] theorem inClassIStar_iff : InClassIStar Z M R ρ f C ↔
    InClassI M R ρ f C ∧ ∃ xStar ∈ deepInterior C ρ ∩ Z, IsMinOn f (C ∩ Z) xStar := Iff.rfl

/-- Deeply feasible constrained instance family `ℐ_Z^deep(M, R, ρ)`. -/
def InClassIDeepFeas (Z : Set (Euc d)) (M R ρ : ℝ) (f : Euc d → ℝ) (C : Set (Euc d)) : Prop :=
  InClassI M R ρ f C ∧ (deepInterior C ρ ∩ Z).Nonempty ∧ BddBelow (f '' (C ∩ Z))
theorem inClassIDeepFeas_def (Z : Set (Euc d)) (M R ρ : ℝ) (f : Euc d → ℝ) (C : Set (Euc d)) :
    InClassIDeepFeas Z M R ρ f C =
      (InClassI M R ρ f C ∧ (deepInterior C ρ ∩ Z).Nonempty ∧ BddBelow (f '' (C ∩ Z))) := rfl
@[simp, grind =] theorem inClassIDeepFeas_iff : InClassIDeepFeas Z M R ρ f C ↔
    InClassI M R ρ f C ∧ (deepInterior C ρ ∩ Z).Nonempty ∧ BddBelow (f '' (C ∩ Z)) := Iff.rfl

/-- Every instance in `InClassIStar Z M R ρ` belongs to `InClassIDeepFeas Z M R ρ`. -/
theorem InClassIStar.inClassIDeepFeas (h : InClassIStar Z M R ρ f C) :
    InClassIDeepFeas Z M R ρ f C := by
  obtain ⟨hI, xStar, hxStar, _⟩ := h; exact ⟨hI, ⟨xStar, hxStar⟩, hI.bddBelow_image_inter Z⟩

end ProblemClasses

/-! ### 5. Convex/Smooth Extension Predicates and Adaptive `T`-Step Black-Box Algorithms -/

section Extensions
variable {d T : ℕ} {R M' α' : ℝ} {xs : Fin T → Euc d} {pairs : Fin T → ℝ × Euc d}
  {resps : Fin T → SepResponse d} {F S : Euc d → ℝ} {K : Set (Euc d)}

/-- Global `M'`-Lipschitz convex extension `F` of first-order pairs `pairs` at `xs`. -/
def IsLipschitzExtension (M' : ℝ) (xs : Fin T → Euc d) (pairs : Fin T → ℝ × Euc d)
    (F : Euc d → ℝ) : Prop := ConvexOn ℝ Set.univ F ∧ IsMLipschitz M' F ∧
    ∀ t : Fin T, F (xs t) = (pairs t).1 ∧ (pairs t).2 ∈ Optimization.hilbertSubdiff F (xs t)
theorem isLipschitzExtension_def (M' : ℝ) (xs : Fin T → Euc d) (pairs : Fin T → ℝ × Euc d)
    (F : Euc d → ℝ) : IsLipschitzExtension M' xs pairs F = (ConvexOn ℝ Set.univ F ∧
      IsMLipschitz M' F ∧ ∀ t : Fin T, F (xs t) = (pairs t).1 ∧
        (pairs t).2 ∈ Optimization.hilbertSubdiff F (xs t)) := rfl
@[simp, grind =] theorem isLipschitzExtension_iff : IsLipschitzExtension M' xs pairs F ↔
    ConvexOn ℝ Set.univ F ∧ IsMLipschitz M' F ∧
      ∀ t : Fin T, F (xs t) = (pairs t).1 ∧ (pairs t).2 ∈ Optimization.hilbertSubdiff F (xs t) :=
  Iff.rfl

/-- Closed-ball `M'`-Lipschitz convex extension `F` on `closedBall 0 R` of `pairs` at `xs`. -/
def IsLipschitzExtensionOnBall (R M' : ℝ) (xs : Fin T → Euc d) (pairs : Fin T → ℝ × Euc d)
    (F : Euc d → ℝ) : Prop :=
  ConvexOn ℝ (Metric.closedBall 0 R) F ∧ IsMLipschitzOn (Metric.closedBall 0 R) M' F ∧
    ∀ t : Fin T, F (xs t) = (pairs t).1 ∧
      (pairs t).2 ∈ Optimization.subdiffOn (Metric.closedBall 0 R) F (xs t)
theorem isLipschitzExtensionOnBall_def (R M' : ℝ) (xs : Fin T → Euc d) (pairs : Fin T → ℝ × Euc d)
    (F : Euc d → ℝ) : IsLipschitzExtensionOnBall R M' xs pairs F =
      (ConvexOn ℝ (Metric.closedBall 0 R) F ∧ IsMLipschitzOn (Metric.closedBall 0 R) M' F ∧
        ∀ t : Fin T, F (xs t) = (pairs t).1 ∧
          (pairs t).2 ∈ Optimization.subdiffOn (Metric.closedBall 0 R) F (xs t)) := rfl
@[simp, grind =] theorem isLipschitzExtensionOnBall_iff :
    IsLipschitzExtensionOnBall R M' xs pairs F ↔
      ConvexOn ℝ (Metric.closedBall 0 R) F ∧ IsMLipschitzOn (Metric.closedBall 0 R) M' F ∧
        ∀ t : Fin T, F (xs t) = (pairs t).1 ∧
          (pairs t).2 ∈ Optimization.subdiffOn (Metric.closedBall 0 R) F (xs t) := Iff.rfl

theorem IsLipschitzExtension.isLipschitzExtensionOnBall (hxs : ∀ t, xs t ∈ Metric.closedBall 0 R)
    (hF : IsLipschitzExtension M' xs pairs F) : IsLipschitzExtensionOnBall R M' xs pairs F :=
  ⟨hF.1.subset (subset_univ _) (convex_closedBall 0 R), hF.2.1.isMLipschitzOn _,
    fun t ↦ ⟨(hF.2.2 t).1, Optimization.hilbertSubdiff_subset_subdiffOn (hxs t) (hF.2.2 t).2⟩⟩

/-- Closed-ball `α'`-smooth `M'`-Lipschitz convex extension `S` on `closedBall 0 R`. -/
def IsSmoothExtensionOnBall (R M' α' : ℝ) (xs : Fin T → Euc d) (pairs : Fin T → ℝ × Euc d)
    (S : Euc d → ℝ) : Prop :=
  ConvexOn ℝ (Metric.closedBall 0 R) S ∧ IsMLipschitzOn (Metric.closedBall 0 R) M' S ∧
    IsAlphaSmoothOn (Metric.closedBall 0 R) α' S ∧
    ∀ t : Fin T, S (xs t) = (pairs t).1 ∧ gradient S (xs t) = (pairs t).2
theorem isSmoothExtensionOnBall_def (R M' α' : ℝ) (xs : Fin T → Euc d) (pairs : Fin T → ℝ × Euc d)
    (S : Euc d → ℝ) : IsSmoothExtensionOnBall R M' α' xs pairs S =
      (ConvexOn ℝ (Metric.closedBall 0 R) S ∧ IsMLipschitzOn (Metric.closedBall 0 R) M' S ∧
        IsAlphaSmoothOn (Metric.closedBall 0 R) α' S ∧
        ∀ t : Fin T, S (xs t) = (pairs t).1 ∧ gradient S (xs t) = (pairs t).2) := rfl
@[simp, grind =] theorem isSmoothExtensionOnBall_iff :
    IsSmoothExtensionOnBall R M' α' xs pairs S ↔
      ConvexOn ℝ (Metric.closedBall 0 R) S ∧ IsMLipschitzOn (Metric.closedBall 0 R) M' S ∧
        IsAlphaSmoothOn (Metric.closedBall 0 R) α' S ∧
        ∀ t : Fin T, S (xs t) = (pairs t).1 ∧ gradient S (xs t) = (pairs t).2 := Iff.rfl

/-- Global `α'`-smooth `M'`-Lipschitz convex extension `S` of `pairs` at `xs`. -/
def IsSmoothExtension (M' α' : ℝ) (xs : Fin T → Euc d) (pairs : Fin T → ℝ × Euc d)
    (S : Euc d → ℝ) : Prop := ConvexOn ℝ Set.univ S ∧ IsMLipschitz M' S ∧ IsAlphaSmooth α' S ∧
    ∀ t : Fin T, S (xs t) = (pairs t).1 ∧ gradient S (xs t) = (pairs t).2
theorem isSmoothExtension_def (M' α' : ℝ) (xs : Fin T → Euc d) (pairs : Fin T → ℝ × Euc d)
    (S : Euc d → ℝ) : IsSmoothExtension M' α' xs pairs S = (ConvexOn ℝ Set.univ S ∧
      IsMLipschitz M' S ∧ IsAlphaSmooth α' S ∧
      ∀ t : Fin T, S (xs t) = (pairs t).1 ∧ gradient S (xs t) = (pairs t).2) := rfl
@[simp, grind =] theorem isSmoothExtension_iff : IsSmoothExtension M' α' xs pairs S ↔
    ConvexOn ℝ Set.univ S ∧ IsMLipschitz M' S ∧ IsAlphaSmooth α' S ∧
      ∀ t : Fin T, S (xs t) = (pairs t).1 ∧ gradient S (xs t) = (pairs t).2 := Iff.rfl

theorem IsSmoothExtension.isSmoothExtensionOnBall (hS : IsSmoothExtension M' α' xs pairs S)
    (R : ℝ) : IsSmoothExtensionOnBall R M' α' xs pairs S :=
  ⟨hS.1.subset (subset_univ _) (convex_closedBall 0 R), hS.2.1.isMLipschitzOn _,
    hS.2.2.1.isAlphaSmoothOn _, hS.2.2.2⟩
theorem IsSmoothExtension.isLipschitzExtension (hS : IsSmoothExtension M' α' xs pairs S) :
    IsLipschitzExtension M' xs pairs S :=
  ⟨hS.1, hS.2.1, fun t ↦ ⟨(hS.2.2.2 t).1,
    (hS.2.2.2 t).2 ▸ gradient_mem_hilbertSubdiff hS.1 (hS.2.2.1.1 (xs t))⟩⟩

/-- Convex separation extension `K` of separation responses `resps` at query points `xs`. -/
def IsConvexSepExtension (xs : Fin T → Euc d) (resps : Fin T → SepResponse d)
    (K : Set (Euc d)) : Prop :=
  K.Nonempty ∧ Convex ℝ K ∧ ∀ t : Fin T, IsExactSepResponse K (xs t) (resps t)
theorem isConvexSepExtension_def (xs : Fin T → Euc d) (resps : Fin T → SepResponse d)
    (K : Set (Euc d)) : IsConvexSepExtension xs resps K =
      (K.Nonempty ∧ Convex ℝ K ∧ ∀ t : Fin T, IsExactSepResponse K (xs t) (resps t)) := rfl
@[simp, grind =] theorem isConvexSepExtension_iff : IsConvexSepExtension xs resps K ↔
    K.Nonempty ∧ Convex ℝ K ∧ ∀ t : Fin T, IsExactSepResponse K (xs t) (resps t) := Iff.rfl

/-- Any Lipschitz convex extension `F` consistent on repeated query points extends to a global
exact first-order oracle `oracle` for `F` agreeing with `pairs` at every `xs t`. -/
theorem exists_exactFirstOrderOracle_of_isLipschitzExtension
    (hF : IsLipschitzExtension M' xs pairs F)
    (hrep : ∀ s t : Fin T, xs s = xs t → pairs s = pairs t) :
    ∃ oracle : Euc d → ℝ × Euc d,
      IsExactFirstOrderOracle F oracle ∧ ∀ t : Fin T, oracle (xs t) = pairs t := by
  classical
  let orc : Euc d → ℝ × Euc d := fun x ↦
    if h : ∃ s : Fin T, xs s = x then pairs (Classical.choose h)
    else (F x, Classical.choose (nonempty_hilbertSubdiff_of_convexOn hF.1 x))
  refine ⟨orc, fun x ↦ ?_, fun t ↦ ?_⟩
  · dsimp only [orc]; split_ifs with h
    · have hs : xs (Classical.choose h) = x := Classical.choose_spec h
      have hp := hF.2.2 (Classical.choose h)
      generalize Classical.choose h = s₀ at hs hp ⊢
      subst hs; exact ⟨hp.1.symm, hp.2⟩
    · exact ⟨rfl, Classical.choose_spec (nonempty_hilbertSubdiff_of_convexOn hF.1 x)⟩
  · have hex : ∃ s : Fin T, xs s = xs t := ⟨t, rfl⟩
    dsimp only [orc]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hrep (Classical.choose hex) t (Classical.choose_spec hex)

/-- Any closed convex separation extension `K` consistent on repeated query points extends to a
global exact separation oracle `sep` for `K` agreeing with `resps` at every `xs t`. -/
theorem exists_exactSepOracle_of_isConvexSepExtension (hK : IsConvexSepExtension xs resps K)
    (hclosed : IsClosed K) (hrep : ∀ s t : Fin T, xs s = xs t → resps s = resps t) :
    ∃ sep : Euc d → SepResponse d,
      IsExactSepOracle K sep ∧ ∀ t : Fin T, sep (xs t) = resps t := by
  classical
  let defaultSep : Euc d → SepResponse d := fun x ↦
    if hx : x ∈ K then (.feasible, 0)
    else (.infeasible, Classical.choose (exists_unit_sepHalfspace_of_notMem hK.1 hclosed hK.2.1 hx))
  let sep : Euc d → SepResponse d := fun x ↦
    if h : ∃ s : Fin T, xs s = x then resps (Classical.choose h) else defaultSep x
  refine ⟨sep, fun x ↦ ?_, fun t ↦ ?_⟩
  · dsimp only [sep]; split_ifs with h
    · have hs : xs (Classical.choose h) = x := Classical.choose_spec h
      have hp := hK.2.2 (Classical.choose h)
      generalize Classical.choose h = s₀ at hs hp ⊢
      subst hs; exact hp
    · dsimp only [defaultSep]; split_ifs with hx
      · exact ⟨fun _ ↦ rfl, fun hnx ↦ (hnx hx).elim⟩
      · have hg := Classical.choose_spec (exists_unit_sepHalfspace_of_notMem hK.1 hclosed hK.2.1 hx)
        exact ⟨fun hx' ↦ (hx hx').elim, fun _ ↦ ⟨rfl, hg.1, hg.2⟩⟩
  · have hex : ∃ s : Fin T, xs s = xs t := ⟨t, rfl⟩
    dsimp only [sep]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hrep (Classical.choose hex) t (Classical.choose_spec hex)

end Extensions

/-- Causal online first-order procedure mapping prefix queries to a first-order pair. -/
abbrev OnlineFirstOrderProc (d T : ℕ) : Type :=
  (t : Fin T) → (Fin (t.val + 1) → Euc d) → FirstOrderPair d
/-- Causal online filter transforming prefix queries and raw first-order pairs. -/
abbrev OnlineFirstOrderFilter (d T : ℕ) : Type :=
  (t : Fin T) → (Fin (t.val + 1) → Euc d) → (Fin (t.val + 1) → FirstOrderPair d) → FirstOrderPair d
/-- Causal online filter transforming prefix queries and raw separation responses. -/
abbrev OnlineSepFilter (d T : ℕ) : Type :=
  (t : Fin T) → (Fin (t.val + 1) → Euc d) → (Fin (t.val + 1) → SepResponse d) → SepResponse d
/-- Combined per-step first-order and separation oracle response `((f̃, g̃), r̃)`. -/
abbrev ConstrainedOraclePair (d : ℕ) : Type := FirstOrderPair d × SepResponse d

/-- Generic `k`-step prefix transcript builder for causal online black-box transformations. -/
def prefixFilter {E α β : Type*} {T : ℕ} (nextQ : (t : Fin T) → (Fin t.val → α) → E)
    (filter : (t : Fin T) → (Fin (t.val + 1) → E) → (Fin (t.val + 1) → β) → α) :
    (k : ℕ) → k ≤ T → (Fin k → β) → Fin k → α
  | 0, _, _ => Fin.elim0
  | k + 1, hk, raw =>
    let prev := prefixFilter nextQ filter k (Nat.le_of_succ_le hk)
      (fun i ↦ raw ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let xs : Fin (k + 1) → E := fun j ↦ nextQ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
      (fun i ↦ prev ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩)
    fun i ↦ if hi : i.val < k then prev ⟨i.val, hi⟩ else filter ⟨k, hk⟩ xs raw

private lemma prefixFilter_restrict {E α β : Type*} {T : ℕ}
    (nextQ : (t : Fin T) → (Fin t.val → α) → E)
    (filter : (t : Fin T) → (Fin (t.val + 1) → E) → (Fin (t.val + 1) → β) → α)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ T) (raw : Fin k → β) (i : Fin j) :
    prefixFilter nextQ filter k hk raw ⟨i.val, Nat.lt_of_lt_of_le i.isLt hjk⟩ =
      prefixFilter nextQ filter j (le_trans hjk hk)
        (fun m ↦ raw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hjk⟩) i := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hjk; exact Fin.elim0 i
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · rfl
    · have hi : i.val < k := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ hlt)
      dsimp only [prefixFilter]; rw [dite_eq_left_of_eq_true (eq_true hi)]
      exact ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hk) _

private lemma prefixFilter_last {E α β : Type*} {T : ℕ}
    (nextQ : (t : Fin T) → (Fin t.val → α) → E)
    (filter : (t : Fin T) → (Fin (t.val + 1) → E) → (Fin (t.val + 1) → β) → α)
    (raw : Fin T → β) (t : Fin T) :
    prefixFilter nextQ filter T le_rfl raw t = filter t
      (fun j ↦ nextQ ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩
        (fun i ↦ prefixFilter nextQ filter T le_rfl raw ⟨i.val, Nat.lt_of_lt_of_le i.isLt
          (le_trans (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt t.isLt))⟩))
      (fun j ↦ raw ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩) := by
  have h1 := prefixFilter_restrict nextQ filter (j := t.val + 1) (k := T) t.isLt le_rfl raw
    ⟨t.val, Nat.lt_succ_self _⟩
  rw [h1]; dsimp only [prefixFilter]; rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _))]
  refine congrArg (fun q ↦ filter t q _) (funext fun j ↦ congrArg (nextQ _) (funext fun i ↦ ?_))
  exact (prefixFilter_restrict nextQ filter (j := t.val) (k := T) (Nat.le_of_lt t.isLt) le_rfl raw
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩).symm

private lemma prefixFilter_eq_of_forall {E α : Type*} {T : ℕ}
    (nextQ : (t : Fin T) → (Fin t.val → α) → E) (oracle : E → α) (pairs : Fin T → α)
    (heq : ∀ t : Fin T,
      pairs t = oracle (nextQ t (fun i ↦ pairs ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩))) :
    prefixFilter nextQ (fun _ xs _ ↦ oracle (xs (Fin.last _))) T le_rfl (fun _ ↦ ()) = pairs := by
  funext ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [prefixFilter_last, heq ⟨n, hn⟩]; dsimp only [Fin.last]
    exact congrArg oracle (congrArg (nextQ _) (funext fun ⟨i, hi⟩ ↦ ih i hi (Nat.lt_trans hi hn)))

/-- Adaptive `T`-step deterministic black-box first-order optimization algorithm. -/
structure FirstOrderAlg (d T : ℕ) where
  /-- Next query point `x_t` chosen at step `t` from the previous `t` first-order pairs. -/
  nextQuery : (t : Fin T) → (Fin t.val → FirstOrderPair d) → Euc d
  /-- Final candidate solution output after receiving all `T` first-order pairs. -/
  output : (Fin T → FirstOrderPair d) → Euc d

namespace FirstOrderAlg
variable {d T : ℕ}

/-- Output returned by `alg` on a given `T`-step transcript of first-order pairs. -/
def runWithResponses (alg : FirstOrderAlg d T) (pairs : Fin T → FirstOrderPair d) : Euc d :=
  alg.output pairs
@[simp, grind =] theorem runWithResponses_def (alg : FirstOrderAlg d T)
    (pairs : Fin T → FirstOrderPair d) : alg.runWithResponses pairs = alg.output pairs := rfl

/-- Sequence of `T` responses collected when `alg` runs against `online`. -/
def responsesOnline (alg : FirstOrderAlg d T) (online : OnlineFirstOrderProc d T) :
    Fin T → FirstOrderPair d :=
  prefixFilter alg.nextQuery (fun t xs _ ↦ online t xs) T le_rfl (fun _ ↦ ())
/-- Sequence of `T` query points issued when `alg` runs against `online`. -/
def queriesOnline (alg : FirstOrderAlg d T) (online : OnlineFirstOrderProc d T) (t : Fin T) :
    Euc d :=
  alg.nextQuery t (fun i ↦ alg.responsesOnline online ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)
/-- Final point output when `alg` runs interactively against `online`. -/
def runOnline (alg : FirstOrderAlg d T) (online : OnlineFirstOrderProc d T) : Euc d :=
  alg.output (alg.responsesOnline online)

theorem runOnline_def (alg : FirstOrderAlg d T) (online : OnlineFirstOrderProc d T) :
    alg.runOnline online = alg.output (alg.responsesOnline online) := rfl
theorem queriesOnline_def (alg : FirstOrderAlg d T) (online : OnlineFirstOrderProc d T)
    (t : Fin T) : alg.queriesOnline online t =
      alg.nextQuery t (fun i ↦ alg.responsesOnline online ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) :=
  rfl
theorem responsesOnline_apply (alg : FirstOrderAlg d T) (online : OnlineFirstOrderProc d T)
    (t : Fin T) : alg.responsesOnline online t =
      online t (fun j ↦ alg.queriesOnline online ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩) :=
  prefixFilter_last alg.nextQuery (fun s xs _ ↦ online s xs) (fun _ ↦ ()) t

/-- Sequence of `T` responses collected when `alg` runs against a stateless `oracle`. -/
def responsesWithOracle (alg : FirstOrderAlg d T) (oracle : Euc d → FirstOrderPair d) :
    Fin T → FirstOrderPair d := alg.responsesOnline (fun _ xs ↦ oracle (xs (Fin.last _)))
/-- Sequence of `T` query points issued when `alg` runs against a stateless `oracle`. -/
def queriesWithOracle (alg : FirstOrderAlg d T) (oracle : Euc d → FirstOrderPair d) :
    Fin T → Euc d := alg.queriesOnline (fun _ xs ↦ oracle (xs (Fin.last _)))
/-- Final point returned when `alg` runs for `T` iterations with access to `oracle`. -/
def runWithOracle (alg : FirstOrderAlg d T) (oracle : Euc d → FirstOrderPair d) : Euc d :=
  alg.output (alg.responsesWithOracle oracle)

theorem runWithOracle_def (alg : FirstOrderAlg d T) (oracle : Euc d → FirstOrderPair d) :
    alg.runWithOracle oracle = alg.output (alg.responsesWithOracle oracle) := rfl
theorem queriesWithOracle_apply (alg : FirstOrderAlg d T) (oracle : Euc d → FirstOrderPair d)
    (t : Fin T) : alg.queriesWithOracle oracle t = alg.nextQuery t
      (fun i ↦ alg.responsesWithOracle oracle ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) := rfl
@[simp] theorem responsesWithOracle_apply (alg : FirstOrderAlg d T)
    (oracle : Euc d → FirstOrderPair d) (t : Fin T) :
    alg.responsesWithOracle oracle t = oracle (alg.queriesWithOracle oracle t) := by
  simpa [responsesWithOracle, queriesWithOracle, Fin.last] using
    alg.responsesOnline_apply (fun _ xs ↦ oracle (xs (Fin.last _))) t

/-- Observational equivalence for `FirstOrderAlg`. -/
theorem runWithOracle_eq_output_of_forall (alg : FirstOrderAlg d T)
    (oracle : Euc d → FirstOrderPair d) (pairs : Fin T → FirstOrderPair d)
    (heq : ∀ t : Fin T,
      pairs t = oracle (alg.nextQuery t (fun i ↦ pairs ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩))) :
    alg.runWithOracle oracle = alg.output pairs := by
  rw [runWithOracle_def, responsesWithOracle, responsesOnline,
    prefixFilter_eq_of_forall alg.nextQuery oracle pairs heq]

theorem runOnline_eq_runWithOracle (alg : FirstOrderAlg d T) (online : OnlineFirstOrderProc d T)
    (oracle : Euc d → FirstOrderPair d)
    (hagree : ∀ t : Fin T, oracle (alg.queriesOnline online t) = alg.responsesOnline online t) :
    alg.runOnline online = alg.runWithOracle oracle :=
  (alg.runWithOracle_eq_output_of_forall oracle (alg.responsesOnline online) fun t ↦
    (hagree t).symm).symm

/-- Black-box Approximate-to-Exact wrapper transforming `alg` via `filter`. -/
def wrapOnline (alg : FirstOrderAlg d T) (filter : OnlineFirstOrderFilter d T) :
    FirstOrderAlg d T where
  nextQuery t rawHist :=
    alg.nextQuery t (prefixFilter alg.nextQuery filter t.val (Nat.le_of_lt t.isLt) rawHist)
  output rawPairs := alg.output (prefixFilter alg.nextQuery filter T le_rfl rawPairs)

/-- Modified first-order pairs fed internally to `alg` when `alg.wrapOnline filter` runs against
`approxOracle`. -/
def wrappedPairs (alg : FirstOrderAlg d T) (filter : OnlineFirstOrderFilter d T)
    (approxOracle : Euc d → FirstOrderPair d) : Fin T → FirstOrderPair d :=
  prefixFilter alg.nextQuery filter T le_rfl
    ((alg.wrapOnline filter).responsesWithOracle approxOracle)

theorem queriesWithOracle_wrapOnline (alg : FirstOrderAlg d T) (filter : OnlineFirstOrderFilter d T)
    (approxOracle : Euc d → FirstOrderPair d) (t : Fin T) :
    (alg.wrapOnline filter).queriesWithOracle approxOracle t = alg.nextQuery t
      (fun i ↦ alg.wrappedPairs filter approxOracle ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) := by
  dsimp only [queriesWithOracle_apply, wrapOnline, wrappedPairs]
  exact congrArg (alg.nextQuery t) (funext fun i ↦
    (prefixFilter_restrict alg.nextQuery filter (Nat.le_of_lt t.isLt) le_rfl _ i).symm)

theorem wrappedPairs_apply (alg : FirstOrderAlg d T) (filter : OnlineFirstOrderFilter d T)
    (approxOracle : Euc d → FirstOrderPair d) (t : Fin T) :
    alg.wrappedPairs filter approxOracle t = filter t
      (fun j ↦ (alg.wrapOnline filter).queriesWithOracle approxOracle
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
      (fun j ↦ approxOracle ((alg.wrapOnline filter).queriesWithOracle approxOracle
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)) := by
  rw [wrappedPairs, prefixFilter_last]
  exact congrArg₂ (filter t)
    (funext fun j ↦ (queriesWithOracle_wrapOnline alg filter approxOracle
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩).symm)
    (funext fun j ↦ responsesWithOracle_apply (alg.wrapOnline filter) approxOracle
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)

/-- Observational equivalence for `FirstOrderAlg.wrapOnline`. -/
theorem runWithOracle_wrapOnline_eq (alg : FirstOrderAlg d T) (filter : OnlineFirstOrderFilter d T)
    (approxOracle exactOracle : Euc d → FirstOrderPair d)
    (hagree : ∀ t : Fin T, exactOracle ((alg.wrapOnline filter).queriesWithOracle approxOracle t) =
      alg.wrappedPairs filter approxOracle t) :
    (alg.wrapOnline filter).runWithOracle approxOracle = alg.runWithOracle exactOracle :=
  (alg.runWithOracle_eq_output_of_forall exactOracle (alg.wrappedPairs filter approxOracle)
    fun t ↦ by rw [← queriesWithOracle_wrapOnline, hagree t]).symm

end FirstOrderAlg

section FirstOrderGuarantees
variable {d T : ℕ} {X : Set (Euc d)} {M α R err : ℝ} {alg : FirstOrderAlg d T}

/-- Every query issued by `alg : FirstOrderAlg d T` lies in `closedBall 0 R`. -/
def QueriesInBall (R : ℝ) (alg : FirstOrderAlg d T) : Prop :=
  ∀ hist : Fin T → FirstOrderPair d, ∀ t : Fin T,
    alg.nextQuery t (fun i ↦ hist ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) ∈ Metric.closedBall 0 R
theorem queriesInBall_def (R : ℝ) (alg : FirstOrderAlg d T) :
    QueriesInBall R alg = (∀ hist : Fin T → FirstOrderPair d, ∀ t : Fin T,
      alg.nextQuery t (fun i ↦ hist ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) ∈
        Metric.closedBall 0 R) := rfl
@[simp, grind =] theorem queriesInBall_iff :
    QueriesInBall R alg ↔ ∀ hist : Fin T → FirstOrderPair d, ∀ t : Fin T,
      alg.nextQuery t (fun i ↦ hist ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) ∈
        Metric.closedBall 0 R := Iff.rfl

theorem QueriesInBall.nextQuery_mem (hq : QueriesInBall R alg) (t : Fin T)
    (h : Fin t.val → FirstOrderPair d) : alg.nextQuery t h ∈ Metric.closedBall 0 R := by
  let extHist : Fin T → FirstOrderPair d := fun j ↦
    if hj : j.val < t.val then h ⟨j.val, hj⟩ else (0, 0)
  have heq : (fun i : Fin t.val ↦ extHist ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) = h := by
    funext i; dsimp only [extHist]; exact dite_eq_left_of_eq_true (eq_true i.isLt)
  simpa only [heq] using hq extHist t

theorem QueriesInBall.queriesWithOracle_mem (hq : QueriesInBall R alg)
    (oracle : Euc d → FirstOrderPair d) (t : Fin T) :
    alg.queriesWithOracle oracle t ∈ Metric.closedBall 0 R := hq.nextQuery_mem t _
theorem QueriesInBall.wrapOnline (hq : QueriesInBall R alg) (filter : OnlineFirstOrderFilter d T) :
    QueriesInBall R (alg.wrapOnline filter) := fun _ t ↦ hq.nextQuery_mem t _

/-- Exact error guarantee `err` for `alg : FirstOrderAlg d T` over `InClassF0 X M R`. -/
def HasExactGuaranteeF0 (X : Set (Euc d)) (M R err : ℝ) (alg : FirstOrderAlg d T) : Prop :=
  ∀ F, InClassF0 X M R F → ∀ oracle, (∀ x, IsExactFirstOrderPair F x (oracle x)) →
    alg.runWithOracle oracle ∈ X ∧ F (alg.runWithOracle oracle) ≤ optVal X F + err
theorem hasExactGuaranteeF0_def (X : Set (Euc d)) (M R err : ℝ) (alg : FirstOrderAlg d T) :
    HasExactGuaranteeF0 X M R err alg = (∀ F, InClassF0 X M R F →
      ∀ oracle, (∀ x, IsExactFirstOrderPair F x (oracle x)) →
        alg.runWithOracle oracle ∈ X ∧ F (alg.runWithOracle oracle) ≤ optVal X F + err) := rfl
@[simp, grind =] theorem hasExactGuaranteeF0_iff :
    HasExactGuaranteeF0 X M R err alg ↔ ∀ F, InClassF0 X M R F →
      ∀ oracle, (∀ x, IsExactFirstOrderPair F x (oracle x)) →
        alg.runWithOracle oracle ∈ X ∧ F (alg.runWithOracle oracle) ≤ optVal X F + err := Iff.rfl

/-- Exact error guarantee `err` for `alg : FirstOrderAlg d T` over `InClassF1 X M α R`. -/
def HasExactGuaranteeF1 (X : Set (Euc d)) (M α R err : ℝ) (alg : FirstOrderAlg d T) : Prop :=
  ∀ F, InClassF1 X M α R F → ∀ oracle, (∀ x, IsExactFirstOrderPair F x (oracle x)) →
    alg.runWithOracle oracle ∈ X ∧ F (alg.runWithOracle oracle) ≤ optVal X F + err
theorem hasExactGuaranteeF1_def (X : Set (Euc d)) (M α R err : ℝ) (alg : FirstOrderAlg d T) :
    HasExactGuaranteeF1 X M α R err alg = (∀ F, InClassF1 X M α R F →
      ∀ oracle, (∀ x, IsExactFirstOrderPair F x (oracle x)) →
        alg.runWithOracle oracle ∈ X ∧ F (alg.runWithOracle oracle) ≤ optVal X F + err) := rfl
@[simp, grind =] theorem hasExactGuaranteeF1_iff :
    HasExactGuaranteeF1 X M α R err alg ↔ ∀ F, InClassF1 X M α R F →
      ∀ oracle, (∀ x, IsExactFirstOrderPair F x (oracle x)) →
        alg.runWithOracle oracle ∈ X ∧ F (alg.runWithOracle oracle) ≤ optVal X F + err := Iff.rfl

end FirstOrderGuarantees

/-- Adaptive `T`-step deterministic black-box algorithm accessing both a first-order oracle and a
separation oracle at each queried point. -/
structure ConstrainedFirstOrderAlg (d T : ℕ) where
  /-- Next query point `x_t` chosen at step `t` from the previous `t` combined oracle responses. -/
  nextQuery : (t : Fin T) → (Fin t.val → ConstrainedOraclePair d) → Euc d
  /-- Final candidate solution output after receiving all `T` combined oracle responses. -/
  output : (Fin T → ConstrainedOraclePair d) → Euc d

namespace ConstrainedFirstOrderAlg
variable {d T : ℕ}

/-- Output returned by `alg` on a given `T`-step transcript of combined oracle responses. -/
def runWithResponses (alg : ConstrainedFirstOrderAlg d T)
    (pairs : Fin T → ConstrainedOraclePair d) : Euc d := alg.output pairs

/-- Sequence of `T` combined responses collected when `alg` runs against `(foOracle, sepOracle)`. -/
def responsesWithOracles (alg : ConstrainedFirstOrderAlg d T)
    (foOracle : Euc d → FirstOrderPair d) (sepOracle : Euc d → SepResponse d) :
    Fin T → ConstrainedOraclePair d :=
  prefixFilter alg.nextQuery
    (fun _ xs _ ↦ (foOracle (xs (Fin.last _)), sepOracle (xs (Fin.last _)))) T le_rfl (fun _ ↦ ())
/-- Sequence of `T` query points issued when `alg` runs against `(foOracle, sepOracle)`. -/
def queriesWithOracles (alg : ConstrainedFirstOrderAlg d T) (foOracle : Euc d → FirstOrderPair d)
    (sepOracle : Euc d → SepResponse d) (t : Fin T) : Euc d :=
  alg.nextQuery t
    (fun i ↦ alg.responsesWithOracles foOracle sepOracle ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)
/-- Final point returned when `alg` runs for `T` iterations against `(foOracle, sepOracle)`. -/
def runWithOracles (alg : ConstrainedFirstOrderAlg d T) (foOracle : Euc d → FirstOrderPair d)
    (sepOracle : Euc d → SepResponse d) : Euc d :=
  alg.output (alg.responsesWithOracles foOracle sepOracle)

theorem runWithOracles_def (alg : ConstrainedFirstOrderAlg d T)
    (foOracle : Euc d → FirstOrderPair d) (sepOracle : Euc d → SepResponse d) :
    alg.runWithOracles foOracle sepOracle =
      alg.output (alg.responsesWithOracles foOracle sepOracle) := rfl
@[simp] theorem responsesWithOracles_apply (alg : ConstrainedFirstOrderAlg d T)
    (foOracle : Euc d → FirstOrderPair d) (sepOracle : Euc d → SepResponse d) (t : Fin T) :
    alg.responsesWithOracles foOracle sepOracle t =
      (foOracle (alg.queriesWithOracles foOracle sepOracle t),
        sepOracle (alg.queriesWithOracles foOracle sepOracle t)) := by
  simpa [responsesWithOracles, queriesWithOracles, Fin.last] using
    prefixFilter_last alg.nextQuery
      (fun _ xs _ ↦ (foOracle (xs (Fin.last _)), sepOracle (xs (Fin.last _)))) (fun _ ↦ ()) t

/-- Observational equivalence for `ConstrainedFirstOrderAlg`. -/
theorem runWithOracles_eq_output_of_forall (alg : ConstrainedFirstOrderAlg d T)
    (foOracle : Euc d → FirstOrderPair d) (sepOracle : Euc d → SepResponse d)
    (pairs : Fin T → ConstrainedOraclePair d)
    (heq : ∀ t : Fin T, pairs t =
      (foOracle (alg.nextQuery t (fun i ↦ pairs ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)),
        sepOracle (alg.nextQuery t (fun i ↦ pairs ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)))) :
    alg.runWithOracles foOracle sepOracle = alg.output pairs := by
  rw [runWithOracles_def, responsesWithOracles,
    prefixFilter_eq_of_forall alg.nextQuery (fun x ↦ (foOracle x, sepOracle x)) pairs heq]

/-- Black-box Approximate-to-Exact-Constr wrapper combining `foFilter` and `sepFilter`. -/
def wrapOnline (alg : ConstrainedFirstOrderAlg d T) (foFilter : OnlineFirstOrderFilter d T)
    (sepFilter : OnlineSepFilter d T) : ConstrainedFirstOrderAlg d T where
  nextQuery t rawHist := alg.nextQuery t (prefixFilter alg.nextQuery
    (fun s xs raw ↦ (foFilter s xs (fun j ↦ (raw j).1), sepFilter s xs (fun j ↦ (raw j).2)))
    t.val (Nat.le_of_lt t.isLt) rawHist)
  output rawPairs := alg.output (prefixFilter alg.nextQuery
    (fun s xs raw ↦ (foFilter s xs (fun j ↦ (raw j).1), sepFilter s xs (fun j ↦ (raw j).2)))
    T le_rfl rawPairs)

/-- Combined modified pairs fed internally to `alg` when `alg.wrapOnline foFilter sepFilter` runs
against `(approxFO, approxSep)`. -/
def wrappedPairs (alg : ConstrainedFirstOrderAlg d T) (foFilter : OnlineFirstOrderFilter d T)
    (sepFilter : OnlineSepFilter d T) (approxFO : Euc d → FirstOrderPair d)
    (approxSep : Euc d → SepResponse d) : Fin T → ConstrainedOraclePair d :=
  prefixFilter alg.nextQuery
    (fun s xs raw ↦ (foFilter s xs (fun j ↦ (raw j).1), sepFilter s xs (fun j ↦ (raw j).2)))
    T le_rfl ((alg.wrapOnline foFilter sepFilter).responsesWithOracles approxFO approxSep)

theorem queriesWithOracles_wrapOnline (alg : ConstrainedFirstOrderAlg d T)
    (foFilter : OnlineFirstOrderFilter d T) (sepFilter : OnlineSepFilter d T)
    (approxFO : Euc d → FirstOrderPair d) (approxSep : Euc d → SepResponse d) (t : Fin T) :
    (alg.wrapOnline foFilter sepFilter).queriesWithOracles approxFO approxSep t =
      alg.nextQuery t (fun i ↦ alg.wrappedPairs foFilter sepFilter approxFO approxSep
        ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) := by
  dsimp only [queriesWithOracles, wrapOnline, wrappedPairs]
  exact congrArg (alg.nextQuery t) (funext fun i ↦
    (prefixFilter_restrict alg.nextQuery _ (Nat.le_of_lt t.isLt) le_rfl _ i).symm)

theorem wrappedPairs_apply (alg : ConstrainedFirstOrderAlg d T)
    (foFilter : OnlineFirstOrderFilter d T) (sepFilter : OnlineSepFilter d T)
    (approxFO : Euc d → FirstOrderPair d) (approxSep : Euc d → SepResponse d) (t : Fin T) :
    alg.wrappedPairs foFilter sepFilter approxFO approxSep t =
      (foFilter t
          (fun j ↦ (alg.wrapOnline foFilter sepFilter).queriesWithOracles approxFO approxSep
            ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
          (fun j ↦ approxFO ((alg.wrapOnline foFilter sepFilter).queriesWithOracles approxFO
            approxSep ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)),
        sepFilter t
          (fun j ↦ (alg.wrapOnline foFilter sepFilter).queriesWithOracles approxFO approxSep
            ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
          (fun j ↦ approxSep ((alg.wrapOnline foFilter sepFilter).queriesWithOracles approxFO
            approxSep ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩))) := by
  rw [wrappedPairs, prefixFilter_last]
  have hq : (fun j : Fin (t.val + 1) ↦ alg.nextQuery ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩
      (fun i ↦ alg.wrappedPairs foFilter sepFilter approxFO approxSep ⟨i.val, Nat.lt_of_lt_of_le
        i.isLt (le_trans (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt t.isLt))⟩)) =
      fun j ↦ (alg.wrapOnline foFilter sepFilter).queriesWithOracles approxFO approxSep
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩ :=
    funext fun j ↦ (queriesWithOracles_wrapOnline alg foFilter sepFilter approxFO approxSep _).symm
  exact Prod.ext
    (congrArg₂ (foFilter t) hq (funext fun j ↦ congrArg Prod.fst
      (responsesWithOracles_apply (alg.wrapOnline foFilter sepFilter) approxFO approxSep _)))
    (congrArg₂ (sepFilter t) hq (funext fun j ↦ congrArg Prod.snd
      (responsesWithOracles_apply (alg.wrapOnline foFilter sepFilter) approxFO approxSep _)))

/-- Observational equivalence for `ConstrainedFirstOrderAlg.wrapOnline`. -/
theorem runWithOracles_wrapOnline_eq (alg : ConstrainedFirstOrderAlg d T)
    (foFilter : OnlineFirstOrderFilter d T) (sepFilter : OnlineSepFilter d T)
    (approxFO exactFO : Euc d → FirstOrderPair d) (approxSep exactSep : Euc d → SepResponse d)
    (hFO : ∀ t : Fin T,
      exactFO ((alg.wrapOnline foFilter sepFilter).queriesWithOracles approxFO approxSep t) =
        (alg.wrappedPairs foFilter sepFilter approxFO approxSep t).1)
    (hSep : ∀ t : Fin T,
      exactSep ((alg.wrapOnline foFilter sepFilter).queriesWithOracles approxFO approxSep t) =
        (alg.wrappedPairs foFilter sepFilter approxFO approxSep t).2) :
    (alg.wrapOnline foFilter sepFilter).runWithOracles approxFO approxSep =
      alg.runWithOracles exactFO exactSep :=
  (alg.runWithOracles_eq_output_of_forall exactFO exactSep
    (alg.wrappedPairs foFilter sepFilter approxFO approxSep)
    fun t ↦ by rw [← queriesWithOracles_wrapOnline, hFO t, hSep t]).symm

end ConstrainedFirstOrderAlg

section ConstrainedGuarantees
variable {d T : ℕ} {Z : Set (Euc d)} {M R ρ err : ℝ} {alg : ConstrainedFirstOrderAlg d T}

/-- Every query issued by `alg : ConstrainedFirstOrderAlg d T` lies in `closedBall 0 R`. -/
def ConstrainedQueriesInBall (R : ℝ) (alg : ConstrainedFirstOrderAlg d T) : Prop :=
  ∀ hist : Fin T → ConstrainedOraclePair d, ∀ t : Fin T,
    alg.nextQuery t (fun i ↦ hist ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) ∈ Metric.closedBall 0 R
theorem constrainedQueriesInBall_def (R : ℝ) (alg : ConstrainedFirstOrderAlg d T) :
    ConstrainedQueriesInBall R alg = (∀ hist : Fin T → ConstrainedOraclePair d, ∀ t : Fin T,
      alg.nextQuery t (fun i ↦ hist ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) ∈
        Metric.closedBall 0 R) := rfl
@[simp, grind =] theorem constrainedQueriesInBall_iff :
    ConstrainedQueriesInBall R alg ↔ ∀ hist : Fin T → ConstrainedOraclePair d, ∀ t : Fin T,
      alg.nextQuery t (fun i ↦ hist ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) ∈
        Metric.closedBall 0 R := Iff.rfl

theorem ConstrainedQueriesInBall.nextQuery_mem (hq : ConstrainedQueriesInBall R alg) (t : Fin T)
    (h : Fin t.val → ConstrainedOraclePair d) : alg.nextQuery t h ∈ Metric.closedBall 0 R := by
  let extHist : Fin T → ConstrainedOraclePair d := fun j ↦
    if hj : j.val < t.val then h ⟨j.val, hj⟩ else ((0, 0), (.feasible, 0))
  have heq : (fun i : Fin t.val ↦ extHist ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) = h := by
    funext i; dsimp only [extHist]; exact dite_eq_left_of_eq_true (eq_true i.isLt)
  simpa only [heq] using hq extHist t

theorem ConstrainedQueriesInBall.queriesWithOracles_mem (hq : ConstrainedQueriesInBall R alg)
    (foOracle : Euc d → FirstOrderPair d) (sepOracle : Euc d → SepResponse d) (t : Fin T) :
    alg.queriesWithOracles foOracle sepOracle t ∈ Metric.closedBall 0 R := hq.nextQuery_mem t _
theorem ConstrainedQueriesInBall.wrapOnline (hq : ConstrainedQueriesInBall R alg)
    (foFilter : OnlineFirstOrderFilter d T) (sepFilter : OnlineSepFilter d T) :
    ConstrainedQueriesInBall R (alg.wrapOnline foFilter sepFilter) := fun _ t ↦ hq.nextQuery_mem t _

/-- Exact error guarantee `err` for `alg : ConstrainedFirstOrderAlg d T` over `InClassI M R ρ`. -/
def HasExactGuaranteeI (M R ρ err : ℝ) (alg : ConstrainedFirstOrderAlg d T) : Prop :=
  ∀ F C, InClassI M R ρ F C → ∀ foOracle, (∀ x, IsExactFirstOrderPair F x (foOracle x)) →
    ∀ sepOracle, (∀ x, IsExactSepResponse C x (sepOracle x)) →
      alg.runWithOracles foOracle sepOracle ∈ C ∧
        F (alg.runWithOracles foOracle sepOracle) ≤ optVal C F + err
theorem hasExactGuaranteeI_def (M R ρ err : ℝ) (alg : ConstrainedFirstOrderAlg d T) :
    HasExactGuaranteeI M R ρ err alg = (∀ F C, InClassI M R ρ F C →
      ∀ foOracle, (∀ x, IsExactFirstOrderPair F x (foOracle x)) →
        ∀ sepOracle, (∀ x, IsExactSepResponse C x (sepOracle x)) →
          alg.runWithOracles foOracle sepOracle ∈ C ∧
            F (alg.runWithOracles foOracle sepOracle) ≤ optVal C F + err) := rfl
@[simp, grind =] theorem hasExactGuaranteeI_iff :
    HasExactGuaranteeI M R ρ err alg ↔ ∀ F C, InClassI M R ρ F C →
      ∀ foOracle, (∀ x, IsExactFirstOrderPair F x (foOracle x)) →
        ∀ sepOracle, (∀ x, IsExactSepResponse C x (sepOracle x)) →
          alg.runWithOracles foOracle sepOracle ∈ C ∧
            F (alg.runWithOracles foOracle sepOracle) ≤ optVal C F + err := Iff.rfl

/-- Exact error guarantee `err` for `alg` over `InClassIStar Z M R ρ`. -/
def HasExactGuaranteeIStar (Z : Set (Euc d)) (M R ρ err : ℝ)
    (alg : ConstrainedFirstOrderAlg d T) : Prop :=
  ∀ F C, InClassIStar Z M R ρ F C → ∀ foOracle, (∀ x, IsExactFirstOrderPair F x (foOracle x)) →
    ∀ sepOracle, (∀ x, IsExactSepResponse C x (sepOracle x)) →
      alg.runWithOracles foOracle sepOracle ∈ C ∩ Z ∧
        F (alg.runWithOracles foOracle sepOracle) ≤ optVal (C ∩ Z) F + err
theorem hasExactGuaranteeIStar_def (Z : Set (Euc d)) (M R ρ err : ℝ)
    (alg : ConstrainedFirstOrderAlg d T) :
    HasExactGuaranteeIStar Z M R ρ err alg = (∀ F C, InClassIStar Z M R ρ F C →
      ∀ foOracle, (∀ x, IsExactFirstOrderPair F x (foOracle x)) →
        ∀ sepOracle, (∀ x, IsExactSepResponse C x (sepOracle x)) →
          alg.runWithOracles foOracle sepOracle ∈ C ∩ Z ∧
            F (alg.runWithOracles foOracle sepOracle) ≤ optVal (C ∩ Z) F + err) := rfl
@[simp, grind =] theorem hasExactGuaranteeIStar_iff :
    HasExactGuaranteeIStar Z M R ρ err alg ↔ ∀ F C, InClassIStar Z M R ρ F C →
      ∀ foOracle, (∀ x, IsExactFirstOrderPair F x (foOracle x)) →
        ∀ sepOracle, (∀ x, IsExactSepResponse C x (sepOracle x)) →
          alg.runWithOracles foOracle sepOracle ∈ C ∩ Z ∧
            F (alg.runWithOracles foOracle sepOracle) ≤ optVal (C ∩ Z) F + err := Iff.rfl

/-- Exact error guarantee `err` for `alg` over `InClassIDeepFeas Z M R ρ`. -/
def HasExactGuaranteeIDeepFeas (Z : Set (Euc d)) (M R ρ err : ℝ)
    (alg : ConstrainedFirstOrderAlg d T) : Prop :=
  ∀ F C, InClassIDeepFeas Z M R ρ F C → ∀ foOracle, (∀ x, IsExactFirstOrderPair F x (foOracle x)) →
    ∀ sepOracle, (∀ x, IsExactSepResponse C x (sepOracle x)) →
      alg.runWithOracles foOracle sepOracle ∈ C ∩ Z ∧
        F (alg.runWithOracles foOracle sepOracle) ≤ optVal (C ∩ Z) F + err
theorem hasExactGuaranteeIDeepFeas_def (Z : Set (Euc d)) (M R ρ err : ℝ)
    (alg : ConstrainedFirstOrderAlg d T) :
    HasExactGuaranteeIDeepFeas Z M R ρ err alg = (∀ F C, InClassIDeepFeas Z M R ρ F C →
      ∀ foOracle, (∀ x, IsExactFirstOrderPair F x (foOracle x)) →
        ∀ sepOracle, (∀ x, IsExactSepResponse C x (sepOracle x)) →
          alg.runWithOracles foOracle sepOracle ∈ C ∩ Z ∧
            F (alg.runWithOracles foOracle sepOracle) ≤ optVal (C ∩ Z) F + err) := rfl
@[simp, grind =] theorem hasExactGuaranteeIDeepFeas_iff :
    HasExactGuaranteeIDeepFeas Z M R ρ err alg ↔ ∀ F C, InClassIDeepFeas Z M R ρ F C →
      ∀ foOracle, (∀ x, IsExactFirstOrderPair F x (foOracle x)) →
        ∀ sepOracle, (∀ x, IsExactSepResponse C x (sepOracle x)) →
          alg.runWithOracles foOracle sepOracle ∈ C ∩ Z ∧
            F (alg.runWithOracles foOracle sepOracle) ≤ optVal (C ∩ Z) F + err := Iff.rfl

theorem HasExactGuaranteeIDeepFeas.hasExactGuaranteeIStar
    (h : HasExactGuaranteeIDeepFeas Z M R ρ err alg) : HasExactGuaranteeIStar Z M R ρ err alg :=
  fun F C hFC ↦ h F C hFC.inClassIDeepFeas

end ConstrainedGuarantees

/-! ### 6. Non-Extensibility of Raw `η`-Approximate First-Order Pairs -/

/-- Raw `η`-approximate first-order pairs of a convex function need not admit any convex
extension: for every dimension `d ≥ 1`, radius `R > 0`, and accuracy `η > 0`, there exist distinct
points `x₁, x₂ ∈ closedBall 0 R` and `η`-approximate first-order pairs `p₁, p₂` for the constant
convex function `0` (with exact zero values `p₁.1 = 0`, `p₂.1 = 0` and opposite nonzero slopes
`p₂.2 = -p₁.2`) that cannot be realized as exact first-order pairs of any globally convex or
ball-convex function `F`. -/
theorem figure1_approx_info_not_convex_extensible {d : ℕ} (hd : 1 ≤ d) {R η : ℝ}
    (hR : 0 < R) (hη : 0 < η) :
    ∃ x₁ ∈ Metric.closedBall (0 : Euc d) R, ∃ x₂ ∈ Metric.closedBall (0 : Euc d) R,
      ∃ p₁ p₂ : ℝ × Euc d, p₁.1 = 0 ∧ p₂.1 = 0 ∧ p₂.2 = -p₁.2 ∧ p₁.2 ≠ 0 ∧
        IsApproxFirstOrderPair (fun _ ↦ 0) R η x₁ p₁ ∧
        IsApproxFirstOrderPair (fun _ ↦ 0) R η x₂ p₂ ∧
        (¬ ∃ F : Euc d → ℝ, ConvexOn ℝ Set.univ F ∧
          IsExactFirstOrderPair F x₁ p₁ ∧ IsExactFirstOrderPair F x₂ p₂) ∧
        (¬ ∃ F : Euc d → ℝ, ConvexOn ℝ (Metric.closedBall 0 R) F ∧
          IsExactFirstOrderPairOn (Metric.closedBall 0 R) F x₁ p₁ ∧
          IsExactFirstOrderPairOn (Metric.closedBall 0 R) F x₂ p₂) := by
  let e₀ : Euc d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  let x₂ : Euc d := (R / 2) • e₀; let x₁ : Euc d := -x₂
  let g₁ : Euc d := (η / (2 * R)) • e₀
  let p₁ : ℝ × Euc d := (0, g₁); let p₂ : ℝ × Euc d := (0, -g₁)
  have hx₂_mem : x₂ ∈ Metric.closedBall (0 : Euc d) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      he₀_norm, mul_one]; linarith
  have hx₁_mem : x₁ ∈ Metric.closedBall (0 : Euc d) R := by
    simpa only [x₁, Metric.mem_closedBall, dist_zero_right, norm_neg] using hx₂_mem
  have hg₁_norm : ‖g₁‖ = η / (2 * R) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ by
    linarith [hg₁_norm, show ‖g₁‖ = 0 by simp [h0], div_pos hη (mul_pos zero_lt_two hR)]
  have hzero_sub (x : Euc d) :
      (0 : Euc d) ∈ Optimization.hilbertSubdiff (fun _ : Euc d ↦ (0 : ℝ)) x :=
    Optimization.mem_hilbertSubdiff_iff.mpr fun _ ↦ by simp
  have hp₁_approx : IsApproxFirstOrderPair (fun _ ↦ 0) R η x₁ p₁ :=
    ⟨by simp [p₁, hη.le], 0, hzero_sub x₁, by simp [p₁, hg₁_norm]⟩
  have hp₂_approx : IsApproxFirstOrderPair (fun _ ↦ 0) R η x₂ p₂ :=
    ⟨by simp [p₂, hη.le], 0, hzero_sub x₂, by simp [p₂, hg₁_norm]⟩
  have hno_on_ball : ¬ ∃ F : Euc d → ℝ,
      IsExactFirstOrderPairOn (Metric.closedBall 0 R) F x₁ p₁ ∧
        IsExactFirstOrderPairOn (Metric.closedBall 0 R) F x₂ p₂ := by
    rintro ⟨F, ⟨hF₁_val, hF₁_sub⟩, ⟨hF₂_val, _⟩⟩
    have hstep := (Optimization.mem_subdiffOn_iff hx₁_mem).mp hF₁_sub x₂ hx₂_mem
    have hdiff : x₂ - x₁ = R • e₀ := by
      dsimp only [x₁, x₂]; rw [sub_neg_eq_add, ← add_smul]; congr 1; ring
    have hinner : ⟪g₁, x₂ - x₁⟫_ℝ = η / 2 := by
      rw [hdiff]; dsimp only [g₁]
      rw [real_inner_smul_left, real_inner_smul_right, he₀_inner, mul_one]; field_simp [hR.ne']
    dsimp only [p₁, p₂] at hF₁_val hF₂_val hstep
    linarith [hF₁_val, hF₂_val, hstep, hinner]
  refine ⟨x₁, hx₁_mem, x₂, hx₂_mem, p₁, p₂, rfl, rfl, rfl, hg₁_ne, hp₁_approx, hp₂_approx, ?_, ?_⟩
  · rintro ⟨F, _, h₁, h₂⟩
    exact hno_on_ball ⟨F, h₁.isExactFirstOrderPairOn hx₁_mem, h₂.isExactFirstOrderPairOn hx₂_mem⟩
  · rintro ⟨F, _, h₁, h₂⟩; exact hno_on_ball ⟨F, h₁, h₂⟩

end Papers.arxiv_2406_00576
