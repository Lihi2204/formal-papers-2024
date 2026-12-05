module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# General Fredholm Integral Operators and Midpoint Quadrature

This module formalizes the $C^2([0, 1]^2)$ Fredholm integral equation framework and composite
midpoint collocation discretization from Section `\ref{s5}` of Griebel and Jahn (2025),
`arXiv:2401.16250`:

1. **Smooth kernel regularity and Assumption `\ref{a1}`**: `IsC2KernelBound`, the exact
   supremum constant `kernelC2Const` (`\eqref{a1e1}`), `isC2KernelBound_kernelC2Const`,
   non-degeneracy witness `isC2KernelBound_cos_mul`, midpoint nodes `midpointGrid`, and product
   midpoint quadrature error `abs_integral_sub_midpoint_mul_le`.
2. **Fredholm and semi-discrete operators**: `fredholmKernelL2`, `fredholmOp` (`\eqref{s3:e1}`),
   `quadratureMatrix` ($A_m$), `normalizedDesignMatrix` ($S_m$, `\eqref{designmat}`),
   `normSemiDiscreteOp` ($K_m$, `\eqref{s3:e000}`), `normSemiDiscreteAdjOp` ($Q_m$,
   `\eqref{disc:adj}`), and full-rank smoothness predicate `IsFullRankC2Kernel` (`\label{a1}`).

## Main declarations

- `IsC2KernelBound`, `kernelC2PointwiseMax`, `kernelC2Const`, `isC2KernelBound_kernelC2Const`,
  `IsC2KernelBound.of_contDiffOn_prod`, `IsC2KernelBound.exists_of_contDiffOn_prod`,
  `isC2KernelBound_cos_mul`
- `midpointGrid`, `midpointGrid_mem_Ioo`, `midpointGrid_mem_Icc`,
  `compositeMidpointSum_zero_one_eq`, `abs_integral_sub_midpoint_mul_le`
- `fredholmKernelL2`, `fredholmOp`, `isCompactOperator_fredholmOp`, `norm_fredholmOp_le`,
  `fredholmOp_singularValue_le`, `fredholmOp_cos_mul_ne_zero`
- `quadratureMatrix`, `normalizedDesignMatrix`, `kernelColSlice`, `kernelRowSlice`,
  `normSemiDiscreteOp`, `normSemiDiscreteAdjOp`, `IsFullRankC2Kernel`

## Source correspondence

- `\eqref{s3:e1}`: `fredholmOp`, `coeFn_fredholmOp`
- `\eqref{s3:e000}`: `normSemiDiscreteOp`, `normSemiDiscreteOp_apply`
- `\label{a1}`, `\eqref{a1e1}`: `kernelC2PointwiseMax`, `kernelC2Const`,
  `isC2KernelBound_kernelC2Const`, `IsFullRankC2Kernel`
- `\eqref{designmat}`: `normalizedDesignMatrix`
- `\eqref{disc:adj}`: `normSemiDiscreteAdjOp`, `normSemiDiscreteAdjOp_apply`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ContinuousLinearMap PaperLib
open scoped BigOperators InnerProductSpace NNReal Matrix

/-! ### Smooth Kernel Assumption, Exact $C_K$ (`\eqref{a1e1}`), and Midpoint Quadrature -/

/-- Smoothness and uniform $C^2$ bound condition on a Fredholm integral kernel $\kappa$ over
$[0, 1]^2$: $\kappa$ is continuous on $[0, 1]^2$, twice continuously differentiable in each
variable separately on $[0, 1]$, and $\kappa$ together with its first and second partial
derivatives is uniformly bounded by `C_K`. -/
structure IsC2KernelBound (κ : ℝ → ℝ → ℝ) (C_K : ℝ) : Prop where
  nonneg : 0 ≤ C_K
  continuousOn : ContinuousOn (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  contDiffOn_fst : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 2 (fun x ↦ κ x y) (Set.Icc 0 1)
  contDiffOn_snd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 2 (κ x) (Set.Icc 0 1)
  abs_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |κ x y| ≤ C_K
  abs_deriv_fst_le : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    |deriv (fun t ↦ κ t y) x| ≤ C_K
  abs_iteratedDeriv_fst_le : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    |iteratedDeriv 2 (fun t ↦ κ t y) x| ≤ C_K
  abs_deriv_snd_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
    |deriv (κ x) y| ≤ C_K
  abs_iteratedDeriv_snd_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
    |iteratedDeriv 2 (κ x) y| ≤ C_K

/-- Pointwise maximum over $n + n' \le 2$ of $|\partial_x^n \partial_y^{n'} \kappa(x, y)|$ within
$[0, 1]^2$, matching the inner maximum in `\eqref{a1e1}`. -/
def kernelC2PointwiseMax (κ : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  max (max |κ p.1 p.2|
    (max |derivWithin (fun t ↦ κ t p.2) (Set.Icc 0 1) p.1|
      |derivWithin (κ p.1) (Set.Icc 0 1) p.2|))
    (max |iteratedDerivWithin 2 (fun t ↦ κ t p.2) (Set.Icc 0 1) p.1|
      (max |derivWithin (fun t ↦ derivWithin (κ t) (Set.Icc 0 1) p.2) (Set.Icc 0 1) p.1|
        |iteratedDerivWithin 2 (κ p.1) (Set.Icc 0 1) p.2|))

theorem kernelC2PointwiseMax_def (κ : ℝ → ℝ → ℝ) :
    kernelC2PointwiseMax κ = fun p ↦
      max (max |κ p.1 p.2|
        (max |derivWithin (fun t ↦ κ t p.2) (Set.Icc 0 1) p.1|
          |derivWithin (κ p.1) (Set.Icc 0 1) p.2|))
        (max |iteratedDerivWithin 2 (fun t ↦ κ t p.2) (Set.Icc 0 1) p.1|
          (max |derivWithin (fun t ↦ derivWithin (κ t) (Set.Icc 0 1) p.2) (Set.Icc 0 1) p.1|
            |iteratedDerivWithin 2 (κ p.1) (Set.Icc 0 1) p.2|)) := by rfl

@[simp] theorem kernelC2PointwiseMax_apply (κ : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    kernelC2PointwiseMax κ p =
      max (max |κ p.1 p.2|
        (max |derivWithin (fun t ↦ κ t p.2) (Set.Icc 0 1) p.1|
          |derivWithin (κ p.1) (Set.Icc 0 1) p.2|))
        (max |iteratedDerivWithin 2 (fun t ↦ κ t p.2) (Set.Icc 0 1) p.1|
          (max |derivWithin (fun t ↦ derivWithin (κ t) (Set.Icc 0 1) p.2) (Set.Icc 0 1) p.1|
            |iteratedDerivWithin 2 (κ p.1) (Set.Icc 0 1) p.2|)) := by rfl

/-- Exact Assumption `\ref{a1}` constant (`\eqref{a1e1}`):
$C_K := \sup_{(x, y) \in [0, 1]^2} \max_{n + n' \le 2} |\partial_x^n \partial_y^{n'} \kappa(x, y)|$
on $[0, 1]^2$. -/
def kernelC2Const (κ : ℝ → ℝ → ℝ) : ℝ :=
  sSup (kernelC2PointwiseMax κ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))

theorem kernelC2Const_def (κ : ℝ → ℝ → ℝ) :
    kernelC2Const κ =
      sSup (kernelC2PointwiseMax κ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by rfl

private lemma uniqueDiffOn_unitSquare :
    UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
private lemma derivWithin_slice_fst_eq {κ : ℝ → ℝ → ℝ}
    (hκ : ContDiffOn ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (fun t ↦ κ t y) (Set.Icc 0 1) x =
      fderivWithin ℝ (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (x, y) (1, 0) := by
  have hf1 := (hκ.differentiableOn (by norm_num)) (x, y) ⟨hx, hy⟩
  have hL : HasDerivWithinAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : ℝ)) (Set.Icc 0 1) x :=
    (hasDerivWithinAt_id x (Set.Icc 0 1)).prodMk (hasDerivWithinAt_const x (Set.Icc 0 1) y)
  have hm : Set.MapsTo (fun t : ℝ ↦ (t, y)) (Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    fun _ ht ↦ ⟨ht, hy⟩
  exact ((hf1.hasFDerivWithinAt).comp_hasDerivWithinAt x hL hm).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)
private lemma derivWithin_slice_snd_eq {κ : ℝ → ℝ → ℝ}
    (hκ : ContDiffOn ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (κ x) (Set.Icc 0 1) y =
      fderivWithin ℝ (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (x, y) (0, 1) := by
  have hf1 := (hκ.differentiableOn (by norm_num)) (x, y) ⟨hx, hy⟩
  have hR : HasDerivWithinAt (fun t : ℝ ↦ (x, t)) ((0 : ℝ), (1 : ℝ)) (Set.Icc 0 1) y :=
    (hasDerivWithinAt_const y (Set.Icc 0 1) x).prodMk (hasDerivWithinAt_id y (Set.Icc 0 1))
  have hm : Set.MapsTo (fun t : ℝ ↦ (x, t)) (Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    fun _ ht ↦ ⟨hx, ht⟩
  exact ((hf1.hasFDerivWithinAt).comp_hasDerivWithinAt y hR hm).derivWithin
    (uniqueDiffOn_Icc zero_lt_one y hy)
private lemma abs_fderiv2_apply_le {κ : ℝ → ℝ → ℝ} {x y : ℝ}
    (hxy : (x, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    {u v : ℝ × ℝ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |(fderivWithin ℝ (fderivWithin ℝ (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (x, y) u) v| ≤
      ‖iteratedFDerivWithin ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (x, y)‖ := by
  have hS := uniqueDiffOn_unitSquare
  rw [← Real.norm_eq_abs]
  calc _ ≤ ‖fderivWithin ℝ (fderivWithin ℝ (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
          (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (x, y) u‖ * ‖v‖ := le_opNorm _ _
    _ ≤ (‖fderivWithin ℝ (fderivWithin ℝ (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
          (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (x, y)‖ * ‖u‖) * 1 := by gcongr; exact le_opNorm _ _
    _ ≤ ‖fderivWithin ℝ (fderivWithin ℝ (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
          (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (x, y)‖ * 1 * 1 := by gcongr
    _ = ‖iteratedFDerivWithin ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (x, y)‖ := by
        rw [mul_one, mul_one, ← norm_iteratedFDerivWithin_fderivWithin hS hxy,
          norm_iteratedFDerivWithin_one _ (hS (x, y) hxy)]
private lemma kernelC2PointwiseMax_le_of_fderiv_bounds {κ : ℝ → ℝ → ℝ}
    (hκ : ContDiffOn ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) {C_K : ℝ}
    (h0 : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, |Function.uncurry κ p| ≤ C_K)
    (h1 : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDerivWithin ℝ 1 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) p‖ ≤ C_K)
    (h2 : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDerivWithin ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) p‖ ≤ C_K)
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    kernelC2PointwiseMax κ p ≤ C_K := by
  rcases p with ⟨x, y⟩
  have hxy : (x, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := hp
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := hxy.1
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := hxy.2
  have hS := uniqueDiffOn_unitSquare
  have hdiff2 := ((hκ.fderivWithin hS (by norm_num)).differentiableOn one_ne_zero) (x, y) hxy
  have hL : HasDerivWithinAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : ℝ)) (Set.Icc 0 1) x :=
    (hasDerivWithinAt_id x (Set.Icc 0 1)).prodMk (hasDerivWithinAt_const x (Set.Icc 0 1) y)
  have hR : HasDerivWithinAt (fun t : ℝ ↦ (x, t)) ((0 : ℝ), (1 : ℝ)) (Set.Icc 0 1) y :=
    (hasDerivWithinAt_const y (Set.Icc 0 1) x).prodMk (hasDerivWithinAt_id y (Set.Icc 0 1))
  have hmL : Set.MapsTo (fun t : ℝ ↦ (t, y)) (Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    fun _ ht ↦ ⟨ht, hy⟩
  have hmR : Set.MapsTo (fun t : ℝ ↦ (x, t)) (Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    fun _ ht ↦ ⟨hx, ht⟩
  have hd1x : |derivWithin (fun t ↦ κ t y) (Set.Icc 0 1) x| ≤ C_K := by
    rw [derivWithin_slice_fst_eq hκ hx hy, ← Real.norm_eq_abs]
    exact ((le_opNorm _ _).trans_eq (by simp [Prod.norm_def])).trans
      ((norm_iteratedFDerivWithin_one _ (hS (x, y) hxy)).symm.trans_le (h1 (x, y) hxy))
  have hd1y : |derivWithin (κ x) (Set.Icc 0 1) y| ≤ C_K := by
    rw [derivWithin_slice_snd_eq hκ hx hy, ← Real.norm_eq_abs]
    exact ((le_opNorm _ _).trans_eq (by simp [Prod.norm_def])).trans
      ((norm_iteratedFDerivWithin_one _ (hS (x, y) hxy)).symm.trans_le (h1 (x, y) hxy))
  have hd2xx : |iteratedDerivWithin 2 (fun t ↦ κ t y) (Set.Icc 0 1) x| ≤ C_K := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr (fun t ht ↦ derivWithin_slice_fst_eq hκ ht hy)
        (derivWithin_slice_fst_eq hκ hx hy)]
    have hd := (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.hasFDerivWithinAt
      ).comp_hasDerivWithinAt x ((hdiff2.hasFDerivWithinAt).comp_hasDerivWithinAt x hL hmL)
        (Set.mapsTo_univ _ _)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
    refine (Eq.le (congrArg abs hd)).trans ((abs_fderiv2_apply_le hxy
      (by simp [Prod.norm_def]) (by simp [Prod.norm_def])).trans (h2 (x, y) hxy))
  have hd2xy : |derivWithin (fun t ↦ derivWithin (κ t) (Set.Icc 0 1) y) (Set.Icc 0 1) x| ≤ C_K := by
    rw [derivWithin_congr (fun t ht ↦ derivWithin_slice_snd_eq hκ ht hy)
      (derivWithin_slice_snd_eq hκ hx hy)]
    have hd := (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.hasFDerivWithinAt
      ).comp_hasDerivWithinAt x ((hdiff2.hasFDerivWithinAt).comp_hasDerivWithinAt x hL hmL)
        (Set.mapsTo_univ _ _)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
    refine (Eq.le (congrArg abs hd)).trans ((abs_fderiv2_apply_le hxy
      (by simp [Prod.norm_def]) (by simp [Prod.norm_def])).trans (h2 (x, y) hxy))
  have hd2yy : |iteratedDerivWithin 2 (κ x) (Set.Icc 0 1) y| ≤ C_K := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr (fun t ht ↦ derivWithin_slice_snd_eq hκ hx ht)
        (derivWithin_slice_snd_eq hκ hx hy)]
    have hd := (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.hasFDerivWithinAt
      ).comp_hasDerivWithinAt y ((hdiff2.hasFDerivWithinAt).comp_hasDerivWithinAt y hR hmR)
        (Set.mapsTo_univ _ _)).derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)
    refine (Eq.le (congrArg abs hd)).trans ((abs_fderiv2_apply_le hxy
      (by simp [Prod.norm_def]) (by simp [Prod.norm_def])).trans (h2 (x, y) hxy))
  rw [kernelC2PointwiseMax_apply]
  exact max_le (max_le (h0 (x, y) hxy) (max_le hd1x hd1y)) (max_le hd2xx (max_le hd2xy hd2yy))
private lemma deriv_eq_derivWithin_Icc_of_mem_Ioo {f : ℝ → ℝ} {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    deriv f z = derivWithin f (Set.Icc 0 1) z :=
  (derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)).symm
private lemma iteratedDeriv_two_eq_within_Icc_of_mem_Ioo {f : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 f z = iteratedDerivWithin 2 f (Set.Icc 0 1) z := by
  have hev : derivWithin f (Set.Icc 0 1) =ᶠ[nhds z] deriv f :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) fun w hw ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hw.1 hw.2)
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2), hev.deriv_eq]
private lemma isC2KernelBound_of_pointwiseMax_le {κ : ℝ → ℝ → ℝ}
    (hκ : ContDiffOn ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) {C_K : ℝ}
    (hle : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, kernelC2PointwiseMax κ p ≤ C_K) :
    IsC2KernelBound κ C_K := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  refine { nonneg := ((abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans
             (hle (0, 0) h00)
           continuousOn := hκ.continuousOn
           contDiffOn_fst := fun _ hy ↦
             hκ.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx ↦ ⟨hx, hy⟩
           contDiffOn_snd := fun _ hx ↦
             hκ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy ↦ ⟨hx, hy⟩
           abs_le := fun x hx y hy ↦
             ((le_max_left _ _).trans (le_max_left _ _)).trans (hle (x, y) ⟨hx, hy⟩)
           abs_deriv_fst_le := fun x hx y hy ↦ by
             rw [deriv_eq_derivWithin_Icc_of_mem_Ioo hx]
             exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
               (hle (x, y) ⟨Set.Ioo_subset_Icc_self hx, hy⟩)
           abs_iteratedDeriv_fst_le := fun x hx y hy ↦ by
             rw [iteratedDeriv_two_eq_within_Icc_of_mem_Ioo hx]
             exact ((le_max_left _ _).trans (le_max_right _ _)).trans
               (hle (x, y) ⟨Set.Ioo_subset_Icc_self hx, hy⟩)
           abs_deriv_snd_le := fun x hx y hy ↦ by
             rw [deriv_eq_derivWithin_Icc_of_mem_Ioo hy]
             exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
               (hle (x, y) ⟨hx, Set.Ioo_subset_Icc_self hy⟩)
           abs_iteratedDeriv_snd_le := fun x hx y hy ↦ by
             rw [iteratedDeriv_two_eq_within_Icc_of_mem_Ioo hy]
             exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
               (hle (x, y) ⟨hx, Set.Ioo_subset_Icc_self hy⟩) }

/-- Construct an `IsC2KernelBound` from `ContDiffOn ℝ 2` on $[0, 1]^2$ together with uniform
bounds on the kernel and its first two Fréchet derivatives within $[0, 1]^2$. -/
theorem IsC2KernelBound.of_contDiffOn_prod {κ : ℝ → ℝ → ℝ}
    (hκ : ContDiffOn ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) {C_K : ℝ}
    (h0 : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, |Function.uncurry κ p| ≤ C_K)
    (h1 : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDerivWithin ℝ 1 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) p‖ ≤ C_K)
    (h2 : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDerivWithin ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) p‖ ≤ C_K) :
    IsC2KernelBound κ C_K :=
  isC2KernelBound_of_pointwiseMax_le hκ fun _ hp ↦
    kernelC2PointwiseMax_le_of_fderiv_bounds hκ h0 h1 h2 hp
private lemma bddAbove_image_kernelC2PointwiseMax {κ : ℝ → ℝ → ℝ}
    (hκ : ContDiffOn ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    BddAbove (kernelC2PointwiseMax κ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
  let S := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hcomp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hne : S.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  obtain ⟨p0, _, hp0⟩ := hcomp.exists_isMaxOn hne hκ.continuousOn.abs
  obtain ⟨p1, _, hp1⟩ := hcomp.exists_isMaxOn hne
    (hκ.continuousOn_iteratedFDerivWithin (m := 1) (by norm_num) uniqueDiffOn_unitSquare).norm
  obtain ⟨p2, _, hp2⟩ := hcomp.exists_isMaxOn hne
    (hκ.continuousOn_iteratedFDerivWithin (m := 2) (by norm_num) uniqueDiffOn_unitSquare).norm
  refine ⟨max |Function.uncurry κ p0|
    (max ‖iteratedFDerivWithin ℝ 1 (Function.uncurry κ) S p1‖
      ‖iteratedFDerivWithin ℝ 2 (Function.uncurry κ) S p2‖), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact kernelC2PointwiseMax_le_of_fderiv_bounds hκ
    (fun q hq ↦ (hp0 hq).trans (le_max_left _ _))
    (fun q hq ↦ (hp1 hq).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun q hq ↦ (hp2 hq).trans ((le_max_right _ _).trans (le_max_right _ _))) hp

/-- Every kernel in $C^2([0, 1]^2)$ satisfies `IsC2KernelBound` with the exact Assumption `\ref{a1}`
constant `kernelC2Const κ` (`\eqref{a1e1}`). -/
theorem isC2KernelBound_kernelC2Const {κ : ℝ → ℝ → ℝ}
    (hκ : ContDiffOn ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    IsC2KernelBound κ (kernelC2Const κ) :=
  isC2KernelBound_of_pointwiseMax_le hκ fun p hp ↦ by
    rw [kernelC2Const_def]; exact le_csSup (bddAbove_image_kernelC2PointwiseMax hκ) ⟨p, hp, rfl⟩

/-- Upper bound criterion for `kernelC2Const κ`. -/
theorem kernelC2Const_le_of_pointwiseMax_le {κ : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, kernelC2PointwiseMax κ p ≤ C) :
    kernelC2Const κ ≤ C := by
  rw [kernelC2Const_def]
  exact csSup_le ⟨_, ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩⟩
    fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hC p hp

/-- Any kernel that is `ContDiffOn ℝ 2` on $[0, 1]^2$ satisfies `IsC2KernelBound κ C_K` for some
constant `C_K`. -/
theorem IsC2KernelBound.exists_of_contDiffOn_prod {κ : ℝ → ℝ → ℝ}
    (hκ : ContDiffOn ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    ∃ C_K : ℝ, IsC2KernelBound κ C_K :=
  ⟨kernelC2Const κ, isC2KernelBound_kernelC2Const hκ⟩

/-- The smooth non-degenerate kernel $\kappa(x, y) = \cos(x y)$ satisfies `IsC2KernelBound` on
$[0, 1]^2$ with constant $C_K = 1$. -/
theorem isC2KernelBound_cos_mul : IsC2KernelBound (fun x y ↦ Real.cos (x * y)) 1 := by
  have hderiv : ∀ x y : ℝ, deriv (fun t ↦ Real.cos (t * y)) x = -y * Real.sin (x * y) :=
    fun x y ↦ by
      have h := (Real.hasDerivAt_cos (x * y)).comp x ((hasDerivAt_id' x).mul_const y)
      rw [show (fun t ↦ Real.cos (t * y)) = Real.cos ∘ fun t ↦ t * y from rfl, h.deriv]; ring
  have hderiv2 : ∀ x y : ℝ,
      iteratedDeriv 2 (fun t ↦ Real.cos (t * y)) x = -(y ^ 2 * Real.cos (x * y)) := fun x y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun t ↦ Real.cos (t * y)) =
      fun t ↦ -y * Real.sin (t * y) from funext fun t ↦ hderiv t y]
    have hd := ((Real.hasDerivAt_sin (x * y)).comp x ((hasDerivAt_id' x).mul_const y)).const_mul
      (-y)
    rw [show (fun t ↦ -y * Real.sin (t * y)) = fun t ↦ -y * (Real.sin ∘ fun s ↦ s * y) t from rfl,
      hd.deriv]; ring
  have h1 : ∀ {y : ℝ}, y ∈ Set.Icc (0 : ℝ) 1 → ∀ x, |deriv (fun t ↦ Real.cos (t * y)) x| ≤ 1 :=
    fun hy x ↦ by
      rw [hderiv, abs_mul, abs_neg]
      exact (mul_le_mul (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h2 : ∀ {y : ℝ}, y ∈ Set.Icc (0 : ℝ) 1 → ∀ x,
      |iteratedDeriv 2 (fun t ↦ Real.cos (t * y)) x| ≤ 1 := fun hy x ↦ by
    rw [hderiv2, abs_neg, abs_mul, abs_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩) 2)
      (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by norm_num)
  have hswap : ∀ x : ℝ, (fun t ↦ Real.cos (x * t)) = fun t ↦ Real.cos (t * x) :=
    fun x ↦ funext fun t ↦ congrArg Real.cos (mul_comm x t)
  exact ⟨zero_le_one, (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos (p.1 * p.2)).continuousOn,
    fun _ _ ↦ (contDiff_id.mul contDiff_const).cos.contDiffOn,
    fun _ _ ↦ (contDiff_const.mul contDiff_id).cos.contDiffOn,
    fun _ _ _ _ ↦ Real.abs_cos_le_one _, fun x _ _ hy ↦ h1 hy x, fun x _ _ hy ↦ h2 hy x,
    fun x hx y _ ↦ by rw [hswap x]; exact h1 hx y, fun x hx y _ ↦ by rw [hswap x]; exact h2 hx y⟩

/-- The $m$-panel midpoint grid nodes $\xi_{jm} = (2j + 1) / (2m)$ (0-indexed for `j : Fin m`) on
$[0, 1]$. -/
def midpointGrid (m : ℕ) (j : Fin m) : ℝ := (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ))
theorem midpointGrid_def (m : ℕ) :
    midpointGrid m = fun j : Fin m ↦ (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) := by rfl
@[simp] theorem midpointGrid_apply (m : ℕ) (j : Fin m) :
    midpointGrid m j = (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) := by rfl
theorem midpointGrid_mem_Ioo (m : ℕ) (j : Fin m) : midpointGrid m j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  have hj_lt : (j.1 : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  rw [midpointGrid_apply, Set.mem_Ioo]
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
theorem midpointGrid_mem_Icc (m : ℕ) (j : Fin m) : midpointGrid m j ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (midpointGrid_mem_Ioo m j)

/-- On $[0, 1]$, `Quadrature.compositeMidpointSum f 0 1 m` equals the $m$-point average at
`midpointGrid m`. -/
theorem compositeMidpointSum_zero_one_eq (f : ℝ → ℝ) (m : ℕ) :
    Quadrature.compositeMidpointSum f 0 1 m =
      (1 / (m : ℝ)) * ∑ j : Fin m, f (midpointGrid m j) := by
  rw [Quadrature.compositeMidpointSum_def, sub_zero, ← Fin.sum_univ_eq_sum_range]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [midpointGrid_apply]; congr 1; ring)

/-- Product second-derivative composite midpoint quadrature error bound on $[0, 1]$: for $C^2$
functions $f, g$ on $[0, 1]$ with $|f|, |f'|, |f''| \le M_1$ and $|g|, |g'|, |g''| \le M_2$ on
$(0, 1)$ and $m \ge 1$,
$\left|\int_0^1 f(x)g(x)\,dx - \frac{1}{m}\sum_{l=0}^{m-1} f(\xi_{lm})g(\xi_{lm})\right| \le
\frac{M_1 M_2}{6 m^2}$. -/
theorem abs_integral_sub_midpoint_mul_le {f g : ℝ → ℝ} {M₁ M₂ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 2 g (Set.Icc 0 1))
    (hf0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x| ≤ M₁)
    (hf1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |deriv f x| ≤ M₁)
    (hf2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 f x| ≤ M₁)
    (hg0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |g x| ≤ M₂)
    (hg1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |deriv g x| ≤ M₂)
    (hg2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 g x| ≤ M₂) :
    |(∫ x in (0 : ℝ)..1, f x * g x) -
        (1 / (m : ℝ)) * ∑ l : Fin m, f (midpointGrid m l) * g (midpointGrid m l)| ≤
      M₁ * M₂ / (6 * (m : ℝ) ^ 2) := by
  have _hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hf0 (1 / 2) (by norm_num))
  have _hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hg0 (1 / 2) (by norm_num))
  have hbound :
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 (fun x ↦ f x * g x) x| ≤ 4 * M₁ * M₂ := by
    intro x hx
    have hmul := iteratedDeriv_mul (n := 2)
      (hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)) (hg.contDiffAt (Icc_mem_nhds hx.1 hx.2))
    change |iteratedDeriv 2 (f * g) x| ≤ 4 * M₁ * M₂
    rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      Nat.choose_one_right, Nat.cast_ofNat, Nat.reduceSub, iteratedDeriv_one, Nat.choose_self,
      Nat.sub_self]
    calc |f x * iteratedDeriv 2 g x + 2 * deriv f x * deriv g x + iteratedDeriv 2 f x * g x|
        ≤ |f x * iteratedDeriv 2 g x + 2 * deriv f x * deriv g x| +
            |iteratedDeriv 2 f x * g x| := abs_add_le _ _
      _ ≤ (|f x * iteratedDeriv 2 g x| + |2 * deriv f x * deriv g x|) +
            |iteratedDeriv 2 f x * g x| := by gcongr; exact abs_add_le _ _
      _ = |f x| * |iteratedDeriv 2 g x| + 2 * |deriv f x| * |deriv g x| +
            |iteratedDeriv 2 f x| * |g x| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ M₁ * M₂ + 2 * M₁ * M₂ + M₁ * M₂ := by
          gcongr <;> [exact hf0 x hx; exact hg2 x hx; exact hf1 x hx;
            exact hg1 x hx; exact hf2 x hx; exact hg0 x hx]
      _ = 4 * M₁ * M₂ := by ring
  rw [← compositeMidpointSum_zero_one_eq (fun x ↦ f x * g x) m]
  exact (Quadrature.abs_integral_sub_compositeMidpointSum_le_of_contDiffOn_two
    zero_le_one hm (hf.mul hg) hbound).trans_eq (by ring)

/-! ### Fredholm Operator, Quadrature Matrix, Design Matrix, and Assumption `\ref{a1}` -/

private lemma isFiniteMeasure_unitIccMeasure : IsFiniteMeasure unitIccMeasure := by
  change IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)); exact ⟨by simp [Real.volume_Icc]⟩
private lemma isFiniteMeasure_unitSquare : IsFiniteMeasure (unitIccMeasure.prod unitIccMeasure) :=
  @Measure.prod.instIsFiniteMeasure _ _ _ _ _ _ isFiniteMeasure_unitIccMeasure
    isFiniteMeasure_unitIccMeasure
private lemma norm_le_of_ae_bound_unit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (huniv : μ.real Set.univ = 1) {f : Lp ℝ 2 μ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ᵐ x ∂μ, |f x| ≤ C) : ‖f‖ ≤ C := by
  refine (Lp.norm_le_of_ae_bound hC (hf.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])).trans_eq ?_
  have h1 : (measureUnivNNReal μ : ℝ) = 1 := by
    rw [← ENNReal.coe_toReal, coe_measureUnivNNReal, ← Measure.real_def, huniv]
  rw [h1]; norm_num
private lemma unitIccMeasure_real_univ : unitIccMeasure.real Set.univ = 1 := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1
  simp [Measure.real, Real.volume_Icc]
private lemma unitSquare_real_univ : (unitIccMeasure.prod unitIccMeasure).real Set.univ = 1 := by
  change ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
    (volume.restrict (Set.Icc (0 : ℝ) 1))).real Set.univ = 1
  rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]; simp [Real.volume_Icc]
private lemma integral_unitIccMeasure_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x, f x ∂unitIccMeasure = ∫ x in (0 : ℝ)..1, f x := by
  change ∫ x, f x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = _
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
private lemma ae_mem_unitSquare :
    ∀ᵐ p ∂(unitIccMeasure.prod unitIccMeasure), p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  change ∀ᵐ p ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
    (volume.restrict (Set.Icc (0 : ℝ) 1))), p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
private lemma memLp_uncurry_of_isC2KernelBound {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) :
    MemLp (Function.uncurry κ) 2 (unitIccMeasure.prod unitIccMeasure) := by
  have : IsFiniteMeasure (unitIccMeasure.prod unitIccMeasure) := isFiniteMeasure_unitSquare
  refine MemLp.of_bound ?_ C_K (ae_mem_unitSquare.mono fun p hp ↦ ?_)
  · change AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
    rw [Measure.prod_restrict]
    exact hκ.continuousOn.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  · rw [Real.norm_eq_abs]; exact hκ.abs_le p.1 hp.1 p.2 hp.2

/-- The $L^2([0, 1]^2)$ kernel element associated with a $C^2$ kernel $\kappa$. -/
def fredholmKernelL2 (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) :
    Lp ℝ 2 (unitIccMeasure.prod unitIccMeasure) :=
  (memLp_uncurry_of_isC2KernelBound hκ).toLp (Function.uncurry κ)
theorem coeFn_fredholmKernelL2 (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) :
    (fredholmKernelL2 κ hκ : ℝ × ℝ → ℝ) =ᵐ[unitIccMeasure.prod unitIccMeasure]
      Function.uncurry κ :=
  (memLp_uncurry_of_isC2KernelBound hκ).coeFn_toLp
theorem fredholmKernelL2_congr_bound (κ : ℝ → ℝ → ℝ) {C₁ C₂ : ℝ}
    (hκ₁ : IsC2KernelBound κ C₁) (hκ₂ : IsC2KernelBound κ C₂) :
    fredholmKernelL2 κ hκ₁ = fredholmKernelL2 κ hκ₂ :=
  Lp.ext ((coeFn_fredholmKernelL2 κ hκ₁).trans (coeFn_fredholmKernelL2 κ hκ₂).symm)
theorem norm_fredholmKernelL2_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) :
    ‖fredholmKernelL2 κ hκ‖ ≤ C_K := by
  have : IsFiniteMeasure (unitIccMeasure.prod unitIccMeasure) := isFiniteMeasure_unitSquare
  refine norm_le_of_ae_bound_unit unitSquare_real_univ hκ.nonneg ?_
  filter_upwards [coeFn_fredholmKernelL2 κ hκ, ae_mem_unitSquare] with p hp1 hp2
  rw [hp1]; exact hκ.abs_le p.1 hp2.1 p.2 hp2.2

/-- The Fredholm integral operator $K : L^2(0, 1) \to L^2(0, 1)$ with kernel $\kappa$
(`\eqref{s3:e1}`), defined via `hilbertSchmidtIntegralCLM`. -/
def fredholmOp (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) :
    Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure :=
  hilbertSchmidtIntegralCLM (fredholmKernelL2 κ hκ)
theorem fredholmOp_def (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) :
    fredholmOp κ hκ = hilbertSchmidtIntegralCLM (fredholmKernelL2 κ hκ) := by rfl
theorem fredholmOp_congr_bound (κ : ℝ → ℝ → ℝ) {C₁ C₂ : ℝ}
    (hκ₁ : IsC2KernelBound κ C₁) (hκ₂ : IsC2KernelBound κ C₂) :
    fredholmOp κ hκ₁ = fredholmOp κ hκ₂ := by
  rw [fredholmOp_def, fredholmOp_def, fredholmKernelL2_congr_bound κ hκ₁ hκ₂]

/-- Almost-everywhere pointwise formula for `fredholmOp κ hκ u` on $[0, 1]$. -/
theorem coeFn_fredholmOp (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (u : Lp ℝ 2 unitIccMeasure) :
    (fredholmOp κ hκ u : ℝ → ℝ) =ᵐ[unitIccMeasure] fun x ↦ ∫ y in (0 : ℝ)..1, κ x y * u y := by
  rw [fredholmOp_def]
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (fredholmKernelL2 κ hκ) u,
    Measure.ae_ae_of_ae_prod (coeFn_fredholmKernelL2 κ hκ)] with x hx hker
  rw [hx, ← integral_unitIccMeasure_eq_intervalIntegral]
  exact integral_congr_ae (hker.mono fun y hy ↦ by dsimp only; rw [hy]; rfl)

/-- The Fredholm integral operator `fredholmOp κ hκ` is compact. -/
theorem isCompactOperator_fredholmOp (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) :
    IsCompactOperator (fredholmOp κ hκ) :=
  isCompactOperator_hilbertSchmidtIntegralCLM (fredholmKernelL2 κ hκ)

/-- Operator norm bound $\|K\| \le C_K$ for a $C^2$ Fredholm integral operator. -/
theorem norm_fredholmOp_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) :
    ‖fredholmOp κ hκ‖ ≤ C_K :=
  (norm_hilbertSchmidtIntegralCLM_apply_le _).trans (norm_fredholmKernelL2_le κ hκ)

/-- Every approximation number of `fredholmOp κ hκ` is bounded above by $C_K$. -/
theorem fredholmOp_singularValue_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (j : ℕ) : ((fredholmOp κ hκ).singularValue j : ℝ) ≤ C_K :=
  (NNReal.coe_le_coe.mpr ((fredholmOp κ hκ).singularValue_le_nnnorm j)).trans
    (norm_fredholmOp_le κ hκ)

/-- Concrete non-degeneracy witness: the Fredholm integral operator with kernel
$\kappa(x, y) = \cos(x y)$ is nonzero on $L^2([0, 1])$. -/
theorem fredholmOp_cos_mul_ne_zero :
    fredholmOp (fun x y ↦ Real.cos (x * y)) isC2KernelBound_cos_mul ≠ 0 := by
  intro h0
  let u : Lp ℝ 2 unitIccMeasure := Lp.const 2 unitIccMeasure (1 : ℝ)
  have hu : fredholmOp (fun x y ↦ Real.cos (x * y)) isC2KernelBound_cos_mul u = 0 := by simp [h0]
  have hae : (fun x ↦ ∫ y in (0 : ℝ)..1, Real.cos (x * y)) =ᵐ[unitIccMeasure] (0 : ℝ → ℝ) := by
    filter_upwards [(coeFn_fredholmOp _ isC2KernelBound_cos_mul u).symm.trans
      (hu ▸ (Lp.coeFn_zero ℝ 2 unitIccMeasure))] with x hx
    rw [← hx, ← integral_unitIccMeasure_eq_intervalIntegral,
      ← integral_unitIccMeasure_eq_intervalIntegral]
    exact integral_congr_ae ((Lp.coeFn_const 2 unitIccMeasure (1 : ℝ)).mono fun y hy ↦ by
      dsimp only [u]; rw [hy, Function.const_apply, mul_one])
  have hpos_meas : unitIccMeasure (Set.Icc (0 : ℝ) 1) ≠ 0 := by
    change volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) ≠ 0; simp [Real.volume_Icc]
  obtain ⟨x, hx, hxeq⟩ : ∃ x ∈ Set.Icc (0 : ℝ) 1, ∫ y in (0 : ℝ)..1, Real.cos (x * y) = 0 := by
    by_contra! hne; exact hpos_meas (measure_mono_null (fun x hx ↦ hne x hx) (ae_iff.mp hae))
  have hcos_pos : ∀ y ∈ Set.Icc (0 : ℝ) 1, Real.cos 1 ≤ Real.cos (x * y) := fun y hy ↦
    Real.strictAntiOn_cos.antitoneOn
      ⟨by nlinarith [hx.1, hy.1], by linarith [mul_le_mul hx.2 hy.2 hy.1 zero_le_one,
        Real.pi_gt_three]⟩
      ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ (by nlinarith [hx.1, hy.1, hx.2, hy.2])
  have hint_pos : Real.cos 1 ≤ ∫ y in (0 : ℝ)..1, Real.cos (x * y) := by
    calc Real.cos 1 = ∫ _ in (0 : ℝ)..1, Real.cos 1 := by simp
      _ ≤ ∫ y in (0 : ℝ)..1, Real.cos (x * y) := intervalIntegral.integral_mono_on zero_le_one
          intervalIntegrable_const ((by fun_prop : Continuous _).intervalIntegrable 0 1) hcos_pos
  have hcos1 : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  linarith

/-- The $m \times m$ midpoint quadrature matrix $(A_m)_{ij} = \frac{1}{m}\kappa(\xi_{im}, \xi_{jm})$
(0-indexed). -/
def quadratureMatrix (κ : ℝ → ℝ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (1 / (m : ℝ)) * κ (midpointGrid m i) (midpointGrid m j)
theorem quadratureMatrix_def (κ : ℝ → ℝ → ℝ) (m : ℕ) : quadratureMatrix κ m =
    Matrix.of fun i j ↦ (1 / (m : ℝ)) * κ (midpointGrid m i) (midpointGrid m j) := by rfl
@[simp] theorem quadratureMatrix_apply (κ : ℝ → ℝ → ℝ) (m : ℕ) (i j : Fin m) :
    quadratureMatrix κ m i j = (1 / (m : ℝ)) * κ (midpointGrid m i) (midpointGrid m j) := by rfl

/-- The normalized design matrix $(S_m)_{ij} = \frac{1}{m} \int_0^1 \kappa(x, \xi_{im})
\kappa(x, \xi_{jm})\,dx$ (`\eqref{designmat}`). -/
def normalizedDesignMatrix (κ : ℝ → ℝ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    (1 / (m : ℝ)) * ∫ x in (0 : ℝ)..1, κ x (midpointGrid m i) * κ x (midpointGrid m j)
theorem normalizedDesignMatrix_def (κ : ℝ → ℝ → ℝ) (m : ℕ) :
    normalizedDesignMatrix κ m = Matrix.of fun i j ↦
      (1 / (m : ℝ)) * ∫ x in (0 : ℝ)..1, κ x (midpointGrid m i) * κ x (midpointGrid m j) := by rfl
@[simp] theorem normalizedDesignMatrix_apply (κ : ℝ → ℝ → ℝ) (m : ℕ) (i j : Fin m) :
    normalizedDesignMatrix κ m i j =
      (1 / (m : ℝ)) * ∫ x in (0 : ℝ)..1, κ x (midpointGrid m i) * κ x (midpointGrid m j) := by rfl

private lemma memLp_unitIcc_of_bound {φ : ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1)) (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ t| ≤ C) :
    MemLp φ 2 unitIccMeasure := by
  have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIccMeasure
  refine MemLp.of_bound ?_ C ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
    rw [Real.norm_eq_abs]; exact hbound t ht)
  change AEStronglyMeasurable φ (volume.restrict (Set.Icc (0 : ℝ) 1))
  exact hcont.aestronglyMeasurable measurableSet_Icc
private lemma memLp_colSlice {κ : ℝ → ℝ → ℝ} {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m : ℕ)
    (l : Fin m) : MemLp (fun x ↦ κ x (midpointGrid m l)) 2 unitIccMeasure :=
  memLp_unitIcc_of_bound (hκ.contDiffOn_fst _ (midpointGrid_mem_Icc m l)).continuousOn
    fun x hx ↦ hκ.abs_le x hx _ (midpointGrid_mem_Icc m l)

/-- Column slice $x \mapsto \kappa(x, \xi_{lm})$ as an element of $L^2([0, 1])$. -/
def kernelColSlice (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m : ℕ)
    (l : Fin m) : Lp ℝ 2 unitIccMeasure := (memLp_colSlice hκ m l).toLp _
theorem coeFn_kernelColSlice (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m : ℕ)
    (l : Fin m) :
    (kernelColSlice κ hκ m l : ℝ → ℝ) =ᵐ[unitIccMeasure] fun x ↦ κ x (midpointGrid m l) :=
  (memLp_colSlice hκ m l).coeFn_toLp
private lemma memLp_rowSlice {κ : ℝ → ℝ → ℝ} {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m : ℕ)
    (l : Fin m) : MemLp (fun y ↦ κ (midpointGrid m l) y) 2 unitIccMeasure :=
  memLp_unitIcc_of_bound (hκ.contDiffOn_snd _ (midpointGrid_mem_Icc m l)).continuousOn
    fun y hy ↦ hκ.abs_le _ (midpointGrid_mem_Icc m l) y hy

/-- Row slice $y \mapsto \kappa(\xi_{lm}, y)$ as an element of $L^2([0, 1])$. -/
def kernelRowSlice (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m : ℕ)
    (l : Fin m) : Lp ℝ 2 unitIccMeasure := (memLp_rowSlice hκ m l).toLp _
theorem coeFn_kernelRowSlice (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m : ℕ)
    (l : Fin m) :
    (kernelRowSlice κ hκ m l : ℝ → ℝ) =ᵐ[unitIccMeasure] fun y ↦ κ (midpointGrid m l) y :=
  (memLp_rowSlice hκ m l).coeFn_toLp
private def gridInnerLM (m : ℕ) (v : Fin m → Lp ℝ 2 unitIccMeasure) :
    Lp ℝ 2 unitIccMeasure →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun g := WithLp.toLp 2 (fun l ↦ (1 / Real.sqrt (m : ℝ)) * ⟪v l, g⟫_ℝ)
  map_add' _ _ := by ext l; simp [inner_add_right, mul_add]
  map_smul' _ _ := by ext l; simp [inner_smul_right, mul_left_comm]
private lemma gridInnerLM_bound {C_K : ℝ} (hC : 0 ≤ C_K) (m : ℕ)
    (v : Fin m → Lp ℝ 2 unitIccMeasure) (hv : ∀ l, ‖v l‖ ≤ C_K) (g : Lp ℝ 2 unitIccMeasure) :
    ‖gridInnerLM m v g‖ ≤ C_K * ‖g‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg g)) two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow]
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  calc ∑ l : Fin m, ‖(gridInnerLM m v g) l‖ ^ 2
      = ∑ l : Fin m, (1 / (m : ℝ)) * ‖⟪v l, g⟫_ℝ‖ ^ 2 := Finset.sum_congr rfl fun l _ ↦ by
        change ‖(1 / Real.sqrt (m : ℝ)) * ⟪v l, g⟫_ℝ‖ ^ 2 = _
        rw [norm_mul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div,
          inv_pow, Real.sq_sqrt (Nat.cast_nonneg m), one_div]
    _ ≤ ∑ _l : Fin m, (1 / (m : ℝ)) * (C_K * ‖g‖) ^ 2 := Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm
          (v l) g).trans (mul_le_mul_of_nonneg_right (hv l) (norm_nonneg g))) 2) (by positivity)
    _ = C_K ^ 2 * ‖g‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hm0]
private lemma norm_toLp_le_of_memLp {φ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hmem : MemLp φ 2 unitIccMeasure) (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ t| ≤ C) :
    ‖hmem.toLp φ‖ ≤ C := by
  have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIccMeasure
  refine norm_le_of_ae_bound_unit unitIccMeasure_real_univ hC ?_
  filter_upwards [hmem.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t ht1 ht2
  rw [ht1]; exact hbound t ht2
private lemma inner_toLp_unitIcc_eq_intervalIntegral {φ : ℝ → ℝ}
    (hmem : MemLp φ 2 unitIccMeasure) (f : Lp ℝ 2 unitIccMeasure) :
    ⟪hmem.toLp φ, f⟫_ℝ = ∫ t in (0 : ℝ)..1, φ t * f t := by
  rw [L2.inner_def, ← integral_unitIccMeasure_eq_intervalIntegral]
  refine integral_congr_ae (hmem.coeFn_toLp.mono fun t ht ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, ht, mul_comm]

/-- The normalized semi-discrete forward operator $K_m : L^2(0, 1) \to \mathbb{R}^m$,
$f \mapsto \frac{1}{\sqrt{m}}\left(\int_0^1 \kappa(\xi_{lm}, y) f(y)\,dy\right)_{l=0}^{m-1}$
(`\eqref{s3:e000}`). -/
def normSemiDiscreteOp (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m : ℕ) :
    Lp ℝ 2 unitIccMeasure →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (gridInnerLM m (kernelRowSlice κ hκ m)).mkContinuous C_K
    (gridInnerLM_bound hκ.nonneg m (kernelRowSlice κ hκ m) fun l ↦ norm_toLp_le_of_memLp hκ.nonneg
      (memLp_rowSlice hκ m l) fun y hy ↦ hκ.abs_le _ (midpointGrid_mem_Icc m l) y hy)
@[simp] theorem normSemiDiscreteOp_apply (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (l : Fin m) :
    normSemiDiscreteOp κ hκ m f l =
      (1 / Real.sqrt (m : ℝ)) * ∫ y in (0 : ℝ)..1, κ (midpointGrid m l) y * f y := by
  rw [normSemiDiscreteOp, LinearMap.mkContinuous_apply]
  change (1 / Real.sqrt (m : ℝ)) * ⟪kernelRowSlice κ hκ m l, f⟫_ℝ = _
  rw [kernelRowSlice, inner_toLp_unitIcc_eq_intervalIntegral]
theorem normSemiDiscreteOp_congr_bound (κ : ℝ → ℝ → ℝ) {C₁ C₂ : ℝ}
    (hκ₁ : IsC2KernelBound κ C₁) (hκ₂ : IsC2KernelBound κ C₂) (m : ℕ) :
    normSemiDiscreteOp κ hκ₁ m = normSemiDiscreteOp κ hκ₂ m := by
  ext f l; simp
theorem norm_normSemiDiscreteOp_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m : ℕ) : ‖normSemiDiscreteOp κ hκ m‖ ≤ C_K := by
  rw [normSemiDiscreteOp]; exact LinearMap.mkContinuous_norm_le _ hκ.nonneg _

/-- The normalized semi-discrete adjoint operator $Q_m : L^2(0, 1) \to \mathbb{R}^m$,
$g \mapsto \frac{1}{\sqrt{m}}\left(\int_0^1 \kappa(x, \xi_{lm}) g(x)\,dx\right)_{l=0}^{m-1}$
(`\eqref{disc:adj}`). -/
def normSemiDiscreteAdjOp (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m : ℕ) :
    Lp ℝ 2 unitIccMeasure →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (gridInnerLM m (kernelColSlice κ hκ m)).mkContinuous C_K
    (gridInnerLM_bound hκ.nonneg m (kernelColSlice κ hκ m) fun l ↦ norm_toLp_le_of_memLp hκ.nonneg
      (memLp_colSlice hκ m l) fun x hx ↦ hκ.abs_le x hx _ (midpointGrid_mem_Icc m l))
@[simp] theorem normSemiDiscreteAdjOp_apply (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m : ℕ) (g : Lp ℝ 2 unitIccMeasure) (l : Fin m) :
    normSemiDiscreteAdjOp κ hκ m g l =
      (1 / Real.sqrt (m : ℝ)) * ∫ x in (0 : ℝ)..1, κ x (midpointGrid m l) * g x := by
  rw [normSemiDiscreteAdjOp, LinearMap.mkContinuous_apply]
  change (1 / Real.sqrt (m : ℝ)) * ⟪kernelColSlice κ hκ m l, g⟫_ℝ = _
  rw [kernelColSlice, inner_toLp_unitIcc_eq_intervalIntegral]
theorem norm_normSemiDiscreteAdjOp_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m : ℕ) : ‖normSemiDiscreteAdjOp κ hκ m‖ ≤ C_K := by
  rw [normSemiDiscreteAdjOp]; exact LinearMap.mkContinuous_norm_le _ hκ.nonneg _
theorem normSemiDiscreteAdjOp_adjoint_eq_sum (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m : ℕ) (α : EuclideanSpace ℝ (Fin m)) :
    (normSemiDiscreteAdjOp κ hκ m).adjoint α =
      ∑ l : Fin m, (α l / Real.sqrt (m : ℝ)) • kernelColSlice κ hκ m l := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_smul_left, RCLike.inner_apply, conj_trivial, conj_trivial, normSemiDiscreteAdjOp_apply,
    kernelColSlice, inner_toLp_unitIcc_eq_intervalIntegral]
  ring

/-- Assumption `\ref{a1}` (`coarse.tex` L313–318): $\kappa \in \mathcal{C}^2([0, 1]^2)$ and the
normalized semi-discrete operator $K_m : L^2(0, 1) \to \mathbb{R}^m$ has full rank. -/
def IsFullRankC2Kernel (κ : ℝ → ℝ → ℝ) (m : ℕ) : Prop :=
  ∃ hκ : ContDiffOn ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1),
    LinearMap.range (normSemiDiscreteOp κ (isC2KernelBound_kernelC2Const hκ) m :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = ⊤
@[simp] theorem isFullRankC2Kernel_iff (κ : ℝ → ℝ → ℝ) (m : ℕ) :
    IsFullRankC2Kernel κ m ↔
      ∃ hκ : ContDiffOn ℝ 2 (Function.uncurry κ) (Set.Icc 0 1 ×ˢ Set.Icc 0 1),
        LinearMap.range (normSemiDiscreteOp κ (isC2KernelBound_kernelC2Const hκ) m :
          Lp ℝ 2 unitIccMeasure →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = ⊤ := by rfl

end Papers.arxiv_2401_16250
