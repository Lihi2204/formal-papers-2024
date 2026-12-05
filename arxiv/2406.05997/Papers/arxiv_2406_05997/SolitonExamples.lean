module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "Symmetries in the linear
   theory of the deformation of thin shells", arXiv:2406.05997 (v2),
   https://arxiv.org/abs/2406.05997. Original paper copyright (c) 2024 Yoshiki Jikumaru, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05997.ZeroShearSymmetry
public import Papers.arxiv_2406_05997.SolitonSurfaces
public import Papers.arxiv_2406_05997.SymmetryTheory

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Solitonic Surface Examples of Zero-Shear Zero-Twist Shell Symmetries

This module formalizes Examples 7.2, 7.3, and 7.4 of Yoshiki Jikumaru, *Symmetries in the linear
theory of the deformation of thin shells*, `arXiv:2406.05997v2`, under standard Lean axioms:

1. **Example 7.2 (Minimal surfaces / Liouville equation)** and infinite compatible zero-shear
   zero-twist strain families on `catenoidPatch`.
2. **Example 7.3 (CMC surfaces / elliptic sinh-Gordon equation)** and infinite compatible strain
   families on `cmcCylinderPatch`.
3. **Example 7.4 (Pseudo-spherical surfaces / hyperbolic sine-Gordon equation)** and infinite
   compatible strain families on `pseudospherePatch`.

## Source correspondence

Corresponds to Section 7, Examples 7.2–7.4 (`main_2nd.tex`, lines 645–726) of `arXiv:2406.05997v2`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2406_05997

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma partialX_comp_real {g : ℝ → ℝ} {g' : ℝ} {u : ℝ² → ℝ} {x : ℝ²}
    (hg : HasDerivAt g g' (u x)) (hu : DifferentiableAt ℝ u x) :
    MinimalSurface.partialX (fun y ↦ g (u y)) x = g' * MinimalSurface.partialX u x := by
  have hcomp : (fun y ↦ g (u y)) = g ∘ u := rfl
  rw [hcomp, MinimalSurface.partialX_def, MinimalSurface.partialX_def,
    (hg.comp_hasFDerivAt x hu.hasFDerivAt).fderiv]
  simp only [smul_apply, smul_eq_mul]

private lemma partialY_comp_real {g : ℝ → ℝ} {g' : ℝ} {u : ℝ² → ℝ} {x : ℝ²}
    (hg : HasDerivAt g g' (u x)) (hu : DifferentiableAt ℝ u x) :
    MinimalSurface.partialY (fun y ↦ g (u y)) x = g' * MinimalSurface.partialY u x := by
  have hcomp : (fun y ↦ g (u y)) = g ∘ u := rfl
  rw [hcomp, MinimalSurface.partialY_def, MinimalSurface.partialY_def,
    (hg.comp_hasFDerivAt x hu.hasFDerivAt).fderiv]
  simp only [smul_apply, smul_eq_mul]

private lemma strictMonoOn_cosh_nonneg : StrictMonoOn Real.cosh (Set.Ici 0) := by
  intro a ha b hb hab
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have hea : 1 ≤ Real.exp a := Real.one_le_exp ha
  have heb : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have hpos_a : 0 < Real.exp a := Real.exp_pos a
  have hpos_b : 0 < Real.exp b := Real.exp_pos b
  have hprod : 1 < Real.exp a * Real.exp b := by nlinarith
  have hdiff : (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) =
      (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) /
        (Real.exp a * Real.exp b) := by
    field_simp [hpos_a.ne', hpos_b.ne']; ring
  have hpos : 0 < (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) := by
    rw [hdiff]; positivity
  linarith

/-! #### Example 7.2: Minimal surfaces (Liouville equation) and the catenoid -/

section Example72Minimal

private lemma ffP_exp_exp {u : ℝ² → ℝ} {x : ℝ²} (hu : DifferentiableAt ℝ u x) :
    ffP (fun y ↦ Real.exp (u y)) (fun y ↦ Real.exp (u y)) x = MinimalSurface.partialY u x := by
  rw [ffP_def, partialY_comp_real (Real.hasDerivAt_exp (u x)) hu]
  exact mul_div_cancel_left₀ _ (Real.exp_pos (u x)).ne'

private lemma ffQ_exp_exp {u : ℝ² → ℝ} {x : ℝ²} (hu : DifferentiableAt ℝ u x) :
    ffQ (fun y ↦ Real.exp (u y)) (fun y ↦ Real.exp (u y)) x = MinimalSurface.partialX u x := by
  rw [ffQ_def, partialX_comp_real (Real.hasDerivAt_exp (u x)) hu]
  exact mul_div_cancel_left₀ _ (Real.exp_pos (u x)).ne'

private lemma ffSymP_exp_exp {u S : ℝ² → ℝ} {x : ℝ²}
    (hu : DifferentiableAt ℝ u x) (hS : DifferentiableAt ℝ S x) :
    ffSymP (fun y ↦ Real.exp (u y)) (fun y ↦ Real.exp (u y))
      (fun y ↦ S y * Real.exp (u y)) (fun y ↦ S y * Real.exp (u y)) x =
      MinimalSurface.partialY S x := by
  have he : DifferentiableAt ℝ (fun y ↦ Real.exp (u y)) x := Real.differentiableAt_exp.comp x hu
  rw [ffSymP_apply, partialY_mul hS he, partialY_comp_real (Real.hasDerivAt_exp (u x)) hu]
  field_simp [(Real.exp_pos (u x)).ne']; ring

private lemma ffSymQ_exp_exp {u S : ℝ² → ℝ} {x : ℝ²}
    (hu : DifferentiableAt ℝ u x) (hS : DifferentiableAt ℝ S x) :
    ffSymQ (fun y ↦ Real.exp (u y)) (fun y ↦ Real.exp (u y))
      (fun y ↦ S y * Real.exp (u y)) (fun y ↦ S y * Real.exp (u y)) x =
      MinimalSurface.partialX S x := by
  have he : DifferentiableAt ℝ (fun y ↦ Real.exp (u y)) x := Real.differentiableAt_exp.comp x hu
  rw [ffSymQ_apply, partialX_mul hS he, partialX_comp_real (Real.hasDerivAt_exp (u x)) hu]
  field_simp [(Real.exp_pos (u x)).ne']; ring

private lemma ffP_exp_exp_on {u : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) :
    ∀ y ∈ U, ffP (fun z ↦ Real.exp (u z)) (fun z ↦ Real.exp (u z)) y =
      MinimalSurface.partialY u y := fun _ hy ↦
  ffP_exp_exp ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))

private lemma ffQ_exp_exp_on {u : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) :
    ∀ y ∈ U, ffQ (fun z ↦ Real.exp (u z)) (fun z ↦ Real.exp (u z)) y =
      MinimalSurface.partialX u y := fun _ hy ↦
  ffQ_exp_exp ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))

private lemma ffSymP_exp_exp_on {u S : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U) :
    ∀ y ∈ U,
      ffSymP (fun z ↦ Real.exp (u z)) (fun z ↦ Real.exp (u z))
        (fun z ↦ S z * Real.exp (u z)) (fun z ↦ S z * Real.exp (u z)) y =
        MinimalSurface.partialY S y := fun _ hy ↦
  ffSymP_exp_exp ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))
    ((hS.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))

private lemma ffSymQ_exp_exp_on {u S : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U) :
    ∀ y ∈ U,
      ffSymQ (fun z ↦ Real.exp (u z)) (fun z ↦ Real.exp (u z))
        (fun z ↦ S z * Real.exp (u z)) (fun z ↦ S z * Real.exp (u z)) y =
        MinimalSurface.partialX S y := fun _ hy ↦
  ffSymQ_exp_exp ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))
    ((hS.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))

/-- **Example 7.2 (GMC–Liouville equivalence)**: for a conformal minimal-surface parametrization
$A_1 = A_2 = e^u$, $\kappa_1 = -e^{-2u}$, $\kappa_2 = e^{-2u}$ on an open set `U` ($u \in C^2$),
the GMC system holds if and only if $u$ solves the Liouville equation
$u_{\alpha\alpha} + u_{\beta\beta} = e^{-2u}$. -/
theorem example_7_2_minimal_gmc_iff {u : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) :
    IsGMCFundamentalFormOn (fun x ↦ Real.exp (u x)) (fun x ↦ Real.exp (u x))
      (fun x ↦ -Real.exp (-2 * u x)) (fun x ↦ Real.exp (-2 * u x)) U ↔
      IsPDESolutionOn liouvilleOp u U := by
  have he : ContDiffOn ℝ 2 (fun x ↦ Real.exp (u x)) U := Real.contDiff_exp.comp_contDiffOn hu
  have he2 : ContDiffOn ℝ 1 (fun x ↦ Real.exp (-2 * u x)) U :=
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hu)).of_le (by norm_num)
  have hH_eq : ∀ y : ℝ², ffH0 (fun z ↦ Real.exp (u z)) (fun z ↦ -Real.exp (-2 * u z)) y =
      Real.exp (-u y) := fun y ↦ by
    rw [ffH0_def, neg_neg, ← Real.exp_add]; congr 1; ring
  have hK_eq : ∀ y : ℝ², ffK0 (fun z ↦ Real.exp (u z)) (fun z ↦ Real.exp (-2 * u z)) y =
      -Real.exp (-u y) := fun y ↦ by
    rw [ffK0_def, neg_mul, ← Real.exp_add]; congr 1; ring
  have hp_eq := ffP_exp_exp_on hU hu
  have hq_eq := ffQ_exp_exp_on hU hu
  rw [isGMCFundamentalFormOn_def, isGMCSystemOn_def, isPDESolutionOn_iff]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, hG, _, _⟩ x hx
    have hGx := hG x hx
    rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hp_eq),
      MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hq_eq),
      ← MinimalSurface.partialYY_def, ← MinimalSurface.partialXX_def, hH_eq, hK_eq] at hGx
    have hmul : Real.exp (-u x) * -Real.exp (-u x) = -Real.exp (-2 * u x) := by
      rw [mul_neg, ← Real.exp_add]; congr 2; ring
    rw [liouvilleOp_apply]
    linarith [hGx, hmul]
  · intro hsol
    refine ⟨hU, he, he, he2.neg, he2, fun x _ ↦ Real.exp_pos _, fun x _ ↦ Real.exp_pos _,
      fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hp_eq),
        MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hq_eq),
        ← MinimalSurface.partialYY_def, ← MinimalSurface.partialXX_def, hH_eq, hK_eq]
      have hmul : Real.exp (-u x) * -Real.exp (-u x) = -Real.exp (-2 * u x) := by
        rw [mul_neg, ← Real.exp_add]; congr 2; ring
      have hs := hsol x hx
      rw [liouvilleOp_apply] at hs
      linarith [hs, hmul]
    · have hdu := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
      rw [show ffH0 (fun z ↦ Real.exp (u z)) (fun z ↦ -Real.exp (-2 * u z)) =
        fun z ↦ Real.exp ((-u) z) from funext hH_eq, hK_eq, hp_eq x hx,
        partialY_comp_real (Real.hasDerivAt_exp ((-u) x)) hdu.neg, MinimalSurface.partialY_neg]
      simp only [Pi.neg_apply]; ring
    · have hdu := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
      rw [show ffK0 (fun z ↦ Real.exp (u z)) (fun z ↦ Real.exp (-2 * u z)) =
        -(fun z ↦ Real.exp ((-u) z)) from funext hK_eq, hH_eq, hq_eq x hx,
        MinimalSurface.partialX_neg, partialX_comp_real (Real.hasDerivAt_exp ((-u) x)) hdu.neg,
        MinimalSurface.partialX_neg]
      simp only [Pi.neg_apply]; ring

/-- **Example 7.2 (fundamental-form symmetry from a Liouville symmetry)**: every $C^2$ symmetry
$S$ of the Liouville equation around $u$ induces the fundamental-form symmetry
$S_{A_1} = S_{A_2} = S e^u$, $S_{\kappa_1} = 2 S e^{-2u}$, $S_{\kappa_2} = -2 S e^{-2u}$. -/
theorem example_7_2_minimal_ffSymmetry {u S : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U)
    (hSym : IsPDESymmetryOn liouvilleOp u S U) :
    IsFundamentalFormSymmetryOn (fun x ↦ Real.exp (u x)) (fun x ↦ Real.exp (u x))
      (fun x ↦ -Real.exp (-2 * u x)) (fun x ↦ Real.exp (-2 * u x))
      (fun x ↦ S x * Real.exp (u x)) (fun x ↦ S x * Real.exp (u x))
      (fun x ↦ 2 * S x * Real.exp (-2 * u x)) (fun x ↦ -2 * S x * Real.exp (-2 * u x)) U := by
  rw [isPDESymmetryOn_liouvilleOp_iff hU hu hS] at hSym
  rw [isFundamentalFormSymmetryOn_iff, isLinearizedGMCSystemOn_iff]
  have hp_eq := ffP_exp_exp_on hU hu
  have hq_eq := ffQ_exp_exp_on hU hu
  have hSp_eq := ffSymP_exp_exp_on hU hu hS
  have hSq_eq := ffSymQ_exp_exp_on hU hu hS
  have hH_eq : ∀ y : ℝ², ffH0 (fun z ↦ Real.exp (u z)) (fun z ↦ -Real.exp (-2 * u z)) y =
      Real.exp (-u y) := fun y ↦ by
    rw [ffH0_def, neg_neg, ← Real.exp_add]; congr 1; ring
  have hK_eq : ∀ y : ℝ², ffK0 (fun z ↦ Real.exp (u z)) (fun z ↦ Real.exp (-2 * u z)) y =
      -Real.exp (-u y) := fun y ↦ by
    rw [ffK0_def, neg_mul, ← Real.exp_add]; congr 1; ring
  have hSH_eq : ∀ y : ℝ²,
      ffSymH0 (fun z ↦ Real.exp (u z)) (fun z ↦ -Real.exp (-2 * u z))
        (fun z ↦ S z * Real.exp (u z)) (fun z ↦ 2 * S z * Real.exp (-2 * u z)) y =
        -(S y * Real.exp (-u y)) := fun y ↦ by
    have hexp : Real.exp (-2 * u y) * Real.exp (u y) = Real.exp (-u y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [ffSymH0_apply]
    linear_combination -S y * hexp
  have hSK_eq : ∀ y : ℝ²,
      ffSymK0 (fun z ↦ Real.exp (u z)) (fun z ↦ Real.exp (-2 * u z))
        (fun z ↦ S z * Real.exp (u z)) (fun z ↦ -2 * S z * Real.exp (-2 * u z)) y =
        S y * Real.exp (-u y) := fun y ↦ by
    have hexp : Real.exp (-2 * u y) * Real.exp (u y) = Real.exp (-u y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [ffSymK0_apply]
    linear_combination S y * hexp
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hSp_eq),
      MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hSq_eq),
      ← MinimalSurface.partialYY_def, ← MinimalSurface.partialXX_def,
      hH_eq, hK_eq, hSH_eq, hSK_eq]
    have hexp : Real.exp (-u x) * Real.exp (-u x) = Real.exp (-2 * u x) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination hSym x hx + 2 * S x * hexp
  · have hdu := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hdS := (hS.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hde : DifferentiableAt ℝ (fun y ↦ Real.exp ((-u) y)) x :=
      Real.differentiableAt_exp.comp x hdu.neg
    rw [show ffSymH0 (fun z ↦ Real.exp (u z)) (fun z ↦ -Real.exp (-2 * u z))
        (fun z ↦ S z * Real.exp (u z)) (fun z ↦ 2 * S z * Real.exp (-2 * u z)) =
        -(fun z ↦ S z * Real.exp ((-u) z)) from funext hSH_eq,
      MinimalSurface.partialY_neg, partialY_mul hdS hde,
      partialY_comp_real (Real.hasDerivAt_exp ((-u) x)) hdu.neg, MinimalSurface.partialY_neg,
      hSp_eq x hx, hK_eq, hp_eq x hx, hSK_eq]
    simp only [Pi.neg_apply]; ring
  · have hdu := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hdS := (hS.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hde : DifferentiableAt ℝ (fun y ↦ Real.exp ((-u) y)) x :=
      Real.differentiableAt_exp.comp x hdu.neg
    rw [show ffSymK0 (fun z ↦ Real.exp (u z)) (fun z ↦ Real.exp (-2 * u z))
        (fun z ↦ S z * Real.exp (u z)) (fun z ↦ -2 * S z * Real.exp (-2 * u z)) =
        fun z ↦ S z * Real.exp ((-u) z) from funext hSK_eq,
      partialX_mul hdS hde, partialX_comp_real (Real.hasDerivAt_exp ((-u) x)) hdu.neg,
      MinimalSurface.partialX_neg, hSq_eq x hx, hH_eq, hq_eq x hx, hSH_eq]
    simp only [Pi.neg_apply]; ring

/-- **Example 7.2 (compatible strains for minimal surfaces)**: for any $C^2$ Liouville symmetry
$S$ around $u$ on an open set `U`, the zero-shear zero-twist strains
$\varepsilon_1 = \varepsilon_2 = S$, $k_1 = S e^{-2u}$, $k_2 = -S e^{-2u}$ satisfy Gol'denweizer's
compatibility condition. -/
theorem example_7_2_minimal_strains {u S : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U)
    (hSym : IsPDESymmetryOn liouvilleOp u S U) :
    IsGoldenweizerStrainsOn (fun x ↦ Real.exp (u x)) (fun x ↦ Real.exp (u x))
      (fun x ↦ -Real.exp (-2 * u x)) (fun x ↦ Real.exp (-2 * u x))
      S S 0 (fun x ↦ S x * Real.exp (-2 * u x)) (fun x ↦ -(S x * Real.exp (-2 * u x))) 0 U := by
  have h1 := theorem_7_1_strain_symmetry hU (fun x _ ↦ (Real.exp_pos (u x)).ne')
    (fun x _ ↦ (Real.exp_pos (u x)).ne') (example_7_2_minimal_ffSymmetry hU hu hS hSym)
  refine (isGoldenweizerStrainsOn_zero_congr hU (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun x _ ↦ mul_div_cancel_right₀ (S x) (Real.exp_pos (u x)).ne')
    (fun x _ ↦ mul_div_cancel_right₀ (S x) (Real.exp_pos (u x)).ne')
    (fun x _ ↦ by rw [mul_div_cancel_right₀ (S x) (Real.exp_pos (u x)).ne']; ring)
    (fun x _ ↦ by rw [mul_div_cancel_right₀ (S x) (Real.exp_pos (u x)).ne']; ring)).mp h1

/-- Every Darboux symmetry mode `catenoidSymmetryMode k` yields globally compatible zero-shear
zero-twist strains on the 3D catenoid `catenoidPatch`. -/
theorem example_7_2_catenoid_mode_strains (k : ℝ) :
    IsGoldenweizerStrainsOn (metricA1 catenoidPatch) (metricA2 catenoidPatch)
      (principalCurv1 catenoidPatch) (principalCurv2 catenoidPatch)
      (catenoidSymmetryMode k) (catenoidSymmetryMode k) 0
      (fun x ↦ catenoidSymmetryMode k x * Real.exp (-2 * catenoidConformalFactor x))
      (fun x ↦ -(catenoidSymmetryMode k x * Real.exp (-2 * catenoidConformalFactor x)))
      0 Set.univ := by
  have hbase := example_7_2_minimal_strains isOpen_univ
    (contDiff_catenoidConformalFactor.contDiffOn.of_le le_top)
    ((contDiff_catenoidSymmetryMode k).contDiffOn.of_le le_top)
    (isPDESymmetryOn_catenoidSymmetryMode k)
  refine (isGoldenweizerStrainsOn_zero_congr isOpen_univ
    (fun x _ ↦ (metricA1_catenoidPatch_eq_exp x).symm)
    (fun x _ ↦ (metricA2_catenoidPatch_eq_exp x).symm)
    (fun x _ ↦ by
      rw [principalCurv1_catenoidPatch, exp_neg_two_mul_catenoidConformalFactor, one_div])
    (fun x _ ↦ by
      rw [principalCurv2_catenoidPatch, exp_neg_two_mul_catenoidConformalFactor, one_div])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).mp hbase

/-- **Example 7.2 (concrete 3D catenoid infinite strain family)**: the catenoid `catenoidPatch`
admits infinitely many distinct $C^2$ zero-shear zero-twist compatible strains on `Set.univ`. -/
theorem example_7_2_catenoid_infinite_strains :
    HasInfinitelyManyZeroShearCompatibleStrainsOn
      (metricA1 catenoidPatch) (metricA2 catenoidPatch)
      (principalCurv1 catenoidPatch) (principalCurv2 catenoidPatch) Set.univ := by
  have he2 : ContDiffOn ℝ 2 (fun x ↦ Real.exp (-2 * catenoidConformalFactor x)) Set.univ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_catenoidConformalFactor)).contDiffOn.of_le
      le_top
  refine hasInfinitelyManyZeroShearCompatibleStrainsOn_of_family
    catenoidSymmetryMode catenoidSymmetryMode
    (fun k x ↦ catenoidSymmetryMode k x * Real.exp (-2 * catenoidConformalFactor x))
    (fun k x ↦ -(catenoidSymmetryMode k x * Real.exp (-2 * catenoidConformalFactor x)))
    (fun k ↦ (contDiff_catenoidSymmetryMode k).contDiffOn.of_le le_top)
    (fun k ↦ (contDiff_catenoidSymmetryMode k).contDiffOn.of_le le_top)
    (fun k ↦ ((contDiff_catenoidSymmetryMode k).contDiffOn.of_le le_top).mul he2)
    (fun k ↦ (((contDiff_catenoidSymmetryMode k).contDiffOn.of_le le_top).mul he2).neg)
    example_7_2_catenoid_mode_strains (mem_univ (0 : ℝ²)) ?_
  intro k₁ k₂ hk
  simpa [catenoidSymmetryMode_apply] using hk

end Example72Minimal

/-! #### Example 7.3: Constant mean curvature surfaces (elliptic sinh-Gordon) and CMC cylinder -/

section Example73CMC

/-- The conformal CMC ansatz $\kappa_1 = 2\mathcal{H} e^{-u}\sinh u$,
$\kappa_2 = 2\mathcal{H} e^{-u}\cosh u$ has constant mean curvature $\mathcal{H}$. -/
theorem example_7_3_cmc_meanCurv (cH : ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    ((2 * cH * Real.exp (-u x) * Real.sinh (u x)) +
      (2 * cH * Real.exp (-u x) * Real.cosh (u x))) / 2 = cH := by
  have hsc : Real.sinh (u x) + Real.cosh (u x) = Real.exp (u x) := by
    rw [Real.sinh_eq, Real.cosh_eq]; ring
  have hexp : Real.exp (-u x) * Real.exp (u x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination cH * Real.exp (-u x) * hsc + cH * hexp

/-- **Example 7.3 (GMC–sinh-Gordon equivalence)**: for the conformal CMC parametrization
$A_1 = A_2 = e^u$, $\kappa_1 = 2\mathcal{H} e^{-u}\sinh u$,
$\kappa_2 = 2\mathcal{H} e^{-u}\cosh u$ on an open set `U` ($u \in C^2$), the GMC system holds
if and only if $u$ solves the elliptic sinh-Gordon equation
$u_{\alpha\alpha} + u_{\beta\beta} + 4\mathcal{H}^2 \sinh u \cosh u = 0$. -/
theorem example_7_3_cmc_gmc_iff (cH : ℝ) {u : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) :
    IsGMCFundamentalFormOn (fun x ↦ Real.exp (u x)) (fun x ↦ Real.exp (u x))
      (fun x ↦ 2 * cH * Real.exp (-u x) * Real.sinh (u x))
      (fun x ↦ 2 * cH * Real.exp (-u x) * Real.cosh (u x)) U ↔
      IsPDESolutionOn (ellipticSinhGordonOp cH) u U := by
  have he : ContDiffOn ℝ 2 (fun x ↦ Real.exp (u x)) U := Real.contDiff_exp.comp_contDiffOn hu
  have heneg : ContDiffOn ℝ 1 (fun x ↦ Real.exp (-u x)) U :=
    (Real.contDiff_exp.comp_contDiffOn hu.neg).of_le (by norm_num)
  have hκ₁c : ContDiffOn ℝ 1 (fun x ↦ 2 * cH * Real.exp (-u x) * Real.sinh (u x)) U :=
    (contDiffOn_const.mul heneg).mul ((Real.contDiff_sinh.comp_contDiffOn hu).of_le (by norm_num))
  have hκ₂c : ContDiffOn ℝ 1 (fun x ↦ 2 * cH * Real.exp (-u x) * Real.cosh (u x)) U :=
    (contDiffOn_const.mul heneg).mul ((Real.contDiff_cosh.comp_contDiffOn hu).of_le (by norm_num))
  have hH_eq : ∀ y : ℝ²,
      ffH0 (fun z ↦ Real.exp (u z)) (fun z ↦ 2 * cH * Real.exp (-u z) * Real.sinh (u z)) y =
        -2 * cH * Real.sinh (u y) := fun y ↦ by
    have hexp : Real.exp (-u y) * Real.exp (u y) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [ffH0_def]; linear_combination -2 * cH * Real.sinh (u y) * hexp
  have hK_eq : ∀ y : ℝ²,
      ffK0 (fun z ↦ Real.exp (u z)) (fun z ↦ 2 * cH * Real.exp (-u z) * Real.cosh (u z)) y =
        -2 * cH * Real.cosh (u y) := fun y ↦ by
    have hexp : Real.exp (-u y) * Real.exp (u y) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [ffK0_def]; linear_combination -2 * cH * Real.cosh (u y) * hexp
  have hp_eq := ffP_exp_exp_on hU hu
  have hq_eq := ffQ_exp_exp_on hU hu
  rw [isGMCFundamentalFormOn_def, isGMCSystemOn_def, isPDESolutionOn_iff]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, hG, _, _⟩ x hx
    have hGx := hG x hx
    rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hp_eq),
      MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hq_eq),
      ← MinimalSurface.partialYY_def, ← MinimalSurface.partialXX_def, hH_eq, hK_eq] at hGx
    rw [ellipticSinhGordonOp_apply]; linear_combination hGx
  · intro hsol
    refine ⟨hU, he, he, hκ₁c, hκ₂c, fun x _ ↦ Real.exp_pos _, fun x _ ↦ Real.exp_pos _,
      fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hp_eq),
        MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hq_eq),
        ← MinimalSurface.partialYY_def, ← MinimalSurface.partialXX_def, hH_eq, hK_eq]
      have hs := hsol x hx; rw [ellipticSinhGordonOp_apply] at hs; linear_combination hs
    · have hdu := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
      rw [show ffH0 (fun z ↦ Real.exp (u z))
          (fun z ↦ 2 * cH * Real.exp (-u z) * Real.sinh (u z)) =
        fun z ↦ (-2 * cH) * Real.sinh (u z) from funext hH_eq,
        MinimalSurface.partialY_const_mul,
        partialY_comp_real (Real.hasDerivAt_sinh (u x)) hdu, hp_eq x hx, hK_eq]
      ring
    · have hdu := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
      rw [show ffK0 (fun z ↦ Real.exp (u z))
          (fun z ↦ 2 * cH * Real.exp (-u z) * Real.cosh (u z)) =
        fun z ↦ (-2 * cH) * Real.cosh (u z) from funext hK_eq,
        MinimalSurface.partialX_const_mul,
        partialX_comp_real (Real.hasDerivAt_cosh (u x)) hdu, hq_eq x hx, hH_eq]
      ring

/-- **Example 7.3 (fundamental-form symmetry from an elliptic sinh-Gordon symmetry)**: every
$C^2$ symmetry $S$ of `ellipticSinhGordonOp cH` around $u$ induces a fundamental-form symmetry
of the conformal CMC data. -/
theorem example_7_3_cmc_ffSymmetry (cH : ℝ) {u S : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U)
    (hSym : IsPDESymmetryOn (ellipticSinhGordonOp cH) u S U) :
    IsFundamentalFormSymmetryOn (fun x ↦ Real.exp (u x)) (fun x ↦ Real.exp (u x))
      (fun x ↦ 2 * cH * Real.exp (-u x) * Real.sinh (u x))
      (fun x ↦ 2 * cH * Real.exp (-u x) * Real.cosh (u x))
      (fun x ↦ S x * Real.exp (u x)) (fun x ↦ S x * Real.exp (u x))
      (fun x ↦ 2 * cH * S x * Real.exp (-u x) * (Real.cosh (u x) - Real.sinh (u x)))
      (fun x ↦ 2 * cH * S x * Real.exp (-u x) * (Real.sinh (u x) - Real.cosh (u x))) U := by
  rw [isPDESymmetryOn_ellipticSinhGordonOp_iff hU hu hS] at hSym
  rw [isFundamentalFormSymmetryOn_iff, isLinearizedGMCSystemOn_iff]
  have hp_eq := ffP_exp_exp_on hU hu
  have hq_eq := ffQ_exp_exp_on hU hu
  have hSp_eq := ffSymP_exp_exp_on hU hu hS
  have hSq_eq := ffSymQ_exp_exp_on hU hu hS
  have hH_eq : ∀ y : ℝ²,
      ffH0 (fun z ↦ Real.exp (u z)) (fun z ↦ 2 * cH * Real.exp (-u z) * Real.sinh (u z)) y =
        -2 * cH * Real.sinh (u y) := fun y ↦ by
    have hexp : Real.exp (-u y) * Real.exp (u y) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [ffH0_def]; linear_combination -2 * cH * Real.sinh (u y) * hexp
  have hK_eq : ∀ y : ℝ²,
      ffK0 (fun z ↦ Real.exp (u z)) (fun z ↦ 2 * cH * Real.exp (-u z) * Real.cosh (u z)) y =
        -2 * cH * Real.cosh (u y) := fun y ↦ by
    have hexp : Real.exp (-u y) * Real.exp (u y) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [ffK0_def]; linear_combination -2 * cH * Real.cosh (u y) * hexp
  have hSH_eq : ∀ y : ℝ²,
      ffSymH0 (fun z ↦ Real.exp (u z)) (fun z ↦ 2 * cH * Real.exp (-u z) * Real.sinh (u z))
        (fun z ↦ S z * Real.exp (u z))
        (fun z ↦ 2 * cH * S z * Real.exp (-u z) * (Real.cosh (u z) - Real.sinh (u z))) y =
        (-2 * cH) * (S y * Real.cosh (u y)) := fun y ↦ by
    have hexp : Real.exp (-u y) * Real.exp (u y) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [ffSymH0_apply]; linear_combination -2 * cH * S y * Real.cosh (u y) * hexp
  have hSK_eq : ∀ y : ℝ²,
      ffSymK0 (fun z ↦ Real.exp (u z)) (fun z ↦ 2 * cH * Real.exp (-u z) * Real.cosh (u z))
        (fun z ↦ S z * Real.exp (u z))
        (fun z ↦ 2 * cH * S z * Real.exp (-u z) * (Real.sinh (u z) - Real.cosh (u z))) y =
        (-2 * cH) * (S y * Real.sinh (u y)) := fun y ↦ by
    have hexp : Real.exp (-u y) * Real.exp (u y) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [ffSymK0_apply]; linear_combination -2 * cH * S y * Real.sinh (u y) * hexp
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hSp_eq),
      MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hSq_eq),
      ← MinimalSurface.partialYY_def, ← MinimalSurface.partialXX_def,
      hH_eq, hK_eq, hSH_eq, hSK_eq]
    linear_combination hSym x hx - 4 * cH ^ 2 * S x * Real.cosh_two_mul (u x)
  · have hdu := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hdS := (hS.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hdc : DifferentiableAt ℝ (fun y ↦ Real.cosh (u y)) x :=
      Real.differentiableAt_cosh.comp x hdu
    rw [show ffSymH0 (fun z ↦ Real.exp (u z))
        (fun z ↦ 2 * cH * Real.exp (-u z) * Real.sinh (u z))
        (fun z ↦ S z * Real.exp (u z))
        (fun z ↦ 2 * cH * S z * Real.exp (-u z) * (Real.cosh (u z) - Real.sinh (u z))) =
        fun z ↦ (-2 * cH) * (S z * Real.cosh (u z)) from funext hSH_eq,
      MinimalSurface.partialY_const_mul, partialY_mul hdS hdc,
      partialY_comp_real (Real.hasDerivAt_cosh (u x)) hdu,
      hSp_eq x hx, hK_eq, hp_eq x hx, hSK_eq]
    ring
  · have hdu := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hdS := (hS.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hds : DifferentiableAt ℝ (fun y ↦ Real.sinh (u y)) x :=
      Real.differentiableAt_sinh.comp x hdu
    rw [show ffSymK0 (fun z ↦ Real.exp (u z))
        (fun z ↦ 2 * cH * Real.exp (-u z) * Real.cosh (u z))
        (fun z ↦ S z * Real.exp (u z))
        (fun z ↦ 2 * cH * S z * Real.exp (-u z) * (Real.sinh (u z) - Real.cosh (u z))) =
        fun z ↦ (-2 * cH) * (S z * Real.sinh (u z)) from funext hSK_eq,
      MinimalSurface.partialX_const_mul, partialX_mul hdS hds,
      partialX_comp_real (Real.hasDerivAt_sinh (u x)) hdu,
      hSq_eq x hx, hH_eq, hq_eq x hx, hSH_eq]
    ring

/-- **Example 7.3 (compatible strains for CMC surfaces)**: for any $C^2$ elliptic sinh-Gordon
symmetry $S$ around $u$ on an open set `U`, the zero-shear zero-twist strains
$\varepsilon_1 = \varepsilon_2 = S$, $k_1 = 2\mathcal{H} S e^{-u} \cosh u$,
$k_2 = 2\mathcal{H} S e^{-u} \sinh u$ satisfy Gol'denweizer's compatibility condition. -/
theorem example_7_3_cmc_strains (cH : ℝ) {u S : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U)
    (hSym : IsPDESymmetryOn (ellipticSinhGordonOp cH) u S U) :
    IsGoldenweizerStrainsOn (fun x ↦ Real.exp (u x)) (fun x ↦ Real.exp (u x))
      (fun x ↦ 2 * cH * Real.exp (-u x) * Real.sinh (u x))
      (fun x ↦ 2 * cH * Real.exp (-u x) * Real.cosh (u x))
      S S 0
      (fun x ↦ 2 * cH * S x * Real.exp (-u x) * Real.cosh (u x))
      (fun x ↦ 2 * cH * S x * Real.exp (-u x) * Real.sinh (u x)) 0 U := by
  have h1 := theorem_7_1_strain_symmetry hU (fun x _ ↦ (Real.exp_pos (u x)).ne')
    (fun x _ ↦ (Real.exp_pos (u x)).ne') (example_7_3_cmc_ffSymmetry cH hU hu hS hSym)
  refine (isGoldenweizerStrainsOn_zero_congr hU (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun x _ ↦ mul_div_cancel_right₀ (S x) (Real.exp_pos (u x)).ne')
    (fun x _ ↦ mul_div_cancel_right₀ (S x) (Real.exp_pos (u x)).ne')
    (fun x _ ↦ by rw [mul_div_cancel_right₀ (S x) (Real.exp_pos (u x)).ne']; ring)
    (fun x _ ↦ by rw [mul_div_cancel_right₀ (S x) (Real.exp_pos (u x)).ne']; ring)).mp h1

/-- Every Fourier–hyperbolic symmetry mode `cmcCylinderSymmetryMode cH k` yields globally
compatible zero-shear zero-twist strains on the 3D CMC cylinder `cmcCylinderPatch cH`. -/
theorem example_7_3_cmcCylinder_mode_strains {cH : ℝ} (hcH : cH ≠ 0) (k : ℝ) :
    IsGoldenweizerStrainsOn (metricA1 (cmcCylinderPatch cH)) (metricA2 (cmcCylinderPatch cH))
      (principalCurv1 (cmcCylinderPatch cH)) (principalCurv2 (cmcCylinderPatch cH))
      (cmcCylinderSymmetryMode cH k) (cmcCylinderSymmetryMode cH k) 0
      (fun x ↦ 2 * cH * cmcCylinderSymmetryMode cH k x) 0 0 Set.univ := by
  have hbase := example_7_3_cmc_strains cH isOpen_univ (u := fun _ ↦ (0 : ℝ)) contDiffOn_const
    ((contDiff_cmcCylinderSymmetryMode cH k).contDiffOn.of_le le_top)
    (isPDESymmetryOn_cmcCylinderSymmetryMode cH k)
  refine (isGoldenweizerStrainsOn_zero_congr isOpen_univ
    (fun x _ ↦ by rw [metricA1_cmcCylinderPatch hcH, Real.exp_zero])
    (fun x _ ↦ by rw [metricA2_cmcCylinderPatch hcH, Real.exp_zero])
    (fun x _ ↦ by
      rw [principalCurv1_cmcCylinderPatch hcH, neg_zero, Real.exp_zero, Real.sinh_zero, mul_zero])
    (fun x _ ↦ by
      rw [principalCurv2_cmcCylinderPatch hcH, neg_zero, Real.exp_zero, Real.cosh_zero,
        mul_one, mul_one])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun x _ ↦ by rw [neg_zero, Real.exp_zero, Real.cosh_zero, mul_one, mul_one])
    (fun x _ ↦ by rw [Real.sinh_zero, mul_zero]; rfl)).mp hbase

/-- **Example 7.3 (concrete 3D CMC cylinder infinite strain family)**: for every
$\mathcal{H} \neq 0$, `cmcCylinderPatch cH` admits infinitely many distinct $C^2$ zero-shear
zero-twist compatible strains on `Set.univ`. -/
theorem example_7_3_cmcCylinder_infinite_strains {cH : ℝ} (hcH : cH ≠ 0) :
    HasInfinitelyManyZeroShearCompatibleStrainsOn
      (metricA1 (cmcCylinderPatch cH)) (metricA2 (cmcCylinderPatch cH))
      (principalCurv1 (cmcCylinderPatch cH)) (principalCurv2 (cmcCylinderPatch cH)) Set.univ := by
  refine hasInfinitelyManyZeroShearCompatibleStrainsOn_of_family
    (fun n : ℕ ↦ cmcCylinderSymmetryMode cH (n : ℝ))
    (fun n : ℕ ↦ cmcCylinderSymmetryMode cH (n : ℝ))
    (fun n : ℕ ↦ fun x ↦ 2 * cH * cmcCylinderSymmetryMode cH (n : ℝ) x)
    (fun _ : ℕ ↦ (0 : ℝ² → ℝ))
    (fun n ↦ (contDiff_cmcCylinderSymmetryMode cH (n : ℝ)).contDiffOn.of_le le_top)
    (fun n ↦ (contDiff_cmcCylinderSymmetryMode cH (n : ℝ)).contDiffOn.of_le le_top)
    (fun n ↦ contDiffOn_const.mul
      ((contDiff_cmcCylinderSymmetryMode cH (n : ℝ)).contDiffOn.of_le le_top))
    (fun _ ↦ contDiffOn_const)
    (fun n ↦ example_7_3_cmcCylinder_mode_strains hcH (n : ℝ))
    (mem_univ (WithLp.toLp 2 ![0, 1])) ?_
  have hmono : StrictMono (fun n : ℕ ↦ cmcCylinderSymmetryMode cH (n : ℝ)
      (WithLp.toLp 2 ![0, 1])) := fun m n hmn ↦ by
    dsimp only
    simp only [cmcCylinderSymmetryMode_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, mul_one, Real.cos_zero]
    exact strictMonoOn_cosh_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) (Nat.cast_lt.mpr hmn)
  exact hmono.injective

end Example73CMC

/-! #### Example 7.4: Pseudo-spherical surfaces (sine-Gordon) and Beltrami pseudosphere -/

section Example74Pseudospherical

/-- The pseudo-spherical ansatz $\kappa_1 = \rho^{-1} \tan u$,
$\kappa_2 = -\rho^{-1} (\tan u)^{-1}$ has constant negative Gaussian curvature $-1 / \rho^2$
wherever $\cos u \neq 0$ and $\sin u \neq 0$. -/
theorem example_7_4_pseudospherical_gaussCurv {ρ : ℝ} {u : ℝ² → ℝ} {x : ℝ²}
    (hc : Real.cos (u x) ≠ 0) (hs : Real.sin (u x) ≠ 0) :
    ((1 / ρ) * Real.tan (u x)) * (-(1 / ρ) * (Real.tan (u x))⁻¹) = -1 / ρ ^ 2 := by
  have ht : Real.tan (u x) ≠ 0 := by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hs hc
  field_simp [ht]

private lemma ffP_cos_sin {u : ℝ² → ℝ} {x : ℝ²} (hu : DifferentiableAt ℝ u x)
    (hs : Real.sin (u x) ≠ 0) :
    ffP (fun y ↦ Real.cos (u y)) (fun y ↦ Real.sin (u y)) x = -MinimalSurface.partialY u x := by
  rw [ffP_def, partialY_comp_real (Real.hasDerivAt_cos (u x)) hu]
  field_simp [hs]

private lemma ffQ_cos_sin {u : ℝ² → ℝ} {x : ℝ²} (hu : DifferentiableAt ℝ u x)
    (hc : Real.cos (u x) ≠ 0) :
    ffQ (fun y ↦ Real.cos (u y)) (fun y ↦ Real.sin (u y)) x = MinimalSurface.partialX u x := by
  rw [ffQ_def, partialX_comp_real (Real.hasDerivAt_sin (u x)) hu]
  field_simp [hc]

private lemma ffSymP_cos_sin {u S : ℝ² → ℝ} {x : ℝ²}
    (hu : DifferentiableAt ℝ u x) (hS : DifferentiableAt ℝ S x) (hs : Real.sin (u x) ≠ 0) :
    ffSymP (fun y ↦ Real.cos (u y)) (fun y ↦ Real.sin (u y))
      (fun y ↦ -S y * Real.sin (u y)) (fun y ↦ S y * Real.cos (u y)) x =
      -MinimalSurface.partialY S x := by
  have hds : DifferentiableAt ℝ (fun y ↦ Real.sin (u y)) x := Real.differentiableAt_sin.comp x hu
  rw [ffSymP_apply,
    show (fun y ↦ -S y * Real.sin (u y)) = fun y ↦ (-S) y * Real.sin (u y) from rfl,
    partialY_mul hS.neg hds, MinimalSurface.partialY_neg,
    partialY_comp_real (Real.hasDerivAt_sin (u x)) hu,
    partialY_comp_real (Real.hasDerivAt_cos (u x)) hu]
  simp only [Pi.neg_apply]
  field_simp [hs]; ring

private lemma ffSymQ_cos_sin {u S : ℝ² → ℝ} {x : ℝ²}
    (hu : DifferentiableAt ℝ u x) (hS : DifferentiableAt ℝ S x) (hc : Real.cos (u x) ≠ 0) :
    ffSymQ (fun y ↦ Real.cos (u y)) (fun y ↦ Real.sin (u y))
      (fun y ↦ -S y * Real.sin (u y)) (fun y ↦ S y * Real.cos (u y)) x =
      MinimalSurface.partialX S x := by
  have hdc : DifferentiableAt ℝ (fun y ↦ Real.cos (u y)) x := Real.differentiableAt_cos.comp x hu
  rw [ffSymQ_apply, partialX_mul hS hdc,
    partialX_comp_real (Real.hasDerivAt_cos (u x)) hu,
    partialX_comp_real (Real.hasDerivAt_sin (u x)) hu]
  field_simp [hc]; ring

/-- **Example 7.4 (GMC–sine-Gordon equivalence)**: for a pseudo-spherical surface with
$A_1 = \cos u$, $A_2 = \sin u$, $\kappa_1 = \rho^{-1} \tan u$, $\kappa_2 = -\rho^{-1} (\tan u)^{-1}$
on an open set `U` ($u \in C^2$, $\cos u > 0$, $\sin u > 0$), the GMC system holds if and only if
$u$ solves the hyperbolic sine-Gordon equation
$u_{\alpha\alpha} - u_{\beta\beta} = \rho^{-2} \sin u \cos u$. -/
theorem example_7_4_pseudospherical_gmc_iff {ρ : ℝ} (hρ : ρ ≠ 0) {u : ℝ² → ℝ} {U : Set ℝ²}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hpos : ∀ x ∈ U, 0 < Real.cos (u x) ∧ 0 < Real.sin (u x)) :
    IsGMCFundamentalFormOn (fun x ↦ Real.cos (u x)) (fun x ↦ Real.sin (u x))
      (fun x ↦ (1 / ρ) * Real.tan (u x)) (fun x ↦ -(1 / ρ) * (Real.tan (u x))⁻¹) U ↔
      IsPDESolutionOn (sineGordonOp ρ) u U := by
  have hcos_c : ContDiffOn ℝ 2 (fun x ↦ Real.cos (u x)) U := Real.contDiff_cos.comp_contDiffOn hu
  have hsin_c : ContDiffOn ℝ 2 (fun x ↦ Real.sin (u x)) U := Real.contDiff_sin.comp_contDiffOn hu
  have hκ₁c : ContDiffOn ℝ 1 (fun x ↦ (1 / ρ) * Real.tan (u x)) U := by
    have htan : (fun x ↦ (1 / ρ) * Real.tan (u x)) =
        fun x ↦ (1 / ρ) * (Real.sin (u x) / Real.cos (u x)) :=
      funext fun x ↦ by rw [Real.tan_eq_sin_div_cos]
    rw [htan]
    exact (contDiffOn_const.mul (hsin_c.div hcos_c fun x hx ↦ (hpos x hx).1.ne')).of_le
      (by norm_num)
  have hκ₂c : ContDiffOn ℝ 1 (fun x ↦ -(1 / ρ) * (Real.tan (u x))⁻¹) U := by
    have hcot : (fun x ↦ -(1 / ρ) * (Real.tan (u x))⁻¹) =
        fun x ↦ -(1 / ρ) * (Real.cos (u x) / Real.sin (u x)) :=
      funext fun x ↦ by rw [Real.tan_eq_sin_div_cos, inv_div]
    rw [hcot]
    exact (contDiffOn_const.mul (hcos_c.div hsin_c fun x hx ↦ (hpos x hx).2.ne')).of_le
      (by norm_num)
  have hH_eq : ∀ y ∈ U,
      ffH0 (fun z ↦ Real.cos (u z)) (fun z ↦ (1 / ρ) * Real.tan (u z)) y =
        -(1 / ρ) * Real.sin (u y) := fun y hy ↦ by
    rw [ffH0_def, Real.tan_eq_sin_div_cos]
    field_simp [hρ, (hpos y hy).1.ne']
  have hK_eq : ∀ y ∈ U,
      ffK0 (fun z ↦ Real.sin (u z)) (fun z ↦ -(1 / ρ) * (Real.tan (u z))⁻¹) y =
        (1 / ρ) * Real.cos (u y) := fun y hy ↦ by
    rw [ffK0_def, Real.tan_eq_sin_div_cos, inv_div]
    field_simp [hρ, (hpos y hy).2.ne']
  have hp_eq : ∀ y ∈ U, ffP (fun z ↦ Real.cos (u z)) (fun z ↦ Real.sin (u z)) y =
      -MinimalSurface.partialY u y := fun y hy ↦
    ffP_cos_sin ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) (hpos y hy).2.ne'
  have hq_eq : ∀ y ∈ U, ffQ (fun z ↦ Real.cos (u z)) (fun z ↦ Real.sin (u z)) y =
      MinimalSurface.partialX u y := fun y hy ↦
    ffQ_cos_sin ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) (hpos y hy).1.ne'
  rw [isGMCFundamentalFormOn_def, isGMCSystemOn_def, isPDESolutionOn_iff]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, hG, _, _⟩ x hx
    have hGx := hG x hx
    rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hp_eq),
      MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hq_eq),
      show (fun y ↦ -MinimalSurface.partialY u y) = -MinimalSurface.partialY u from rfl,
      MinimalSurface.partialY_neg, ← MinimalSurface.partialYY_def, ← MinimalSurface.partialXX_def,
      hH_eq x hx, hK_eq x hx] at hGx
    rw [sineGordonOp_apply]; linear_combination hGx
  · intro hsol
    refine ⟨hU, hcos_c, hsin_c, hκ₁c, hκ₂c, fun x hx ↦ (hpos x hx).1, fun x hx ↦ (hpos x hx).2,
      fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hp_eq),
        MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hq_eq),
        show (fun y ↦ -MinimalSurface.partialY u y) = -MinimalSurface.partialY u from rfl,
        MinimalSurface.partialY_neg, ← MinimalSurface.partialYY_def, ← MinimalSurface.partialXX_def,
        hH_eq x hx, hK_eq x hx]
      have hs := hsol x hx; rw [sineGordonOp_apply] at hs; linear_combination hs
    · have hdu := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
      rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hH_eq),
        MinimalSurface.partialY_const_mul,
        partialY_comp_real (Real.hasDerivAt_sin (u x)) hdu, hp_eq x hx, hK_eq x hx]
      ring
    · have hdu := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
      rw [MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hK_eq),
        MinimalSurface.partialX_const_mul,
        partialX_comp_real (Real.hasDerivAt_cos (u x)) hdu, hq_eq x hx, hH_eq x hx]
      ring

/-- **Example 7.4 (fundamental-form symmetry from a sine-Gordon symmetry)**: every $C^2$
symmetry $S$ of `sineGordonOp ρ` around $u$ induces a fundamental-form symmetry of the
pseudo-spherical data $(A_1, A_2, \kappa_1, \kappa_2)$. -/
theorem example_7_4_pseudospherical_ffSymmetry {ρ : ℝ} (hρ : ρ ≠ 0) {u S : ℝ² → ℝ} {U : Set ℝ²}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U)
    (hpos : ∀ x ∈ U, 0 < Real.cos (u x) ∧ 0 < Real.sin (u x))
    (hSym : IsPDESymmetryOn (sineGordonOp ρ) u S U) :
    IsFundamentalFormSymmetryOn (fun x ↦ Real.cos (u x)) (fun x ↦ Real.sin (u x))
      (fun x ↦ (1 / ρ) * Real.tan (u x)) (fun x ↦ -(1 / ρ) * (Real.tan (u x))⁻¹)
      (fun x ↦ -S x * Real.sin (u x)) (fun x ↦ S x * Real.cos (u x))
      (fun x ↦ (S x / ρ) / Real.cos (u x) ^ 2)
      (fun x ↦ (S x / ρ) / Real.sin (u x) ^ 2) U := by
  rw [isPDESymmetryOn_sineGordonOp_iff hU hu hS] at hSym
  rw [isFundamentalFormSymmetryOn_iff, isLinearizedGMCSystemOn_iff]
  have hp_eq : ∀ y ∈ U, ffP (fun z ↦ Real.cos (u z)) (fun z ↦ Real.sin (u z)) y =
      -MinimalSurface.partialY u y := fun y hy ↦
    ffP_cos_sin ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) (hpos y hy).2.ne'
  have hq_eq : ∀ y ∈ U, ffQ (fun z ↦ Real.cos (u z)) (fun z ↦ Real.sin (u z)) y =
      MinimalSurface.partialX u y := fun y hy ↦
    ffQ_cos_sin ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) (hpos y hy).1.ne'
  have hSp_eq : ∀ y ∈ U,
      ffSymP (fun z ↦ Real.cos (u z)) (fun z ↦ Real.sin (u z))
        (fun z ↦ -S z * Real.sin (u z)) (fun z ↦ S z * Real.cos (u z)) y =
        -MinimalSurface.partialY S y := fun y hy ↦
    ffSymP_cos_sin ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))
      ((hS.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) (hpos y hy).2.ne'
  have hSq_eq : ∀ y ∈ U,
      ffSymQ (fun z ↦ Real.cos (u z)) (fun z ↦ Real.sin (u z))
        (fun z ↦ -S z * Real.sin (u z)) (fun z ↦ S z * Real.cos (u z)) y =
        MinimalSurface.partialX S y := fun y hy ↦
    ffSymQ_cos_sin ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))
      ((hS.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) (hpos y hy).1.ne'
  have hH_eq : ∀ y ∈ U,
      ffH0 (fun z ↦ Real.cos (u z)) (fun z ↦ (1 / ρ) * Real.tan (u z)) y =
        -(1 / ρ) * Real.sin (u y) := fun y hy ↦ by
    rw [ffH0_def, Real.tan_eq_sin_div_cos]
    field_simp [hρ, (hpos y hy).1.ne']
  have hK_eq : ∀ y ∈ U,
      ffK0 (fun z ↦ Real.sin (u z)) (fun z ↦ -(1 / ρ) * (Real.tan (u z))⁻¹) y =
        (1 / ρ) * Real.cos (u y) := fun y hy ↦ by
    rw [ffK0_def, Real.tan_eq_sin_div_cos, inv_div]
    field_simp [hρ, (hpos y hy).2.ne']
  have hSH_eq : ∀ y ∈ U,
      ffSymH0 (fun z ↦ Real.cos (u z)) (fun z ↦ (1 / ρ) * Real.tan (u z))
        (fun z ↦ -S z * Real.sin (u z)) (fun z ↦ (S z / ρ) / Real.cos (u z) ^ 2) y =
        -(1 / ρ) * (S y * Real.cos (u y)) := fun y hy ↦ by
    rw [ffSymH0_apply, Real.tan_eq_sin_div_cos]
    have hc : Real.cos (u y) ≠ 0 := (hpos y hy).1.ne'
    field_simp [hρ, hc]
    linear_combination S y * Real.cos_sq_add_sin_sq (u y)
  have hSK_eq : ∀ y ∈ U,
      ffSymK0 (fun z ↦ Real.sin (u z)) (fun z ↦ -(1 / ρ) * (Real.tan (u z))⁻¹)
        (fun z ↦ S z * Real.cos (u z)) (fun z ↦ (S z / ρ) / Real.sin (u z) ^ 2) y =
        -(1 / ρ) * (S y * Real.sin (u y)) := fun y hy ↦ by
    rw [ffSymK0_apply, Real.tan_eq_sin_div_cos, inv_div]
    have hs : Real.sin (u y) ≠ 0 := (hpos y hy).2.ne'
    field_simp [hρ, hs]
    linear_combination S y * Real.sin_sq_add_cos_sq (u y)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hSp_eq),
      MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hSq_eq),
      show (fun y ↦ -MinimalSurface.partialY S y) = -MinimalSurface.partialY S from rfl,
      MinimalSurface.partialY_neg, ← MinimalSurface.partialYY_def, ← MinimalSurface.partialXX_def,
      hH_eq x hx, hK_eq x hx, hSH_eq x hx, hSK_eq x hx]
    linear_combination hSym x hx + (1 / ρ ^ 2) * S x * Real.cos_two_mul' (u x)
  · have hdu := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hdS := (hS.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hdc : DifferentiableAt ℝ (fun y ↦ Real.cos (u y)) x :=
      Real.differentiableAt_cos.comp x hdu
    rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hSH_eq),
      MinimalSurface.partialY_const_mul, partialY_mul hdS hdc,
      partialY_comp_real (Real.hasDerivAt_cos (u x)) hdu,
      hSp_eq x hx, hK_eq x hx, hp_eq x hx, hSK_eq x hx]
    ring
  · have hdu := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hdS := (hS.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hds : DifferentiableAt ℝ (fun y ↦ Real.sin (u y)) x :=
      Real.differentiableAt_sin.comp x hdu
    rw [MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hSK_eq),
      MinimalSurface.partialX_const_mul, partialX_mul hdS hds,
      partialX_comp_real (Real.hasDerivAt_sin (u x)) hdu,
      hSq_eq x hx, hH_eq x hx, hq_eq x hx, hSH_eq x hx]
    ring

/-- **Example 7.4 (compatible strains for pseudo-spherical surfaces)**: for any $C^2$ sine-Gordon
symmetry $S$ around $u$ on an open set `U` where $\cos u > 0$ and $\sin u > 0$, the zero-shear
zero-twist strains $\varepsilon_1 = -S \tan u$, $\varepsilon_2 = S \cos u / \sin u$,
$k_1 = k_2 = S / \rho$ satisfy Gol'denweizer's compatibility condition. -/
theorem example_7_4_pseudospherical_strains {ρ : ℝ} (hρ : ρ ≠ 0) {u S : ℝ² → ℝ} {U : Set ℝ²}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U)
    (hpos : ∀ x ∈ U, 0 < Real.cos (u x) ∧ 0 < Real.sin (u x))
    (hSym : IsPDESymmetryOn (sineGordonOp ρ) u S U) :
    IsGoldenweizerStrainsOn (fun x ↦ Real.cos (u x)) (fun x ↦ Real.sin (u x))
      (fun x ↦ (1 / ρ) * Real.tan (u x)) (fun x ↦ -(1 / ρ) * (Real.tan (u x))⁻¹)
      (fun x ↦ -S x * Real.tan (u x)) (fun x ↦ S x * (Real.cos (u x) / Real.sin (u x))) 0
      (fun x ↦ S x / ρ) (fun x ↦ S x / ρ) 0 U := by
  have h1 := theorem_7_1_strain_symmetry hU (fun x hx ↦ (hpos x hx).1.ne')
    (fun x hx ↦ (hpos x hx).2.ne') (example_7_4_pseudospherical_ffSymmetry hρ hU hu hS hpos hSym)
  refine (isGoldenweizerStrainsOn_zero_congr hU (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun x hx ↦ by rw [Real.tan_eq_sin_div_cos]; field_simp [(hpos x hx).1.ne'])
    (fun x hx ↦ by field_simp [(hpos x hx).2.ne'])
    (fun x hx ↦ by
      rw [Real.tan_eq_sin_div_cos]
      have hc : Real.cos (u x) ≠ 0 := (hpos x hx).1.ne'
      field_simp [hρ, hc]
      linear_combination -S x * Real.cos_sq_add_sin_sq (u x))
    (fun x hx ↦ by
      rw [Real.tan_eq_sin_div_cos, inv_div]
      have hs : Real.sin (u x) ≠ 0 := (hpos x hx).2.ne'
      field_simp [hρ, hs]
      linear_combination -S x * Real.sin_sq_add_cos_sq (u x))).mp h1

private lemma pseudosphere_cos_sin_pos {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²}
    (hx : x ∈ pseudosphereDomain) :
    0 < Real.cos (pseudosphereAngle ρ x) ∧ 0 < Real.sin (pseudosphereAngle ρ x) := by
  have hb := pseudosphereAngle_bounds hρ hx
  exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb.2⟩,
    Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [Real.pi_pos])⟩

/-- Every Bäcklund-linearized symmetry mode `pseudosphereSymmetryMode ρ θ` yields compatible
zero-shear zero-twist strains on Beltrami's 3D pseudosphere `pseudospherePatch ρ` over
`pseudosphereDomain`. -/
theorem example_7_4_pseudosphere_mode_strains {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    IsGoldenweizerStrainsOn
      (metricA1 (pseudospherePatch ρ)) (metricA2 (pseudospherePatch ρ))
      (principalCurv1 (pseudospherePatch ρ)) (principalCurv2 (pseudospherePatch ρ))
      (fun x ↦ -pseudosphereSymmetryMode ρ θ x * Real.tan (pseudosphereAngle ρ x))
      (fun x ↦ pseudosphereSymmetryMode ρ θ x *
        (Real.cos (pseudosphereAngle ρ x) / Real.sin (pseudosphereAngle ρ x))) 0
      (fun x ↦ pseudosphereSymmetryMode ρ θ x / ρ)
      (fun x ↦ pseudosphereSymmetryMode ρ θ x / ρ) 0 pseudosphereDomain := by
  have hbase := example_7_4_pseudospherical_strains hρ.ne' isOpen_pseudosphereDomain
    ((contDiffOn_pseudosphereAngle ρ).of_le le_top)
    ((contDiff_pseudosphereSymmetryMode ρ θ).contDiffOn.of_le le_top)
    (fun _ hx ↦ pseudosphere_cos_sin_pos hρ hx)
    (isPDESymmetryOn_pseudosphereSymmetryMode hρ θ)
  refine (isGoldenweizerStrainsOn_zero_congr isOpen_pseudosphereDomain
    (fun _ hx ↦ (metricA1_pseudospherePatch_eq_cos hρ hx).symm)
    (fun x _ ↦ (metricA2_pseudospherePatch_eq_sin hρ x).symm)
    (fun x hx ↦ by
      have hs : Real.sinh (x 0 / ρ) ≠ 0 :=
        (Real.sinh_pos_iff.mpr (div_pos (mem_pseudosphereDomain_iff.mp hx) hρ)).ne'
      rw [principalCurv1_pseudospherePatch hρ hx, Real.tan_eq_sin_div_cos,
        sin_pseudosphereAngle, cos_pseudosphereAngle, Real.tanh_eq_sinh_div_cosh]
      field_simp [hρ.ne', hs, (Real.cosh_pos (x 0 / ρ)).ne'])
    (fun x hx ↦ by
      have hs : Real.sinh (x 0 / ρ) ≠ 0 :=
        (Real.sinh_pos_iff.mpr (div_pos (mem_pseudosphereDomain_iff.mp hx) hρ)).ne'
      rw [principalCurv2_pseudospherePatch hρ hx, Real.tan_eq_sin_div_cos, inv_div,
        sin_pseudosphereAngle, cos_pseudosphereAngle, Real.tanh_eq_sinh_div_cosh]
      field_simp [hρ.ne', hs, (Real.cosh_pos (x 0 / ρ)).ne'])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).mp hbase

/-- **Example 7.4 (concrete 3D Beltrami pseudosphere infinite strain family)**: for every
$\rho > 0$, `pseudospherePatch ρ` admits infinitely many distinct $C^2$ zero-shear zero-twist
compatible strains on `pseudosphereDomain`. -/
theorem example_7_4_pseudosphere_infinite_strains {ρ : ℝ} (hρ : 0 < ρ) :
    HasInfinitelyManyZeroShearCompatibleStrainsOn
      (metricA1 (pseudospherePatch ρ)) (metricA2 (pseudospherePatch ρ))
      (principalCurv1 (pseudospherePatch ρ)) (principalCurv2 (pseudospherePatch ρ))
      pseudosphereDomain := by
  have hu2 : ContDiffOn ℝ 2 (pseudosphereAngle ρ) pseudosphereDomain :=
    (contDiffOn_pseudosphereAngle ρ).of_le le_top
  have hcos2 : ContDiffOn ℝ 2 (fun x ↦ Real.cos (pseudosphereAngle ρ x)) pseudosphereDomain :=
    Real.contDiff_cos.comp_contDiffOn hu2
  have hsin2 : ContDiffOn ℝ 2 (fun x ↦ Real.sin (pseudosphereAngle ρ x)) pseudosphereDomain :=
    Real.contDiff_sin.comp_contDiffOn hu2
  have htan2 : ContDiffOn ℝ 2 (fun x ↦ Real.tan (pseudosphereAngle ρ x)) pseudosphereDomain := by
    have hfun : (fun x ↦ Real.tan (pseudosphereAngle ρ x)) =
        fun x ↦ Real.sin (pseudosphereAngle ρ x) / Real.cos (pseudosphereAngle ρ x) :=
      funext fun x ↦ Real.tan_eq_sin_div_cos _
    rw [hfun]
    exact hsin2.div hcos2 fun x hx ↦ (pseudosphere_cos_sin_pos hρ hx).1.ne'
  have hcot2 : ContDiffOn ℝ 2
      (fun x ↦ Real.cos (pseudosphereAngle ρ x) / Real.sin (pseudosphereAngle ρ x))
      pseudosphereDomain :=
    hcos2.div hsin2 fun x hx ↦ (pseudosphere_cos_sin_pos hρ hx).2.ne'
  let x₀ : ℝ² := WithLp.toLp 2 ![ρ, 0]
  have hx₀ : x₀ ∈ pseudosphereDomain := by
    simpa only [mem_pseudosphereDomain_iff, x₀, Matrix.cons_val_zero] using hρ
  refine hasInfinitelyManyZeroShearCompatibleStrainsOn_of_family
    (fun n : ℕ ↦ fun x ↦ -pseudosphereSymmetryMode ρ (n : ℝ) x * Real.tan (pseudosphereAngle ρ x))
    (fun n : ℕ ↦ fun x ↦ pseudosphereSymmetryMode ρ (n : ℝ) x *
      (Real.cos (pseudosphereAngle ρ x) / Real.sin (pseudosphereAngle ρ x)))
    (fun n : ℕ ↦ fun x ↦ pseudosphereSymmetryMode ρ (n : ℝ) x / ρ)
    (fun n : ℕ ↦ fun x ↦ pseudosphereSymmetryMode ρ (n : ℝ) x / ρ)
    (fun n ↦ ((contDiff_pseudosphereSymmetryMode ρ (n : ℝ)).contDiffOn.of_le le_top).neg.mul htan2)
    (fun n ↦ ((contDiff_pseudosphereSymmetryMode ρ (n : ℝ)).contDiffOn.of_le le_top).mul hcot2)
    (fun n ↦ ((contDiff_pseudosphereSymmetryMode ρ (n : ℝ)).contDiffOn.of_le le_top).div_const ρ)
    (fun n ↦ ((contDiff_pseudosphereSymmetryMode ρ (n : ℝ)).contDiffOn.of_le le_top).div_const ρ)
    (fun n ↦ example_7_4_pseudosphere_mode_strains hρ (n : ℝ)) hx₀ ?_
  have htan0 : Real.tan (pseudosphereAngle ρ x₀) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero (pseudosphere_cos_sin_pos hρ hx₀).2.ne'
      (pseudosphere_cos_sin_pos hρ hx₀).1.ne'
  have heval : ∀ n : ℕ, pseudosphereSymmetryMode ρ (n : ℝ) x₀ =
      (Real.cosh (n : ℝ) - Real.tanh 1) * Real.exp (Real.cosh (n : ℝ)) := fun n ↦ by
    simp only [pseudosphereSymmetryMode_apply, x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, div_self hρ.ne', zero_mul, add_zero,
      mul_div_cancel_left₀ _ hρ.ne']
  have hmono : StrictMono (fun n : ℕ ↦ pseudosphereSymmetryMode ρ (n : ℝ) x₀) := by
    intro m n hmn
    dsimp only
    rw [heval m, heval n]
    have hcm_lt : Real.cosh (m : ℝ) < Real.cosh (n : ℝ) :=
      strictMonoOn_cosh_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) (Nat.cast_lt.mpr hmn)
    have h1_le : 1 ≤ Real.cosh (m : ℝ) := by
      nlinarith [Real.cosh_sq (m : ℝ), sq_nonneg (Real.sinh (m : ℝ)), Real.cosh_pos (m : ℝ)]
    have ht1 : Real.tanh 1 < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos 1)]
      have hdiff : Real.cosh 1 - Real.sinh 1 = Real.exp (-1) := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      linarith [Real.exp_pos (-1 : ℝ)]
    exact mul_lt_mul'' (by linarith) (Real.exp_lt_exp.mpr hcm_lt)
      (by linarith) (Real.exp_pos _).le
  intro m n hmn
  dsimp only at hmn
  have hneg : -pseudosphereSymmetryMode ρ (m : ℝ) x₀ = -pseudosphereSymmetryMode ρ (n : ℝ) x₀ :=
    mul_right_cancel₀ htan0 hmn
  exact hmono.injective (neg_inj.mp hneg)

end Example74Pseudospherical

end Papers.arxiv_2406_05997
