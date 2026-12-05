module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwassi Anani, Mensah Folly-Gbetoula, "Exact
   solution to a class of problems for the Burgers' equation on bounded intervals",
   arXiv:2409.19240, https://arxiv.org/abs/2409.19240, DOI:
   https://doi.org/10.1016/j.padiff.2024.100977. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_19240/README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.PDE.ViscousBurgers
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2409_19240.Defs
public import Papers.arxiv_2409_19240.Example1Wood
public import Papers.arxiv_2409_19240.Example2ColeLaplace
public import Papers.arxiv_2409_19240.Example2ColeSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2409_19240.HopfColeAndBVP
import Papers.arxiv_2409_19240.OperationalSolution

/-!
# Formalization Notes Disproofs and Sharp Repairs

Formalizes genuine-carrier counterexamples (satisfying all standing hypotheses of the paper)
refuting the four typographical/algebraic discrepancies in Kwassi Anani and Mensah Folly-Gbetoula,
*"Exact solution to a class of problems for the Burgers' equation on bounded intervals"*
(`Anani_Folly_elsarticle-template-num_R1.tex`, `arXiv:2409.19240`), together with references to
the sharp repairs proved in the main development under standard Lean axioms:

1. **Matrix system orientation (`L251–277` and `(eq22)` `L312–339`)**: the manuscript prints
   `vecU = M.mulVec vecRHS` instead of `M.mulVec vecU = vecRHS`. Refuted on Example 1 (`a = 1`,
   `σ = 2`, `u₀ = 1`, `p = 1`) via `erratum1_matrix_orientation_disproof`.
2. **Boundary ratio denominator typo (`(eq24)` `L347`)**: the manuscript prints
   `U_x(l₂, p) / U(l₁, p) = -α₂ / (2 a²)` instead of `U_x(l₂, p) / U(l₂, p) = -α₂ / (2 a²)`.
   Refuted on an explicit strictly positive Robin heat solution (`a = 1`, `l₁ = 0`, `l₂ = 1`,
   `α₁ = 0`, `α₂ = π / 2`, `p = 1`) via `erratum2_eq24_ratio_disproof`.
3. **Spurious factor `3` in Example 1 denominators (`L421–439`)**: the manuscript divides
   `U(0, p)`, `U(1, p)`, `U(x, p)`, and `U_x(x, p)` by an extra `3`. Universally refuted for
   every `a ≠ 0`, `1 < σ`, `u₀ ≠ 0`, `0 < p` via `erratum3_example1_factor_three_disproof`.
4. **Notation and split-kernel sign typos in Example 2 (`L480–489`)**: the manuscript defines
   `η(ξ, p) = -ξ √p / a` instead of `exp(-ξ √p / a)` (`L485`), defines `I(l₁, l₂, η, θ)` with
   `exp(η(ξ, p) θ(ξ))` instead of `η(ξ, p) exp(θ(ξ))` (`L488–489`), and swaps `η(ξ, p)` and
   `η(-ξ, p)` in the split representation of `R(x, p)` (`L481`). Refuted via
   `erratum4_example2_literal_notation_disproof` and `erratum4_example2_split_sign_disproof`.
-/

noncomputable section

public section

namespace Papers.arxiv_2409_19240

open Filter LaplaceTransform MeasureTheory Set
open scoped Real Topology

/-! ### Erratum 1: Matrix system orientation (`L251–277` and `(eq22)` `L312–339`) -/

/-- Disproof of the literal matrix orientation `vecU = M.mulVec vecRHS` printed in `L251–277` and
`(eq22)` (`L312–339`): on the genuine Example 1 solution (`a = 1`, `σ = 2`, `u₀ = 1`, `p = 1`)
satisfying `IsHomRobinHeatIBVP`, `IsDirichletBurgersIBVP`, `IsHeatLaplaceTwoPointBVP`, and
`realLaplaceTransform_woodHeatRescaledPotential`, the printed relation
`boundaryVec = boundaryMatrix.mulVec boundaryRhs` is false, whereas the repaired
orientation `boundaryMatrix.mulVec boundaryVec = boundaryRhs` holds by
`boundaryMatrix_mulVec_woodLaplaceSol`. -/
theorem erratum1_matrix_orientation_disproof :
    let u := woodHeatRescaledPotential 1 2 1
    let φ := woodInitPotential 1 2 1
    let U : ℝ → ℝ := fun x ↦ woodLaplaceSol 1 2 1 x 1
    IsHomRobinHeatIBVP 1 0 1 0 0 (Ioi 0) φ u ∧
    IsDirichletBurgersIBVP 1 0 1 0 0 (Ioi 0) (woodInitData 1 2)
      (TauCeti.PDE.woodBurgersSol 2 (1 ^ 2)) ∧
    IsHeatLaplaceTwoPointBVP 1 1 0 1 0 0 φ U ∧
    (∀ x : ℝ, realLaplaceTransform (u x) 1 = U x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0} ∪ Ioi 0 : Set ℝ), 0 < u x t) ∧
    (boundaryMatrix (1 : ℝ) 0 1 0 1 0 (2 * 1 ^ 2) 0 (2 * 1 ^ 2)).mulVec
        (boundaryVec 0 1 U) =
      boundaryRhs 0 0 (laplaceSourceKernel 1 0 1 0 1 φ 0)
        (laplaceSourceKernel 1 0 1 0 1 φ 1) ∧
    boundaryVec 0 1 U ≠
      (boundaryMatrix (1 : ℝ) 0 1 0 1 0 (2 * 1 ^ 2) 0 (2 * 1 ^ 2)).mulVec
        (boundaryRhs 0 0 (laplaceSourceKernel 1 0 1 0 1 φ 0)
          (laplaceSourceKernel 1 0 1 0 1 φ 1)) := by
  have hheat := isHomRobinHeatIBVP_woodHeatRescaledPotential (a := 1) (σ := 2)
    one_ne_zero (by norm_num) 1
  have hburg := isDirichletBurgersIBVP_woodBurgersSol (a := 1) (σ := 2)
    one_ne_zero (by norm_num) (Subset.rfl : Ioi (0 : ℝ) ⊆ Ioi 0)
  have hbvp := isHeatLaplaceTwoPointBVP_woodLaplaceSol (a := 1) (σ := 2) (p := 1)
    one_ne_zero (by norm_num) one_pos 1
  have hmul := boundaryMatrix_mulVec_woodLaplaceSol (a := 1) (σ := 2) (p := 1)
    one_ne_zero (by norm_num) one_pos 1
  refine ⟨hheat, hburg, hbvp,
    fun x ↦ realLaplaceTransform_woodHeatRescaledPotential one_pos (by norm_num),
    fun x _ t ht ↦ ?_, hmul, fun heq ↦ ?_⟩
  · have ht0 : 0 ≤ t := ht.elim (fun h ↦ h ▸ le_rfl) fun h ↦ h.le
    rw [woodHeatRescaledPotential_apply, TauCeti.PDE.woodHeatPotential_apply]
    have hcos : -1 ≤ Real.cos (Real.pi * x) := Real.neg_one_le_cos _
    have hexp_pos : 0 < Real.exp (-1 ^ 2 * Real.pi ^ 2 * t) := Real.exp_pos _
    have hexp_le : Real.exp (-1 ^ 2 * Real.pi ^ 2 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (sq_nonneg _)) ht0)
    have hlow : -1 ≤ Real.exp (-1 ^ 2 * Real.pi ^ 2 * t) * Real.cos (Real.pi * x) := by
      calc (-1 : ℝ) = -1 * 1 := by ring
        _ ≤ Real.exp (-1 ^ 2 * Real.pi ^ 2 * t) * (-1) := by nlinarith
        _ ≤ Real.exp (-1 ^ 2 * Real.pi ^ 2 * t) * Real.cos (Real.pi * x) := by
            exact mul_le_mul_of_nonneg_left hcos hexp_pos.le
    have hpos : (0 : ℝ) < 2 + Real.exp (-1 ^ 2 * Real.pi ^ 2 * t) * Real.cos (Real.pi * x) := by
      linarith
    positivity
  · have hrow0 := congrFun heq 0
    have h_lhs : boundaryVec 0 1 (fun x ↦ woodLaplaceSol 1 2 1 x 1) 0 =
        (Real.pi ^ 2 * 2 + 3) / (3 * (Real.pi ^ 2 + 1)) := by
      rw [boundaryVec_apply, Matrix.cons_val_zero, woodLaplaceSol_apply]
      simp; ring
    have h_rhs : ((boundaryMatrix (1 : ℝ) 0 1 0 1 0 (2 * 1 ^ 2) 0 (2 * 1 ^ 2)).mulVec
        (boundaryRhs 0 0 (laplaceSourceKernel 1 0 1 0 1 (woodInitPotential 1 2 1) 0)
          (laplaceSourceKernel 1 0 1 0 1 (woodInitPotential 1 2 1) 1))) 0 = 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, boundaryMatrix_apply, boundaryRhs_apply]
    rw [h_lhs, h_rhs] at hrow0
    have hpos : (0 : ℝ) < (Real.pi ^ 2 * 2 + 3) / (3 * (Real.pi ^ 2 + 1)) := by positivity
    linarith

/-! ### Erratum 2: Boundary ratio denominator typo in `(eq24)` (`L347`) -/

private noncomputable def erratum2InitData (x : ℝ) : ℝ :=
  (Real.pi / 2) * Real.tan (Real.pi * x / 4)

private noncomputable def erratum2HeatSol (x t : ℝ) : ℝ :=
  Real.exp (-((Real.pi / 4) ^ 2) * t) * Real.cos (Real.pi * x / 4)

private noncomputable def erratum2LaplaceSol (x : ℝ) : ℝ :=
  Real.cos (Real.pi * x / 4) / (1 + (Real.pi / 4) ^ 2)

private lemma erratum2_cos_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < Real.cos (Real.pi * x / 4) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · nlinarith [Real.pi_pos, hx.1]
  · nlinarith [Real.pi_pos, hx.2]

private lemma erratum2_hasDerivAt_cos (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * y / 4))
      (-(Real.pi / 4) * Real.sin (Real.pi * x / 4)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y / 4) (Real.pi / 4) x :=
    (((hasDerivAt_id x).const_mul Real.pi).div_const 4).congr_deriv (by ring)
  refine ((Real.hasDerivAt_cos (Real.pi * x / 4)).comp x hlin).congr_deriv ?_
  ring

private lemma erratum2_hasDerivAt_sin (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y / 4))
      ((Real.pi / 4) * Real.cos (Real.pi * x / 4)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y / 4) (Real.pi / 4) x :=
    (((hasDerivAt_id x).const_mul Real.pi).div_const 4).congr_deriv (by ring)
  refine ((Real.hasDerivAt_sin (Real.pi * x / 4)).comp x hlin).congr_deriv ?_
  ring

private lemma erratum2_hopfCole_init {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hopfColeInitialPotential 1 0 1 erratum2InitData x = Real.cos (Real.pi * x / 4) := by
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun z : ℝ ↦ -2 * Real.log (Real.cos (Real.pi * z / 4)))
        (erratum2InitData y) y := by
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    have hcos_pos := erratum2_cos_pos ⟨hy.1, hy.2.trans hx.2⟩
    have hd := ((erratum2_hasDerivAt_cos y).log hcos_pos.ne').const_mul (-2)
    refine hd.congr_deriv ?_
    rw [erratum2InitData, Real.tan_eq_sin_div_cos]
    field_simp [hcos_pos.ne']
    ring
  have hcont : ContinuousOn erratum2InitData (Icc 0 x) := by
    refine continuousOn_const.mul ?_
    refine ContinuousOn.congr (f := fun y ↦ Real.sin (Real.pi * y / 4) / Real.cos (Real.pi * y / 4))
      ?_ (fun y _ ↦ Real.tan_eq_sin_div_cos (Real.pi * y / 4))
    exact (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun y hy ↦ (erratum2_cos_pos ⟨hy.1, hy.2.trans hx.2⟩).ne'
  have hint : IntervalIntegrable erratum2InitData volume 0 x :=
    (hcont.mono (by rw [uIcc_of_le hx.1])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [mul_zero, zero_div, Real.cos_zero, Real.log_one, sub_zero] at hftc
  rw [hopfColeInitialPotential_apply, hftc]
  have harg : -(1 / (2 * 1 ^ 2)) * (-2 * Real.log (Real.cos (Real.pi * x / 4))) =
      Real.log (Real.cos (Real.pi * x / 4)) := by ring
  rw [harg, Real.exp_log (erratum2_cos_pos hx), one_mul]

/-- Disproof of the literal `(eq24)` (`L347`) identity `U_x(l₂, p) / U(l₁, p) = -α₂ / (2 a²)`:
for the genuine positive Robin heat solution `u(x, t) = exp(-(π/4)^2 t) cos(π x / 4)` on
`[0, 1] × (0, ∞)` with `a = 1`, `α₁ = 0`, `α₂ = π / 2`, `p = 1`, all standing assumptions hold
(`IsHomRobinHeatIBVP`, `u > 0`, `IsDirichletBurgersIBVP` for `coleHopfTransform`,
`IsHeatLaplaceTwoPointBVP`, `U = realLaplaceTransform u 1`), yet
`deriv U 1 / U 0 ≠ -(π / 2) / (2 * 1^2)` while the repaired ratio `deriv U 1 / U 1` matches
`-α₂ / (2 a²)` (`laplace_robin_ratio_right`). -/
theorem erratum2_eq24_ratio_disproof :
    let w₀ : ℝ → ℝ := fun x ↦ (Real.pi / 2) * Real.tan (Real.pi * x / 4)
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-((Real.pi / 4) ^ 2) * t) * Real.cos (Real.pi * x / 4)
    let φ := hopfColeInitialPotential 1 0 1 w₀
    let U : ℝ → ℝ := fun x ↦ realLaplaceTransform (u x) 1
    IsHomRobinHeatIBVP 1 0 1 0 (Real.pi / 2) (Ioi 0) φ u ∧
    IsDirichletBurgersIBVP 1 0 1 0 (Real.pi / 2) (Ioi 0) w₀
      (TauCeti.PDE.coleHopfTransform (1 ^ 2) u) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0} ∪ Ioi 0 : Set ℝ), 0 < u x t) ∧
    IsHeatLaplaceTwoPointBVP 1 1 0 1 0 (Real.pi / 2) φ U ∧
    deriv U 1 / U 1 = -(Real.pi / 2) / (2 * 1 ^ 2) ∧
    deriv U 1 / U 0 ≠ -(Real.pi / 2) / (2 * 1 ^ 2) := by
  have hc_pos : 0 < 1 + (Real.pi / 4) ^ 2 := by positivity
  have hdx : ∀ x t, HasDerivAt (fun y ↦ erratum2HeatSol y t)
      (Real.exp (-((Real.pi / 4) ^ 2) * t) * (-(Real.pi / 4) * Real.sin (Real.pi * x / 4))) x :=
    fun x t ↦ (erratum2_hasDerivAt_cos x).const_mul _
  have hdxx : ∀ x t, HasDerivAt (deriv (fun y ↦ erratum2HeatSol y t))
      (Real.exp (-((Real.pi / 4) ^ 2) * t) *
        (-((Real.pi / 4) ^ 2) * Real.cos (Real.pi * x / 4))) x := fun x t ↦ by
    have heq : deriv (fun y ↦ erratum2HeatSol y t) = fun y ↦
        (Real.exp (-((Real.pi / 4) ^ 2) * t) * -(Real.pi / 4)) * Real.sin (Real.pi * y / 4) :=
      funext fun y ↦ (hdx y t).deriv.trans (by ring)
    rw [heq]
    exact ((erratum2_hasDerivAt_sin x).const_mul _).congr_deriv (by ring)
  have hdt : ∀ x t, HasDerivAt (fun s ↦ erratum2HeatSol x s)
      (-((Real.pi / 4) ^ 2) * Real.exp (-((Real.pi / 4) ^ 2) * t) *
        Real.cos (Real.pi * x / 4)) t := fun x t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -((Real.pi / 4) ^ 2) * s) (-((Real.pi / 4) ^ 2)) t := by
      simpa using (hasDerivAt_id t).const_mul (-((Real.pi / 4) ^ 2))
    exact ((hlin.exp).mul_const _).congr_deriv (by ring)
  have hheat : IsHomRobinHeatIBVP 1 0 1 0 (Real.pi / 2) (Ioi 0)
      (hopfColeInitialPotential 1 0 1 erratum2InitData) erratum2HeatSol := by
    refine isHomRobinHeatIBVP_iff.mpr (isReactionDiffusionIBVP_iff.mpr
      ⟨one_ne_zero, zero_lt_one, by positivity, by positivity, ?_, ?_, ?_⟩)
    · intro x _ t _
      refine ⟨(hdx x t).differentiableAt, (hdxx x t).differentiableAt,
        (hdt x t).differentiableAt, ?_⟩
      rw [(hdt x t).deriv, (hdxx x t).deriv]
      dsimp [erratum2HeatSol]
      ring
    · intro t _
      have hcont : Continuous (fun y ↦ erratum2HeatSol y t) := by
        dsimp [erratum2HeatSol]; fun_prop
      refine ⟨hcont.continuousOn, (hdx 0 t).differentiableAt, (hdx 1 t).differentiableAt, ?_, ?_⟩
      · rw [(hdx 0 t).deriv]
        simp [erratum2HeatSol]
      · rw [(hdx 1 t).deriv]
        dsimp [erratum2HeatSol]
        rw [mul_one, Real.sin_pi_div_four, Real.cos_pi_div_four]
        ring
    · intro x hx
      rw [erratum2_hopfCole_init hx, erratum2HeatSol]
      simp
  have hw₀_cont : ContinuousOn erratum2InitData (Icc 0 1) := by
    refine continuousOn_const.mul ?_
    refine ContinuousOn.congr (f := fun y ↦ Real.sin (Real.pi * y / 4) / Real.cos (Real.pi * y / 4))
      ?_ (fun y _ ↦ Real.tan_eq_sin_div_cos (Real.pi * y / 4))
    exact (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun y hy ↦ (erratum2_cos_pos hy).ne'
  have hu_pos : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0} ∪ Ioi 0 : Set ℝ), 0 < erratum2HeatSol x t :=
    fun x hx t _ ↦ mul_pos (Real.exp_pos _) (erratum2_cos_pos hx)
  have hburg : IsDirichletBurgersIBVP 1 0 1 0 (Real.pi / 2) (Ioi 0) erratum2InitData
      (TauCeti.PDE.coleHopfTransform (1 ^ 2) erratum2HeatSol) := by
    refine isDirichletBurgersIBVP_coleHopfTransform hheat one_ne_zero hw₀_cont
      (fun x hx t ht ↦ (hu_pos x hx t ht).ne') ?_ ?_ ?_ ?_
    · intro t _
      have heq : deriv (fun y ↦ erratum2HeatSol y t) = fun y ↦
          Real.exp (-((Real.pi / 4) ^ 2) * t) * (-(Real.pi / 4) * Real.sin (Real.pi * y / 4)) :=
        funext fun y ↦ (hdx y t).deriv
      rw [heq]
      exact Continuous.continuousOn (by fun_prop)
    · intro x _ t _
      have heq : deriv (deriv (fun y ↦ erratum2HeatSol y t)) = fun y ↦
          Real.exp (-((Real.pi / 4) ^ 2) * t) *
            (-((Real.pi / 4) ^ 2) * Real.cos (Real.pi * y / 4)) :=
        funext fun y ↦ (hdxx y t).deriv
      rw [heq]
      exact (((erratum2_hasDerivAt_cos x).const_mul (-((Real.pi / 4) ^ 2))).const_mul
        (Real.exp (-((Real.pi / 4) ^ 2) * t))).differentiableAt
    · intro x _ t _
      have heq : (fun s ↦ deriv (fun y ↦ erratum2HeatSol y s) x) = fun s ↦
          Real.exp (-((Real.pi / 4) ^ 2) * s) * (-(Real.pi / 4) * Real.sin (Real.pi * x / 4)) :=
        funext fun s ↦ (hdx x s).deriv
      rw [heq]
      fun_prop
    · intro x _ t _
      have heq1 : (fun s ↦ deriv (fun y ↦ erratum2HeatSol y s) x) = fun s ↦
          Real.exp (-((Real.pi / 4) ^ 2) * s) * (-(Real.pi / 4) * Real.sin (Real.pi * x / 4)) :=
        funext fun s ↦ (hdx x s).deriv
      have heq2 : (fun y ↦ deriv (fun s ↦ erratum2HeatSol y s) t) = fun y ↦
          -((Real.pi / 4) ^ 2) * Real.exp (-((Real.pi / 4) ^ 2) * t) * Real.cos (Real.pi * y / 4) :=
        funext fun y ↦ (hdt y t).deriv
      have h1 : HasDerivAt (fun s ↦ deriv (fun y ↦ erratum2HeatSol y s) x)
          (-((Real.pi / 4) ^ 2) * Real.exp (-((Real.pi / 4) ^ 2) * t) *
            (-(Real.pi / 4) * Real.sin (Real.pi * x / 4))) t := by
        rw [heq1]
        have hlin : HasDerivAt (fun s : ℝ ↦ -((Real.pi / 4) ^ 2) * s) (-((Real.pi / 4) ^ 2)) t := by
          simpa using (hasDerivAt_id t).const_mul (-((Real.pi / 4) ^ 2))
        exact ((hlin.exp).mul_const _).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y ↦ deriv (fun s ↦ erratum2HeatSol y s) t)
          (-((Real.pi / 4) ^ 2) * Real.exp (-((Real.pi / 4) ^ 2) * t) *
            (-(Real.pi / 4) * Real.sin (Real.pi * x / 4))) x := by
        rw [heq2]
        exact ((erratum2_hasDerivAt_cos x).const_mul _).congr_deriv (by ring)
      rw [h1.deriv, h2.deriv]
  have hU_eq : ∀ x : ℝ, realLaplaceTransform (erratum2HeatSol x) 1 = erratum2LaplaceSol x := by
    intro x
    rw [realLaplaceTransform_def]
    have heq : (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t) * erratum2HeatSol x t) = fun t ↦
        Real.cos (Real.pi * x / 4) * Real.exp (-(1 + (Real.pi / 4) ^ 2) * t) := by
      ext t
      dsimp [erratum2HeatSol]
      rw [show Real.exp (-1 * t) * (Real.exp (-((Real.pi / 4) ^ 2) * t) *
          Real.cos (Real.pi * x / 4)) = Real.cos (Real.pi * x / 4) *
          (Real.exp (-1 * t) * Real.exp (-((Real.pi / 4) ^ 2) * t)) by ring, ← Real.exp_add]
      congr 2; ring
    rw [heq, integral_const_mul]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u)) 0 hc_pos
    simp only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] at hcomp
    have hint : (∫ t in Ioi (0 : ℝ), Real.exp (-(1 + (Real.pi / 4) ^ 2) * t)) =
        (1 + (Real.pi / 4) ^ 2)⁻¹ := by
      have hsub : (fun t : ℝ ↦ Real.exp (-(1 + (Real.pi / 4) ^ 2) * t)) =
          fun t : ℝ ↦ Real.exp (-((1 + (Real.pi / 4) ^ 2) * t)) := by
        ext t; congr 1; ring
      rw [hsub, hcomp]
    rw [hint, erratum2LaplaceSol]
    ring
  have hU_fn : (fun x ↦ realLaplaceTransform (erratum2HeatSol x) 1) = erratum2LaplaceSol :=
    funext hU_eq
  have hdU : ∀ x, HasDerivAt erratum2LaplaceSol
      (-(Real.pi / 4) * Real.sin (Real.pi * x / 4) / (1 + (Real.pi / 4) ^ 2)) x := fun x ↦
    ((erratum2_hasDerivAt_cos x).div_const _).congr_deriv (by ring)
  have hdUU : ∀ x, HasDerivAt (deriv erratum2LaplaceSol)
      (-((Real.pi / 4) ^ 2) * Real.cos (Real.pi * x / 4) / (1 + (Real.pi / 4) ^ 2)) x := by
    intro x
    have heq : deriv erratum2LaplaceSol = fun y ↦
        (-(Real.pi / 4) / (1 + (Real.pi / 4) ^ 2)) * Real.sin (Real.pi * y / 4) :=
      funext fun y ↦ (hdU y).deriv.trans (by ring)
    rw [heq]
    exact ((erratum2_hasDerivAt_sin x).const_mul _).congr_deriv (by ring)
  have hbvp : IsHeatLaplaceTwoPointBVP 1 1 0 1 0 (Real.pi / 2)
      (hopfColeInitialPotential 1 0 1 erratum2InitData)
      (fun x ↦ realLaplaceTransform (erratum2HeatSol x) 1) := by
    rw [hU_fn]
    refine isHeatLaplaceTwoPointBVP_iff.mpr (isLaplaceTwoPointBVP_iff.mpr
      ⟨one_ne_zero, zero_lt_one, by positivity, by positivity,
        (Continuous.continuousOn (by unfold erratum2LaplaceSol; fun_prop)),
        (Continuous.continuousOn (by
          rw [show deriv erratum2LaplaceSol = fun y ↦ -(Real.pi / 4) * Real.sin (Real.pi * y / 4) /
              (1 + (Real.pi / 4) ^ 2) from funext fun y ↦ (hdU y).deriv]
          fun_prop)),
        fun x _ ↦ (hdU x).differentiableAt, ?_, ?_, ?_⟩)
    · intro x hx
      refine ⟨(hdUU x).differentiableAt, ?_⟩
      rw [(hdUU x).deriv, zero_add, one_mul, erratum2_hopfCole_init (Ioo_subset_Icc_self hx),
        erratum2LaplaceSol]
      field_simp [hc_pos.ne']
      ring
    · rw [(hdU 0).deriv]
      simp
    · rw [(hdU 1).deriv, erratum2LaplaceSol]
      rw [mul_one, Real.sin_pi_div_four, Real.cos_pi_div_four]
      field_simp [hc_pos.ne']
      ring
  refine ⟨hheat, hburg, hu_pos, hbvp, ?_, ?_⟩
  · have hU1 : erratum2LaplaceSol 1 ≠ 0 :=
      div_ne_zero (erratum2_cos_pos ⟨zero_le_one, le_rfl⟩).ne' hc_pos.ne'
    exact laplace_robin_ratio_right one_ne_zero hbvp (hU_eq 1 ▸ hU1)
  · change deriv (fun x ↦ realLaplaceTransform (erratum2HeatSol x) 1) 1 /
        (fun x ↦ realLaplaceTransform (erratum2HeatSol x) 1) 0 ≠ -(Real.pi / 2) / (2 * 1 ^ 2)
    rw [hU_fn, (hdU 1).deriv]
    dsimp [erratum2LaplaceSol]
    rw [mul_one, mul_zero, zero_div, Real.cos_zero, Real.sin_pi_div_four]
    intro heq
    have heq' : -(Real.pi / 4) * (Real.sqrt 2 / 2) = -(Real.pi / 4) := by
      have hmul := congrArg (fun z ↦ (1 + (Real.pi / 4) ^ 2) * z) heq
      field_simp [hc_pos.ne'] at hmul ⊢
      linarith
    have hsqrt_eq : Real.sqrt 2 = 2 := by
      have hneg : -(Real.pi / 4) ≠ 0 := neg_ne_zero.mpr (div_ne_zero Real.pi_ne_zero (by norm_num))
      have hdiv : Real.sqrt 2 / 2 = 1 := mul_left_cancel₀ hneg (by simpa [mul_one] using heq')
      linarith
    have hsq : (Real.sqrt 2) ^ 2 = 2 ^ 2 := by rw [hsqrt_eq]
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-! ### Erratum 3: Spurious factor `3` in Example 1 denominators (`L421–439`) -/

/-- Literal `U(x, p)` printed in §3.1 (`L432–434`) with the spurious factor `3` in the
denominator. -/
def woodLaplaceSolLit (a σ u₀ x p : ℝ) : ℝ :=
  u₀ * (Real.pi ^ 2 * a ^ 2 * σ + Real.cos (Real.pi * x) * p + p * σ) /
    (3 * (σ + 1) * p * (Real.pi ^ 2 * a ^ 2 + p))

/-- Literal `U_x(x, p)` printed in §3.1 (`L438–439`) with the spurious factor `3` in the
denominator. -/
def woodLaplaceSolDerivLit (a σ u₀ x p : ℝ) : ℝ :=
  -u₀ * Real.sin (Real.pi * x) * Real.pi / (3 * (σ + 1) * (Real.pi ^ 2 * a ^ 2 + p))

/-- Disproof of the literal §3.1 formulas (`L421–439`): for every valid parameter tuple
`a ≠ 0`, `1 < σ`, `u₀ ≠ 0`, `0 < p` (and any `x` for `U`, any `x` with `sin(π x) ≠ 0` for `U_x`),
the printed factor-`3` expressions disagree with `realLaplaceTransform (woodHeatRescaledPotential
a σ u₀ x) p` and its derivative, and `woodLaplaceSolLit` fails `IsHeatLaplaceTwoPointBVP`. -/
theorem erratum3_example1_factor_three_disproof {a σ u₀ p : ℝ}
    (ha : a ≠ 0) (hσ : 1 < σ) (hu₀ : u₀ ≠ 0) (hp : 0 < p) (x : ℝ) :
    woodLaplaceSolLit a σ u₀ x p ≠ realLaplaceTransform (woodHeatRescaledPotential a σ u₀ x) p ∧
    woodLaplaceSolLit a σ u₀ 0 p ≠ woodLaplaceSol a σ u₀ 0 p ∧
    woodLaplaceSolLit a σ u₀ 1 p ≠ woodLaplaceSol a σ u₀ 1 p ∧
    ¬ IsHeatLaplaceTwoPointBVP a p 0 1 0 0 (woodInitPotential a σ u₀)
        (fun y ↦ woodLaplaceSolLit a σ u₀ y p) ∧
    (Real.sin (Real.pi * x) ≠ 0 →
      woodLaplaceSolDerivLit a σ u₀ x p ≠
        realLaplaceTransform
          (fun t ↦ deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y t) x) p) := by
  have hσ_ne : σ ≠ -1 := by linarith
  have hσ1 : 0 < σ + 1 := by linarith
  have hpa : 0 < Real.pi ^ 2 * a ^ 2 + p := by positivity
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hlit_eq : ∀ y : ℝ, woodLaplaceSolLit a σ u₀ y p = woodLaplaceSol a σ u₀ y p / 3 := fun y ↦ by
    rw [woodLaplaceSolLit, woodLaplaceSol_apply]
    field_simp [hσ1.ne', hp.ne', hpa.ne']
  have hnum_ne : ∀ y : ℝ,
      Real.pi ^ 2 * a ^ 2 * σ + Real.cos (Real.pi * y) * p + p * σ ≠ 0 := fun y ↦ by
    have hcos : 0 < σ + Real.cos (Real.pi * y) := by linarith [Real.neg_one_le_cos (Real.pi * y)]
    have h1 : 0 < Real.pi ^ 2 * a ^ 2 * σ := by positivity
    nlinarith
  have hU_ne : ∀ y : ℝ, woodLaplaceSol a σ u₀ y p ≠ 0 := fun y ↦ by
    rw [woodLaplaceSol_apply]
    exact div_ne_zero (mul_ne_zero hu₀ (hnum_ne y)) (by positivity)
  have hneq : ∀ y : ℝ, woodLaplaceSolLit a σ u₀ y p ≠ woodLaplaceSol a σ u₀ y p := fun y h ↦ by
    rw [hlit_eq y] at h
    have hzero : woodLaplaceSol a σ u₀ y p = 0 := by linarith
    exact hU_ne y hzero
  refine ⟨?_, hneq 0, hneq 1, ?_, ?_⟩
  · rw [realLaplaceTransform_woodHeatRescaledPotential hp hσ_ne]
    exact hneq x
  · intro hbvp
    have hW := isHeatLaplaceTwoPointBVP_woodLaplaceSol ha hσ_ne hp u₀
    rw [isHeatLaplaceTwoPointBVP_iff, isLaplaceTwoPointBVP_iff] at hbvp hW
    have heq_fn : (fun y ↦ woodLaplaceSolLit a σ u₀ y p) =
        fun y ↦ (1 / 3 : ℝ) * woodLaplaceSol a σ u₀ y p := funext fun y ↦ by rw [hlit_eq y]; ring
    have hd1 : ∀ y, deriv (fun z ↦ woodLaplaceSolLit a σ u₀ z p) y =
        (1 / 3 : ℝ) * deriv (fun z ↦ woodLaplaceSol a σ u₀ z p) y := fun y ↦ by
      rw [heq_fn]
      exact ((hasDerivAt_woodLaplaceSol hp.ne' (x := y)).const_mul (1 / 3 : ℝ)).deriv.trans
        (by rw [deriv_woodLaplaceSol hp.ne'])
    have hode_lit := (hbvp.2.2.2.2.2.2.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩).2
    have hode_W := (hW.2.2.2.2.2.2.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩).2
    have hd2 : deriv (deriv (fun z ↦ woodLaplaceSolLit a σ u₀ z p)) (1 / 2) =
        (1 / 3 : ℝ) * deriv (deriv (fun z ↦ woodLaplaceSol a σ u₀ z p)) (1 / 2) := by
      have hfn : deriv (fun z ↦ woodLaplaceSolLit a σ u₀ z p) =
          fun z ↦ (1 / 3 : ℝ) * deriv (fun w ↦ woodLaplaceSol a σ u₀ w p) z := funext hd1
      rw [hfn]
      exact (((hW.2.2.2.2.2.2.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩).1.hasDerivAt).const_mul
        (1 / 3 : ℝ)).deriv
    rw [hd2, hlit_eq (1 / 2)] at hode_lit
    simp only [zero_add] at hode_lit hode_W
    have hφ : woodInitPotential a σ u₀ (1 / 2) = 0 := by linarith
    rw [woodInitPotential_apply, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, add_zero] at hφ
    have hφ_ne : u₀ * σ / (1 + σ) ≠ 0 := div_ne_zero (mul_ne_zero hu₀ (by positivity)) (by linarith)
    exact hφ_ne hφ
  · intro hsin h
    rw [realLaplaceTransform_deriv_woodHeatRescaledPotential hp hσ_ne,
      woodLaplaceSolDerivLit, woodLaplaceSolDeriv_apply] at h
    have hdx_ne : -u₀ * Real.sin (Real.pi * x) * Real.pi /
        ((σ + 1) * (Real.pi ^ 2 * a ^ 2 + p)) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu₀) hsin) Real.pi_ne_zero)
        (by positivity)
    have hmul : -u₀ * Real.sin (Real.pi * x) * Real.pi /
          (3 * (σ + 1) * (Real.pi ^ 2 * a ^ 2 + p)) =
        (-u₀ * Real.sin (Real.pi * x) * Real.pi /
          ((σ + 1) * (Real.pi ^ 2 * a ^ 2 + p))) / 3 := by
      field_simp [hσ1.ne', hpa.ne']
    rw [hmul] at h
    have hz : -u₀ * Real.sin (Real.pi * x) * Real.pi /
        ((σ + 1) * (Real.pi ^ 2 * a ^ 2 + p)) = 0 := by
      linarith
    exact hdx_ne hz

/-! ### Erratum 4: Notation and split-kernel sign typos in Example 2 (`L480–489`) -/

/-- Literal `η_lit(ξ, p) = -ξ √p / a` printed in §3.2 (`L485`), missing `Real.exp`. -/
def coleEtaLit (a p ξ : ℝ) : ℝ :=
  -ξ * Real.sqrt p / a

/-- Literal `I_lit(l₁, l₂, η, θ) = ∫_{l₁}^{l₂} exp(η(ξ) θ(ξ)) dξ` printed in §3.2
(`L488–489`), applying `Real.exp` to the product `η * θ` instead of `η * exp θ`. -/
def coleIntegralOpLit (l₁ l₂ : ℝ) (η θ : ℝ → ℝ) : ℝ :=
  ∫ ξ in l₁..l₂, Real.exp (η ξ * θ ξ)

/-- Disproof of the literal `L480` representation using `coleEtaLit` (`L485`) and
`coleIntegralOpLit` (`L488–489`): at `a = 1`, `p = 1`, `u₀ = 1`, `x = 0`, the literal formula
is strictly larger than `laplaceSourceKernel 1 0 1 0 1 (coleInitPotential 1 1) 0` (the true
value is `< 1/2`, whereas the literal expression is `≥ 1/2`). -/
theorem erratum4_example2_literal_notation_disproof :
    laplaceSourceKernel 1 0 1 0 1 (coleInitPotential 1 1) 0 ≠
      (1 / (2 * 1 * Real.sqrt 1)) *
        coleIntegralOpLit 0 1 (fun ξ ↦ coleEtaLit 1 1 |ξ - 0|) (coleTheta 1) := by
  have hL_lt : laplaceSourceKernel 1 0 1 0 1 (coleInitPotential 1 1) 0 < 1 / 2 := by
    have hrew : laplaceSourceKernel 1 0 1 0 1 (coleInitPotential 1 1) 0 =
        (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..1,
          Real.exp (coleTheta 1 ξ) * Real.exp (-|ξ - 0|) := by
      rw [laplaceSourceKernel_apply, zero_add, Real.sqrt_one, mul_one,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [coleInitPotential_apply, one_mul, mul_one, div_one]
      ring
    rw [hrew]
    have hdiff_cont : Continuous (fun ξ : ℝ ↦
        (1 : ℝ) - Real.exp (coleTheta 1 ξ) * Real.exp (-|ξ - 0|)) := by
      simp_rw [coleTheta_apply]; fun_prop
    have hdiff_pos : 0 < ∫ ξ in (0 : ℝ)..1,
        ((1 : ℝ) - Real.exp (coleTheta 1 ξ) * Real.exp (-|ξ - 0|)) := by
      refine intervalIntegral.integral_pos zero_lt_one hdiff_cont.continuousOn ?_ ?_
      · intro ξ _
        have hθ : coleTheta 1 ξ ≤ 0 := by
          rw [coleTheta_apply]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.cos_le_one (Real.pi * ξ)])
            (by positivity)
        have h1 : Real.exp (coleTheta 1 ξ) ≤ 1 := Real.exp_le_one_iff.mpr hθ
        have h2 : Real.exp (-|ξ - 0|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
        have hmul := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        linarith
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        have hθ : coleTheta 1 (1 / 2) ≤ 0 := by
          rw [coleTheta_apply]
          exact div_nonpos_of_nonpos_of_nonneg
            (by linarith [Real.cos_le_one (Real.pi * (1 / 2))]) (by positivity)
        have h1 : Real.exp (coleTheta 1 (1 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr hθ
        have h2 : Real.exp (-|(1 / 2 : ℝ) - 0|) < 1 := by
          rw [sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact Real.exp_lt_one_iff.mpr (by norm_num)
        have hmul : Real.exp (coleTheta 1 (1 / 2)) * Real.exp (-|(1 / 2 : ℝ) - 0|) ≤
            1 * Real.exp (-|(1 / 2 : ℝ) - 0|) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        linarith
    have hint_diff : ∫ ξ in (0 : ℝ)..1,
        ((1 : ℝ) - Real.exp (coleTheta 1 ξ) * Real.exp (-|ξ - 0|)) =
        (∫ _ in (0 : ℝ)..1, (1 : ℝ)) -
          ∫ ξ in (0 : ℝ)..1, Real.exp (coleTheta 1 ξ) * Real.exp (-|ξ - 0|) :=
      intervalIntegral.integral_sub (Continuous.intervalIntegrable continuous_const 0 1)
        (Continuous.intervalIntegrable (by simp_rw [coleTheta_apply]; fun_prop) 0 1)
    rw [hint_diff, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hdiff_pos
    linarith
  have hR_ge : 1 / 2 ≤ (1 / (2 * 1 * Real.sqrt 1)) *
      coleIntegralOpLit 0 1 (fun ξ ↦ coleEtaLit 1 1 |ξ - 0|) (coleTheta 1) := by
    rw [coleIntegralOpLit, Real.sqrt_one, mul_one, mul_one, ← intervalIntegral.integral_const_mul]
    have hle : ∫ ξ in (0 : ℝ)..1, (1 / 2 : ℝ) ≤
        ∫ ξ in (0 : ℝ)..1, (1 / 2 : ℝ) * Real.exp (coleEtaLit 1 1 |ξ - 0| * coleTheta 1 ξ) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable continuous_const 0 1) ?_ fun ξ _ ↦ ?_
      · exact Continuous.intervalIntegrable (by
          simp_rw [coleEtaLit, coleTheta_apply]; fun_prop) 0 1
      · have hη : coleEtaLit 1 1 |ξ - 0| ≤ 0 := by
          rw [coleEtaLit, Real.sqrt_one, mul_one, div_one]
          exact neg_nonpos.mpr (abs_nonneg _)
        have hθ : coleTheta 1 ξ ≤ 0 := by
          rw [coleTheta_apply]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.cos_le_one (Real.pi * ξ)])
            (by positivity)
        have hexp : 1 ≤ Real.exp (coleEtaLit 1 1 |ξ - 0| * coleTheta 1 ξ) :=
          Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos hη hθ)
        linarith
    simpa using hle
  linarith

/-- Disproof of the literal split-integral signs printed in `L481`: even after correcting
`coleEta` and `coleIntegralOp`, replacing `(fun ξ ↦ coleEta a p (-ξ))` on `[0, x]` with
`coleEta a p` and `coleEta a p` on `[x, 1]` with `(fun ξ ↦ coleEta a p (-ξ))` fails at
`a = 1`, `p = 1`, `u₀ = 1`, `x = 1` (`laplaceSourceKernel` is strictly greater than the
mis-signed split expression), whereas the repaired split holds by
`laplaceSourceKernel_coleInitPotential`. -/
theorem erratum4_example2_split_sign_disproof :
    laplaceSourceKernel 1 0 1 0 1 (coleInitPotential 1 1) 1 ≠
      (1 / (2 * 1 * Real.sqrt 1)) *
        (coleEta 1 1 1 * coleIntegralOp 0 1 (coleEta 1 1) (coleTheta 1) +
         coleEta 1 1 (-1) * coleIntegralOp 1 1 (fun ξ ↦ coleEta 1 1 (-ξ)) (coleTheta 1)) := by
  have hrep := (laplaceSourceKernel_coleInitPotential (a := 1) (p := 1) one_ne_zero one_pos 1
    ⟨zero_le_one, le_rfl⟩).2
  rw [hrep]
  simp only [Real.sqrt_one, mul_one, coleIntegralOp_apply, intervalIntegral.integral_same,
    mul_zero, add_zero]
  intro heq
  have hpos_η : 0 < coleEta 1 1 1 := by rw [coleEta_apply]; exact Real.exp_pos _
  have hint_eq : ∫ ξ in (0 : ℝ)..1, coleEta 1 1 (-ξ) * Real.exp (coleTheta 1 ξ) =
      ∫ ξ in (0 : ℝ)..1, coleEta 1 1 ξ * Real.exp (coleTheta 1 ξ) := by
    have hmul : (2 : ℝ) * (1 / 2 * (coleEta 1 1 1 *
          ∫ ξ in (0 : ℝ)..1, coleEta 1 1 (-ξ) * Real.exp (coleTheta 1 ξ))) =
        (2 : ℝ) * (1 / 2 * (coleEta 1 1 1 *
          ∫ ξ in (0 : ℝ)..1, coleEta 1 1 ξ * Real.exp (coleTheta 1 ξ))) :=
      congrArg (fun z ↦ 2 * z) heq
    have h2 : coleEta 1 1 1 * ∫ ξ in (0 : ℝ)..1, coleEta 1 1 (-ξ) * Real.exp (coleTheta 1 ξ) =
        coleEta 1 1 1 * ∫ ξ in (0 : ℝ)..1, coleEta 1 1 ξ * Real.exp (coleTheta 1 ξ) := by
      linarith
    exact mul_left_cancel₀ hpos_η.ne' h2
  have hc1 : Continuous (fun ξ : ℝ ↦ coleEta 1 1 ξ * Real.exp (coleTheta 1 ξ)) := by
    simp_rw [coleEta_apply, coleTheta_apply]; fun_prop
  have hc2 : Continuous (fun ξ : ℝ ↦ coleEta 1 1 (-ξ) * Real.exp (coleTheta 1 ξ)) := by
    simp_rw [coleEta_apply, coleTheta_apply]; fun_prop
  have hpos_diff : 0 < ∫ ξ in (0 : ℝ)..1,
      (coleEta 1 1 (-ξ) * Real.exp (coleTheta 1 ξ) -
        coleEta 1 1 ξ * Real.exp (coleTheta 1 ξ)) := by
    refine intervalIntegral.integral_pos zero_lt_one (hc2.sub hc1).continuousOn ?_ ?_
    · intro ξ hξ
      rw [coleEta_apply, coleEta_apply, Real.sqrt_one, mul_one, div_one]
      have hexp : Real.exp (-ξ) ≤ Real.exp (- -ξ) := Real.exp_le_exp.mpr (by linarith [hξ.1])
      have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (coleTheta 1 ξ)).le
      simp only [mul_one, div_one]
      linarith
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [coleEta_apply, coleEta_apply, Real.sqrt_one, mul_one, div_one]
      have hexp : Real.exp (-(1 / 2 : ℝ)) < Real.exp (- -(1 / 2 : ℝ)) :=
        Real.exp_lt_exp.mpr (by norm_num)
      have hmul := mul_lt_mul_of_pos_right hexp (Real.exp_pos (coleTheta 1 (1 / 2)))
      simp only [mul_one, div_one]
      linarith
  rw [intervalIntegral.integral_sub (hc2.intervalIntegrable 0 1) (hc1.intervalIntegrable 0 1),
    hint_eq, sub_self] at hpos_diff
  exact lt_irrefl 0 hpos_diff

end Papers.arxiv_2409_19240
