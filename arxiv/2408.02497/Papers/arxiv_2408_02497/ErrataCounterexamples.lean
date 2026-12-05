module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan-Esteban Suarez Cardona, Shashank
   Reddy, Michael Hecht, "Hybrid Surrogate Models: Circumventing Gibbs Phenomenon for Partial
   Differential Equations with Finite Shock-Type Discontinuities", arXiv:2408.02497 (v1),
   https://arxiv.org/abs/2408.02497. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02497/README.md.
-/

public import Papers.arxiv_2408_02497.ReconstructionLoss
public import Papers.arxiv_2408_02497.TransportPDE
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Hybrid Surrogate Models: Genuine-Carrier Counterexamples to Printed Formulas

This module provides self-contained, genuine-carrier counterexamples on canonical
`Mathlib`, `TauCeti`, and Hybrid Surrogate Model carriers verifying each mathematical
formula discrepancy documented in `README.md#formalization-notes` under all standing
and local hypotheses of `arXiv:2408.02497v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_02497.chebyshev_printed_formula_counterexample`: refutes the printed
  trigonometric expression $\arccos(k \cos(\pi x))$ for $T_k(x)$ at $k = 1$ and
  $x = 1/2 \in [-1, 1]$, where the inner argument $k \cos(\pi x) = 0$ lies strictly in
  $(-1, 1)$.
* `Papers.arxiv_2408_02497.errataLinearShock`, `contDiff_errataLinearShock`,
  `isShockSurface_errataLinearShock`, `strictMono_errataLinearShock`, `errataTimeTestFun`,
  `lemma1_part1_unrepaired_sign_counterexample`: strictly increasing $C^\infty$-invertible
  interior shock $s(x) = 1/2 + x/4$ on $T = 1 > 0$ and compactly supported bump test
  function $\varphi \in \mathcal{D}((0, 1))$ refuting the positive-sign Dirac identity
  $F'[\varphi] = \varphi(s(x))$.
* `Papers.arxiv_2408_02497.errataSpaceTimeTestFun`,
  `lemma1_part2_unrepaired_sign_counterexample`: compactly supported space-time bump test
  function $\Phi \in \mathcal{D}((-1, 1) \times (0, 1))$ refuting the unsigned chain-rule
  relation $\partial_x H_s = (\partial_x s)\,\partial_t H_s$ on `errataLinearShock`.
* `Papers.arxiv_2408_02497.errataInteriorShockHSM`,
  `lemma2_unrepaired_sign_counterexample`, `errataBoundaryShockHSM`,
  `lemma2_boundary_shock_counterexample`: genuine `HSMCoefficients` instances refuting the
  $(1 + v\,\partial_x s)$ sign on an interior traveling shock and the unrestricted
  $(-1, 1)$ shock integral on a boundary shock $s \equiv 0 \in C^1([-1, 1]; [0, 1])$.
* `Papers.arxiv_2408_02497.errataPurePolyHSM`,
  `def2_missing_lagrange_factor_counterexample`: pure-polynomial `HSMCoefficients` instance
  ($h = 0$, $Q_\xi(x, t) = x t$) showing that omitting the test-basis factor
  $L_\alpha(p_\gamma)$ collapses the smooth Gauss–Legendre sum to $0$ while the true
  discretized and polynomial-tested PDE losses are strictly positive.

## Source correspondence

* `Main.tex`, line 216 (Chebyshev first-kind formula).
* `Main.tex`, line 281 (`\label{L1}`, Lemma 1(i)) and
  line 286 (`\label{L2}`, Lemma 1(ii)).
* `Main.tex`, lines 364–365 (`\label{thm:dist}`, Lemma 2).
* `Main.tex`, lines 402–403 (`\label{def2}`, Definition 2).
-/

public section

namespace Papers.arxiv_2408_02497

open MeasureTheory Set
open scoped Distributions Topology Matrix

private lemma setIntegral_Ioo_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ _ in Set.Ioo a b, c) = (b - a) * c := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const, smul_eq_mul]

/-! ### 1. Trigonometric expression for Chebyshev polynomials of the first kind -/

/-- At degree $1$ and $x = 1/2 \in [-1, 1]$, the inner argument $1 \cdot \cos(\pi / 2) = 0$
lies strictly in $(-1, 1)$, yet $\arccos(1 \cdot \cos(\pi \cdot (1/2))) = \pi / 2$ differs
from $T_1(1/2) = 1/2$. -/
theorem chebyshev_printed_formula_counterexample :
    (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
      (1 : ℝ) * Real.cos (Real.pi * (1 / 2 : ℝ)) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (Polynomial.Chebyshev.T ℝ 1).eval (1 / 2 : ℝ) = 1 / 2 ∧
      Real.arccos ((1 : ℝ) * Real.cos (Real.pi * (1 / 2 : ℝ))) = Real.pi / 2 ∧
      Real.arccos ((1 : ℝ) * Real.cos (Real.pi * (1 / 2 : ℝ))) ≠
        (Polynomial.Chebyshev.T ℝ 1).eval (1 / 2 : ℝ) := by
  have harg : (1 : ℝ) * Real.cos (Real.pi * (1 / 2 : ℝ)) = 0 := by
    rw [one_mul, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have heval : (Polynomial.Chebyshev.T ℝ 1).eval (1 / 2 : ℝ) = 1 / 2 := by
    simp
  have harccos : Real.arccos ((1 : ℝ) * Real.cos (Real.pi * (1 / 2 : ℝ))) = Real.pi / 2 := by
    rw [harg, Real.arccos_zero]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, heval, harccos, ?_⟩
  · rw [harg]
    exact ⟨by norm_num, by norm_num⟩
  · rw [harccos, heval]
    linarith [Real.two_le_pi]

/-! ### 2. Temporal distributional derivative sign for a hypergraph Heaviside function -/

/-- Strictly increasing $C^\infty$ affine interior shock $s(x) = 1/2 + x/4$ on $\mathbb{R}^1$,
mapping $[-1, 1]$ into $[1/4, 3/4] \subseteq (0, 1)$. -/
noncomputable def errataLinearShock (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 / 2 + (1 / 4 : ℝ) * x 0

theorem errataLinearShock_def :
    errataLinearShock = fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 / 2 + (1 / 4 : ℝ) * x 0 := by
  rfl

@[simp]
theorem errataLinearShock_apply (x : EuclideanSpace ℝ (Fin 1)) :
    errataLinearShock x = 1 / 2 + (1 / 4 : ℝ) * x 0 := by
  rfl

/-- Global $C^\infty$ smoothness of `errataLinearShock`. -/
theorem contDiff_errataLinearShock : ContDiff ℝ (⊤ : ℕ∞) errataLinearShock := by
  rw [errataLinearShock_def]
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  exact contDiff_const.add (contDiff_const.mul hproj)

/-- 1D shock profile $x \mapsto 1/2 + x/4$ of `errataLinearShock`. -/
theorem shock1DProfile_errataLinearShock (x : ℝ) :
    shock1DProfile errataLinearShock x = 1 / 2 + (1 / 4 : ℝ) * x := by
  rw [shock1DProfile_apply, errataLinearShock_apply, point1D_apply_zero]

@[simp]
theorem shock1DDeriv_errataLinearShock (x : ℝ) :
    shock1DDeriv errataLinearShock x = 1 / 4 := by
  rw [shock1DDeriv_apply,
    show shock1DProfile errataLinearShock = fun y : ℝ ↦ 1 / 2 + (1 / 4 : ℝ) * y from
      funext shock1DProfile_errataLinearShock]
  have hd : HasDerivAt (fun y : ℝ ↦ 1 / 2 + (1 / 4 : ℝ) * y) (1 / 4) x := by
    simpa using (hasDerivAt_id x).const_mul (1 / 4 : ℝ) |>.const_add (1 / 2 : ℝ)
  exact hd.deriv

/-- `errataLinearShock` satisfies the full standing $C^1([-1, 1]; [0, 1])$ shock-surface
hypothesis on $T = 1 > 0$. -/
theorem isShockSurface_errataLinearShock : IsShockSurface 1 1 errataLinearShock := by
  rw [isShockSurface_iff]
  refine ⟨(contDiff_errataLinearShock.of_le (by simp)).contDiffOn, fun x hx ↦ ?_⟩
  have hx0 : x 0 ∈ Set.Icc (-1 : ℝ) 1 := mem_closedCube_iff.mp hx 0
  rw [errataLinearShock_apply]
  exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩

/-- The 1D shock profile $x \mapsto 1/2 + x/4$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_errataLinearShock : StrictMono (shock1DProfile errataLinearShock) := by
  intro x y hxy
  rw [shock1DProfile_errataLinearShock, shock1DProfile_errataLinearShock]
  linarith

private noncomputable def errataTimeBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private lemma tsupport_errataTimeBump_subset :
    tsupport (errataTimeBump : ℝ → ℝ) ⊆ timeOpen 1 := by
  rw [errataTimeBump.tsupport_eq]
  intro t ht
  rw [Metric.mem_closedBall, Real.dist_eq] at ht
  have ht_abs := abs_le.mp ht
  have hrOut : errataTimeBump.rOut = 1 / 4 := rfl
  rw [hrOut] at ht_abs
  rw [SetLike.mem_coe, mem_timeOpen_iff]
  exact ⟨by linarith [ht_abs.1], by linarith [ht_abs.2]⟩

/-- Compactly supported $C^\infty$ bump test function in $\mathcal{D}((0, 1))$ centered at
$t = 1/2$ with support in $[1/4, 3/4] \subseteq (0, 1)$. -/
noncomputable def errataTimeTestFun : 𝓓(timeOpen 1, ℝ) :=
  TestFunction.mk errataTimeBump errataTimeBump.contDiff
    errataTimeBump.hasCompactSupport tsupport_errataTimeBump_subset

/-- On $T = 1 > 0$, at $x = 0 \in (-1, 1)$ with `errataLinearShock` and bump test function
`errataTimeTestFun`, $\varphi(1/2) > 0$, yet the temporal distributional derivative of
$H_s(0, \cdot)$ disagrees with $+\varphi(s(0))$ and hence does not equal $+\delta_{s(0)}$. -/
theorem lemma1_part1_unrepaired_sign_counterexample :
    IsShockSurface 1 1 errataLinearShock ∧
      StrictMono (shock1DProfile errataLinearShock) ∧
      (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      0 < errataTimeTestFun (1 / 2) ∧
      Distribution.lineDerivCLM (1 : ℝ)
          (heavisideTimeDist 1 errataLinearShock 0) errataTimeTestFun ≠
        errataTimeTestFun (shock1DProfile errataLinearShock 0) ∧
      (Distribution.lineDerivCLM (1 : ℝ) (heavisideTimeDist 1 errataLinearShock 0) :
          𝓓'(timeOpen 1, ℝ)) ≠
        Distribution.delta (shock1DProfile errataLinearShock 0) := by
  have hx0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hval : errataTimeTestFun (1 / 2) = 1 := by
    change errataTimeBump (1 / 2) = 1
    apply errataTimeBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_self]
    exact errataTimeBump.rIn_pos.le
  have hs0 : shock1DProfile errataLinearShock 0 = 1 / 2 := by
    simp
  have hderiv :
      Distribution.lineDerivCLM (1 : ℝ)
          (heavisideTimeDist 1 errataLinearShock 0) errataTimeTestFun = -1 := by
    rw [lineDeriv_heavisideTimeDist_apply zero_lt_one isShockSurface_errataLinearShock hx0,
      hs0, hval]
  have hne_val :
      Distribution.lineDerivCLM (1 : ℝ)
          (heavisideTimeDist 1 errataLinearShock 0) errataTimeTestFun ≠
        errataTimeTestFun (shock1DProfile errataLinearShock 0) := by
    rw [hderiv, hs0, hval]
    norm_num
  refine ⟨isShockSurface_errataLinearShock, strictMono_errataLinearShock, hx0, ?_, hne_val, ?_⟩
  · linarith [hval]
  · intro heq
    have happ := DFunLike.congr_fun heq errataTimeTestFun
    rw [Distribution.delta_apply] at happ
    exact hne_val happ

/-! ### 3. Space-time chain-rule sign for a hypergraph Heaviside distribution -/

private noncomputable def errataSpaceTimeBump : ContDiffBump (spaceTime1D 0 (1 / 2)) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private lemma tsupport_errataSpaceTimeBump_subset :
    tsupport (errataSpaceTimeBump : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ spaceTimeBox 1 1 := by
  rw [errataSpaceTimeBump.tsupport_eq]
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hrOut : errataSpaceTimeBump.rOut = 1 / 4 := rfl
  rw [hrOut] at hz
  have hz0 : |z 0 - (spaceTime1D 0 (1 / 2)) 0| ≤ 1 / 4 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (z - spaceTime1D 0 (1 / 2)) 0).trans hz
  have hz1 : |z 1 - (spaceTime1D 0 (1 / 2)) 1| ≤ 1 / 4 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (z - spaceTime1D 0 (1 / 2)) 1).trans hz
  rw [spaceTime1D_zero, sub_zero] at hz0
  rw [spaceTime1D_one] at hz1
  have hx_bds := abs_le.mp hz0
  have ht_bds := abs_le.mp hz1
  rw [SetLike.mem_coe, mem_spaceTimeBox_iff, mem_openCube_iff, timeProj_apply]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    rw [spaceProj_apply]
    change z 0 ∈ Set.Ioo (-1 : ℝ) 1
    exact ⟨by linarith [hx_bds.1], by linarith [hx_bds.2]⟩
  · change z 1 ∈ Set.Ioo 0 1
    exact ⟨by linarith [ht_bds.1], by linarith [ht_bds.2]⟩

/-- Compactly supported $C^\infty$ space-time bump test function in
$\mathcal{D}((-1, 1) \times (0, 1))$ centered at $(0, 1/2)$ on the shock curve. -/
noncomputable def errataSpaceTimeTestFun : 𝓓(spaceTimeBox 1 1, ℝ) :=
  TestFunction.mk errataSpaceTimeBump errataSpaceTimeBump.contDiff
    errataSpaceTimeBump.hasCompactSupport tsupport_errataSpaceTimeBump_subset

private lemma integral_errataSpaceTimeTestFun_shock_pos :
    0 < ∫ x in Set.Ioo (-1 : ℝ) 1,
      errataSpaceTimeTestFun (spaceTime1D x (shock1DProfile errataLinearShock x)) := by
  let g : ℝ → ℝ := fun x ↦
    errataSpaceTimeTestFun (spaceTime1D x (shock1DProfile errataLinearShock x))
  have hg_cont : Continuous g := by
    have h1 : Continuous point1D := by
      have heq : point1D = fun x : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x) := by
        ext x i
        fin_cases i
        simp [point1D_apply_zero]
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_id)
    have h2 : Continuous (shock1DProfile errataLinearShock) := by
      rw [funext shock1DProfile_errataLinearShock]
      exact continuous_const.add (continuous_const.mul continuous_id)
    have hpt : Continuous (fun x : ℝ ↦ spaceTime1D x (shock1DProfile errataLinearShock x)) := by
      have hcomp : Continuous (fun x : ℝ ↦
          spaceTimePoint (point1D x) (shock1DProfile errataLinearShock x)) :=
        continuous_spaceTimePoint.comp (h1.prodMk h2)
      have hfn :
          (fun x : ℝ ↦ spaceTime1D x (shock1DProfile errataLinearShock x)) =
            fun x : ℝ ↦ spaceTimePoint (point1D x) (shock1DProfile errataLinearShock x) :=
        funext fun x ↦ spaceTime1D_def x _
      rwa [hfn]
    exact errataSpaceTimeTestFun.continuous.comp hpt
  have hg_int : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume :=
    (hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun _ ↦ errataSpaceTimeBump.nonneg
  have hg_one : ∀ x ∈ Set.Ioo (-1 / 16 : ℝ) (1 / 16), g x = 1 := by
    intro x hx
    change errataSpaceTimeBump (spaceTime1D x (shock1DProfile errataLinearShock x)) = 1
    apply errataSpaceTimeBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdecomp :
        spaceTime1D x (shock1DProfile errataLinearShock x) - spaceTime1D 0 (1 / 2) =
          x • eSpace1D + ((1 / 4 : ℝ) * x) • eTime1D := by
      ext j
      fin_cases j <;>
        simp [eSpace1D_def, eTime1D_def, spaceTime1D_zero, spaceTime1D_one]
    have heS : ‖eSpace1D‖ = 1 := by
      rw [eSpace1D_def, PiLp.norm_single, norm_one]
    have heT : ‖eTime1D‖ = 1 := by
      rw [eTime1D_def, PiLp.norm_single, norm_one]
    have hx_abs : |x| ≤ 1 / 16 := abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
    have hrIn : errataSpaceTimeBump.rIn = 1 / 8 := rfl
    rw [hdecomp, hrIn]
    calc
      ‖x • eSpace1D + ((1 / 4 : ℝ) * x) • eTime1D‖ ≤
          ‖x • eSpace1D‖ + ‖((1 / 4 : ℝ) * x) • eTime1D‖ := norm_add_le _ _
      _ = |x| + (1 / 4 : ℝ) * |x| := by
        rw [norm_smul, norm_smul, heS, heT, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), mul_one, mul_one]
      _ ≤ 1 / 8 := by linarith
  have hsub : Set.Ioo (-1 / 16 : ℝ) (1 / 16) ≤ᵐ[volume] Set.Ioo (-1 : ℝ) 1 :=
    Filter.Eventually.of_forall fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmono := MeasureTheory.setIntegral_mono_set hg_int
    (Filter.Eventually.of_forall hg_nonneg) hsub
  have hsmall : (∫ x in Set.Ioo (-1 / 16 : ℝ) (1 / 16), g x) = 1 / 8 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hg_one,
      setIntegral_Ioo_const (by norm_num) 1]
    norm_num
  linarith

/-- On $T = 1 > 0$, `errataLinearShock` is a strictly increasing $C^\infty$-invertible shock
surface on $[-1, 1]$ into $[0, 1]$, yet against `errataSpaceTimeTestFun` the spatial
distributional derivative $\partial_x H_s$ disagrees with $(\partial_x s)\,\partial_t H_s$
both pointwise on `errataSpaceTimeTestFun` and in $\mathcal{D}'((-1, 1) \times (0, 1))$. -/
theorem lemma1_part2_unrepaired_sign_counterexample :
    IsShockSurface 1 1 errataLinearShock ∧
      StrictMono (shock1DProfile errataLinearShock) ∧
      (∃ sInv : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) sInv ∧
        Function.LeftInverse sInv (shock1DProfile errataLinearShock) ∧
        Function.RightInverse sInv (shock1DProfile errataLinearShock)) ∧
      0 < (∫ x in Set.Ioo (-1 : ℝ) 1,
        errataSpaceTimeTestFun (spaceTime1D x (shock1DProfile errataLinearShock x))) ∧
      Distribution.lineDerivCLM eSpace1D
          (heavisideDist 1 1 errataLinearShock) errataSpaceTimeTestFun ≠
        (Distribution.smulLeftCLM (contDiff_shockSpaceTimeDeriv contDiff_errataLinearShock)
          (Distribution.lineDerivCLM eTime1D
            (heavisideDist 1 1 errataLinearShock))) errataSpaceTimeTestFun ∧
      Distribution.lineDerivCLM eSpace1D (heavisideDist 1 1 errataLinearShock) ≠
        Distribution.smulLeftCLM (contDiff_shockSpaceTimeDeriv contDiff_errataLinearShock)
          (Distribution.lineDerivCLM eTime1D (heavisideDist 1 1 errataLinearShock)) := by
  have hinv : ∃ sInv : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) sInv ∧
      Function.LeftInverse sInv (shock1DProfile errataLinearShock) ∧
      Function.RightInverse sInv (shock1DProfile errataLinearShock) := by
    refine ⟨fun t ↦ 4 * t - 2, (contDiff_const.mul contDiff_id).sub contDiff_const,
      fun x ↦ ?_, fun t ↦ ?_⟩ <;>
      simp <;> ring
  have hpos := integral_errataSpaceTimeTestFun_shock_pos
  have hdx_pos :
      0 < Distribution.lineDerivCLM eSpace1D
          (heavisideDist 1 1 errataLinearShock) errataSpaceTimeTestFun := by
    rw [lineDeriv_space_heavisideDist_apply zero_lt_one isShockSurface_errataLinearShock]
    simp_rw [shock1DDeriv_errataLinearShock]
    rw [MeasureTheory.integral_const_mul]
    linarith
  have hneg_eq := lineDeriv_space_heavisideDist_eq_neg_smulLeft zero_lt_one
    isShockSurface_errataLinearShock contDiff_errataLinearShock
  have hne_val :
      Distribution.lineDerivCLM eSpace1D
          (heavisideDist 1 1 errataLinearShock) errataSpaceTimeTestFun ≠
        (Distribution.smulLeftCLM (contDiff_shockSpaceTimeDeriv contDiff_errataLinearShock)
          (Distribution.lineDerivCLM eTime1D
            (heavisideDist 1 1 errataLinearShock))) errataSpaceTimeTestFun := by
    intro heq
    have hsum :
        Distribution.lineDerivCLM eSpace1D
            (heavisideDist 1 1 errataLinearShock) errataSpaceTimeTestFun =
          -Distribution.lineDerivCLM eSpace1D
            (heavisideDist 1 1 errataLinearShock) errataSpaceTimeTestFun := by
      calc
        Distribution.lineDerivCLM eSpace1D
            (heavisideDist 1 1 errataLinearShock) errataSpaceTimeTestFun =
          (Distribution.smulLeftCLM (contDiff_shockSpaceTimeDeriv contDiff_errataLinearShock)
            (Distribution.lineDerivCLM eTime1D
              (heavisideDist 1 1 errataLinearShock))) errataSpaceTimeTestFun := heq
        _ = -Distribution.lineDerivCLM eSpace1D
            (heavisideDist 1 1 errataLinearShock) errataSpaceTimeTestFun := by
          rw [hneg_eq, neg_apply, neg_neg]
    linarith
  refine ⟨isShockSurface_errataLinearShock, strictMono_errataLinearShock, hinv, hpos, hne_val,
    fun hdist ↦ hne_val (DFunLike.congr_fun hdist errataSpaceTimeTestFun)⟩

/-! ### 4. Rankine–Hugoniot sign and boundary-shock locus in the polynomial-tested PDE loss -/

private lemma evalPoly_spaceTimeLagrangePoly_zero (T : ℝ) (α : MultiIndex 0 2)
    (z : EuclideanSpace ℝ (Fin 2)) :
    evalPoly (spaceTimeLagrangePoly 0 1 T α) z = 1 := by
  rw [spaceTimeLagrangePoly_def, evalPoly_lagrangeBasisPoly]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have huniv : (Finset.univ : Finset (Fin 1)) = {α j} := by
    ext k
    simp [Fin.eq_zero k, Fin.eq_zero (α j)]
  rw [huniv, Lagrange.basis_singleton, Polynomial.eval_one]

private lemma smoothTransportDeriv_zero_xi (v : ℝ) {n : ℕ} (z : EuclideanSpace ℝ (Fin 2)) :
    smoothTransportDeriv v (0 : MultiIndex n 2 → ℝ) z = 0 := by
  rw [smoothTransportDeriv_apply]
  have h0 : smoothSurrogatePoly (0 : MultiIndex n 2 → ℝ) = 0 := by
    simp [smoothSurrogatePoly_def]
  simp [h0]

/-- Interior traveling-shock `HSMCoefficients` instance (`n = 0, m = 1, d = 1, l = 1`) on
$T = 3 > 0$, $v = 1$ with $Q_\xi = 0$, jump height $h = 1$, and interior shock
$s(x) = x + 3/2 \in [1/2, 5/2] \subseteq (0, 3)$. -/
noncomputable def errataInteriorShockHSM : HSMCoefficients 0 1 1 1 where
  xi := 0
  heights _ := 1
  shockCoeffs _ β := if (β 0).val = 0 then 3 / 2 else 1

private lemma shock1DProfile_errataInteriorShockHSM (x : ℝ) :
    shock1DProfile (hsmShocks errataInteriorShockHSM 0) x = x + 3 / 2 := by
  rw [shock1DProfile_apply, hsmShocks_apply, polyShock_apply,
    ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  simp only [Fin.sum_univ_two, Equiv.funUnique_symm_apply, errataInteriorShockHSM,
    Fin.prod_univ_one, point1D_apply_zero]
  norm_num
  ring

private lemma shock1DDeriv_errataInteriorShockHSM (x : ℝ) :
    shock1DDeriv (hsmShocks errataInteriorShockHSM 0) x = 1 := by
  rw [shock1DDeriv_apply,
    show shock1DProfile (hsmShocks errataInteriorShockHSM 0) = fun y : ℝ ↦ y + 3 / 2 from
      funext shock1DProfile_errataInteriorShockHSM]
  simp

/-- On $T = 3 > 0$ and $v = 1$, `errataInteriorShockHSM` defines a strictly interior $C^1$
traveling shock whose polynomial-tested transport loss is $0$, whereas replacing the
Rankine–Hugoniot factor $(1 - v\,\partial_x s)$ by $(1 + v\,\partial_x s)$ evaluates to
$16 \neq 0$. -/
theorem lemma2_unrepaired_sign_counterexample :
    IsShockSurface 1 3 (hsmShocks errataInteriorShockHSM 0) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        shock1DProfile (hsmShocks errataInteriorShockHSM 0) x ∈ Set.Ioo 0 3) ∧
      polyTestedTransportLoss 0 3 1 (hsmEval errataInteriorShockHSM) = 0 ∧
      (∑ α : MultiIndex 0 2,
          ((∫ z in spaceTimeBox 1 3,
              smoothTransportDeriv 1 errataInteriorShockHSM.xi z *
                evalPoly (spaceTimeLagrangePoly 0 1 3 α) z) -
            errataInteriorShockHSM.heights 0 *
              ∫ x in Set.Ioo (-1 : ℝ) 1,
                (1 + 1 * shock1DDeriv (hsmShocks errataInteriorShockHSM 0) x) *
                  evalPoly (spaceTimeLagrangePoly 0 1 3 α)
                    (spaceTime1D x
                      (shock1DProfile (hsmShocks errataInteriorShockHSM 0) x))) ^ 2) = 16 ∧
      polyTestedTransportLoss 0 3 1 (hsmEval errataInteriorShockHSM) ≠
        ∑ α : MultiIndex 0 2,
          ((∫ z in spaceTimeBox 1 3,
              smoothTransportDeriv 1 errataInteriorShockHSM.xi z *
                evalPoly (spaceTimeLagrangePoly 0 1 3 α) z) -
            errataInteriorShockHSM.heights 0 *
              ∫ x in Set.Ioo (-1 : ℝ) 1,
                (1 + 1 * shock1DDeriv (hsmShocks errataInteriorShockHSM 0) x) *
                  evalPoly (spaceTimeLagrangePoly 0 1 3 α)
                    (spaceTime1D x
                      (shock1DProfile (hsmShocks errataInteriorShockHSM 0) x))) ^ 2 := by
  let s0 := hsmShocks errataInteriorShockHSM 0
  have hmaps : MapsTo s0 (closedCube 1) (Set.Icc 0 3) := by
    intro x hx
    have hx0 : x 0 ∈ Set.Icc (-1 : ℝ) 1 := mem_closedCube_iff.mp hx 0
    have hpx : point1D (x 0) = x := by
      ext i; fin_cases i; simp [point1D_apply_zero]
    have hval : s0 x = x 0 + 3 / 2 := by
      calc
        s0 x = s0 (point1D (x 0)) := by rw [hpx]
        _ = shock1DProfile s0 (x 0) := (shock1DProfile_apply s0 (x 0)).symm
        _ = x 0 + 3 / 2 := shock1DProfile_errataInteriorShockHSM (x 0)
    rw [hval]
    exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
  have hs : IsShockSurface 1 3 s0 := by
    rw [isShockSurface_iff]
    have hsh0 : s0 = polyShock (errataInteriorShockHSM.shockCoeffs 0) :=
      funext (hsmShocks_apply errataInteriorShockHSM 0)
    exact ⟨hsh0 ▸ (contDiff_polyShock (errataInteriorShockHSM.shockCoeffs 0)
      (k := 1)).contDiffOn, hmaps⟩
  have hint : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, shock1DProfile s0 x ∈ Set.Ioo 0 3 := by
    intro x hx
    rw [shock1DProfile_errataInteriorShockHSM]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hloss : polyTestedTransportLoss 0 3 1 (hsmEval errataInteriorShockHSM) = 0 := by
    rw [polyTestedTransportLoss_hsmEval_of_interior (by norm_num) 1 errataInteriorShockHSM
      hmaps hint]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hxi : errataInteriorShockHSM.xi = 0 := rfl
    simp_rw [hxi, smoothTransportDeriv_zero_xi, shock1DDeriv_errataInteriorShockHSM]
    simp
  have hprinted :
      (∑ α : MultiIndex 0 2,
          ((∫ z in spaceTimeBox 1 3,
              smoothTransportDeriv 1 errataInteriorShockHSM.xi z *
                evalPoly (spaceTimeLagrangePoly 0 1 3 α) z) -
            errataInteriorShockHSM.heights 0 *
              ∫ x in Set.Ioo (-1 : ℝ) 1,
                (1 + 1 * shock1DDeriv s0 x) *
                  evalPoly (spaceTimeLagrangePoly 0 1 3 α)
                    (spaceTime1D x (shock1DProfile s0 x))) ^ 2) = 16 := by
    have huniv : (Finset.univ : Finset (MultiIndex 0 2)) = {0} := by
      ext α
      simp [show α = 0 from funext fun j ↦ Fin.eq_zero (α j)]
    rw [huniv, Finset.sum_singleton]
    have hxi : errataInteriorShockHSM.xi = 0 := rfl
    have hh : errataInteriorShockHSM.heights 0 = 1 := rfl
    simp_rw [hxi, hh, smoothTransportDeriv_zero_xi, s0, shock1DDeriv_errataInteriorShockHSM,
      evalPoly_spaceTimeLagrangePoly_zero]
    simp only [MeasureTheory.integral_zero, mul_one, one_mul, zero_sub, neg_sq]
    rw [setIntegral_Ioo_const (by norm_num) (1 + 1 : ℝ)]
    norm_num
  exact ⟨hs, hint, hloss, hprinted, by rw [hloss, hprinted]; norm_num⟩

/-- Boundary-shock `HSMCoefficients` instance (`n = 0, m = 0, d = 1, l = 1`) on $T = 1 > 0$,
$v = 0$ with $Q_\xi = 0$, jump height $h = 1$, and constant boundary shock
$s \equiv 0 \in C^1([-1, 1]; [0, 1])$. -/
noncomputable def errataBoundaryShockHSM : HSMCoefficients 0 0 1 1 where
  xi := 0
  heights _ := 1
  shockCoeffs := 0

private lemma shock1DProfile_errataBoundaryShockHSM (x : ℝ) :
    shock1DProfile (hsmShocks errataBoundaryShockHSM 0) x = 0 := by
  rw [shock1DProfile_apply, hsmShocks_apply, polyShock_apply]
  simp [errataBoundaryShockHSM]

private lemma shock1DDeriv_errataBoundaryShockHSM (x : ℝ) :
    shock1DDeriv (hsmShocks errataBoundaryShockHSM 0) x = 0 := by
  rw [shock1DDeriv_apply,
    show shock1DProfile (hsmShocks errataBoundaryShockHSM 0) = fun _ : ℝ ↦ (0 : ℝ) from
      funext shock1DProfile_errataBoundaryShockHSM]
  simp

/-- On $T = 1 > 0$ and $v = 0$, `errataBoundaryShockHSM` satisfies
$s \in C^1([-1, 1]; [0, 1])$ and `IsShockSurface 1 1`, with `polyTestedTransportLoss = 0`
since $H_0 = 0$ on $(-1, 1) \times (0, 1)$, whereas integrating over all $x \in (-1, 1)$
without restricting to $\{x \in (-1, 1) : s(x) \in (0, 1)\}$ yields $4 \neq 0$. -/
theorem lemma2_boundary_shock_counterexample :
    MapsTo (hsmShocks errataBoundaryShockHSM 0) (closedCube 1) (Set.Icc 0 1) ∧
      IsShockSurface 1 1 (hsmShocks errataBoundaryShockHSM 0) ∧
      polyTestedTransportLoss 0 1 0 (hsmEval errataBoundaryShockHSM) = 0 ∧
      (∑ α : MultiIndex 0 2,
          ((∫ z in spaceTimeBox 1 1,
              smoothTransportDeriv 0 errataBoundaryShockHSM.xi z *
                evalPoly (spaceTimeLagrangePoly 0 1 1 α) z) -
            errataBoundaryShockHSM.heights 0 *
              ∫ x in Set.Ioo (-1 : ℝ) 1,
                (1 - 0 * shock1DDeriv (hsmShocks errataBoundaryShockHSM 0) x) *
                  evalPoly (spaceTimeLagrangePoly 0 1 1 α)
                    (spaceTime1D x
                      (shock1DProfile (hsmShocks errataBoundaryShockHSM 0) x))) ^ 2) = 4 ∧
      polyTestedTransportLoss 0 1 0 (hsmEval errataBoundaryShockHSM) ≠
        ∑ α : MultiIndex 0 2,
          ((∫ z in spaceTimeBox 1 1,
              smoothTransportDeriv 0 errataBoundaryShockHSM.xi z *
                evalPoly (spaceTimeLagrangePoly 0 1 1 α) z) -
            errataBoundaryShockHSM.heights 0 *
              ∫ x in Set.Ioo (-1 : ℝ) 1,
                (1 + 0 * shock1DDeriv (hsmShocks errataBoundaryShockHSM 0) x) *
                  evalPoly (spaceTimeLagrangePoly 0 1 1 α)
                    (spaceTime1D x
                      (shock1DProfile (hsmShocks errataBoundaryShockHSM 0) x))) ^ 2 := by
  let s0 := hsmShocks errataBoundaryShockHSM 0
  have hmaps : MapsTo s0 (closedCube 1) (Set.Icc 0 1) := by
    intro x _
    have hpx : point1D (x 0) = x := by
      ext i; fin_cases i; simp [point1D_apply_zero]
    have hval : s0 x = 0 := by
      calc
        s0 x = s0 (point1D (x 0)) := by rw [hpx]
        _ = shock1DProfile s0 (x 0) := (shock1DProfile_apply s0 (x 0)).symm
        _ = 0 := shock1DProfile_errataBoundaryShockHSM (x 0)
    rw [hval]
    exact ⟨le_rfl, zero_le_one⟩
  have hs : IsShockSurface 1 1 s0 := by
    rw [isShockSurface_iff]
    have hsh0 : s0 = polyShock (errataBoundaryShockHSM.shockCoeffs 0) :=
      funext (hsmShocks_apply errataBoundaryShockHSM 0)
    exact ⟨hsh0 ▸ (contDiff_polyShock (errataBoundaryShockHSM.shockCoeffs 0)
      (k := 1)).contDiffOn, hmaps⟩
  have hloss : polyTestedTransportLoss 0 1 0 (hsmEval errataBoundaryShockHSM) = 0 := by
    rw [polyTestedTransportLoss_hsmEval zero_lt_one 0 errataBoundaryShockHSM hmaps]
    have hempty : {x ∈ Set.Ioo (-1 : ℝ) 1 | shock1DProfile s0 x ∈ Set.Ioo 0 1} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [show shock1DProfile s0 x = 0 from shock1DProfile_errataBoundaryShockHSM x]
      simp
    rw [hempty]
    have hxi : errataBoundaryShockHSM.xi = 0 := rfl
    simp_rw [hxi, smoothTransportDeriv_zero_xi]
    simp
  have huniv : (Finset.univ : Finset (MultiIndex 0 2)) = {0} := by
    ext α
    simp [show α = 0 from funext fun j ↦ Fin.eq_zero (α j)]
  have hxi : errataBoundaryShockHSM.xi = 0 := rfl
  have hh : errataBoundaryShockHSM.heights 0 = 1 := rfl
  have hunrestricted_minus :
      (∑ α : MultiIndex 0 2,
          ((∫ z in spaceTimeBox 1 1,
              smoothTransportDeriv 0 errataBoundaryShockHSM.xi z *
                evalPoly (spaceTimeLagrangePoly 0 1 1 α) z) -
            errataBoundaryShockHSM.heights 0 *
              ∫ x in Set.Ioo (-1 : ℝ) 1,
                (1 - 0 * shock1DDeriv s0 x) *
                  evalPoly (spaceTimeLagrangePoly 0 1 1 α)
                    (spaceTime1D x (shock1DProfile s0 x))) ^ 2) = 4 := by
    rw [huniv, Finset.sum_singleton]
    simp_rw [hxi, hh, smoothTransportDeriv_zero_xi, evalPoly_spaceTimeLagrangePoly_zero]
    simp only [zero_mul, MeasureTheory.integral_zero, sub_zero, mul_one, one_mul, zero_sub,
      neg_sq]
    rw [setIntegral_Ioo_const (by norm_num) 1]
    norm_num
  have hunrestricted_plus :
      (∑ α : MultiIndex 0 2,
          ((∫ z in spaceTimeBox 1 1,
              smoothTransportDeriv 0 errataBoundaryShockHSM.xi z *
                evalPoly (spaceTimeLagrangePoly 0 1 1 α) z) -
            errataBoundaryShockHSM.heights 0 *
              ∫ x in Set.Ioo (-1 : ℝ) 1,
                (1 + 0 * shock1DDeriv s0 x) *
                  evalPoly (spaceTimeLagrangePoly 0 1 1 α)
                    (spaceTime1D x (shock1DProfile s0 x))) ^ 2) = 4 := by
    rw [huniv, Finset.sum_singleton]
    simp_rw [hxi, hh, smoothTransportDeriv_zero_xi, evalPoly_spaceTimeLagrangePoly_zero]
    simp only [zero_mul, MeasureTheory.integral_zero, add_zero, mul_one, one_mul, zero_sub,
      neg_sq]
    rw [setIntegral_Ioo_const (by norm_num) 1]
    norm_num
  exact ⟨hmaps, hs, hloss, hunrestricted_minus, by rw [hloss, hunrestricted_plus]; norm_num⟩

/-! ### 5. Omitted test-basis factor in the smooth Gauss–Legendre PDE loss sum -/

/-- Pure-polynomial `HSMCoefficients` instance (`n = 1, m = 0, d = 1, l = 1`) with zero jump
height $h = 0$, smooth bilinear surrogate $Q_\xi(x, t) = T_1(x)\,T_1(t) = x t$, and interior
reference curve $s \equiv 1/2 \in (0, 1)$. -/
noncomputable def errataPurePolyHSM : HSMCoefficients 1 0 1 1 where
  xi α := if (α 0).val = 1 ∧ (α 1).val = 1 then 1 else 0
  heights _ := 0
  shockCoeffs _ _ := 1 / 2

private lemma smoothSurrogate_errataPurePolyHSM (z : EuclideanSpace ℝ (Fin 2)) :
    smoothSurrogate errataPurePolyHSM.xi z = z 0 * z 1 := by
  rw [smoothSurrogate_apply, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, finTwoArrowEquiv_symm_apply, errataPurePolyHSM,
    evalPoly_chebyshevBasisPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one]
  simp [Fin.prod_univ_two]

private lemma smoothTransportDeriv_errataPurePolyHSM (z : EuclideanSpace ℝ (Fin 2)) :
    smoothTransportDeriv 0 errataPurePolyHSM.xi z = z 0 := by
  rw [smoothTransportDeriv_eq_lineDeriv, funext smoothSurrogate_errataPurePolyHSM, lineDeriv]
  have hfun :
      (fun r : ℝ ↦ (z + r • spaceTime1D 0 1) 0 * (z + r • spaceTime1D 0 1) 1) =
        fun r : ℝ ↦ z 0 * (z 1 + r) := by
    ext r
    simp [spaceTime1D_zero, spaceTime1D_one]
  rw [hfun]
  have hd : HasDerivAt (fun r : ℝ ↦ z 0 * (z 1 + r)) (z 0 * 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add (z 1)).const_mul (z 0)
  simp [hd.deriv]

private lemma spectralTimeDeriv_errataPurePolyHSM (γ : MultiIndex 1 2) :
    ((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ errataPurePolyHSM.xi) γ =
      spaceTimeLegendreGrid 1 1 1 γ 0 := by
  have hsingle := smoothQuadratureSum_eq_single (n := 1) (T := 1) zero_lt_one 0
    errataPurePolyHSM.xi γ
  have hlhs :
      (∑ δ : MultiIndex 1 2,
          (((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ errataPurePolyHSM.xi) δ +
            0 * ((coordDiffMatrix 1 1 1 0 * chebyshevVandermonde 1 1 1) *ᵥ
              errataPurePolyHSM.xi) δ) *
            evalPoly (spaceTimeLagrangePoly 1 1 1 γ) (spaceTimeLegendreGrid 1 1 1 δ) *
            spaceTimeLegendreWeight 1 1 1 δ) =
        ((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ errataPurePolyHSM.xi) γ *
          spaceTimeLegendreWeight 1 1 1 γ := by
    have hterm : ∀ δ : MultiIndex 1 2,
        (((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ errataPurePolyHSM.xi) δ +
          0 * ((coordDiffMatrix 1 1 1 0 * chebyshevVandermonde 1 1 1) *ᵥ
            errataPurePolyHSM.xi) δ) *
          evalPoly (spaceTimeLagrangePoly 1 1 1 γ) (spaceTimeLegendreGrid 1 1 1 δ) *
          spaceTimeLegendreWeight 1 1 1 δ =
        if γ = δ then
          ((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ errataPurePolyHSM.xi) δ *
            spaceTimeLegendreWeight 1 1 1 δ
        else 0 := by
      intro δ
      rw [evalPoly_spaceTimeLagrangePoly_grid zero_lt_one γ δ]
      split_ifs <;> ring
    simp_rw [hterm]
    simp
  rw [hlhs, smoothTransportDeriv_errataPurePolyHSM] at hsingle
  exact mul_right_cancel₀ (spaceTimeLegendreWeight_pos zero_lt_one γ).ne' hsingle

/-- On $T = 1 > 0$, $v = 0$, and $n = 1$ with `errataPurePolyHSM` ($h = 0$, $Q_\xi(x, t) = x t$),
the smooth Gauss–Legendre inner sum without the test-basis factor $L_\alpha(p_\gamma)$ equals
$\int_{\mathcal{B}} x\,dx\,dt = 0$, collapsing the printed outer sum to $0$, whereas both
`discretizedTransportLoss 1 0 errataPurePolyHSM` and
`polyTestedTransportLoss 1 1 0 (hsmEval errataPurePolyHSM)` are equal and strictly positive. -/
theorem def2_missing_lagrange_factor_counterexample :
    smoothSurrogate errataPurePolyHSM.xi = (fun z ↦ z 0 * z 1) ∧
      errataPurePolyHSM.heights = 0 ∧
      (∑ γ : MultiIndex 1 2,
          ((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ errataPurePolyHSM.xi) γ *
            spaceTimeLegendreWeight 1 1 1 γ) =
        (∫ z : EuclideanSpace ℝ (Fin 2) in spaceTimeBox 1 1, z 0) ∧
      (∫ z : EuclideanSpace ℝ (Fin 2) in spaceTimeBox 1 1, z 0) = 0 ∧
      (∑ α : MultiIndex 1 2,
          ((∑ γ : MultiIndex 1 2,
              (((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ
                  errataPurePolyHSM.xi) γ +
                0 * ((coordDiffMatrix 1 1 1 0 * chebyshevVandermonde 1 1 1) *ᵥ
                  errataPurePolyHSM.xi) γ) *
                spaceTimeLegendreWeight 1 1 1 γ) -
            errataPurePolyHSM.heights 0 *
              ∑ γ : MultiIndex 1 1,
                (1 + 0 * shock1DDeriv (hsmShocks errataPurePolyHSM 0)
                    (spatialLegendreNodes 1 (γ 0))) *
                  evalPoly (spaceTimeLagrangePoly 1 1 1 α)
                    (spaceTime1D (spatialLegendreNodes 1 (γ 0))
                      (shock1DProfile (hsmShocks errataPurePolyHSM 0)
                        (spatialLegendreNodes 1 (γ 0)))) *
                  spatialLegendreWeights 1 (γ 0)) ^ 2) = 0 ∧
      discretizedTransportLoss 1 0 errataPurePolyHSM =
        polyTestedTransportLoss 1 1 0 (hsmEval errataPurePolyHSM) ∧
      0 < discretizedTransportLoss 1 0 errataPurePolyHSM := by
  have hX0_mem :
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ∈ MvPolynomial.restrictDegree (Fin 2) ℝ 3 := by
    rw [MvPolynomial.mem_restrictDegree]
    intro s hs j
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hs
    subst hs
    by_cases hj : j = 0 <;> simp [hj]
  have hsum_eq_int :
      (∑ γ : MultiIndex 1 2,
          ((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ errataPurePolyHSM.xi) γ *
            spaceTimeLegendreWeight 1 1 1 γ) =
        ∫ z : EuclideanSpace ℝ (Fin 2) in spaceTimeBox 1 1, z 0 := by
    have hq := spaceTimeQuadrature_exact (n := 1) (d := 1) (T := 1) zero_lt_one hX0_mem
    have hlhs :
        (∑ γ : MultiIndex 1 2,
            ((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ errataPurePolyHSM.xi) γ *
              spaceTimeLegendreWeight 1 1 1 γ) =
          ∑ γ : MultiIndex 1 2,
            spaceTimeLegendreWeight 1 1 1 γ *
              evalPoly (MvPolynomial.X 0) (spaceTimeLegendreGrid 1 1 1 γ) := by
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [spectralTimeDeriv_errataPurePolyHSM γ, evalPoly_X, mul_comm]
    have hrhs :
        (∫ z : EuclideanSpace ℝ (Fin 2) in spaceTimeBox 1 1, evalPoly (MvPolynomial.X 0) z) =
          ∫ z : EuclideanSpace ℝ (Fin 2) in spaceTimeBox 1 1, z 0 := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      exact evalPoly_X 0 z
    rw [hlhs, hq, hrhs]
  have hspatial_zero :
      ∑ i : Fin 2, spatialLegendreWeights 1 i * spatialLegendreNodes 1 i = 0 := by
    have hp : (Polynomial.X : Polynomial ℝ).natDegree ≤ 2 * 1 + 1 := by simp
    have hq1 := spatialLegendreQuadrature_exact (n := 1) hp
    simp only [Polynomial.eval_X] at hq1
    rw [hq1, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := fun x _ ↦ by
      simpa using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id : Continuous fun x : ℝ ↦ x).intervalIntegrable (-1) 1)]
    norm_num
  have hsum_zero :
      (∑ γ : MultiIndex 1 2,
          ((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ errataPurePolyHSM.xi) γ *
            spaceTimeLegendreWeight 1 1 1 γ) = 0 := by
    rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
    have hfactor :
        (∑ x : Fin 2, ∑ y : Fin 2,
            ((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ errataPurePolyHSM.xi)
                ((finTwoArrowEquiv (Fin 2)).symm (x, y)) *
              spaceTimeLegendreWeight 1 1 1 ((finTwoArrowEquiv (Fin 2)).symm (x, y))) =
          (∑ x : Fin 2, spatialLegendreWeights 1 x * spatialLegendreNodes 1 x) *
            ∑ y : Fin 2, temporalLegendreWeights 1 1 y := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      let γ : MultiIndex 1 2 := (finTwoArrowEquiv (Fin 2)).symm (x, y)
      change ((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ errataPurePolyHSM.xi) γ *
          spaceTimeLegendreWeight 1 1 1 γ = _
      rw [spectralTimeDeriv_errataPurePolyHSM γ, spaceTimeLegendreGrid_apply,
        spaceTimeLegendreWeight_apply, Fin.prod_univ_two]
      have h0 : spaceTimeLegendreCoordNodes 1 1 1 0 = spatialLegendreNodes 1 :=
        spaceTimeLegendreCoordNodes_castSucc 1 1 1 0
      have hw0 : spaceTimeLegendreCoordWeights 1 1 1 0 = spatialLegendreWeights 1 :=
        spaceTimeLegendreCoordWeights_castSucc 1 1 1 0
      have hw1 : spaceTimeLegendreCoordWeights 1 1 1 1 = temporalLegendreWeights 1 1 :=
        spaceTimeLegendreCoordWeights_last 1 1 1
      simp only [h0, hw0, hw1, γ, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hfactor, hspatial_zero, zero_mul]
  have hint_zero : (∫ z : EuclideanSpace ℝ (Fin 2) in spaceTimeBox 1 1, z 0) = 0 := by
    rw [← hsum_eq_int, hsum_zero]
  have hprinted_zero :
      (∑ α : MultiIndex 1 2,
          ((∑ γ : MultiIndex 1 2,
              (((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ
                  errataPurePolyHSM.xi) γ +
                0 * ((coordDiffMatrix 1 1 1 0 * chebyshevVandermonde 1 1 1) *ᵥ
                  errataPurePolyHSM.xi) γ) *
                spaceTimeLegendreWeight 1 1 1 γ) -
            errataPurePolyHSM.heights 0 *
              ∑ γ : MultiIndex 1 1,
                (1 + 0 * shock1DDeriv (hsmShocks errataPurePolyHSM 0)
                    (spatialLegendreNodes 1 (γ 0))) *
                  evalPoly (spaceTimeLagrangePoly 1 1 1 α)
                    (spaceTime1D (spatialLegendreNodes 1 (γ 0))
                      (shock1DProfile (hsmShocks errataPurePolyHSM 0)
                        (spatialLegendreNodes 1 (γ 0)))) *
                  spatialLegendreWeights 1 (γ 0)) ^ 2) = 0 := by
    have hh0 : errataPurePolyHSM.heights 0 = 0 := rfl
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    simp only [zero_mul, add_zero, hh0, sub_zero, hsum_zero, sq_eq_zero_iff]
  have hprof : ∀ x : ℝ, shock1DProfile (hsmShocks errataPurePolyHSM 0) x = 1 / 2 := by
    intro x
    rw [shock1DProfile_apply, hsmShocks_apply, polyShock_apply,
      ← (Equiv.funUnique (Fin 1) (Fin 1)).symm.sum_comp]
    simp [errataPurePolyHSM]
  have hmaps : MapsTo (hsmShocks errataPurePolyHSM 0) (closedCube 1) (Set.Icc 0 1) := by
    intro x _
    have hpx : point1D (x 0) = x := by
      ext i; fin_cases i; simp [point1D_apply_zero]
    have hval : hsmShocks errataPurePolyHSM 0 x = 1 / 2 := by
      calc
        hsmShocks errataPurePolyHSM 0 x = hsmShocks errataPurePolyHSM 0 (point1D (x 0)) := by
          rw [hpx]
        _ = shock1DProfile (hsmShocks errataPurePolyHSM 0) (x 0) :=
          (shock1DProfile_apply _ _).symm
        _ = 1 / 2 := hprof (x 0)
    rw [hval]
    exact ⟨by norm_num, by norm_num⟩
  have hint_shock :
      ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        shock1DProfile (hsmShocks errataPurePolyHSM 0) x ∈ Set.Ioo 0 1 := by
    intro x _
    rw [hprof]
    exact ⟨by norm_num, by norm_num⟩
  have hdisc_eq :
      discretizedTransportLoss 1 0 errataPurePolyHSM =
        polyTestedTransportLoss 1 1 0 (hsmEval errataPurePolyHSM) :=
    discretizedTransportLoss_eq_polyTestedTransportLoss (Nat.zero_le 1) zero_lt_one 0
      errataPurePolyHSM hmaps hint_shock
  have hdisc_pos : 0 < discretizedTransportLoss 1 0 errataPurePolyHSM := by
    have hinj := injective_spatialLegendreNodes 1
    have hex_ne : ∃ i : Fin 2, spatialLegendreNodes 1 i ≠ 0 := by
      by_cases h0 : spatialLegendreNodes 1 0 = 0
      · refine ⟨1, fun h1 ↦ ?_⟩
        have heq : (0 : Fin 2) = 1 := hinj (h0.trans h1.symm)
        exact Fin.zero_ne_one heq
      · exact ⟨0, h0⟩
    obtain ⟨i₀, hi₀⟩ := hex_ne
    let α₀ : MultiIndex 1 2 := fun _ ↦ i₀
    rw [discretizedTransportLoss_def]
    let term : MultiIndex 1 2 → ℝ := fun α ↦
      (∑ γ : MultiIndex 1 2,
          (((coordDiffMatrix 1 1 1 1 * chebyshevVandermonde 1 1 1) *ᵥ
              errataPurePolyHSM.xi) γ +
            0 * ((coordDiffMatrix 1 1 1 0 * chebyshevVandermonde 1 1 1) *ᵥ
              errataPurePolyHSM.xi) γ) *
            evalPoly (spaceTimeLagrangePoly 1 1 1 α) (spaceTimeLegendreGrid 1 1 1 γ) *
            spaceTimeLegendreWeight 1 1 1 γ) -
        errataPurePolyHSM.heights 0 *
          ∑ γ : MultiIndex 1 1,
            (1 - 0 * shock1DDeriv (hsmShocks errataPurePolyHSM 0)
                (spatialLegendreNodes 1 (γ 0))) *
              evalPoly (spaceTimeLagrangePoly 1 1 1 α)
                (spaceTime1D (spatialLegendreNodes 1 (γ 0))
                  (shock1DProfile (hsmShocks errataPurePolyHSM 0)
                    (spatialLegendreNodes 1 (γ 0)))) *
              spatialLegendreWeights 1 (γ 0)
    change 0 < ∑ α : MultiIndex 1 2, (term α) ^ 2
    have hh0 : errataPurePolyHSM.heights 0 = 0 := rfl
    have hterm_pos : 0 < (term α₀) ^ 2 := by
      dsimp only [term]
      rw [smoothQuadratureSum_eq_single zero_lt_one 0 errataPurePolyHSM.xi α₀,
        smoothTransportDeriv_errataPurePolyHSM, hh0, zero_mul, sub_zero,
        spaceTimeLegendreGrid_apply]
      have h0 : spaceTimeLegendreCoordNodes 1 1 1 0 = spatialLegendreNodes 1 :=
        spaceTimeLegendreCoordNodes_castSucc 1 1 1 0
      rw [h0]
      exact sq_pos_of_ne_zero
        (mul_ne_zero hi₀ (spaceTimeLegendreWeight_pos zero_lt_one α₀).ne')
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun α ↦ (term α) ^ 2)
        (fun α _ ↦ sq_nonneg (term α)) (Finset.mem_univ α₀))
  exact ⟨funext smoothSurrogate_errataPurePolyHSM, rfl, hsum_eq_int, hint_zero, hprinted_zero,
    hdisc_eq, hdisc_pos⟩

end Papers.arxiv_2408_02497
