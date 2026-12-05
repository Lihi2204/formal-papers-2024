module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, Elżbieta Ratajczyk, "From
   snapping-out Brownian motions to Walsh’s spider processes on star-like graphs",
   arXiv:2406.16800, https://arxiv.org/abs/2406.16800, DOI: https://doi.org/10.4171/dm/1020.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16800.HalfLineC2

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# 1D Half-Line Resolvent ODE and Boundary-Prescribing Density

Explicit 1D resolvent ODE solution and boundary-prescribing density on $C([0, \infty])$
(`C(ℝ≥0∞, ℝ)`):

1. Explicit solution (`halfLineResolventFun`) of the 1D resolvent equation $\lambda f - f'' = g$
   on `[0, ∞]` via hyperbolic Green integrals, verifying regularity, boundary values, finite-limit
   characterization of the coefficient $C_i$, and Lipschitz dependence on the boundary constant $D$.
2. Density in `C(ℝ≥0∞, ℝ)` of `IsHalfLineC2` functions matching prescribed value, first derivative,
   and second derivative at `0`, via Stone–Weierstrass on $x \mapsto e^{-x}$ and three-term
   exponential boundary correctors.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2406.16800»`:

* `halfLineResolventConst`, `halfLineResolventExpr`, `halfLineResolventFun`,
  `isHalfLineC2_halfLineResolventFun`, `halfLineDeriv_halfLineResolventFun_zero`,
  `halfLineLaplacian_halfLineResolventFun`, `halfLineResolventFun_sub_eq`,
  `norm_halfLineResolventFun_sub_le`, `tendsto_halfLineResolventExpr_atTop_iff`.
* `exists_isHalfLineC2_approx_boundary`.

## Source correspondence

`fromsotows.tex` (`arXiv:2406.16800`):
* Section 2 (Propositions `\label{tgt:prop1}`, `\label{tgt:prop2}`): 1D resolvent ODE formulae
  `\eqref{tgt:6}`–`\eqref{tgt:7}` and density of Feller generator domains.
* Section 3 (Proposition `\label{tmt:prop1}`): uniform norm control of resolvent differences via
  boundary constants `D`.

-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter Set MeasureTheory

namespace Papers.arxiv_2406_16800

/-! ### 1. Explicit 1D half-line resolvent ODE $\lambda f - f'' = g$ -/

section HalfLineResolvent

/-- Resolvent coefficient $C(g, \lambda) = \frac{1}{2 \sqrt{\lambda}} \int_0^\infty
e^{-\sqrt{\lambda} y} g(y) \, dy$. -/
def halfLineResolventConst (lam : ℝ) (g : C(ℝ≥0∞, ℝ)) : ℝ :=
  (2 * Real.sqrt lam)⁻¹ *
    ∫ y in Ioi (0 : ℝ), Real.exp (-(Real.sqrt lam * y)) * g (ENNReal.ofReal y)

theorem halfLineResolventConst_def (lam : ℝ) (g : C(ℝ≥0∞, ℝ)) :
    halfLineResolventConst lam g =
      (2 * Real.sqrt lam)⁻¹ *
        ∫ y in Ioi (0 : ℝ), Real.exp (-(Real.sqrt lam * y)) * g (ENNReal.ofReal y) :=
  rfl

/-- Hyperbolic Green expression
$C e^{\sqrt{\lambda} x} + D e^{-\sqrt{\lambda} x} - \frac{1}{\sqrt{\lambda}} \int_0^x
\sinh(\sqrt{\lambda}(x - y)) g(y) \, dy$. -/
def halfLineResolventExpr (lam : ℝ) (g : C(ℝ≥0∞, ℝ)) (C D x : ℝ) : ℝ :=
  C * Real.exp (Real.sqrt lam * x) + D * Real.exp (-(Real.sqrt lam * x)) -
    (Real.sqrt lam)⁻¹ *
      ∫ y in (0 : ℝ)..x, Real.sinh (Real.sqrt lam * (x - y)) * g (ENNReal.ofReal y)

private lemma integrableOn_exp_neg_mul_halfLine {μ : ℝ} (hμ : 0 < μ) (g : C(ℝ≥0∞, ℝ)) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(μ * y)) * g (ENNReal.ofReal y)) (Ioi x) := by
  have hcont : Continuous (fun y : ℝ ↦ Real.exp (-(μ * y)) * g (ENNReal.ofReal y)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      (g.continuous.comp ENNReal.continuous_ofReal)
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) x).const_mul ‖g‖).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (Real.exp_pos _).le

private lemma hasDerivAt_exp_neg_mul_aux (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(a * y))) (-a * Real.exp (-(a * x))) x := by
  have hm : HasDerivAt (fun y : ℝ ↦ -(a * y)) (-a) x := by
    simpa [mul_one] using ((hasDerivAt_id x).const_mul a).fun_neg
  exact hm.exp.congr_deriv (by ring)

/-- Rewriting `halfLineResolventExpr` at `C = halfLineResolventConst lam g` in bounded Green-kernel
form for `x ≥ 0`. -/
theorem halfLineResolventExpr_eq_green {lam : ℝ} (hlam : 0 < lam) (g : C(ℝ≥0∞, ℝ)) (D : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    halfLineResolventExpr lam g (halfLineResolventConst lam g) D x =
      D * Real.exp (-(Real.sqrt lam * x)) +
        (2 * Real.sqrt lam)⁻¹ *
          (Real.exp (Real.sqrt lam * x) *
              (∫ y in Ioi x, Real.exp (-(Real.sqrt lam * y)) * g (ENNReal.ofReal y)) +
            Real.exp (-(Real.sqrt lam * x)) *
              (∫ y in (0 : ℝ)..x, Real.exp (Real.sqrt lam * y) * g (ENNReal.ofReal y))) := by
  set μ : ℝ := Real.sqrt lam
  have hμ : 0 < μ := Real.sqrt_pos.mpr hlam
  have hsplit : (∫ y in Ioi (0 : ℝ), Real.exp (-(μ * y)) * g (ENNReal.ofReal y)) -
      (∫ y in Ioi x, Real.exp (-(μ * y)) * g (ENNReal.ofReal y)) =
      ∫ y in (0 : ℝ)..x, Real.exp (-(μ * y)) * g (ENNReal.ofReal y) :=
    intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_neg_mul_halfLine hμ g 0) hx
  have hcont1 : Continuous (fun y : ℝ ↦
      Real.exp (μ * x) * (Real.exp (-(μ * y)) * g (ENNReal.ofReal y))) :=
    continuous_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg).mul (g.continuous.comp ENNReal.continuous_ofReal))
  have hcont2 : Continuous (fun y : ℝ ↦
      Real.exp (-(μ * x)) * (Real.exp (μ * y) * g (ENNReal.ofReal y))) :=
    continuous_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul (g.continuous.comp ENNReal.continuous_ofReal))
  have hsinh : ∫ y in (0 : ℝ)..x, Real.sinh (μ * (x - y)) * g (ENNReal.ofReal y) =
      (1 / 2 : ℝ) * (Real.exp (μ * x) *
          (∫ y in (0 : ℝ)..x, Real.exp (-(μ * y)) * g (ENNReal.ofReal y)) -
        Real.exp (-(μ * x)) *
          (∫ y in (0 : ℝ)..x, Real.exp (μ * y) * g (ENNReal.ofReal y))) := by
    have hfun : (fun y : ℝ ↦ Real.sinh (μ * (x - y)) * g (ENNReal.ofReal y)) =
        fun y ↦ (1 / 2 : ℝ) * (Real.exp (μ * x) * (Real.exp (-(μ * y)) * g (ENNReal.ofReal y)) -
          Real.exp (-(μ * x)) * (Real.exp (μ * y) * g (ENNReal.ofReal y))) := by
      ext y
      rw [Real.sinh_eq]
      have he1 : Real.exp (μ * (x - y)) = Real.exp (μ * x) * Real.exp (-(μ * y)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(μ * (x - y))) = Real.exp (-(μ * x)) * Real.exp (μ * y) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he1, he2]; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 x) (hcont2.intervalIntegrable 0 x),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [halfLineResolventExpr, halfLineResolventConst]
  simp only [show Real.sqrt lam = μ from rfl]
  rw [hsinh, ← hsplit]
  field_simp [hμ.ne']
  ring

private lemma tendsto_exp_Ioi_halfLine {μ : ℝ} (hμ : 0 < μ) (g : C(ℝ≥0∞, ℝ)) :
    Tendsto (fun x : ℝ ↦ Real.exp (μ * x) *
      ∫ y in Ioi x, Real.exp (-(μ * y)) * g (ENNReal.ofReal y)) atTop (𝓝 (g ⊤ / μ)) := by
  have hshift : ∀ x : ℝ, Real.exp (μ * x) *
      ∫ y in Ioi x, Real.exp (-(μ * y)) * g (ENNReal.ofReal y) =
      ∫ s in Ioi (0 : ℝ), Real.exp (-(μ * s)) * g (ENNReal.ofReal (x + s)) := fun x ↦ by
    rw [← MeasureTheory.integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
      change Real.exp (μ * x) * (Real.exp (-(μ * y)) * g (ENNReal.ofReal y)) =
        Real.exp (-(μ * (y - x))) * g (ENNReal.ofReal y)
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
    simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hind : ∀ y : ℝ, Set.indicator (Ioi x)
        (fun y ↦ Real.exp (-(μ * (y - x))) * g (ENNReal.ofReal y)) y =
        Set.indicator (Ioi (0 : ℝ))
          (fun s ↦ Real.exp (-(μ * s)) * g (ENNReal.ofReal (x + s))) (y - x) := fun y ↦ by
      simp only [Set.indicator, Set.mem_Ioi]
      split_ifs with h1 h2 h2
      · rw [add_sub_cancel]
      · exfalso; linarith
      · exfalso; linarith
      · rfl
    simp_rw [hind]
    exact MeasureTheory.integral_sub_right_eq_self _ x
  simp_rw [hshift]
  have hconst : g ⊤ / μ = ∫ s in Ioi (0 : ℝ), Real.exp (-(μ * s)) * g ⊤ := by
    rw [MeasureTheory.integral_mul_const,
      show (fun s : ℝ ↦ Real.exp (-(μ * s))) = fun s ↦ Real.exp ((-μ) * s) from
        funext fun s ↦ by rw [neg_mul],
      integral_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0]
    simp [div_eq_mul_inv, mul_comm]
  rw [hconst]
  have hglim : Tendsto (fun x : ℝ ↦ g (ENNReal.ofReal x)) atTop (𝓝 (g ⊤)) :=
    (tendsto_ennreal_atTop_iff_ofReal g (g ⊤)).mp ((continuous_ennreal_iff g).mp g.continuous).2
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ ↦ Real.exp (-(μ * s)) * ‖g‖)
    (Eventually.of_forall fun x ↦ Continuous.aestronglyMeasurable
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        (g.continuous.comp (ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)))))
    (Eventually.of_forall fun x ↦ ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (Real.exp_pos _).le)
    (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0).congr_fun
      (fun s _ ↦ by rw [neg_mul]) measurableSet_Ioi).integrable.mul_const ‖g‖)
    (ae_of_all _ fun s ↦ tendsto_const_nhds.mul
      (hglim.comp (tendsto_id.atTop_add tendsto_const_nhds)))

private lemma tendsto_exp_Icc_halfLine {μ : ℝ} (hμ : 0 < μ) (g : C(ℝ≥0∞, ℝ)) :
    Tendsto (fun x : ℝ ↦ Real.exp (-(μ * x)) *
      ∫ y in (0 : ℝ)..x, Real.exp (μ * y) * g (ENNReal.ofReal y)) atTop (𝓝 (g ⊤ / μ)) := by
  have hshift : ∀ x ≥ (0 : ℝ), Real.exp (-(μ * x)) *
      (∫ y in (0 : ℝ)..x, Real.exp (μ * y) * g (ENNReal.ofReal y)) =
      ∫ s in Ioi (0 : ℝ), Set.indicator (Ioc (0 : ℝ) x)
        (fun s ↦ Real.exp (-(μ * s)) * g (ENNReal.ofReal (x - s))) s := fun x hx ↦ by
    have hmul : Real.exp (-(μ * x)) *
        (∫ y in (0 : ℝ)..x, Real.exp (μ * y) * g (ENNReal.ofReal y)) =
        ∫ y in (0 : ℝ)..x, Real.exp (-(μ * (x - y))) * g (ENNReal.ofReal y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      change Real.exp (-(μ * x)) * (Real.exp (μ * y) * g (ENNReal.ofReal y)) =
        Real.exp (-(μ * (x - y))) * g (ENNReal.ofReal y)
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hrev : ∫ y in (0 : ℝ)..x, Real.exp (-(μ * (x - y))) * g (ENNReal.ofReal y) =
        ∫ s in (0 : ℝ)..x, Real.exp (-(μ * s)) * g (ENNReal.ofReal (x - s)) := by
      have h1 := intervalIntegral.integral_comp_sub_right
        (f := fun u : ℝ ↦ Real.exp (-(μ * (-u))) * g (ENNReal.ofReal (x + u)))
        (a := (0 : ℝ)) (b := x) x
      have h2 := intervalIntegral.integral_comp_neg
        (f := fun s : ℝ ↦ Real.exp (-(μ * s)) * g (ENNReal.ofReal (x - s)))
        (a := -x) (b := (0 : ℝ))
      simp only [zero_sub, sub_self, neg_zero, neg_neg] at h1 h2
      have heq1 : (fun y : ℝ ↦ Real.exp (-(μ * (x - y))) * g (ENNReal.ofReal y)) =
          fun y ↦ Real.exp (-(μ * (-(y - x)))) * g (ENNReal.ofReal (x + (y - x))) :=
        funext fun y ↦ by ring_nf
      have heq2 : (fun u : ℝ ↦ Real.exp (-(μ * (-u))) * g (ENNReal.ofReal (x + u))) =
          fun u ↦ Real.exp (-(μ * (-u))) * g (ENNReal.ofReal (x - (-u))) :=
        funext fun u ↦ by ring_nf
      rw [heq1, h1, heq2, h2]
    rw [hmul, hrev, intervalIntegral.integral_of_le hx,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Ioc_subset_Ioi_self]
  have hconst : g ⊤ / μ = ∫ s in Ioi (0 : ℝ), Real.exp (-(μ * s)) * g ⊤ := by
    rw [MeasureTheory.integral_mul_const,
      show (fun s : ℝ ↦ Real.exp (-(μ * s))) = fun s ↦ Real.exp ((-μ) * s) from
        funext fun s ↦ by rw [neg_mul],
      integral_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0]
    simp [div_eq_mul_inv, mul_comm]
  have hglim : Tendsto (fun x : ℝ ↦ g (ENNReal.ofReal x)) atTop (𝓝 (g ⊤)) :=
    (tendsto_ennreal_atTop_iff_ofReal g (g ⊤)).mp ((continuous_ennreal_iff g).mp g.continuous).2
  have hdom : Tendsto (fun x : ℝ ↦ ∫ s in Ioi (0 : ℝ), Set.indicator (Ioc (0 : ℝ) x)
      (fun s ↦ Real.exp (-(μ * s)) * g (ENNReal.ofReal (x - s))) s) atTop (𝓝 (g ⊤ / μ)) := by
    rw [hconst]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ Real.exp (-(μ * s)) * ‖g‖)
      (Eventually.of_forall fun x ↦ (Continuous.aestronglyMeasurable
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
          (g.continuous.comp (ENNReal.continuous_ofReal.comp
            (continuous_const.sub continuous_id))))).indicator measurableSet_Ioc)
      (Eventually.of_forall fun x ↦ ae_of_all _ fun s ↦ by
        by_cases hs : s ∈ Ioc (0 : ℝ) x
        · simp only [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (Real.exp_pos _).le
        · simp only [Set.indicator_of_notMem hs, norm_zero]
          positivity)
      (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0).congr_fun
        (fun s _ ↦ by rw [neg_mul]) measurableSet_Ioi).integrable.mul_const ‖g‖)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have ht : Tendsto (fun x : ℝ ↦ Real.exp (-(μ * s)) * g (ENNReal.ofReal (x - s))) atTop
        (𝓝 (Real.exp (-(μ * s)) * g ⊤)) :=
      tendsto_const_nhds.mul (hglim.comp (tendsto_id.atTop_add tendsto_const_nhds))
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop s] with x hx
    simp [Set.indicator_of_mem (show s ∈ Ioc (0 : ℝ) x from ⟨hs, hx⟩)]
  exact hdom.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (hshift x hx).symm)

/-- The 1D resolvent solution `f ∈ C(ℝ≥0∞, ℝ)` of `λ f - f'' = g` on `[0, ∞]` parametrized by
boundary constant `D : ℝ`. -/
def halfLineResolventFun {lam : ℝ} (hlam : 0 < lam) (g : C(ℝ≥0∞, ℝ)) (D : ℝ) : C(ℝ≥0∞, ℝ) :=
  mkHalfLine (halfLineResolventExpr lam g (halfLineResolventConst lam g) D)
    (by
      set μ : ℝ := Real.sqrt lam
      have hμ : 0 < μ := Real.sqrt_pos.mpr hlam
      have hcont : Continuous (fun x : ℝ ↦ D * Real.exp (-(μ * x)) +
          (2 * μ)⁻¹ * (Real.exp (μ * x) *
              (∫ y in Ioi x, Real.exp (-(μ * y)) * g (ENNReal.ofReal y)) +
            Real.exp (-(μ * x)) *
              (∫ y in (0 : ℝ)..x, Real.exp (μ * y) * g (ENNReal.ofReal y)))) := by
        have hI1 : Continuous (fun x : ℝ ↦
            ∫ y in Ioi x, Real.exp (-(μ * y)) * g (ENNReal.ofReal y)) := by
          have heq : (fun x : ℝ ↦ ∫ y in Ioi x, Real.exp (-(μ * y)) * g (ENNReal.ofReal y)) =
              fun x ↦ (∫ y in Ioi (0 : ℝ), Real.exp (-(μ * y)) * g (ENNReal.ofReal y)) -
                ∫ y in (0 : ℝ)..x, Real.exp (-(μ * y)) * g (ENNReal.ofReal y) := funext fun x ↦ by
            have h := intervalIntegral.integral_Ioi_sub_Ioi'
              (integrableOn_exp_neg_mul_halfLine hμ g 0) (integrableOn_exp_neg_mul_halfLine hμ g x)
            linarith
          rw [heq]
          exact continuous_const.sub (intervalIntegral.continuous_primitive
            (fun a b ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
              (g.continuous.comp ENNReal.continuous_ofReal)).intervalIntegrable a b) 0)
        have hI2 : Continuous (fun x : ℝ ↦
            ∫ y in (0 : ℝ)..x, Real.exp (μ * y) * g (ENNReal.ofReal y)) :=
          intervalIntegral.continuous_primitive
            (fun a b ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              (g.continuous.comp ENNReal.continuous_ofReal)).intervalIntegrable a b) 0
        exact (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id).neg)).add
          (continuous_const.mul
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hI1).add
              ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hI2)))
      exact hcont.continuousOn.congr fun x hx ↦ halfLineResolventExpr_eq_green hlam g D hx)
    (g ⊤ / lam)
    (by
      set μ : ℝ := Real.sqrt lam
      have hμ : 0 < μ := Real.sqrt_pos.mpr hlam
      have hD0 : Tendsto (fun x : ℝ ↦ D * Real.exp (-(μ * x))) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.const_mul_atTop hμ tendsto_id))).const_mul D
      have hlim := hD0.add (((tendsto_exp_Ioi_halfLine hμ g).add
        (tendsto_exp_Icc_halfLine hμ g)).const_mul (2 * μ)⁻¹)
      have hval : 0 + (2 * μ)⁻¹ * (g ⊤ / μ + g ⊤ / μ) = g ⊤ / lam := by
        have hsq : μ * μ = lam := Real.mul_self_sqrt hlam.le
        rw [← hsq]; field_simp [hμ.ne']; ring
      rw [hval] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact (halfLineResolventExpr_eq_green hlam g D hx).symm)

@[simp, grind =]
theorem halfLineResolventFun_ofReal {lam : ℝ} (hlam : 0 < lam) (g : C(ℝ≥0∞, ℝ)) (D : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    halfLineResolventFun hlam g D (ENNReal.ofReal x) =
      halfLineResolventExpr lam g (halfLineResolventConst lam g) D x :=
  mkHalfLine_ofReal _ _ _ _ hx

@[simp, grind =]
theorem halfLineResolventFun_zero {lam : ℝ} (hlam : 0 < lam) (g : C(ℝ≥0∞, ℝ)) (D : ℝ) :
    halfLineResolventFun hlam g D 0 = halfLineResolventConst lam g + D := by
  simpa [halfLineResolventExpr] using halfLineResolventFun_ofReal hlam g D le_rfl

@[simp, grind =]
theorem halfLineResolventFun_top {lam : ℝ} (hlam : 0 < lam) (g : C(ℝ≥0∞, ℝ)) (D : ℝ) :
    halfLineResolventFun hlam g D ⊤ = g ⊤ / lam :=
  mkHalfLine_top _ _ _ _

/-- Varying `D` shifts `halfLineResolventFun hlam g D` by `(D₁ - D₂) • expDecayMap √lam`. -/
theorem halfLineResolventFun_sub_eq {lam : ℝ} (hlam : 0 < lam) (g : C(ℝ≥0∞, ℝ)) (D₁ D₂ : ℝ) :
    halfLineResolventFun hlam g D₁ - halfLineResolventFun hlam g D₂ =
      (D₁ - D₂) • expDecayMap (Real.sqrt lam) (Real.sqrt_pos.mpr hlam) := by
  ext x
  cases x with
  | top => simp
  | coe y =>
      have h1 := halfLineResolventFun_ofReal hlam g D₁ y.coe_nonneg
      have h2 := halfLineResolventFun_ofReal hlam g D₂ y.coe_nonneg
      have he := expDecayMap_ofReal (Real.sqrt_pos.mpr hlam) y.coe_nonneg
      simp only [ENNReal.ofReal_coe_nnreal] at h1 h2 he
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, h1, h2, he,
        halfLineResolventExpr]
      ring

theorem norm_halfLineResolventFun_sub_le {lam : ℝ} (hlam : 0 < lam) (g : C(ℝ≥0∞, ℝ)) (D₁ D₂ : ℝ) :
    ‖halfLineResolventFun hlam g D₁ - halfLineResolventFun hlam g D₂‖ ≤ |D₁ - D₂| := by
  rw [halfLineResolventFun_sub_eq, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_expDecayMap_le (Real.sqrt_pos.mpr hlam))

private def halfLineGreenFun (lam : ℝ) (g : C(ℝ≥0∞, ℝ)) (D u : ℝ) : ℝ :=
  D * Real.exp (-(Real.sqrt lam * u)) +
    (2 * Real.sqrt lam)⁻¹ *
      (Real.exp (Real.sqrt lam * u) *
          (∫ y in Ioi u, Real.exp (-(Real.sqrt lam * y)) * g (ENNReal.ofReal y)) +
        Real.exp (-(Real.sqrt lam * u)) *
          (∫ y in (0 : ℝ)..u, Real.exp (Real.sqrt lam * y) * g (ENNReal.ofReal y)))

private def halfLineGreenDeriv (lam : ℝ) (g : C(ℝ≥0∞, ℝ)) (D u : ℝ) : ℝ :=
  -Real.sqrt lam * D * Real.exp (-(Real.sqrt lam * u)) +
    (1 / 2 : ℝ) *
      (Real.exp (Real.sqrt lam * u) *
          (∫ y in Ioi u, Real.exp (-(Real.sqrt lam * y)) * g (ENNReal.ofReal y)) -
        Real.exp (-(Real.sqrt lam * u)) *
          (∫ y in (0 : ℝ)..u, Real.exp (Real.sqrt lam * y) * g (ENNReal.ofReal y)))

private lemma halfLineResolventFun_eqOn_green {lam : ℝ} (hlam : 0 < lam) (g : C(ℝ≥0∞, ℝ))
    (D : ℝ) :
    Set.EqOn (halfLineFun (halfLineResolventFun hlam g D)) (halfLineGreenFun lam g D) (Ici 0) :=
  fun x hx ↦ by
    rw [halfLineFun_apply, halfLineResolventFun_ofReal hlam g D hx,
      halfLineResolventExpr_eq_green hlam g D hx]
    rfl

private lemma hasDerivAt_halfLineResolvent_green {lam : ℝ} (hlam : 0 < lam) (g : C(ℝ≥0∞, ℝ))
    (D : ℝ) (x : ℝ) :
    HasDerivAt (halfLineGreenFun lam g D) (halfLineGreenDeriv lam g D x) x ∧
      HasDerivAt (halfLineGreenDeriv lam g D)
        (lam * halfLineGreenFun lam g D x - g (ENNReal.ofReal x)) x := by
  set μ : ℝ := Real.sqrt lam
  have hμ : 0 < μ := Real.sqrt_pos.mpr hlam
  let I1 := fun u : ℝ ↦ ∫ y in Ioi u, Real.exp (-(μ * y)) * g (ENNReal.ofReal y)
  let I2 := fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, Real.exp (μ * y) * g (ENNReal.ofReal y)
  have hI1 : HasDerivAt I1 (-(Real.exp (-(μ * x)) * g (ENNReal.ofReal x))) x := by
    have hsplit : ∀ u : ℝ, I1 u = I1 0 - ∫ y in (0 : ℝ)..u,
        Real.exp (-(μ * y)) * g (ENNReal.ofReal y) := fun u ↦ by
      have h := intervalIntegral.integral_Ioi_sub_Ioi'
        (integrableOn_exp_neg_mul_halfLine hμ g 0) (integrableOn_exp_neg_mul_halfLine hμ g u)
      linarith
    have hcont : Continuous (fun y : ℝ ↦ Real.exp (-(μ * y)) * g (ENNReal.ofReal y)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        (g.continuous.comp ENNReal.continuous_ofReal)
    have hd := (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_sub (I1 0)
    exact hd.congr_of_eventuallyEq (Eventually.of_forall hsplit)
  have hI2 : HasDerivAt I2 (Real.exp (μ * x) * g (ENNReal.ofReal x)) x := by
    have hcont : Continuous (fun y : ℝ ↦ Real.exp (μ * y) * g (ENNReal.ofReal y)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (g.continuous.comp ENNReal.continuous_ofReal)
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hep : HasDerivAt (fun u : ℝ ↦ Real.exp (μ * u)) (μ * Real.exp (μ * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul μ).exp
  have hen : HasDerivAt (fun u : ℝ ↦ Real.exp (-(μ * u))) (-μ * Real.exp (-(μ * x))) x :=
    hasDerivAt_exp_neg_mul_aux μ x
  have hexp1 : Real.exp (μ * x) * (Real.exp (-(μ * x)) * g (ENNReal.ofReal x)) =
      g (ENNReal.ofReal x) := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hexp2 : Real.exp (-(μ * x)) * (Real.exp (μ * x) * g (ENNReal.ofReal x)) =
      g (ENNReal.ofReal x) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hsq : μ * μ = lam := Real.mul_self_sqrt hlam.le
  refine ⟨?_, ?_⟩
  · have h1 := (hen.const_mul D).fun_add
      (((hep.fun_mul hI1).fun_add (hen.fun_mul hI2)).const_mul (2 * μ)⁻¹)
    refine h1.congr_deriv ?_
    rw [halfLineGreenDeriv]
    simp only [show Real.sqrt lam = μ from rfl]
    rw [mul_neg (Real.exp (μ * x)), hexp1, hexp2]
    field_simp [hμ.ne']
    ring
  · have h2 := (hen.const_mul (-μ * D)).fun_add
      (((hep.fun_mul hI1).fun_sub (hen.fun_mul hI2)).const_mul (1 / 2 : ℝ))
    refine h2.congr_deriv ?_
    rw [halfLineGreenFun]
    simp only [show Real.sqrt lam = μ from rfl]
    rw [mul_neg (Real.exp (μ * x)), hexp1, hexp2, ← hsq]
    field_simp [hμ.ne']
    ring

/-- `halfLineResolventFun hlam g D` belongs to $C^2([0, \infty])$ and solves
$\lambda f - f'' = g$. -/
theorem isHalfLineC2_halfLineResolventFun {lam : ℝ} (hlam : 0 < lam) (g : C(ℝ≥0∞, ℝ)) (D : ℝ) :
    IsHalfLineC2 (halfLineResolventFun hlam g D) := by
  have hEq := halfLineResolventFun_eqOn_green hlam g D
  refine isHalfLineC2_of_hasDerivWithinAt
    (df := halfLineGreenDeriv lam g D)
    (ddf := fun x ↦ lam * halfLineGreenFun lam g D x - g (ENNReal.ofReal x))
    (fun x hx ↦ (hasDerivAt_halfLineResolvent_green hlam g D x).1.hasDerivWithinAt.congr hEq
      (hEq hx))
    (fun x _ ↦ (hasDerivAt_halfLineResolvent_green hlam g D x).2.hasDerivWithinAt)
    (((continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_halfLineResolvent_green hlam g D x).1.continuousAt).const_mul lam).sub
      (g.continuous.comp ENNReal.continuous_ofReal)).continuousOn
    (l := 0) ?_
  have hf_lim : Tendsto (halfLineFun (halfLineResolventFun hlam g D)) atTop (𝓝 (g ⊤ / lam)) :=
    (tendsto_ennreal_atTop_iff_ofReal _ _).mp
      (halfLineResolventFun_top hlam g D ▸
        ((continuous_ennreal_iff _).mp (halfLineResolventFun hlam g D).continuous).2)
  have hg_lim : Tendsto (fun x : ℝ ↦ g (ENNReal.ofReal x)) atTop (𝓝 (g ⊤)) :=
    (tendsto_ennreal_atTop_iff_ofReal g (g ⊤)).mp ((continuous_ennreal_iff g).mp g.continuous).2
  have hfR_lim : Tendsto (halfLineGreenFun lam g D) atTop (𝓝 (g ⊤ / lam)) :=
    hf_lim.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; exact hEq hx)
  have hlim : Tendsto (fun x : ℝ ↦ lam * halfLineGreenFun lam g D x - g (ENNReal.ofReal x)) atTop
      (𝓝 (lam * (g ⊤ / lam) - g ⊤)) :=
    (hfR_lim.const_mul lam).sub hg_lim
  rwa [mul_div_cancel₀ _ hlam.ne', sub_self] at hlim

@[simp, grind =]
theorem halfLineDeriv_halfLineResolventFun_zero {lam : ℝ} (hlam : 0 < lam) (g : C(ℝ≥0∞, ℝ))
    (D : ℝ) :
    halfLineDeriv (halfLineResolventFun hlam g D) 0 =
      Real.sqrt lam * (halfLineResolventConst lam g - D) := by
  have hμ : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hEq := halfLineResolventFun_eqOn_green hlam g D
  have hd := ((hasDerivAt_halfLineResolvent_green hlam g D 0).1.hasDerivWithinAt.congr hEq
    (hEq le_rfl)).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  rw [halfLineDeriv_def, hd, halfLineGreenDeriv, halfLineResolventConst]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, one_mul, intervalIntegral.integral_same,
    sub_zero]
  field_simp [hμ.ne']
  ring

/-- `halfLineResolventFun hlam g D` solves `f'' = λ f - g` on `[0, ∞]`. -/
theorem halfLineLaplacian_halfLineResolventFun {lam : ℝ} (hlam : 0 < lam) (g : C(ℝ≥0∞, ℝ))
    (D : ℝ) :
    halfLineLaplacian (isHalfLineC2_halfLineResolventFun hlam g D) =
      lam • halfLineResolventFun hlam g D - g := by
  have hEq := halfLineResolventFun_eqOn_green hlam g D
  have hdf_eq : Set.EqOn (halfLineDeriv (halfLineResolventFun hlam g D))
      (halfLineGreenDeriv lam g D) (Ici 0) :=
    fun x hx ↦ ((hasDerivAt_halfLineResolvent_green hlam g D x).1.hasDerivWithinAt.congr hEq
      (hEq hx)).derivWithin (uniqueDiffOn_Ici 0 x hx)
  refine halfLineLaplacian_eq (isHalfLineC2_halfLineResolventFun hlam g D) fun x hx ↦ ?_
  have hd2 := ((hasDerivAt_halfLineResolvent_green hlam g D x).2.hasDerivWithinAt.congr hdf_eq
    (hdf_eq hx)).derivWithin (uniqueDiffOn_Ici 0 x hx)
  rw [halfLineSecondDeriv_def, hd2, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
  change lam * halfLineGreenFun lam g D x - g (ENNReal.ofReal x) =
    lam * halfLineFun (halfLineResolventFun hlam g D) x - g (ENNReal.ofReal x)
  rw [hEq hx]

/-- Finite-limit characterization (`\eqref{tgt:7}`): `halfLineResolventExpr lam g C D` has a finite
limit as `x → ∞` if and only if `C = halfLineResolventConst lam g`. -/
theorem tendsto_halfLineResolventExpr_atTop_iff {lam : ℝ} (hlam : 0 < lam) (g : C(ℝ≥0∞, ℝ))
    (C D : ℝ) :
    (∃ l : ℝ, Tendsto (halfLineResolventExpr lam g C D) atTop (𝓝 l)) ↔
      C = halfLineResolventConst lam g := by
  have hbase : Tendsto (halfLineResolventExpr lam g (halfLineResolventConst lam g) D) atTop
      (𝓝 (g ⊤ / lam)) := by
    have ht := (tendsto_ennreal_atTop_iff_ofReal (halfLineResolventFun hlam g D) (g ⊤ / lam)).mp
      (halfLineResolventFun_top hlam g D ▸
        ((continuous_ennreal_iff _).mp (halfLineResolventFun hlam g D).continuous).2)
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact halfLineResolventFun_ofReal hlam g D hx
  refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun hC ↦ ⟨g ⊤ / lam, hC ▸ hbase⟩⟩
  have hdiff : Tendsto (fun x : ℝ ↦ (C - halfLineResolventConst lam g) *
      Real.exp (Real.sqrt lam * x)) atTop (𝓝 (l - g ⊤ / lam)) := by
    refine (hl.sub hbase).congr fun x ↦ ?_
    simp only [halfLineResolventExpr]; ring
  have hexp_inv : Tendsto (fun x : ℝ ↦ Real.exp (-(Real.sqrt lam * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr hlam) tendsto_id))
  have hmul := hdiff.mul hexp_inv
  rw [mul_zero] at hmul
  have hconst : Tendsto (fun _ : ℝ ↦ C - halfLineResolventConst lam g) atTop (𝓝 0) :=
    hmul.congr fun x ↦ by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst)

end HalfLineResolvent

/-! ### 2. Stone–Weierstrass density with prescribed boundary data at `0` -/

section Density

/-- Subalgebra of `C(ℝ≥0∞, ℝ)` formed by `IsHalfLineC2` functions. -/
private def halfLineC2Subalgebra : Subalgebra ℝ C(ℝ≥0∞, ℝ) where
  carrier := {f : C(ℝ≥0∞, ℝ) | IsHalfLineC2 f}
  mul_mem' hf hg := isHalfLineC2_mul hf hg
  one_mem' := isHalfLineC2_const 1
  add_mem' hf hg := isHalfLineC2_add hf hg
  zero_mem' := isHalfLineC2_zero
  algebraMap_mem' r := isHalfLineC2_const r

private lemma expDecayMap_one_injective : Function.Injective (expDecayMap 1 one_pos) := by
  intro x y hxy
  cases x with
  | top =>
      cases y with
      | top => rfl
      | coe b =>
          have hb : expDecayMap 1 one_pos (b : ℝ≥0∞) = Real.exp (-(1 * (b : ℝ))) := by
            simpa [ENNReal.ofReal_coe_nnreal] using expDecayMap_ofReal one_pos b.coe_nonneg
          rw [expDecayMap_top, hb] at hxy
          exact absurd hxy.symm (Real.exp_pos _).ne'
  | coe a =>
      cases y with
      | top =>
          have ha : expDecayMap 1 one_pos (a : ℝ≥0∞) = Real.exp (-(1 * (a : ℝ))) := by
            simpa [ENNReal.ofReal_coe_nnreal] using expDecayMap_ofReal one_pos a.coe_nonneg
          rw [expDecayMap_top, ha] at hxy
          exact absurd hxy (Real.exp_pos _).ne'
      | coe b =>
          have ha : expDecayMap 1 one_pos (a : ℝ≥0∞) = Real.exp (-(1 * (a : ℝ))) := by
            simpa [ENNReal.ofReal_coe_nnreal] using expDecayMap_ofReal one_pos a.coe_nonneg
          have hb : expDecayMap 1 one_pos (b : ℝ≥0∞) = Real.exp (-(1 * (b : ℝ))) := by
            simpa [ENNReal.ofReal_coe_nnreal] using expDecayMap_ofReal one_pos b.coe_nonneg
          rw [ha, hb] at hxy
          have hab : (a : ℝ) = (b : ℝ) := by linarith [Real.exp_injective hxy]
          exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (NNReal.eq hab)

private lemma dense_isHalfLineC2 : Dense {f : C(ℝ≥0∞, ℝ) | IsHalfLineC2 f} := by
  have hsep : halfLineC2Subalgebra.SeparatesPoints := by
    intro x y hxy
    refine ⟨expDecayMap 1 one_pos, ⟨expDecayMap 1 one_pos, isHalfLineC2_expDecayMap one_pos, rfl⟩,
      fun h ↦ hxy (expDecayMap_one_injective h)⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    halfLineC2Subalgebra hsep
  intro f
  have hf : f ∈ halfLineC2Subalgebra.topologicalClosure := htop ▸ trivial
  exact hf

/-- **Boundary-prescribing density in `C(ℝ≥0∞, ℝ)`**: every `f : C(ℝ≥0∞, ℝ)` can be uniformly
approximated within `ε > 0` by an `IsHalfLineC2` function `h` matching `h 0 = f 0`,
`h'(0) = v`, and `h''(0) = w`. -/
theorem exists_isHalfLineC2_approx_boundary (f : C(ℝ≥0∞, ℝ)) (v w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : C(ℝ≥0∞, ℝ), IsHalfLineC2 h ∧ h 0 = f 0 ∧
      halfLineDeriv h 0 = v ∧ halfLineSecondDeriv h 0 = w ∧ ‖h - f‖ < ε := by
  obtain ⟨p, hp_dist, hp_c2⟩ := Metric.dense_iff.mp dense_isHalfLineC2 f (ε / 4) (by linarith)
  rw [Metric.mem_ball, dist_eq_norm] at hp_dist
  let p₁ : C(ℝ≥0∞, ℝ) := p + ContinuousMap.const ℝ≥0∞ (f 0 - p 0)
  have hp₁_c2 : IsHalfLineC2 p₁ := isHalfLineC2_add hp_c2 (isHalfLineC2_const _)
  have hp₁_0 : p₁ 0 = f 0 := by simp [p₁]
  have hp₁_norm : ‖p₁ - f‖ < ε / 2 := by
    have h0 : |f 0 - p 0| < ε / 4 := by
      have hle := (p - f).norm_coe_le_norm 0
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hle
      exact hle.trans_lt hp_dist
    have hsplit : p₁ - f = (p - f) + ContinuousMap.const ℝ≥0∞ (f 0 - p 0) := by
      ext x; simp [p₁]; ring
    have hconst_norm : ‖ContinuousMap.const ℝ≥0∞ (f 0 - p 0)‖ ≤ |f 0 - p 0| := by
      rw [ContinuousMap.norm_le _ (abs_nonneg _)]
      intro x; simp
    calc ‖p₁ - f‖ ≤ ‖p - f‖ + ‖ContinuousMap.const ℝ≥0∞ (f 0 - p 0)‖ := by
            rw [hsplit]; exact norm_add_le _ _
      _ < ε / 4 + ε / 4 := add_lt_add hp_dist (hconst_norm.trans_lt h0)
      _ = ε / 2 := by ring
  set Δ₁ : ℝ := v - halfLineDeriv p₁ 0
  set Δ₂ : ℝ := w - halfLineSecondDeriv p₁ 0
  set M : ℝ := max 1 (2 * (8 * |Δ₁| + 2 * |Δ₂| + 1) / ε)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := zero_lt_one.trans_le hM1
  have hM2 : 0 < 2 * M := by linarith
  have hM3 : 0 < 3 * M := by linarith
  set α : ℝ := 5 * Δ₁ / (2 * M) + Δ₂ / (2 * M ^ 2)
  set β : ℝ := -(4 * Δ₁ / M) - Δ₂ / M ^ 2
  set γ : ℝ := 3 * Δ₁ / (2 * M) + Δ₂ / (2 * M ^ 2)
  let e1 := expDecayMap M hM
  let e2 := expDecayMap (2 * M) hM2
  let e3 := expDecayMap (3 * M) hM3
  let bump : C(ℝ≥0∞, ℝ) := α • e1 + β • e2 + γ • e3
  have hbump_c2 : IsHalfLineC2 bump :=
    isHalfLineC2_add (isHalfLineC2_add (isHalfLineC2_smul (isHalfLineC2_expDecayMap hM) α)
      (isHalfLineC2_smul (isHalfLineC2_expDecayMap hM2) β))
      (isHalfLineC2_smul (isHalfLineC2_expDecayMap hM3) γ)
  have hbump_0 : bump 0 = 0 := by
    simp only [bump, e1, e2, e3, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      expDecayMap_zero, mul_one, α, β, γ]
    field_simp [hM.ne']; ring
  have hbump_d1 : halfLineDeriv bump 0 = Δ₁ := by
    have ha := halfLineDeriv_add
      (isHalfLineC2_add (isHalfLineC2_smul (isHalfLineC2_expDecayMap hM) α)
        (isHalfLineC2_smul (isHalfLineC2_expDecayMap hM2) β))
      (isHalfLineC2_smul (isHalfLineC2_expDecayMap hM3) γ) le_rfl
    have hb := halfLineDeriv_add (isHalfLineC2_smul (isHalfLineC2_expDecayMap hM) α)
      (isHalfLineC2_smul (isHalfLineC2_expDecayMap hM2) β) le_rfl
    rw [ha, hb, halfLineDeriv_smul (isHalfLineC2_expDecayMap hM) α le_rfl,
      halfLineDeriv_smul (isHalfLineC2_expDecayMap hM2) β le_rfl,
      halfLineDeriv_smul (isHalfLineC2_expDecayMap hM3) γ le_rfl,
      halfLineDeriv_expDecayMap hM le_rfl, halfLineDeriv_expDecayMap hM2 le_rfl,
      halfLineDeriv_expDecayMap hM3 le_rfl]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, α, β, γ]
    field_simp [hM.ne']; ring
  have hbump_d2 : halfLineSecondDeriv bump 0 = Δ₂ := by
    have ha := halfLineSecondDeriv_add
      (isHalfLineC2_add (isHalfLineC2_smul (isHalfLineC2_expDecayMap hM) α)
        (isHalfLineC2_smul (isHalfLineC2_expDecayMap hM2) β))
      (isHalfLineC2_smul (isHalfLineC2_expDecayMap hM3) γ) le_rfl
    have hb := halfLineSecondDeriv_add (isHalfLineC2_smul (isHalfLineC2_expDecayMap hM) α)
      (isHalfLineC2_smul (isHalfLineC2_expDecayMap hM2) β) le_rfl
    rw [ha, hb, halfLineSecondDeriv_smul (isHalfLineC2_expDecayMap hM) α le_rfl,
      halfLineSecondDeriv_smul (isHalfLineC2_expDecayMap hM2) β le_rfl,
      halfLineSecondDeriv_smul (isHalfLineC2_expDecayMap hM3) γ le_rfl,
      halfLineSecondDeriv_expDecayMap hM le_rfl, halfLineSecondDeriv_expDecayMap hM2 le_rfl,
      halfLineSecondDeriv_expDecayMap hM3 le_rfl]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, α, β, γ]
    field_simp [hM.ne']; ring
  have hbump_norm : ‖bump‖ < ε / 2 := by
    have hM_le_sq : M ≤ M ^ 2 := by nlinarith
    have hinv_sq : (M ^ 2)⁻¹ ≤ M⁻¹ := inv_anti₀ hM hM_le_sq
    have hα : |α| ≤ (5 / 2) * |Δ₁| * M⁻¹ + (1 / 2) * |Δ₂| * M⁻¹ := by
      calc |α| ≤ |5 * Δ₁ / (2 * M)| + |Δ₂ / (2 * M ^ 2)| := abs_add_le _ _
        _ = (5 / 2) * |Δ₁| * M⁻¹ + (1 / 2) * |Δ₂| * (M ^ 2)⁻¹ := by
            rw [abs_div, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
              abs_of_pos hM2, abs_of_pos (by positivity : (0 : ℝ) < 2 * M ^ 2)]
            ring
        _ ≤ (5 / 2) * |Δ₁| * M⁻¹ + (1 / 2) * |Δ₂| * M⁻¹ := by gcongr
    have hβ : |β| ≤ 4 * |Δ₁| * M⁻¹ + |Δ₂| * M⁻¹ := by
      calc |β| ≤ |-(4 * Δ₁ / M)| + |Δ₂ / M ^ 2| := abs_sub _ _
        _ = 4 * |Δ₁| * M⁻¹ + |Δ₂| * (M ^ 2)⁻¹ := by
            rw [abs_neg, abs_div, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_of_pos hM, abs_of_pos (sq_pos_of_pos hM)]
            ring
        _ ≤ 4 * |Δ₁| * M⁻¹ + |Δ₂| * M⁻¹ := by gcongr
    have hγ : |γ| ≤ (3 / 2) * |Δ₁| * M⁻¹ + (1 / 2) * |Δ₂| * M⁻¹ := by
      calc |γ| ≤ |3 * Δ₁ / (2 * M)| + |Δ₂ / (2 * M ^ 2)| := abs_add_le _ _
        _ = (3 / 2) * |Δ₁| * M⁻¹ + (1 / 2) * |Δ₂| * (M ^ 2)⁻¹ := by
            rw [abs_div, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
              abs_of_pos hM2, abs_of_pos (by positivity : (0 : ℝ) < 2 * M ^ 2)]
            ring
        _ ≤ (3 / 2) * |Δ₁| * M⁻¹ + (1 / 2) * |Δ₂| * M⁻¹ := by gcongr
    have hle_sum : ‖bump‖ ≤ |α| + |β| + |γ| := by
      calc ‖bump‖ ≤ ‖α • e1 + β • e2‖ + ‖γ • e3‖ := norm_add_le _ _
        _ ≤ ‖α • e1‖ + ‖β • e2‖ + ‖γ • e3‖ := by linarith [norm_add_le (α • e1) (β • e2)]
        _ ≤ |α| + |β| + |γ| := by
            have h1 : ‖α • e1‖ ≤ |α| := by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg _) (norm_expDecayMap_le hM)
            have h2 : ‖β • e2‖ ≤ |β| := by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg _) (norm_expDecayMap_le hM2)
            have h3 : ‖γ • e3‖ ≤ |γ| := by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg _) (norm_expDecayMap_le hM3)
            linarith
    have hbound : (8 * |Δ₁| + 2 * |Δ₂|) * M⁻¹ < ε / 2 := by
      have hM_ge : 2 * (8 * |Δ₁| + 2 * |Δ₂| + 1) / ε ≤ M := le_max_right _ _
      rw [div_le_iff₀ hε] at hM_ge
      have h1 : (8 * |Δ₁| + 2 * |Δ₂|) < (ε / 2) * M := by linarith
      exact (mul_inv_lt_iff₀ hM).mpr h1
    linarith
  refine ⟨p₁ + bump, isHalfLineC2_add hp₁_c2 hbump_c2, ?_, ?_, ?_, ?_⟩
  · simp [hp₁_0, hbump_0]
  · rw [halfLineDeriv_add hp₁_c2 hbump_c2 le_rfl, hbump_d1]; ring
  · rw [halfLineSecondDeriv_add hp₁_c2 hbump_c2 le_rfl, hbump_d2]; ring
  · calc ‖p₁ + bump - f‖ = ‖(p₁ - f) + bump‖ := by congr 1; abel
      _ ≤ ‖p₁ - f‖ + ‖bump‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hp₁_norm hbump_norm
      _ = ε := by ring

end Density

end Papers.arxiv_2406_16800
