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

public import Papers.arxiv_2406_16800.WalshCosine
public import Papers.arxiv_2406_16800.SemigroupConvergence

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Extended Walsh Non-Sticky Semigroup on $C(S_k)$

Formalization of the extension $\{e^{t A^{\mathrm{sp}}_{0,\alpha}}, t \ge 0\}$ of Walsh's
non-sticky spider semigroup from $C(K_{1,k})$ ($\mathfrak{F}_k^0$) to the full ambient space
$C(S_k)$ ($\mathfrak{F}_k$) discussed after Theorem `\label{coo:thm1}` (Section 4.1, line 592) of
Bobrowski–Ratajczyk (`arXiv:2406.16800`):

1. **Dirichlet half-line heat semigroup (`dirichletHalfLineOp`)**: contraction operators
   $(D_t)_{t > 0}$ on $C([0,\infty])$ with Dirichlet condition $D_t g(0) = 0$, bridged to
   `walshF0Semigroup` on the null-projection subspace $\{h \in \mathfrak{F}_k^0 \mid \Pi h = 0\}$
   and shown via odd-extension cutoffs to satisfy $D_{t_1 + t_2} = D_{t_1} D_{t_2}$ and strong
   continuity on $(0, \infty)$.
2. **Extended Walsh semigroup (`walshExtendedOp`, `walshExtendedSemigroupOnRay`)**: operator family
   on $\mathfrak{F}_k$ and $C(S_k)$ decomposing $f = \Pi f + (f - \Pi f)$ into Walsh's spider
   semigroup on $\mathfrak{F}_k^0$ plus the Dirichlet heat semigroup, mapping into
   $\mathfrak{F}_k^0$ (resp. $C(K_{1,k})$) for $t > 0$, extending `walshF0Semigroup` and
   `walshSemigroup`, satisfying the semigroup law on $[0, \infty)$, strong continuity on $(0,
   \infty)$, and right-continuity at $t = 0^+$ if and only if $f \in \mathfrak{F}_k^0$ (resp.
   $C(K_{1,k})$).
3. **Non-vacuity witness**: explicit asymmetric 3-ray realization exhibiting semigroup composition,
   state-space extension, and jump discontinuity at $t = 0^+$ outside $C(K_{1,3})$.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2406.16800»`:

* `dirichletKernel`, `dirichletKernel_nonneg`, `dirichletHalfLineFun`, `dirichletHalfLineOp`,
  `dirichletHalfLineOp_ofReal`, `dirichletHalfLineOp_zero`, `dirichletHalfLineOp_top`,
  `norm_dirichletHalfLineOp_le`, `dirichletHalfLineOp_nonneg`, `dirichletHalfLineOp_add`,
  `continuousOn_dirichletHalfLineOp`.
* `walshProjToF0`, `walshExtendedOp`, `walshExtendedOp_of_nonpos`, `walshExtendedOp_zero`,
  `walshExtendedOp_of_pos`, `walshExtendedOp_mem_F0Submodule`, `walshExtendedOp_coe_F0Submodule`,
  `norm_walshExtendedOp_le`, `walshExtendedOp_add`, `continuousOn_walshExtendedOp`,
  `tendsto_walshExtendedOp_nhdsGT_zero_iff`.
* `walshExtendedSemigroupOnRay`, `walshExtendedSemigroupOnRay_mem_starGraphSubmodule`,
  `walshExtendedSemigroupOnRay_starGraphToRayContinuous`, `walshExtendedSemigroupOnRay_add`,
  `continuousOn_walshExtendedSemigroupOnRay`,
  `tendsto_walshExtendedSemigroupOnRay_nhdsGT_zero_iff`,
  `exists_extendedWalshSemigroup_witness_fin_three`.

## Source correspondence

`fromsotows.tex` (`arXiv:2406.16800`):
* Section 4.1, elaboration of Theorem `\label{coo:thm1}` (line 592): `dirichletHalfLineOp`,
  `walshExtendedOp`, `walshExtendedSemigroupOnRay`, `walshExtendedOp_coe_F0Submodule`,
  `walshExtendedOp_add`, `continuousOn_walshExtendedOp`,
  `tendsto_walshExtendedOp_nhdsGT_zero_iff`.

-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2406_16800
open Filter Finset MeasureTheory Semigroups Set TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2406_16800

/-! ### 1. Dirichlet half-line heat kernel and semigroup `dirichletHalfLineOp` -/

section DirichletHalfLine

private lemma continuous_weierstrassKernel {t : ℝ} : Continuous (weierstrassKernel t) := by
  rw [show weierstrassKernel t =
      fun s ↦ (2 * Real.sqrt (Real.pi * t))⁻¹ * Real.exp (-(s ^ 2 / (4 * t))) from
    funext (weierstrassKernel_def t)]
  fun_prop

/-- Half-line Dirichlet heat kernel `p_t^D(x, y) = K_t(y - x) - K_t(y + x)`. -/
def dirichletKernel (t x y : ℝ) : ℝ :=
  weierstrassKernel t (y - x) - weierstrassKernel t (y + x)

/-- Definitional expansion of `dirichletKernel`. -/
theorem dirichletKernel_def (t x y : ℝ) :
    dirichletKernel t x y = weierstrassKernel t (y - x) - weierstrassKernel t (y + x) :=
  rfl

/-- At `x = 0`, `dirichletKernel t 0 y = 0`. -/
@[simp, grind =]
theorem dirichletKernel_zero_left (t y : ℝ) : dirichletKernel t 0 y = 0 := by
  simp [dirichletKernel]

/-- Nonnegativity of `dirichletKernel t x y` for `t > 0`, `x ≥ 0`, `y ≥ 0`. -/
theorem dirichletKernel_nonneg {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ dirichletKernel t x y := by
  rw [dirichletKernel, sub_nonneg, weierstrassKernel_def, weierstrassKernel_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : (y - x) ^ 2 ≤ (y + x) ^ 2 := by nlinarith
  exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))

/-- Upper bound `dirichletKernel t x y ≤ weierstrassKernel t (y - x)` for `t > 0`. -/
theorem dirichletKernel_le_weierstrassKernel {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    dirichletKernel t x y ≤ weierstrassKernel t (y - x) := by
  rw [dirichletKernel, sub_le_self_iff]
  exact weierstrassKernel_nonneg ht (y + x)

/-- Absolute bound `|dirichletKernel t x y| ≤ weierstrassKernel t (y - x) + weierstrassKernel t
(y + x)` for `t > 0`. -/
theorem abs_dirichletKernel_le {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    |dirichletKernel t x y| ≤ weierstrassKernel t (y - x) + weierstrassKernel t (y + x) := by
  rw [dirichletKernel]
  refine (abs_sub _ _).trans_eq ?_
  rw [abs_of_nonneg (weierstrassKernel_nonneg ht (y - x)),
    abs_of_nonneg (weierstrassKernel_nonneg ht (y + x))]

/-- Integrability on `(0, ∞)` of `y ↦ dirichletKernel t x y` for `t > 0`. -/
theorem integrableOn_dirichletKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ dirichletKernel t x y) (Set.Ioi 0) :=
  (((integrable_weierstrassKernel ht).comp_sub_right x).sub
    ((integrable_weierstrassKernel ht).comp_add_right x)).integrableOn

/-- `L¹(0, ∞)` mass bound `∫ y in Ioi 0, dirichletKernel t x y ≤ 1` for `t > 0`. -/
theorem integral_dirichletKernel_le_one {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), dirichletKernel t x y ≤ 1 := by
  have hint_shift : Integrable (fun y : ℝ ↦ weierstrassKernel t (y - x)) :=
    (integrable_weierstrassKernel ht).comp_sub_right x
  calc ∫ y in Set.Ioi (0 : ℝ), dirichletKernel t x y
      ≤ ∫ y in Set.Ioi (0 : ℝ), weierstrassKernel t (y - x) :=
        MeasureTheory.setIntegral_mono_on (integrableOn_dirichletKernel ht x)
          hint_shift.integrableOn measurableSet_Ioi
          (fun y _ ↦ dirichletKernel_le_weierstrassKernel ht x y)
    _ ≤ ∫ y : ℝ, weierstrassKernel t (y - x) :=
        MeasureTheory.setIntegral_le_integral hint_shift
          (ae_of_all _ fun y ↦ weierstrassKernel_nonneg ht (y - x))
    _ = 1 := by
        rw [MeasureTheory.integral_sub_right_eq_self (weierstrassKernel t) x,
          integral_weierstrassKernel ht]

/-- Real-variable Dirichlet heat transform `x ↦ ∫_{Ioi 0} p_t^D(x, y) g(y) dy`. -/
def dirichletHalfLineFun (t : ℝ) (g : C(ℝ≥0∞, ℝ)) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), dirichletKernel t x y * g (ENNReal.ofReal y)

/-- Definitional expansion of `dirichletHalfLineFun`. -/
theorem dirichletHalfLineFun_def (t : ℝ) (g : C(ℝ≥0∞, ℝ)) (x : ℝ) :
    dirichletHalfLineFun t g x =
      ∫ y in Set.Ioi (0 : ℝ), dirichletKernel t x y * g (ENNReal.ofReal y) :=
  rfl

/-- Vanishing at `x = 0`: `dirichletHalfLineFun t g 0 = 0`. -/
@[simp, grind =]
theorem dirichletHalfLineFun_zero (t : ℝ) (g : C(ℝ≥0∞, ℝ)) :
    dirichletHalfLineFun t g 0 = 0 := by
  simp [dirichletHalfLineFun]

private lemma integrableOn_dirichletHalfLine_integrand {t : ℝ} (ht : 0 < t) (g : C(ℝ≥0∞, ℝ))
    (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ dirichletKernel t x y * g (ENNReal.ofReal y)) (Set.Ioi 0) := by
  have hcont : Continuous (fun y : ℝ ↦ dirichletKernel t x y * g (ENNReal.ofReal y)) :=
    ((continuous_weierstrassKernel.comp (continuous_id.sub continuous_const)).sub
      (continuous_weierstrassKernel.comp (continuous_id.add continuous_const))).mul
      (g.continuous.comp ENNReal.continuous_ofReal)
  refine ((integrableOn_dirichletKernel ht x).norm.mul_const ‖g‖).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (abs_nonneg _)

/-- Contraction bound `|dirichletHalfLineFun t g x| ≤ ‖g‖` for `t > 0`, `x ≥ 0`. -/
theorem abs_dirichletHalfLineFun_le {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (g : C(ℝ≥0∞, ℝ)) :
    |dirichletHalfLineFun t g x| ≤ ‖g‖ := by
  calc |dirichletHalfLineFun t g x|
      ≤ ∫ y in Set.Ioi (0 : ℝ), |dirichletKernel t x y * g (ENNReal.ofReal y)| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ y in Set.Ioi (0 : ℝ), dirichletKernel t x y * ‖g‖ := by
        refine MeasureTheory.setIntegral_mono_on
          (integrableOn_dirichletHalfLine_integrand ht g x).norm
          ((integrableOn_dirichletKernel ht x).mul_const ‖g‖) measurableSet_Ioi
          fun y hy ↦ ?_
        rw [abs_mul, abs_of_nonneg (dirichletKernel_nonneg ht hx (le_of_lt hy))]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _)
          (dirichletKernel_nonneg ht hx (le_of_lt hy))
    _ = (∫ y in Set.Ioi (0 : ℝ), dirichletKernel t x y) * ‖g‖ :=
        MeasureTheory.integral_mul_const _ _
    _ ≤ 1 * ‖g‖ :=
        mul_le_mul_of_nonneg_right (integral_dirichletKernel_le_one ht x) (norm_nonneg g)
    _ = ‖g‖ := one_mul _

private lemma weierstrassKernel_quadratic_dom {t : ℝ} (ht : 0 < t) (R : ℝ)
    {s x y : ℝ} (hx : |x| ≤ R) (hs : s = y - x ∨ s = y + x) :
    weierstrassKernel t s ≤
      Real.sqrt 2 * Real.exp (R ^ 2 / (4 * t)) * weierstrassKernel (2 * t) y := by
  have hx2 : x ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_abs x, abs_nonneg x]
  have hs2 : y ^ 2 / 2 - x ^ 2 ≤ s ^ 2 := by
    rcases hs with rfl | rfl
    · nlinarith [sq_nonneg (y - 2 * x)]
    · nlinarith [sq_nonneg (y + 2 * x)]
  have hexp : -(s ^ 2 / (4 * t)) ≤ R ^ 2 / (4 * t) - y ^ 2 / (4 * (2 * t)) := by
    have hdiv : -(s ^ 2 / (4 * t)) ≤ -((y ^ 2 / 2 - x ^ 2) / (4 * t)) :=
      neg_le_neg (div_le_div_of_nonneg_right hs2 (by positivity))
    linarith [show -((y ^ 2 / 2 - x ^ 2) / (4 * t)) =
      x ^ 2 / (4 * t) - y ^ 2 / (4 * (2 * t)) by ring,
      div_le_div_of_nonneg_right hx2 (by positivity : 0 ≤ 4 * t)]
  have hsqrt : Real.sqrt (Real.pi * (2 * t)) = Real.sqrt 2 * Real.sqrt (Real.pi * t) := by
    rw [show Real.pi * (2 * t) = 2 * (Real.pi * t) by ring,
      Real.sqrt_mul (by norm_num)]
  have hsqrt_inv : (2 * Real.sqrt (Real.pi * t))⁻¹ =
      Real.sqrt 2 * (2 * Real.sqrt (Real.pi * (2 * t)))⁻¹ := by
    rw [hsqrt]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsqpt : Real.sqrt (Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne'
    field_simp [hsq2, hsqpt]
  rw [weierstrassKernel_def, weierstrassKernel_def, hsqrt_inv]
  have he : Real.exp (-(s ^ 2 / (4 * t))) ≤
      Real.exp (R ^ 2 / (4 * t)) * Real.exp (-(y ^ 2 / (4 * (2 * t)))) := by
    rw [← Real.exp_add, ← sub_eq_add_neg]
    exact Real.exp_le_exp.mpr hexp
  calc Real.sqrt 2 * (2 * Real.sqrt (Real.pi * (2 * t)))⁻¹ * Real.exp (-(s ^ 2 / (4 * t)))
      ≤ Real.sqrt 2 * (2 * Real.sqrt (Real.pi * (2 * t)))⁻¹ *
          (Real.exp (R ^ 2 / (4 * t)) * Real.exp (-(y ^ 2 / (4 * (2 * t))))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = Real.sqrt 2 * Real.exp (R ^ 2 / (4 * t)) *
          ((2 * Real.sqrt (Real.pi * (2 * t)))⁻¹ * Real.exp (-(y ^ 2 / (4 * (2 * t))))) := by
        ring

/-- Continuity of `x ↦ dirichletHalfLineFun t g x` on `ℝ` for every `t > 0`. -/
theorem continuous_dirichletHalfLineFun {t : ℝ} (ht : 0 < t) (g : C(ℝ≥0∞, ℝ)) :
    Continuous (dirichletHalfLineFun t g) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set R : ℝ := |x₀| + 1
  set C : ℝ := 2 * (Real.sqrt 2 * Real.exp (R ^ 2 / (4 * t))) * ‖g‖
  let bound : ℝ → ℝ := fun y ↦ C * weierstrassKernel (2 * t) y
  refine MeasureTheory.continuousAt_of_dominated (x₀ := x₀) (bound := bound)
    (μ := volume.restrict (Set.Ioi 0)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun x ↦ Continuous.aestronglyMeasurable ?_
    exact (((continuous_weierstrassKernel.comp (continuous_id.sub continuous_const)).sub
      (continuous_weierstrassKernel.comp (continuous_id.add continuous_const))).mul
      (g.continuous.comp ENNReal.continuous_ofReal))
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    refine ae_of_all _ fun y ↦ ?_
    have hx_le : |x| ≤ R := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      linarith [abs_sub_abs_le_abs_sub x x₀]
    have h1 := weierstrassKernel_quadratic_dom ht R hx_le (s := y - x) (Or.inl rfl)
    have h2 := weierstrassKernel_quadratic_dom ht R hx_le (s := y + x) (Or.inr rfl)
    have hkn : 0 ≤ weierstrassKernel t (y - x) + weierstrassKernel t (y + x) :=
      add_nonneg (weierstrassKernel_nonneg ht _) (weierstrassKernel_nonneg ht _)
    rw [Real.norm_eq_abs, abs_mul]
    calc |dirichletKernel t x y| * |g (ENNReal.ofReal y)|
        ≤ (weierstrassKernel t (y - x) + weierstrassKernel t (y + x)) * ‖g‖ :=
          mul_le_mul (abs_dirichletKernel_le ht x y) (g.norm_coe_le_norm _) (abs_nonneg _) hkn
      _ ≤ (2 * (Real.sqrt 2 * Real.exp (R ^ 2 / (4 * t)) * weierstrassKernel (2 * t) y)) *
            ‖g‖ := by
          gcongr; linarith
      _ = bound y := by dsimp only [bound, C]; ring
  · exact ((integrable_weierstrassKernel (by positivity : 0 < 2 * t)).const_mul C).integrableOn
  · refine ae_of_all _ fun y ↦ Continuous.continuousAt ?_
    exact (((continuous_weierstrassKernel.comp (continuous_const.sub continuous_id)).sub
      (continuous_weierstrassKernel.comp (continuous_const.add continuous_id))).mul
      continuous_const)

/-- Asymptotic limit `lim_{x → ∞} dirichletHalfLineFun t g x = g ⊤` for `t > 0`. -/
theorem tendsto_dirichletHalfLineFun_atTop {t : ℝ} (ht : 0 < t) (g : C(ℝ≥0∞, ℝ)) :
    Tendsto (dirichletHalfLineFun t g) atTop (𝓝 (g ⊤)) := by
  let I₁ : ℝ → ℝ := fun x ↦
    ∫ y in Set.Ioi (0 : ℝ), weierstrassKernel t (y - x) * g (ENNReal.ofReal y)
  let I₂ : ℝ → ℝ := fun x ↦
    ∫ y in Set.Ioi (0 : ℝ), weierstrassKernel t (y + x) * g (ENNReal.ofReal y)
  have hsplit : ∀ x : ℝ, dirichletHalfLineFun t g x = I₁ x - I₂ x := fun x ↦ by
    have h1 : IntegrableOn (fun y : ℝ ↦ weierstrassKernel t (y - x) * g (ENNReal.ofReal y))
        (Set.Ioi 0) := by
      have hcont : Continuous (fun y : ℝ ↦ weierstrassKernel t (y - x) * g (ENNReal.ofReal y)) :=
        (continuous_weierstrassKernel.comp (continuous_id.sub continuous_const)).mul
          (g.continuous.comp ENNReal.continuous_ofReal)
      refine (((integrable_weierstrassKernel ht).comp_sub_right x).integrableOn.mul_const ‖g‖
        ).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weierstrassKernel_nonneg ht _)]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (weierstrassKernel_nonneg ht _)
    have h2 : IntegrableOn (fun y : ℝ ↦ weierstrassKernel t (y + x) * g (ENNReal.ofReal y))
        (Set.Ioi 0) := by
      have hcont : Continuous (fun y : ℝ ↦ weierstrassKernel t (y + x) * g (ENNReal.ofReal y)) :=
        (continuous_weierstrassKernel.comp (continuous_id.add continuous_const)).mul
          (g.continuous.comp ENNReal.continuous_ofReal)
      refine (((integrable_weierstrassKernel ht).comp_add_right x).integrableOn.mul_const ‖g‖
        ).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weierstrassKernel_nonneg ht _)]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (weierstrassKernel_nonneg ht _)
    rw [dirichletHalfLineFun, ← MeasureTheory.integral_sub h1 h2]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
      simp [dirichletKernel, sub_mul]
  have hglim : Tendsto (fun y : ℝ ↦ g (ENNReal.ofReal y)) atTop (𝓝 (g ⊤)) :=
    (tendsto_ennreal_atTop_iff_ofReal g (g ⊤)).mp ((continuous_ennreal_iff g).mp g.continuous).2
  have hI₁ : Tendsto I₁ atTop (𝓝 (g ⊤)) := by
    have hrew : ∀ x : ℝ, I₁ x = ∫ u : ℝ,
        Set.indicator (Set.Ioi (-x))
          (fun u ↦ weierstrassKernel t u * g (ENNReal.ofReal (x + u))) u := fun x ↦ by
      dsimp only [I₁]
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
      have hind : ∀ y : ℝ,
          Set.indicator (Set.Ioi (0 : ℝ))
            (fun y ↦ weierstrassKernel t (y - x) * g (ENNReal.ofReal y)) y =
          Set.indicator (Set.Ioi (-x))
            (fun u ↦ weierstrassKernel t u * g (ENNReal.ofReal (x + u))) (y - x) := fun y ↦ by
        simp only [Set.indicator, Set.mem_Ioi]
        split_ifs with h1 h2 h2
        · rw [show x + (y - x) = y by ring]
        · exfalso; linarith
        · exfalso; linarith
        · rfl
      simp_rw [hind]
      exact MeasureTheory.integral_sub_right_eq_self
        (Set.indicator (Set.Ioi (-x))
          (fun u ↦ weierstrassKernel t u * g (ENNReal.ofReal (x + u)))) x
    rw [show I₁ = fun x : ℝ ↦ ∫ u : ℝ,
        Set.indicator (Set.Ioi (-x))
          (fun u ↦ weierstrassKernel t u * g (ENNReal.ofReal (x + u))) u from funext hrew]
    rw [show g ⊤ = ∫ u : ℝ, weierstrassKernel t u * g ⊤ by
      rw [MeasureTheory.integral_mul_const, integral_weierstrassKernel ht, one_mul]]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ weierstrassKernel t u * ‖g‖)
      (Eventually.of_forall fun x ↦ (Continuous.aestronglyMeasurable
        (continuous_weierstrassKernel.mul
          (g.continuous.comp
            (ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id))))).indicator
          measurableSet_Ioi)
      (Eventually.of_forall fun x ↦ ae_of_all _ fun u ↦ by
        by_cases hu : -x < u
        · simp only [Set.indicator_of_mem (show u ∈ Set.Ioi (-x) from hu), Real.norm_eq_abs,
            abs_mul, abs_of_nonneg (weierstrassKernel_nonneg ht u)]
          exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (weierstrassKernel_nonneg ht u)
        · simp only [Set.indicator_of_notMem (show u ∉ Set.Ioi (-x) from hu), norm_zero]
          exact mul_nonneg (weierstrassKernel_nonneg ht u) (norm_nonneg g))
      ((integrable_weierstrassKernel ht).mul_const ‖g‖)
      (ae_of_all _ fun u ↦ ?_)
    have hgt : Tendsto (fun x : ℝ ↦ weierstrassKernel t u * g (ENNReal.ofReal (x + u)))
        atTop (𝓝 (weierstrassKernel t u * g ⊤)) :=
      tendsto_const_nhds.mul (hglim.comp (tendsto_id.atTop_add tendsto_const_nhds))
    refine hgt.congr' ?_
    filter_upwards [eventually_gt_atTop (-u)] with x hx
    exact (Set.indicator_of_mem (show u ∈ Set.Ioi (-x) from show -x < u by linarith)
      (fun u ↦ weierstrassKernel t u * g (ENNReal.ofReal (x + u)))).symm
  have hI₂ : Tendsto I₂ atTop (𝓝 0) := by
    have hrew : ∀ x : ℝ, I₂ x = ∫ u : ℝ,
        Set.indicator (Set.Ioi x)
          (fun u ↦ weierstrassKernel t u * g (ENNReal.ofReal (u - x))) u := fun x ↦ by
      dsimp only [I₂]
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
      have hind : ∀ y : ℝ,
          Set.indicator (Set.Ioi (0 : ℝ))
            (fun y ↦ weierstrassKernel t (y + x) * g (ENNReal.ofReal y)) y =
          Set.indicator (Set.Ioi x)
            (fun u ↦ weierstrassKernel t u * g (ENNReal.ofReal (u - x))) (y + x) := fun y ↦ by
        simp only [Set.indicator, Set.mem_Ioi]
        split_ifs with h1 h2 h2
        · rw [show y + x - x = y by ring]
        · exfalso; linarith
        · exfalso; linarith
        · rfl
      simp_rw [hind]
      exact MeasureTheory.integral_add_right_eq_self
        (Set.indicator (Set.Ioi x)
          (fun u ↦ weierstrassKernel t u * g (ENNReal.ofReal (u - x)))) x
    rw [show I₂ = fun x : ℝ ↦ ∫ u : ℝ,
        Set.indicator (Set.Ioi x)
          (fun u ↦ weierstrassKernel t u * g (ENNReal.ofReal (u - x))) u from funext hrew]
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ weierstrassKernel t u * ‖g‖)
      (Eventually.of_forall fun x ↦ (Continuous.aestronglyMeasurable
        (continuous_weierstrassKernel.mul
          (g.continuous.comp
            (ENNReal.continuous_ofReal.comp (continuous_id.sub continuous_const))))).indicator
          measurableSet_Ioi)
      (Eventually.of_forall fun x ↦ ae_of_all _ fun u ↦ by
        by_cases hu : x < u
        · simp only [Set.indicator_of_mem (show u ∈ Set.Ioi x from hu), Real.norm_eq_abs,
            abs_mul, abs_of_nonneg (weierstrassKernel_nonneg ht u)]
          exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (weierstrassKernel_nonneg ht u)
        · simp only [Set.indicator_of_notMem (show u ∉ Set.Ioi x from hu), norm_zero]
          exact mul_nonneg (weierstrassKernel_nonneg ht u) (norm_nonneg g))
      ((integrable_weierstrassKernel ht).mul_const ‖g‖)
      (ae_of_all _ fun u ↦ tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop u] with x hx
        exact (Set.indicator_of_notMem (show ¬ x < u by linarith) _).symm))
  simpa only [sub_zero] using (hI₁.sub hI₂).congr fun x ↦ (hsplit x).symm

/-- Half-line Dirichlet heat contraction operator `D_t : C(ℝ≥0∞, ℝ) →L[ℝ] C(ℝ≥0∞, ℝ)` for
`t > 0`. -/
def dirichletHalfLineOp {t : ℝ} (ht : 0 < t) : C(ℝ≥0∞, ℝ) →L[ℝ] C(ℝ≥0∞, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        mkHalfLine (dirichletHalfLineFun t g) (continuous_dirichletHalfLineFun ht g).continuousOn
          (g ⊤) (tendsto_dirichletHalfLineFun_atTop ht g)
      map_add' := fun g₁ g₂ ↦ ContinuousMap.ext fun x ↦ by
        cases x with
        | top => rfl
        | coe y =>
            rw [← ENNReal.ofReal_coe_nnreal, mkHalfLine_ofReal _ _ _ _ y.coe_nonneg,
              ContinuousMap.add_apply, mkHalfLine_ofReal _ _ _ _ y.coe_nonneg,
              mkHalfLine_ofReal _ _ _ _ y.coe_nonneg]
            dsimp only [dirichletHalfLineFun]
            have h1 := integrableOn_dirichletHalfLine_integrand ht g₁ (y : ℝ)
            have h2 := integrableOn_dirichletHalfLine_integrand ht g₂ (y : ℝ)
            rw [← MeasureTheory.integral_add h1 h2]
            exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
              simp only [ContinuousMap.add_apply, mul_add]
      map_smul' := fun r g ↦ ContinuousMap.ext fun x ↦ by
        cases x with
        | top => simp [smul_eq_mul]
        | coe y =>
            rw [RingHom.id_apply, ← ENNReal.ofReal_coe_nnreal,
              mkHalfLine_ofReal _ _ _ _ y.coe_nonneg, ContinuousMap.smul_apply,
              mkHalfLine_ofReal _ _ _ _ y.coe_nonneg]
            dsimp only [dirichletHalfLineFun]
            rw [← MeasureTheory.integral_smul]
            exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
              simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring }
    1
    (fun g ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
      intro x
      cases x with
      | top => simpa [Real.norm_eq_abs] using g.norm_coe_le_norm ⊤
      | coe y =>
          rw [← ENNReal.ofReal_coe_nnreal]
          change ‖mkHalfLine (dirichletHalfLineFun t g)
            (continuous_dirichletHalfLineFun ht g).continuousOn (g ⊤)
            (tendsto_dirichletHalfLineFun_atTop ht g) (ENNReal.ofReal (y : ℝ))‖ ≤ ‖g‖
          rw [mkHalfLine_ofReal _ _ _ _ y.coe_nonneg, Real.norm_eq_abs]
          exact abs_dirichletHalfLineFun_le ht y.coe_nonneg g)

/-- Evaluation of `dirichletHalfLineOp` on `ENNReal.ofReal x` (`0 ≤ x`). -/
@[simp, grind =]
theorem dirichletHalfLineOp_ofReal {t : ℝ} (ht : 0 < t) (g : C(ℝ≥0∞, ℝ)) {x : ℝ}
    (hx : 0 ≤ x) :
    dirichletHalfLineOp ht g (ENNReal.ofReal x) = dirichletHalfLineFun t g x := by
  change mkHalfLine (dirichletHalfLineFun t g)
    (continuous_dirichletHalfLineFun ht g).continuousOn (g ⊤)
    (tendsto_dirichletHalfLineFun_atTop ht g) (ENNReal.ofReal x) = dirichletHalfLineFun t g x
  exact mkHalfLine_ofReal _ _ _ _ hx

/-- Dirichlet boundary condition `(dirichletHalfLineOp ht g) 0 = 0` for all `g`. -/
@[simp, grind =]
theorem dirichletHalfLineOp_zero {t : ℝ} (ht : 0 < t) (g : C(ℝ≥0∞, ℝ)) :
    dirichletHalfLineOp ht g 0 = 0 := by
  simpa using dirichletHalfLineOp_ofReal ht g le_rfl

/-- Evaluation of `dirichletHalfLineOp` at `⊤`. -/
@[simp, grind =]
theorem dirichletHalfLineOp_top {t : ℝ} (ht : 0 < t) (g : C(ℝ≥0∞, ℝ)) :
    dirichletHalfLineOp ht g ⊤ = g ⊤ :=
  rfl

/-- Contraction bound `‖dirichletHalfLineOp ht‖ ≤ 1`. -/
theorem norm_dirichletHalfLineOp_le {t : ℝ} (ht : 0 < t) : ‖dirichletHalfLineOp ht‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Positivity of `dirichletHalfLineOp ht`. -/
theorem dirichletHalfLineOp_nonneg {t : ℝ} (ht : 0 < t) {g : C(ℝ≥0∞, ℝ)} (hg : 0 ≤ g) :
    0 ≤ dirichletHalfLineOp ht g := by
  intro x
  cases x with
  | top => simpa using hg ⊤
  | coe y =>
      change 0 ≤ dirichletHalfLineOp ht g (y : ℝ≥0∞)
      rw [← ENNReal.ofReal_coe_nnreal, dirichletHalfLineOp_ofReal ht g y.coe_nonneg]
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u hu ↦
        mul_nonneg (dirichletKernel_nonneg ht y.coe_nonneg (le_of_lt hu)) (hg _)

private def fkEvalCLM (k : ℕ) (i : Fin k) (x : ℝ≥0∞) : FkSpace k →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f i x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact ((f i).norm_coe_le_norm x).trans (norm_le_pi_norm f i))

private lemma toEReal_ofReal_eq_coe' {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.ofReal x).toEReal = (x : EReal) := by
  change ((x.toNNReal : ℝ) : EReal) = (x : EReal); rw [Real.coe_toNNReal x hx]

/-- On the null-projection subspace `{h ∈ F0Submodule k | walshProj α h = 0}`, Walsh's semigroup
acts coordinatewise via `dirichletHalfLineOp`. -/
theorem walshF0Semigroup_eq_dirichletHalfLineOp {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i : Fin k, α i = 1) {h : F0Submodule k}
    (hProj : walshProj α (h : FkSpace k) = 0) {t : ℝ} (ht : 0 < t) (i : Fin k) :
    ((walshF0Semigroup hk le_rfl hα (by simpa using hsum)
        ).toStronglyContinuousSemigroup.realOperator t h : FkSpace k) i =
      dirichletHalfLineOp ht (h.1 i) := by
  have : CompleteSpace (F0Submodule k) := (isClosed_F0Submodule k).completeSpace_coe
  have h0 : ∀ j : Fin k, h.1 j 0 = 0 := fun j ↦ by
    have hp := congrArg (fun f : FkSpace k ↦ f j 0) hProj
    rw [walshProj_apply, Pi.zero_apply, ContinuousMap.zero_apply] at hp
    have hs : ∑ l : Fin k, α l * h.1 l 0 = h.1 j 0 := by
      calc ∑ l : Fin k, α l * h.1 l 0
          = ∑ l : Fin k, α l * h.1 j 0 := Finset.sum_congr rfl fun l _ ↦ by rw [h.2 l j]
        _ = (∑ l : Fin k, α l) * h.1 j 0 := (Finset.sum_mul _ _ _).symm
        _ = h.1 j 0 := by rw [hsum, one_mul]
    linarith
  have hneg_branch : walshNegBranch α (h : FkSpace k) i = -h.1 i := by
    ext x
    rw [walshNegBranch_apply, ContinuousMap.neg_apply]
    have hp := congrArg (fun f : FkSpace k ↦ f i x) hProj
    rw [walshProj_apply, Pi.zero_apply, ContinuousMap.zero_apply] at hp
    linarith
  rw [← walshCosineFamily_weierstrassSemigroup_eq hk hα hsum,
    StronglyContinuousCosineFamily.weierstrassSemigroup_realOperator,
    StronglyContinuousCosineFamily.weierstrassOp_apply_of_pos _ _ ht]
  ext x
  cases x with
  | top =>
      let valL : F0Submodule k →L[ℝ] FkSpace k := (F0Submodule k).subtypeL
      let L := (fkEvalCLM k i ⊤).comp valL
      have hint := (walshCosineFamily hα hsum).integrable_weierstrassKernel_smul
        (walshCosineFamily_hasUniformBound hα hsum) ht h
      have hcomm := (L.integral_comp_comm hint).symm
      change L (∫ s : ℝ, weierstrassKernel t s • walshCosineFamily hα hsum s h) =
        dirichletHalfLineOp ht (h.1 i) ⊤
      rw [hcomm, dirichletHalfLineOp_top]
      have hint_eq : (fun s : ℝ ↦ L (weierstrassKernel t s • walshCosineFamily hα hsum s h)) =
          fun s : ℝ ↦ weierstrassKernel t s * h.1 i ⊤ := funext fun s ↦ by
        change (weierstrassKernel t s • (walshCosineFamily hα hsum s h : FkSpace k)) i ⊤ =
          weierstrassKernel t s * h.1 i ⊤
        rw [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, walshCosineFamily_apply,
          restrictionOp_apply, EReal.coe_ennreal_top, productCosineFamily_apply,
          basicCosineFamily_apply]
        simp_rw [translateEReal_top, walshKelvinExtensionOp_apply_top]
        ring
      rw [hint_eq, MeasureTheory.integral_mul_const, integral_weierstrassKernel ht, one_mul]
  | coe y =>
      rw [← ENNReal.ofReal_coe_nnreal, dirichletHalfLineOp_ofReal ht (h.1 i) y.coe_nonneg]
      let valL : F0Submodule k →L[ℝ] FkSpace k := (F0Submodule k).subtypeL
      let L := (fkEvalCLM k i (ENNReal.ofReal (y : ℝ))).comp valL
      have hint := (walshCosineFamily hα hsum).integrable_weierstrassKernel_smul
        (walshCosineFamily_hasUniformBound hα hsum) ht h
      have hcomm := (L.integral_comp_comm hint).symm
      change L (∫ s : ℝ, weierstrassKernel t s • walshCosineFamily hα hsum s h) =
        dirichletHalfLineFun t (h.1 i) (y : ℝ)
      rw [hcomm]
      let E : C(EReal, ℝ) := walshKelvinExtensionOp hα hsum h i
      have hE_pos : ∀ z : ℝ, 0 ≤ z → E (z : EReal) = h.1 i (ENNReal.ofReal z) := fun z hz ↦
        walshKelvinExtensionOp_apply_nonneg hα hsum h i hz
      have hE_neg : ∀ z : ℝ, 0 ≤ z → E ((-z : ℝ) : EReal) = -h.1 i (ENNReal.ofReal z) :=
        fun z hz ↦ by
          dsimp only [E]
          rw [walshKelvinExtensionOp_apply_neg_of_nonneg hα hsum h i hz, hneg_branch,
            ContinuousMap.neg_apply]
      have hL_eq : ∀ s : ℝ, L (weierstrassKernel t s • walshCosineFamily hα hsum s h) =
          (1 / 2 : ℝ) * (weierstrassKernel t s * E ((y : ℝ) + s : ℝ) +
            weierstrassKernel t s * E ((y : ℝ) + -s : ℝ)) := fun s ↦ by
        change (weierstrassKernel t s • (walshCosineFamily hα hsum s h : FkSpace k)) i
          (ENNReal.ofReal (y : ℝ)) = _
        rw [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, walshCosineFamily_apply,
          restrictionOp_apply, toEReal_ofReal_eq_coe' y.coe_nonneg, productCosineFamily_apply,
          basicCosineFamily_apply, translateEReal_coe, translateEReal_coe]
        dsimp only [E]; ring
      have hI_plus : Integrable (fun s : ℝ ↦ weierstrassKernel t s * E ((y : ℝ) + s : ℝ)) := by
        have hc : Continuous (fun s : ℝ ↦ weierstrassKernel t s * E ((y : ℝ) + s : ℝ)) :=
          continuous_weierstrassKernel.mul
            (E.continuous.comp (continuous_coe_real_ereal.comp
              (continuous_const.add continuous_id)))
        refine ((integrable_weierstrassKernel ht).mul_const ‖E‖).mono' hc.aestronglyMeasurable
          (ae_of_all _ fun s ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weierstrassKernel_nonneg ht s)]
        exact mul_le_mul_of_nonneg_left (E.norm_coe_le_norm _) (weierstrassKernel_nonneg ht s)
      have hI_minus_int :
          Integrable (fun s : ℝ ↦ weierstrassKernel t s * E ((y : ℝ) + -s : ℝ)) :=
        (hI_plus.comp_neg).congr (ae_of_all _ fun s ↦ by simp [weierstrassKernel_neg])
      have hI_minus :
          (∫ s : ℝ, weierstrassKernel t s * E ((y : ℝ) + -s : ℝ)) =
            ∫ s : ℝ, weierstrassKernel t s * E ((y : ℝ) + s : ℝ) := by
        rw [← integral_neg_eq_self]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        simp [weierstrassKernel_neg]
      have hsym : (∫ s : ℝ, L (weierstrassKernel t s • walshCosineFamily hα hsum s h)) =
          ∫ s : ℝ, weierstrassKernel t s * E ((y : ℝ) + s : ℝ) := by
        simp_rw [hL_eq]
        rw [integral_const_mul, MeasureTheory.integral_add hI_plus hI_minus_int, hI_minus]
        ring
      have hshift : (∫ s : ℝ, weierstrassKernel t s * E ((y : ℝ) + s : ℝ)) =
          ∫ z : ℝ, weierstrassKernel t (z - (y : ℝ)) * E (z : EReal) := by
        rw [← MeasureTheory.integral_add_right_eq_self
          (fun z : ℝ ↦ weierstrassKernel t (z - (y : ℝ)) * E (z : EReal)) (y : ℝ)]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        dsimp only
        rw [add_sub_cancel_right, add_comm s (y : ℝ)]
      have hInt_z :
          Integrable (fun z : ℝ ↦ weierstrassKernel t (z - (y : ℝ)) * E (z : EReal)) := by
        have hc : Continuous (fun z : ℝ ↦ weierstrassKernel t (z - (y : ℝ)) * E (z : EReal)) :=
          (continuous_weierstrassKernel.comp (continuous_id.sub continuous_const)).mul
            (E.continuous.comp continuous_coe_real_ereal)
        refine (((integrable_weierstrassKernel ht).comp_sub_right (y : ℝ)).mul_const ‖E‖).mono'
          hc.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weierstrassKernel_nonneg ht _)]
        exact mul_le_mul_of_nonneg_left (E.norm_coe_le_norm _) (weierstrassKernel_nonneg ht _)
      rw [hsym, hshift, ← MeasureTheory.integral_add_compl measurableSet_Iic hInt_z,
        show (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) from Set.compl_Iic]
      have hIic : (∫ z in Set.Iic (0 : ℝ), weierstrassKernel t (z - (y : ℝ)) * E (z : EReal)) =
          ∫ z in Set.Ioi (0 : ℝ),
            -(weierstrassKernel t (z + (y : ℝ)) * h.1 i (ENNReal.ofReal z)) := by
        have hcomp := _root_.integral_comp_neg_Iic (0 : ℝ)
          (fun z : ℝ ↦ weierstrassKernel t (-z - (y : ℝ)) * E ((-z : ℝ) : EReal))
        simp only [neg_zero, neg_neg] at hcomp
        rw [hcomp]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
        rw [show -z - (y : ℝ) = -(z + (y : ℝ)) by ring, weierstrassKernel_neg,
          hE_neg z (le_of_lt hz)]
        ring
      have hIoi : (∫ z in Set.Ioi (0 : ℝ), weierstrassKernel t (z - (y : ℝ)) * E (z : EReal)) =
          ∫ z in Set.Ioi (0 : ℝ), weierstrassKernel t (z - (y : ℝ)) * h.1 i (ENNReal.ofReal z) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
          rw [hE_pos z (le_of_lt hz)]
      have h1 : IntegrableOn
          (fun z : ℝ ↦ -(weierstrassKernel t (z + (y : ℝ)) * h.1 i (ENNReal.ofReal z)))
          (Set.Ioi 0) := by
        have hcont : Continuous
            (fun z : ℝ ↦ -(weierstrassKernel t (z + (y : ℝ)) * h.1 i (ENNReal.ofReal z))) :=
          ((continuous_weierstrassKernel.comp (continuous_id.add continuous_const)).mul
            ((h.1 i).continuous.comp ENNReal.continuous_ofReal)).neg
        refine (((integrable_weierstrassKernel ht).comp_add_right (y : ℝ)
          ).integrableOn.mul_const ‖h.1 i‖).mono' hcont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (weierstrassKernel_nonneg ht _)]
        exact mul_le_mul_of_nonneg_left ((h.1 i).norm_coe_le_norm _) (weierstrassKernel_nonneg ht _)
      have h2 : IntegrableOn
          (fun z : ℝ ↦ weierstrassKernel t (z - (y : ℝ)) * h.1 i (ENNReal.ofReal z))
          (Set.Ioi 0) := by
        have hcont : Continuous
            (fun z : ℝ ↦ weierstrassKernel t (z - (y : ℝ)) * h.1 i (ENNReal.ofReal z)) :=
          (continuous_weierstrassKernel.comp (continuous_id.sub continuous_const)).mul
            ((h.1 i).continuous.comp ENNReal.continuous_ofReal)
        refine (((integrable_weierstrassKernel ht).comp_sub_right (y : ℝ)
          ).integrableOn.mul_const ‖h.1 i‖).mono' hcont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weierstrassKernel_nonneg ht _)]
        exact mul_le_mul_of_nonneg_left ((h.1 i).norm_coe_le_norm _) (weierstrassKernel_nonneg ht _)
      rw [hIic, hIoi, ← MeasureTheory.integral_add h1 h2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      simp [dirichletKernel]; ring

private lemma dirichletHalfLineOp_add_of_zero {g : C(ℝ≥0∞, ℝ)} (hg0 : g 0 = 0)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    dirichletHalfLineOp (add_pos ht₁ ht₂) g =
      dirichletHalfLineOp ht₁ (dirichletHalfLineOp ht₂ g) := by
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hα : ∀ i : Fin 2, 0 ≤ α i := fun _ ↦ by norm_num
  have hsum : ∑ i : Fin 2, α i = 1 := by norm_num [Fin.sum_univ_two, α]
  have hsum0 : 0 + ∑ i : Fin 2, α i = 1 := by simpa using hsum
  let h : F0Submodule 2 :=
    ⟨fun i ↦ if i = 0 then g else -g, fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hg0]⟩
  have hProj : walshProj α (h : FkSpace 2) = 0 := by
    ext i x
    rw [walshProj_apply, Pi.zero_apply, ContinuousMap.zero_apply]
    simp [Fin.sum_univ_two, h, α]
  let S := (walshF0Semigroup (by omega : 1 ≤ 2) le_rfl hα hsum0).toStronglyContinuousSemigroup
  have hsemi : S.realOperator (t₁ + t₂) h = S.realOperator t₁ (S.realOperator t₂ h) := by
    rw [← ContinuousLinearMap.comp_apply, ← S.realOperator_add t₁ t₂ ht₁.le ht₂.le]
  have h0 := congrArg (fun f : F0Submodule 2 ↦ (f : FkSpace 2) 0) hsemi
  have hP2 : walshProj α ((S.realOperator t₂ h : F0Submodule 2) : FkSpace 2) = 0 := by
    ext i x
    rw [walshProj_apply, Pi.zero_apply, ContinuousMap.zero_apply, Fin.sum_univ_two]
    have h0' := walshF0Semigroup_eq_dirichletHalfLineOp (by omega : 1 ≤ 2) hα hsum hProj ht₂ 0
    have h1' := walshF0Semigroup_eq_dirichletHalfLineOp (by omega : 1 ≤ 2) hα hsum hProj ht₂ 1
    change α 0 * (S.realOperator t₂ h : FkSpace 2) 0 x +
        α 1 * (S.realOperator t₂ h : FkSpace 2) 1 x = 0
    rw [h0', h1']
    have hhi0 : h.1 0 = g := rfl
    have hhi1 : h.1 1 = -g := by simp [h]
    rw [hhi0, hhi1, map_neg, ContinuousMap.neg_apply]
    ring
  rw [walshF0Semigroup_eq_dirichletHalfLineOp (by omega : 1 ≤ 2) hα hsum hProj
      (add_pos ht₁ ht₂) 0,
    walshF0Semigroup_eq_dirichletHalfLineOp (by omega : 1 ≤ 2) hα hsum hP2 ht₁ 0,
    walshF0Semigroup_eq_dirichletHalfLineOp (by omega : 1 ≤ 2) hα hsum hProj ht₂ 0] at h0
  exact h0

private lemma continuousWithinAt_dirichletHalfLineOp_of_zero {g : C(ℝ≥0∞, ℝ)} (hg0 : g 0 = 0)
    {t : ℝ} (ht : 0 < t) :
    ContinuousWithinAt (fun s : ℝ ↦ if hs : 0 < s then dirichletHalfLineOp hs g else g)
      (Set.Ioi 0) t := by
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hα : ∀ i : Fin 2, 0 ≤ α i := fun _ ↦ by norm_num
  have hsum : ∑ i : Fin 2, α i = 1 := by norm_num [Fin.sum_univ_two, α]
  have hsum0 : 0 + ∑ i : Fin 2, α i = 1 := by simpa using hsum
  let h : F0Submodule 2 :=
    ⟨fun i ↦ if i = 0 then g else -g, fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hg0]⟩
  have hProj : walshProj α (h : FkSpace 2) = 0 := by
    ext i x
    rw [walshProj_apply, Pi.zero_apply, ContinuousMap.zero_apply]
    simp [Fin.sum_univ_two, h, α]
  let S := (walshF0Semigroup (by omega : 1 ≤ 2) le_rfl hα hsum0).toStronglyContinuousSemigroup
  have hcont : ContinuousAt (fun s : ℝ ↦ (S.realOperator s h : FkSpace 2) 0) t :=
    ((continuous_apply 0).comp (continuous_subtype_val.comp
      (S.continuous_realOperator_apply h))).continuousAt
  refine (hcont.continuousWithinAt (s := Set.Ioi 0)).congr ?_ ?_
  · intro s hs
    have hspos : 0 < s := Set.mem_Ioi.mp hs
    simp only [hspos, ↓reduceDIte]
    rw [walshF0Semigroup_eq_dirichletHalfLineOp (by omega : 1 ≤ 2) hα hsum hProj hspos 0]
    rfl
  · simp only [ht, ↓reduceDIte]
    rw [walshF0Semigroup_eq_dirichletHalfLineOp (by omega : 1 ≤ 2) hα hsum hProj ht 0]
    rfl

private def dirichletCutoff (n : ℕ) (g : C(ℝ≥0∞, ℝ)) : C(ℝ≥0∞, ℝ) :=
  mkHalfLine (fun x : ℝ ↦ min 1 (((n : ℝ) + 1) * x))
    (continuous_const.min (continuous_const.mul continuous_id)).continuousOn (1 : ℝ)
    (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (((n : ℝ) + 1)⁻¹)] with x hx
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hnx : 1 ≤ ((n : ℝ) + 1) * x := by
        calc (1 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ := (mul_inv_cancel₀ hn.ne').symm
          _ ≤ ((n : ℝ) + 1) * x := mul_le_mul_of_nonneg_left hx hn.le
      exact (min_eq_left hnx).symm) * g

private lemma dirichletCutoff_zero (n : ℕ) (g : C(ℝ≥0∞, ℝ)) : dirichletCutoff n g 0 = 0 := by
  rw [dirichletCutoff, ContinuousMap.mul_apply, ← ENNReal.ofReal_zero,
    mkHalfLine_ofReal _ _ _ _ le_rfl]
  simp

private lemma tendsto_dirichletHalfLineOp_cutoff {t : ℝ} (ht : 0 < t) (g : C(ℝ≥0∞, ℝ)) :
    Tendsto (fun n : ℕ ↦ dirichletHalfLineOp ht (dirichletCutoff n g)) atTop
      (𝓝 (dirichletHalfLineOp ht g)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  set M : ℝ := (2 * Real.sqrt (Real.pi * t))⁻¹ * (2 * ‖g‖ + 1)
  have hM : 0 < M := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (M / η)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hMn : M / ((n : ℝ) + 1) < η := by
    have hlt : M / η < (n : ℝ) + 1 :=
      hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
    exact (div_lt_comm₀ hη hn1).mp hlt
  rw [dist_eq_norm, ← map_sub, ContinuousMap.norm_lt_iff _ hη]
  intro x
  cases x with
  | top =>
      have htop : (dirichletHalfLineOp ht (dirichletCutoff n g - g)) ⊤ = 0 := by
        rw [dirichletHalfLineOp_top, ContinuousMap.sub_apply]
        change (mkHalfLine _ _ (1 : ℝ) _ * g) ⊤ - g ⊤ = 0
        rw [ContinuousMap.mul_apply, mkHalfLine_top, one_mul, sub_self]
      rw [htop, norm_zero]; exact hη
  | coe y =>
      rw [← ENNReal.ofReal_coe_nnreal, dirichletHalfLineOp_ofReal ht _ y.coe_nonneg,
        Real.norm_eq_abs]
      dsimp only [dirichletHalfLineFun]
      have hzero_tail : ∀ u ∈ Set.Ioi (0 : ℝ), ((n : ℝ) + 1)⁻¹ ≤ u →
          dirichletKernel t (y : ℝ) u * (dirichletCutoff n g - g) (ENNReal.ofReal u) = 0 := by
        intro u _ hu
        have hnu : 1 ≤ ((n : ℝ) + 1) * u := by
          calc (1 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ := (mul_inv_cancel₀ hn1.ne').symm
            _ ≤ ((n : ℝ) + 1) * u := mul_le_mul_of_nonneg_left hu hn1.le
        have hcut : dirichletCutoff n g (ENNReal.ofReal u) = g (ENNReal.ofReal u) := by
          have hu0 : 0 ≤ u := (inv_pos.mpr hn1).le.trans hu
          rw [dirichletCutoff, ContinuousMap.mul_apply, mkHalfLine_ofReal _ _ _ _ hu0,
            min_eq_left hnu, one_mul]
        simp [ContinuousMap.sub_apply, hcut]
      have hsub :
          (∫ u in Set.Ioi (0 : ℝ),
            dirichletKernel t (y : ℝ) u * (dirichletCutoff n g - g) (ENNReal.ofReal u)) =
          ∫ u in Set.Ioc (0 : ℝ) (((n : ℝ) + 1)⁻¹),
            dirichletKernel t (y : ℝ) u * (dirichletCutoff n g - g) (ENNReal.ofReal u) := by
        have hint_full := integrableOn_dirichletHalfLine_integrand ht (dirichletCutoff n g - g) y
        have hunion := MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
          (hint_full.mono_set Set.Ioc_subset_Ioi_self)
          (hint_full.mono_set (Set.Ioi_subset_Ioi (inv_pos.mpr hn1).le))
        rw [Set.Ioc_union_Ioi_eq_Ioi (inv_pos.mpr hn1).le] at hunion
        have hrest :
            (∫ u in Set.Ioi (((n : ℝ) + 1)⁻¹),
              dirichletKernel t (y : ℝ) u * (dirichletCutoff n g - g) (ENNReal.ofReal u)) = 0 :=
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
            hzero_tail u ((inv_pos.mpr hn1).trans hu) (le_of_lt hu)
        rw [hunion, hrest, add_zero]
      rw [hsub]
      have hcut_norm : ‖dirichletCutoff n g - g‖ ≤ 2 * ‖g‖ := by
        calc ‖dirichletCutoff n g - g‖
            ≤ ‖dirichletCutoff n g‖ + ‖g‖ := norm_sub_le _ _
          _ ≤ ‖g‖ + ‖g‖ := add_le_add (by
              rw [ContinuousMap.norm_le _ (norm_nonneg g)]
              intro z
              cases z with
              | top =>
                  change |(mkHalfLine _ _ (1 : ℝ) _ * g) ⊤| ≤ ‖g‖
                  rw [ContinuousMap.mul_apply, mkHalfLine_top, one_mul]
                  exact g.norm_coe_le_norm ⊤
              | coe r =>
                  rw [← ENNReal.ofReal_coe_nnreal]
                  change |(mkHalfLine _ _ (1 : ℝ) _ * g) (ENNReal.ofReal (r : ℝ))| ≤ ‖g‖
                  rw [ContinuousMap.mul_apply, mkHalfLine_ofReal _ _ _ _ r.coe_nonneg, abs_mul]
                  have h1 : |min (1 : ℝ) (((n : ℝ) + 1) * r)| ≤ 1 := by
                    rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg hn1.le r.coe_nonneg))]
                    exact min_le_left _ _
                  calc |min (1 : ℝ) (((n : ℝ) + 1) * r)| * |g (ENNReal.ofReal r)|
                      ≤ 1 * ‖g‖ := mul_le_mul h1 (g.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
                    _ = ‖g‖ := one_mul _) le_rfl
          _ = 2 * ‖g‖ := by ring
      have hk_le : ∀ u : ℝ, 0 < u →
          |dirichletKernel t (y : ℝ) u| ≤ (2 * Real.sqrt (Real.pi * t))⁻¹ := fun u hu ↦ by
        rw [abs_of_nonneg (dirichletKernel_nonneg ht y.coe_nonneg hu.le)]
        refine (dirichletKernel_le_weierstrassKernel ht (y : ℝ) u).trans ?_
        rw [weierstrassKernel_def]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))))
      have hbound :
          |∫ u in Set.Ioc (0 : ℝ) (((n : ℝ) + 1)⁻¹),
            dirichletKernel t (y : ℝ) u * (dirichletCutoff n g - g) (ENNReal.ofReal u)| ≤
          ((2 * Real.sqrt (Real.pi * t))⁻¹ * (2 * ‖g‖)) * ((n : ℝ) + 1)⁻¹ := by
        calc |∫ u in Set.Ioc (0 : ℝ) (((n : ℝ) + 1)⁻¹),
              dirichletKernel t (y : ℝ) u * (dirichletCutoff n g - g) (ENNReal.ofReal u)|
            ≤ ∫ u in Set.Ioc (0 : ℝ) (((n : ℝ) + 1)⁻¹),
                |dirichletKernel t (y : ℝ) u * (dirichletCutoff n g - g) (ENNReal.ofReal u)| :=
              MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ _ in Set.Ioc (0 : ℝ) (((n : ℝ) + 1)⁻¹),
                (2 * Real.sqrt (Real.pi * t))⁻¹ * (2 * ‖g‖) := by
              refine MeasureTheory.setIntegral_mono_on
                (IntegrableOn.mono_set
                  (integrableOn_dirichletHalfLine_integrand ht (dirichletCutoff n g - g) y).norm
                  Set.Ioc_subset_Ioi_self)
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                fun u hu ↦ ?_
              rw [abs_mul]
              exact mul_le_mul (hk_le u hu.1)
                (((dirichletCutoff n g - g).norm_coe_le_norm _).trans hcut_norm)
                (abs_nonneg _) (by positivity)
          _ = ((2 * Real.sqrt (Real.pi * t))⁻¹ * (2 * ‖g‖)) * ((n : ℝ) + 1)⁻¹ := by
              rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le (inv_pos.mpr hn1).le,
                sub_zero, smul_eq_mul, mul_comm]
      have hlt :
          ((2 * Real.sqrt (Real.pi * t))⁻¹ * (2 * ‖g‖)) * ((n : ℝ) + 1)⁻¹ ≤
            M / ((n : ℝ) + 1) := by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hn1.le)
        dsimp only [M]; gcongr; linarith
      exact (hbound.trans hlt).trans_lt hMn

/-- Semigroup property `dirichletHalfLineOp (t₁ + t₂) g = dirichletHalfLineOp t₁
(dirichletHalfLineOp t₂ g)` for all `t₁ > 0, t₂ > 0` and all `g ∈ C(ℝ≥0∞, ℝ)`. -/
theorem dirichletHalfLineOp_add {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (g : C(ℝ≥0∞, ℝ)) :
    dirichletHalfLineOp (add_pos ht₁ ht₂) g =
      dirichletHalfLineOp ht₁ (dirichletHalfLineOp ht₂ g) := by
  have hlhs := tendsto_dirichletHalfLineOp_cutoff (add_pos ht₁ ht₂) g
  have hrhs := ((dirichletHalfLineOp ht₁).continuous.tendsto _).comp
    (tendsto_dirichletHalfLineOp_cutoff ht₂ g)
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦
    (dirichletHalfLineOp_add_of_zero (dirichletCutoff_zero n g) ht₁ ht₂).symm)

private lemma dirichletHalfLineOp_congr {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (h : t = s) :
    dirichletHalfLineOp ht = dirichletHalfLineOp hs := by
  subst h; rfl

/-- Strong continuity of `t ↦ dirichletHalfLineOp ht g` on `(0, ∞)` for every `g ∈ C(ℝ≥0∞, ℝ)`.
-/
theorem continuousOn_dirichletHalfLineOp (g : C(ℝ≥0∞, ℝ)) :
    ContinuousOn (fun t : ℝ ↦ if ht : 0 < t then dirichletHalfLineOp ht g else g)
      (Set.Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := Set.mem_Ioi.mp ht₀
  set t₁ : ℝ := t₀ / 2
  have ht₁ : 0 < t₁ := half_pos ht₀_pos
  let u : C(ℝ≥0∞, ℝ) := dirichletHalfLineOp ht₁ g
  have hu0 : u 0 = 0 := dirichletHalfLineOp_zero ht₁ g
  have hcont := continuousWithinAt_dirichletHalfLineOp_of_zero hu0 (ht := sub_pos.mpr
    (half_lt_self ht₀_pos))
  have hcomp : ContinuousWithinAt
      (fun t : ℝ ↦ if hs : 0 < t - t₁ then dirichletHalfLineOp hs u else u)
      (Set.Ioi t₁) t₀ := by
    have hmap : MapsTo (fun t : ℝ ↦ t - t₁) (Set.Ioi t₁) (Set.Ioi 0) := fun t ht ↦ by
      rw [Set.mem_Ioi] at ht ⊢; linarith
    exact ContinuousWithinAt.comp (f := fun t : ℝ ↦ t - t₁) hcont
      ((continuous_id.sub continuous_const : Continuous fun t : ℝ ↦ t - t₁).continuousWithinAt)
      hmap
  have heq : Set.EqOn
      (fun t : ℝ ↦ if hs : 0 < t - t₁ then dirichletHalfLineOp hs u else u)
      (fun t : ℝ ↦ if ht : 0 < t then dirichletHalfLineOp ht g else g)
      (Set.Ioi t₁) := fun t ht ↦ by
    have hsub : 0 < t - t₁ := by rw [Set.mem_Ioi] at ht; linarith
    have ht_pos : 0 < t := ht₁.trans (Set.mem_Ioi.mp ht)
    dsimp only
    simp only [hsub, ht_pos, ↓reduceDIte]
    rw [← dirichletHalfLineOp_add hsub ht₁ g,
      dirichletHalfLineOp_congr (add_pos hsub ht₁) ht_pos (by ring)]
  have hc_Ioi_t1 : ContinuousWithinAt
      (fun t : ℝ ↦ if ht : 0 < t then dirichletHalfLineOp ht g else g)
      (Set.Ioi t₁) t₀ :=
    hcomp.congr (fun t ht ↦ (heq ht).symm)
      (heq (by change t₁ < t₀; exact half_lt_self ht₀_pos)).symm
  exact (hc_Ioi_t1.continuousAt (Ioi_mem_nhds (half_lt_self ht₀_pos))).continuousWithinAt

end DirichletHalfLine

/-! ### 2. Extended Walsh semigroup on $\mathfrak{F}_k$ and $C(S_k)$ -/

section ExtendedWalshSemigroup

variable {k : ℕ}

/-- Walsh projection `walshProj α` corestricted to `F0Submodule k`. -/
def walshProjToF0 (α : Fin k → ℝ) : FkSpace k →L[ℝ] F0Submodule k :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨walshProj α f, walshProj_mem_F0Submodule α f⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (map_add (walshProj α) f₁ f₂)
      map_smul' := fun r f ↦ Subtype.ext (map_smul (walshProj α) r f) }
    (∑ j : Fin k, |α j|)
    (fun f ↦ by
      have hnn : 0 ≤ ∑ j : Fin k, |α j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      change ‖walshProj α f‖ ≤ (∑ j : Fin k, |α j|) * ‖f‖
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hnn (norm_nonneg f))]
      intro i
      rw [ContinuousMap.norm_le _ (mul_nonneg hnn (norm_nonneg f))]
      intro x
      rw [Real.norm_eq_abs, walshProj_apply]
      calc |∑ j : Fin k, α j * f j x|
          ≤ ∑ j : Fin k, |α j * f j x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin k, |α j| * ‖f‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (((f j).norm_coe_le_norm x).trans (norm_le_pi_norm f j)) (abs_nonneg _)
        _ = (∑ j : Fin k, |α j|) * ‖f‖ := (Finset.sum_mul _ _ _).symm)

@[simp, grind =]
theorem walshProjToF0_coe (α : Fin k → ℝ) (f : FkSpace k) :
    (walshProjToF0 α f : FkSpace k) = walshProj α f :=
  rfl

/-- Extension `{e^{t A^{sp}_{0, α}}, t ≥ 0}` of Walsh's non-sticky Feller semigroup to `FkSpace k`
(Section 4.1, line 592): equals `id` for `t ≤ 0`, and decomposes `f = Π f + (f - Π f)` into
`walshF0Semigroup` plus coordinatewise `dirichletHalfLineOp` for `t > 0`. -/
def walshExtendedOp (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1)
    (t : ℝ) : FkSpace k →L[ℝ] FkSpace k :=
  if ht : 0 < t then
    (F0Submodule k).subtypeL.comp
      (((walshF0Semigroup hk le_rfl hα (by simpa using hsum)
        ).toStronglyContinuousSemigroup.realOperator t).comp (walshProjToF0 α)) +
      ContinuousLinearMap.pi fun i ↦
        (dirichletHalfLineOp ht).comp
          ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.id ℝ (FkSpace k) - walshProj α))
  else ContinuousLinearMap.id ℝ (FkSpace k)

/-- At nonpositive times `t ≤ 0`, `walshExtendedOp` equals the identity. -/
@[simp, grind =]
theorem walshExtendedOp_of_nonpos (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) {t : ℝ} (ht : t ≤ 0) :
    walshExtendedOp hk hα hsum t = ContinuousLinearMap.id ℝ (FkSpace k) := by
  rw [walshExtendedOp]
  simp only [not_lt.mpr ht, ↓reduceDIte]

/-- At `t = 0`, `walshExtendedOp` equals the identity. -/
theorem walshExtendedOp_zero (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) :
    walshExtendedOp hk hα hsum 0 = ContinuousLinearMap.id ℝ (FkSpace k) :=
  walshExtendedOp_of_nonpos hk hα hsum le_rfl

/-- Coordinatewise decomposition formula for `walshExtendedOp` at `t > 0`. -/
theorem walshExtendedOp_of_pos (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) {t : ℝ} (ht : 0 < t) (f : FkSpace k) (i : Fin k) :
    walshExtendedOp hk hα hsum t f i =
      ((walshF0Semigroup hk le_rfl hα (by simpa using hsum)
          ).toStronglyContinuousSemigroup.realOperator t (walshProjToF0 α f) : FkSpace k) i +
        dirichletHalfLineOp ht ((f - walshProj α f) i) := by
  rw [walshExtendedOp]
  simp only [ht, ↓reduceDIte]
  rfl

/-- For every `t > 0` and every `f ∈ FkSpace k`, `walshExtendedOp hk hα hsum t f` lies in
`F0Submodule k`. -/
theorem walshExtendedOp_mem_F0Submodule (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) {t : ℝ} (ht : 0 < t) (f : FkSpace k) :
    walshExtendedOp hk hα hsum t f ∈ F0Submodule k := by
  intro i j
  rw [walshExtendedOp_of_pos hk hα hsum ht f i, walshExtendedOp_of_pos hk hα hsum ht f j,
    ContinuousMap.add_apply, ContinuousMap.add_apply,
    dirichletHalfLineOp_zero, dirichletHalfLineOp_zero, add_zero, add_zero]
  exact ((walshF0Semigroup hk le_rfl hα (by simpa using hsum)
    ).toStronglyContinuousSemigroup.realOperator t (walshProjToF0 α f)).2 i j

/-- `walshExtendedOp` extends `walshF0Semigroup` from `F0Submodule k` to `FkSpace k` for all
`t : ℝ`. -/
theorem walshExtendedOp_coe_F0Submodule (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (t : ℝ) (f : F0Submodule k) :
    walshExtendedOp hk hα hsum t (f : FkSpace k) =
      ((walshF0Semigroup hk le_rfl hα (by simpa using hsum)
        ).toStronglyContinuousSemigroup.realOperator t f : FkSpace k) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [walshExtendedOp_of_nonpos hk hα hsum ht, ContinuousLinearMap.id_apply,
      StronglyContinuousSemigroup.realOperator_of_nonpos _ ht, ContinuousLinearMap.id_apply]
  · let S :=
      (walshF0Semigroup hk le_rfl hα (by simpa using hsum)).toStronglyContinuousSemigroup
    let g : F0Submodule k := f - walshProjToF0 α (f : FkSpace k)
    have hgProj : walshProj α (g : FkSpace k) = 0 := by
      rw [show (g : FkSpace k) = (f : FkSpace k) - walshProj α (f : FkSpace k) from rfl,
        map_sub, ← ContinuousLinearMap.comp_apply, walshProj_idempotent hsum, sub_self]
    have hgi : ∀ i : Fin k, ((f : FkSpace k) - walshProj α (f : FkSpace k)) i = (g : FkSpace k) i :=
      fun _ ↦ rfl
    ext i x
    rw [walshExtendedOp_of_pos hk hα hsum ht (f : FkSpace k) i, ContinuousMap.add_apply, hgi i,
      ← walshF0Semigroup_eq_dirichletHalfLineOp hk hα hsum hgProj ht i]
    have hadd : walshProjToF0 α (f : FkSpace k) + g = f := Subtype.ext (by simp [g])
    have hS : S.realOperator t (walshProjToF0 α (f : FkSpace k)) + S.realOperator t g =
        S.realOperator t f := by
      rw [← map_add, hadd]
    have hSx := congrArg (fun u : F0Submodule k ↦ (u : FkSpace k) i x) hS
    simpa only [Submodule.coe_add, Pi.add_apply, ContinuousMap.add_apply] using hSx

/-- Uniform operator-norm bound `‖walshExtendedOp hk hα hsum t‖ ≤ 3` for all `t : ℝ`. -/
theorem norm_walshExtendedOp_le (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (t : ℝ) :
    ‖walshExtendedOp hk hα hsum t‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
  rcases le_or_gt t 0 with ht | ht
  · rw [walshExtendedOp_of_nonpos hk hα hsum ht, ContinuousLinearMap.id_apply]
    linarith [norm_nonneg f]
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg f))]
    intro i
    rw [walshExtendedOp_of_pos hk hα hsum ht f i]
    have hP_le : ‖walshProj α f‖ ≤ ‖f‖ := by
      calc ‖walshProj α f‖ ≤ ‖walshProj α‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right
            ((norm_walshProj_le hα).trans_eq hsum) (norm_nonneg f)
        _ = ‖f‖ := one_mul _
    have h1 : ‖((walshF0Semigroup hk le_rfl hα (by simpa using hsum)
        ).toStronglyContinuousSemigroup.realOperator t (walshProjToF0 α f) : FkSpace k) i‖ ≤
        ‖f‖ := by
      let W := walshF0Semigroup hk le_rfl hα (by simpa using hsum)
      have hcontr : ‖(W.toStronglyContinuousSemigroup.realOperator t (walshProjToF0 α f) :
          FkSpace k)‖ ≤ ‖walshProjToF0 α f‖ :=
        ((W.toStronglyContinuousSemigroup.realOperator t).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (W.contracting_real t))
      have hsub : ‖walshProjToF0 α f‖ ≤ ‖f‖ := hP_le
      exact (norm_le_pi_norm _ i).trans (hcontr.trans hsub)
    have h2 : ‖dirichletHalfLineOp ht ((f - walshProj α f) i)‖ ≤ 2 * ‖f‖ := by
      calc ‖dirichletHalfLineOp ht ((f - walshProj α f) i)‖
          ≤ ‖dirichletHalfLineOp ht‖ * ‖(f - walshProj α f) i‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖f - walshProj α f‖ :=
            mul_le_mul (norm_dirichletHalfLineOp_le ht) (norm_le_pi_norm _ i) (norm_nonneg _)
              zero_le_one
        _ ≤ 1 * (‖f‖ + ‖walshProj α f‖) := by
            rw [one_mul, one_mul]
            exact norm_sub_le f (walshProj α f)
        _ ≤ 2 * ‖f‖ := by linarith
    exact (norm_add_le _ _).trans (by linarith)

/-- Semigroup composition law `walshExtendedOp (t₁ + t₂) = walshExtendedOp t₁ ∘ walshExtendedOp
t₂` for all `t₁ ≥ 0, t₂ ≥ 0`. -/
theorem walshExtendedOp_add (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    walshExtendedOp hk hα hsum (t₁ + t₂) =
      (walshExtendedOp hk hα hsum t₁).comp (walshExtendedOp hk hα hsum t₂) := by
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · simp
  rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
  · simp
  ext f i x
  let S :=
    (walshF0Semigroup hk le_rfl hα (by simpa using hsum)).toStronglyContinuousSemigroup
  let u2 : F0Submodule k :=
    ⟨walshExtendedOp hk hα hsum t₂ f, walshExtendedOp_mem_F0Submodule hk hα hsum ht₂_pos f⟩
  have hright : walshExtendedOp hk hα hsum t₁ (walshExtendedOp hk hα hsum t₂ f) =
      (S.realOperator t₁ u2 : FkSpace k) :=
    walshExtendedOp_coe_F0Submodule hk hα hsum t₁ u2
  have hg2_proj :
      walshProj α (fun j ↦ dirichletHalfLineOp ht₂_pos ((f - walshProj α f) j)) = 0 := by
    ext j y
    rw [walshProj_apply, Pi.zero_apply, ContinuousMap.zero_apply]
    have hsum_op : ∑ l : Fin k, α l • dirichletHalfLineOp ht₂_pos ((f - walshProj α f) l) =
        dirichletHalfLineOp ht₂_pos (∑ l : Fin k, α l • (f - walshProj α f) l) := by
      simp_rw [← map_smul, ← map_sum]
    have hsum_zero : ∑ l : Fin k, α l • (f - walshProj α f) l = 0 := by
      ext z
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
        smul_eq_mul, Pi.sub_apply, ContinuousMap.sub_apply, walshProj_apply,
        ContinuousMap.zero_apply]
      calc ∑ l : Fin k, α l * (f l z - ∑ m : Fin k, α m * f m z)
          = ∑ l : Fin k, α l * f l z -
              (∑ l : Fin k, α l) * ∑ m : Fin k, α m * f m z := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = 0 := by rw [hsum, one_mul, sub_self]
    have hy0 : (∑ l : Fin k, α l • dirichletHalfLineOp ht₂_pos ((f - walshProj α f) l)) y = 0 := by
      rw [hsum_op, hsum_zero, map_zero, ContinuousMap.zero_apply]
    simpa only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul] using hy0
  let d2 : F0Submodule k :=
    ⟨fun j ↦ dirichletHalfLineOp ht₂_pos ((f - walshProj α f) j), fun j₁ j₂ ↦ by
      simp only [dirichletHalfLineOp_zero]⟩
  have hu2_eq : u2 = S.realOperator t₂ (walshProjToF0 α f) + d2 :=
    Subtype.ext (funext fun j ↦ walshExtendedOp_of_pos hk hα hsum ht₂_pos f j)
  have hstep1 : (S.realOperator t₁ u2 : FkSpace k) =
      (S.realOperator (t₁ + t₂) (walshProjToF0 α f) : FkSpace k) +
        (S.realOperator t₁ d2 : FkSpace k) := by
    rw [hu2_eq, map_add, Submodule.coe_add, ← ContinuousLinearMap.comp_apply,
      ← S.realOperator_add t₁ t₂ ht₁_pos.le ht₂_pos.le]
  have hstep2 : (S.realOperator t₁ d2 : FkSpace k) i =
      dirichletHalfLineOp (add_pos ht₁_pos ht₂_pos) ((f - walshProj α f) i) := by
    rw [walshF0Semigroup_eq_dirichletHalfLineOp hk hα hsum hg2_proj ht₁_pos i]
    exact (dirichletHalfLineOp_add ht₁_pos ht₂_pos _).symm
  change walshExtendedOp hk hα hsum (t₁ + t₂) f i x =
    (walshExtendedOp hk hα hsum t₁ (walshExtendedOp hk hα hsum t₂ f)) i x
  rw [walshExtendedOp_of_pos hk hα hsum (add_pos ht₁_pos ht₂_pos) f i, hright, hstep1,
    Pi.add_apply, ContinuousMap.add_apply, hstep2, ContinuousMap.add_apply]

/-- Strong continuity of `t ↦ walshExtendedOp hk hα hsum t f` on `(0, ∞)` for every
`f ∈ FkSpace k`. -/
theorem continuousOn_walshExtendedOp (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (f : FkSpace k) :
    ContinuousOn (fun t : ℝ ↦ walshExtendedOp hk hα hsum t f) (Set.Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := Set.mem_Ioi.mp ht₀
  set t₁ : ℝ := t₀ / 2
  have ht₁ : 0 < t₁ := half_pos ht₀_pos
  let S :=
    (walshF0Semigroup hk le_rfl hα (by simpa using hsum)).toStronglyContinuousSemigroup
  let u₁ : F0Submodule k :=
    ⟨walshExtendedOp hk hα hsum t₁ f, walshExtendedOp_mem_F0Submodule hk hα hsum ht₁ f⟩
  have hcont : ContinuousAt (fun t : ℝ ↦ (S.realOperator (t - t₁) u₁ : FkSpace k)) t₀ :=
    (continuous_subtype_val.comp ((S.continuous_realOperator_apply u₁).comp
      (continuous_id.sub continuous_const))).continuousAt
  have heq : Set.EqOn (fun t : ℝ ↦ (S.realOperator (t - t₁) u₁ : FkSpace k))
      (fun t : ℝ ↦ walshExtendedOp hk hα hsum t f) (Set.Ioi t₁) := fun t ht ↦ by
    have hsub : 0 ≤ t - t₁ := by rw [Set.mem_Ioi] at ht; linarith
    dsimp only [S]
    rw [← walshExtendedOp_coe_F0Submodule hk hα hsum (t - t₁) u₁,
      ← ContinuousLinearMap.comp_apply, ← walshExtendedOp_add hk hα hsum hsub ht₁.le,
      sub_add_cancel]
  have hc_t1 : ContinuousWithinAt (fun t : ℝ ↦ walshExtendedOp hk hα hsum t f)
      (Set.Ioi t₁) t₀ :=
    hcont.continuousWithinAt.congr (fun t ht ↦ (heq ht).symm)
      (heq (by change t₁ < t₀; exact half_lt_self ht₀_pos)).symm
  exact (hc_t1.continuousAt (Ioi_mem_nhds (half_lt_self ht₀_pos))).continuousWithinAt

/-- **Regularity-space discontinuity (Section 4.1, line 592)**:
`walshExtendedOp hk hα hsum t f → f` as `t → 0⁺` in `FkSpace k` if and only if
`f ∈ F0Submodule k`. -/
theorem tendsto_walshExtendedOp_nhdsGT_zero_iff (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (f : FkSpace k) :
    Tendsto (fun t : ℝ ↦ walshExtendedOp hk hα hsum t f) (𝓝[>] 0) (𝓝 f) ↔
      f ∈ F0Submodule k := by
  constructor
  · intro hlim
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        walshExtendedOp hk hα hsum t f ∈ (F0Submodule k : Set (FkSpace k)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact walshExtendedOp_mem_F0Submodule hk hα hsum (Set.mem_Ioi.mp ht) f
    exact (isClosed_F0Submodule k).mem_of_tendsto hlim hev
  · intro hf
    let f₀ : F0Submodule k := ⟨f, hf⟩
    let S :=
      (walshF0Semigroup hk le_rfl hα (by simpa using hsum)).toStronglyContinuousSemigroup
    have h0 := (S.continuous_realOperator_apply f₀).tendsto 0
    rw [S.realOperator_zero, ContinuousLinearMap.id_apply] at h0
    have hlim : Tendsto (fun t : ℝ ↦ (S.realOperator t f₀ : FkSpace k)) (𝓝[>] 0) (𝓝 f) :=
      (continuous_subtype_val.continuousAt.tendsto.comp h0).mono_left nhdsWithin_le_nhds
    exact hlim.congr fun t ↦ (walshExtendedOp_coe_F0Submodule hk hα hsum t f₀).symm

/-- Extended non-sticky Walsh semigroup on $C(S_k)$ conjugated from `walshExtendedOp` via
`rayContinuousEquivFk k`. -/
def walshExtendedSemigroupOnRay (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (t : ℝ) : C(RayUnion k, ℝ) →L[ℝ] C(RayUnion k, ℝ) :=
  ((rayContinuousEquivFk k).symm.toContinuousLinearEquiv : FkSpace k →L[ℝ] C(RayUnion k, ℝ)).comp
    ((walshExtendedOp hk hα hsum t).comp
      ((rayContinuousEquivFk k).toContinuousLinearEquiv : C(RayUnion k, ℝ) →L[ℝ] FkSpace k))

/-- Action of `rayContinuousEquivFk` on `walshExtendedSemigroupOnRay`. -/
@[simp, grind =]
theorem rayContinuousEquivFk_walshExtendedSemigroupOnRay (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1) (t : ℝ) (f : C(RayUnion k, ℝ)) :
    rayContinuousEquivFk k (walshExtendedSemigroupOnRay hk hα hsum t f) =
      walshExtendedOp hk hα hsum t (rayContinuousEquivFk k f) :=
  (rayContinuousEquivFk k).apply_symm_apply _

/-- For every `t > 0`, `walshExtendedSemigroupOnRay hk hα hsum t f ∈ starGraphSubmodule k`. -/
theorem walshExtendedSemigroupOnRay_mem_starGraphSubmodule (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1) {t : ℝ} (ht : 0 < t) (f : C(RayUnion k, ℝ)) :
    walshExtendedSemigroupOnRay hk hα hsum t f ∈ starGraphSubmodule k := by
  rw [← rayContinuousEquivFk_mem_F0Submodule_iff,
    rayContinuousEquivFk_walshExtendedSemigroupOnRay]
  exact walshExtendedOp_mem_F0Submodule hk hα hsum ht _

private lemma similarIsometry_realOperator_apply' {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : ContractionSemigroup X) (e : X ≃ₗᵢ[ℝ] Y) (t : ℝ) (x : X) :
    (S.similarIsometry e).toStronglyContinuousSemigroup.realOperator t (e x) =
      e (S.toStronglyContinuousSemigroup.realOperator t x) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ContractionSemigroup.similarIsometry_apply_apply, e.symm_apply_apply]

/-- On $C(K_{1,k}) \hookrightarrow C(S_k)$, `walshExtendedSemigroupOnRay` coincides with
`walshSemigroup` for all `t : ℝ`. -/
theorem walshExtendedSemigroupOnRay_starGraphToRayContinuous (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1) (t : ℝ) (f : C(StarGraph k, ℝ)) :
    walshExtendedSemigroupOnRay hk hα hsum t (starGraphToRayContinuous hk f) =
      starGraphToRayContinuous hk
        ((walshSemigroup hk le_rfl hα (by simpa using hsum)
          ).toStronglyContinuousSemigroup.realOperator t f) := by
  apply (rayContinuousEquivFk k).injective
  have hray : ∀ g : C(StarGraph k, ℝ),
      rayContinuousEquivFk k (starGraphToRayContinuous hk g) =
        (starGraphContinuousEquivF0 hk g : FkSpace k) := fun g ↦ by
    ext i x; simp
  have h1 : rayContinuousEquivFk k (starGraphToRayContinuous hk f) =
      (starGraphContinuousEquivF0 hk f : FkSpace k) :=
    hray f
  have h2 : rayContinuousEquivFk k (starGraphToRayContinuous hk
      ((walshSemigroup hk le_rfl hα (by simpa using hsum)
        ).toStronglyContinuousSemigroup.realOperator t f)) =
      ((walshF0Semigroup hk le_rfl hα (by simpa using hsum)
        ).toStronglyContinuousSemigroup.realOperator t
          (starGraphContinuousEquivF0 hk f) : FkSpace k) := by
    rw [hray]
    exact congrArg (fun u : F0Submodule k ↦ (u : FkSpace k))
      (similarIsometry_realOperator_apply'
        (walshSemigroup hk le_rfl hα (by simpa using hsum))
        (starGraphContinuousEquivF0 hk) t f).symm
  rw [rayContinuousEquivFk_walshExtendedSemigroupOnRay, h1, h2]
  exact walshExtendedOp_coe_F0Submodule hk hα hsum t (starGraphContinuousEquivF0 hk f)

/-- Semigroup law for `walshExtendedSemigroupOnRay` for all `t₁ ≥ 0, t₂ ≥ 0`. -/
theorem walshExtendedSemigroupOnRay_add (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    walshExtendedSemigroupOnRay hk hα hsum (t₁ + t₂) =
      (walshExtendedSemigroupOnRay hk hα hsum t₁).comp
        (walshExtendedSemigroupOnRay hk hα hsum t₂) := by
  ext f : 1
  apply (rayContinuousEquivFk k).injective
  simp only [ContinuousLinearMap.comp_apply, rayContinuousEquivFk_walshExtendedSemigroupOnRay]
  rw [walshExtendedOp_add hk hα hsum ht₁ ht₂, ContinuousLinearMap.comp_apply]

/-- Strong continuity of `t ↦ walshExtendedSemigroupOnRay hk hα hsum t f` on `(0, ∞)`. -/
theorem continuousOn_walshExtendedSemigroupOnRay (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (f : C(RayUnion k, ℝ)) :
    ContinuousOn (fun t : ℝ ↦ walshExtendedSemigroupOnRay hk hα hsum t f) (Set.Ioi 0) := by
  have hcomp : ContinuousOn (fun t : ℝ ↦
      (rayContinuousEquivFk k).symm (walshExtendedOp hk hα hsum t (rayContinuousEquivFk k f)))
      (Set.Ioi 0) :=
    (rayContinuousEquivFk k).symm.continuous.comp_continuousOn
      (continuousOn_walshExtendedOp hk hα hsum (rayContinuousEquivFk k f))
  exact hcomp.congr fun t _ ↦ rfl

/-- Right-continuity at `t = 0⁺` characterization in $C(S_k)$:
`walshExtendedSemigroupOnRay hk hα hsum t f → f` as `t → 0⁺` iff `f ∈ starGraphSubmodule k`. -/
theorem tendsto_walshExtendedSemigroupOnRay_nhdsGT_zero_iff (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1) (f : C(RayUnion k, ℝ)) :
    Tendsto (fun t : ℝ ↦ walshExtendedSemigroupOnRay hk hα hsum t f) (𝓝[>] 0) (𝓝 f) ↔
      f ∈ starGraphSubmodule k := by
  rw [← rayContinuousEquivFk_mem_F0Submodule_iff,
    ← tendsto_walshExtendedOp_nhdsGT_zero_iff hk hα hsum (rayContinuousEquivFk k f)]
  constructor
  · intro h
    have hc := ((rayContinuousEquivFk k).continuous.tendsto f).comp h
    exact hc.congr fun t ↦ (rayContinuousEquivFk_walshExtendedSemigroupOnRay hk hα hsum t f).symm
  · intro h
    have hc := ((rayContinuousEquivFk k).symm.continuous.tendsto (rayContinuousEquivFk k f)).comp h
    rw [(rayContinuousEquivFk k).symm_apply_apply] at hc
    exact hc.congr fun t ↦ rfl

/-- Concrete non-vacuity witness on $k = 3$ rays (`α = ![1/2, 1/3, 1/6]`):
1. Semigroup composition on `(0, ∞)` and agreement with `walshSemigroup` on $C(K_{1,3})$.
2. Strict failure of right-continuity at `0⁺` for $g_0 \in C(S_3) \setminus C(K_{1,3})$. -/
theorem exists_extendedWalshSemigroup_witness_fin_three :
    ∃ (α : Fin 3 → ℝ) (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1)
      (f : C(StarGraph 3, ℝ)) (g₀ : C(RayUnion 3, ℝ)),
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ →
        walshExtendedSemigroupOnRay (by omega : 1 ≤ 3) hα hsum (t₁ + t₂) g₀ =
          walshExtendedSemigroupOnRay (by omega : 1 ≤ 3) hα hsum t₁
            (walshExtendedSemigroupOnRay (by omega : 1 ≤ 3) hα hsum t₂ g₀)) ∧
      (∀ t : ℝ, walshExtendedSemigroupOnRay (by omega : 1 ≤ 3) hα hsum t
          (starGraphToRayContinuous (by omega : 1 ≤ 3) f) =
        starGraphToRayContinuous (by omega : 1 ≤ 3)
          ((walshSemigroup (by omega : 1 ≤ 3) le_rfl hα (by simpa using hsum)
            ).toStronglyContinuousSemigroup.realOperator t f)) ∧
      g₀ ∉ starGraphSubmodule 3 ∧
      ¬ Tendsto (fun t : ℝ ↦ walshExtendedSemigroupOnRay (by omega : 1 ≤ 3) hα hsum t g₀)
          (𝓝[>] 0) (𝓝 g₀) := by
  let α : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  have hα : ∀ i, 0 ≤ α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hsum : ∑ i : Fin 3, α i = 1 := by norm_num [Fin.sum_univ_three, α]
  let f0 : F0Submodule 3 := ⟨fun _ ↦ expDecayMap 1 one_pos, fun _ _ ↦ rfl⟩
  let f : C(StarGraph 3, ℝ) := (starGraphContinuousEquivF0 (by omega : 1 ≤ 3)).symm f0
  let g₀ : C(RayUnion 3, ℝ) :=
    (rayContinuousEquivFk 3).symm (fun i ↦ ContinuousMap.const ℝ≥0∞ (i : ℝ))
  have hg₀ : g₀ ∉ starGraphSubmodule 3 := fun hmem ↦ by
    have h01 := (mem_starGraphSubmodule_iff g₀).mp hmem 0 1
    simp [g₀] at h01
  exact ⟨α, hα, hsum, f, g₀,
    fun t₁ t₂ ht₁ ht₂ ↦ by
      rw [walshExtendedSemigroupOnRay_add (by omega) hα hsum ht₁ ht₂]; rfl,
    fun t ↦ walshExtendedSemigroupOnRay_starGraphToRayContinuous (by omega) hα hsum t f,
    hg₀,
    fun h ↦ hg₀ ((tendsto_walshExtendedSemigroupOnRay_nhdsGT_zero_iff (by omega) hα hsum g₀).mp h)⟩

end ExtendedWalshSemigroup

end Papers.arxiv_2406_16800
