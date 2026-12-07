module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Bolle, Ibrahim Jarra, Jeffery A.
   Secrest, "An Exposition on the Kaniadakis \kappa-Deformed Decay Differential Equation",
   arXiv:2409.16372 (v2), https://arxiv.org/abs/2409.16372. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16372.Basic
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Laplace Transform and Lagrange–Charpit Method (`arXiv:2409.16372v2`, §§4–5)

Formalizes Sections 4 and 5 of Bolle, Jarra, and Secrest (`arXiv:2409.16372v2`), solving the
$\kappa$-deformed decay ODE via the unilateral real Laplace transform and Lerch uniqueness, and
via the Lagrange–Charpit method of characteristics.

## Main declarations

* `Papers.«arxiv-2409.16372».realLaplaceTransform_add`,
  `Papers.«arxiv-2409.16372».realLaplaceTransform_const_mul`,
  `Papers.«arxiv-2409.16372».realLaplaceTransform_neg`,
  `Papers.«arxiv-2409.16372».realLaplaceTransform_hasDerivAt`,
  `Papers.«arxiv-2409.16372».integrableOn_exp_neg_mul_exp_neg`,
  `Papers.«arxiv-2409.16372».realLaplaceTransform_exp_neg`,
  `Papers.«arxiv-2409.16372».eq_exp_neg_of_realLaplaceTransform_eq`: linearity, derivative rule,
  exponential evaluation, and Lerch inverse-Laplace uniqueness for $(s + \alpha)^{-1}$.
* `Papers.«arxiv-2409.16372».solvesDecayODE_comp_kDualNum`,
  `Papers.«arxiv-2409.16372».realLaplaceTransform_decayODE_eq`,
  `Papers.«arxiv-2409.16372».realLaplaceTransform_kappaDecayODE_comp_eq`,
  `Papers.«arxiv-2409.16372».laplace_solve_decayODE`,
  `Papers.«arxiv-2409.16372».laplace_solve_decayODE_of_zero_eq_one`,
  `Papers.«arxiv-2409.16372».laplace_solve_kappaDecayODE`,
  `Papers.«arxiv-2409.16372».laplace_solve_kappaDecayODE_of_zero_eq_one`: global solution of the
  standard and $\kappa$-deformed decay ODEs on $\mathbb{R}$ via Laplace transforms and Lerch
  uniqueness (`eq_of_laplace_eq_of_continuousOn`), with integrability and decay proved from
  ODE energy bounds.
* `Papers.«arxiv-2409.16372».SolvesFirstOrderPDE`,
  `Papers.«arxiv-2409.16372».solvesFirstOrderPDE_iff_dotProduct`,
  `Papers.«arxiv-2409.16372».solvesFirstOrderPDE_iff_deriv`,
  `Papers.«arxiv-2409.16372».IsCharacteristicCurve`,
  `Papers.«arxiv-2409.16372».hasDerivAt_comp_characteristic`,
  `Papers.«arxiv-2409.16372».isCharacteristicCurve_comp_of_solvesFirstOrderPDE`,
  `Papers.«arxiv-2409.16372».lagrangeCharpit_ratios`,
  `Papers.«arxiv-2409.16372».lagrangeCharpit_ratios_kappaTransport_witness`,
  `Papers.«arxiv-2409.16372».lagrangeCharpit_ratio_xz`: Lagrange–Charpit formulation for
  first-order quasilinear PDEs, normal–tangent orthogonality, and characteristic propagation.
* `Papers.«arxiv-2409.16372».isCharacteristicCurve_kappaCanonical`,
  `Papers.«arxiv-2409.16372».kappaCharacteristic_y_eq`,
  `Papers.«arxiv-2409.16372».kappaCharacteristic_x_eq`,
  `Papers.«arxiv-2409.16372».kappaCharacteristic_phi_eq`,
  `Papers.«arxiv-2409.16372».kappaCharacteristic_phi_eq_kExp_neg`,
  `Papers.«arxiv-2409.16372».kappaCharacteristic_integral_eq`,
  `Papers.«arxiv-2409.16372».solvesFirstOrderPDE_kExp_neg`,
  `Papers.«arxiv-2409.16372».kappaDecayPDE_solve_of_initial`,
  `Papers.«arxiv-2409.16372».kappaDecayPDE_solve_prod_of_initial`,
  `Papers.«arxiv-2409.16372».kappaDecayPDE_iff_eq_kExp_neg`: unique characteristic curve
  coordinates, integral identity, and global uniqueness for the $\kappa$-decay PDE.

## Source correspondence

* `IOPLaTeXGuidelines.tex` (`arXiv:2409.16372v2`):
  - Lines 345–395 (`\section{Laplace Transform}`, `laplace_de`, `eqn:laplace_transformed`):
    `realLaplaceTransform_add`, `realLaplaceTransform_const_mul`, `realLaplaceTransform_neg`,
    `realLaplaceTransform_hasDerivAt`, `integrableOn_exp_neg_mul_exp_neg`,
    `realLaplaceTransform_exp_neg`, `eq_exp_neg_of_realLaplaceTransform_eq`,
    `solvesDecayODE_comp_kDualNum`, `realLaplaceTransform_decayODE_eq`,
    `realLaplaceTransform_kappaDecayODE_comp_eq`, `laplace_solve_decayODE`,
    `laplace_solve_decayODE_of_zero_eq_one`, `laplace_solve_kappaDecayODE`,
    `laplace_solve_kappaDecayODE_of_zero_eq_one`.
  - Lines 397–439 (`\section{Lagrange-Charpit Method}`, `gen_LCM`): `SolvesFirstOrderPDE`,
    `solvesFirstOrderPDE_iff_dotProduct`, `solvesFirstOrderPDE_iff_deriv`,
    `IsCharacteristicCurve`, `hasDerivAt_comp_characteristic`,
    `isCharacteristicCurve_comp_of_solvesFirstOrderPDE`, `lagrangeCharpit_ratios`,
    `lagrangeCharpit_ratios_kappaTransport_witness`, `lagrangeCharpit_ratio_xz`,
    `isCharacteristicCurve_kappaCanonical`, `kappaCharacteristic_y_eq`,
    `kappaCharacteristic_x_eq`, `kappaCharacteristic_phi_eq`,
    `kappaCharacteristic_phi_eq_kExp_neg`, `kappaCharacteristic_integral_eq`,
    `solvesFirstOrderPDE_kExp_neg`, `kappaDecayPDE_solve_of_initial`,
    `kappaDecayPDE_solve_prod_of_initial`, `kappaDecayPDE_iff_eq_kExp_neg`.

## Source discrepancies

None in Sections 4–5 (`arXiv:2409.16372v2`, lines 345–439).
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2409_16372

/-! ### 4. Laplace Transform -/

/-- Additivity of the real unilateral Laplace transform. -/
theorem realLaplaceTransform_add {f g : ℝ → ℝ} {σ : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-σ * t) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-σ * t) * g t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ f t + g t) σ =
      LaplaceTransform.realLaplaceTransform f σ +
        LaplaceTransform.realLaplaceTransform g σ := by
  simp only [LaplaceTransform.realLaplaceTransform_def, mul_add]
  exact integral_add hf hg

/-- Scalar homogeneity of the real unilateral Laplace transform. -/
theorem realLaplaceTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (σ : ℝ) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ c * f t) σ =
      c * LaplaceTransform.realLaplaceTransform f σ := by
  simp only [LaplaceTransform.realLaplaceTransform_def, mul_left_comm _ c]
  exact integral_const_mul c _

/-- Negation rule for the real unilateral Laplace transform. -/
theorem realLaplaceTransform_neg (f : ℝ → ℝ) (σ : ℝ) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ -f t) σ =
      -LaplaceTransform.realLaplaceTransform f σ := by
  simp only [LaplaceTransform.realLaplaceTransform_def, mul_neg]
  exact integral_neg _

/-- Laplace transform of a derivative: $\mathcal{L}\{g'\}(s) = s\,\mathcal{L}\{g\}(s) - g(0)$. -/
theorem realLaplaceTransform_hasDerivAt {g g' : ℝ → ℝ} {s : ℝ}
    (hg' : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t)
    (hint_g : IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0))
    (hint_g' : IntegrableOn (fun t ↦ Real.exp (-s * t) * g' t) (Ioi 0))
    (htend : Tendsto (fun t ↦ Real.exp (-s * t) * g t) atTop (𝓝 0)) :
    LaplaceTransform.realLaplaceTransform g' s =
      s * LaplaceTransform.realLaplaceTransform g s - g 0 := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun u ↦ Real.exp (-s * u) * g u)
        (-s * (Real.exp (-s * t) * g t) + Real.exp (-s * t) * g' t) t := by
    intro t ht
    have hexp : HasDerivAt (fun u ↦ Real.exp (-s * u)) (-s * Real.exp (-s * t)) t := by
      have hlin : HasDerivAt (fun u ↦ -s * u) (-s) t := by
        simpa using (hasDerivAt_id' t).const_mul (-s)
      exact ((Real.hasDerivAt_exp (-s * t)).comp t hlin).congr_deriv (by ring)
    exact (hexp.mul (hg' t ht)).congr_deriv (by ring)
  have hint_sum : IntegrableOn
      (fun t ↦ -s * (Real.exp (-s * t) * g t) + Real.exp (-s * t) * g' t) (Ioi 0) :=
    (hint_g.const_mul (-s)).add hint_g'
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_sum htend
  have hsplit : ∫ t in Ioi (0 : ℝ),
      (-s * (Real.exp (-s * t) * g t) + Real.exp (-s * t) * g' t) =
      -s * LaplaceTransform.realLaplaceTransform g s +
        LaplaceTransform.realLaplaceTransform g' s := by
    rw [integral_add (hint_g.const_mul (-s)) hint_g', integral_const_mul,
      LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def]
  rw [hsplit] at hftc
  have h0 : Real.exp (-s * 0) * g 0 = g 0 := by simp
  rw [h0] at hftc
  linarith

/-- Integrability of $t \mapsto e^{-s t} e^{-\alpha t}$ on $(0, \infty)$ for $s + \alpha > 0$. -/
theorem integrableOn_exp_neg_mul_exp_neg {α s : ℝ} (h : 0 < s + α) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * Real.exp (-α * t)) (Ioi 0) := by
  have hneg : -(s + α) < 0 := by linarith
  refine (integrableOn_exp_mul_Ioi hneg 0).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [← Real.exp_add]
  ring_nf

/-- Laplace transform of $t \mapsto e^{-\alpha t}$ for $s + \alpha > 0$:
$\mathcal{L}\{e^{-\alpha t}\}(s) = (s + \alpha)^{-1}$. -/
theorem realLaplaceTransform_exp_neg {α s : ℝ} (h : 0 < s + α) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ Real.exp (-α * t)) s = (s + α)⁻¹ := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  have heq : (fun t : ℝ ↦ Real.exp (-s * t) * Real.exp (-α * t)) =
      fun t ↦ Real.exp (-(s + α) * t) := by
    ext t
    rw [← Real.exp_add]
    ring_nf
  rw [heq, integral_exp_mul_Ioi (by linarith : -(s + α) < 0) 0]
  have hne : s + α ≠ 0 := h.ne'
  simp only [mul_zero, Real.exp_zero]
  field_simp [hne]

/-- Inverse Laplace transform uniqueness $\mathcal{L}^{-1}\{(s + \alpha)^{-1}\} = e^{-\alpha t}$
on $(0, \infty)$ via Lerch's theorem (line 384): any continuous function $g$ on $(0, \infty)$
whose real Laplace transform equals $(s + \alpha)^{-1}$ for all $s \ge s_0$ ($s_0 + \alpha > 0$)
satisfies $g(t) = e^{-\alpha t}$ for all $t > 0$. -/
theorem eq_exp_neg_of_realLaplaceTransform_eq {g : ℝ → ℝ} {α s₀ : ℝ}
    (hg_cont : ContinuousOn g (Ioi 0))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * g t) (Ioi 0))
    (hs₀ : 0 < s₀ + α)
    (hlap : ∀ s ≥ s₀, LaplaceTransform.realLaplaceTransform g s = (s + α)⁻¹)
    {t : ℝ} (ht : 0 < t) :
    g t = Real.exp (-α * t) := by
  have hexp_cont : ContinuousOn (fun u ↦ Real.exp (-α * u)) (Ioi 0) := by fun_prop
  have hexp_int : IntegrableOn (fun u ↦ Real.exp (-(s₀ * u)) * Real.exp (-α * u)) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_neg_mul_exp_neg hs₀
  have hlap_eq : ∀ s ≥ s₀,
      ∫ u in Ioi 0, Real.exp (-(s * u)) * g u =
        ∫ u in Ioi 0, Real.exp (-(s * u)) * Real.exp (-α * u) := by
    intro s hs
    have hsa : 0 < s + α := by linarith
    simp only [← neg_mul, ← LaplaceTransform.realLaplaceTransform_def]
    rw [hlap s hs, realLaplaceTransform_exp_neg hsa]
  exact eq_of_laplace_eq_of_continuousOn hg_cont hexp_cont hg_int hexp_int hlap_eq ht

/-- Rewriting the $\kappa$-decay ODE in the dual $\kappa$-number coordinate
$u \mapsto f(u^{\{\kappa\}})$ yields the classical decay ODE $g'(u) + g(u) = 0$. -/
theorem solvesDecayODE_comp_kDualNum {κ : ℝ} {f : ℝ → ℝ} (hf : SolvesKappaDecayODE κ f) :
    SolvesDecayODE (fun u ↦ f (Real.kDualNum κ u)) := by
  rw [solvesKappaDecayODE_iff] at hf
  rw [solvesDecayODE_iff]
  intro u
  have hcomp := (hf (Real.kDualNum κ u)).comp u (Real.hasDerivAt_kDualNum κ u)
  refine hcomp.congr_deriv ?_
  rw [Real.sqrt_one_add_sq_kDualNum]
  have hpos : Real.cosh (κ * u) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hpos]

private lemma continuous_of_solvesDecayODE {g : ℝ → ℝ} (hg : SolvesDecayODE g) :
    Continuous g := by
  rw [solvesDecayODE_iff] at hg
  exact continuous_iff_continuousAt.mpr fun u ↦ (hg u).continuousAt

private lemma abs_le_abs_zero_of_solvesDecayODE {g : ℝ → ℝ} (hg : SolvesDecayODE g)
    {u : ℝ} (hu : 0 ≤ u) : |g u| ≤ |g 0| := by
  rw [solvesDecayODE_iff] at hg
  have hE_deriv : ∀ t : ℝ, HasDerivAt (fun x ↦ g x ^ 2) (-2 * g t ^ 2) t := fun t ↦
    ((hasDerivAt_pow 2 (g t)).comp t (hg t)).congr_deriv (by ring)
  have hanti : AntitoneOn (fun x ↦ g x ^ 2) (Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_of_solvesDecayODE ((solvesDecayODE_iff g).mpr hg)).pow 2).continuousOn
    · exact fun t _ ↦ (hE_deriv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hE_deriv t).deriv]
      nlinarith [sq_nonneg (g t)]
  have hsq : g u ^ 2 ≤ g 0 ^ 2 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  exact sq_le_sq.mp hsq

private lemma hasDerivAt_comp_neg_of_solvesDecayODE {g : ℝ → ℝ} (hg : SolvesDecayODE g) (u : ℝ) :
    HasDerivAt (fun t ↦ g (-t)) (g (-u)) u := by
  rw [solvesDecayODE_iff] at hg
  exact ((hg (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)

private lemma abs_neg_le_exp_mul_abs_zero_of_solvesDecayODE {g : ℝ → ℝ} (hg : SolvesDecayODE g)
    (u : ℝ) : |g (-u)| ≤ Real.exp u * |g 0| := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x ↦ Real.exp (-2 * x) * g (-x) ^ 2) 0 t := by
    intro t
    have hexp : HasDerivAt (fun x ↦ Real.exp (-2 * x)) (-2 * Real.exp (-2 * t)) t := by
      have hlin : HasDerivAt (fun x ↦ -2 * x) (-2) t := by
        simpa using (hasDerivAt_id' t).const_mul (-2)
      exact ((Real.hasDerivAt_exp (-2 * t)).comp t hlin).congr_deriv (by ring)
    have hsq : HasDerivAt (fun x ↦ g (-x) ^ 2) (2 * g (-t) ^ 2) t := by
      have hc := (hasDerivAt_pow 2 (g (-t))).comp t (hasDerivAt_comp_neg_of_solvesDecayODE hg t)
      simpa only [Function.comp_def] using hc.congr_deriv (by ring)
    exact (hexp.mul hsq).congr_deriv (by ring)
  have hconst : Real.exp (-2 * u) * g (-u) ^ 2 = Real.exp (-2 * 0) * g (-0) ^ 2 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
      (fun t ↦ (hderiv t).deriv) u 0
  have hmul : g (-u) ^ 2 = (Real.exp u * g 0) ^ 2 := by
    have hpow : Real.exp (2 * u) * (Real.exp (-2 * u) * g (-u) ^ 2) =
        Real.exp (2 * u) * (Real.exp (-2 * 0) * g (-0) ^ 2) :=
      congrArg (fun z ↦ Real.exp (2 * u) * z) hconst
    have hleft : Real.exp (2 * u) * (Real.exp (-2 * u) * g (-u) ^ 2) = g (-u) ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    have hright : Real.exp (2 * u) * (Real.exp (-2 * 0) * g (-0) ^ 2) =
        (Real.exp u * g 0) ^ 2 := by
      have hexp2 : Real.exp (2 * u) = Real.exp u ^ 2 := by
        rw [sq, ← Real.exp_add]
        ring_nf
      simp only [mul_zero, Real.exp_zero, neg_zero, one_mul]
      rw [hexp2]
      ring
    linarith
  have hle : |g (-u)| ≤ |Real.exp u * g 0| := sq_le_sq.mp hmul.le
  rwa [abs_mul, abs_of_pos (Real.exp_pos u)] at hle

private lemma integrableOn_exp_neg_mul_of_solvesDecayODE {g : ℝ → ℝ} (hg : SolvesDecayODE g)
    {s : ℝ} (hs : 0 < s) : IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0) := by
  have hdom : IntegrableOn (fun t ↦ |g 0| * Real.exp (-s * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul |g 0|
  have hcont : Continuous (fun t ↦ Real.exp (-s * t) * g t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_of_solvesDecayODE hg))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le_abs_zero_of_solvesDecayODE hg ht.le)
    (Real.exp_pos (-s * t)).le

private lemma tendsto_exp_neg_mul_zero_of_solvesDecayODE {g : ℝ → ℝ} (hg : SolvesDecayODE g)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun t ↦ Real.exp (-s * t) * g t) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t ↦ |g 0| * Real.exp (-s * t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t ↦ Real.exp (-s * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
    simpa using hexp.const_mul |g 0|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le_abs_zero_of_solvesDecayODE hg ht)
    (Real.exp_pos (-s * t)).le

private lemma integrableOn_exp_neg_mul_neg_of_solvesDecayODE {g : ℝ → ℝ} (hg : SolvesDecayODE g)
    {s : ℝ} (hs : 1 < s) : IntegrableOn (fun t ↦ Real.exp (-s * t) * g (-t)) (Ioi 0) := by
  have hdom : IntegrableOn (fun t ↦ |g 0| * Real.exp (-(s - 1) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(s - 1) < 0) 0).const_mul |g 0|
  have hcont : Continuous (fun t ↦ Real.exp (-s * t) * g (-t)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_of_solvesDecayODE hg).comp continuous_neg))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hbd := mul_le_mul_of_nonneg_left
    (abs_neg_le_exp_mul_abs_zero_of_solvesDecayODE hg t) (Real.exp_pos (-s * t)).le
  refine hbd.trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, mul_comm (Real.exp _) |g 0|]
  congr 1
  ring_nf

private lemma tendsto_exp_neg_mul_neg_zero_of_solvesDecayODE {g : ℝ → ℝ} (hg : SolvesDecayODE g)
    {s : ℝ} (hs : 1 < s) : Tendsto (fun t ↦ Real.exp (-s * t) * g (-t)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t ↦ |g 0| * Real.exp (-(s - 1) * t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t ↦ Real.exp (-(s - 1) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using hexp.const_mul |g 0|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hbd := mul_le_mul_of_nonneg_left
    (abs_neg_le_exp_mul_abs_zero_of_solvesDecayODE hg t) (Real.exp_pos (-s * t)).le
  refine hbd.trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, mul_comm (Real.exp _) |g 0|]
  congr 1
  ring_nf

/-- Algebraic Laplace transform identity for any solution $g$ of $g' + g = 0$:
$\mathcal{L}\{g\}(s) = \frac{g(0)}{s + 1}$ for all $s > 0$. -/
theorem realLaplaceTransform_decayODE_eq {g : ℝ → ℝ} (hg : SolvesDecayODE g)
    {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform g s = g 0 / (s + 1) := by
  have hg' : ∀ t : ℝ, HasDerivAt g (-g t) t := (solvesDecayODE_iff g).mp hg
  have hint_g := integrableOn_exp_neg_mul_of_solvesDecayODE hg hs
  have hint_g' : IntegrableOn (fun t ↦ Real.exp (-s * t) * (-g t)) (Ioi 0) :=
    IntegrableOn.congr_fun hint_g.neg (fun _ _ ↦ by simp) measurableSet_Ioi
  have htend := tendsto_exp_neg_mul_zero_of_solvesDecayODE hg hs
  have hderiv_lap := realLaplaceTransform_hasDerivAt (fun t _ ↦ hg' t) hint_g hint_g' htend
  have hsum_zero : LaplaceTransform.realLaplaceTransform (fun t ↦ -g t + g t) s = 0 := by
    have hfn : (fun t : ℝ ↦ -g t + g t) = 0 := by ext t; simp
    rw [hfn, LaplaceTransform.realLaplaceTransform_zero]
  have hadd := realLaplaceTransform_add hint_g' hint_g
  rw [hsum_zero, hderiv_lap] at hadd
  have hs1 : s + 1 ≠ 0 := by linarith
  exact eq_div_of_mul_eq hs1 (by linarith)

/-- Algebraic Laplace transform identity for $u \mapsto f(u^{\{\kappa\}})$ when $f$ solves
the $\kappa$-decay ODE: $\mathcal{L}\{u \mapsto f(u^{\{\kappa\}})\}(s) = \frac{f(0)}{s + 1}$
for $s > 0$. -/
theorem realLaplaceTransform_kappaDecayODE_comp_eq {κ : ℝ} {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (fun u ↦ f (Real.kDualNum κ u)) s = f 0 / (s + 1) := by
  have h := realLaplaceTransform_decayODE_eq (solvesDecayODE_comp_kDualNum hf) hs
  simpa [Real.kDualNum_zero] using h

/-- Global solution of $g'(u) + g(u) = 0$ on $\mathbb{R}$ via the Laplace transform and Lerch
uniqueness (`eq_of_laplace_eq_of_continuousOn`), proved without extra integrability hypotheses
by combining the forward transform for $g(u)$ and the reflected transform for $g(-u)$. -/
theorem laplace_solve_decayODE {g : ℝ → ℝ} (hg : SolvesDecayODE g) (u : ℝ) :
    g u = g 0 * Real.exp (-u) := by
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · let h : ℝ → ℝ := fun t ↦ g (-t)
    have hh_cont : ContinuousOn h (Ioi 0) :=
      ((continuous_of_solvesDecayODE hg).comp continuous_neg).continuousOn
    have hexp_cont : ContinuousOn (fun t : ℝ ↦ g 0 * Real.exp t) (Ioi 0) := by fun_prop
    have hh_int2 : IntegrableOn (fun t ↦ Real.exp (-(2 * t)) * h t) (Ioi 0) := by
      simpa only [neg_mul] using integrableOn_exp_neg_mul_neg_of_solvesDecayODE hg (by norm_num)
    have hexp_int2 : IntegrableOn (fun t ↦ Real.exp (-(2 * t)) * (g 0 * Real.exp t)) (Ioi 0) := by
      have hbase := integrableOn_exp_neg_mul_exp_neg (α := -1) (s := 2) (by norm_num)
      refine IntegrableOn.congr_fun (hbase.const_mul (g 0)) (fun t _ ↦ ?_) measurableSet_Ioi
      simp only [neg_mul, neg_neg, one_mul]
      ring
    have hlap_eq : ∀ s ≥ (2 : ℝ),
        ∫ t in Ioi 0, Real.exp (-(s * t)) * h t =
          ∫ t in Ioi 0, Real.exp (-(s * t)) * (g 0 * Real.exp t) := by
      intro s hs
      have hs1 : 1 < s := by linarith
      have hint_h := integrableOn_exp_neg_mul_neg_of_solvesDecayODE hg hs1
      have htend_h := tendsto_exp_neg_mul_neg_zero_of_solvesDecayODE hg hs1
      have hderiv_lap := realLaplaceTransform_hasDerivAt
        (fun t _ ↦ hasDerivAt_comp_neg_of_solvesDecayODE hg t) hint_h hint_h htend_h
      have hs_sub : s - 1 ≠ 0 := by linarith
      have hlhs : LaplaceTransform.realLaplaceTransform h s = g 0 / (s - 1) := by
        have h0 : g (-0) = g 0 := by simp
        rw [h0] at hderiv_lap
        exact eq_div_of_mul_eq hs_sub (by linarith)
      have hrhs : LaplaceTransform.realLaplaceTransform (fun t ↦ g 0 * Real.exp t) s =
          g 0 / (s - 1) := by
        have heq : (fun t : ℝ ↦ g 0 * Real.exp t) = fun t ↦ g 0 * Real.exp (-(-1) * t) := by
          ext t; simp
        rw [heq, realLaplaceTransform_const_mul,
          realLaplaceTransform_exp_neg (α := -1) (by linarith)]
        ring
      simp only [← neg_mul, ← LaplaceTransform.realLaplaceTransform_def]
      exact hlhs.trans hrhs.symm
    have hlerch := eq_of_laplace_eq_of_continuousOn hh_cont hexp_cont hh_int2 hexp_int2 hlap_eq
    have hmem : -u ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
    have hval := hlerch hmem
    dsimp [h] at hval
    simpa using hval
  · simp
  · have hg_cont : ContinuousOn g (Ioi 0) := (continuous_of_solvesDecayODE hg).continuousOn
    have hexp_cont : ContinuousOn (fun t : ℝ ↦ g 0 * Real.exp (-t)) (Ioi 0) := by fun_prop
    have hg_int1 : IntegrableOn (fun t ↦ Real.exp (-(1 * t)) * g t) (Ioi 0) := by
      simpa only [neg_mul] using integrableOn_exp_neg_mul_of_solvesDecayODE hg one_pos
    have hexp_int1 :
        IntegrableOn (fun t ↦ Real.exp (-(1 * t)) * (g 0 * Real.exp (-t))) (Ioi 0) := by
      have hbase := integrableOn_exp_neg_mul_exp_neg (α := 1) (s := 1) (by norm_num)
      refine IntegrableOn.congr_fun (hbase.const_mul (g 0)) (fun t _ ↦ ?_) measurableSet_Ioi
      simp only [neg_mul, one_mul]
      ring
    have hlap_eq : ∀ s ≥ (1 : ℝ),
        ∫ t in Ioi 0, Real.exp (-(s * t)) * g t =
          ∫ t in Ioi 0, Real.exp (-(s * t)) * (g 0 * Real.exp (-t)) := by
      intro s hs
      have hlhs := realLaplaceTransform_decayODE_eq hg (by linarith : 0 < s)
      have hrhs : LaplaceTransform.realLaplaceTransform (fun t ↦ g 0 * Real.exp (-t)) s =
          g 0 / (s + 1) := by
        have heq : (fun t : ℝ ↦ g 0 * Real.exp (-t)) = fun t ↦ g 0 * Real.exp (-(1 : ℝ) * t) := by
          ext t; ring_nf
        rw [heq, realLaplaceTransform_const_mul,
          realLaplaceTransform_exp_neg (α := 1) (by linarith)]
        ring
      simp only [← neg_mul, ← LaplaceTransform.realLaplaceTransform_def]
      exact hlhs.trans hrhs.symm
    exact eq_of_laplace_eq_of_continuousOn hg_cont hexp_cont hg_int1 hexp_int1 hlap_eq hu_pos

/-- Laplace transform solution of the normalized decay IVP $g' + g = 0$, $g(0) = 1$. -/
theorem laplace_solve_decayODE_of_zero_eq_one {g : ℝ → ℝ} (hg : SolvesDecayODE g)
    (hg0 : g 0 = 1) (u : ℝ) : g u = Real.exp (-u) := by
  rw [laplace_solve_decayODE hg u, hg0, one_mul]

/-- Laplace transform solution of the $\kappa$-decay ODE on $\mathbb{R}$ for arbitrary initial
value $f(0)$: $f(x) = f(0)\,\exp_\kappa(-x)$. -/
theorem laplace_solve_kappaDecayODE {κ : ℝ} {f : ℝ → ℝ} (hf : SolvesKappaDecayODE κ f)
    (x : ℝ) : f x = f 0 * Real.kExp κ (-x) := by
  have hsol := laplace_solve_decayODE (solvesDecayODE_comp_kDualNum hf) (Real.kNum κ x)
  rw [Real.kDualNum_kNum, Real.kDualNum_zero, ← Real.kNum_neg] at hsol
  rw [Real.kExp_def]
  exact hsol

/-- Laplace transform solution of the normalized $\kappa$-decay IVP
$\sqrt{1 + \kappa^2 x^2}\,f'(x) + f(x) = 0$, $f(0) = 1$: $f(x) = \exp_\kappa(-x)$. -/
theorem laplace_solve_kappaDecayODE_of_zero_eq_one {κ : ℝ} {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) (hf0 : f 0 = 1) (x : ℝ) : f x = Real.kExp κ (-x) := by
  rw [laplace_solve_kappaDecayODE hf x, hf0, one_mul]

/-! ### 5. Lagrange–Charpit Method -/

/-- A differentiable function $F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ solves the
first-order quasilinear PDE
$a(x, y)\,\partial_x F(x, y) + b(x, y)\,\partial_y F(x, y) = c(x, y, F(x, y))$ on $\mathbb{R}^2$
if its total Fréchet derivative $L$ exists at every $(x, y)$ and satisfies
$a(x, y)\,L(1, 0) + b(x, y)\,L(0, 1) = c(x, y, F(x, y))$. -/
def SolvesFirstOrderPDE (a b : ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, ∃ L : ℝ × ℝ →L[ℝ] ℝ,
    HasFDerivAt (fun p : ℝ × ℝ ↦ F p.1 p.2) L (x, y) ∧
      a x y * L (1, 0) + b x y * L (0, 1) = c x y (F x y)

/-- Pointwise Fréchet-derivative characterization of `SolvesFirstOrderPDE`. -/
lemma solvesFirstOrderPDE_iff (a b : ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ) :
    SolvesFirstOrderPDE a b c F ↔
      ∀ x y : ℝ, ∃ L : ℝ × ℝ →L[ℝ] ℝ,
        HasFDerivAt (fun p : ℝ × ℝ ↦ F p.1 p.2) L (x, y) ∧
          a x y * L (1, 0) + b x y * L (0, 1) = c x y (F x y) := by
  rfl

/-- Normal–tangent orthogonality formulation of `SolvesFirstOrderPDE`: at each point $(x, y)$,
the characteristic direction $(a(x, y), b(x, y), c(x, y, F(x, y)))$ is orthogonal to the
surface normal $(\partial_x F(x, y), \partial_y F(x, y), -1)$. -/
theorem solvesFirstOrderPDE_iff_dotProduct (a b : ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℝ)
    (F : ℝ → ℝ → ℝ) :
    SolvesFirstOrderPDE a b c F ↔
      ∀ x y : ℝ, ∃ fx fy : ℝ,
        HasDerivAt (fun t ↦ F t y) fx x ∧
        HasDerivAt (fun s ↦ F x s) fy y ∧
        DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (x, y) ∧
        ![a x y, b x y, c x y (F x y)] ⬝ᵥ ![fx, fy, -1] = 0 := by
  rw [solvesFirstOrderPDE_iff]
  constructor
  · intro hF x y
    obtain ⟨L, hL, hPDE⟩ := hF x y
    have hfx : HasDerivAt (fun t ↦ F t y) (L (1, 0)) x := by
      simpa only [Function.comp_def] using
        hL.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    have hfy : HasDerivAt (fun s ↦ F x s) (L (0, 1)) y := by
      simpa only [Function.comp_def] using
        hL.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    refine ⟨L (1, 0), L (0, 1), hfx, hfy, hL.differentiableAt, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  · intro h x y
    obtain ⟨fx, fy, hfx, hfy, hdiff, hdot⟩ := h x y
    have hL := hdiff.hasFDerivAt
    have hfx' : HasDerivAt (fun t ↦ F t y)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (x, y) (1, 0)) x := by
      simpa only [Function.comp_def] using
        hL.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    have hfy' : HasDerivAt (fun s ↦ F x s)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (x, y) (0, 1)) y := by
      simpa only [Function.comp_def] using
        hL.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    have e1 : fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (x, y) (1, 0) = fx := hfx'.unique hfx
    have e2 : fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (x, y) (0, 1) = fy := hfy'.unique hfy
    refine ⟨fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (x, y), hL, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hdot
    rw [e1, e2]
    linarith

/-- Partial-derivative formulation of `SolvesFirstOrderPDE` using `deriv`. -/
theorem solvesFirstOrderPDE_iff_deriv (a b : ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ) :
    SolvesFirstOrderPDE a b c F ↔
      (∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ F q.1 q.2) p) ∧
        ∀ x y : ℝ,
          a x y * deriv (fun t ↦ F t y) x + b x y * deriv (fun s ↦ F x s) y = c x y (F x y) := by
  rw [solvesFirstOrderPDE_iff_dotProduct]
  constructor
  · intro h
    refine ⟨fun p ↦ (h p.1 p.2).choose_spec.choose_spec.2.2.1, fun x y ↦ ?_⟩
    obtain ⟨fx, fy, hfx, hfy, _, hdot⟩ := h x y
    rw [hfx.deriv, hfy.deriv]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hdot
    linarith
  · rintro ⟨hdiff, hpde⟩ x y
    have hL := (hdiff (x, y)).hasFDerivAt
    have hfx : HasDerivAt (fun t ↦ F t y)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (x, y) (1, 0)) x := by
      simpa only [Function.comp_def] using
        hL.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    have hfy : HasDerivAt (fun s ↦ F x s)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (x, y) (0, 1)) y := by
      simpa only [Function.comp_def] using
        hL.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    refine ⟨_, _, hfx, hfy, hdiff (x, y), ?_⟩
    have hp := hpde x y
    rw [← hfx.deriv, ← hfy.deriv]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith

/-- A triple of curves $(x(\sigma), y(\sigma), \varphi(\sigma))$ is a characteristic curve for
$(a, b, c)$ if $dx/d\sigma = a(x, y)$, $dy/d\sigma = b(x, y)$, and
$d\varphi/d\sigma = c(x, y, \varphi)$. -/
def IsCharacteristicCurve (a b : ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℝ) (x y φ : ℝ → ℝ) : Prop :=
  ∀ σ : ℝ,
    HasDerivAt x (a (x σ) (y σ)) σ ∧
    HasDerivAt y (b (x σ) (y σ)) σ ∧
    HasDerivAt φ (c (x σ) (y σ) (φ σ)) σ

/-- Pointwise characterization of `IsCharacteristicCurve`. -/
lemma isCharacteristicCurve_iff (a b : ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℝ) (x y φ : ℝ → ℝ) :
    IsCharacteristicCurve a b c x y φ ↔
      ∀ σ : ℝ,
        HasDerivAt x (a (x σ) (y σ)) σ ∧
        HasDerivAt y (b (x σ) (y σ)) σ ∧
        HasDerivAt φ (c (x σ) (y σ) (φ σ)) σ := by
  rfl

/-- Characteristic ODE propagation: if $F$ solves the first-order PDE and $(x(\sigma), y(\sigma))$
solves the base characteristic equations $x' = a(x, y)$, $y' = b(x, y)$, then
$\varphi(\sigma) = F(x(\sigma), y(\sigma))$ satisfies $\varphi'(\sigma) = c(x(\sigma), y(\sigma),
\varphi(\sigma))$. -/
theorem hasDerivAt_comp_characteristic {a b : ℝ → ℝ → ℝ} {c : ℝ → ℝ → ℝ → ℝ}
    {F : ℝ → ℝ → ℝ} {x y : ℝ → ℝ} (hF : SolvesFirstOrderPDE a b c F)
    (hx : ∀ σ : ℝ, HasDerivAt x (a (x σ) (y σ)) σ)
    (hy : ∀ σ : ℝ, HasDerivAt y (b (x σ) (y σ)) σ) (σ : ℝ) :
    HasDerivAt (fun s ↦ F (x s) (y s)) (c (x σ) (y σ) (F (x σ) (y σ))) σ := by
  rw [solvesFirstOrderPDE_iff] at hF
  obtain ⟨L, hL, hPDE⟩ := hF (x σ) (y σ)
  have hcomp := hL.comp_hasDerivAt σ ((hx σ).prodMk (hy σ))
  refine hcomp.congr_deriv ?_
  have hvec : (a (x σ) (y σ), b (x σ) (y σ)) =
      a (x σ) (y σ) • ((1 : ℝ), (0 : ℝ)) + b (x σ) (y σ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hPDE]

/-- Pulling back a PDE solution $F$ along a base characteristic curve $(x, y)$ produces a full
characteristic curve $(x, y, \sigma \mapsto F(x(\sigma), y(\sigma)))$. -/
theorem isCharacteristicCurve_comp_of_solvesFirstOrderPDE {a b : ℝ → ℝ → ℝ}
    {c : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {x y : ℝ → ℝ} (hF : SolvesFirstOrderPDE a b c F)
    (hx : ∀ σ : ℝ, HasDerivAt x (a (x σ) (y σ)) σ)
    (hy : ∀ σ : ℝ, HasDerivAt y (b (x σ) (y σ)) σ) :
    IsCharacteristicCurve a b c x y (fun σ ↦ F (x σ) (y σ)) := by
  rw [isCharacteristicCurve_iff]
  intro σ
  exact ⟨hx σ, hy σ, hasDerivAt_comp_characteristic hF hx hy σ⟩

/-- Lagrange–Charpit ratio identity $\frac{dx}{a} = \frac{dy}{b} = \frac{d\varphi}{c}$ along a
characteristic curve wherever $a, b, c \ne 0$. -/
theorem lagrangeCharpit_ratios {a b : ℝ → ℝ → ℝ} {c : ℝ → ℝ → ℝ → ℝ} {x y φ : ℝ → ℝ}
    (hc : IsCharacteristicCurve a b c x y φ) {σ : ℝ}
    (ha : a (x σ) (y σ) ≠ 0) (hb : b (x σ) (y σ) ≠ 0) (hc₀ : c (x σ) (y σ) (φ σ) ≠ 0) :
    deriv x σ / a (x σ) (y σ) = deriv y σ / b (x σ) (y σ) ∧
      deriv y σ / b (x σ) (y σ) = deriv φ σ / c (x σ) (y σ) (φ σ) := by
  rw [isCharacteristicCurve_iff] at hc
  obtain ⟨hx, hy, hφ⟩ := hc σ
  rw [hx.deriv, hy.deriv, hφ.deriv, div_self ha, div_self hb, div_self hc₀]
  exact ⟨rfl, rfl⟩

/-- Two-term Lagrange–Charpit ratio identity $\frac{dx}{a} = \frac{d\varphi}{c}$ wherever
$a, c \ne 0$ (applicable even when $b = 0$). -/
theorem lagrangeCharpit_ratio_xz {a b : ℝ → ℝ → ℝ} {c : ℝ → ℝ → ℝ → ℝ} {x y φ : ℝ → ℝ}
    (hc : IsCharacteristicCurve a b c x y φ) {σ : ℝ}
    (ha : a (x σ) (y σ) ≠ 0) (hc₀ : c (x σ) (y σ) (φ σ) ≠ 0) :
    deriv x σ / a (x σ) (y σ) = deriv φ σ / c (x σ) (y σ) (φ σ) := by
  rw [isCharacteristicCurve_iff] at hc
  obtain ⟨hx, _, hφ⟩ := hc σ
  rw [hx.deriv, hφ.deriv, div_self ha, div_self hc₀]

/-- Non-degenerate characteristic curve $(\sigma^{\{\kappa\}}, \sigma, e^{-\sigma})$ for the
two-variable $\kappa$-transport PDE $\sqrt{1 + \kappa^2 x^2}\,\partial_x F + \partial_y F = -F$,
witnessing all three denominators $a, b, c \ne 0$ simultaneously in `lagrangeCharpit_ratios`. -/
theorem lagrangeCharpit_ratios_kappaTransport_witness (κ σ : ℝ) :
    IsCharacteristicCurve (fun x _ ↦ √(1 + κ ^ 2 * x ^ 2)) (fun _ _ ↦ 1) (fun _ _ u ↦ -u)
      (Real.kDualNum κ) id (fun s ↦ Real.exp (-s)) ∧
    deriv (Real.kDualNum κ) σ / √(1 + κ ^ 2 * Real.kDualNum κ σ ^ 2) = deriv id σ / 1 ∧
    deriv id σ / 1 = deriv (fun s ↦ Real.exp (-s)) σ / (-Real.exp (-σ)) := by
  have hchar : IsCharacteristicCurve (fun x _ ↦ √(1 + κ ^ 2 * x ^ 2)) (fun _ _ ↦ 1)
      (fun _ _ u ↦ -u) (Real.kDualNum κ) id (fun s ↦ Real.exp (-s)) := by
    rw [isCharacteristicCurve_iff]
    intro s
    refine ⟨?_, hasDerivAt_id' s, ?_⟩
    · simpa [Real.sqrt_one_add_sq_kDualNum] using Real.hasDerivAt_kDualNum κ s
    · exact ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
  have ha : √(1 + κ ^ 2 * Real.kDualNum κ σ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc₀ : -Real.exp (-σ) ≠ 0 := neg_ne_zero.mpr (Real.exp_pos _).ne'
  obtain ⟨hr1, hr2⟩ := lagrangeCharpit_ratios hchar ha one_ne_zero hc₀
  exact ⟨hchar, hr1, hr2⟩

/-- The canonical characteristic curve $(u^{\{\kappa\}}, y_0, e^{-\sigma})$ solves the
Lagrange–Charpit characteristic system for $a(x, y) = \sqrt{1 + \kappa^2 x^2}$, $b = 0$,
$c(x, y, u) = -u$. -/
theorem isCharacteristicCurve_kappaCanonical (κ y₀ : ℝ) :
    IsCharacteristicCurve (fun x _ ↦ √(1 + κ ^ 2 * x ^ 2)) (fun _ _ ↦ 0)
      (fun _ _ u ↦ -u) (Real.kDualNum κ) (fun _ ↦ y₀) (fun σ ↦ Real.exp (-σ)) := by
  rw [isCharacteristicCurve_iff]
  intro σ
  refine ⟨?_, hasDerivAt_const σ y₀, ?_⟩
  · simpa [Real.sqrt_one_add_sq_kDualNum] using Real.hasDerivAt_kDualNum κ σ
  · exact ((Real.hasDerivAt_exp (-σ)).comp σ (hasDerivAt_neg σ)).congr_deriv (by ring)

/-- Constancy $y(\sigma) = y_0$ along any characteristic curve of the $\kappa$-decay system
starting at $y(0) = y_0$. -/
theorem kappaCharacteristic_y_eq {κ y₀ : ℝ} {x y φ : ℝ → ℝ}
    (hchar : IsCharacteristicCurve (fun x _ ↦ √(1 + κ ^ 2 * x ^ 2)) (fun _ _ ↦ 0)
      (fun _ _ u ↦ -u) x y φ)
    (hy0 : y 0 = y₀) (σ : ℝ) :
    y σ = y₀ := by
  rw [isCharacteristicCurve_iff] at hchar
  have hconst : y σ = y 0 := is_const_of_deriv_eq_zero
    (fun t ↦ (hchar t).2.1.differentiableAt) (fun t ↦ (hchar t).2.1.deriv) σ 0
  exact hconst.trans hy0

private lemma kappaCharacteristic_kNum_eq {κ : ℝ} {x y φ : ℝ → ℝ}
    (hchar : IsCharacteristicCurve (fun x _ ↦ √(1 + κ ^ 2 * x ^ 2)) (fun _ _ ↦ 0)
      (fun _ _ u ↦ -u) x y φ)
    (hx0 : x 0 = 0) (σ : ℝ) :
    Real.kNum κ (x σ) = σ := by
  rw [isCharacteristicCurve_iff] at hchar
  have hk_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.kNum κ (x s) - s) 0 t := fun t ↦ by
    have hcomp := (Real.hasDerivAt_kNum κ (x t)).comp t (hchar t).1
    have hsqrt : √(1 + κ ^ 2 * x t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1 : HasDerivAt (fun s ↦ Real.kNum κ (x s)) 1 t :=
      hcomp.congr_deriv (by field_simp [hsqrt])
    exact (h1.sub (hasDerivAt_id' t)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hk_deriv t).differentiableAt)
    (fun t ↦ (hk_deriv t).deriv) σ 0
  rw [hx0, Real.kNum_zero, sub_zero] at hconst
  linarith

/-- Spatial trajectory $x(\sigma) = \sigma^{\{\kappa\}}$ along any characteristic curve of the
$\kappa$-decay system starting at $x(0) = 0$. -/
theorem kappaCharacteristic_x_eq {κ : ℝ} {x y φ : ℝ → ℝ}
    (hchar : IsCharacteristicCurve (fun x _ ↦ √(1 + κ ^ 2 * x ^ 2)) (fun _ _ ↦ 0)
      (fun _ _ u ↦ -u) x y φ)
    (hx0 : x 0 = 0) (σ : ℝ) :
    x σ = Real.kDualNum κ σ := by
  have h := congrArg (Real.kDualNum κ) (kappaCharacteristic_kNum_eq hchar hx0 σ)
  rwa [Real.kDualNum_kNum] at h

/-- Value trajectory $\varphi(\sigma) = e^{-\sigma}$ along any characteristic curve of the
$\kappa$-decay system starting at $\varphi(0) = 1$. -/
theorem kappaCharacteristic_phi_eq {κ : ℝ} {x y φ : ℝ → ℝ}
    (hchar : IsCharacteristicCurve (fun x _ ↦ √(1 + κ ^ 2 * x ^ 2)) (fun _ _ ↦ 0)
      (fun _ _ u ↦ -u) x y φ)
    (hφ0 : φ 0 = 1) (σ : ℝ) :
    φ σ = Real.exp (-σ) := by
  rw [isCharacteristicCurve_iff] at hchar
  exact laplace_solve_decayODE_of_zero_eq_one ((solvesDecayODE_iff φ).mpr fun t ↦ (hchar t).2.2)
    hφ0 σ

/-- Relation $\varphi(\sigma) = \exp_\kappa(-x(\sigma))$ along any characteristic curve of the
$\kappa$-decay system starting at $(x(0), \varphi(0)) = (0, 1)$ (line 438). -/
theorem kappaCharacteristic_phi_eq_kExp_neg {κ : ℝ} {x y φ : ℝ → ℝ}
    (hchar : IsCharacteristicCurve (fun x _ ↦ √(1 + κ ^ 2 * x ^ 2)) (fun _ _ ↦ 0)
      (fun _ _ u ↦ -u) x y φ)
    (hx0 : x 0 = 0) (hφ0 : φ 0 = 1) (σ : ℝ) :
    φ σ = Real.kExp κ (-x σ) := by
  rw [kappaCharacteristic_phi_eq hchar hφ0 σ, Real.kExp_def]
  dsimp only
  rw [Real.kNum_neg, kappaCharacteristic_kNum_eq hchar hx0 σ]

/-- Separated integral identity $\int_1^{\varphi(\sigma)} u^{-1}\,du =
-\int_0^{x(\sigma)} (1 + \kappa^2 t^2)^{-1/2}\,dt$ along any characteristic curve of the
$\kappa$-decay system starting at $(x(0), \varphi(0)) = (0, 1)$ (line 434). -/
theorem kappaCharacteristic_integral_eq {κ : ℝ} {x y φ : ℝ → ℝ}
    (hchar : IsCharacteristicCurve (fun x _ ↦ √(1 + κ ^ 2 * x ^ 2)) (fun _ _ ↦ 0)
      (fun _ _ u ↦ -u) x y φ)
    (hx0 : x 0 = 0) (hφ0 : φ 0 = 1) (σ : ℝ) :
    (∫ u in (1 : ℝ)..φ σ, u⁻¹) = -∫ t in (0 : ℝ)..x σ, (√(1 + κ ^ 2 * t ^ 2))⁻¹ := by
  rw [kappaCharacteristic_phi_eq hchar hφ0 σ, integral_inv_of_pos zero_lt_one (Real.exp_pos _),
    div_one, Real.log_exp, Real.intervalIntegral_div_sqrt_eq_kNum_sub, Real.kNum_zero, sub_zero,
    kappaCharacteristic_kNum_eq hchar hx0 σ]

/-- Verification that $(x, y) \mapsto \exp_\kappa(-x)$ solves the $\kappa$-decay PDE. -/
theorem solvesFirstOrderPDE_kExp_neg (κ : ℝ) :
    SolvesFirstOrderPDE (fun x _ ↦ √(1 + κ ^ 2 * x ^ 2)) (fun _ _ ↦ 0)
      (fun _ _ u ↦ -u) (fun x _ ↦ Real.kExp κ (-x)) := by
  rw [solvesFirstOrderPDE_iff_deriv]
  have hF_diff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Real.kExp κ (-q.1)) p :=
    fun p ↦ (Real.hasDerivAt_kExp_neg κ p.1).differentiableAt.comp p differentiableAt_fst
  refine ⟨hF_diff, fun x _ ↦ ?_⟩
  have hderiv := (Real.hasDerivAt_kExp_neg κ x).deriv
  have hpos : √(1 + κ ^ 2 * x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hderiv, zero_mul, add_zero]
  field_simp [hpos]

/-- Global uniqueness for the $\kappa$-decay PDE with initial value $F(0, y_0) = 1$, proved via
the Lagrange–Charpit method by pulling back along the canonical characteristic curve. -/
theorem kappaDecayPDE_solve_of_initial {κ : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : SolvesFirstOrderPDE (fun x _ ↦ √(1 + κ ^ 2 * x ^ 2)) (fun _ _ ↦ 0)
      (fun _ _ u ↦ -u) F)
    (hinit : ∀ y₀ : ℝ, F 0 y₀ = 1) (x y : ℝ) :
    F x y = Real.kExp κ (-x) := by
  have hx : ∀ σ : ℝ, HasDerivAt (Real.kDualNum κ) (√(1 + κ ^ 2 * Real.kDualNum κ σ ^ 2)) σ :=
    fun σ ↦ by simpa [Real.sqrt_one_add_sq_kDualNum] using Real.hasDerivAt_kDualNum κ σ
  have hy : ∀ σ : ℝ, HasDerivAt (fun _ : ℝ ↦ y) 0 σ := fun σ ↦ hasDerivAt_const σ y
  have hchar := isCharacteristicCurve_comp_of_solvesFirstOrderPDE hF hx hy
  have hx0 : Real.kDualNum κ 0 = 0 := Real.kDualNum_zero κ
  have hφ0 : F (Real.kDualNum κ 0) y = 1 := by rw [hx0]; exact hinit y
  have huniq := kappaCharacteristic_phi_eq_kExp_neg hchar hx0 hφ0 (Real.kNum κ x)
  simpa [Real.kDualNum_kNum] using huniq

/-- Product-domain (`ℝ × ℝ → ℝ`) formulation of global uniqueness for the $\kappa$-decay PDE. -/
theorem kappaDecayPDE_solve_prod_of_initial {κ : ℝ} {F : ℝ × ℝ → ℝ}
    (hdiff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ F p)
    (hpde : ∀ p : ℝ × ℝ,
      √(1 + κ ^ 2 * p.1 ^ 2) * deriv (fun t ↦ F (t, p.2)) p.1 +
        0 * deriv (fun s ↦ F (p.1, s)) p.2 = -F p)
    (hinit : ∀ y₀ : ℝ, F (0, y₀) = 1) (p : ℝ × ℝ) :
    F p = Real.kExp κ (-p.1) := by
  have hF : SolvesFirstOrderPDE (fun x _ ↦ √(1 + κ ^ 2 * x ^ 2)) (fun _ _ ↦ 0)
      (fun _ _ u ↦ -u) (fun x y ↦ F (x, y)) :=
    (solvesFirstOrderPDE_iff_deriv _ _ _ _).mpr ⟨hdiff, fun x y ↦ hpde (x, y)⟩
  exact kappaDecayPDE_solve_of_initial hF hinit p.1 p.2

/-- Exact characterization of the normalized $\kappa$-decay PDE IVP:
$F(x, y) = \exp_\kappa(-x)$ for all $(x, y) \in \mathbb{R}^2$. -/
theorem kappaDecayPDE_iff_eq_kExp_neg (κ : ℝ) (F : ℝ → ℝ → ℝ) :
    (SolvesFirstOrderPDE (fun x _ ↦ √(1 + κ ^ 2 * x ^ 2)) (fun _ _ ↦ 0)
      (fun _ _ u ↦ -u) F ∧ ∀ y₀ : ℝ, F 0 y₀ = 1) ↔
      ∀ x y : ℝ, F x y = Real.kExp κ (-x) := by
  constructor
  · rintro ⟨hF, hinit⟩ x y
    exact kappaDecayPDE_solve_of_initial hF hinit x y
  · intro h
    have hF : F = fun x _ ↦ Real.kExp κ (-x) := funext fun x ↦ funext fun y ↦ h x y
    subst hF
    refine ⟨solvesFirstOrderPDE_kExp_neg κ, fun _ ↦ ?_⟩
    simp

end Papers.arxiv_2409_16372
