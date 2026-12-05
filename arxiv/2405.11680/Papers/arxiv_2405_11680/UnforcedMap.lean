module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2405_11680/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Unforced Bistable Arctangent Map and Critical Parameters (`arXiv:2405.11680v1`)

This module formalizes the one-dimensional bistable arctangent family
$f_\beta(x) = \alpha \arctan(x) + \beta$ ($\alpha > 1$), its spatial derivative
$f'(x) = \alpha / (1 + x^2)$, its fixed-point classifier $x - \alpha\arctan(x)$, the critical
saddle-node values $x^* = \sqrt{\alpha - 1}$ and $\beta^* = \alpha\arctan(x^*) - x^*$, the
$1$-Lipschitz bound on $\ln f'$, and the extended-real extension
$f_\beta : \overline{\mathbb{R}} \to \mathbb{R}$ from Section 3 and Appendix A of Ashwin, Newman,
and Römer (`arXiv:2405.11680v1`).

## Main declarations

* `unforcedMap`, `fiberDeriv`, `fixedGap`: $f_\beta$, $f'$, and $x \mapsto x - \alpha\arctan(x)$.
* `critPt`, `critParam`, `critPt_pos`, `critParam_pos`, `critPt_two`, `critParam_two`:
  critical coordinates $x^*$ and $\beta^*$.
* `lipschitzWith_log_fiberDeriv`: $x \mapsto \ln f'(x)$ is $1$-Lipschitz on $\mathbb{R}$.
* `extFiberMap`, `continuous_extFiberMap`, `extFiberMap_strictMono`: extended-real extension
  $f_\beta \colon \overline{\mathbb{R}} \to \mathbb{R}$.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2405_11680

/-! ### Unforced map, derivative, and critical parameters -/

/-- The unforced bistable map $f_\beta(x) = \alpha \arctan(x) + \beta$ for $\alpha > 1$. -/
noncomputable def unforcedMap (α β x : ℝ) : ℝ := α * Real.arctan x + β

/-- Definitional unfolding of `unforcedMap`. -/
lemma unforcedMap_def (α β x : ℝ) : unforcedMap α β x = α * Real.arctan x + β := rfl

/-- The derivative $f'(x) = \frac{\alpha}{1 + x^2}$ (independent of $\beta$). -/
noncomputable def fiberDeriv (α x : ℝ) : ℝ := α / (1 + x ^ 2)

/-- Definitional unfolding of `fiberDeriv`. -/
lemma fiberDeriv_def (α x : ℝ) : fiberDeriv α x = α / (1 + x ^ 2) := rfl

/-- The fixed-point classifier $x \mapsto x - \alpha \arctan(x)$, vanishing iff $f_\beta(x) = x$ at
$\beta = x - \alpha \arctan(x)$. -/
noncomputable def fixedGap (α x : ℝ) : ℝ := x - α * Real.arctan x

/-- Definitional unfolding of `fixedGap`. -/
lemma fixedGap_def (α x : ℝ) : fixedGap α x = x - α * Real.arctan x := rfl

/-- Critical coordinate $x^* = \sqrt{\alpha - 1} > 0$ where $f'(x^*) = 1$. -/
noncomputable def critPt (α : ℝ) : ℝ := Real.sqrt (α - 1)

/-- Definitional unfolding of `critPt`. -/
lemma critPt_def (α : ℝ) : critPt α = Real.sqrt (α - 1) := rfl

/-- Critical bifurcation parameter $\beta^* = \alpha \arctan(x^*) - x^* > 0$ at which the
saddle-node collision occurs. -/
noncomputable def critParam (α : ℝ) : ℝ := α * Real.arctan (critPt α) - critPt α

/-- Definitional unfolding of `critParam`. -/
lemma critParam_def (α : ℝ) : critParam α = α * Real.arctan (critPt α) - critPt α := rfl

/-- For $\alpha > 1$, $x^* = \sqrt{\alpha - 1}$ is strictly positive. -/
lemma critPt_pos {α : ℝ} (hα : 1 < α) : 0 < critPt α :=
  Real.sqrt_pos.mpr (by linarith)

/-- The square of $x^*$ equals $\alpha - 1$. -/
lemma sq_critPt {α : ℝ} (hα : 1 < α) : critPt α ^ 2 = α - 1 :=
  Real.sq_sqrt (by linarith)

/-- For $\alpha = 2$, $x^* = 1$. -/
@[simp]
lemma critPt_two : critPt 2 = 1 := by
  norm_num [critPt_def]

/-- For $\alpha = 2$, $\beta^* = \frac{\pi}{2} - 1$. -/
@[simp]
lemma critParam_two : critParam 2 = Real.pi / 2 - 1 := by
  rw [critParam_def, critPt_two, Real.arctan_one]
  ring

/-- `unforcedMap` is jointly continuous in $(x, \beta)$. -/
@[fun_prop]
lemma continuous_unforcedMap (α : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ unforcedMap α p.2 p.1) := by
  simp_rw [unforcedMap_def]
  fun_prop

/-- `fiberDeriv α` is continuous and strictly positive on $\mathbb{R}$ for $\alpha > 0$. -/
@[fun_prop]
lemma continuous_fiberDeriv (α : ℝ) : Continuous (fiberDeriv α) :=
  continuous_const.div (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity

/-- For $\alpha > 0$, $f'(x) > 0$ for all $x \in \mathbb{R}$. -/
lemma fiberDeriv_pos {α : ℝ} (hα : 0 < α) (x : ℝ) : 0 < fiberDeriv α x := by
  rw [fiberDeriv_def]
  exact div_pos hα (by positivity)

/-- Even symmetry $f'(-x) = f'(x)$. -/
lemma fiberDeriv_neg_eq (α x : ℝ) : fiberDeriv α (-x) = fiberDeriv α x := by
  simp [fiberDeriv_def]

/-- Critical value identity $f'(x^*) = 1$. -/
lemma fiberDeriv_critPt {α : ℝ} (hα : 1 < α) : fiberDeriv α (critPt α) = 1 := by
  rw [fiberDeriv_def, sq_critPt hα, add_sub_cancel, div_self (by linarith)]

/-- Critical value identity $f'(-x^*) = 1$. -/
lemma fiberDeriv_neg_critPt {α : ℝ} (hα : 1 < α) : fiberDeriv α (-critPt α) = 1 := by
  rw [fiberDeriv_neg_eq, fiberDeriv_critPt hα]

/-- For $\alpha > 1$, $f'(x) < 1$ iff $|x| > x^*$. -/
lemma fiberDeriv_lt_one_iff {α x : ℝ} (hα : 1 < α) :
    fiberDeriv α x < 1 ↔ critPt α < |x| := by
  have h1x : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [fiberDeriv_def, div_lt_one h1x, ← sq_abs]
  have hsq : critPt α ^ 2 < |x| ^ 2 ↔ critPt α < |x| :=
    sq_lt_sq₀ (critPt_pos hα).le (abs_nonneg x)
  rw [sq_critPt hα] at hsq
  exact ⟨fun h ↦ hsq.mp (by linarith), fun h ↦ by have := hsq.mpr h; linarith⟩

/-- For $\alpha > 1$, $1 < f'(x)$ iff $|x| < x^*$. -/
lemma one_lt_fiberDeriv_iff {α x : ℝ} (hα : 1 < α) :
    1 < fiberDeriv α x ↔ |x| < critPt α := by
  have h1x : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [fiberDeriv_def, one_lt_div h1x, ← sq_abs]
  have hsq : |x| ^ 2 < critPt α ^ 2 ↔ |x| < critPt α :=
    sq_lt_sq₀ (abs_nonneg x) (critPt_pos hα).le
  rw [sq_critPt hα] at hsq
  exact ⟨fun h ↦ hsq.mp (by linarith), fun h ↦ by have := hsq.mpr h; linarith⟩

/-- For $\alpha > 1$, $|x| \le x^*$ implies $1 \le f'(x)$. -/
lemma one_le_fiberDeriv_of_abs_le {α x : ℝ} (hα : 1 < α) (hx : |x| ≤ critPt α) :
    1 ≤ fiberDeriv α x := by
  have h1x : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [fiberDeriv_def, one_le_div h1x]
  have hsq : x ^ 2 ≤ critPt α ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_critPt hα] at hsq
  linarith

/-- Spatial derivative identity for $f_\beta$. -/
lemma hasDerivAt_unforcedMap (α β x : ℝ) :
    HasDerivAt (unforcedMap α β) (fiberDeriv α x) x := by
  have hfun : unforcedMap α β = fun t : ℝ ↦ α * Real.arctan t + β := funext (unforcedMap_def α β)
  rw [hfun, fiberDeriv_def]
  convert ((Real.hasDerivAt_arctan x).const_mul α).add_const β using 1
  ring

/-- `unforcedMap α β` is strictly increasing for $\alpha > 0$. -/
lemma strictMono_unforcedMap {α : ℝ} (hα : 0 < α) (β : ℝ) :
    StrictMono (unforcedMap α β) := by
  intro x y h
  rw [unforcedMap_def, unforcedMap_def]
  linarith [mul_lt_mul_of_pos_left (Real.arctan_strictMono h) hα]

/-- `unforcedMap α · x` is monotone in $\beta$. -/
lemma monotone_unforcedMap_beta (α x : ℝ) :
    Monotone (fun β ↦ unforcedMap α β x) :=
  fun _ _ h ↦ add_le_add_right h _

/-- `unforcedMap α · x` is strictly increasing in $\beta$. -/
lemma strictMono_unforcedMap_beta (α x : ℝ) :
    StrictMono (fun β ↦ unforcedMap α β x) :=
  fun _ _ h ↦ add_lt_add_right h _

/-- Odd-reflection identity $f_\beta(-x) = -f_{-\beta}(x)$. -/
lemma unforcedMap_neg (α β x : ℝ) :
    unforcedMap α β (-x) = -unforcedMap α (-β) x := by
  simp only [unforcedMap_def, Real.arctan_neg]
  ring

/-- Derivative of `fixedGap α`. -/
lemma hasDerivAt_fixedGap (α x : ℝ) :
    HasDerivAt (fixedGap α) (1 - fiberDeriv α x) x := by
  have hfun : fixedGap α = id - fun t : ℝ ↦ α * Real.arctan t := by
    ext t
    exact fixedGap_def α t
  rw [hfun, fiberDeriv_def]
  convert (hasDerivAt_id x).sub ((Real.hasDerivAt_arctan x).const_mul α) using 1
  ring

/-- `fixedGap α` is continuous on $\mathbb{R}$. -/
@[fun_prop]
lemma continuous_fixedGap (α : ℝ) : Continuous (fixedGap α) :=
  continuous_id.sub (continuous_const.mul Real.continuous_arctan)

/-- Odd symmetry of `fixedGap`. -/
lemma fixedGap_neg (α x : ℝ) : fixedGap α (-x) = -fixedGap α x := by
  simp only [fixedGap_def, Real.arctan_neg]
  ring

@[simp]
lemma fixedGap_zero (α : ℝ) : fixedGap α 0 = 0 := by
  simp [fixedGap_def]

@[simp]
lemma fixedGap_critPt (α : ℝ) : fixedGap α (critPt α) = -critParam α := by
  rw [fixedGap_def, critParam_def]
  ring

@[simp]
lemma fixedGap_neg_critPt (α : ℝ) : fixedGap α (-critPt α) = critParam α := by
  rw [fixedGap_neg, fixedGap_critPt, neg_neg]

/-- `fixedGap α` is strictly increasing on $[x^*, \infty)$. -/
lemma strictMonoOn_fixedGap_Ici {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (fixedGap α) (Set.Ici (critPt α)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (critPt α))
    (continuous_fixedGap α).continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hderiv : deriv (fixedGap α) x = 1 - fiberDeriv α x :=
    (hasDerivAt_fixedGap α x).deriv
  rw [hderiv, sub_pos, fiberDeriv_lt_one_iff hα]
  exact lt_of_lt_of_le hx (le_abs_self x)

/-- `fixedGap α` is strictly increasing on $(-\infty, -x^*]$. -/
lemma strictMonoOn_fixedGap_Iic {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (fixedGap α) (Set.Iic (-critPt α)) := by
  intro x hx y hy hxy
  have hx' : critPt α ≤ -x := by linarith [mem_Iic.mp hx]
  have hy' : critPt α ≤ -y := by linarith [mem_Iic.mp hy]
  have hlt : fixedGap α (-y) < fixedGap α (-x) :=
    strictMonoOn_fixedGap_Ici hα hy' hx' (neg_lt_neg hxy)
  rw [fixedGap_neg, fixedGap_neg] at hlt
  linarith

/-- `fixedGap α` is strictly decreasing on $[-x^*, x^*]$. -/
lemma strictAntiOn_fixedGap_Icc {α : ℝ} (hα : 1 < α) :
    StrictAntiOn (fixedGap α) (Set.Icc (-critPt α) (critPt α)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-critPt α) (critPt α))
    (continuous_fixedGap α).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hderiv : deriv (fixedGap α) x = 1 - fiberDeriv α x :=
    (hasDerivAt_fixedGap α x).deriv
  rw [hderiv, sub_neg, one_lt_fiberDeriv_iff hα]
  exact abs_lt.mpr hx

/-- For $\alpha > 1$, the critical parameter $\beta^* = \alpha \arctan(x^*) - x^*$ is strictly
positive. -/
theorem critParam_pos {α : ℝ} (hα : 1 < α) : 0 < critParam α := by
  have hx0 : 0 < critPt α := critPt_pos hα
  have hmem0 : (0 : ℝ) ∈ Set.Icc (-critPt α) (critPt α) := ⟨by linarith, hx0.le⟩
  have hmemx : critPt α ∈ Set.Icc (-critPt α) (critPt α) := ⟨by linarith, le_rfl⟩
  have hlt := strictAntiOn_fixedGap_Icc hα hmem0 hmemx hx0
  rw [fixedGap_zero, fixedGap_critPt] at hlt
  linarith

/-- The logarithmic derivative $x \mapsto \ln f'(x) = \ln\left(\frac{\alpha}{1 + x^2}\right)$ is
$1$-Lipschitz on all of $\mathbb{R}$. -/
theorem lipschitzWith_log_fiberDeriv {α : ℝ} (hα : 1 < α) :
    LipschitzWith 1 (fun x : ℝ ↦ Real.log (fiberDeriv α x)) := by
  have hhas : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.log (fiberDeriv α y))
      (-(2 * x) / (1 + x ^ 2)) x := by
    intro x
    have hpos : fiberDeriv α x ≠ 0 := (fiberDeriv_pos (by linarith) x).ne'
    have h1x : 1 + x ^ 2 ≠ 0 := by positivity
    have hα0 : α ≠ 0 := by linarith
    have hderiv_fd : HasDerivAt (fiberDeriv α) (-2 * α * x / (1 + x ^ 2) ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
        convert (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x) using 1
        ring
      have hfun : fiberDeriv α = fun t : ℝ ↦ α / (1 + t ^ 2) := funext (fiberDeriv_def α)
      have h2 := (hasDerivAt_const x α).div h1 h1x
      rw [hfun]
      convert h2 using 1
      ring
    have hlog := hderiv_fd.log hpos
    convert hlog using 1
    rw [fiberDeriv_def]
    field_simp [h1x, hα0]
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hhas x).differentiableAt) fun x ↦ ?_
  rw [(hhas x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]
  have h1x : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos h1x, div_le_one h1x, abs_neg, abs_mul, abs_of_pos two_pos]
  nlinarith [sq_nonneg (1 - |x|), sq_abs x]

/-- Bound $|\arctan x| \le \pi / 2$ for all $x \in \mathbb{R}$. -/
lemma abs_arctan_le_pi_div_two (x : ℝ) : |Real.arctan x| ≤ Real.pi / 2 :=
  abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩

/-- `fixedGap α x = x - α arctan x` diverges to $+\infty$ as $x \to +\infty$. -/
lemma tendsto_fixedGap_atTop (α : ℝ) : Tendsto (fixedGap α) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨M + |α| * (Real.pi / 2), fun x hx ↦ ?_⟩
  have h1 : |α * Real.arctan x| ≤ |α| * (Real.pi / 2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_arctan_le_pi_div_two x) (abs_nonneg α)
  have h2 : α * Real.arctan x ≤ |α| * (Real.pi / 2) := (le_abs_self _).trans h1
  rw [fixedGap_def]
  linarith

/-- `fixedGap α x` diverges to $-\infty$ as $x \to -\infty$. -/
lemma tendsto_fixedGap_atBot (α : ℝ) : Tendsto (fixedGap α) atBot atBot := by
  have hcomp : fixedGap α = fun x ↦ -fixedGap α (-x) := by
    ext x
    rw [fixedGap_neg, neg_neg]
  rw [hcomp]
  exact tendsto_neg_atTop_atBot.comp ((tendsto_fixedGap_atTop α).comp tendsto_neg_atBot_atTop)

/-! ### Extended-real map $f_\beta : \overline{\mathbb{R}} \to \mathbb{R}$ -/

/-- Extended-real evaluation $f_\beta \colon \overline{\mathbb{R}} \to \mathbb{R}$ mapping
$+\infty \mapsto \alpha \frac{\pi}{2} + \beta$, $-\infty \mapsto -\alpha \frac{\pi}{2} + \beta$,
and $x \in \mathbb{R} \mapsto \alpha \arctan(x) + \beta$. -/
noncomputable def extFiberMap (α β : ℝ) : EReal → ℝ
  | ⊥ => -α * (Real.pi / 2) + β
  | ⊤ => α * (Real.pi / 2) + β
  | (x : ℝ) => unforcedMap α β x

@[simp]
lemma extFiberMap_bot (α β : ℝ) : extFiberMap α β ⊥ = -α * (Real.pi / 2) + β := rfl

@[simp]
lemma extFiberMap_top (α β : ℝ) : extFiberMap α β ⊤ = α * (Real.pi / 2) + β := rfl

@[simp]
lemma extFiberMap_coe (α β x : ℝ) : extFiberMap α β x = unforcedMap α β x := rfl

/-- `extFiberMap α β` is strictly increasing on $\overline{\mathbb{R}}$ for $\alpha > 0$. -/
lemma extFiberMap_strictMono {α : ℝ} (hα : 0 < α) (β : ℝ) :
    StrictMono (extFiberMap α β) := by
  intro x y hxy
  cases x with
  | bot =>
    cases y with
    | bot => exact False.elim (lt_irrefl _ hxy)
    | coe r =>
      simp only [extFiberMap_bot, extFiberMap_coe, unforcedMap_def]
      nlinarith [Real.neg_pi_div_two_lt_arctan r]
    | top =>
      simp only [extFiberMap_bot, extFiberMap_top]
      nlinarith [Real.pi_pos]
  | coe r =>
    cases y with
    | bot => exact False.elim (not_lt_bot hxy)
    | coe s =>
      simp only [extFiberMap_coe]
      exact strictMono_unforcedMap hα β (EReal.coe_lt_coe_iff.mp hxy)
    | top =>
      simp only [extFiberMap_coe, extFiberMap_top, unforcedMap_def]
      nlinarith [Real.arctan_lt_pi_div_two r]
  | top =>
    exact False.elim (not_top_lt hxy)

/-- `extFiberMap α β` is monotone on $\overline{\mathbb{R}}$ for $\alpha > 0$. -/
lemma extFiberMap_monotone {α : ℝ} (hα : 0 < α) (β : ℝ) : Monotone (extFiberMap α β) :=
  (extFiberMap_strictMono hα β).monotone

/-- `extFiberMap` symmetry under $x \mapsto -x$, $\beta \mapsto -\beta$. -/
lemma extFiberMap_neg (α β : ℝ) (x : EReal) :
    extFiberMap α β (-x) = -extFiberMap α (-β) x := by
  cases x with
  | bot => simp [extFiberMap_top, extFiberMap_bot]; ring
  | coe r => simp [← EReal.coe_neg, unforcedMap_neg]
  | top => simp [extFiberMap_top, extFiberMap_bot]; ring

private noncomputable def extArctan : EReal → ℝ
  | ⊥ => -(Real.pi / 2)
  | ⊤ => Real.pi / 2
  | (r : ℝ) => Real.arctan r

private lemma extArctan_bot : extArctan ⊥ = -(Real.pi / 2) := rfl

private lemma extArctan_top : extArctan ⊤ = Real.pi / 2 := rfl

private lemma extArctan_coe (r : ℝ) : extArctan (r : EReal) = Real.arctan r := rfl

private lemma continuousAt_extArctan (x : EReal) : ContinuousAt extArctan x := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  cases x with
  | bot =>
    have hbot : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
      Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
    obtain ⟨M, hM⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hbot ε hε)
    filter_upwards [eventually_lt_nhds (EReal.bot_lt_coe M)] with y hy
    cases y with
    | bot => rw [extArctan_bot, dist_self]; exact hε
    | coe r =>
      have hr : r < M := EReal.coe_lt_coe_iff.mp hy
      rw [extArctan_coe, extArctan_bot]
      exact hM r hr.le
    | top => exact False.elim (not_top_lt hy)
  | coe r =>
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp Real.continuous_arctan.continuousAt ε hε
    filter_upwards [eventually_gt_nhds (EReal.coe_lt_coe_iff.mpr (by linarith : r - δ < r)),
      eventually_lt_nhds (EReal.coe_lt_coe_iff.mpr (by linarith : r < r + δ))] with y hy1 hy2
    cases y with
    | bot => exact False.elim (not_lt_bot hy1)
    | coe s =>
      have hs1 : r - δ < s := EReal.coe_lt_coe_iff.mp hy1
      have hs2 : s < r + δ := EReal.coe_lt_coe_iff.mp hy2
      have hdist : dist s r < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith
      rw [extArctan_coe, extArctan_coe]
      exact hball hdist
    | top => exact False.elim (not_top_lt hy2)
  | top =>
    have htop : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    obtain ⟨M, hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htop ε hε)
    filter_upwards [eventually_gt_nhds (EReal.coe_lt_top M)] with y hy
    cases y with
    | bot => exact False.elim (not_lt_bot hy)
    | coe r =>
      have hr : M < r := EReal.coe_lt_coe_iff.mp hy
      rw [extArctan_coe, extArctan_top]
      exact hM r hr.le
    | top => rw [extArctan_top, dist_self]; exact hε

/-- Joint continuity of $(\beta, x) \mapsto f_\beta(x)$ on
$\mathbb{R} \times \overline{\mathbb{R}}$. -/
@[fun_prop]
theorem continuous_extFiberMap (α : ℝ) :
    Continuous (fun p : ℝ × EReal ↦ extFiberMap α p.1 p.2) := by
  have hcomp : (fun p : ℝ × EReal ↦ extFiberMap α p.1 p.2) =
      fun p : ℝ × EReal ↦ α * extArctan p.2 + p.1 := by
    ext ⟨β, x⟩
    cases x with
    | bot => rw [extFiberMap_bot, extArctan_bot]; ring
    | coe r => rw [extFiberMap_coe, extArctan_coe, unforcedMap_def]
    | top => rw [extFiberMap_top, extArctan_top]
  rw [hcomp]
  have harctan : Continuous extArctan := continuous_iff_continuousAt.mpr continuousAt_extArctan
  exact (continuous_const.mul (harctan.comp continuous_snd)).add continuous_fst

/-- `β ↦ extFiberMap α β x` is strictly increasing on $\mathbb{R}$. -/
lemma extFiberMap_strictMono_beta (α : ℝ) (x : EReal) :
    StrictMono (fun β ↦ extFiberMap α β x) := by
  intro β₁ β₂ hβ
  cases x <;> simp only [extFiberMap_bot, extFiberMap_top, extFiberMap_coe, unforcedMap_def] <;>
    linarith

/-- `β ↦ extFiberMap α β x` is monotone on $\mathbb{R}$. -/
lemma extFiberMap_monotone_beta (α : ℝ) (x : EReal) :
    Monotone (fun β ↦ extFiberMap α β x) :=
  (extFiberMap_strictMono_beta α x).monotone

end Papers.arxiv_2405_11680
