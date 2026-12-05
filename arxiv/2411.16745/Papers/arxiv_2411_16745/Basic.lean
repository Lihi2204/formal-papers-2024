module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Gasnikov, M. S. Alkousa, A. V.
   Lobanov, Y. V. Dorn, F. S. Stonyakin, I. A. Kuruzov, S. R. Singh, "On quasi-convex smooth
   optimization problems by a comparison oracle", arXiv:2411.16745,
   https://arxiv.org/abs/2411.16745. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Fundamentals: Quasiconvexity, Nesterov Auxiliary Quantity, and Comparison Oracles

This module formalizes Section 2 (`sect_basics`) of A. V. Gasnikov, M. S. Alkousa, A. V. Lobanov,
Y. V. Dorn, F. S. Stonyakin, I. A. Kuruzov, and S. R. Singh, *On quasi-convex smooth optimization
problems by a comparison oracle*, `arXiv:2411.16745`.

## Main declarations

- `quasiconvexOn_iff_inner_grad_nonpos`: first-order characterization of differentiable
  quasiconvex functions on real inner product spaces.
- `IsStrictlyQuasiconvex`: strict quasiconvexity (quasiconvexity with gradients vanishing only at
  global minima).
- `nesterovV`: the normalized directional optimality measure `v_f(x, y)`.
- `nesterovModulus`: the radial suboptimality modulus `\omega(\tau)` around a global minimizer.
- `sub_le_nesterovModulus_nesterovV_of_grad_ne_zero` and
  `sub_le_nesterovModulus_nesterovV_of_strictlyQuasiconvex`: repaired versions of Nesterov's
  suboptimality lemma relating `f(y) - f(x_*)` to `\omega(v_f(y, x_*))`.
- `exists_grad_lower_bound_on_closedBall`: compactness existence of a uniform positive gradient
  lower bound on `Metric.closedBall xStar D ∩ {x | ε < nesterovV g x xStar}` when `xStar` is the
  unique global minimizer of an `L`-smooth strictly quasiconvex function.
- `IsComparisonOracle` and `stdComparisonOracle`: comparison oracle specification and canonical
  instance.

## Source correspondence

- `mainFullpaper.tex` (`arXiv:2411.16745`), Section 2 (`sect_basics`):
  - `def:quasiconvex` (lines 118–134) → `QuasiconvexOn ℝ Set.univ f`,
    `quasiconvexOn_iff_inner_grad_nonpos`, `IsStrictlyQuasiconvex`.
  - `eq:vfDef` (lines 137–143) → `nesterovV`.
  - Nesterov's Lemma (lines 148–157) → `nesterovModulus`,
    `sub_le_nesterovModulus_nesterovV_of_grad_ne_zero`,
    `sub_le_nesterovModulus_nesterovV_of_strictlyQuasiconvex`.
  - `eq:comparison_oracle` (lines 161–171) → `IsComparisonOracle`, `stdComparisonOracle`.

## Mathematical notes

- A differentiable function attaining a global minimum has vanishing gradient there, so a uniform
  positive gradient lower bound holds only on compact regions bounded away from global minimizers;
  `exists_grad_lower_bound_on_closedBall` establishes this localized bound.
- Nesterov's suboptimality inequality `f(y) - f(x_*) ≤ \omega(v_f(y, x_*))` holds at every
  non-stationary point (`g y ≠ 0`) and everywhere under strict quasiconvexity on a proper inner
  product space; see `sub_le_nesterovModulus_nesterovV_of_grad_ne_zero` and
  `sub_le_nesterovModulus_nesterovV_of_strictlyQuasiconvex`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2411_16745

section FirstOrderQuasiconvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasDerivAt_segment {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x))) ⟪g (x + t • (y - x)), y - x⟫ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  simpa [Function.comp_def, innerSL_apply_apply] using
    (hf (x + t • (y - x))).comp_hasDerivAt t hline

/-- First-order necessary condition for differentiable quasiconvex functions on a real inner
product space: if `f` is quasiconvex and `f y ≤ f x`, then `⟪g x, y - x⟫ ≤ 0`. -/
theorem inner_grad_nonpos_of_quasiconvexOn {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hq : QuasiconvexOn ℝ Set.univ f) {x y : E} (hfyx : f y ≤ f x) :
    ⟪g x, y - x⟫ ≤ 0 := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hφ : HasDerivAt φ ⟪g x, y - x⟫ 0 := by
    simpa [φ, zero_smul, add_zero] using hasDerivAt_segment hf x y 0
  have hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (φ t - φ 0) / t ≤ 0 := by
    intro t ht
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hq_le : f ((1 - t) • x + t • y) ≤ max (f x) (f y) :=
      (quasiconvexOn_iff_le_max.1 hq).2 (mem_univ x) (mem_univ y)
        (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hφ_le : φ t ≤ φ 0 := by
      simp only [φ, zero_smul, add_zero, hpt]
      exact hq_le.trans (max_le le_rfl hfyx)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hφ_le) ht.1.le
  have hslope : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0) (𝓝 ⟪g x, y - x⟫) := by
    have h := hφ.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (φ t - φ 0) / t ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hle t ht
  exact le_of_tendsto hslope hev

/-- First-order sufficient condition for differentiable quasiconvex functions on a real inner
product space: if `f y ≤ f x` always implies `⟪g x, y - x⟫ ≤ 0`, then `f` is quasiconvex on
`Set.univ`. -/
theorem quasiconvexOn_of_inner_grad_nonpos {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hgrad : ∀ x y : E, f y ≤ f x → ⟪g x, y - x⟫ ≤ 0) :
    QuasiconvexOn ℝ Set.univ f := by
  refine quasiconvexOn_iff_le_max.2 ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  have hb_lt1 : b < 1 := by linarith
  wlog hfyx : f y ≤ f x generalizing x y a b
  · have hfxy : f x ≤ f y := le_of_not_ge hfyx
    have hres := this y (mem_univ y) x (mem_univ x) b a hb ha (by linarith) hb_pos ha_pos
      (by linarith) hfxy
    simpa [add_comm, max_comm] using hres
  have hmax : max (f x) (f y) = f x := max_eq_left hfyx
  rw [hmax]
  by_contra hgt
  push Not at hgt
  let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ⟪g (x + t • (y - x)), y - x⟫ t :=
    hasDerivAt_segment hf x y
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.2 fun t ↦ (hφ_deriv t).continuousAt
  have hpt : a • x + b • y = x + b • (y - x) := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq, sub_smul, one_smul, smul_sub]
    abel
  have hφ0 : φ 0 = f x := by simp [φ]
  have hφb : f x < φ b := by simpa [φ, hpt] using hgt
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) b | φ t ≤ f x}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hb_pos.le⟩, hφ0.le⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le hφ_cont continuous_const)
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_le : t₀ ≤ b := ht₀_mem.1.2
  have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_le fun heq ↦ by
    have := ht₀_mem.2
    rw [heq] at this
    linarith
  have hφ_gt : ∀ t ∈ Set.Ioo t₀ b, f x < φ t := by
    intro t ht
    by_contra hle
    push Not at hle
    have ht_mem : t ∈ S := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩, hle⟩
    exact not_lt_of_ge (le_csSup hS_bdd ht_mem) ht.1
  have hcont_on : ContinuousOn φ (Set.Icc t₀ b) := hφ_cont.continuousOn
  have hdiff_on : DifferentiableOn ℝ φ (Set.Ioo t₀ b) :=
    fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope φ ht₀_lt hcont_on hdiff_on
  have hφ_c_gt : f x < φ c := hφ_gt c hc_mem
  have hderiv_c : deriv φ c = ⟪g (x + c • (y - x)), y - x⟫ := (hφ_deriv c).deriv
  have hslope_pos : 0 < (φ b - φ t₀) / (b - t₀) :=
    div_pos (by linarith [ht₀_mem.2]) (sub_pos.2 ht₀_lt)
  have hinner_pos : 0 < ⟪g (x + c • (y - x)), y - x⟫ := by
    linarith [hc_eq, hderiv_c, hslope_pos]
  have h1c_pos : 0 < 1 - c := by linarith [hc_mem.2, hb_lt1]
  have hy_sub : y - (x + c • (y - x)) = (1 - c) • (y - x) := by
    rw [sub_smul, one_smul]
    abel
  have hinner_neg : ⟪g (x + c • (y - x)), y - (x + c • (y - x))⟫ ≤ 0 :=
    hgrad (x + c • (y - x)) y (hfyx.trans hφ_c_gt.le)
  rw [hy_sub, inner_smul_right] at hinner_neg
  have hprod_pos : 0 < (1 - c) * ⟪g (x + c • (y - x)), y - x⟫ :=
    mul_pos h1c_pos hinner_pos
  linarith

/-- First-order equivalence for differentiable quasiconvex functions (Definition `def:quasiconvex`,
Boyd and Vandenberghe 2004): a differentiable function `f` with gradient `g` is quasiconvex on
`Set.univ` if and only if `f y ≤ f x → ⟪g x, y - x⟫ ≤ 0` for all `x, y`. -/
theorem quasiconvexOn_iff_inner_grad_nonpos {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) :
    QuasiconvexOn ℝ Set.univ f ↔ ∀ x y : E, f y ≤ f x → ⟪g x, y - x⟫ ≤ 0 :=
  ⟨fun hq _ _ hfyx ↦ inner_grad_nonpos_of_quasiconvexOn hf hq hfyx,
    quasiconvexOn_of_inner_grad_nonpos hf⟩

end FirstOrderQuasiconvex

section StrictQuasiconvexAndNesterovV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strict quasiconvexity of a function `f` with gradient `g` and global minimizer `xStar`
(Definition `def:quasiconvex`, lines 126–129, following Hazan et al. 2015): `f` is quasiconvex on
`Set.univ`, attains its global minimum at `xStar`, and its gradient vanishes only at global
minima (`f xStar < f y → g y ≠ 0`). -/
def IsStrictlyQuasiconvex (f : E → ℝ) (g : E → E) (xStar : E) : Prop :=
  QuasiconvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ xStar ∧ ∀ y : E, f xStar < f y → g y ≠ 0

/-- Defining formula for `IsStrictlyQuasiconvex`. -/
theorem isStrictlyQuasiconvex_def (f : E → ℝ) (g : E → E) (xStar : E) :
    IsStrictlyQuasiconvex f g xStar =
      (QuasiconvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ xStar ∧
        ∀ y : E, f xStar < f y → g y ≠ 0) := by rfl

/-- Characterization of `IsStrictlyQuasiconvex`. -/
@[simp]
theorem isStrictlyQuasiconvex_iff {f : E → ℝ} {g : E → E} {xStar : E} :
    IsStrictlyQuasiconvex f g xStar ↔
      QuasiconvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ xStar ∧
        ∀ y : E, f xStar < f y → g y ≠ 0 := by rfl

/-- Nesterov's normalized directional optimality measure `v_f(x, y)` (Equation `eq:vfDef`):
`⟪‖g x‖⁻¹ • g x, x - y⟫` when `g x ≠ 0`, and `0` when `g x = 0` (which agrees identically with
`⟪‖g x‖⁻¹ • g x, x - y⟫` since `0⁻¹ • 0 = 0`). -/
def nesterovV (g : E → E) (x y : E) : ℝ :=
  ⟪‖g x‖⁻¹ • g x, x - y⟫

/-- Defining formula for `nesterovV`. -/
theorem nesterovV_def (g : E → E) (x y : E) :
    nesterovV g x y = ⟪‖g x‖⁻¹ • g x, x - y⟫ := by rfl

/-- At a stationary point `g x = 0`, `nesterovV g x y = 0`. -/
@[simp]
theorem nesterovV_of_grad_eq_zero {g : E → E} {x : E} (hx : g x = 0) (y : E) :
    nesterovV g x y = 0 := by
  simp [nesterovV_def, hx]

/-- For a differentiable quasiconvex function `f`, `nesterovV g x y ≥ 0` whenever `f y ≤ f x`. -/
theorem nesterovV_nonneg_of_quasiconvexOn {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hq : QuasiconvexOn ℝ Set.univ f) {x y : E} (hfyx : f y ≤ f x) :
    0 ≤ nesterovV g x y := by
  rw [nesterovV_def, inner_smul_left]
  have hinner : ⟪g x, y - x⟫ ≤ 0 := inner_grad_nonpos_of_quasiconvexOn hf hq hfyx
  have hpos : 0 ≤ ⟪g x, x - y⟫ := by
    have : x - y = -(y - x) := by abel
    rw [this, inner_neg_right]
    linarith
  exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hpos

/-- Cauchy–Schwarz upper bound: `nesterovV g x y ≤ ‖x - y‖`. -/
theorem nesterovV_le_norm_sub (g : E → E) (x y : E) :
    nesterovV g x y ≤ ‖x - y‖ := by
  by_cases hgx : g x = 0
  · simp [hgx]
  · rw [nesterovV_def]
    have hunit : ‖‖g x‖⁻¹ • g x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hgx)]
    calc ⟪‖g x‖⁻¹ • g x, x - y⟫
        ≤ ‖‖g x‖⁻¹ • g x‖ * ‖x - y‖ := real_inner_le_norm _ _
      _ = ‖x - y‖ := by rw [hunit, one_mul]

end StrictQuasiconvexAndNesterovV

section NesterovModulus

variable {E : Type*} [PseudoMetricSpace E]

/-- The radial suboptimality modulus `\omega(\tau)` around `xStar`, defined as
`\sup \{ f(x) - f(x_*) : \|x - x_*\| \le \tau \}` (Nesterov's Lemma, lines 150–152). -/
def nesterovModulus (f : E → ℝ) (xStar : E) (τ : ℝ) : ℝ :=
  sSup ((fun x ↦ f x - f xStar) '' Metric.closedBall xStar τ)

/-- Defining formula for `nesterovModulus`. -/
theorem nesterovModulus_def (f : E → ℝ) (xStar : E) (τ : ℝ) :
    nesterovModulus f xStar τ = sSup ((fun x ↦ f x - f xStar) '' Metric.closedBall xStar τ) := by
  rfl

/-- At radius `0` in a metric space, `nesterovModulus f xStar 0 = 0`. -/
@[simp]
theorem nesterovModulus_zero {F : Type*} [MetricSpace F] (f : F → ℝ) (xStar : F) :
    nesterovModulus f xStar 0 = 0 := by
  simp [nesterovModulus_def, Metric.closedBall_zero]

/-- On a proper metric space, `nesterovModulus f xStar τ` upper-bounds `f x - f xStar` for every
`x ∈ Metric.closedBall xStar τ` when `f` is continuous. -/
theorem sub_le_nesterovModulus [ProperSpace E] {f : E → ℝ} (hf : Continuous f)
    {xStar x : E} {τ : ℝ} (hx : x ∈ Metric.closedBall xStar τ) :
    f x - f xStar ≤ nesterovModulus f xStar τ := by
  rw [nesterovModulus_def]
  have hcomp : IsCompact (Metric.closedBall xStar τ) := isCompact_closedBall xStar τ
  have hbdd : BddAbove ((fun z ↦ f z - f xStar) '' Metric.closedBall xStar τ) :=
    (hcomp.image (hf.sub continuous_const)).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- `nesterovModulus f xStar τ` is nonnegative for continuous `f` and `0 ≤ τ`. -/
theorem nesterovModulus_nonneg [ProperSpace E] {f : E → ℝ} (hf : Continuous f)
    (xStar : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ nesterovModulus f xStar τ := by
  have h : f xStar - f xStar ≤ nesterovModulus f xStar τ :=
    sub_le_nesterovModulus hf (Metric.mem_closedBall_self hτ)
  simpa using h

/-- Monotonicity of `nesterovModulus f xStar` on `[0, ∞)` for continuous `f`. -/
theorem nesterovModulus_mono [ProperSpace E] {f : E → ℝ} (hf : Continuous f)
    (xStar : E) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    nesterovModulus f xStar τ₁ ≤ nesterovModulus f xStar τ₂ := by
  rw [nesterovModulus_def, nesterovModulus_def]
  have hne : ((fun z ↦ f z - f xStar) '' Metric.closedBall xStar τ₁).Nonempty :=
    ⟨0, xStar, Metric.mem_closedBall_self hτ₁, sub_self _⟩
  have hbdd : BddAbove ((fun z ↦ f z - f xStar) '' Metric.closedBall xStar τ₂) :=
    ((isCompact_closedBall xStar τ₂).image (hf.sub continuous_const)).bddAbove
  exact csSup_le_csSup hbdd hne (Set.image_mono (Metric.closedBall_subset_closedBall hτ))

end NesterovModulus

section NesterovLemmaAndCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Repaired Nesterov suboptimality lemma (Section 2, lines 148–157) at any non-stationary point
`g y ≠ 0`: on a proper real inner product space (such as `EuclideanSpace ℝ (Fin n)`), if `f` is
differentiable and quasiconvex with global minimizer `xStar`, then
`f y - f xStar ≤ nesterovModulus f xStar (nesterovV g y xStar)`. -/
theorem sub_le_nesterovModulus_nesterovV_of_grad_ne_zero [ProperSpace E]
    {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hq : QuasiconvexOn ℝ Set.univ f)
    {xStar y : E} (hmin : IsMinOn f Set.univ xStar) (hgy : g y ≠ 0) :
    f y - f xStar ≤ nesterovModulus f xStar (nesterovV g y xStar) := by
  have hcont : Continuous f :=
    continuous_iff_continuousAt.2 fun z ↦ (hf z).continuousAt
  set τ : ℝ := nesterovV g y xStar
  have hτ_nonneg : 0 ≤ τ :=
    nesterovV_nonneg_of_quasiconvexOn hf hq (hmin (mem_univ y))
  by_contra hlt
  push Not at hlt
  have hlt_ball : ∀ x ∈ Metric.closedBall xStar τ, f x < f y := by
    intro x hx
    have hle := sub_le_nesterovModulus hcont hx
    linarith
  set u : E := ‖g y‖⁻¹ • g y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hgy)]
  set z₀ : E := xStar + τ • u
  have hz₀_mem : z₀ ∈ Metric.closedBall xStar τ := by
    rw [Metric.mem_closedBall, dist_eq_norm, show z₀ - xStar = τ • u by simp [z₀],
      norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hτ_nonneg]
  have hfz₀ : f z₀ < f y := hlt_ball z₀ hz₀_mem
  have hray_cont : Continuous (fun η : ℝ ↦ f (xStar + (τ + η) • u)) := by
    fun_prop
  have hray_at0 : Tendsto (fun η : ℝ ↦ f (xStar + (τ + η) • u)) (𝓝 0) (𝓝 (f z₀)) := by
    have h := (hray_cont.continuousAt (x := (0 : ℝ))).tendsto
    simpa [z₀] using h
  have hev : ∀ᶠ η : ℝ in 𝓝 (0 : ℝ), f (xStar + (τ + η) • u) < f y :=
    hray_at0.eventually (Iio_mem_nhds hfz₀)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.1 hev
  set η : ℝ := r / 2
  have hη_pos : 0 < η := half_pos hr_pos
  have hf_eta : f (xStar + (τ + η) • u) < f y := by
    apply hr_ball
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hη_pos]
    exact half_lt_self hr_pos
  have hinner_nonpos : ⟪g y, (xStar + (τ + η) • u) - y⟫ ≤ 0 :=
    inner_grad_nonpos_of_quasiconvexOn hf hq hf_eta.le
  have hgnorm_pos : 0 < ‖g y‖ := norm_pos_iff.2 hgy
  have hu_inner_nonpos : ⟪u, (xStar + (τ + η) • u) - y⟫ ≤ 0 := by
    rw [show u = ‖g y‖⁻¹ • g y from rfl, inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hgnorm_pos.le) hinner_nonpos
  have hu_inner_eq : ⟪u, (xStar + (τ + η) • u) - y⟫ = η := by
    have hsplit : (xStar + (τ + η) • u) - y = (τ + η) • u - (y - xStar) := by abel
    rw [hsplit, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
    have hτ_eq : ⟪u, y - xStar⟫ = τ := by
      simp [τ, u, nesterovV_def]
    rw [hτ_eq]
    ring
  linarith

/-- Repaired Nesterov suboptimality lemma (Section 2, lines 148–157) for all `y` under strict
quasiconvexity: `f y - f xStar ≤ nesterovModulus f xStar (nesterovV g y xStar)`. -/
theorem sub_le_nesterovModulus_nesterovV_of_strictlyQuasiconvex [ProperSpace E]
    {f : E → ℝ} {g : E → E} {xStar : E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hsq : IsStrictlyQuasiconvex f g xStar) (y : E) :
    f y - f xStar ≤ nesterovModulus f xStar (nesterovV g y xStar) := by
  by_cases hgy : g y = 0
  · have hle : f y ≤ f xStar := by
      by_contra hgt
      push Not at hgt
      exact hsq.2.2 y hgt hgy
    have heq : f y = f xStar := le_antisymm hle (hsq.2.1 (mem_univ y))
    simp [hgy, heq]
  · exact sub_le_nesterovModulus_nesterovV_of_grad_ne_zero hf hsq.1 hsq.2.1 hgy

/-- Compactness existence of a positive gradient lower bound on the `D`-ball outside the
`ε`-optimality region: if `f` is `L`-smooth and strictly quasiconvex on a proper real inner
product space with unique global minimizer `xStar`, then for every `D > 0` and `ε > 0`, there
exists `γ > 0` such that `‖g x‖ ≥ γ` for all `x ∈ Metric.closedBall xStar D` with
`nesterovV g x xStar > ε`. -/
theorem exists_grad_lower_bound_on_closedBall [ProperSpace E]
    {L : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hf : TauCeti.HasLipschitzGrad L f g)
    (hsq : IsStrictlyQuasiconvex f g xStar)
    (huniq : ∀ y : E, f y ≤ f xStar → y = xStar)
    (D ε : ℝ) (hε : 0 < ε) :
    ∃ γ > 0, ∀ x ∈ Metric.closedBall xStar D, ε < nesterovV g x xStar → γ ≤ ‖g x‖ := by
  by_contra hno
  push Not at hno
  have hseq : ∀ m : ℕ, ∃ x ∈ Metric.closedBall xStar D,
      ε < nesterovV g x xStar ∧ ‖g x‖ < (1 : ℝ) / (m + 1 : ℝ) :=
    fun m ↦ hno (1 / (m + 1 : ℝ)) (by positivity)
  choose x hx_ball hx_v hx_grad using hseq
  have hcomp : IsCompact (Metric.closedBall xStar D) := isCompact_closedBall xStar D
  obtain ⟨xBar, hxBar_mem, φ, hφ_mono, hx_tendsto⟩ :=
    hcomp.tendsto_subseq hx_ball
  have hnorm_g_cont : Continuous (fun z : E ↦ ‖g z‖) := hf.continuous_grad.norm
  have hg_tendsto : Tendsto (fun m ↦ ‖g (x (φ m))‖) atTop (𝓝 ‖g xBar‖) :=
    hnorm_g_cont.continuousAt.tendsto.comp hx_tendsto
  have hinv_tendsto : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (φ m + 1 : ℝ)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact hbase.comp hφ_mono.tendsto_atTop
  have hgxBar_le : ‖g xBar‖ ≤ 0 :=
    le_of_tendsto_of_tendsto hg_tendsto hinv_tendsto
      (Eventually.of_forall fun m ↦ (hx_grad (φ m)).le)
  have hgxBar : g xBar = 0 := norm_le_zero_iff.1 hgxBar_le
  have hfxBar_le : f xBar ≤ f xStar := by
    by_contra hgt
    push Not at hgt
    exact hsq.2.2 xBar hgt hgxBar
  have hxBar_eq : xBar = xStar := huniq xBar hfxBar_le
  have hdist_tendsto : Tendsto (fun m ↦ ‖x (φ m) - xStar‖) atTop (𝓝 0) := by
    rw [← hxBar_eq]
    have hcont : Continuous (fun z : E ↦ ‖z - xBar‖) := by fun_prop
    have h := (hcont.continuousAt (x := xBar)).tendsto.comp hx_tendsto
    simpa [Function.comp_def, sub_self, norm_zero] using h
  have hdist_ge : ∀ m : ℕ, ε ≤ ‖x (φ m) - xStar‖ :=
    fun m ↦ (hx_v (φ m)).le.trans (nesterovV_le_norm_sub g (x (φ m)) xStar)
  have hε_le : ε ≤ 0 :=
    ge_of_tendsto' hdist_tendsto hdist_ge
  linarith

end NesterovLemmaAndCompactness

section ComparisonOracle

variable {E : Type*}

/-- A comparison oracle `O : E → E → ℝ` for an objective `f : E → ℝ` (Definition
`eq:comparison_oracle`, lines 161–171, following Zhang and Li 2024): it takes values in `{-1, 1}`,
returns `1` only when `f y ≤ f x`, and returns `-1` only when `f x ≤ f y`. -/
def IsComparisonOracle (f : E → ℝ) (O : E → E → ℝ) : Prop :=
  ∀ x y : E, (O x y = 1 ∨ O x y = -1) ∧ (O x y = 1 → f y ≤ f x) ∧ (O x y = -1 → f x ≤ f y)

/-- Defining formula for `IsComparisonOracle`. -/
theorem isComparisonOracle_def (f : E → ℝ) (O : E → E → ℝ) :
    IsComparisonOracle f O =
      ∀ x y : E, (O x y = 1 ∨ O x y = -1) ∧ (O x y = 1 → f y ≤ f x) ∧
        (O x y = -1 → f x ≤ f y) := by rfl

/-- Characterization of `IsComparisonOracle`. -/
@[simp]
theorem isComparisonOracle_iff {f : E → ℝ} {O : E → E → ℝ} :
    IsComparisonOracle f O ↔
      ∀ x y : E, (O x y = 1 ∨ O x y = -1) ∧ (O x y = 1 → f y ≤ f x) ∧
        (O x y = -1 → f x ≤ f y) := by rfl

/-- Every comparison oracle returns either `1` or `-1`. -/
theorem IsComparisonOracle.eq_one_or_neg_one {f : E → ℝ} {O : E → E → ℝ}
    (hO : IsComparisonOracle f O) (x y : E) : O x y = 1 ∨ O x y = -1 :=
  (hO x y).1

/-- When a comparison oracle returns `1` on `(x, y)`, we have `f y ≤ f x`. -/
theorem IsComparisonOracle.le_of_eq_one {f : E → ℝ} {O : E → E → ℝ}
    (hO : IsComparisonOracle f O) {x y : E} (h : O x y = 1) : f y ≤ f x :=
  (hO x y).2.1 h

/-- When a comparison oracle returns `-1` on `(x, y)`, we have `f x ≤ f y`. -/
theorem IsComparisonOracle.le_of_eq_neg_one {f : E → ℝ} {O : E → E → ℝ}
    (hO : IsComparisonOracle f O) {x y : E} (h : O x y = -1) : f x ≤ f y :=
  (hO x y).2.2 h

/-- When `f y < f x`, every comparison oracle must return `1`. -/
theorem IsComparisonOracle.eq_one_of_lt {f : E → ℝ} {O : E → E → ℝ}
    (hO : IsComparisonOracle f O) {x y : E} (h : f y < f x) : O x y = 1 := by
  rcases hO.eq_one_or_neg_one x y with h1 | h2
  · exact h1
  · exfalso
    linarith [hO.le_of_eq_neg_one h2]

/-- When `f x < f y`, every comparison oracle must return `-1`. -/
theorem IsComparisonOracle.eq_neg_one_of_lt {f : E → ℝ} {O : E → E → ℝ}
    (hO : IsComparisonOracle f O) {x y : E} (h : f x < f y) : O x y = -1 := by
  rcases hO.eq_one_or_neg_one x y with h1 | h2
  · exfalso
    linarith [hO.le_of_eq_one h1]
  · exact h2

/-- Canonical deterministic comparison oracle returning `1` on ties `f x = f y`. -/
def stdComparisonOracle (f : E → ℝ) (x y : E) : ℝ := by
  classical
  exact if f y ≤ f x then 1 else -1

/-- Evaluation of `stdComparisonOracle` when `f y ≤ f x`. -/
theorem stdComparisonOracle_of_le {f : E → ℝ} {x y : E} (h : f y ≤ f x) :
    stdComparisonOracle f x y = 1 := by
  classical
  simp [stdComparisonOracle, h]

/-- Evaluation of `stdComparisonOracle` when `f x < f y`. -/
theorem stdComparisonOracle_of_lt {f : E → ℝ} {x y : E} (h : f x < f y) :
    stdComparisonOracle f x y = -1 := by
  classical
  simp [stdComparisonOracle, not_le.2 h]

/-- `stdComparisonOracle f` is always a valid comparison oracle for `f`. -/
theorem isComparisonOracle_stdComparisonOracle (f : E → ℝ) :
    IsComparisonOracle f (stdComparisonOracle f) := by
  intro x y
  by_cases h : f y ≤ f x
  · refine ⟨Or.inl (stdComparisonOracle_of_le h), fun _ ↦ h, fun hneg ↦ ?_⟩
    rw [stdComparisonOracle_of_le h] at hneg
    norm_num at hneg
  · have hlt : f x < f y := not_le.1 h
    refine ⟨Or.inr (stdComparisonOracle_of_lt hlt), fun hone ↦ ?_, fun _ ↦ hlt.le⟩
    rw [stdComparisonOracle_of_lt hlt] at hone
    norm_num at hone

end ComparisonOracle

end Papers.arxiv_2411_16745
