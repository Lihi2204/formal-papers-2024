module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Barski, Rafał Łochowski, "Affine
   term structure models driven by independent L\'evy processes", arXiv:2402.07503,
   https://arxiv.org/abs/2402.07503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.LevyProcess.ParametricStable
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Asymptotics.KaramataInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Compensated Jump Laplace Exponents, Canonical Stable Laws, and Measure Uniqueness

This module develops under standard Lean axioms the one-dimensional spectrally positive
Lévy-martingale Laplace exponent core used in `Papers/arxiv-2402.07503/LowDimensions.lean` and
downstream modules:

1. **Compensated Laplace exponents and two-sided growth bounds**: `jumpLaplaceExponent`,
   `IsPosMartingaleJumpMeasure`, `IsNontrivialPosJumpMeasure`, `levyMartingaleLaplaceExponent`,
   integrability, positivity, differentiability under the integral sign, the sharp elementary
   inequality $e^{-t} - 1 + t < (1 - e^{-t}) t < 2 (e^{-t} - 1 + t)$ for $t > 0$, strict
   monotonicity of $b \mapsto J_\rho(b) / b$ with limit $0$ at $0^+$, strict antitonicity of
   $b \mapsto J_\rho(b) / b^2$ with limit $0$ at $+\infty$, two-sided quadratic-linear bounds,
   and the regular-variation index bound $\alpha \in [1, 2]$.
2. **Canonical stable constants and jump-measure uniqueness**: `canonicalStableConst`,
   `isNontrivialPosJumpMeasure_alphaStableLevyMeasure`, closed-form evaluation of
   `jumpLaplaceExponent` on `ProbabilityTheory.alphaStableLevyMeasure` for $\alpha \in (1, 2)$,
   and uniqueness of positive martingale jump measures from their Laplace exponents via
   twice-differentiated Laplace determinacy.

## Main declarations

- `Papers.«arxiv-2402.07503».jumpLaplaceExponent`,
  `Papers.«arxiv-2402.07503».IsPosMartingaleJumpMeasure`,
  `Papers.«arxiv-2402.07503».IsNontrivialPosJumpMeasure`,
  `Papers.«arxiv-2402.07503».levyMartingaleLaplaceExponent`.
- `Papers.«arxiv-2402.07503».exp_neg_sub_one_add_lt_mul_lt_two_mul`,
  `Papers.«arxiv-2402.07503».hasDerivAt_jumpLaplaceExponent`,
  `Papers.«arxiv-2402.07503».strictMonoOn_jumpLaplaceExponent_div`,
  `Papers.«arxiv-2402.07503».tendsto_jumpLaplaceExponent_div_nhdsGT_zero`,
  `Papers.«arxiv-2402.07503».strictAntiOn_jumpLaplaceExponent_div_sq`,
  `Papers.«arxiv-2402.07503».tendsto_jumpLaplaceExponent_div_sq_atTop`,
  `Papers.«arxiv-2402.07503».jumpLaplaceExponent_bounds`,
  `Papers.«arxiv-2402.07503».mem_Icc_of_isRegularlyVaryingAtZero_levyMartingaleLaplaceExponent`.
- `Papers.«arxiv-2402.07503».canonicalStableConst`,
  `Papers.«arxiv-2402.07503».isNontrivialPosJumpMeasure_alphaStableLevyMeasure`,
  `Papers.«arxiv-2402.07503».jumpLaplaceExponent_alphaStableLevyMeasure`,
  `Papers.«arxiv-2402.07503».eq_of_jumpLaplaceExponent_eq`.

## Source correspondence

Corresponds to `CIR_independent_new12022024.tex`
(`arXiv:2402.07503`):
- Equations `\eqref{LAplace exp alfa stabilny}`--`\eqref{c alpha}`: `canonicalStableConst`,
  `isNontrivialPosJumpMeasure_alphaStableLevyMeasure`, `jumpLaplaceExponent_alphaStableLevyMeasure`.
- Equations `\eqref{J}`--`\eqref{oszH}` and `\label{bounds_alpha}`: `jumpLaplaceExponent`,
  `IsNontrivialPosJumpMeasure`, `exp_neg_sub_one_add_lt_mul_lt_two_mul`,
  `strictMonoOn_jumpLaplaceExponent_div`, `tendsto_jumpLaplaceExponent_div_nhdsGT_zero`,
  `strictAntiOn_jumpLaplaceExponent_div_sq`, `tendsto_jumpLaplaceExponent_div_sq_atTop`,
  `jumpLaplaceExponent_bounds`, `mem_Icc_of_isRegularlyVaryingAtZero_levyMartingaleLaplaceExponent`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_07503

/-- Finite-sum filter limit for real-valued functions. -/
lemma tendsto_finset_sum_real {ι α : Type*} {F : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (l : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (l i))) :
    Tendsto (fun x : α ↦ ∑ i ∈ s, f i x) F (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Compensated Jump Laplace Exponents and Integral Growth Bounds -/

/-- Compensated Laplace exponent
$J_\rho(b) = \int_{(0, \infty)} (e^{-b v} - 1 + b v)\,\rho(\mathrm{d}v)$ of a positive-jump
martingale measure $\rho$. -/
def jumpLaplaceExponent (ρ : Measure ℝ) (b : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), (Real.exp (-b * v) - 1 + b * v) ∂ρ

/-- Definitional unfolding of `jumpLaplaceExponent`. -/
theorem jumpLaplaceExponent_def (ρ : Measure ℝ) (b : ℝ) :
    jumpLaplaceExponent ρ b = ∫ v in Ioi (0 : ℝ), (Real.exp (-b * v) - 1 + b * v) ∂ρ := rfl

@[simp, grind =]
theorem jumpLaplaceExponent_zero (ρ : Measure ℝ) : jumpLaplaceExponent ρ 0 = 0 := by
  simp [jumpLaplaceExponent_def]

@[simp, grind =]
theorem jumpLaplaceExponent_zero_measure (b : ℝ) : jumpLaplaceExponent 0 b = 0 := by
  simp [jumpLaplaceExponent_def]

/-- A Borel measure $\rho$ on $\mathbb{R}$ is a positive-jump Lévy-martingale measure if it vanishes
on $(-\infty, 0]$ and integrates $\min(v^2, v)$ on $(0, \infty)$. -/
def IsPosMartingaleJumpMeasure (ρ : Measure ℝ) : Prop :=
  ρ (Iic 0) = 0 ∧ ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ < ∞

/-- Definitional unfolding of `IsPosMartingaleJumpMeasure`. -/
theorem isPosMartingaleJumpMeasure_def (ρ : Measure ℝ) :
    IsPosMartingaleJumpMeasure ρ =
      (ρ (Iic 0) = 0 ∧ ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ < ∞) := rfl

@[simp, grind =]
theorem isPosMartingaleJumpMeasure_iff {ρ : Measure ℝ} :
    IsPosMartingaleJumpMeasure ρ ↔
      ρ (Iic 0) = 0 ∧ ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ < ∞ := Iff.rfl

/-- The zero measure satisfies `IsPosMartingaleJumpMeasure`. -/
theorem isPosMartingaleJumpMeasure_zero : IsPosMartingaleJumpMeasure 0 := by
  simp [isPosMartingaleJumpMeasure_iff]

/-- Closure of `IsPosMartingaleJumpMeasure` under measure addition. -/
theorem IsPosMartingaleJumpMeasure.add {ρ₁ ρ₂ : Measure ℝ}
    (h₁ : IsPosMartingaleJumpMeasure ρ₁) (h₂ : IsPosMartingaleJumpMeasure ρ₂) :
    IsPosMartingaleJumpMeasure (ρ₁ + ρ₂) := by
  refine ⟨by simp [h₁.1, h₂.1], ?_⟩
  rw [Measure.restrict_add, lintegral_add_measure]
  exact ENNReal.add_lt_top.mpr ⟨h₁.2, h₂.2⟩

/-- Closure of `IsPosMartingaleJumpMeasure` under finite sums. -/
theorem isPosMartingaleJumpMeasure_finsetSum {ι : Type*} (s : Finset ι) (ρ : ι → Measure ℝ)
    (h : ∀ i ∈ s, IsPosMartingaleJumpMeasure (ρ i)) :
    IsPosMartingaleJumpMeasure (∑ i ∈ s, ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isPosMartingaleJumpMeasure_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Positive Lévy-martingale jump measure condition
$0 < \int_{(0, \infty)} (v^2 \wedge v)\,\rho(\mathrm{d}v) < \infty$ with
$\rho((-\infty, 0]) = 0$. -/
def IsNontrivialPosJumpMeasure (ρ : Measure ℝ) : Prop :=
  ρ (Iic 0) = 0 ∧
    0 < ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ ∧
    ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ < ∞

/-- Definitional unfolding of `IsNontrivialPosJumpMeasure`. -/
theorem isNontrivialPosJumpMeasure_def (ρ : Measure ℝ) :
    IsNontrivialPosJumpMeasure ρ =
      (ρ (Iic 0) = 0 ∧
        0 < ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ ∧
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ < ∞) := rfl

@[simp, grind =]
theorem isNontrivialPosJumpMeasure_iff {ρ : Measure ℝ} :
    IsNontrivialPosJumpMeasure ρ ↔
      ρ (Iic 0) = 0 ∧
        0 < ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ ∧
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ < ∞ := Iff.rfl

/-- Every nontrivial positive jump measure is a positive martingale jump measure. -/
theorem IsNontrivialPosJumpMeasure.isPosMartingaleJumpMeasure {ρ : Measure ℝ}
    (hρ : IsNontrivialPosJumpMeasure ρ) : IsPosMartingaleJumpMeasure ρ :=
  ⟨hρ.1, hρ.2.2⟩

/-- Every nontrivial positive jump measure assigns strictly positive mass to $(0, \infty)$. -/
theorem IsNontrivialPosJumpMeasure.measure_Ioi_pos {ρ : Measure ℝ}
    (hρ : IsNontrivialPosJumpMeasure ρ) : 0 < ρ (Ioi 0) := by
  by_contra h0
  have hzero : ρ.restrict (Ioi 0) = 0 :=
    Measure.restrict_eq_zero.mpr (le_antisymm (not_lt.mp h0) zero_le)
  have hlt := hρ.2.1
  rw [hzero, lintegral_zero_measure] at hlt
  exact lt_irrefl 0 hlt

private lemma exp_neg_sub_one_add_nonneg (t : ℝ) : 0 ≤ Real.exp (-t) - 1 + t := by
  linarith [Real.add_one_le_exp (-t)]

private lemma exp_neg_sub_one_add_pos {t : ℝ} (ht : t ≠ 0) : 0 < Real.exp (-t) - 1 + t := by
  linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ht)]

private lemma exp_neg_sub_one_add_le_half_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) - 1 + t ≤ t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - (Real.exp (-u) - 1 + u)
  have hg' : ∀ u ≥ (0 : ℝ), HasDerivAt g (u - 1 + Real.exp (-u)) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
      simpa using (hasDerivAt_pow 2 u).div_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) - 1 + x) (Real.exp (-u) * (-1) + 1) u :=
      (((hasDerivAt_id' u).neg.exp).sub_const 1).add (hasDerivAt_id' u)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu ↦ (hg' u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hg' u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [(hg' u (interior_subset hu)).deriv]; linarith [Real.add_one_le_exp (-u)])
  have h0 : g 0 ≤ g t := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, sub_self, add_zero] at h0
  linarith

private lemma exp_neg_sub_one_add_le_min {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) - 1 + t ≤ min (t ^ 2) t :=
  le_min (by linarith [exp_neg_sub_one_add_le_half_sq ht, sq_nonneg t])
    (by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)])

/-- Sharp two-sided elementary inequality
$e^{-t} - 1 + t < (1 - e^{-t}) t < 2 (e^{-t} - 1 + t)$ for every $t > 0$. -/
theorem exp_neg_sub_one_add_lt_mul_lt_two_mul {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) - 1 + t < (1 - Real.exp (-t)) * t ∧
      (1 - Real.exp (-t)) * t < 2 * (Real.exp (-t) - 1 + t) := by
  constructor
  · have h1 : (1 - Real.exp (-t)) * t - (Real.exp (-t) - 1 + t) =
        Real.exp (-t) * (Real.exp t - 1 - t) := by
      have hexp : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      calc (1 - Real.exp (-t)) * t - (Real.exp (-t) - 1 + t)
          = 1 - Real.exp (-t) - Real.exp (-t) * t := by ring
        _ = Real.exp (-t) * Real.exp t - Real.exp (-t) - Real.exp (-t) * t := by rw [hexp]
        _ = Real.exp (-t) * (Real.exp t - 1 - t) := by ring
    linarith [mul_pos (Real.exp_pos (-t)) (show 0 < Real.exp t - 1 - t by
      linarith [Real.add_one_lt_exp ht.ne'])]
  · let g₁ : ℝ → ℝ := fun u ↦ (u - 1) * Real.exp u + 1
    have hg₁' : ∀ u : ℝ, HasDerivAt g₁ (u * Real.exp u) u := fun u ↦ by
      have h := (((hasDerivAt_id' u).sub_const 1).mul (Real.hasDerivAt_exp u)).add_const 1
      exact h.congr_deriv (by ring)
    have hg₁_mono : StrictMonoOn g₁ (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun u _ ↦ (hg₁' u).continuousAt.continuousWithinAt)
        (fun u hu ↦ by
          rw [interior_Ici] at hu; rw [(hg₁' u).deriv]; exact mul_pos hu (Real.exp_pos u))
    let g : ℝ → ℝ := fun u ↦ (u - 2) * Real.exp u + u + 2
    have hg' : ∀ u : ℝ, HasDerivAt g (g₁ u) u := fun u ↦ by
      have h := ((((hasDerivAt_id' u).sub_const 2).mul (Real.hasDerivAt_exp u)).add
        (hasDerivAt_id' u)).add_const 2
      exact h.congr_deriv (by dsimp [g₁]; ring)
    have hg_mono : StrictMonoOn g (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun u _ ↦ (hg' u).continuousAt.continuousWithinAt)
        (fun u hu ↦ by
          rw [interior_Ici] at hu; rw [(hg' u).deriv]
          simpa [g₁] using hg₁_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu.le) hu)
    have hgt : 0 < g t := by
      simpa [g] using hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
    have hid : 2 * (Real.exp (-t) - 1 + t) - (1 - Real.exp (-t)) * t = Real.exp (-t) * g t := by
      have hexp : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      dsimp only [g]
      calc 2 * (Real.exp (-t) - 1 + t) - (1 - Real.exp (-t)) * t
          = (t - 2) * 1 + (t + 2) * Real.exp (-t) := by ring
        _ = (t - 2) * (Real.exp (-t) * Real.exp t) + (t + 2) * Real.exp (-t) := by rw [hexp]
        _ = Real.exp (-t) * ((t - 2) * Real.exp t + t + 2) := by ring
    linarith [mul_pos (Real.exp_pos (-t)) hgt]

private lemma min_sq_self_PosJumpIntegrable {ρ : Measure ℝ} (hρ : IsPosMartingaleJumpMeasure ρ) :
    IntegrableOn (fun v : ℝ ↦ min (v ^ 2) v) (Ioi 0) ρ := by
  refine ⟨(continuous_pow 2 |>.min continuous_id).measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_).trans_lt hρ.2
  exact Real.eNorm_eq_ofReal (le_min (sq_nonneg v) hv.le)

private lemma le_mul_min_of_le {c a b x : ℝ} (ha : x ≤ c * a) (hb : x ≤ c * b) :
    x ≤ c * min a b := by
  rcases le_total a b with hab | hba
  · rwa [min_eq_left hab]
  · rwa [min_eq_right hba]

private lemma min_mul_sq_le {b v : ℝ} (hv : 0 ≤ v) :
    min ((b * v) ^ 2) (b * v) ≤ max (b ^ 2) b * min (v ^ 2) v := by
  refine le_mul_min_of_le ?_ ?_
  · calc min ((b * v) ^ 2) (b * v) ≤ (b * v) ^ 2 := min_le_left _ _
      _ = b ^ 2 * v ^ 2 := by ring
      _ ≤ max (b ^ 2) b * v ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg v)
  · calc min ((b * v) ^ 2) (b * v) ≤ b * v := min_le_right _ _
      _ ≤ max (b ^ 2) b * v := mul_le_mul_of_nonneg_right (le_max_right _ _) hv

private lemma norm_one_sub_exp_neg_mul_le {u B v : ℝ} (hu0 : 0 ≤ u) (huB : u ≤ B) (hv : 0 < v) :
    ‖(1 - Real.exp (-u * v)) * v‖ ≤ max B 1 * min (v ^ 2) v := by
  have huv_nn : 0 ≤ (1 - Real.exp (-u * v)) * v :=
    mul_nonneg (by linarith [Real.exp_le_one_iff.mpr (by nlinarith [hv.le] : -u * v ≤ 0)]) hv.le
  rw [Real.norm_of_nonneg huv_nn]
  refine le_mul_min_of_le ?_ ?_
  · have h1 : 1 - Real.exp (-u * v) ≤ u * v := by
      rw [neg_mul]; linarith [Real.add_one_le_exp (-(u * v))]
    calc (1 - Real.exp (-u * v)) * v ≤ u * v * v := mul_le_mul_of_nonneg_right h1 hv.le
      _ = u * v ^ 2 := by ring
      _ ≤ max B 1 * v ^ 2 :=
        mul_le_mul_of_nonneg_right (huB.trans (le_max_left _ _)) (sq_nonneg v)
  · have h1 : 1 - Real.exp (-u * v) ≤ 1 := by linarith [Real.exp_pos (-u * v)]
    calc (1 - Real.exp (-u * v)) * v ≤ 1 * v := mul_le_mul_of_nonneg_right h1 hv.le
      _ ≤ max B 1 * v := by nlinarith [le_max_right B 1, hv.le]

/-- Integrability of the compensated Laplace kernel $v \mapsto e^{-b v} - 1 + b v$ on $(0, \infty)$
for every $b \ge 0$ under `IsPosMartingaleJumpMeasure ρ`. -/
theorem integrableOn_jumpLaplaceKernel {ρ : Measure ℝ} (hρ : IsPosMartingaleJumpMeasure ρ)
    {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-b * v) - 1 + b * v) (Ioi 0) ρ := by
  refine ((min_sq_self_PosJumpIntegrable hρ).const_mul (max (b ^ 2) b)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hbv : 0 ≤ b * v := mul_nonneg hb hv.le
  rw [neg_mul, Real.norm_of_nonneg (exp_neg_sub_one_add_nonneg (b * v))]
  exact (exp_neg_sub_one_add_le_min hbv).trans (min_mul_sq_le hv.le)

/-- Integrability of the compensated Laplace kernel under `IsNontrivialPosJumpMeasure ρ`. -/
theorem IsNontrivialPosJumpMeasure.integrableOn_jumpLaplaceKernel {ρ : Measure ℝ}
    (hρ : IsNontrivialPosJumpMeasure ρ) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-b * v) - 1 + b * v) (Ioi 0) ρ :=
  Papers.arxiv_2402_07503.integrableOn_jumpLaplaceKernel hρ.isPosMartingaleJumpMeasure hb

/-- Nonnegativity of `jumpLaplaceExponent ρ b` for every $b \in \mathbb{R}$. -/
theorem jumpLaplaceExponent_nonneg (ρ : Measure ℝ) (b : ℝ) :
    0 ≤ jumpLaplaceExponent ρ b := by
  rw [jumpLaplaceExponent_def]
  refine setIntegral_nonneg measurableSet_Ioi fun v _ ↦ ?_
  rw [neg_mul]; exact exp_neg_sub_one_add_nonneg (b * v)

/-- Strict positivity $0 < J_\rho(b)$ for every $b > 0$ under `IsNontrivialPosJumpMeasure ρ`. -/
theorem jumpLaplaceExponent_pos {ρ : Measure ℝ} (hρ : IsNontrivialPosJumpMeasure ρ)
    {b : ℝ} (hb : 0 < b) : 0 < jumpLaplaceExponent ρ b := by
  have hint := hρ.integrableOn_jumpLaplaceKernel hb.le
  rw [jumpLaplaceExponent_def]
  refine (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun v _ ↦ by
      rw [neg_mul]; exact exp_neg_sub_one_add_nonneg (b * v)) hint).mpr ?_
  rw [Measure.restrict_apply' measurableSet_Ioi]
  have hsupp : Ioi (0 : ℝ) ⊆ Function.support (fun v : ℝ ↦ Real.exp (-b * v) - 1 + b * v) :=
    fun v hv ↦ by rw [Function.mem_support, neg_mul]; exact (exp_neg_sub_one_add_pos
      (mul_pos hb hv).ne').ne'
  rw [inter_eq_right.mpr hsupp]
  exact hρ.measure_Ioi_pos

/-- Converse positivity criterion: if `IsPosMartingaleJumpMeasure ρ` and $J_\rho(b_0) > 0$ for some
$b_0 > 0$, then `IsNontrivialPosJumpMeasure ρ` holds. -/
theorem isNontrivialPosJumpMeasure_of_jumpLaplaceExponent_pos {ρ : Measure ℝ}
    (hρ : IsPosMartingaleJumpMeasure ρ) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hpos : 0 < jumpLaplaceExponent ρ b₀) : IsNontrivialPosJumpMeasure ρ := by
  refine ⟨hρ.1, ?_, hρ.2⟩
  by_contra h0
  have hzero : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ = 0 :=
    le_antisymm (not_lt.mp h0) zero_le
  have hint := min_sq_self_PosJumpIntegrable hρ
  have h_int_min : ∫ v in Ioi (0 : ℝ), min (v ^ 2) v ∂ρ = 0 := by
    have heq := integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) ↦ le_min (sq_nonneg v) hv.le)
      hint.aestronglyMeasurable
    rw [heq, hzero, ENNReal.toReal_zero]
  have hle : jumpLaplaceExponent ρ b₀ ≤
      max (b₀ ^ 2) b₀ * ∫ v in Ioi (0 : ℝ), min (v ^ 2) v ∂ρ := by
    rw [jumpLaplaceExponent_def, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_jumpLaplaceKernel hρ hb₀.le)
      (hint.const_mul _) measurableSet_Ioi fun v hv ↦ ?_
    rw [neg_mul]
    exact (exp_neg_sub_one_add_le_min (mul_pos hb₀ hv).le).trans (min_mul_sq_le hv.le)
  rw [h_int_min, mul_zero] at hle
  exact lt_irrefl 0 (hpos.trans_le hle)

/-- Additivity of `jumpLaplaceExponent` over positive martingale jump measures for $b \ge 0$. -/
theorem jumpLaplaceExponent_add {ρ₁ ρ₂ : Measure ℝ}
    (h₁ : IsPosMartingaleJumpMeasure ρ₁) (h₂ : IsPosMartingaleJumpMeasure ρ₂)
    {b : ℝ} (hb : 0 ≤ b) :
    jumpLaplaceExponent (ρ₁ + ρ₂) b = jumpLaplaceExponent ρ₁ b + jumpLaplaceExponent ρ₂ b := by
  rw [jumpLaplaceExponent_def, jumpLaplaceExponent_def, jumpLaplaceExponent_def,
    Measure.restrict_add, integral_add_measure (integrableOn_jumpLaplaceKernel h₁ hb)
      (integrableOn_jumpLaplaceKernel h₂ hb)]

/-- Finite-sum linearity of `jumpLaplaceExponent` over positive martingale jump measures for
$b \ge 0$. -/
theorem jumpLaplaceExponent_finsetSum {ι : Type*} (s : Finset ι) (ρ : ι → Measure ℝ)
    (h : ∀ i ∈ s, IsPosMartingaleJumpMeasure (ρ i)) {b : ℝ} (hb : 0 ≤ b) :
    jumpLaplaceExponent (∑ i ∈ s, ρ i) b = ∑ i ∈ s, jumpLaplaceExponent (ρ i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      jumpLaplaceExponent_add (h a (Finset.mem_insert_self a s))
        (isPosMartingaleJumpMeasure_finsetSum s ρ fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) hb,
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-- Continuity of `jumpLaplaceExponent ρ` on $[0, \infty)$ under `IsPosMartingaleJumpMeasure ρ`. -/
theorem continuousOn_jumpLaplaceExponent {ρ : Measure ℝ} (hρ : IsPosMartingaleJumpMeasure ρ) :
    ContinuousOn (jumpLaplaceExponent ρ) (Ici 0) := by
  intro b₀ hb₀
  let B : ℝ := b₀ + 1
  refine MeasureTheory.continuousWithinAt_of_dominated
    (bound := fun v : ℝ ↦ max (B ^ 2) B * min (v ^ 2) v)
    (Eventually.of_forall fun _ ↦ by fun_prop) ?_
    ((min_sq_self_PosJumpIntegrable hρ).const_mul _) ?_
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show b₀ < B by dsimp [B]; linarith)),
      self_mem_nhdsWithin] with b hb_lt hb_ge
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hbv : 0 ≤ b * v := mul_nonneg hb_ge hv.le
    rw [neg_mul, Real.norm_of_nonneg (exp_neg_sub_one_add_nonneg (b * v))]
    refine (exp_neg_sub_one_add_le_min hbv).trans ((min_mul_sq_le hv.le).trans ?_)
    refine mul_le_mul_of_nonneg_right (max_le_max ?_ hb_lt.le) (le_min (sq_nonneg v) hv.le)
    nlinarith [mem_Ici.mp hb_ge, hb_lt.le, mem_Ici.mp hb₀]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    exact Continuous.continuousWithinAt (by fun_prop)

/-- Integrability of the derivative kernel $v \mapsto (1 - e^{-b v}) v$ on $(0, \infty)$ for
$b \ge 0$ under `IsPosMartingaleJumpMeasure ρ`. -/
theorem integrableOn_jumpLaplaceDerivKernel {ρ : Measure ℝ} (hρ : IsPosMartingaleJumpMeasure ρ)
    {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun v : ℝ ↦ (1 - Real.exp (-b * v)) * v) (Ioi 0) ρ := by
  refine ((min_sq_self_PosJumpIntegrable hρ).const_mul (max b 1)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact norm_one_sub_exp_neg_mul_le hb le_rfl hv

/-- Differentiability under the integral sign for `jumpLaplaceExponent ρ` at every $b > 0$ under
`IsPosMartingaleJumpMeasure ρ`. -/
theorem hasDerivAt_jumpLaplaceExponent {ρ : Measure ℝ} (hρ : IsPosMartingaleJumpMeasure ρ)
    {b : ℝ} (hb : 0 < b) :
    HasDerivAt (jumpLaplaceExponent ρ)
      (∫ v in Ioi (0 : ℝ), (1 - Real.exp (-b * v)) * v ∂ρ) b := by
  let B : ℝ := b + 1
  have hs : Ioo (0 : ℝ) B ∈ 𝓝 b := Ioo_mem_nhds hb (by dsimp [B]; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ.restrict (Ioi 0))
    (F := fun u v : ℝ ↦ Real.exp (-u * v) - 1 + u * v)
    (F' := fun u v : ℝ ↦ (1 - Real.exp (-u * v)) * v)
    (bound := fun v : ℝ ↦ max B 1 * min (v ^ 2) v) hs
    (Eventually.of_forall fun _ ↦ by fun_prop)
    (integrableOn_jumpLaplaceKernel hρ hb.le) (by fun_prop) ?_
    ((min_sq_self_PosJumpIntegrable hρ).const_mul _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv u hu
    exact norm_one_sub_exp_neg_mul_le hu.1.le hu.2.le hv
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _ u _
    have h1 : HasDerivAt (fun x : ℝ ↦ -x * v) (-v) u := by
      simpa using (hasDerivAt_id' u).neg.mul_const v
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * v) - 1) (Real.exp (-u * v) * (-v)) u :=
      h1.exp.sub_const 1
    have h3 : HasDerivAt (fun x : ℝ ↦ x * v) v u := by simpa using (hasDerivAt_id' u).mul_const v
    exact (h2.add h3).congr_deriv (by ring)

/-- Continuous differentiability of `jumpLaplaceExponent ρ` on $(0, \infty)$ under
`IsPosMartingaleJumpMeasure ρ`. -/
theorem contDiffOn_jumpLaplaceExponent {ρ : Measure ℝ} (hρ : IsPosMartingaleJumpMeasure ρ) :
    ContDiffOn ℝ 1 (jumpLaplaceExponent ρ) (Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl]
  refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr ⟨fun b hb ↦
    (hasDerivAt_jumpLaplaceExponent hρ hb).differentiableAt.differentiableWithinAt,
    ⟨fun h ↦ by simp at h, ?_⟩⟩
  simp only [Nat.cast_zero, contDiffOn_zero]
  refine ContinuousOn.congr
    (f := fun b ↦ ∫ v in Ioi (0 : ℝ), (1 - Real.exp (-b * v)) * v ∂ρ) ?_
    (fun b hb ↦ (hasDerivAt_jumpLaplaceExponent hρ (mem_Ioi.mp hb)).deriv)
  intro b₀ hb₀
  let B : ℝ := b₀ + 1
  refine MeasureTheory.continuousWithinAt_of_dominated
    (bound := fun v : ℝ ↦ max B 1 * min (v ^ 2) v)
    (Eventually.of_forall fun _ ↦ by fun_prop) ?_
    ((min_sq_self_PosJumpIntegrable hρ).const_mul _) ?_
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show b₀ < B by dsimp [B]; linarith)),
      self_mem_nhdsWithin] with b hb_lt hb_pos
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact norm_one_sub_exp_neg_mul_le (mem_Ioi.mp hb_pos).le hb_lt.le hv
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    exact Continuous.continuousWithinAt (by fun_prop)

private lemma setIntegral_Ioi_pos_of_forall_pos {ρ : Measure ℝ} (hρ : IsNontrivialPosJumpMeasure ρ)
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ioi 0) ρ) (hg_pos : ∀ v > 0, 0 < g v) :
    0 < ∫ v in Ioi (0 : ℝ), g v ∂ρ := by
  refine (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ (hg_pos v hv).le) hg_int).mpr ?_
  rw [Measure.restrict_apply' measurableSet_Ioi,
    inter_eq_right.mpr (fun v hv ↦ Function.mem_support.mpr (hg_pos v hv).ne')]
  exact hρ.measure_Ioi_pos

private lemma jumpLaplaceExponent_lt_mul_deriv_lt_two {ρ : Measure ℝ}
    (hρ : IsNontrivialPosJumpMeasure ρ) {b : ℝ} (hb : 0 < b) :
    jumpLaplaceExponent ρ b < b * ∫ v in Ioi (0 : ℝ), (1 - Real.exp (-b * v)) * v ∂ρ ∧
      b * ∫ v in Ioi (0 : ℝ), (1 - Real.exp (-b * v)) * v ∂ρ < 2 * jumpLaplaceExponent ρ b := by
  have hint_J := hρ.integrableOn_jumpLaplaceKernel hb.le
  have hint_D := integrableOn_jumpLaplaceDerivKernel hρ.isPosMartingaleJumpMeasure hb.le
  constructor
  · rw [jumpLaplaceExponent_def, ← integral_const_mul, ← sub_pos,
      ← integral_sub (hint_D.const_mul b) hint_J]
    refine setIntegral_Ioi_pos_of_forall_pos hρ ((hint_D.const_mul b).sub hint_J) fun v hv ↦ ?_
    have hlt := (exp_neg_sub_one_add_lt_mul_lt_two_mul (mul_pos hb hv)).1
    rw [← neg_mul] at hlt; linarith
  · rw [jumpLaplaceExponent_def, ← integral_const_mul, ← integral_const_mul, ← sub_pos,
      ← integral_sub (hint_J.const_mul 2) (hint_D.const_mul b)]
    refine setIntegral_Ioi_pos_of_forall_pos hρ
      ((hint_J.const_mul 2).sub (hint_D.const_mul b)) fun v hv ↦ ?_
    have hlt := (exp_neg_sub_one_add_lt_mul_lt_two_mul (mul_pos hb hv)).2
    rw [← neg_mul] at hlt; linarith

/-- Strict monotonicity of $b \mapsto J_\rho(b) / b$ on $(0, \infty)$ under
`IsNontrivialPosJumpMeasure ρ`. -/
theorem strictMonoOn_jumpLaplaceExponent_div {ρ : Measure ℝ} (hρ : IsNontrivialPosJumpMeasure ρ) :
    StrictMonoOn (fun b ↦ jumpLaplaceExponent ρ b / b) (Ioi 0) := by
  have hd : ∀ b > (0 : ℝ), HasDerivAt (fun x ↦ jumpLaplaceExponent ρ x / x)
      (((∫ v in Ioi (0 : ℝ), (1 - Real.exp (-b * v)) * v ∂ρ) * b -
        jumpLaplaceExponent ρ b * 1) / b ^ 2) b := fun b hb ↦
    (hasDerivAt_jumpLaplaceExponent hρ.isPosMartingaleJumpMeasure hb).div (hasDerivAt_id b) hb.ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun b hb ↦ (hd b hb).continuousAt.continuousWithinAt) fun b hb ↦ ?_
  rw [interior_Ioi] at hb; rw [(hd b hb).deriv]
  exact div_pos (by linarith [(jumpLaplaceExponent_lt_mul_deriv_lt_two hρ hb).1]) (sq_pos_of_pos hb)

/-- Right-hand limit $\lim_{b \to 0^+} J_\rho(b) / b = 0$ under `IsPosMartingaleJumpMeasure ρ`. -/
theorem tendsto_jumpLaplaceExponent_div_nhdsGT_zero_of_posMartingale {ρ : Measure ℝ}
    (hρ : IsPosMartingaleJumpMeasure ρ) :
    Tendsto (fun b ↦ jumpLaplaceExponent ρ b / b) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto
      (fun b : ℝ ↦ ∫ v in Ioi (0 : ℝ), (Real.exp (-b * v) - 1 + b * v) / b ∂ρ)
      (𝓝[>] 0) (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ) ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ min (v ^ 2) v)
      (.of_forall fun _ ↦ by fun_prop)
      (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun b hb ↦ ?_)
      (min_sq_self_PosJumpIntegrable hρ) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hbv : 0 ≤ b * v := mul_nonneg hb.1.le hv.le
      rw [neg_mul, Real.norm_of_nonneg (div_nonneg (exp_neg_sub_one_add_nonneg (b * v)) hb.1.le),
        div_le_iff₀ hb.1]
      refine (exp_neg_sub_one_add_le_min hbv).trans ?_
      rw [mul_comm (min (v ^ 2) v) b]
      refine le_mul_min_of_le ?_ (min_le_right ((b * v) ^ 2) (b * v))
      calc min ((b * v) ^ 2) (b * v) ≤ (b * v) ^ 2 := min_le_left _ _
        _ = b * (b * v ^ 2) := by ring
        _ ≤ 1 * (b * v ^ 2) :=
          mul_le_mul_of_nonneg_right hb.2.le (mul_nonneg hb.1.le (sq_nonneg v))
        _ = b * v ^ 2 := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have ht : Tendsto (fun b : ℝ ↦ b * (v ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa using
          (((continuous_id.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul_const
            (v ^ 2 / 2))
      refine squeeze_zero_norm' (eventually_of_mem self_mem_nhdsWithin fun b (hb : 0 < b) ↦ ?_) ht
      rw [neg_mul, Real.norm_of_nonneg (div_nonneg (exp_neg_sub_one_add_nonneg (b * v)) hb.le),
        div_le_iff₀ hb]
      calc Real.exp (-(b * v)) - 1 + b * v ≤ (b * v) ^ 2 / 2 :=
            exp_neg_sub_one_add_le_half_sq (mul_pos hb hv).le
        _ = b * (v ^ 2 / 2) * b := by ring
  simpa only [jumpLaplaceExponent_def, integral_div, integral_zero] using hlim

/-- Right-hand limit $\lim_{b \to 0^+} J_\rho(b) / b = 0$ under `IsNontrivialPosJumpMeasure ρ`. -/
theorem tendsto_jumpLaplaceExponent_div_nhdsGT_zero {ρ : Measure ℝ}
    (hρ : IsNontrivialPosJumpMeasure ρ) :
    Tendsto (fun b ↦ jumpLaplaceExponent ρ b / b) (𝓝[>] 0) (𝓝 0) :=
  tendsto_jumpLaplaceExponent_div_nhdsGT_zero_of_posMartingale hρ.isPosMartingaleJumpMeasure

/-- Strict antitonicity of $b \mapsto J_\rho(b) / b^2$ on $(0, \infty)$ under
`IsNontrivialPosJumpMeasure ρ`. -/
theorem strictAntiOn_jumpLaplaceExponent_div_sq {ρ : Measure ℝ}
    (hρ : IsNontrivialPosJumpMeasure ρ) :
    StrictAntiOn (fun b ↦ jumpLaplaceExponent ρ b / b ^ 2) (Ioi 0) := by
  have hd : ∀ b > (0 : ℝ), HasDerivAt (fun x ↦ jumpLaplaceExponent ρ x / x ^ 2)
      (((∫ v in Ioi (0 : ℝ), (1 - Real.exp (-b * v)) * v ∂ρ) * b ^ 2 -
        jumpLaplaceExponent ρ b * (2 * b)) / (b ^ 2) ^ 2) b := fun b hb ↦
    (hasDerivAt_jumpLaplaceExponent hρ.isPosMartingaleJumpMeasure hb).div
      (by simpa using hasDerivAt_pow 2 b) (sq_pos_of_pos hb).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun b hb ↦ (hd b hb).continuousAt.continuousWithinAt) fun b hb ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hb; rw [(hd b hb).deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (sq_pos_of_pos hb))
  have hlt := (jumpLaplaceExponent_lt_mul_deriv_lt_two hρ hb).2
  nlinarith

/-- Asymptotic subquadraticity $\lim_{b \to +\infty} J_\rho(b) / b^2 = 0$ under
`IsPosMartingaleJumpMeasure ρ`. -/
theorem tendsto_jumpLaplaceExponent_div_sq_atTop_of_posMartingale {ρ : Measure ℝ}
    (hρ : IsPosMartingaleJumpMeasure ρ) :
    Tendsto (fun b ↦ jumpLaplaceExponent ρ b / b ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun b : ℝ ↦ ∫ v in Ioi (0 : ℝ), (Real.exp (-b * v) - 1 + b * v) / b ^ 2 ∂ρ)
      atTop (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ) ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ min (v ^ 2) v)
      (.of_forall fun _ ↦ by fun_prop) (eventually_ge_atTop (1 : ℝ) |>.mono fun b hb ↦ ?_)
      (min_sq_self_PosJumpIntegrable hρ) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hb0 : 0 < b := zero_lt_one.trans_le hb
      have hbv : 0 ≤ b * v := mul_nonneg hb0.le hv.le
      rw [neg_mul, Real.norm_of_nonneg (div_nonneg (exp_neg_sub_one_add_nonneg (b * v))
          (sq_nonneg b)),
        div_le_iff₀ (sq_pos_of_pos hb0), mul_comm (min (v ^ 2) v) (b ^ 2)]
      refine (exp_neg_sub_one_add_le_min hbv).trans (le_mul_min_of_le
        ((min_le_left ((b * v) ^ 2) (b * v)).trans_eq (by ring)) ?_)
      calc min ((b * v) ^ 2) (b * v) ≤ b * v := min_le_right _ _
        _ ≤ b ^ 2 * v := mul_le_mul_of_nonneg_right (by nlinarith) hv.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      refine squeeze_zero_norm' (eventually_gt_atTop (0 : ℝ) |>.mono fun b hb ↦ ?_)
        (by simpa using tendsto_inv_atTop_zero.const_mul v)
      rw [neg_mul, Real.norm_of_nonneg (div_nonneg (exp_neg_sub_one_add_nonneg (b * v))
          (sq_nonneg b)),
        div_le_iff₀ (sq_pos_of_pos hb)]
      calc Real.exp (-(b * v)) - 1 + b * v ≤ b * v :=
            (exp_neg_sub_one_add_le_min (mul_pos hb hv).le).trans (min_le_right _ _)
        _ = v * b⁻¹ * b ^ 2 := by field_simp [hb.ne']
  simpa only [jumpLaplaceExponent_def, integral_div, integral_zero] using hlim

/-- Asymptotic subquadraticity $\lim_{b \to +\infty} J_\rho(b) / b^2 = 0$ under
`IsNontrivialPosJumpMeasure ρ`. -/
theorem tendsto_jumpLaplaceExponent_div_sq_atTop {ρ : Measure ℝ}
    (hρ : IsNontrivialPosJumpMeasure ρ) :
    Tendsto (fun b ↦ jumpLaplaceExponent ρ b / b ^ 2) atTop (𝓝 0) :=
  tendsto_jumpLaplaceExponent_div_sq_atTop_of_posMartingale hρ.isPosMartingaleJumpMeasure

/-- Two-sided strict quadratic-linear bounds
$\frac{J_\rho(b_0)}{b_0^2} b^2 < J_\rho(b) < \frac{J_\rho(b_0)}{b_0} b$ for $b_0 > 0$ and
$b \in (0, b_0)$ under `IsNontrivialPosJumpMeasure ρ`. -/
theorem jumpLaplaceExponent_bounds {ρ : Measure ℝ} (hρ : IsNontrivialPosJumpMeasure ρ)
    {b₀ b : ℝ} (hb₀ : 0 < b₀) (hb : b ∈ Ioo 0 b₀) :
    jumpLaplaceExponent ρ b₀ / b₀ ^ 2 * b ^ 2 < jumpLaplaceExponent ρ b ∧
      jumpLaplaceExponent ρ b < jumpLaplaceExponent ρ b₀ / b₀ * b :=
  ⟨(lt_div_iff₀ (sq_pos_of_pos hb.1)).mp (strictAntiOn_jumpLaplaceExponent_div_sq hρ hb.1 hb₀ hb.2),
    (div_lt_iff₀ hb.1).mp (strictMonoOn_jumpLaplaceExponent_div hρ hb.1 hb₀ hb.2)⟩

/-- Non-strict two-sided quadratic-linear bounds for general `IsPosMartingaleJumpMeasure ρ` on
$[0, b_0]$. -/
theorem jumpLaplaceExponent_bounds_le {ρ : Measure ℝ} (hρ : IsPosMartingaleJumpMeasure ρ)
    {b₀ b : ℝ} (hb₀ : 0 < b₀) (hb0 : 0 ≤ b) (hbb₀ : b ≤ b₀) :
    jumpLaplaceExponent ρ b₀ / b₀ ^ 2 * b ^ 2 ≤ jumpLaplaceExponent ρ b ∧
      jumpLaplaceExponent ρ b ≤ jumpLaplaceExponent ρ b₀ / b₀ * b := by
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · simp
  rcases eq_or_lt_of_le hbb₀ with rfl | hb_lt
  · constructor <;> [field_simp [hb_pos.ne']; field_simp [hb_pos.ne']] <;> exact le_rfl
  by_cases hpos : 0 < jumpLaplaceExponent ρ b₀
  · have h := jumpLaplaceExponent_bounds
      (isNontrivialPosJumpMeasure_of_jumpLaplaceExponent_pos hρ hb₀ hpos) hb₀ ⟨hb_pos, hb_lt⟩
    exact ⟨h.1.le, h.2.le⟩
  · have hJ0 : jumpLaplaceExponent ρ b₀ = 0 :=
      le_antisymm (not_lt.mp hpos) (jumpLaplaceExponent_nonneg ρ b₀)
    have hJb : jumpLaplaceExponent ρ b = 0 := by
      by_contra hne
      have hJb_pos : 0 < jumpLaplaceExponent ρ b :=
        lt_of_le_of_ne (jumpLaplaceExponent_nonneg ρ b) (Ne.symm hne)
      exact (jumpLaplaceExponent_pos
        (isNontrivialPosJumpMeasure_of_jumpLaplaceExponent_pos hρ hb_pos hJb_pos) hb₀).ne' hJ0
    simp [hJ0, hJb]

/-- Full Laplace exponent $J(b) = \frac{1}{2} q b^2 + J_\rho(b)$ of a one-dimensional spectrally
positive Lévy martingale with Gaussian variance $q \ge 0$ and jump measure $\rho$. -/
def levyMartingaleLaplaceExponent (q : ℝ) (ρ : Measure ℝ) (b : ℝ) : ℝ :=
  (1 / 2) * q * b ^ 2 + jumpLaplaceExponent ρ b

/-- Definitional unfolding of `levyMartingaleLaplaceExponent`. -/
theorem levyMartingaleLaplaceExponent_def (q : ℝ) (ρ : Measure ℝ) (b : ℝ) :
    levyMartingaleLaplaceExponent q ρ b = (1 / 2) * q * b ^ 2 + jumpLaplaceExponent ρ b := rfl

@[simp, grind =]
theorem levyMartingaleLaplaceExponent_zero (q : ℝ) (ρ : Measure ℝ) :
    levyMartingaleLaplaceExponent q ρ 0 = 0 := by
  simp [levyMartingaleLaplaceExponent_def]

/-- Nonnegativity of `levyMartingaleLaplaceExponent q ρ b` for $q \ge 0$. -/
theorem levyMartingaleLaplaceExponent_nonneg {q : ℝ} (hq : 0 ≤ q) (ρ : Measure ℝ) (b : ℝ) :
    0 ≤ levyMartingaleLaplaceExponent q ρ b :=
  add_nonneg (by positivity) (jumpLaplaceExponent_nonneg ρ b)

/-- Differentiability of `levyMartingaleLaplaceExponent q ρ` at every $b > 0$ under
`IsPosMartingaleJumpMeasure ρ`. -/
theorem hasDerivAt_levyMartingaleLaplaceExponent {q : ℝ} {ρ : Measure ℝ}
    (hρ : IsPosMartingaleJumpMeasure ρ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (levyMartingaleLaplaceExponent q ρ)
      (q * b + ∫ v in Ioi (0 : ℝ), (1 - Real.exp (-b * v)) * v ∂ρ) b := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * q * x ^ 2) (q * b) b :=
    ((hasDerivAt_pow 2 b).const_mul ((1 / 2) * q)).congr_deriv (by ring)
  exact h1.add (hasDerivAt_jumpLaplaceExponent hρ hb)

/-- Continuous differentiability of `levyMartingaleLaplaceExponent q ρ` on $(0, \infty)$. -/
theorem contDiffOn_levyMartingaleLaplaceExponent (q : ℝ) {ρ : Measure ℝ}
    (hρ : IsPosMartingaleJumpMeasure ρ) :
    ContDiffOn ℝ 1 (levyMartingaleLaplaceExponent q ρ) (Ioi 0) :=
  (ContDiff.contDiffOn (by fun_prop)).add (contDiffOn_jumpLaplaceExponent hρ)

/-- Continuity of `levyMartingaleLaplaceExponent q ρ` on $[0, \infty)$. -/
theorem continuousOn_levyMartingaleLaplaceExponent (q : ℝ) {ρ : Measure ℝ}
    (hρ : IsPosMartingaleJumpMeasure ρ) :
    ContinuousOn (levyMartingaleLaplaceExponent q ρ) (Ici 0) :=
  (Continuous.continuousOn (by fun_prop)).add (continuousOn_jumpLaplaceExponent hρ)

/-- Strict positivity of `levyMartingaleLaplaceExponent q ρ` on $(0, \infty)$ when either $q > 0$
or `IsNontrivialPosJumpMeasure ρ`. -/
theorem levyMartingaleLaplaceExponent_pos_of_pos {q : ℝ} (hq : 0 ≤ q) {ρ : Measure ℝ}
    (hnt : 0 < q ∨ IsNontrivialPosJumpMeasure ρ) {b : ℝ} (hb : 0 < b) :
    0 < levyMartingaleLaplaceExponent q ρ b := by
  rw [levyMartingaleLaplaceExponent_def]
  rcases hnt with hq_pos | hρ_nt
  · exact add_pos_of_pos_of_nonneg (by positivity) (jumpLaplaceExponent_nonneg ρ b)
  · exact add_pos_of_nonneg_of_pos (by positivity) (jumpLaplaceExponent_pos hρ_nt hb)

/-- Strict monotonicity of `levyMartingaleLaplaceExponent q ρ` on $[0, \infty)$ when $q \ge 0$,
`IsPosMartingaleJumpMeasure ρ`, and either $q > 0$ or `IsNontrivialPosJumpMeasure ρ`. -/
theorem strictMonoOn_levyMartingaleLaplaceExponent {q : ℝ} (hq : 0 ≤ q) {ρ : Measure ℝ}
    (hρ : IsPosMartingaleJumpMeasure ρ) (hnt : 0 < q ∨ IsNontrivialPosJumpMeasure ρ) :
    StrictMonoOn (levyMartingaleLaplaceExponent q ρ) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuousOn_levyMartingaleLaplaceExponent q hρ) fun b hb ↦ ?_
  rw [interior_Ici, mem_Ioi] at hb
  rw [(hasDerivAt_levyMartingaleLaplaceExponent hρ hb).deriv]
  have hd_nn : 0 ≤ ∫ v in Ioi (0 : ℝ), (1 - Real.exp (-b * v)) * v ∂ρ :=
    setIntegral_nonneg measurableSet_Ioi fun v (hv : 0 < v) ↦
      mul_nonneg (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -b * v ≤ 0)]) hv.le
  rcases hnt with hq_pos | hρ_nt
  · linarith [mul_pos hq_pos hb]
  · have hlt := (jumpLaplaceExponent_lt_mul_deriv_lt_two hρ_nt hb).1
    have hd_pos : 0 < ∫ v in Ioi (0 : ℝ), (1 - Real.exp (-b * v)) * v ∂ρ :=
      pos_of_mul_pos_right ((jumpLaplaceExponent_pos hρ_nt hb).trans hlt) hb.le
    linarith [mul_nonneg hq hb.le]

/-- If $J(b) = \frac{1}{2} q b^2 + J_\rho(b)$ with $q \ge 0$ and `IsPosMartingaleJumpMeasure ρ` is
regularly varying at $0^+$, then $q > 0$ or `IsNontrivialPosJumpMeasure ρ`. -/
theorem nontrivial_of_isRegularlyVaryingAtZero_levyMartingaleLaplaceExponent {q α : ℝ} (hq : 0 ≤ q)
    {ρ : Measure ℝ} (hρ : IsPosMartingaleJumpMeasure ρ)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent q ρ) α) :
    0 < q ∨ IsNontrivialPosJumpMeasure ρ := by
  obtain ⟨u, hJu, hu_pos⟩ := (hrv.eventually_pos.and self_mem_nhdsWithin).exists
  rcases hq.eq_or_lt with rfl | hq_pos
  · exact Or.inr (isNontrivialPosJumpMeasure_of_jumpLaplaceExponent_pos hρ hu_pos
      (by simpa [levyMartingaleLaplaceExponent_def] using hJu))
  · exact Or.inl hq_pos

/-- Scaling bounds $b^2 J(y) \le J(b y) \le b J(y)$ for every $y > 0$ and $b \in [0, 1]$ on any
spectrally positive Lévy-martingale Laplace exponent $J = \frac{1}{2} q (\cdot)^2 + J_\rho$. -/
theorem levyMartingaleLaplaceExponent_mul_bounds {q : ℝ} (hq : 0 ≤ q) {ρ : Measure ℝ}
    (hρ : IsPosMartingaleJumpMeasure ρ) {y b : ℝ} (hy : 0 < y) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    b ^ 2 * levyMartingaleLaplaceExponent q ρ y ≤ levyMartingaleLaplaceExponent q ρ (b * y) ∧
      levyMartingaleLaplaceExponent q ρ (b * y) ≤ b * levyMartingaleLaplaceExponent q ρ y := by
  have hJ := jumpLaplaceExponent_bounds_le hρ hy (mul_nonneg hb0 hy.le)
    (mul_le_of_le_one_left hy.le hb1)
  have h1 : jumpLaplaceExponent ρ y / y ^ 2 * (b * y) ^ 2 = b ^ 2 * jumpLaplaceExponent ρ y := by
    field_simp [hy.ne']
  have h2 : jumpLaplaceExponent ρ y / y * (b * y) = b * jumpLaplaceExponent ρ y := by
    field_simp [hy.ne']
  rw [h1, h2] at hJ
  rw [levyMartingaleLaplaceExponent_def, levyMartingaleLaplaceExponent_def]
  refine ⟨by linarith [show b ^ 2 * (1 / 2 * q * y ^ 2) = 1 / 2 * q * (b * y) ^ 2 by ring, hJ.1],
    ?_⟩
  have hq_le : 1 / 2 * q * (b * y) ^ 2 ≤ b * (1 / 2 * q * y ^ 2) := by
    calc 1 / 2 * q * (b * y) ^ 2 = b ^ 2 * (1 / 2 * q * y ^ 2) := by ring
      _ ≤ b * (1 / 2 * q * y ^ 2) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith [hJ.2]

/-- Any spectrally positive Lévy-martingale Laplace exponent $J(b) = \frac{1}{2} q b^2 + J_\rho(b)$
($q \ge 0$, `IsPosMartingaleJumpMeasure ρ`) that is regularly varying at $0^+$ of index $\alpha$
necessarily satisfies $\alpha \in [1, 2]$. -/
theorem mem_Icc_of_isRegularlyVaryingAtZero_levyMartingaleLaplaceExponent {q α : ℝ} (hq : 0 ≤ q)
    {ρ : Measure ℝ} (hρ : IsPosMartingaleJumpMeasure ρ)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent q ρ) α) :
    α ∈ Icc (1 : ℝ) 2 := by
  have hnt := nontrivial_of_isRegularlyVaryingAtZero_levyMartingaleLaplaceExponent hq hρ hrv
  have hlim := hrv.tendsto_div (c := 1 / 2) (by norm_num)
  have hlo : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by
    refine ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun y (hy : 0 < y) ↦ ?_)
    rw [le_div_iff₀ (levyMartingaleLaplaceExponent_pos_of_pos hq hnt hy)]
    simpa [Real.rpow_two] using
      (levyMartingaleLaplaceExponent_mul_bounds hq hρ hy (b := 1 / 2) (by norm_num) (by norm_num)).1
  have hhi : (1 / 2 : ℝ) ^ α ≤ (1 / 2 : ℝ) ^ (1 : ℝ) := by
    refine le_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun y (hy : 0 < y) ↦ ?_)
    rw [div_le_iff₀ (levyMartingaleLaplaceExponent_pos_of_pos hq hnt hy)]
    simpa [Real.rpow_one] using
      (levyMartingaleLaplaceExponent_mul_bounds hq hρ hy (b := 1 / 2) (by norm_num) (by norm_num)).2
  refine ⟨?_, ?_⟩
  · by_contra hlt
    linarith [Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (not_le.mp hlt)]
  · by_contra hgt
    linarith [Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (not_le.mp hgt)]

/-! ### 2. Canonical Stable Constants, Closed-Form Laplace Integral, and Measure Uniqueness -/

/-- Canonical $\alpha$-stable Laplace constant $c_\alpha$, equal to $1 / 2$ at $\alpha = 2$ and
$\Gamma(2 - \alpha) / (\alpha (\alpha - 1))$ for $\alpha \neq 2$. -/
def canonicalStableConst (α : ℝ) : ℝ :=
  if α = 2 then 1 / 2 else Real.Gamma (2 - α) / (α * (α - 1))

/-- Definitional unfolding of `canonicalStableConst`. -/
theorem canonicalStableConst_def (α : ℝ) :
    canonicalStableConst α =
      if α = 2 then 1 / 2 else Real.Gamma (2 - α) / (α * (α - 1)) := rfl

@[simp, grind =]
theorem canonicalStableConst_two : canonicalStableConst 2 = 1 / 2 := by
  simp [canonicalStableConst_def]

@[simp, grind =]
theorem canonicalStableConst_of_ne_two {α : ℝ} (hα : α ≠ 2) :
    canonicalStableConst α = Real.Gamma (2 - α) / (α * (α - 1)) :=
  ite_eq_right hα

/-- Strict positivity of `canonicalStableConst α` for every $\alpha \in (1, 2]$. -/
theorem canonicalStableConst_pos {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) :
    0 < canonicalStableConst α := by
  rcases hα2.eq_or_lt with rfl | hlt
  · simp
  · rw [canonicalStableConst_of_ne_two hlt.ne]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (mul_pos (by linarith) (by linarith))

private lemma sq_mul_exp_neg_le_max {u b₀ v : ℝ} (hb₀ : 0 < b₀) (hu : b₀ ≤ u) (hv : 0 < v) :
    v ^ 2 * Real.exp (-u * v) ≤ max 1 b₀⁻¹ * min (v ^ 2) v := by
  refine le_mul_min_of_le ?_ ?_
  · calc v ^ 2 * Real.exp (-u * v)
        ≤ v ^ 2 * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [hv.le])) (sq_nonneg v)
      _ ≤ max 1 b₀⁻¹ * v ^ 2 := by nlinarith [le_max_left 1 b₀⁻¹, sq_nonneg v]
  · have hexp_mono : Real.exp (-u * v) ≤ Real.exp (-b₀ * v) :=
      Real.exp_le_exp.mpr (by nlinarith [hv.le])
    have hexp_le : Real.exp (-b₀ * v) ≤ (b₀ * v)⁻¹ := by
      rw [neg_mul, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (mul_pos hb₀ hv)]
      linarith [Real.add_one_le_exp (b₀ * v)]
    calc v ^ 2 * Real.exp (-u * v)
        ≤ v ^ 2 * Real.exp (-b₀ * v) := mul_le_mul_of_nonneg_left hexp_mono (sq_nonneg v)
      _ ≤ v ^ 2 * (b₀ * v)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg v)
      _ = b₀⁻¹ * v := by field_simp [hb₀.ne', hv.ne']
      _ ≤ max 1 b₀⁻¹ * v := mul_le_mul_of_nonneg_right (le_max_right 1 b₀⁻¹) hv.le

private lemma integrableOn_sq_exp_neg_mul_posJump {ρ : Measure ℝ}
    (hρ : IsPosMartingaleJumpMeasure ρ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun v : ℝ ↦ v ^ 2 * Real.exp (-b * v)) (Ioi 0) ρ := by
  refine ((min_sq_self_PosJumpIntegrable hρ).const_mul (max 1 b⁻¹)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg v) (Real.exp_nonneg _))]
  exact sq_mul_exp_neg_le_max hb le_rfl hv

private lemma hasDerivAt_jumpLaplaceDeriv {ρ : Measure ℝ} (hρ : IsPosMartingaleJumpMeasure ρ)
    {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun u : ℝ ↦ ∫ v in Ioi (0 : ℝ), (1 - Real.exp (-u * v)) * v ∂ρ)
      (∫ v in Ioi (0 : ℝ), v ^ 2 * Real.exp (-b * v) ∂ρ) b := by
  let b₀ : ℝ := b / 2
  have hb₀ : 0 < b₀ := half_pos hb
  have hs : Ioi b₀ ∈ 𝓝 b := Ioi_mem_nhds (by dsimp [b₀]; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ.restrict (Ioi 0))
    (F := fun u v : ℝ ↦ (1 - Real.exp (-u * v)) * v)
    (F' := fun u v : ℝ ↦ v ^ 2 * Real.exp (-u * v))
    (bound := fun v : ℝ ↦ max 1 b₀⁻¹ * min (v ^ 2) v) hs
    (Eventually.of_forall fun _ ↦ by fun_prop)
    (integrableOn_jumpLaplaceDerivKernel hρ hb.le) (by fun_prop) ?_
    ((min_sq_self_PosJumpIntegrable hρ).const_mul _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv u (hu : b₀ < u)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg v) (Real.exp_nonneg _))]
    exact sq_mul_exp_neg_le_max hb₀ hu.le hv
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _ u _
    have h1 : HasDerivAt (fun x : ℝ ↦ -x * v) (-v) u := by
      simpa using (hasDerivAt_id' u).neg.mul_const v
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x * v)) (0 - Real.exp (-u * v) * (-v)) u :=
      (hasDerivAt_const u (1 : ℝ)).sub h1.exp
    exact (h2.mul_const v).congr_deriv (by ring)

/-- Zero criterion on $[0, \infty)$ for continuous functions with zero right derivative on
$(0, \infty)$ vanishing at $0$. -/
lemma eq_zero_on_Ici_of_hasDerivAt_zero {f : ℝ → ℝ} (hcont : ContinuousOn f (Ici 0))
    (hf0 : f 0 = 0) (hderiv : ∀ u > 0, HasDerivAt f 0 u) : ∀ b ≥ 0, f b = 0 := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun u hu ↦ by
        rw [interior_Ici] at hu; exact (hderiv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Ici] at hu; rw [(hderiv u hu).deriv])
  have hanti : AntitoneOn f (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
      (fun u hu ↦ by
        rw [interior_Ici] at hu; exact (hderiv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Ici] at hu; rw [(hderiv u hu).deriv])
  intro b hb
  exact le_antisymm (by simpa [hf0] using hanti (mem_Ici.mpr le_rfl) hb hb)
    (by simpa [hf0] using hmono (mem_Ici.mpr le_rfl) hb hb)

/-- Constant criterion on $(0, \infty)$ for differentiable functions with vanishing derivative. -/
lemma eq_const_on_Ioi_of_deriv_zero {f : ℝ → ℝ}
    (hdiff : ∀ u > 0, DifferentiableAt ℝ f u) (hderiv : ∀ u > 0, deriv f u = 0) :
    ∀ b > 0, f b = f 1 := by
  have hcont : ContinuousOn f (Ioi 0) := fun u hu ↦ (hdiff u hu).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont
      (fun u hu ↦ (hdiff u (interior_subset hu)).differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Ioi] at hu; rw [hderiv u hu])
  have hanti : AntitoneOn f (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont
      (fun u hu ↦ (hdiff u (interior_subset hu)).differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Ioi] at hu; rw [hderiv u hu])
  intro b hb
  rcases le_total b 1 with hb1 | hb1
  · exact le_antisymm (hmono hb one_pos hb1) (hanti hb one_pos hb1)
  · exact le_antisymm (hanti one_pos hb hb1) (hmono one_pos hb hb1)

/-- For $\alpha \in (1, 2)$ and $\sigma > 0$, `ProbabilityTheory.alphaStableLevyMeasure α σ`
satisfies `IsNontrivialPosJumpMeasure`. -/
theorem isNontrivialPosJumpMeasure_alphaStableLevyMeasure {α σ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hσ : 0 < σ) :
    IsNontrivialPosJumpMeasure (ProbabilityTheory.alphaStableLevyMeasure α σ) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hsp := ProbabilityTheory.isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure hα0 hα2 hσ
  have hfin : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min (v ^ 2) v)
      ∂ProbabilityTheory.alphaStableLevyMeasure α σ < ∞ := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext v; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun hv ↦ if h1 : v ≤ 1 then Or.inl ⟨hv, h1⟩ else Or.inr (not_le.mp h1),
        fun h ↦ h.elim And.left (zero_lt_one.trans)⟩
    rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · refine ((setLIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
        rw [min_eq_left (by nlinarith [hv.1, hv.2]),
          show v ^ 2 = min (‖v‖ ^ 2) 1 by
            rw [Real.norm_eq_abs, sq_abs, min_eq_left (by nlinarith [hv.1, hv.2])]]).trans_le
        (setLIntegral_le_lintegral _ _)).trans_lt hsp.1.2
    · rw [ProbabilityTheory.alphaStableLevyMeasure_def,
        setLIntegral_withDensity_eq_setLIntegral_mul _
          (ProbabilityTheory.measurable_alphaStableLevyDensity α σ).ennreal_ofReal
          (by fun_prop) measurableSet_Ioi]
      have hint : IntegrableOn (fun v : ℝ ↦ σ * v ^ (-α)) (Ioi 1) volume :=
        ((integrableOn_Ioi_rpow_iff one_pos).mpr (by linarith)).const_mul σ
      refine (setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_).trans_lt hint.2
      simp only [Pi.mul_apply]
      have hv0 : 0 < v := zero_lt_one.trans hv
      rw [ProbabilityTheory.alphaStableLevyDensity_of_pos hα0 hα2 hσ hv0,
        min_eq_right (by nlinarith [hv.le]),
        ← ENNReal.ofReal_mul (div_nonneg hσ.le (Real.rpow_nonneg hv0.le _)),
        Real.eNorm_eq_ofReal (mul_nonneg hσ.le (Real.rpow_nonneg hv0.le _))]
      congr 1
      rw [div_eq_mul_inv, ← Real.rpow_neg hv0.le, mul_assoc, ← Real.rpow_add_one hv0.ne']
      ring_nf
  refine ⟨hsp.2, ?_, hfin⟩
  rw [ProbabilityTheory.alphaStableLevyMeasure_def,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (ProbabilityTheory.measurable_alphaStableLevyDensity α σ).ennreal_ofReal
      (by fun_prop) measurableSet_Ioi]
  have hlow : ENNReal.ofReal (σ / 2 ^ (α + 1)) * volume (Ioc (1 : ℝ) 2) ≤
      ∫⁻ v in Ioi (0 : ℝ),
        ((fun x ↦ ENNReal.ofReal (ProbabilityTheory.alphaStableLevyDensity α σ x)) *
          fun v ↦ ENNReal.ofReal (min (v ^ 2) v)) v := by
    calc ENNReal.ofReal (σ / 2 ^ (α + 1)) * volume (Ioc (1 : ℝ) 2)
        = ∫⁻ _ in Ioc (1 : ℝ) 2, ENNReal.ofReal (σ / 2 ^ (α + 1)) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ v in Ioc (1 : ℝ) 2,
          ((fun x ↦ ENNReal.ofReal (ProbabilityTheory.alphaStableLevyDensity α σ x)) *
            fun v ↦ ENNReal.ofReal (min (v ^ 2) v)) v := by
          refine setLIntegral_mono_ae (by fun_prop) ?_
          filter_upwards with v hv
          simp only [Pi.mul_apply]
          have hv0 : 0 < v := zero_lt_one.trans hv.1
          rw [ProbabilityTheory.alphaStableLevyDensity_of_pos hα0 hα2 hσ hv0,
            min_eq_right (by nlinarith [hv.1.le]),
            ← ENNReal.ofReal_mul (div_nonneg hσ.le (Real.rpow_nonneg hv0.le _))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : v ^ (α + 1) ≤ 2 ^ (α + 1) := Real.rpow_le_rpow hv0.le hv.2 (by linarith)
          calc σ / 2 ^ (α + 1) ≤ σ / v ^ (α + 1) :=
                div_le_div_of_nonneg_left hσ.le (Real.rpow_pos_of_pos hv0 _) hpow
            _ ≤ σ / v ^ (α + 1) * v := le_mul_of_one_le_right
                (div_nonneg hσ.le (Real.rpow_nonneg hv0.le _)) hv.1.le
      _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one))
  refine lt_of_lt_of_le ?_ hlow
  rw [Real.volume_Ioc]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (div_pos hσ (Real.rpow_pos_of_pos two_pos _))).ne'
    (ENNReal.ofReal_pos.mpr (by norm_num)).ne'

/-- Closed-form evaluation
$\int_{(0, \infty)} (e^{-b v} - 1 + b v)\,\sigma v^{-(\alpha + 1)}\,\mathrm{d}v =
\sigma c_\alpha b^\alpha$ for $\alpha \in (1, 2)$, $\sigma > 0$, and $b \ge 0$. -/
theorem jumpLaplaceExponent_alphaStableLevyMeasure {α σ b : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hσ : 0 < σ) (hb : 0 ≤ b) :
    jumpLaplaceExponent (ProbabilityTheory.alphaStableLevyMeasure α σ) b =
      σ * canonicalStableConst α * b ^ α := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  let ρ := ProbabilityTheory.alphaStableLevyMeasure α σ
  have hρ_nt : IsNontrivialPosJumpMeasure ρ :=
    isNontrivialPosJumpMeasure_alphaStableLevyMeasure hα1 hα2 hσ
  have hρ : IsPosMartingaleJumpMeasure ρ := hρ_nt.isPosMartingaleJumpMeasure
  have hd2_eval : ∀ u > 0, ∫ v in Ioi (0 : ℝ), v ^ 2 * Real.exp (-u * v) ∂ρ =
      σ * Real.Gamma (2 - α) * u ^ (α - 2) := fun u hu ↦ by
    rw [show ρ = ProbabilityTheory.alphaStableLevyMeasure α σ from rfl,
      ProbabilityTheory.alphaStableLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
      integral_withDensity_eq_integral_toReal_smul
        (ProbabilityTheory.measurable_alphaStableLevyDensity α σ).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : EqOn
        (fun v : ℝ ↦ (ENNReal.ofReal (ProbabilityTheory.alphaStableLevyDensity α σ v)).toReal •
          (v ^ 2 * Real.exp (-u * v)))
        (fun v : ℝ ↦ σ * (v ^ ((2 - α) - 1) * Real.exp (-(u * v)))) (Ioi 0) := fun v hv ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (ProbabilityTheory.alphaStableLevyDensity_nonneg α σ v),
        ProbabilityTheory.alphaStableLevyDensity_of_pos hα0 hα2 hσ hv, smul_eq_mul,
        div_eq_mul_inv, ← Real.rpow_neg hv.le, neg_mul]
      have hpow : v ^ (-(α + 1)) * v ^ 2 = v ^ ((2 - α) - 1) := by
        rw [← Real.rpow_natCast v 2, ← Real.rpow_add hv]; congr 1; push_cast; ring
      calc σ * v ^ (-(α + 1)) * (v ^ 2 * Real.exp (-(u * v)))
          = σ * ((v ^ (-(α + 1)) * v ^ 2) * Real.exp (-(u * v))) := by ring
        _ = σ * (v ^ ((2 - α) - 1) * Real.exp (-(u * v))) := by rw [hpow]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 2 - α) hu,
      one_div, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, show -(2 - α) = α - 2 by ring]
    ring
  let g' : ℝ → ℝ := fun u ↦ σ * (Real.Gamma (2 - α) / (α - 1)) * u ^ (α - 1)
  let D : ℝ → ℝ := fun u ↦ (∫ v in Ioi (0 : ℝ), (1 - Real.exp (-u * v)) * v ∂ρ) - g' u
  have hD_deriv : ∀ u > 0, HasDerivAt D 0 u := fun u hu ↦ by
    have hg'_d : HasDerivAt g' (σ * Real.Gamma (2 - α) * u ^ (α - 2)) u := by
      have hp := (Real.hasDerivAt_rpow_const (x := u) (p := α - 1) (Or.inl hu.ne')).const_mul
        (σ * (Real.Gamma (2 - α) / (α - 1)))
      refine hp.congr_deriv ?_
      have hne : α - 1 ≠ 0 := by linarith
      rw [show α - 1 - 1 = α - 2 by ring]; field_simp [hne]
    have hd := (hasDerivAt_jumpLaplaceDeriv hρ hu).sub hg'_d
    rwa [hd2_eval u hu, sub_self] at hd
  have hD_const : ∀ u > 0, D u = D 1 :=
    eq_const_on_Ioi_of_deriv_zero (fun u hu ↦ (hD_deriv u hu).differentiableAt)
      (fun u hu ↦ (hD_deriv u hu).deriv)
  let g : ℝ → ℝ := fun u ↦ σ * canonicalStableConst α * u ^ α
  let H : ℝ → ℝ := fun u ↦ jumpLaplaceExponent ρ u - g u - D 1 * u
  have hH_cont : ContinuousOn H (Ici 0) :=
    (((continuousOn_jumpLaplaceExponent hρ).sub
      ((Continuous.rpow_const continuous_id fun _ ↦ Or.inr hα0.le).const_mul _).continuousOn).sub
      (Continuous.continuousOn (by fun_prop)))
  have hH0 : H 0 = 0 := by simp [H, g, Real.zero_rpow hα0.ne']
  have hH_deriv : ∀ u > 0, HasDerivAt H 0 u := fun u hu ↦ by
    have hg_d : HasDerivAt g (g' u) u := by
      refine ((Real.hasDerivAt_rpow_const (x := u) (p := α) (Or.inl hu.ne')).const_mul
        (σ * canonicalStableConst α)).congr_deriv ?_
      dsimp only [g']
      rw [canonicalStableConst_of_ne_two hα2.ne]
      have h2 : α - 1 ≠ 0 := by linarith
      field_simp [hα0.ne', h2]
    have hd := ((hasDerivAt_jumpLaplaceExponent hρ hu).sub hg_d).sub
      (by simpa using (hasDerivAt_id' u).const_mul (D 1))
    refine hd.congr_deriv ?_
    have hc := hD_const u hu
    dsimp only [D] at hc; linarith
  have hH_eq := eq_zero_on_Ici_of_hasDerivAt_zero hH_cont hH0 hH_deriv
  have hD1_zero : D 1 = 0 := by
    have hlim_g : Tendsto (fun u : ℝ ↦ g u / u) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ u ^ (α - 1)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (α - 1))) :=
        ((Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by linarith : 0 ≤ α - 1)).tendsto
          0).mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow (by linarith : α - 1 ≠ 0)] at h0
      have hg0 : Tendsto (fun u : ℝ ↦ σ * canonicalStableConst α * u ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
        simpa using h0.const_mul (σ * canonicalStableConst α)
      refine hg0.congr' (eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) ↦ ?_)
      dsimp only [g]; rw [mul_div_assoc, ← Real.rpow_sub_one hu.ne']
    have hlim_D : Tendsto (fun u : ℝ ↦ jumpLaplaceExponent ρ u / u - g u / u) (𝓝[>] 0) (𝓝 (D 1)) :=
      tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) ↦ by
        dsimp only
        have hu0 := hH_eq u hu.le
        dsimp only [H] at hu0
        rw [← sub_div, show jumpLaplaceExponent ρ u - g u = D 1 * u by linarith,
          mul_div_cancel_right₀ _ hu.ne'])
    exact tendsto_nhds_unique hlim_D
      (by simpa using (tendsto_jumpLaplaceExponent_div_nhdsGT_zero hρ_nt).sub hlim_g)
  have hres := hH_eq b hb
  dsimp only [H] at hres
  rw [hD1_zero, zero_mul, sub_zero] at hres
  exact sub_eq_zero.mp hres

/-- Uniqueness of positive martingale jump measures from their compensated Laplace exponents:
if `IsPosMartingaleJumpMeasure ρ₁`, `IsPosMartingaleJumpMeasure ρ₂`, and
$J_{\rho_1}(b) = J_{\rho_2}(b)$ for all $b > 0$, then $\rho_1 = \rho_2$. -/
theorem eq_of_jumpLaplaceExponent_eq {ρ₁ ρ₂ : Measure ℝ}
    (h₁ : IsPosMartingaleJumpMeasure ρ₁) (h₂ : IsPosMartingaleJumpMeasure ρ₂)
    (heq : ∀ b > 0, jumpLaplaceExponent ρ₁ b = jumpLaplaceExponent ρ₂ b) : ρ₁ = ρ₂ := by
  have hd1 : ∀ b > 0, ∫ v in Ioi (0 : ℝ), (1 - Real.exp (-b * v)) * v ∂ρ₁ =
      ∫ v in Ioi (0 : ℝ), (1 - Real.exp (-b * v)) * v ∂ρ₂ := fun b hb ↦
    ((hasDerivAt_jumpLaplaceExponent h₁ hb).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hb) fun u hu ↦ (heq u hu).symm)).unique
      (hasDerivAt_jumpLaplaceExponent h₂ hb)
  have hd2 : ∀ b > 0, ∫ v in Ioi (0 : ℝ), v ^ 2 * Real.exp (-b * v) ∂ρ₁ =
      ∫ v in Ioi (0 : ℝ), v ^ 2 * Real.exp (-b * v) ∂ρ₂ := fun b hb ↦
    ((hasDerivAt_jumpLaplaceDeriv h₁ hb).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hb) fun u hu ↦ (hd1 u hu).symm)).unique
      (hasDerivAt_jumpLaplaceDeriv h₂ hb)
  let w : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (v ^ 2 * Real.exp (-v))
  have hw_meas : Measurable w := by fun_prop
  let ν₁ : Measure ℝ := (ρ₁.restrict (Ioi 0)).withDensity w
  let ν₂ : Measure ℝ := (ρ₂.restrict (Ioi 0)).withDensity w
  have hfin : ∀ {ρ : Measure ℝ}, IsPosMartingaleJumpMeasure ρ →
      IsFiniteMeasure ((ρ.restrict (Ioi 0)).withDensity w) := fun {ρ} hρ ↦ by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint := integrableOn_sq_exp_neg_mul_posJump hρ one_pos
    refine (setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_).trans_lt hint.2
    simp only [w, neg_one_mul]
    exact (Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg v) (Real.exp_nonneg _))).symm
  let _ : IsFiniteMeasure ν₁ := hfin h₁
  let _ : IsFiniteMeasure ν₂ := hfin h₂
  let toNN : ℝ → ℝ≥0 := Real.toNNReal
  have htoNN_meas : Measurable toNN := continuous_real_toNNReal.measurable
  have hlap : ∀ {ρ : Measure ℝ} (hρ : IsPosMartingaleJumpMeasure ρ) (n : ℕ),
      ∫ x : ℝ≥0, Real.exp (-(n : ℝ) * (x : ℝ)) ∂((ρ.restrict (Ioi 0)).withDensity w).map toNN =
        ∫ v in Ioi (0 : ℝ), v ^ 2 * Real.exp (-((n : ℝ) + 1) * v) ∂ρ := fun {ρ} hρ n ↦ by
    have _ : IsFiniteMeasure ((ρ.restrict (Ioi 0)).withDensity w) := hfin hρ
    rw [integral_map htoNN_meas.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    dsimp only [w, toNN]
    rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg v) (Real.exp_nonneg _)),
      Real.coe_toNNReal v hv.le, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hμ_eq : ν₁.map toNN = ν₂.map toNN :=
    TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun n ↦ by
      rw [hlap h₁ n, hlap h₂ n]; exact hd2 ((n : ℝ) + 1) (by positivity)
  have hν_eq : ν₁ = ν₂ := by
    have hinj : ∀ {ν : Measure ℝ}, ν (Iic 0) = 0 → (ν.map toNN).map NNReal.toReal = ν :=
      fun {ν} hν0 ↦ by
        rw [Measure.map_map NNReal.continuous_coe.measurable htoNN_meas]
        have hae : (NNReal.toReal ∘ toNN) =ᵐ[ν] id := by
          rw [EventuallyEq, ae_iff]
          refine measure_mono_null (fun x hx ↦ ?_) hν0
          by_contra hpos
          exact hx (Real.coe_toNNReal x (not_le.mp hpos).le)
        rw [Measure.map_congr hae, Measure.map_id]
    have h0 : ∀ (ρ : Measure ℝ), ((ρ.restrict (Ioi 0)).withDensity w) (Iic 0) = 0 := fun ρ ↦ by
      rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        show Iic (0 : ℝ) ∩ Ioi 0 = ∅ by ext x; simp]
      simp
    have h1' : (ν₁.map toNN).map NNReal.toReal = ν₁ := hinj (h0 ρ₁)
    have h2' : (ν₂.map toNN).map NNReal.toReal = ν₂ := hinj (h0 ρ₂)
    rw [← h1', ← h2', hμ_eq]
  ext A hA
  let winv : ℝ → ℝ≥0∞ := (A ∩ Ioi 0).indicator fun v ↦ ENNReal.ofReal ((v ^ 2)⁻¹ * Real.exp v)
  have hwinv_meas : Measurable winv :=
    Measurable.indicator (by fun_prop) (hA.inter measurableSet_Ioi)
  have hrec : ∀ {ρ : Measure ℝ}, ρ (Iic 0) = 0 →
      ∫⁻ v, winv v ∂((ρ.restrict (Ioi 0)).withDensity w) = ρ A := fun {ρ} hρ0 ↦ by
    rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas hwinv_meas]
    have hmul : EqOn (w * winv) (A.indicator fun _ ↦ 1) (Ioi 0) := fun v hv ↦ by
      simp only [Pi.mul_apply, w, winv]
      by_cases hvA : v ∈ A
      · have hv_inter : v ∈ A ∩ Ioi 0 := mem_inter hvA hv
        rw [indicator_of_mem hv_inter, indicator_of_mem hvA,
          ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg v) (Real.exp_nonneg _))]
        have hexp : Real.exp (-v) * Real.exp v = 1 := by rw [← Real.exp_add]; simp
        have hprod : v ^ 2 * Real.exp (-v) * ((v ^ 2)⁻¹ * Real.exp v) = 1 := by
          calc v ^ 2 * Real.exp (-v) * ((v ^ 2)⁻¹ * Real.exp v)
              = (v ^ 2 * (v ^ 2)⁻¹) * (Real.exp (-v) * Real.exp v) := by ring
            _ = 1 := by rw [mul_inv_cancel₀ (sq_pos_of_pos hv).ne', hexp, one_mul]
        rw [hprod, ENNReal.ofReal_one]
      · have hv_ninter : v ∉ A ∩ Ioi 0 := fun h ↦ hvA (mem_inter_iff _ _ _ |>.mp h).1
        rw [indicator_of_notMem hv_ninter, indicator_of_notMem hvA, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hmul, lintegral_indicator hA,
      Measure.restrict_restrict hA, lintegral_const, one_mul,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    have hunion : A = (A ∩ Iic 0) ∪ (A ∩ Ioi 0) := by
      ext x; simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ioi]
      exact ⟨fun hx ↦ (le_or_gt x 0).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    conv_rhs => rw [hunion]
    rw [measure_union (Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_left.mpr fun _ hle hgt ↦ not_lt_of_ge hle hgt))
      (hA.inter measurableSet_Ioi),
      measure_mono_null inter_subset_right hρ0, zero_add]
  have hr1 : ∫⁻ v, winv v ∂ν₁ = ρ₁ A := hrec h₁.1
  have hr2 : ∫⁻ v, winv v ∂ν₂ = ρ₂ A := hrec h₂.1
  rw [← hr1, ← hr2, hν_eq]

end Papers.arxiv_2402_07503
