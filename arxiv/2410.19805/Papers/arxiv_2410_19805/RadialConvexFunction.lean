/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang Liu, "The Distance Between the
   Perturbation of a Convex Function and its $\Gamma$-regularization", arXiv:2410.19805 (v1),
   https://arxiv.org/abs/2410.19805v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Smooth Strictly Convex Function via Twice-Integrated Flat Weights

Formalizes the construction of the smooth, even, strictly convex 1D function $v$ with
$v'' = \psi$, $v(0) = v'(0) = 0$, $v(x) = o(x \tilde{\phi}^{-1}(x))$ as $x \searrow 0$, and the
induced radial smooth strictly convex function $u(x) = v(\|x\|)$ on a real inner product space
(in particular $\R^2$) in Section 2 of Zichang Liu, *The Distance Between the Perturbation of a
Convex Function and its $\Gamma$-regularization* (`arXiv:2410.19805v1`).

## Main declarations

* `Papers.arxiv_2410_19805.antiderivOnce`, `Papers.arxiv_2410_19805.doubleAntideriv`:
  first and second antiderivatives $v(x) = \int_0^x \int_0^s \psi(r)\,dr\,ds$.
* `Papers.arxiv_2410_19805.contDiff_doubleAntideriv`,
  `Papers.arxiv_2410_19805.doubleAntideriv_neg`,
  `Papers.arxiv_2410_19805.strictConvexOn_doubleAntideriv`,
  `Papers.arxiv_2410_19805.doubleAntideriv_le_of_le_three_mul`: $C^\infty$, evenness, strict
  convexity, and asymptotic bound for $v$.
* `Papers.arxiv_2410_19805.contDiff_comp_norm_of_flat`: for any $C^\infty$ flat-at-$0$ function
  $f : \R \to \R$, $x \mapsto f(\|x\|)$ is $C^\infty$ everywhere on any inner product space.
* `Papers.arxiv_2410_19805.strictConvexOn_comp_norm`: if $v : \R \to \R$ is strictly convex on
  $\R$ and strictly increasing on $[0, \infty)$, then $x \mapsto v(\|x\|)$ is strictly convex on
  any inner product space.

## Source correspondence

* `main.tex` (lines 210–215, Section 2): `antiderivOnce`,
  `doubleAntideriv`, `contDiff_doubleAntideriv`, `doubleAntideriv_neg`,
  `strictConvexOn_doubleAntideriv`, `doubleAntideriv_le_of_le_three_mul`.
* `main.tex` (line 226, Section 2):
  `contDiff_comp_norm_of_flat`, `strictConvexOn_comp_norm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_19805

open Set Filter MeasureTheory
open scoped Topology

section Antiderivative

/-- First antiderivative $v'(s) = \int_0^s \psi(r)\,dr$ of $\psi : \R \to \R$. -/
noncomputable def antiderivOnce (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, ψ r

/-- Definitional expansion of `antiderivOnce`. -/
theorem antiderivOnce_def (ψ : ℝ → ℝ) (s : ℝ) :
    antiderivOnce ψ s = ∫ r in (0 : ℝ)..s, ψ r := rfl

/-- Second antiderivative $v(x) = \int_0^x v'(s)\,ds$ satisfying $v'' = \psi$ and
$v(0) = v'(0) = 0$. -/
noncomputable def doubleAntideriv (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, antiderivOnce ψ s

/-- Definitional expansion of `doubleAntideriv`. -/
theorem doubleAntideriv_def (ψ : ℝ → ℝ) (x : ℝ) :
    doubleAntideriv ψ x = ∫ s in (0 : ℝ)..x, antiderivOnce ψ s := rfl

/-- Value of `antiderivOnce ψ` at `0`. -/
@[simp]
theorem antiderivOnce_zero (ψ : ℝ → ℝ) : antiderivOnce ψ 0 = 0 :=
  intervalIntegral.integral_same

/-- Value of `doubleAntideriv ψ` at `0`. -/
@[simp]
theorem doubleAntideriv_zero (ψ : ℝ → ℝ) : doubleAntideriv ψ 0 = 0 :=
  intervalIntegral.integral_same

/-- Derivative of `antiderivOnce ψ` equals `ψ` everywhere when `ψ` is continuous. -/
theorem hasDerivAt_antiderivOnce {ψ : ℝ → ℝ} (hψ : Continuous ψ) (s : ℝ) :
    HasDerivAt (antiderivOnce ψ) (ψ s) s :=
  intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable 0 s)
    (hψ.stronglyMeasurableAtFilter volume (𝓝 s)) hψ.continuousAt

/-- `deriv (antiderivOnce ψ) = ψ` when `ψ` is continuous. -/
theorem deriv_antiderivOnce {ψ : ℝ → ℝ} (hψ : Continuous ψ) : deriv (antiderivOnce ψ) = ψ :=
  funext fun s ↦ (hasDerivAt_antiderivOnce hψ s).deriv

/-- Continuity of `antiderivOnce ψ` when `ψ` is continuous. -/
theorem continuous_antiderivOnce {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (antiderivOnce ψ) :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_antiderivOnce hψ s).continuousAt

/-- Derivative of `doubleAntideriv ψ` equals `antiderivOnce ψ` when `ψ` is continuous. -/
theorem hasDerivAt_doubleAntideriv {ψ : ℝ → ℝ} (hψ : Continuous ψ) (x : ℝ) :
    HasDerivAt (doubleAntideriv ψ) (antiderivOnce ψ x) x :=
  have hcont := continuous_antiderivOnce hψ
  intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt

/-- `deriv (doubleAntideriv ψ) = antiderivOnce ψ` when `ψ` is continuous. -/
theorem deriv_doubleAntideriv {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    deriv (doubleAntideriv ψ) = antiderivOnce ψ :=
  funext fun x ↦ (hasDerivAt_doubleAntideriv hψ x).deriv

/-- `doubleAntideriv ψ` is $C^\infty$ whenever `ψ` is $C^\infty$. -/
theorem contDiff_doubleAntideriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (doubleAntideriv ψ) := by
  have hψcont : Continuous ψ := hψ.continuous
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (antiderivOnce ψ) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_antiderivOnce hψcont s).differentiableAt, ?_⟩
    simpa [deriv_antiderivOnce hψcont] using hψ
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_doubleAntideriv hψcont x).differentiableAt, ?_⟩
  simpa [deriv_doubleAntideriv hψcont] using h1

/-- If every derivative of `ψ` vanishes at `0`, then every derivative of `doubleAntideriv ψ`
vanishes at `0`. -/
theorem iteratedDeriv_doubleAntideriv_zero {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hflat : ∀ k : ℕ, iteratedDeriv k ψ 0 = 0) (k : ℕ) :
    iteratedDeriv k (doubleAntideriv ψ) 0 = 0 := by
  cases k with
  | zero => simp [iteratedDeriv_zero]
  | succ k =>
    cases k with
    | zero =>
      simp [iteratedDeriv_one, deriv_doubleAntideriv hψ]
    | succ k =>
      rw [iteratedDeriv_succ', deriv_doubleAntideriv hψ, iteratedDeriv_succ',
        deriv_antiderivOnce hψ]
      exact hflat k

/-- Oddness of `antiderivOnce ψ` when `ψ` is even. -/
theorem antiderivOnce_neg {ψ : ℝ → ℝ} (heven : ∀ r, ψ (-r) = ψ r) (s : ℝ) :
    antiderivOnce ψ (-s) = -antiderivOnce ψ s := by
  dsimp only [antiderivOnce]
  have h := (intervalIntegral.integral_comp_neg (f := ψ) (a := s) (b := 0)).symm
  simp only [neg_zero, heven] at h
  rw [h, intervalIntegral.integral_symm 0 s]

/-- Evenness of `doubleAntideriv ψ` when `ψ` is even. -/
theorem doubleAntideriv_neg {ψ : ℝ → ℝ} (heven : ∀ r, ψ (-r) = ψ r)
    (x : ℝ) : doubleAntideriv ψ (-x) = doubleAntideriv ψ x := by
  dsimp only [doubleAntideriv]
  have h := (intervalIntegral.integral_comp_neg (f := antiderivOnce ψ) (a := x) (b := 0)).symm
  simp only [neg_zero, antiderivOnce_neg heven] at h
  rw [h, intervalIntegral.integral_symm 0 x, intervalIntegral.integral_neg, neg_neg]

/-- `antiderivOnce ψ` is strictly increasing on `ℝ` whenever `ψ` is continuous, nonnegative, and
strictly positive away from `0`. -/
theorem strictMono_antiderivOnce {ψ : ℝ → ℝ} (hψcont : Continuous ψ) (hψnn : ∀ r, 0 ≤ ψ r)
    (hψpos : ∀ r, r ≠ 0 → 0 < ψ r) : StrictMono (antiderivOnce ψ) := by
  intro a b hab
  rw [← sub_pos]
  have hsub : antiderivOnce ψ b - antiderivOnce ψ a = ∫ r in a..b, ψ r := by
    dsimp only [antiderivOnce]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hψcont.intervalIntegrable (μ := volume) 0 a)
      (hψcont.intervalIntegrable (μ := volume) a b)
    linarith
  rw [hsub]
  refine intervalIntegral.integral_pos hab hψcont.continuousOn (fun r _ ↦ hψnn r) ?_
  by_cases hmid : (a + b) / 2 = 0
  · refine ⟨(a + 3 * b) / 4, ⟨by linarith, by linarith⟩, hψpos _ (by linarith)⟩
  · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hψpos _ hmid⟩

/-- `doubleAntideriv ψ` is strictly convex on `ℝ` whenever `ψ` is continuous, nonnegative, and
strictly positive away from `0`. -/
theorem strictConvexOn_doubleAntideriv {ψ : ℝ → ℝ} (hψcont : Continuous ψ) (hψnn : ∀ r, 0 ≤ ψ r)
    (hψpos : ∀ r, r ≠ 0 → 0 < ψ r) : StrictConvexOn ℝ Set.univ (doubleAntideriv ψ) := by
  have hvcont : Continuous (doubleAntideriv ψ) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_doubleAntideriv hψcont x).continuousAt
  have hmono : StrictMono (deriv (doubleAntideriv ψ)) := by
    rw [deriv_doubleAntideriv hψcont]
    exact strictMono_antiderivOnce hψcont hψnn hψpos
  exact hmono.strictConvexOn_univ_of_deriv hvcont

/-- `doubleAntideriv ψ` is strictly increasing on `[0, ∞)` whenever `ψ` is continuous,
nonnegative, and strictly positive away from `0`. -/
theorem strictMonoOn_doubleAntideriv_nonneg {ψ : ℝ → ℝ} (hψcont : Continuous ψ)
    (hψnn : ∀ r, 0 ≤ ψ r) (hψpos : ∀ r, r ≠ 0 → 0 < ψ r) :
    StrictMonoOn (doubleAntideriv ψ) (Ici 0) := by
  have hsmon : StrictMono (antiderivOnce ψ) := strictMono_antiderivOnce hψcont hψnn hψpos
  have hcont : Continuous (antiderivOnce ψ) := continuous_antiderivOnce hψcont
  intro a ha b _ hab
  rw [← sub_pos]
  have hsub : doubleAntideriv ψ b - doubleAntideriv ψ a = ∫ s in a..b, antiderivOnce ψ s := by
    dsimp only [doubleAntideriv]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 a)
      (hcont.intervalIntegrable (μ := volume) a b)
    linarith
  rw [hsub]
  refine intervalIntegral.integral_pos hab hcont.continuousOn (fun s hs ↦ ?_) ?_
  · rw [← antiderivOnce_zero ψ]
    exact hsmon.monotone (le_trans ha hs.1.le)
  · refine ⟨b, ⟨hab.le, le_rfl⟩, ?_⟩
    rw [← antiderivOnce_zero ψ]
    exact hsmon (lt_of_le_of_lt ha hab)

/-- Quantitative asymptotic upper bound $v(x) \le 3 x^3 g(x)$ on $x \in (0, 1]$ whenever
$\psi(r) \le 3 r g(r)$ on $(0, 1]$ for a nonnegative monotone function $g$ on $[0, \infty)$. -/
theorem doubleAntideriv_le_of_le_three_mul {ψ g : ℝ → ℝ} (hψcont : Continuous ψ)
    (hψ0 : ψ 0 = 0) (hψbound : ∀ r ∈ Ioc (0 : ℝ) 1, ψ r ≤ 3 * (r * g r))
    (hg_nn : ∀ r ≥ 0, 0 ≤ g r) (hg_mono : MonotoneOn g (Ici 0)) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    doubleAntideriv ψ x ≤ 3 * (x ^ 3 * g x) := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) x, antiderivOnce ψ s ≤ 3 * (x ^ 2 * g x) := by
    intro s hs
    have hconst : ∫ _ in (0 : ℝ)..s, (3 * (x * g x)) = 3 * (x * g x) * s := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    have hint : antiderivOnce ψ s ≤ 3 * (x * g x) * s := by
      dsimp only [antiderivOnce]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hs.1 (hψcont.intervalIntegrable 0 s)
        intervalIntegrable_const fun r hr ↦ ?_
      rcases eq_or_lt_of_le hr.1 with rfl | hrpos
      · rw [hψ0]
        exact mul_nonneg (by norm_num) (mul_nonneg hx.1.le (hg_nn x hx.1.le))
      · have hr1 : r ∈ Ioc (0 : ℝ) 1 := ⟨hrpos, hr.2.trans (hs.2.trans hx.2)⟩
        have hrx : r ≤ x := hr.2.trans hs.2
        refine (hψbound r hr1).trans ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hrx (hg_mono hrpos.le hx.1.le hrx) (hg_nn r hrpos.le) hx.1.le)
          (by norm_num)
    refine hint.trans ?_
    have hcoeff : 0 ≤ 3 * (x * g x) :=
      mul_nonneg (by norm_num) (mul_nonneg hx.1.le (hg_nn x hx.1.le))
    nlinarith [hs.2]
  have hconst2 : ∫ _ in (0 : ℝ)..x, (3 * (x ^ 2 * g x)) = 3 * (x ^ 3 * g x) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  dsimp only [doubleAntideriv]
  rw [← hconst2]
  exact intervalIntegral.integral_mono_on hx.1.le
    ((continuous_antiderivOnce hψcont).intervalIntegrable 0 x)
    intervalIntegrable_const h1

end Antiderivative

section RadialSmoothnessAndConvexity

/-- Auxiliary radial lift $T_{m, f}(s) = (\sqrt{s})^{-m} f(\sqrt{s})$ for $s > 0$ and $0$ for
$s \le 0$. -/
private noncomputable def radialSqrtLift (m : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 < s then (√s)⁻¹ ^ m * f (√s) else 0

private lemma norm_le_mul_pow_of_flat (m : ℕ) :
    ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → (∀ k : ℕ, iteratedDeriv k f 0 = 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc (-1 : ℝ) 1, ‖f r‖ ≤ C * |r| ^ m := by
  induction m with
  | zero =>
    intro f hf _
    obtain ⟨r₀, -, hr₀⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, by norm_num⟩ : (Icc (-1 : ℝ) 1).Nonempty) hf.continuous.norm.continuousOn
    refine ⟨‖f r₀‖, norm_nonneg _, fun r hr ↦ ?_⟩
    simpa using hr₀ hr
  | succ m ihm =>
    intro f hf hflat
    have hf' : ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
      (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) f)).2.2
    have hflat' : ∀ k : ℕ, iteratedDeriv k (deriv f) 0 = 0 := fun k ↦ by
      simpa [iteratedDeriv_succ'] using hflat (k + 1)
    obtain ⟨C, hC0, hC⟩ := ihm hf' hflat'
    refine ⟨C, hC0, fun r hr ↦ ?_⟩
    have hf0 : f 0 = 0 := by simpa [iteratedDeriv_zero] using hflat 0
    have hdiff : ∀ x ∈ Icc (-|r|) |r|, DifferentiableAt ℝ f x := fun x _ ↦
      hf.differentiable (by simp) x
    have hbound : ∀ x ∈ Icc (-|r|) |r|, ‖deriv f x‖ ≤ C * |r| ^ m := fun x hx ↦ by
      have hx_abs : |x| ≤ |r| := abs_le.mpr hx
      have hr_abs : |r| ≤ 1 := abs_le.mpr hr
      have hx1 : x ∈ Icc (-1 : ℝ) 1 := abs_le.mp (hx_abs.trans hr_abs)
      refine (hC x hx1).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_abs m) hC0
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc (-|r|) |r|)
      ⟨by linarith [abs_nonneg r], abs_nonneg r⟩ (abs_le.mp le_rfl)
    rw [hf0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hmvt

private lemma tendsto_radialSqrtLift_zero (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hflat : ∀ k : ℕ, iteratedDeriv k f 0 = 0) :
    Tendsto (radialSqrtLift m f) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := norm_le_mul_pow_of_flat (m + 1) hf hflat
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min 1 ((ε / (C + 1)) ^ 2)
  have hδ : 0 < δ := lt_min zero_lt_one (sq_pos_of_pos (div_pos hε (by linarith)))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  rw [Real.dist_eq, sub_zero]
  by_cases hspos : 0 < s
  · have hs1 : s ≤ 1 := (le_abs_self s).trans (hs.le.trans (min_le_left _ _))
    have hsqrt_le : √s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs1
    have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hspos
    have hmem : √s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hsqrt_le⟩
    have hbound := hC (√s) hmem
    rw [Real.norm_eq_abs, abs_of_pos hsqrt_pos] at hbound
    have hr_eq : (√s)⁻¹ ^ m * |f (√s)| ≤ C * √s := by
      calc
        (√s)⁻¹ ^ m * |f (√s)| ≤ (√s)⁻¹ ^ m * (C * (√s) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = C * (((√s)⁻¹ ^ m * (√s) ^ m) * √s) := by rw [pow_succ]; ring
        _ = C * √s := by rw [← mul_pow, inv_mul_cancel₀ hsqrt_pos.ne', one_pow, one_mul]
    have hlt_eps : C * √s < ε := by
      have hs2 : s < (ε / (C + 1)) ^ 2 := (le_abs_self s).trans_lt (hs.trans_le (min_le_right _ _))
      have hsqrt_lt : √s < ε / (C + 1) := by
        rw [← Real.sqrt_sq (div_pos hε (by linarith)).le]
        exact Real.sqrt_lt_sqrt hspos.le hs2
      have hmul : (C + 1) * √s < ε := (lt_div_iff₀' (by linarith)).mp hsqrt_lt
      nlinarith
    have habs : |radialSqrtLift m f s| = (√s)⁻¹ ^ m * |f (√s)| := by
      simp only [radialSqrtLift, hspos, ↓reduceIte, abs_mul, abs_pow,
        abs_of_pos (inv_pos.mpr hsqrt_pos)]
    exact habs ▸ hr_eq.trans_lt hlt_eps
  · simp [radialSqrtLift, hspos, hε]

private lemma hasDerivAt_radialSqrtLift (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hflat : ∀ k : ℕ, iteratedDeriv k f 0 = 0) (s : ℝ) :
    HasDerivAt (radialSqrtLift m f)
      (-(m / 2 : ℝ) * radialSqrtLift (m + 2) f s +
        (1 / 2 : ℝ) * radialSqrtLift (m + 1) (deriv f) s) s := by
  rcases lt_trichotomy s 0 with hsneg | rfl | hspos
  · have heq : radialSqrtLift m f =ᶠ[𝓝 s] 0 := by
      filter_upwards [gt_mem_nhds hsneg] with z hz
      simp [radialSqrtLift, not_lt.mpr hz.le]
    have hval : -(m / 2 : ℝ) * radialSqrtLift (m + 2) f s +
        (1 / 2 : ℝ) * radialSqrtLift (m + 1) (deriv f) s = 0 := by
      simp [radialSqrtLift, not_lt.mpr hsneg.le]
    rw [hval]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq
  · have hval : -(m / 2 : ℝ) * radialSqrtLift (m + 2) f 0 +
        (1 / 2 : ℝ) * radialSqrtLift (m + 1) (deriv f) 0 = 0 := by
      simp [radialSqrtLift]
    rw [hval, hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto (radialSqrtLift (m + 2) f) (𝓝[≠] 0) (𝓝 0) :=
      (tendsto_radialSqrtLift_zero (m + 2) hf hflat).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    rcases lt_or_gt_of_ne hz with hzneg | hzpos
    · simp [slope_def_field, radialSqrtLift, not_lt.mpr hzneg.le]
    · have hinv_sq : z⁻¹ = (√z)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt hzpos.le]
      simp only [slope_def_field, radialSqrtLift, hzpos, ↓reduceIte, not_lt.mpr le_rfl,
        sub_zero, pow_add]
      rw [div_eq_mul_inv, hinv_sq]
      ring
  · have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hspos
    have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * √s)) s := Real.hasDerivAt_sqrt hspos.ne'
    have hd_inv : HasDerivAt (fun z ↦ (√z)⁻¹)
        (-(1 / (2 * √s)) / (√s) ^ 2) s := hd_sqrt.inv hsqrt_pos.ne'
    have hd_pow : HasDerivAt (fun z ↦ (√z)⁻¹ ^ m)
        ((m : ℝ) * (√s)⁻¹ ^ (m - 1) * (-(1 / (2 * √s)) / (√s) ^ 2)) s :=
      hd_inv.pow m
    have hd_f : HasDerivAt (fun z ↦ f (√z)) (deriv f (√s) * (1 / (2 * √s))) s :=
      (hf.differentiable (by simp) (√s)).hasDerivAt.comp s hd_sqrt
    have hd_mul := hd_pow.mul hd_f
    have heq : radialSqrtLift m f =ᶠ[𝓝 s] fun z ↦ (√z)⁻¹ ^ m * f (√z) := by
      filter_upwards [lt_mem_nhds hspos] with z hz
      simp [radialSqrtLift, hz]
    refine (hd_mul.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [radialSqrtLift, hspos, ↓reduceIte]
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_div, neg_zero, zero_mul, zero_add, pow_zero, one_mul, pow_one]
      ring
    | succ m =>
      have hne : √s ≠ 0 := hsqrt_pos.ne'
      simp only [Nat.add_sub_cancel]
      rw [show (√s)⁻¹ ^ (m + 1) = (√s)⁻¹ ^ m * (√s)⁻¹ from pow_succ _ m,
        show (√s)⁻¹ ^ (m + 1 + 2) = (√s)⁻¹ ^ m * (√s)⁻¹ ^ 3 by ring,
        show (√s)⁻¹ ^ (m + 1 + 1) = (√s)⁻¹ ^ m * (√s)⁻¹ ^ 2 by ring]
      field_simp [hne]

private lemma contDiff_radialSqrtLift (k : ℕ) :
    ∀ (m : ℕ) (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → (∀ j : ℕ, iteratedDeriv j f 0 = 0) →
      ContDiff ℝ (k : WithTop ℕ∞) (radialSqrtLift m f) := by
  induction k with
  | zero =>
    intro m f hf hflat
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_radialSqrtLift m hf hflat s).continuousAt
  | succ k ih =>
    intro m f hf hflat
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    have hdiff : Differentiable ℝ (radialSqrtLift m f) := fun s ↦
      (hasDerivAt_radialSqrtLift m hf hflat s).differentiableAt
    have hderiv_eq : deriv (radialSqrtLift m f) = fun s ↦
        -(m / 2 : ℝ) * radialSqrtLift (m + 2) f s +
          (1 / 2 : ℝ) * radialSqrtLift (m + 1) (deriv f) s :=
      funext fun s ↦ (hasDerivAt_radialSqrtLift m hf hflat s).deriv
    refine ⟨hdiff, by simp, ?_⟩
    rw [hderiv_eq]
    have hf' : ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
      (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) f)).2.2
    have hflat' : ∀ j : ℕ, iteratedDeriv j (deriv f) 0 = 0 := fun j ↦ by
      simpa [iteratedDeriv_succ'] using hflat (j + 1)
    exact (contDiff_const.mul (ih (m + 2) f hf hflat)).add
      (contDiff_const.mul (ih (m + 1) (deriv f) hf' hflat'))

/-- If $f : \R \to \R$ is $C^\infty$ and all its derivatives vanish at $0$, then the radial
function $x \mapsto f(\|x\|)$ is $C^\infty$ on any real inner product space $E$. -/
theorem contDiff_comp_norm_of_flat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hflat : ∀ k : ℕ, iteratedDeriv k f 0 = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ f ‖x‖) := by
  have hf0 : f 0 = 0 := by simpa [iteratedDeriv_zero] using hflat 0
  have heq : (fun x : E ↦ f ‖x‖) = fun x : E ↦ radialSqrtLift 0 f (‖x‖ ^ 2) := by
    funext x
    by_cases hx : x = 0
    · simp [hx, hf0, radialSqrtLift]
    · have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      simp [radialSqrtLift, hsq, Real.sqrt_sq (norm_nonneg x)]
  rw [heq]
  have hlift : ContDiff ℝ (⊤ : ℕ∞) (radialSqrtLift 0 f) :=
    contDiff_all_iff_nat.2 (fun k ↦ contDiff_radialSqrtLift k 0 f hf hflat) (⊤ : ℕ∞)
  exact hlift.comp (contDiff_norm_sq ℝ)

/-- In a real inner product space, any convex combination with positive coefficients of two distinct
vectors of equal norm has strictly smaller norm. -/
private lemma norm_combo_lt_of_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {a b : ℝ} (hnorm : ‖x‖ = ‖y‖) (hne : x ≠ y) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) : ‖a • x + b • y‖ < ‖x‖ := by
  have hsq_id : ‖a • x + b • y‖ ^ 2 + a * b * ‖x - y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right,
      conj_trivial]
    have ha2 : a ^ 2 + a * b = a := by nlinarith
    have hb2 : b ^ 2 + a * b = b := by nlinarith
    calc
      (a * ‖x‖) ^ 2 + 2 * (a * (b * inner ℝ x y)) + (b * ‖y‖) ^ 2 +
          a * b * (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2)
          = (a ^ 2 + a * b) * ‖x‖ ^ 2 + (b ^ 2 + a * b) * ‖y‖ ^ 2 := by ring
      _ = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by rw [ha2, hb2]
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
  have hsq_lt : ‖a • x + b • y‖ ^ 2 < ‖x‖ ^ 2 := by
    have hxy_sq : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← hnorm, ← add_mul, hab, one_mul]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg x) hsq_lt

/-- If $v : \R \to \R$ is strictly convex on $\R$ and strictly increasing on $[0, \infty)$, then
$x \mapsto v(\|x\|)$ is strictly convex on any real inner product space $E$. -/
theorem strictConvexOn_comp_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℝ → ℝ} (hvconv : StrictConvexOn ℝ Set.univ v) (hvmono : StrictMonoOn v (Ici 0)) :
    StrictConvexOn ℝ Set.univ (fun x : E ↦ v ‖x‖) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne ‖x‖ ‖y‖ with hnorm | hnorm_ne
  · have hlt := norm_combo_lt_of_norm_eq hnorm hxy ha hb hab
    have hv_lt := hvmono (norm_nonneg _) (norm_nonneg _) hlt
    have hv_eq : v ‖x‖ = v ‖y‖ := by rw [hnorm]
    calc
      v ‖a • x + b • y‖ < v ‖x‖ := hv_lt
      _ = a * v ‖x‖ + b * v ‖y‖ := by rw [← hv_eq, ← add_mul, hab, one_mul]
  · have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    have hnonneg : 0 ≤ a * ‖x‖ + b * ‖y‖ :=
      add_nonneg (mul_nonneg ha.le (norm_nonneg x)) (mul_nonneg hb.le (norm_nonneg y))
    have hle1 : v ‖a • x + b • y‖ ≤ v (a * ‖x‖ + b * ‖y‖) :=
      hvmono.monotoneOn (norm_nonneg _) hnonneg htri
    have hlt2 : v (a * ‖x‖ + b * ‖y‖) < a * v ‖x‖ + b * v ‖y‖ := by
      simpa [smul_eq_mul] using hvconv.2 (mem_univ ‖x‖) (mem_univ ‖y‖) hnorm_ne ha hb hab
    exact hle1.trans_lt hlt2

end RadialSmoothnessAndConvexity

end Papers.arxiv_2410_19805
