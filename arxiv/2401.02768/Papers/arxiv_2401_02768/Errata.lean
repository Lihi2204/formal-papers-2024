module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thalia D. Jeffres, Leonardo Solanilla,
   "Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case", arXiv:2401.02768v1,
   https://arxiv.org/abs/2401.02768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02768.BernsteinEstimate
public import Papers.arxiv_2401_02768.InitialRegularization
public import Papers.arxiv_2401_02768.SmoothExistence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Source Paper Counterexamples and Errata (Errata 1–3)

Formalizes constructive counterexamples to three false claims in Jeffres & Solanilla
(`arXiv:2401.02768`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
1. `erratum_thm1_c2_bounded_unbounded_hessian`: `erratum1Init x = 2 + sin(x^2) / √(1 + x^2)`
   is `C^∞`, bounded in `[1, 3]` with `|f'| ≤ 3`, yet has unbounded `f''` and admits no
   `TauCeti.ParabolicC2HolderSpace α ℝ ℝ hT` solution with `u(x, 0) = erratum1Init x`.
2. `erratum_thm2_holder_counterexample`: Theorem Two (`main.tex` L70–74) omits `f'' ∈ H_α`
   regularity (`erratum2NonHolderInit` is `C^2`, bounded in `[1, 3]`, equal to `2` for
   `|x| ≥ 1/8`, yet fails `H_{2+α}` for every `0 < α`).
3. `erratum_sec5_bernstein_weight_fails`: for `erratum3Init` on `[-2, 2]`, the paper's constant
   weight `exp (-1 / (2 * M ^ 3)) * (1 + u_x ^ 2)` violates `\overline{P} w > 0` at `x = 0` for
   small `t ∈ (0, 1)`.

For Erratum 4 (`erratum_sec3_linearCauchyMap_not_compact`), see
`Papers/arxiv_2401_02768/ErrataCompactness.lean`.

## Source correspondence

* Theorem One (`main.tex` L60–65): missing `f''` boundedness / `H_α` regularity.
* Theorem Two (`main.tex` L70–74): missing `f'' ∈ H_α` regularity.
* Section 5 (`main.tex` L322, L327): missing `-t` factor and `m` vs `M` in Bernstein weight.
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open TauCeti (HolderSpace ParabolicC1HolderSpace ParabolicC2HolderSpace ParabolicSpaceTime)
open scoped ContDiff NNReal BoundedContinuousFunction

/-! ### Shared Second-Derivative Extraction Helper -/

/-- Extracts the classical second spatial derivative `f''(x)` at `t = 0` from a
`ParabolicC2HolderSpace` map agreeing with `f` on the initial time slice. -/
theorem parabolicC2_secondSpatialDeriv_at_zero {α : ℝ≥0} {T : ℝ} {hT : 0 < T}
    (u : ParabolicC2HolderSpace α ℝ ℝ hT) {f : ℝ → ℝ}
    (hinit : ∀ x : ℝ, u (ParabolicSpaceTime.slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) = f x)
    (x : ℝ) :
    deriv (deriv f) x =
      ParabolicC2HolderSpace.spatialSecondFDerivL u
        (ParabolicSpaceTime.slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) 1 1 := by
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT.le⟩
  have hfn : f = fun y ↦ u (ParabolicSpaceTime.slabMk y t₀) := funext fun y ↦ (hinit y).symm
  have h1 : deriv f = fun y ↦ ParabolicC2HolderSpace.spatialFDerivL u
      (ParabolicSpaceTime.slabMk y t₀) 1 := by
    ext y; rw [hfn]; exact (u.hasSpatialFDerivAt t₀ y).hasDerivAt.deriv
  rw [h1]
  have hfd : HasFDerivAt
      (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL u (ParabolicSpaceTime.slabMk y t₀) 1)
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
        (ParabolicC2HolderSpace.spatialSecondFDerivL u (ParabolicSpaceTime.slabMk x t₀))) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp x (u.hasSpatialSecondFDerivAt t₀ x)
  exact hfd.hasDerivAt.deriv

/-! ### 1. Erratum 1: `C^2` Bounded Data with Unbounded `f''` (`main.tex` L60–65) -/

/-- Counterexample initial datum `2 + sin(x^2) / √(1 + x^2)` for Theorem One (`L60–65`). -/
def erratum1Init (x : ℝ) : ℝ :=
  2 + Real.sin (x ^ 2) / Real.sqrt (1 + x ^ 2)

theorem erratum1Init_def :
    erratum1Init = fun x ↦ 2 + Real.sin (x ^ 2) / Real.sqrt (1 + x ^ 2) := by rfl

@[simp]
theorem erratum1Init_apply (x : ℝ) :
    erratum1Init x = 2 + Real.sin (x ^ 2) / Real.sqrt (1 + x ^ 2) := by rfl

private lemma erratum1_denom_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private lemma erratum1_sqrt_pos (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) :=
  Real.sqrt_pos.mpr (erratum1_denom_pos x)

private lemma erratum1_sqrt_ge_one (x : ℝ) : 1 ≤ Real.sqrt (1 + x ^ 2) := by
  nth_rw 1 [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])

private lemma abs_div_sqrt_one_add_sq_le_one (x : ℝ) :
    |x| / Real.sqrt (1 + x ^ 2) ≤ 1 := by
  rw [div_le_one (erratum1_sqrt_pos x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma hasDerivAt_sin_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sin (y ^ 2)) (Real.cos (x ^ 2) * (2 * x)) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  exact (Real.hasDerivAt_sin (x ^ 2)).comp x hpow

private lemma hasDerivAt_cos_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (y ^ 2)) (-Real.sin (x ^ 2) * (2 * x)) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  exact (Real.hasDerivAt_cos (x ^ 2)).comp x hpow

private lemma erratum1Init_deriv_eq (x : ℝ) :
    deriv erratum1Init x =
      2 * x * Real.cos (x ^ 2) / Real.sqrt (1 + x ^ 2) -
        x * Real.sin (x ^ 2) / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) := by
  have hsq : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
  have hsqrt := hsq.sqrt (erratum1_denom_pos x).ne'
  have hdiv := (hasDerivAt_sin_sq x).fun_div hsqrt (erratum1_sqrt_pos x).ne'
  refine (hdiv.const_add (2 : ℝ)).deriv.trans ?_
  have hne : Real.sqrt (1 + x ^ 2) ≠ 0 := (erratum1_sqrt_pos x).ne'
  have hsq_r : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (erratum1_denom_pos x).le
  field_simp [hne, (erratum1_denom_pos x).ne']
  rw [hsq_r]

private lemma erratum1Init_secondDeriv_eq (x : ℝ) :
    deriv (deriv erratum1Init) x =
      ((2 * Real.cos (x ^ 2) - 4 * x ^ 2 * Real.sin (x ^ 2)) * Real.sqrt (1 + x ^ 2) -
          2 * x ^ 2 * Real.cos (x ^ 2) / Real.sqrt (1 + x ^ 2)) / (1 + x ^ 2) -
        ((Real.sin (x ^ 2) + 2 * x ^ 2 * Real.cos (x ^ 2)) *
            ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) -
          x * Real.sin (x ^ 2) * (3 * x * Real.sqrt (1 + x ^ 2))) /
          ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) ^ 2 := by
  rw [show deriv erratum1Init = _ from funext erratum1Init_deriv_eq]
  have hd1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
  have hsqrt := hd1.sqrt (erratum1_denom_pos x).ne'
  have hnum1 : HasDerivAt (fun y : ℝ ↦ 2 * y * Real.cos (y ^ 2))
      (2 * Real.cos (x ^ 2) + 2 * x * (-Real.sin (x ^ 2) * (2 * x))) x := by
    simpa using ((hasDerivAt_id' x).const_mul 2).fun_mul (hasDerivAt_cos_sq x)
  have ht1 := hnum1.fun_div hsqrt (erratum1_sqrt_pos x).ne'
  have hnum2 := (hasDerivAt_id' x).fun_mul (hasDerivAt_sin_sq x)
  have hden2 := hd1.fun_mul hsqrt
  have ht2 := hnum2.fun_div hden2 (mul_pos (erratum1_denom_pos x) (erratum1_sqrt_pos x)).ne'
  refine (ht1.fun_sub ht2).deriv.trans ?_
  have hne : Real.sqrt (1 + x ^ 2) ≠ 0 := (erratum1_sqrt_pos x).ne'
  have hsq_r : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (erratum1_denom_pos x).le
  have hd_simp : 2 * x * Real.sqrt (1 + x ^ 2) +
      (1 + x ^ 2) * (2 * x / (2 * Real.sqrt (1 + x ^ 2))) =
      3 * x * Real.sqrt (1 + x ^ 2) := by
    have hr : 1 + x ^ 2 = Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) := by
      rw [← sq, hsq_r]
    nth_rw 2 [hr]; field_simp [hne]; ring
  rw [hsq_r, hd_simp]
  congr 1
  · congr 1; field_simp [hne]; ring
  · congr 1; ring

/-- **Erratum 1 (`main.tex` L60–65)**: `erratum1Init` is `C^∞`, bounded in `[1, 3]` with
`|erratum1Init'| ≤ 3`, yet its second derivative is unbounded, so no `ParabolicC2HolderSpace`
solution can attain `u(x, 0) = erratum1Init x`. -/
theorem erratum_thm1_c2_bounded_unbounded_hessian :
    ContDiff ℝ ∞ erratum1Init ∧
    (∀ x : ℝ, 1 ≤ erratum1Init x ∧ erratum1Init x ≤ 3) ∧
    (∀ x : ℝ, |deriv erratum1Init x| ≤ 3) ∧
    (∀ {α : ℝ≥0} {T : ℝ} (hT : 0 < T) (u : ParabolicC2HolderSpace α ℝ ℝ hT),
      ¬ ∀ x : ℝ, u (ParabolicSpaceTime.slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) = erratum1Init x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [erratum1Init_def]
    have h1 : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.sin (x ^ 2)) :=
      Real.contDiff_sin.comp (contDiff_id.pow 2)
    have h2 : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) :=
      (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ (erratum1_denom_pos x).ne'
    exact contDiff_const.add (h1.div h2 fun x ↦ (erratum1_sqrt_pos x).ne')
  · intro x
    rw [erratum1Init_apply]
    have hfrac : |Real.sin (x ^ 2) / Real.sqrt (1 + x ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (erratum1_sqrt_pos x)]
      exact div_le_one_of_le₀
        ((Real.abs_sin_le_one _).trans (erratum1_sqrt_ge_one x)) (erratum1_sqrt_pos x).le
    have hbd := abs_le.mp hfrac
    constructor <;> linarith
  · intro x
    rw [erratum1Init_deriv_eq]
    have h1 : |2 * x * Real.cos (x ^ 2) / Real.sqrt (1 + x ^ 2)| ≤ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (erratum1_sqrt_pos x),
        show 2 * |x| * |Real.cos (x ^ 2)| / Real.sqrt (1 + x ^ 2) =
          2 * ((|x| / Real.sqrt (1 + x ^ 2)) * |Real.cos (x ^ 2)|) by ring]
      calc 2 * ((|x| / Real.sqrt (1 + x ^ 2)) * |Real.cos (x ^ 2)|)
          ≤ 2 * (1 * 1) := by
            gcongr; exacts [abs_div_sqrt_one_add_sq_le_one x, Real.abs_cos_le_one _]
        _ = 2 := by ring
    have h2 : |x * Real.sin (x ^ 2) / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))| ≤ 1 := by
      have hpos : 0 < (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) :=
        mul_pos (erratum1_denom_pos x) (erratum1_sqrt_pos x)
      rw [abs_div, abs_mul, abs_of_pos hpos,
        show |x| * |Real.sin (x ^ 2)| / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) =
          (|x| / Real.sqrt (1 + x ^ 2)) * (|Real.sin (x ^ 2)| / (1 + x ^ 2)) by
          field_simp [hpos.ne', (erratum1_sqrt_pos x).ne', (erratum1_denom_pos x).ne']]
      have hge1 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
      calc (|x| / Real.sqrt (1 + x ^ 2)) * (|Real.sin (x ^ 2)| / (1 + x ^ 2))
          ≤ 1 * (1 / 1) := by
            gcongr; exacts [abs_div_sqrt_one_add_sq_le_one x, Real.abs_sin_le_one _]
        _ = 1 := by ring
    exact (abs_sub _ _).trans (by linarith)
  · intro α T hT u hinit
    set C : ℝ := ‖ParabolicC2HolderSpace.spatialSecondFDerivL u‖
    let n : ℕ := Nat.ceil ((C + 4) ^ 2) + 1
    let x : ℝ := Real.sqrt (2 * Real.pi * n + Real.pi / 2)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hx_sq_pos : 0 < 2 * Real.pi * n + Real.pi / 2 := by positivity
    have hx_sq : x ^ 2 = 2 * Real.pi * n + Real.pi / 2 := Real.sq_sqrt hx_sq_pos.le
    have hx_ge1 : 1 ≤ x := by
      nth_rw 1 [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
    have hx_ge_C : C + 4 ≤ x := by
      have hceil : (C + 4) ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hle_sq : (C + 4) ^ 2 ≤ x ^ 2 := by rw [hx_sq]; nlinarith [Real.two_le_pi]
      exact (Real.le_sqrt_of_sq_le hle_sq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))
    have hsin : Real.sin (x ^ 2) = 1 := by
      rw [hx_sq, show 2 * Real.pi * n + Real.pi / 2 = Real.pi / 2 + n * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hcos : Real.cos (x ^ 2) = 0 := by
      rw [hx_sq, show 2 * Real.pi * n + Real.pi / 2 = Real.pi / 2 + n * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
    have hd2_eq : deriv (deriv erratum1Init) x =
        -(4 * x ^ 2 / Real.sqrt (1 + x ^ 2)) -
          (1 + x ^ 2 - 3 * x ^ 2) / ((1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2)) := by
      rw [erratum1Init_secondDeriv_eq, hsin, hcos]
      have hne : Real.sqrt (1 + x ^ 2) ≠ 0 := (erratum1_sqrt_pos x).ne'
      have hsq_r : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (erratum1_denom_pos x).le
      field_simp [hne, (erratum1_denom_pos x).ne']; rw [hsq_r]; ring
    have hsqrt_le : Real.sqrt (1 + x ^ 2) ≤ 2 * x := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * x)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hmain_term : 2 * x ≤ 4 * x ^ 2 / Real.sqrt (1 + x ^ 2) := by
      rw [le_div_iff₀ (erratum1_sqrt_pos x)]; nlinarith
    have herr_term : |(1 + x ^ 2 - 3 * x ^ 2) / ((1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2))| ≤ 3 := by
      have hpos : 0 < (1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2) :=
        mul_pos (pow_pos (erratum1_denom_pos x) 2) (erratum1_sqrt_pos x)
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      have hnum : |1 + x ^ 2 - 3 * x ^ 2| ≤ 3 * (1 + x ^ 2) :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩
      have hden : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2) := by
        have h1 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
        have h2 : 1 ≤ Real.sqrt (1 + x ^ 2) := erratum1_sqrt_ge_one x
        nlinarith
      nlinarith
    have hlb : 2 * x - 3 ≤ |deriv (deriv erratum1Init) x| := by
      have hneg : deriv (deriv erratum1Init) x ≤ -(2 * x - 3) := by
        rw [hd2_eq]; linarith [(abs_le.mp herr_term).1]
      exact (le_neg.mpr hneg).trans (neg_le_abs _)
    have hub : |deriv (deriv erratum1Init) x| ≤ C := by
      rw [parabolicC2_secondSpatialDeriv_at_zero u hinit x]
      have h1 := (ParabolicC2HolderSpace.spatialSecondFDerivL u
        (ParabolicSpaceTime.slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩)).le_opNorm₂ 1 1
      have h2 := HolderSpace.norm_apply_le (ParabolicC2HolderSpace.spatialSecondFDerivL u)
        (ParabolicSpaceTime.slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩)
      simp only [norm_one, mul_one, Real.norm_eq_abs] at h1
      exact h1.trans h2
    linarith

/-! ### 2. Erratum 2: Theorem Two `C^{2,α}` Counterexample (`main.tex` L70–74) -/

private def erratum2LogBump (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x ^ 2 / (-Real.log x)

private def erratum2LogBump' (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 2 * x / (-Real.log x) + x / (-Real.log x) ^ 2

private def erratum2LogBump'' (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 2 / (-Real.log x) + 3 / (-Real.log x) ^ 2 + 2 / (-Real.log x) ^ 3

/-- Smooth `C²` compactly constant datum `2 + χ(x) * (x² / (-log x))` failing `H_{2+α}` at `0`. -/
def erratum2NonHolderInit (x : ℝ) : ℝ :=
  2 + flatIntervalCutoff (3 / 4) (4 * x) * (if x ≤ 0 then 0 else x ^ 2 / (-Real.log x))

theorem erratum2NonHolderInit_def :
    erratum2NonHolderInit = fun x ↦
      2 + flatIntervalCutoff (3 / 4) (4 * x) * (if x ≤ 0 then 0 else x ^ 2 / (-Real.log x)) := by
  rfl

@[simp]
theorem erratum2NonHolderInit_apply (x : ℝ) :
    erratum2NonHolderInit x =
      2 + flatIntervalCutoff (3 / 4) (4 * x) * (if x ≤ 0 then 0 else x ^ 2 / (-Real.log x)) := by
  rfl

private lemma erratum2NonHolderInit_eq_logBump (x : ℝ) :
    erratum2NonHolderInit x = 2 + flatIntervalCutoff (3 / 4) (4 * x) * erratum2LogBump x := by
  rfl

private lemma neg_log_pos_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < -Real.log x :=
  neg_pos.mpr (Real.log_neg hx0 hx1)

private lemma neg_log_gt_one_of_le_eighth {x : ℝ} (hx0 : 0 < x) (hx8 : x ≤ 1 / 8) :
    1 < -Real.log x := by
  have h1 : (1 / 8 : ℝ) < Real.exp (-1 : ℝ) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_three]
  have hlog : Real.log x < -1 := by
    rw [← Real.log_exp (-1 : ℝ)]
    exact Real.log_lt_log hx0 (hx8.trans_lt h1)
  linarith

private lemma tendsto_inv_neg_log_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ 1 / (-Real.log x)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Filter.tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero)

private lemma erratum2LogBump_hasDerivAt {x : ℝ} (hx : x < 1 / 2) :
    HasDerivAt erratum2LogBump (erratum2LogBump' x) x := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hev : erratum2LogBump =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hx_neg] with y hy; simp [erratum2LogBump, hy.le]
    rw [show erratum2LogBump' x = 0 by simp [erratum2LogBump', hx_neg.le]]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [show erratum2LogBump' 0 = 0 by simp [erratum2LogBump'], hasDerivAt_iff_tendsto_slope_zero]
    have hlt : Tendsto (fun t : ℝ ↦ t⁻¹ • (erratum2LogBump (0 + t) - erratum2LogBump 0))
        (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t < 0 := ht; simp [erratum2LogBump, ht'.le]
    have hgt : Tendsto (fun t : ℝ ↦ t⁻¹ • (erratum2LogBump (0 + t) - erratum2LogBump 0))
        (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun t : ℝ ↦ t * (1 / (-Real.log t))) (𝓝[>] 0) (𝓝 0) := by
        simpa using (continuousWithinAt_id.tendsto).mul tendsto_inv_neg_log_nhdsGT_zero
      refine hmul.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      simp only [zero_add, erratum2LogBump, le_refl, ↓reduceIte, not_le.mpr ht.1, sub_zero,
        smul_eq_mul]
      field_simp [ht.1.ne']
    rw [← nhdsLT_sup_nhdsGT (0 : ℝ)]
    exact hlt.sup hgt
  · have hev : erratum2LogBump =ᶠ[𝓝 x] fun y ↦ y ^ 2 / (-Real.log y) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy; simp [erratum2LogBump, not_le.mpr hy]
    have hlog_pos : 0 < -Real.log x := neg_log_pos_of_lt_one hx_pos (by linarith)
    have hnum : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hden := (Real.hasDerivAt_log hx_pos.ne').neg
    have hval : erratum2LogBump' x =
        (2 * x * -Real.log x - x ^ 2 * -x⁻¹) / (-Real.log x) ^ 2 := by
      simp only [erratum2LogBump', not_le.mpr hx_pos, ↓reduceIte]
      field_simp [hx_pos.ne', hlog_pos.ne']; ring
    rw [hval]
    exact (hnum.fun_div hden hlog_pos.ne').congr_of_eventuallyEq hev

private lemma erratum2LogBump'_hasDerivAt {x : ℝ} (hx : x < 1 / 2) :
    HasDerivAt erratum2LogBump' (erratum2LogBump'' x) x := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hev : erratum2LogBump' =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hx_neg] with y hy; simp [erratum2LogBump', hy.le]
    rw [show erratum2LogBump'' x = 0 by simp [erratum2LogBump'', hx_neg.le]]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [show erratum2LogBump'' 0 = 0 by simp [erratum2LogBump''],
      hasDerivAt_iff_tendsto_slope_zero]
    have hlt : Tendsto (fun t : ℝ ↦ t⁻¹ • (erratum2LogBump' (0 + t) - erratum2LogBump' 0))
        (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t < 0 := ht; simp [erratum2LogBump', ht'.le]
    have hgt : Tendsto (fun t : ℝ ↦ t⁻¹ • (erratum2LogBump' (0 + t) - erratum2LogBump' 0))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ (2 : ℝ) * (1 / (-Real.log t))) (𝓝[>] 0) (𝓝 (2 * 0)) :=
        tendsto_const_nhds.mul tendsto_inv_neg_log_nhdsGT_zero
      have h2 := tendsto_inv_neg_log_nhdsGT_zero.pow 2
      have hsum : Tendsto (fun t : ℝ ↦ 2 * (1 / (-Real.log t)) + (1 / (-Real.log t)) ^ 2)
          (𝓝[>] 0) (𝓝 0) := by simpa using h1.add h2
      refine hsum.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      simp only [zero_add, erratum2LogBump', le_refl, ↓reduceIte, not_le.mpr ht.1, sub_zero,
        smul_eq_mul]
      field_simp [ht.1.ne', (neg_log_pos_of_lt_one ht.1 (by linarith [ht.2])).ne']
    rw [← nhdsLT_sup_nhdsGT (0 : ℝ)]
    exact hlt.sup hgt
  · have hev : erratum2LogBump' =ᶠ[𝓝 x]
        fun y ↦ 2 * y / (-Real.log y) + y / (-Real.log y) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy; simp [erratum2LogBump', not_le.mpr hy]
    have hlog_pos : 0 < -Real.log x := neg_log_pos_of_lt_one hx_pos (by linarith)
    have hden1 : HasDerivAt (fun y : ℝ ↦ -Real.log y) (-x⁻¹) x :=
      (Real.hasDerivAt_log hx_pos.ne').neg
    have hden2 : HasDerivAt (fun y : ℝ ↦ (-Real.log y) ^ 2) (2 * (-Real.log x) * -x⁻¹) x := by
      convert hden1.pow 2 using 1; ring
    have h2x : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    have ht1 := h2x.fun_div hden1 hlog_pos.ne'
    have ht2 := (hasDerivAt_id' x).fun_div hden2 (pow_ne_zero 2 hlog_pos.ne')
    have hval : erratum2LogBump'' x =
        (2 * -Real.log x - 2 * x * -x⁻¹) / (-Real.log x) ^ 2 +
          (1 * (-Real.log x) ^ 2 - x * (2 * (-Real.log x) * -x⁻¹)) / ((-Real.log x) ^ 2) ^ 2 := by
      simp only [erratum2LogBump'', not_le.mpr hx_pos, ↓reduceIte]
      field_simp [hx_pos.ne', hlog_pos.ne']; ring
    rw [hval]
    exact (ht1.fun_add ht2).congr_of_eventuallyEq hev

private lemma erratum2LogBump''_continuousOn :
    ContinuousOn erratum2LogBump'' (Set.Iio (1 / 2)) := by
  intro x hx
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hev : erratum2LogBump'' =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hx_neg] with y hy; simp [erratum2LogBump'', hy.le]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt
  · have hle : ContinuousWithinAt erratum2LogBump'' (Set.Iio 0) 0 := by
      have hev : (fun y ↦ erratum2LogBump'' y) =ᶠ[𝓝[<] 0] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hy' : y < 0 := hy; simp [erratum2LogBump'', hy'.le]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [erratum2LogBump''])
    have hge : ContinuousWithinAt erratum2LogBump'' (Set.Ioi 0) 0 := by
      have hlim : Tendsto (fun t : ℝ ↦ 2 * (1 / (-Real.log t)) +
          3 * (1 / (-Real.log t)) ^ 2 + 2 * (1 / (-Real.log t)) ^ 3) (𝓝[>] 0) (𝓝 0) := by
        have t1 : Tendsto (fun t : ℝ ↦ (2 : ℝ) * (1 / (-Real.log t))) (𝓝[>] 0) (𝓝 (2 * 0)) :=
          tendsto_const_nhds.mul tendsto_inv_neg_log_nhdsGT_zero
        have t2 : Tendsto (fun t : ℝ ↦ (3 : ℝ) * (1 / (-Real.log t)) ^ 2) (𝓝[>] 0)
            (𝓝 (3 * 0 ^ 2)) :=
          tendsto_const_nhds.mul (tendsto_inv_neg_log_nhdsGT_zero.pow 2)
        have t3 : Tendsto (fun t : ℝ ↦ (2 : ℝ) * (1 / (-Real.log t)) ^ 3) (𝓝[>] 0)
            (𝓝 (2 * 0 ^ 3)) :=
          tendsto_const_nhds.mul (tendsto_inv_neg_log_nhdsGT_zero.pow 3)
        simpa using (t1.add t2).add t3
      rw [ContinuousWithinAt, show erratum2LogBump'' 0 = 0 by simp [erratum2LogBump'']]
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      simp only [erratum2LogBump'', not_le.mpr ht.1, ↓reduceIte]; ring
    exact (continuousAt_iff_continuous_left'_right'.mpr ⟨hle, hge⟩).continuousWithinAt
  · have hev : erratum2LogBump'' =ᶠ[𝓝 x]
        fun y ↦ 2 / (-Real.log y) + 3 / (-Real.log y) ^ 2 + 2 / (-Real.log y) ^ 3 := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy; simp [erratum2LogBump'', not_le.mpr hy]
    have hlog_pos : 0 < -Real.log x := neg_log_pos_of_lt_one hx_pos (by linarith [hx.out])
    have hc_log : ContinuousAt (fun y : ℝ ↦ -Real.log y) x :=
      (Real.continuousAt_log hx_pos.ne').neg
    have hc : ContinuousAt
        (fun y ↦ 2 / (-Real.log y) + 3 / (-Real.log y) ^ 2 + 2 / (-Real.log y) ^ 3) x :=
      ((continuousAt_const.div hc_log hlog_pos.ne').add
        (continuousAt_const.div (hc_log.pow 2) (pow_ne_zero 2 hlog_pos.ne'))).add
        (continuousAt_const.div (hc_log.pow 3) (pow_ne_zero 3 hlog_pos.ne'))
    exact (hc.congr hev.symm).continuousWithinAt

private lemma contDiffOn_erratum2LogBump : ContDiffOn ℝ 2 erratum2LogBump (Set.Iio (1 / 2)) := by
  have hs : IsOpen (Set.Iio (1 / 2 : ℝ)) := isOpen_Iio
  have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := rfl
  rw [h2, contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨fun x hx ↦ (erratum2LogBump_hasDerivAt hx).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  have hd_eq : Set.EqOn (deriv erratum2LogBump) erratum2LogBump' (Set.Iio (1 / 2)) :=
    fun x hx ↦ (erratum2LogBump_hasDerivAt hx).deriv
  have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := rfl
  rw [contDiffOn_congr hd_eq, h1, contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨fun x hx ↦ (erratum2LogBump'_hasDerivAt hx).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  have hd2_eq : Set.EqOn (deriv erratum2LogBump') erratum2LogBump'' (Set.Iio (1 / 2)) :=
    fun x hx ↦ (erratum2LogBump'_hasDerivAt hx).deriv
  rw [contDiffOn_congr hd2_eq, contDiffOn_zero]
  exact erratum2LogBump''_continuousOn

private lemma erratum2NonHolderInit_deriv2_near_zero {x : ℝ} (hx : |x| < 1 / 16) :
    deriv (deriv erratum2NonHolderInit) x = erratum2LogBump'' x := by
  have hev : erratum2NonHolderInit =ᶠ[𝓝 x] fun y ↦ 2 + erratum2LogBump y := by
    have ho : IsOpen {y : ℝ | |y| < 1 / 16} := isOpen_lt continuous_abs continuous_const
    filter_upwards [ho.mem_nhds hx] with y hy
    have hy' : |y| < 1 / 16 := hy
    rw [erratum2NonHolderInit_eq_logBump, flatIntervalCutoff_eq_one (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith : |4 * y| ≤ 3 / 4 - 1 / 2),
      one_mul]
  have hd1_ev : deriv erratum2NonHolderInit =ᶠ[𝓝 x] deriv erratum2LogBump := by
    filter_upwards [hev.eventually_nhds] with y hy
    rw [Filter.EventuallyEq.deriv_eq hy, deriv_const_add 2]
  have hd1_eq : deriv erratum2LogBump =ᶠ[𝓝 x] erratum2LogBump' := by
    filter_upwards [Iio_mem_nhds (by linarith [abs_lt.mp hx] : x < 1 / 2)] with y hy
    exact (erratum2LogBump_hasDerivAt hy).deriv
  rw [hd1_ev.deriv_eq, hd1_eq.deriv_eq,
    (erratum2LogBump'_hasDerivAt (by linarith [abs_lt.mp hx])).deriv]

/-- **Erratum 2 (`main.tex` L70–74)**: `erratum2NonHolderInit` is `C²`, bounded in `[1, 3]`,
and equals `2` for `|x| ≥ 1/8`, yet fails `H_{2+α}` for every `0 < α`. -/
theorem erratum_thm2_holder_counterexample :
    ContDiff ℝ 2 erratum2NonHolderInit ∧
    (∀ x : ℝ, 1 ≤ erratum2NonHolderInit x ∧ erratum2NonHolderInit x ≤ 3) ∧
    (∀ x : ℝ, 1 / 8 ≤ |x| → erratum2NonHolderInit x = 2) ∧
    (∀ {α : ℝ≥0} {T : ℝ}, 0 < α → ∀ (hT : 0 < T)
      (u : ParabolicC2HolderSpace α ℝ ℝ hT),
      ¬ ∀ x : ℝ, u (ParabolicSpaceTime.slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) =
        erratum2NonHolderInit x) := by
  have hcollar : ∀ x : ℝ, 1 / 8 ≤ |x| → erratum2NonHolderInit x = 2 := by
    intro x hx
    rw [erratum2NonHolderInit_apply, flatIntervalCutoff_eq_zero (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith : 3 / 4 - 1 / 4 ≤ |4 * x|), zero_mul, add_zero]
  refine ⟨?_, ?_, hcollar, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge x (1 / 4) with hx_lt | hx_ge
    · have hlog_cd : ContDiffAt ℝ 2 erratum2LogBump x :=
        contDiffOn_erratum2LogBump.contDiffAt (isOpen_Iio.mem_nhds (by linarith : x < 1 / 2))
      have hchi_cd : ContDiffAt ℝ 2 (fun y : ℝ ↦ flatIntervalCutoff (3 / 4) (4 * y)) x :=
        ((contDiff_flatIntervalCutoff (3 / 4)).comp
          (contDiff_const.mul contDiff_id)).contDiffAt.of_le (by simp)
      rw [show erratum2NonHolderInit = fun y ↦
          2 + flatIntervalCutoff (3 / 4) (4 * y) * erratum2LogBump y from
        funext erratum2NonHolderInit_eq_logBump]
      exact contDiffAt_const.add (hchi_cd.mul hlog_cd)
    · have hev : erratum2NonHolderInit =ᶠ[𝓝 x] fun _ ↦ 2 := by
        filter_upwards [Ioi_mem_nhds (by linarith : (1 / 8 : ℝ) < x)] with y hy
        have hy' : 1 / 8 < y := hy
        exact hcollar y (by rw [abs_of_pos (by linarith)]; linarith)
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro x
    rcases le_or_gt x 0 with hx0 | hx_pos
    · have hb : erratum2LogBump x = 0 := by simp [erratum2LogBump, hx0]
      rw [erratum2NonHolderInit_eq_logBump, hb, mul_zero, add_zero]; norm_num
    · rcases le_or_gt (1 / 8 : ℝ) x with hx_big | hx_sm
      · rw [hcollar x (by rw [abs_of_pos hx_pos]; exact hx_big)]; norm_num
      · have hlog1 : 1 < -Real.log x := neg_log_gt_one_of_le_eighth hx_pos hx_sm.le
        have hbump_nn : 0 ≤ erratum2LogBump x := by
          simp only [erratum2LogBump, not_le.mpr hx_pos, ↓reduceIte]; positivity
        have hbump_le : erratum2LogBump x ≤ 1 := by
          simp only [erratum2LogBump, not_le.mpr hx_pos, ↓reduceIte]
          rw [div_le_one (by linarith)]; nlinarith
        have hchi := flatIntervalCutoff_mem_Icc (3 / 4) (4 * x)
        have hmul_le : flatIntervalCutoff (3 / 4) (4 * x) * erratum2LogBump x ≤ 1 := by
          calc flatIntervalCutoff (3 / 4) (4 * x) * erratum2LogBump x
              ≤ 1 * 1 := mul_le_mul hchi.2 hbump_le hbump_nn zero_le_one
            _ = 1 := one_mul 1
        rw [erratum2NonHolderInit_eq_logBump]
        exact ⟨by linarith [mul_nonneg hchi.1 hbump_nn], by linarith⟩
  · intro α T hα0 hT u hinit
    set K : ℝ≥0 := ‖ParabolicC2HolderSpace.spatialSecondFDerivL u‖₊
    let t₀ : Set.Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT.le⟩
    have hd2_at_0 : deriv (deriv erratum2NonHolderInit) 0 = 0 := by
      rw [erratum2NonHolderInit_deriv2_near_zero (by norm_num)]
      simp [erratum2LogBump'']
    have hd2_on_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 16),
        2 / (-Real.log x) ≤ deriv (deriv erratum2NonHolderInit) x := by
      intro x hx
      rw [erratum2NonHolderInit_deriv2_near_zero (by rw [abs_of_pos hx.1]; exact hx.2)]
      simp only [erratum2LogBump'', not_le.mpr hx.1, ↓reduceIte]
      have hlog : 0 < -Real.log x := neg_log_pos_of_lt_one hx.1 (by linarith [hx.2])
      have h2 : 0 ≤ 3 / (-Real.log x) ^ 2 := by positivity
      have h3 : 0 ≤ 2 / (-Real.log x) ^ 3 := by positivity
      linarith
    have hholder_bd : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 16),
        2 ≤ (K : ℝ) * ((-Real.log x) * x ^ (α : ℝ)) := by
      intro x hx
      have hlog : 0 < -Real.log x := neg_log_pos_of_lt_one hx.1 (by linarith [hx.2])
      have hdiff_le : deriv (deriv erratum2NonHolderInit) x ≤ (K : ℝ) * x ^ (α : ℝ) := by
        have hsub : ParabolicC2HolderSpace.spatialSecondFDerivL u
            (ParabolicSpaceTime.slabMk 0 t₀) 1 1 = 0 := by
          rw [← parabolicC2_secondSpatialDeriv_at_zero u hinit 0, hd2_at_0]
        have hbil := (ParabolicC2HolderSpace.spatialSecondFDerivL u
            (ParabolicSpaceTime.slabMk x t₀) -
          ParabolicC2HolderSpace.spatialSecondFDerivL u
            (ParabolicSpaceTime.slabMk 0 t₀)).le_opNorm₂ 1 1
        simp only [sub_apply, hsub, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at hbil
        have hdist : dist (ParabolicSpaceTime.slabMk x t₀)
            (ParabolicSpaceTime.slabMk 0 t₀) = x := by
          rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq]
          simp [abs_of_pos hx.1]
        have hw_d := HolderWith.dist_le
          (ParabolicC2HolderSpace.spatialSecondFDerivL u).holderWith_nnnorm
          (ParabolicSpaceTime.slabMk x t₀) (ParabolicSpaceTime.slabMk 0 t₀)
        rw [dist_eq_norm, hdist] at hw_d
        rw [parabolicC2_secondSpatialDeriv_at_zero u hinit x]
        exact (le_abs_self _).trans (hbil.trans hw_d)
      have hmul := mul_le_mul_of_nonneg_left ((hd2_on_Ioo x hx).trans hdiff_le) hlog.le
      rw [mul_div_cancel₀ _ hlog.ne'] at hmul
      linarith
    have htend : Tendsto (fun x : ℝ ↦ (K : ℝ) * ((-Real.log x) * x ^ (α : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have hneg : Tendsto (fun x : ℝ ↦ (-Real.log x) * x ^ (α : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [neg_mul] using (tendsto_log_mul_rpow_nhdsGT_zero hα0).neg
      simpa using tendsto_const_nhds.mul hneg
    have hge2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (2 : ℝ) ≤ (K : ℝ) * ((-Real.log x) * x ^ (α : ℝ)) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with x hx
      exact hholder_bd x hx
    linarith [ge_of_tendsto htend hge2]

/-! ### 3. Erratum 3: Paper's Constant Bernstein Weight Fails (`main.tex` L322, L327) -/

/-- Counterexample initial datum for the paper's constant-exponential Bernstein weight
(`L322, 327`). -/
def erratum3Init (x : ℝ) : ℝ :=
  1 + flatIntervalCutoff (3 / 4) (4 * x) * (2 * x - x ^ 2 / 20)

theorem erratum3Init_def :
    erratum3Init = fun x ↦ 1 + flatIntervalCutoff (3 / 4) (4 * x) * (2 * x - x ^ 2 / 20) := by
  rfl

@[simp]
theorem erratum3Init_apply (x : ℝ) :
    erratum3Init x = 1 + flatIntervalCutoff (3 / 4) (4 * x) * (2 * x - x ^ 2 / 20) := by
  rfl

private lemma erratum3_contDiff : ContDiff ℝ ∞ erratum3Init := by
  rw [erratum3Init_def]
  have hchi : ContDiff ℝ ∞ (fun x : ℝ ↦ flatIntervalCutoff (3 / 4) (4 * x)) :=
    (contDiff_flatIntervalCutoff (3 / 4)).comp (contDiff_const.mul contDiff_id)
  have hpoly : ContDiff ℝ ∞ (fun x : ℝ ↦ 2 * x - x ^ 2 / 20) :=
    (contDiff_const.mul contDiff_id).sub ((contDiff_id.pow 2).div_const 20)
  exact contDiff_const.add (hchi.mul hpoly)

private lemma erratum3_deriv_x_cont {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (x, t) := by
  have hev : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) =ᶠ[𝓝 (x, t)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0) := by
    filter_upwards [hu.eventually (by simp)] with p hp
    exact (TauCeti.hasDerivAt_slice_left (u := Function.uncurry u) (s := p.1) (b := p.2)
      (hp.differentiableAt (by norm_num))).deriv
  exact (((hu.fderiv_right (m := 2) (by norm_num)).clm_apply
    contDiffAt_const).continuousAt).congr hev.symm

private lemma erratum3_deriv_xx_cont {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1) (x, t) := by
  have hev_p : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      deriv (fun y ↦ u y p.2) p.1 = fderiv ℝ (Function.uncurry u) p (1, 0) := by
    filter_upwards [hu.eventually (by simp)] with p hp
    exact (TauCeti.hasDerivAt_slice_left (u := Function.uncurry u) (s := p.1) (b := p.2)
      (hp.differentiableAt (by norm_num))).deriv
  have hev : (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1) =ᶠ[𝓝 (x, t)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry u)) p (1, 0) (1, 0) := by
    filter_upwards [hev_p.eventually_nhds, hu.eventually (by simp)] with p hp_ev hp_cd
    have hev_x : (fun y : ℝ ↦ deriv (fun z ↦ u z p.2) y) =ᶠ[𝓝 p.1]
        fun y : ℝ ↦ fderiv ℝ (Function.uncurry u) (y, p.2) (1, 0) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hp_ev
    have hd_fd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) p :=
      (hp_cd.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    rw [hev_x.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hd_fd (1, 0)).deriv]
  exact ((((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).clm_apply contDiffAt_const).clm_apply contDiffAt_const).continuousAt.congr
    hev.symm

/-- **Erratum 3 (`main.tex` L322, L327)**: on `[-2, 2] × [0, ∞)`, the paper's constant weight
`exp (-1 / (2 * M ^ 3)) * (1 + u_x ^ 2)` violates `\overline{P} w > 0` at `x = 0` for small
`t ∈ (0, 1)`. -/
theorem erratum_sec5_bernstein_weight_fails :
    ContDiff ℝ ∞ erratum3Init ∧
    (∀ x : ℝ, 1 / 2 ≤ erratum3Init x ∧ erratum3Init x ≤ 2) ∧
    (∀ x : ℝ, 1 / 8 ≤ |x| → erratum3Init x = 1) ∧
    ∃ R > 1, ∃ u : ℝ → ℝ → ℝ,
      (∀ x ∈ Set.Icc (-R) R, ∀ t ≥ 0, ContDiffAt ℝ ∞ (Function.uncurry u) (x, t)) ∧
      (∀ x ∈ Set.Icc (-R) R, ∀ t ≥ 0, 1 / 2 ≤ u x t ∧ u x t ≤ 2) ∧
      (∀ x ∈ Set.Icc (-R) R, u x 0 = erratum3Init x) ∧
      (∀ x ∈ Set.Ioo (-R) R, ∀ t > 0, IsGaussCurvatureFlowPDE u x t) ∧
      ∃ M > 0, (∀ x : ℝ, erratum3Init x ≤ M) ∧
        ∃ t ∈ Set.Ioo (0 : ℝ) 1,
          bernsteinOp u (fun x s ↦ Real.exp (-1 / (2 * M ^ 3)) *
            (1 + deriv (fun y ↦ u y s) x ^ 2)) 0 t < 0 := by
  have hcollar : ∀ x : ℝ, 1 / 8 ≤ |x| → erratum3Init x = 1 := by
    intro x hx
    rw [erratum3Init_apply, flatIntervalCutoff_eq_zero (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith : 3 / 4 - 1 / 4 ≤ |4 * x|), zero_mul, add_zero]
  have hbd : ∀ x : ℝ, 1 / 2 ≤ erratum3Init x ∧ erratum3Init x ≤ 2 := by
    intro x
    rcases le_or_gt (1 / 8 : ℝ) |x| with hx_out | hx_in
    · rw [hcollar x hx_out]; norm_num
    · have hx' := abs_le.mp hx_in.le
      have hpoly_abs : |2 * x - x ^ 2 / 20| ≤ 1 / 2 :=
        abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg x]⟩
      have hchi := flatIntervalCutoff_mem_Icc (3 / 4) (4 * x)
      have hprod_abs : |flatIntervalCutoff (3 / 4) (4 * x) * (2 * x - x ^ 2 / 20)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hchi.1]
        calc flatIntervalCutoff (3 / 4) (4 * x) * |2 * x - x ^ 2 / 20|
            ≤ 1 * (1 / 2) := mul_le_mul hchi.2 hpoly_abs (abs_nonneg _) zero_le_one
          _ = 1 / 2 := one_mul _
      have hprod := abs_le.mp hprod_abs
      rw [erratum3Init_apply]; constructor <;> linarith
  refine ⟨erratum3_contDiff, hbd, hcollar, 2, by norm_num, ?_⟩
  have hd1_cont : Continuous (deriv erratum3Init) :=
    ((contDiff_infty_iff_deriv.mp erratum3_contDiff).2).continuous
  have hd2_cont : Continuous (deriv (deriv erratum3Init)) :=
    ((contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp erratum3_contDiff).2)).2).continuous
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hd1_cont.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hd2_cont.continuousOn
  obtain ⟨u, hu_cd, hu_bd, hu_init, _, hu_pde⟩ := exists_smooth_finiteInterval_gcf_solution
    (m := 1 / 2) (M := 2) (c_bdry := 1) (R := 2) (B₁ := B₁) (B₂ := B₂)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) erratum3_contDiff
    (fun x _ ↦ hbd x) (fun x hx ↦ by simpa [Real.norm_eq_abs] using hB₁ x hx)
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hB₂ x hx) (fun x hx ↦ hcollar x (by linarith))
  refine ⟨u, hu_cd, hu_bd, hu_init, fun x hx t ht ↦ (hu_pde x hx t ht).1, 2, by norm_num,
    fun x ↦ (hbd x).2, ?_⟩
  let c : ℝ := Real.exp (-1 / (2 * (2 : ℝ) ^ 3))
  have hc_pos : 0 < c := Real.exp_pos _
  have hbern_scale : ∀ t : ℝ,
      bernsteinOp u (fun x s ↦ c * (1 + deriv (fun y ↦ u y s) x ^ 2)) 0 t =
        c * bernsteinOp u (fun x s ↦ 1 + deriv (fun y ↦ u y s) x ^ 2) 0 t := by
    intro t
    have hdt : deriv (fun s ↦ c * (1 + deriv (fun y ↦ u y s) 0 ^ 2)) t =
        c * deriv (fun s ↦ 1 + deriv (fun y ↦ u y s) 0 ^ 2) t := deriv_const_mul_field c
    have hdxx : deriv (deriv (fun y ↦ c * (1 + deriv (fun z ↦ u z t) y ^ 2))) 0 =
        c * deriv (deriv (fun y ↦ 1 + deriv (fun z ↦ u z t) y ^ 2)) 0 := by
      have hfn : deriv (fun y ↦ c * (1 + deriv (fun z ↦ u z t) y ^ 2)) =
          fun y ↦ c * deriv (fun z ↦ 1 + deriv (fun r ↦ u r t) z ^ 2) y :=
        funext fun y ↦ deriv_const_mul_field c
      rw [hfn, deriv_const_mul_field]
    rw [bernsteinOp_apply, bernsteinOp_apply, hdt, hdxx]; ring
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := by norm_num
  have hu_cd0 : ContDiffAt ℝ 3 (Function.uncurry u) (0, 0) :=
    (hu_cd 0 h0_mem 0 le_rfl).of_le (by simp)
  have hu_local_eq : erratum3Init =ᶠ[𝓝 (0 : ℝ)] fun y ↦ 1 + (2 * y - y ^ 2 / 20) := by
    have ho : IsOpen {y : ℝ | |y| < 1 / 16} := isOpen_lt continuous_abs continuous_const
    filter_upwards [ho.mem_nhds (by norm_num : (0 : ℝ) ∈ {y : ℝ | |y| < 1 / 16})] with y hy
    have hy' : |y| < 1 / 16 := hy
    rw [erratum3Init_apply, flatIntervalCutoff_eq_one (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith : |4 * y| ≤ 3 / 4 - 1 / 2),
      one_mul]
  have hu0_val : u 0 0 = 1 := by
    rw [hu_init 0 h0_mem, erratum3Init_apply,
      flatIntervalCutoff_eq_one (by norm_num : |4 * (0 : ℝ)| ≤ 3 / 4 - 1 / 2)]
    norm_num
  have hu0_slice_eq : (fun y ↦ u y 0) =ᶠ[𝓝 (0 : ℝ)] fun y ↦ 1 + (2 * y - y ^ 2 / 20) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 2),
      hu_local_eq] with y hy hy2
    rw [hu_init y ⟨hy.1.le, hy.2.le⟩, hy2]
  have hpoly_deriv : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ ↦ 1 + (2 * z - z ^ 2 / 20)) (2 - y / 10) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y := by
      simpa using (hasDerivAt_id' y).const_mul 2
    have h2 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 20) (2 * y / 20) y := by
      simpa using (hasDerivAt_pow 2 y).div_const 20
    convert (h1.fun_sub h2).const_add (1 : ℝ) using 1; ring
  have hu0_ux : deriv (fun y ↦ u y 0) 0 = 2 := by
    rw [hu0_slice_eq.deriv_eq, (hpoly_deriv 0).deriv]; norm_num
  have hu0_uxx : deriv (deriv (fun y ↦ u y 0)) 0 = -1 / 10 := by
    have hd1_ev : deriv (fun y ↦ u y 0) =ᶠ[𝓝 (0 : ℝ)] fun y ↦ 2 - y / 10 := by
      filter_upwards [hu0_slice_eq.eventually_nhds] with y hy
      rw [Filter.EventuallyEq.deriv_eq hy, (hpoly_deriv y).deriv]
    have hd2 : HasDerivAt (fun y : ℝ ↦ 2 - y / 10) (-1 / 10) 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).div_const 10).const_sub (2 : ℝ) using 1; ring
    rw [hd1_ev.deriv_eq, hd2.deriv]
  let rhs : ℝ → ℝ := fun t ↦
    (2 / (u 0 t ^ 2 * (1 + deriv (fun y ↦ u y t) 0 ^ 2) ^ (5 / 2 : ℝ))) *
      (u 0 t * (1 + 4 * deriv (fun y ↦ u y t) 0 ^ 2) * deriv (deriv (fun y ↦ u y t)) 0 ^ 2 +
        deriv (fun y ↦ u y t) 0 ^ 2 * (1 + deriv (fun y ↦ u y t) 0 ^ 2) *
          deriv (deriv (fun y ↦ u y t)) 0)
  have ht_u : ContinuousAt (fun t ↦ u 0 t) 0 :=
    hu_cd0.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have ht_ux : ContinuousAt (fun t ↦ deriv (fun y ↦ u y t) 0) 0 :=
    (erratum3_deriv_x_cont hu_cd0).comp (continuousAt_const.prodMk continuousAt_id)
  have ht_uxx : ContinuousAt (fun t ↦ deriv (deriv (fun y ↦ u y t)) 0) 0 :=
    (erratum3_deriv_xx_cont hu_cd0).comp (continuousAt_const.prodMk continuousAt_id)
  have ht_rhs : ContinuousAt rhs 0 := by
    have hden_ne : u 0 0 ^ 2 * (1 + deriv (fun y ↦ u y 0) 0 ^ 2) ^ (5 / 2 : ℝ) ≠ 0 := by
      rw [hu0_val, hu0_ux]; positivity
    have hden_pos : 1 + deriv (fun y ↦ u y 0) 0 ^ 2 ≠ 0 := by positivity
    have hden_c := (ht_u.pow 2).mul
      (((continuousAt_const (y := (1 : ℝ))).add (ht_ux.pow 2)).rpow
        (continuousAt_const (y := (5 / 2 : ℝ))) (Or.inl hden_pos))
    have hnum_c := ((ht_u.mul ((continuousAt_const (y := (1 : ℝ))).add
      ((continuousAt_const (y := (4 : ℝ))).mul (ht_ux.pow 2)))).mul (ht_uxx.pow 2)).add
      (((ht_ux.pow 2).mul ((continuousAt_const (y := (1 : ℝ))).add (ht_ux.pow 2))).mul ht_uxx)
    exact ((continuousAt_const (y := (2 : ℝ))).div hden_c hden_ne).mul hnum_c
  have hrhs0_neg : rhs 0 < 0 := by
    dsimp only [rhs]; rw [hu0_val, hu0_ux, hu0_uxx]
    exact mul_neg_of_pos_of_neg (by positivity) (by norm_num)
  have hev_ioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hev_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), rhs t < 0 :=
    ht_rhs.tendsto.mono_left nhdsWithin_le_nhds (Iio_mem_nhds hrhs0_neg)
  obtain ⟨t, ht_mem, ht_neg⟩ := (hev_ioo.and hev_lt).exists
  refine ⟨t, ht_mem, ?_⟩
  rw [hbern_scale t]
  have hu_cdt : ContDiffAt ℝ 3 (Function.uncurry u) (0, t) :=
    (hu_cd 0 h0_mem t ht_mem.1.le).of_le (by simp)
  have hu_post : 0 < u 0 t := by linarith [(hu_bd 0 h0_mem t ht_mem.1.le).1]
  have hpde_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t),
      -deriv (u p.1) p.2 + deriv (deriv (fun z ↦ u z p.2)) p.1 /
        (u p.1 p.2 * (1 + deriv (fun z ↦ u z p.2) p.1 ^ 2) ^ (3 / 2 : ℝ)) = 0 := by
    have ho : IsOpen (Set.Ioo (-2 : ℝ) 2 ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Ioo.prod isOpen_Ioi
    filter_upwards [ho.mem_nhds ⟨by norm_num, ht_mem.1⟩] with p hp
    have hpde := (isGaussCurvatureFlowPDE_iff u p.1 p.2).mp (hu_pde p.1 hp.1 p.2 hp.2).1
    linarith
  have hbern_eq := bernsteinOp_one_add_sq_eq hu_cdt hu_post hpde_nhds
  change c * bernsteinOp u (fun y s ↦ 1 + deriv (fun z ↦ u z s) y ^ 2) 0 t < 0
  rw [hbern_eq]
  exact mul_neg_of_pos_of_neg hc_pos ht_neg

end

end Papers.arxiv_2401_02768
