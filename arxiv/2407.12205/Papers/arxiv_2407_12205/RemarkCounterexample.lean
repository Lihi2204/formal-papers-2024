module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2407_12205.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2407_12205.Goursat
import Papers.arxiv_2407_12205.GoursatRegularity
import Papers.arxiv_2407_12205.Transformation

/-!
# Counterexample for the Remark on Zero Initial Values

Formalizes the "Remark on zero initial values for the inverse problems" from Section 1 of
`arXiv:2407.12205v1` (`main.tex`, lines 590–615), showing under
standard Lean axioms that without the nonvanishing condition `(1.14)` (`\label{mobik}`),
uniqueness fails even for smooth, nontrivial homogeneous solutions with identically vanishing
initial time derivatives `∂_t^j u(0, ·) = 0`.

Using the closed-form reflected fundamental heat solution
`u(t, x) = Φ(t, 2ℓ - x) + Φ(t, 2ℓ + x)` (with `Φ(t, z) = (4 π t)^(-1/2) exp(-z^2 / (4 t))` for
`t > 0` and `0` for `t ≤ 0`), `P = 0`, `Q = 1`, and `ũ = (I + K) u` via `lemma2_main`, we obtain
nontrivial `C^∞` solutions (`u(t, ℓ) > 0` for `t ∈ (0, T)`) satisfying every standing hypothesis of
`Theorem 4` (`\label{Moon1}`) and `Corollary 5` (`\label{Moon3}`) while `P ≠ Q` on `[0, ℓ / 2]`.

## Main declarations

* `Papers.«arxiv-2407.12205».zero_initial_counterexample_remark`: explicit heat-kernel reflection
  counterexample for the Section 1 remark (`P = 0`, `Q = 1`, `u(t, ℓ) > 0` on `(0, T)`).
* `Papers.«arxiv-2407.12205».moon1_without_nonvanishing_consistent`: nontrivial consistency of all
  standing hypotheses of `Theorem 4` (`\label{Moon1}`) excluding `(1.14)`, with `P ≠ Q`.
* `Papers.«arxiv-2407.12205».moon3_without_nonvanishing_consistent`: nontrivial consistency of all
  standing hypotheses of `Corollary 5` (`\label{Moon3}`) excluding `∂_t^m ∂_x u(0, 0) ≠ 0`.

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`):
  - Section 1, "Remark on zero initial values for the inverse problems" (lines 590–615):
    `zero_initial_counterexample_remark`, `moon1_without_nonvanishing_consistent`,
    `moon3_without_nonvanishing_consistent`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix Set Topology
open scoped ContDiff Polynomial

/-! ### 1. Smooth 1D Heat Profile and Reflected Fundamental Solution -/

section HeatKernelWitness

private def heatProfilePoly (p : ℝ[X]) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else p.eval s⁻¹ * (Real.sqrt s)⁻¹ * Real.exp (-s⁻¹)

private def heatProfile (s : ℝ) : ℝ :=
  heatProfilePoly 1 s

private lemma heatProfile_of_nonpos {s : ℝ} (hs : s ≤ 0) : heatProfile s = 0 := by
  simp [heatProfile, heatProfilePoly, hs]

private lemma heatProfile_pos {s : ℝ} (hs : 0 < s) : 0 < heatProfile s := by
  simp only [heatProfile, heatProfilePoly, not_le.mpr hs, ↓reduceIte, Polynomial.eval_one, one_mul]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs)) (Real.exp_pos _)

private lemma heatProfilePoly_tendsto_zero (p : ℝ[X]) :
    Tendsto (heatProfilePoly p) (𝓝 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun s ↦ (Polynomial.X * p).eval s⁻¹ * expNegInvGlue s
  have hg : Tendsto g (𝓝 0) (𝓝 0) :=
    expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X * p)
  have hg_norm : Tendsto (fun s ↦ ‖g s‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using hg.norm
  have hbound : ∀ᶠ s in 𝓝 (0 : ℝ), ‖heatProfilePoly p s‖ ≤ ‖g s‖ := by
    filter_upwards [Iio_mem_nhds zero_lt_one] with s hs
    by_cases hs0 : s ≤ 0
    · simp only [heatProfilePoly, hs0, ↓reduceIte, norm_zero]
      exact norm_nonneg _
    · have hspos : 0 < s := lt_of_not_ge hs0
      have hsq : s ^ 2 ≤ s := by
        have h1 : s < 1 := hs
        nlinarith
      have hle_sqrt : s ≤ Real.sqrt s := by
        simpa only [Real.sqrt_sq hspos.le] using Real.sqrt_le_sqrt hsq
      have hinv_le : (Real.sqrt s)⁻¹ ≤ s⁻¹ := inv_anti₀ hspos hle_sqrt
      have hg_eq : g s = s⁻¹ * p.eval s⁻¹ * Real.exp (-s⁻¹) := by
        simp [g, expNegInvGlue, hs0, Polynomial.eval_mul, Polynomial.eval_X]
      simp only [heatProfilePoly, hs0, ↓reduceIte]
      rw [hg_eq, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s)),
        abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hspos)]
      calc |p.eval s⁻¹| * (Real.sqrt s)⁻¹ * Real.exp (-s⁻¹)
          ≤ |p.eval s⁻¹| * s⁻¹ * Real.exp (-s⁻¹) := by gcongr
        _ = s⁻¹ * |p.eval s⁻¹| * Real.exp (-s⁻¹) := by ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hg_norm)

private lemma heatProfilePoly_hasDerivAt (p : ℝ[X]) (s : ℝ) :
    HasDerivAt (heatProfilePoly p)
      (heatProfilePoly
        (Polynomial.X ^ 2 * (p - Polynomial.derivative p) -
          Polynomial.C (1 / 2 : ℝ) * Polynomial.X * p) s) s := by
  let q : ℝ[X] :=
    Polynomial.X ^ 2 * (p - Polynomial.derivative p) - Polynomial.C (1 / 2 : ℝ) * Polynomial.X * p
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hq0 : heatProfilePoly q s = 0 := by simp [heatProfilePoly, hs.le]
    rw [hq0]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with t ht
    simp [heatProfilePoly, ht.le]
  · have hq0 : heatProfilePoly q 0 = 0 := by simp [heatProfilePoly]
    have hp0 : heatProfilePoly p 0 = 0 := by simp [heatProfilePoly]
    rw [hq0, hasDerivAt_iff_tendsto_slope]
    have h_eq : ∀ t : ℝ, t ≠ 0 →
        slope (heatProfilePoly p) 0 t = heatProfilePoly (Polynomial.X * p) t := by
      intro t _
      simp only [slope_def_field, hp0, sub_zero]
      by_cases ht0 : t ≤ 0
      · simp [heatProfilePoly, ht0]
      · simp only [heatProfilePoly, ht0, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_X,
          div_eq_inv_mul]
        ring
    refine ((heatProfilePoly_tendsto_zero (Polynomial.X * p)).mono_left nhdsWithin_le_nhds).congr'
      ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h_eq t ht).symm
  · have hp_d : HasDerivAt (fun t ↦ p.eval t⁻¹)
        (-(Polynomial.derivative p).eval s⁻¹ * s⁻¹ ^ 2) s := by
      have hd := (p.hasDerivAt s⁻¹).comp s (hasDerivAt_inv hs.ne')
      refine hd.congr_deriv ?_
      rw [inv_pow]
      ring
    have hsqrt_d : HasDerivAt (fun t ↦ (Real.sqrt t)⁻¹)
        (-(1 / 2 : ℝ) * s⁻¹ * (Real.sqrt s)⁻¹) s := by
      have hd := (Real.hasDerivAt_sqrt hs.ne').inv (Real.sqrt_ne_zero'.mpr hs)
      refine hd.congr_deriv ?_
      have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
      have hsn : s ≠ 0 := hs.ne'
      have hsrn : Real.sqrt s ≠ 0 := Real.sqrt_ne_zero'.mpr hs
      field_simp [hsn, hsrn]
      rw [hsq]
    have hexp_d : HasDerivAt (fun t ↦ Real.exp (-t⁻¹)) (Real.exp (-s⁻¹) * s⁻¹ ^ 2) s := by
      have hd := (hasDerivAt_inv hs.ne').neg.exp
      refine hd.congr_deriv ?_
      simp [inv_pow]
    have hprod := (hp_d.mul hsqrt_d).mul hexp_d
    refine (hprod.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hs] with t ht
      simp [heatProfilePoly, not_le.mpr ht]
    · dsimp only [Pi.mul_apply, q]
      simp only [heatProfilePoly, not_le.mpr hs, ↓reduceIte, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      ring

private lemma heatProfilePoly_contDiff (p : ℝ[X]) :
    ContDiff ℝ ∞ (heatProfilePoly p) := by
  rw [contDiff_infty]
  intro m
  induction m generalizing p with
  | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun s ↦ (heatProfilePoly_hasDerivAt p s).continuousAt
  | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun s ↦ (heatProfilePoly_hasDerivAt p s).differentiableAt, by simp, ?_⟩
      have hderiv : deriv (heatProfilePoly p) =
          heatProfilePoly
            (Polynomial.X ^ 2 * (p - Polynomial.derivative p) -
              Polynomial.C (1 / 2 : ℝ) * Polynomial.X * p) := by
        ext s
        exact (heatProfilePoly_hasDerivAt p s).deriv
      rw [hderiv]
      exact ih _

private lemma heatProfile_contDiff : ContDiff ℝ ∞ heatProfile :=
  heatProfilePoly_contDiff 1

private def heatPhi (t z : ℝ) : ℝ :=
  if t ≤ 0 then 0 else (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * t))

private lemma heatPhi_of_nonpos {t z : ℝ} (ht : t ≤ 0) : heatPhi t z = 0 := by
  simp [heatPhi, ht]

private lemma heatPhi_pos {t z : ℝ} (ht : 0 < t) : 0 < heatPhi t z := by
  simp only [heatPhi, not_le.mpr ht, ↓reduceIte]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

private lemma heatPhi_eq_profile (t : ℝ) {z : ℝ} (hz : 0 < z) :
    heatPhi t z = (Real.sqrt Real.pi * z)⁻¹ * heatProfile (4 * t / z ^ 2) := by
  by_cases ht : t ≤ 0
  · have hs : 4 * t / z ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht) (sq_nonneg z)
    rw [heatPhi_of_nonpos ht, heatProfile_of_nonpos hs, mul_zero]
  · have htpos : 0 < t := lt_of_not_ge ht
    have hspos : 0 < 4 * t / z ^ 2 := div_pos (by positivity) (sq_pos_of_pos hz)
    simp only [heatPhi, ht, ↓reduceIte, heatProfile, heatProfilePoly, not_le.mpr hspos,
      Polynomial.eval_one, one_mul]
    have hrpow : (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (4 * Real.pi * t))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    have hsqrt_div : Real.sqrt (4 * t / z ^ 2) = Real.sqrt (4 * t) / z := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hz.le]
    have hsqrt_pi : Real.sqrt (4 * Real.pi * t) = Real.sqrt Real.pi * Real.sqrt (4 * t) := by
      rw [show 4 * Real.pi * t = Real.pi * (4 * t) by ring, Real.sqrt_mul Real.pi_pos.le]
    have hexp_arg : -(4 * t / z ^ 2)⁻¹ = -z ^ 2 / (4 * t) := by
      field_simp
    rw [hrpow, hsqrt_div, hsqrt_pi, hexp_arg]
    have h1 : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2 : Real.sqrt (4 * t) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have h3 : z ≠ 0 := hz.ne'
    field_simp [h1, h2, h3]

private lemma heatPhi_contDiffOn :
    ContDiffOn ℝ ∞ (Function.uncurry heatPhi) (univ ×ˢ Ioi 0) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (Real.sqrt Real.pi * p.2)⁻¹) (univ ×ˢ Ioi 0) :=
    (contDiff_const.mul contDiff_snd).contDiffOn.inv fun _ hp ↦
      mul_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos) hp.2.ne'
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 4 * p.1 / p.2 ^ 2) (univ ×ˢ Ioi 0) :=
    (contDiff_const.mul contDiff_fst).contDiffOn.div (contDiff_snd.pow 2).contDiffOn
      fun _ hp ↦ pow_ne_zero 2 hp.2.ne'
  have h3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ heatProfile (4 * p.1 / p.2 ^ 2)) (univ ×ˢ Ioi 0) :=
    heatProfile_contDiff.comp_contDiffOn h2
  exact (h1.mul h3).congr fun p hp ↦ heatPhi_eq_profile p.1 hp.2

private lemma heatPhi_hasDerivAt_t {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun τ ↦ heatPhi τ z) ((z ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatPhi t z) t := by
  have hc_pos : 0 < 4 * Real.pi := by positivity
  have heq : ∀ τ ∈ Ioi (0 : ℝ), heatPhi τ z =
      (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt τ)⁻¹ * Real.exp (-z ^ 2 / (4 * τ)) := by
    intro τ hτ
    have hτ' : ¬ τ ≤ 0 := not_le.mpr hτ
    simp only [heatPhi, hτ', ↓reduceIte]
    rw [Real.rpow_neg (mul_nonneg hc_pos.le hτ.le), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hc_pos.le, mul_inv]
  have hsqrt_d : HasDerivAt (fun τ ↦ (Real.sqrt τ)⁻¹)
      (-(1 / (2 * Real.sqrt t)) / Real.sqrt t ^ 2) t :=
    (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_ne_zero'.mpr ht)
  have hexp_arg : HasDerivAt (fun τ ↦ -z ^ 2 / (4 * τ)) (z ^ 2 / (4 * t ^ 2)) t := by
    have hd := (hasDerivAt_inv ht.ne').const_mul (-z ^ 2 / 4)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by ring)).congr_deriv ?_
    ring
  have hprod := (hsqrt_d.const_mul (Real.sqrt (4 * Real.pi))⁻¹).mul hexp_arg.exp
  refine (hprod.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact heq τ hτ
  · rw [heq t ht]
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have htn : t ≠ 0 := ht.ne'
    have hsrtn : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
    have hsrpn : Real.sqrt (4 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr hc_pos
    field_simp [htn, hsrtn, hsrpn]
    rw [hsq]
    ring

private lemma heatPhi_hasDerivAt_z {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun y ↦ heatPhi t y) (-z / (2 * t) * heatPhi t z) z := by
  have heq : ∀ y : ℝ, heatPhi t y =
      (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-y ^ 2 / (4 * t)) := fun y ↦ by
    simp [heatPhi, not_le.mpr ht]
  have harg : HasDerivAt (fun y ↦ -y ^ 2 / (4 * t)) (-z / (2 * t)) z := by
    have hd := (hasDerivAt_pow 2 z).neg.mul_const (1 / (4 * t))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp; ring)).congr_deriv ?_
    have htn : t ≠ 0 := ht.ne'
    field_simp [htn]
    ring
  have hd := harg.exp.const_mul ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ heq y)).congr_deriv ?_
  rw [heq z]
  ring

private lemma heatPhi_hasDerivAt_zz {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun w ↦ heatPhi t w) y)
      ((z ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatPhi t z) z := by
  have heq : ∀ y : ℝ, deriv (fun w ↦ heatPhi t w) y = -y / (2 * t) * heatPhi t y := fun y ↦
    (heatPhi_hasDerivAt_z ht y).deriv
  have hlin : HasDerivAt (fun y ↦ -y / (2 * t)) (-(1 / (2 * t))) z := by
    have hd := (hasDerivAt_id z).neg.mul_const (1 / (2 * t))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp; ring)).congr_deriv ?_
    ring
  have hprod := hlin.mul (heatPhi_hasDerivAt_z ht z)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ heq y)).congr_deriv ?_
  have htn : t ≠ 0 := ht.ne'
  field_simp [htn]
  ring

end HeatKernelWitness

/-! ### 2. Open `C^∞` Bridge to `IsC12On`, `iteratedTimeDeriv`, and `transformOp` -/

section OpenSmoothBridge

private def part1 (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderiv ℝ F p (1, 0)

private def part2 (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderiv ℝ F p (0, 1)

private lemma contDiffOn_part1 {F : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (part1 F) U := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ F) U :=
    ((contDiffOn_infty_iff_fderivWithin hU.uniqueDiffOn).mp hF).2.congr
      fun _ hp ↦ (fderivWithin_of_isOpen hU hp).symm
  exact (ContinuousLinearMap.apply ℝ ℂ (1, 0)).contDiff.comp_contDiffOn hf

private lemma contDiffOn_part2 {F : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (part2 F) U := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ F) U :=
    ((contDiffOn_infty_iff_fderivWithin hU.uniqueDiffOn).mp hF).2.congr
      fun _ hp ↦ (fderivWithin_of_isOpen hU hp).symm
  exact (ContinuousLinearMap.apply ℝ ℂ (0, 1)).contDiff.comp_contDiffOn hf

private lemma hasDerivAt_t_of_contDiffOn {F : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {t x : ℝ} (htx : (t, x) ∈ U) :
    HasDerivAt (fun τ ↦ F (τ, x)) (part1 F (t, x)) t := by
  have hFd : HasFDerivAt F (fderiv ℝ F (t, x)) (t, x) :=
    ((hF.contDiffAt (hU.mem_nhds htx)).differentiableAt (by simp)).hasFDerivAt
  exact hFd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private lemma hasDerivAt_x_of_contDiffOn {F : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {t x : ℝ} (htx : (t, x) ∈ U) :
    HasDerivAt (fun y ↦ F (t, y)) (part2 F (t, x)) x := by
  have hFd : HasFDerivAt F (fderiv ℝ F (t, x)) (t, x) :=
    ((hF.contDiffAt (hU.mem_nhds htx)).differentiableAt (by simp)).hasFDerivAt
  exact hFd.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

private lemma open_smooth_isC12On {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : Icc 0 T ×ˢ Icc 0 ℓ ⊆ U)
    {F : ℝ × ℝ → ℂ} (hF : ContDiffOn ℝ ∞ F U) :
    let u : ℝ → ℝ → ℂ := fun t x ↦ F (t, x)
    IsC12On T ℓ u ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dt T u t x = part1 F (t, x)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dx ℓ u t x = part2 F (t, x)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dxx ℓ u t x = part2 (part2 F) (t, x)) := by
  intro u
  have hP1 : ContDiffOn ℝ ∞ (part1 F) U := contDiffOn_part1 hU hF
  have hP2 : ContDiffOn ℝ ∞ (part2 F) U := contDiffOn_part2 hU hF
  have hP22 : ContDiffOn ℝ ∞ (part2 (part2 F)) U := contDiffOn_part2 hU hP2
  have hdt : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dt T u t x = part1 F (t, x) := fun t ht x hx ↦ by
    rw [dt_def]
    exact (hasDerivAt_t_of_contDiffOn hU hF (hsub ⟨ht, hx⟩)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hT t ht)
  have hdx : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dx ℓ u t x = part2 F (t, x) := fun t ht x hx ↦ by
    rw [dx_def]
    exact (hasDerivAt_x_of_contDiffOn hU hF (hsub ⟨ht, hx⟩)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hℓ x hx)
  have hdxx : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dxx ℓ u t x = part2 (part2 F) (t, x) :=
    fun t ht x hx ↦ by
      rw [dxx_def, derivWithin_congr (fun y hy ↦ hdx t ht y hy) (hdx t ht x hx)]
      exact (hasDerivAt_x_of_contDiffOn hU hP2 (hsub ⟨ht, hx⟩)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hℓ x hx)
  refine ⟨isC12On_iff.mpr ⟨hF.continuousOn.mono hsub, ?_, ?_, ?_, ?_, ?_, ?_⟩, hdt, hdx, hdxx⟩
  · exact fun x hx t ht ↦
      (hasDerivAt_t_of_contDiffOn hU hF (hsub ⟨ht, hx⟩)).differentiableAt.differentiableWithinAt
  · exact fun t ht x hx ↦
      (hasDerivAt_x_of_contDiffOn hU hF (hsub ⟨ht, hx⟩)).differentiableAt.differentiableWithinAt
  · intro t ht
    have hd : DifferentiableOn ℝ (fun x ↦ part2 F (t, x)) (Icc 0 ℓ) := fun x hx ↦
      (hasDerivAt_x_of_contDiffOn hU hP2 (hsub ⟨ht, hx⟩)).differentiableAt.differentiableWithinAt
    exact hd.congr fun x hx ↦ hdx t ht x hx
  · exact (hP1.continuousOn.mono hsub).congr fun p hp ↦ hdt p.1 hp.1 p.2 hp.2
  · exact (hP2.continuousOn.mono hsub).congr fun p hp ↦ hdx p.1 hp.1 p.2 hp.2
  · exact (hP22.continuousOn.mono hsub).congr fun p hp ↦ hdxx p.1 hp.1 p.2 hp.2

private lemma open_smooth_iteratedTimeDeriv {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : Icc 0 T ×ˢ Icc 0 ℓ ⊆ U)
    {F : ℝ × ℝ → ℂ} (hF : ContDiffOn ℝ ∞ F U) :
    let u : ℝ → ℝ → ℂ := fun t x ↦ F (t, x)
    (∀ j : ℕ, ContDiffOn ℝ ∞ (part1^[j] F) U) ∧
    (∀ j : ℕ, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      iteratedTimeDeriv T j u t x = part1^[j] F (t, x)) ∧
    (∀ j : ℕ, IsC12On T ℓ (iteratedTimeDeriv T j u)) := by
  intro u
  have hCD : ∀ j : ℕ, ContDiffOn ℝ ∞ (part1^[j] F) U := by
    intro j
    induction j with
    | zero => exact hF
    | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact contDiffOn_part1 hU ih
  have heq : ∀ j : ℕ, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      iteratedTimeDeriv T j u t x = part1^[j] F (t, x) := by
    intro j
    induction j with
    | zero => intro t _ x _; rw [iteratedTimeDeriv_zero]; rfl
    | succ j ih =>
        intro t ht x hx
        rw [iteratedTimeDeriv_succ, dt_congr_Icc (fun τ hτ y hy ↦ ih τ hτ y hy) ht hx,
          (open_smooth_isC12On hT hℓ hU hsub (hCD j)).2.1 t ht x hx,
          Function.iterate_succ_apply']
  have hc12 : ∀ j : ℕ, IsC12On T ℓ (iteratedTimeDeriv T j u) := fun j ↦
    (open_smooth_isC12On hT hℓ hU hsub (hCD j)).1.of_eqOn
      fun t ht x hx ↦ (heq j t ht x hx).symm
  exact ⟨hCD, heq, hc12⟩

private lemma open_smooth_part1_iter_zero_of_nonpos {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ × ℝ → ℂ} (hCD : ∀ j : ℕ, ContDiffOn ℝ ∞ (part1^[j] F) U)
    (hzero : ∀ p ∈ U, p.1 ≤ 0 → F p = 0) :
    ∀ j : ℕ, ∀ p ∈ U, p.1 ≤ 0 → part1^[j] F p = 0 := by
  have hlt : ∀ j : ℕ, ∀ p ∈ U, p.1 < 0 → part1^[j] F p = 0 := by
    intro j
    induction j with
    | zero => intro p hp hp1; exact hzero p hp hp1.le
    | succ j ih =>
        intro p hp hp1
        rw [Function.iterate_succ_apply']
        have hp_lt : (fun τ : ℝ ↦ (τ, p.2)) ⁻¹' U ∩ Iio 0 ∈ 𝓝 p.1 :=
          Filter.inter_mem ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
            (hU.mem_nhds hp)) (Iio_mem_nhds hp1)
        have hd := hasDerivAt_t_of_contDiffOn hU (hCD j) hp
        have hconst : HasDerivAt (fun _ : ℝ ↦ (0 : ℂ)) 0 p.1 := hasDerivAt_const p.1 0
        have hev : (fun τ ↦ part1^[j] F (τ, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℂ) := by
          filter_upwards [hp_lt] with τ hτ
          exact ih (τ, p.2) hτ.1 hτ.2
        exact (hd.congr_of_eventuallyEq hev.symm).unique hconst
  intro j p hp hp1
  rcases lt_or_eq_of_le hp1 with hp1' | hp1'
  · exact hlt j p hp hp1'
  · have hp0 : (0, p.2) ∈ U := hp1' ▸ hp
    have h_ev : ∀ᶠ t in 𝓝[<] (0 : ℝ), part1^[j] F (t, p.2) = 0 := by
      have hpre : ∀ᶠ t in 𝓝 (0 : ℝ), (t, p.2) ∈ U :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hp0)
      filter_upwards [hpre.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t htU ht0
      exact hlt j (t, p.2) htU ht0
    have hcont : ContinuousAt (fun t : ℝ ↦ part1^[j] F (t, p.2)) 0 :=
      ContinuousAt.comp (f := fun t : ℝ ↦ (t, p.2))
        ((hCD j).continuousOn.continuousAt (hU.mem_nhds hp0))
        (ContinuousAt.prodMk continuousAt_id continuousAt_const)
    have htend : Tendsto (fun t ↦ part1^[j] F (t, p.2)) (𝓝[<] 0) (𝓝 (part1^[j] F (0, p.2))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : part1^[j] F (0, p.2) = 0 :=
      tendsto_nhds_unique htend (tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm))
    have hp_eq : (0, p.2) = p := Prod.ext hp1'.symm rfl
    rwa [hp_eq] at h0

private lemma contDiffOn_of_iteratedTimeDeriv_isC12On {T ℓ : ℝ} (hT : 0 < T)
    {u : ℝ → ℝ → ℂ} {m : ℕ} (hu : ∀ j ≤ m, IsC12On T ℓ (iteratedTimeDeriv T j u))
    {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T) := by
  have hudiff := uniqueDiffOn_Icc hT
  have hk : ∀ k ≤ m,
      ContDiffOn ℝ k (fun t ↦ iteratedTimeDeriv T (m - k) u t x) (Icc 0 T) := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [Nat.cast_zero, contDiffOn_zero, Nat.sub_zero]
        exact (hu m le_rfl).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, hx⟩
    | succ k ih =>
        intro hk1
        have hkm : k ≤ m := Nat.le_of_succ_le hk1
        have hlt : m - (k + 1) < m := by omega
        have hle : m - (k + 1) ≤ m := hlt.le
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hudiff]
        refine ⟨(hu (m - (k + 1)) hle).differentiableOn_t hx, fun h ↦ False.elim (by simp at h), ?_⟩
        have hdw : ∀ t ∈ Icc 0 T,
            derivWithin (fun τ ↦ iteratedTimeDeriv T (m - (k + 1)) u τ x) (Icc 0 T) t =
              iteratedTimeDeriv T (m - k) u t x := fun t _ ↦ by
          have hsub : m - k = m - (k + 1) + 1 := by omega
          rw [hsub, iteratedTimeDeriv_succ, dt_def]
        exact (ih hkm).congr hdw
  simpa only [Nat.sub_self, iteratedTimeDeriv_zero] using hk m le_rfl

private lemma transformOp_iteratedTimeDeriv_isC12On {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin 1) (Fin 1) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {u : ℝ → ℝ → ℂ} (hu : ∀ j : ℕ, IsC12On T ℓ (iteratedTimeDeriv T j u)) :
    let K := goursatKernel ℓ P Q
    let uTilde : ℝ → ℝ → ℂ := fun t x ↦ transformOp K (toVec1 u) t x 0
    (∀ j : ℕ, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      iteratedTimeDeriv T j uTilde t x =
        transformOp K (toVec1 (iteratedTimeDeriv T j u)) t x 0) ∧
    (∀ j : ℕ, IsC12On T ℓ (iteratedTimeDeriv T j uTilde)) := by
  intro K uTilde
  let V : ℝ → ℝ → (Fin 1 → ℂ) := transformOp K (toVec1 u)
  have hV : ∀ j : ℕ,
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
        iteratedTimeDeriv T j V t x = transformOp K (toVec1 (iteratedTimeDeriv T j u)) t x) ∧
      IsC12On T ℓ (iteratedTimeDeriv T j V) := by
    intro j
    induction j with
    | zero =>
        refine ⟨fun t _ x _ ↦ ?_, ?_⟩
        · rw [iteratedTimeDeriv_zero, iteratedTimeDeriv_zero]
        · exact (isC12On_transformOp_of_goursatKernel hT hℓ hP hQ (hu 0).toVec1).1.of_eqOn
            fun t _ x _ ↦ by rw [iteratedTimeDeriv_zero, iteratedTimeDeriv_zero]
    | succ j ih =>
        obtain ⟨ih_eq, _⟩ := ih
        have hdt_vec : ∀ w : ℝ → ℝ → ℂ, IsC12On T ℓ w →
            ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
              dt T (toVec1 w) t x = toVec1 (dt T w) t x := fun w hw t ht x hx ↦ by
          ext i
          have hpi : ∀ a : Fin 1, IsC12On T ℓ (fun τ y ↦ toVec1 w τ y a) :=
            isC12On_pi_iff.mp hw.toVec1
          rw [IsC12On.dt_apply hpi ht hx i, toVec1_apply]
          exact dt_congr_Icc (fun _ _ _ _ ↦ toVec1_apply _ _ _ _) ht hx
        have heq : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
            iteratedTimeDeriv T (j + 1) V t x =
              transformOp K (toVec1 (iteratedTimeDeriv T (j + 1) u)) t x := by
          intro t ht x hx
          rw [iteratedTimeDeriv_succ, dt_congr_Icc ih_eq ht hx]
          have htr :=
            (isC12On_transformOp_of_goursatKernel hT hℓ hP hQ (hu j).toVec1).2.1 t ht x hx
          rw [htr, transformOp_apply, iteratedTimeDeriv_succ, hdt_vec _ (hu j) t ht x hx]
          congr 1
          refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [uIcc_of_le hx.1] at hy
          rw [hdt_vec _ (hu j) t ht y ⟨hy.1, hy.2.trans hx.2⟩]
        have hc12 : IsC12On T ℓ (iteratedTimeDeriv T (j + 1) V) :=
          (isC12On_transformOp_of_goursatKernel hT hℓ hP hQ (hu (j + 1)).toVec1).1.of_eqOn
            fun t ht x hx ↦ (heq t ht x hx).symm
        exact ⟨heq, hc12⟩
  have huT_eq : ∀ j : ℕ, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      iteratedTimeDeriv T j uTilde t x = iteratedTimeDeriv T j V t x 0 := by
    intro j
    induction j with
    | zero => intro t _ x _; rw [iteratedTimeDeriv_zero, iteratedTimeDeriv_zero]
    | succ j ih =>
        intro t ht x hx
        rw [iteratedTimeDeriv_succ, dt_congr_Icc ih ht hx]
        have hpi : ∀ i : Fin 1, IsC12On T ℓ (fun τ y ↦ iteratedTimeDeriv T j V τ y i) :=
          isC12On_pi_iff.mp (hV j).2
        rw [← IsC12On.dt_apply hpi ht hx 0, ← iteratedTimeDeriv_succ]
  have heq : ∀ j : ℕ, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      iteratedTimeDeriv T j uTilde t x =
        transformOp K (toVec1 (iteratedTimeDeriv T j u)) t x 0 := fun j t ht x hx ↦ by
    rw [huT_eq j t ht x hx, (hV j).1 t ht x hx]
  have hc12 : ∀ j : ℕ, IsC12On T ℓ (iteratedTimeDeriv T j uTilde) := fun j ↦
    (isC12On_pi_iff.mp (hV j).2 0).of_eqOn fun t ht x hx ↦ (huT_eq j t ht x hx).symm
  exact ⟨heq, hc12⟩

end OpenSmoothBridge

/-! ### 3. Reflected Heat-Kernel Counterexample and Consistency Theorems -/

section Counterexamples

private lemma reflection_witness_properties {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) :
    let P : ℝ → ℂ := 0
    let Q : ℝ → ℂ := fun _ ↦ 1
    let u : ℝ → ℝ → ℂ := fun t x ↦
      ((heatPhi t (2 * ℓ - x) + heatPhi t (2 * ℓ + x) : ℝ) : ℂ)
    let K := goursatKernel ℓ (toScalarMatrix P) (toScalarMatrix Q)
    let uTilde : ℝ → ℝ → ℂ := fun t x ↦ transformOp K (toVec1 u) t x 0
    (∀ m : ℕ, IsC12On T ℓ (iteratedTimeDeriv T m u)) ∧
    (∀ m : ℕ, IsC12On T ℓ (iteratedTimeDeriv T m uTilde)) ∧
    (∀ m : ℕ, ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T)) ∧
    (∀ m : ℕ, ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ uTilde t x) (Icc 0 T)) ∧
    (∀ j : ℕ, ∀ x ∈ Icc 0 ℓ, iteratedTimeDeriv T j u 0 x = 0) ∧
    (∀ j : ℕ, ∀ x ∈ Icc 0 ℓ, iteratedTimeDeriv T j uTilde 0 x = 0) ∧
    (∀ t ∈ Ioo 0 T, 0 < (u t ℓ).re) ∧
    (∀ t ∈ Icc 0 T, (u t ℓ).im = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp 1 T ℓ P u t x = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp 1 T ℓ Q uTilde t x = 0) ∧
    (∀ x ∈ Icc 0 ℓ, u 0 x = 0) ∧ (∀ x ∈ Icc 0 ℓ, uTilde 0 x = 0) ∧
    (∀ t ∈ Icc 0 T, dx ℓ u t 0 = 0) ∧ (∀ t ∈ Icc 0 T, dx ℓ uTilde t 0 = 0) ∧
    (∀ t ∈ Icc 0 T, u t 0 = uTilde t 0) := by
  intro P Q u K uTilde
  let U : Set (ℝ × ℝ) := univ ×ˢ Ioo (-ℓ) (2 * ℓ)
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hsub : Icc 0 T ×ˢ Icc 0 ℓ ⊆ U := fun p hp ↦
    ⟨trivial, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  let F : ℝ × ℝ → ℂ := fun p ↦ ((heatPhi p.1 (2 * ℓ - p.2) + heatPhi p.1 (2 * ℓ + p.2) : ℝ) : ℂ)
  have hF_cd : ContDiffOn ℝ ∞ F U := by
    have hmap1 : MapsTo (fun p : ℝ × ℝ ↦ (p.1, 2 * ℓ - p.2)) U (univ ×ˢ Ioi 0) :=
      fun p (hp : p ∈ univ ×ˢ Ioo (-ℓ) (2 * ℓ)) ↦ ⟨trivial, sub_pos.mpr hp.2.2⟩
    have hmap2 : MapsTo (fun p : ℝ × ℝ ↦ (p.1, 2 * ℓ + p.2)) U (univ ×ˢ Ioi 0) :=
      fun p (hp : p ∈ univ ×ˢ Ioo (-ℓ) (2 * ℓ)) ↦
        ⟨trivial, show (0 : ℝ) < 2 * ℓ + p.2 by linarith [hp.2.1]⟩
    have hf1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ heatPhi p.1 (2 * ℓ - p.2)) U :=
      heatPhi_contDiffOn.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn
        hmap1
    have hf2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ heatPhi p.1 (2 * ℓ + p.2)) U :=
      heatPhi_contDiffOn.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn
        hmap2
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hf1.add hf2)
  obtain ⟨hCD, hu_iter_eq, hu_c12⟩ := open_smooth_iteratedTimeDeriv hT hℓ hU hsub hF_cd
  have hu0 : IsC12On T ℓ u := by simpa only [iteratedTimeDeriv_zero] using hu_c12 0
  have hF_nonpos : ∀ p ∈ U, p.1 ≤ 0 → F p = 0 := fun p _ hp1 ↦ by
    simp [F, heatPhi_of_nonpos hp1]
  have hu_iter_zero : ∀ j : ℕ, ∀ x ∈ Icc 0 ℓ, iteratedTimeDeriv T j u 0 x = 0 := by
    intro j x hx
    rw [hu_iter_eq j 0 (left_mem_Icc.mpr hT.le) x hx]
    exact open_smooth_part1_iter_zero_of_nonpos hU hCD hF_nonpos j (0, x)
      (hsub ⟨left_mem_Icc.mpr hT.le, hx⟩) le_rfl
  have hPm : IsC1MatrixOn ℓ (toScalarMatrix P) :=
    (isC1MatrixOn_def ℓ _).mpr fun _ _ ↦ by
      simpa only [toScalarMatrix_apply, P, Pi.zero_apply] using (contDiffOn_const (c := (0 : ℂ)))
  have hQm : IsC1MatrixOn ℓ (toScalarMatrix Q) :=
    (isC1MatrixOn_def ℓ _).mpr fun _ _ ↦ by
      simpa only [toScalarMatrix_apply] using (contDiffOn_const (c := (1 : ℂ)))
  obtain ⟨huT_eq, huT_c12⟩ := transformOp_iteratedTimeDeriv_isC12On hT hℓ hPm hQm hu_c12
  have huT0 : IsC12On T ℓ uTilde := by simpa only [iteratedTimeDeriv_zero] using huT_c12 0
  have huT_zero : ∀ j : ℕ, ∀ x ∈ Icc 0 ℓ, iteratedTimeDeriv T j uTilde 0 x = 0 := by
    intro j x hx
    rw [huT_eq j 0 (left_mem_Icc.mpr hT.le) x hx, transformOp_apply, Pi.add_apply, toVec1_apply,
      hu_iter_zero j x hx, zero_add]
    have hint : ∫ y in (0 : ℝ)..x, K x y *ᵥ toVec1 (iteratedTimeDeriv T j u) 0 y =
        ∫ _y in (0 : ℝ)..x, (0 : Fin 1 → ℂ) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hx.1] at hy
      have hy0 : toVec1 (iteratedTimeDeriv T j u) 0 y = 0 := by
        ext _; simp [hu_iter_zero j y ⟨hy.1, hy.2.trans hx.2⟩]
      rw [hy0, Matrix.mulVec_zero]
    rw [hint, intervalIntegral.integral_zero, Pi.zero_apply]
  have hu_neu : ∀ t ∈ Icc 0 T, dx ℓ u t 0 = 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · have hslice : ∀ y ∈ Icc 0 ℓ, u 0 y = 0 := fun y _ ↦ by simp [u, heatPhi_of_nonpos le_rfl]
      rw [dx_def, derivWithin_congr (fun y hy ↦ hslice y hy) (hslice 0 (left_mem_Icc.mpr hℓ.le))]
      simp
    · have h1 : HasDerivAt (fun y ↦ heatPhi t (2 * ℓ - y))
          (-deriv (fun w ↦ heatPhi t w) (2 * ℓ)) 0 :=
        ((heatPhi_hasDerivAt_z htpos (2 * ℓ)).comp_of_eq 0
          ((hasDerivAt_id 0).const_sub (2 * ℓ)) (sub_zero _).symm).congr_deriv
            (by rw [(heatPhi_hasDerivAt_z htpos (2 * ℓ)).deriv]; ring)
      have h2 : HasDerivAt (fun y ↦ heatPhi t (2 * ℓ + y))
          (deriv (fun w ↦ heatPhi t w) (2 * ℓ)) 0 :=
        ((heatPhi_hasDerivAt_z htpos (2 * ℓ)).comp_of_eq 0
          ((hasDerivAt_id 0).const_add (2 * ℓ)) (add_zero _).symm).congr_deriv
            (by rw [(heatPhi_hasDerivAt_z htpos (2 * ℓ)).deriv]; ring)
      have hsum : HasDerivAt (fun y ↦ heatPhi t (2 * ℓ - y) + heatPhi t (2 * ℓ + y)) 0 0 :=
        ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (neg_add_cancel _)
      have hc : HasDerivAt (fun y ↦ u t y) 0 0 :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hsum).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      rw [dx_def]
      exact hc.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hℓ 0 (left_mem_Icc.mpr hℓ.le))
  have hu_pde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp 1 T ℓ P u t x = 0 := by
    intro t ht x hx
    have htI := Ioo_subset_Icc_self ht
    have hxI := Ioo_subset_Icc_self hx
    let rhsReal : ℝ :=
      ((2 * ℓ - x) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatPhi t (2 * ℓ - x) +
        ((2 * ℓ + x) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatPhi t (2 * ℓ + x)
    have hdt_real : HasDerivAt (fun τ ↦ heatPhi τ (2 * ℓ - x) + heatPhi τ (2 * ℓ + x))
        rhsReal t :=
      ((heatPhi_hasDerivAt_t ht.1 (2 * ℓ - x)).add
        (heatPhi_hasDerivAt_t ht.1 (2 * ℓ + x))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
    have hdt_c : HasDerivAt (fun τ ↦ u τ x) (rhsReal : ℂ) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hdt_real).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hdt_val : dt T u t x = (rhsReal : ℂ) := by
      rw [dt_def]
      exact hdt_c.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t htI)
    have hdx_all : ∀ y : ℝ, HasDerivAt (fun s ↦ u t s)
        (((-deriv (fun w ↦ heatPhi t w) (2 * ℓ - y) +
          deriv (fun w ↦ heatPhi t w) (2 * ℓ + y) : ℝ)) : ℂ) y := fun y ↦ by
      have hd1 : HasDerivAt (fun s ↦ heatPhi t (2 * ℓ - s))
          (-deriv (fun w ↦ heatPhi t w) (2 * ℓ - y)) y :=
        ((heatPhi_hasDerivAt_z ht.1 (2 * ℓ - y)).comp y
          ((hasDerivAt_id y).const_sub (2 * ℓ))).congr_deriv
            (by rw [(heatPhi_hasDerivAt_z ht.1 (2 * ℓ - y)).deriv]; ring)
      have hd2 : HasDerivAt (fun s ↦ heatPhi t (2 * ℓ + s))
          (deriv (fun w ↦ heatPhi t w) (2 * ℓ + y)) y :=
        ((heatPhi_hasDerivAt_z ht.1 (2 * ℓ + y)).comp y
          ((hasDerivAt_id y).const_add (2 * ℓ))).congr_deriv
            (by rw [(heatPhi_hasDerivAt_z ht.1 (2 * ℓ + y)).deriv]; ring)
      have hsum := (hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hsum).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hdx_val : ∀ y ∈ Icc 0 ℓ, dx ℓ u t y =
        (((-deriv (fun w ↦ heatPhi t w) (2 * ℓ - y) +
          deriv (fun w ↦ heatPhi t w) (2 * ℓ + y) : ℝ)) : ℂ) := fun y hy ↦ by
      rw [dx_def]
      exact (hdx_all y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hℓ y hy)
    have hdxx_real : HasDerivAt
        (fun y ↦ -deriv (fun w ↦ heatPhi t w) (2 * ℓ - y) +
          deriv (fun w ↦ heatPhi t w) (2 * ℓ + y))
        rhsReal x := by
      have hd1 : HasDerivAt (fun y ↦ -deriv (fun w ↦ heatPhi t w) (2 * ℓ - y))
          (((2 * ℓ - x) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatPhi t (2 * ℓ - x)) x :=
        ((heatPhi_hasDerivAt_zz ht.1 (2 * ℓ - x)).comp x
          ((hasDerivAt_id x).const_sub (2 * ℓ))).neg.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun y ↦ deriv (fun w ↦ heatPhi t w) (2 * ℓ + y))
          (((2 * ℓ + x) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatPhi t (2 * ℓ + x)) x :=
        ((heatPhi_hasDerivAt_zz ht.1 (2 * ℓ + x)).comp x
          ((hasDerivAt_id x).const_add (2 * ℓ))).congr_deriv (by ring)
      exact (hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hdxx_c : HasDerivAt
        (fun y ↦ (((-deriv (fun w ↦ heatPhi t w) (2 * ℓ - y) +
          deriv (fun w ↦ heatPhi t w) (2 * ℓ + y) : ℝ)) : ℂ))
        (rhsReal : ℂ) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdxx_real).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hdxx_val : dxx ℓ u t x = (rhsReal : ℂ) := by
      rw [dxx_def, derivWithin_congr (fun y hy ↦ hdx_val y hy) (hdx_val x hxI)]
      exact hdxx_c.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hℓ x hxI)
    rw [scalarEvolutionOp_def, hdt_val, hdxx_val]
    simp [P]
  have hsol_vec : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      evolutionOp 1 T ℓ (toScalarMatrix P) (toVec1 u) t x = 0 := fun t ht x hx ↦ by
    ext i
    rw [evolutionOp_toVec1_eq hu0 (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx) i]
    exact hu_pde t ht x hx
  obtain ⟨hV_c12, huT_pde, _, huT_neu, huT_dir⟩ := lemma2_main hT hℓ hPm hQm hu0.toVec1 hsol_vec
  have hdx_vec : ∀ t ∈ Icc 0 T, dx ℓ (toVec1 u) t 0 = 0 := fun t ht ↦ by
    ext i
    rw [IsC12On.dx_apply (isC12On_pi_iff.mp hu0.toVec1) ht (left_mem_Icc.mpr hℓ.le) i]
    have hdx_congr : dx ℓ (fun τ y ↦ toVec1 u τ y i) t 0 = dx ℓ u t 0 :=
      dx_congr_Icc (fun _ _ _ _ ↦ toVec1_apply u _ _ i) ht (left_mem_Icc.mpr hℓ.le)
    rw [hdx_congr, hu_neu t ht]
    simp
  have huT_scalar_pde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      scalarEvolutionOp 1 T ℓ Q uTilde t x = 0 := fun t ht x hx ↦ by
    have hV0 := congrFun (huT_pde t ht x hx) 0
    rw [hdx_vec t (Ioo_subset_Icc_self ht), Matrix.mulVec_zero, neg_zero] at hV0
    have hvec_eq : toVec1 uTilde = transformOp K (toVec1 u) := by
      ext τ y i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [toVec1_apply]
    have hev := evolutionOp_toVec1_eq huT0 (Ioo_subset_Icc_self ht)
      (Ioo_subset_Icc_self hx) (σ := 1) (P := Q) 0
    rw [hvec_eq] at hev
    exact hev.symm.trans hV0
  refine ⟨hu_c12, huT_c12,
    fun m x hx ↦ contDiffOn_of_iteratedTimeDeriv_isC12On hT (fun j _ ↦ hu_c12 j) hx,
    fun m x hx ↦ contDiffOn_of_iteratedTimeDeriv_isC12On hT (fun j _ ↦ huT_c12 j) hx,
    hu_iter_zero, huT_zero, ?_, ?_, hu_pde, huT_scalar_pde,
    fun x hx ↦ by simpa using hu_iter_zero 0 x hx,
    fun x hx ↦ by simpa using huT_zero 0 x hx,
    hu_neu, ?_, ?_⟩
  · intro t ht
    simp only [u, Complex.ofReal_re]
    exact add_pos (heatPhi_pos ht.1) (heatPhi_pos ht.1)
  · intro t _
    simp [u]
  · intro t ht
    have hV_pi : ∀ i : Fin 1, IsC12On T ℓ (fun τ y ↦ transformOp K (toVec1 u) τ y i) :=
      isC12On_pi_iff.mp hV_c12
    have hdx0 : dx ℓ uTilde t 0 = dx ℓ (transformOp K (toVec1 u)) t 0 0 :=
      (IsC12On.dx_apply hV_pi ht (left_mem_Icc.mpr hℓ.le) 0).symm
    rw [hdx0, huT_neu t ht, hdx_vec t ht, Pi.zero_apply]
  · intro t ht
    simpa only [toVec1_apply] using (congrFun (huT_dir t ht) 0).symm

/-- **Remark on zero initial values (`main.tex:590-615`)**: for any `T > 0` and `ℓ > 0`, the
reflected heat-kernel solution `u(t, x) = Φ(t, 2ℓ - x) + Φ(t, 2ℓ + x)` (`P = 0`) and its Goursat
transform `ũ = (I + K) u` (`Q = 1`) satisfy both evolution equations with zero initial data and
identically vanishing initial time derivatives `∂_t^j u(0, ·) = ∂_t^j ũ(0, ·) = 0` for all `j`,
`u(t, ℓ) > 0` on `(0, T)` (so `u ≠ 0`), identical Cauchy data at `x = 0` (`∂_x u(t, 0) =
∂_x ũ(t, 0) = 0`, `u(t, 0) = ũ(t, 0)`), yet `P ≠ Q` on `[0, ℓ / 2]`. -/
theorem zero_initial_counterexample_remark {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) :
    ∃ (P Q : ℝ → ℂ) (u uTilde : ℝ → ℝ → ℂ),
      ContDiffOn ℝ 1 P (Icc 0 ℓ) ∧ ContDiffOn ℝ 1 Q (Icc 0 ℓ) ∧
      (∀ x ∈ Icc 0 ℓ, (P x).im = 0) ∧ (∀ x ∈ Icc 0 ℓ, (Q x).im = 0) ∧
      IsC12On T ℓ u ∧ IsC12On T ℓ uTilde ∧
      (∀ m : ℕ, ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T)) ∧
      (∀ m : ℕ, ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ uTilde t x) (Icc 0 T)) ∧
      (∀ m : ℕ, IsC12On T ℓ (iteratedTimeDeriv T m u)) ∧
      (∀ m : ℕ, IsC12On T ℓ (iteratedTimeDeriv T m uTilde)) ∧
      (∀ j : ℕ, ∀ x ∈ Icc 0 ℓ, iteratedTimeDeriv T j u 0 x = 0) ∧
      (∀ j : ℕ, ∀ x ∈ Icc 0 ℓ, iteratedTimeDeriv T j uTilde 0 x = 0) ∧
      (∀ t ∈ Ioo 0 T, 0 < (u t ℓ).re) ∧
      (∀ t ∈ Icc 0 T, (u t ℓ).im = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp 1 T ℓ P u t x = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp 1 T ℓ Q uTilde t x = 0) ∧
      (∀ x ∈ Icc 0 ℓ, u 0 x = 0) ∧ (∀ x ∈ Icc 0 ℓ, uTilde 0 x = 0) ∧
      (∀ t ∈ Icc 0 T, dx ℓ u t 0 = 0) ∧ (∀ t ∈ Icc 0 T, dx ℓ uTilde t 0 = 0) ∧
      (∀ t ∈ Icc 0 T, u t 0 = uTilde t 0) ∧
      (∀ x ∈ Icc 0 (ℓ / 2), P x ≠ Q x) := by
  let P : ℝ → ℂ := 0
  let Q : ℝ → ℂ := fun _ ↦ 1
  let u : ℝ → ℝ → ℂ := fun t x ↦
    ((heatPhi t (2 * ℓ - x) + heatPhi t (2 * ℓ + x) : ℝ) : ℂ)
  let K := goursatKernel ℓ (toScalarMatrix P) (toScalarMatrix Q)
  let uTilde : ℝ → ℝ → ℂ := fun t x ↦ transformOp K (toVec1 u) t x 0
  obtain ⟨hu_c12, huT_c12, hu_t, huT_t, hu_iz, huT_iz, hu_pos, hu_im, hu_pde, huT_pde,
    hu_0, huT_0, hu_dx, huT_dx, hu_dir⟩ := reflection_witness_properties hT hℓ
  refine ⟨P, Q, u, uTilde, contDiffOn_const, contDiffOn_const, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    by simpa only [iteratedTimeDeriv_zero] using hu_c12 0,
    by simpa only [iteratedTimeDeriv_zero] using huT_c12 0,
    hu_t, huT_t, hu_c12, huT_c12, hu_iz, huT_iz, hu_pos, hu_im,
    hu_pde, huT_pde, hu_0, huT_0, hu_dx, huT_dx, hu_dir, fun x _ ↦ by simp [P, Q]⟩

/-- Nontrivial consistency of all standing hypotheses of `Theorem 4` (`\label{Moon1}`) excluding
`(1.14)` (`∂_t^m ∂_x u(0, 0) ≠ 0`): for any `T > 0`, `ℓ > 0`, and `m : ℕ`, there exist real
potentials `P ≠ Q` and a nonzero `C^{1,2}` solution `u` (`0 < (u t ℓ).re` on `(0, T)`) satisfying
every other hypothesis of `Moon1`. -/
theorem moon1_without_nonvanishing_consistent {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) (m : ℕ) :
    ∃ (σ : ℂ) (P Q : ℝ → ℂ) (u uTilde : ℝ → ℝ → ℂ),
      σ ≠ 0 ∧
      ContDiffOn ℝ 1 P (Icc 0 ℓ) ∧ ContDiffOn ℝ 1 Q (Icc 0 ℓ) ∧
      (∀ x ∈ Icc 0 ℓ, (P x).im = 0) ∧ (∀ x ∈ Icc 0 ℓ, (Q x).im = 0) ∧
      IsC12On T ℓ u ∧ IsC12On T ℓ uTilde ∧
      (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T)) ∧
      (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ uTilde t x) (Icc 0 T)) ∧
      IsC12On T ℓ (iteratedTimeDeriv T m u) ∧
      IsC12On T ℓ (iteratedTimeDeriv T m uTilde) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp σ T ℓ P u t x = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp σ T ℓ Q uTilde t x = 0) ∧
      (∀ x ∈ Ioo 0 ℓ, u 0 x = 0) ∧ (∀ x ∈ Ioo 0 ℓ, uTilde 0 x = 0) ∧
      (∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0) ∧
      (∀ t ∈ Ioo 0 T, dx ℓ u t 0 = dx ℓ uTilde t 0) ∧
      (∀ t ∈ Ioo 0 T, 0 < (u t ℓ).re) ∧
      (∀ x ∈ Icc 0 (ℓ / 2), P x ≠ Q x) := by
  obtain ⟨P, Q, u, uTilde, hP, hQ, hP_im, hQ_im, hu, huT, hu_t, huT_t, hu_m, huT_m, _, _,
    hu_pos, _, hu_pde, huT_pde, hu_0, huT_0, hu_dx, huT_dx, hu_dir, hPQ⟩ :=
    zero_initial_counterexample_remark hT hℓ
  refine ⟨1, P, Q, u, uTilde, one_ne_zero, hP, hQ, hP_im, hQ_im, hu, huT, hu_t m, huT_t m,
    hu_m m, huT_m m, hu_pde, huT_pde,
    fun x hx ↦ hu_0 x (Ioo_subset_Icc_self hx),
    fun x hx ↦ huT_0 x (Ioo_subset_Icc_self hx),
    fun t ht ↦ hu_dir t (Ioo_subset_Icc_self ht),
    fun t ht ↦ (hu_dx t (Ioo_subset_Icc_self ht)).trans
      (huT_dx t (Ioo_subset_Icc_self ht)).symm,
    hu_pos, hPQ⟩

/-- Nontrivial consistency of all standing hypotheses of `Corollary 5` (`\label{Moon3}`) excluding
`∂_t^m ∂_x u(0, 0) ≠ 0`, exhibited with `r = r̃ = 0`, `P = 0`, `Q = 1`, and the nonzero heat-kernel
reflection witness `u` (`0 < (u t ℓ).re` on `(0, T)`). -/
theorem moon3_without_nonvanishing_consistent {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) (m : ℕ) :
    ∃ (σ : ℂ) (r rTilde P Q : ℝ → ℂ) (u uTilde : ℝ → ℝ → ℂ),
      σ ≠ 0 ∧
      ContDiffOn ℝ 1 r (Icc 0 ℓ) ∧ ContDiffOn ℝ 1 rTilde (Icc 0 ℓ) ∧
      ContDiffOn ℝ 1 P (Icc 0 ℓ) ∧ ContDiffOn ℝ 1 Q (Icc 0 ℓ) ∧
      r 0 = rTilde 0 ∧
      IsC12On T ℓ u ∧ IsC12On T ℓ uTilde ∧
      (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T)) ∧
      (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ uTilde t x) (Icc 0 T)) ∧
      IsC12On T ℓ (iteratedTimeDeriv T m u) ∧
      IsC12On T ℓ (iteratedTimeDeriv T m uTilde) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
        σ * dt T u t x - dxx ℓ u t x + r x * dx ℓ u t x + P x * u t x = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
        σ * dt T uTilde t x - dxx ℓ uTilde t x + rTilde x * dx ℓ uTilde t x +
          Q x * uTilde t x = 0) ∧
      (∀ x ∈ Ioo 0 ℓ, u 0 x = 0) ∧ (∀ x ∈ Ioo 0 ℓ, uTilde 0 x = 0) ∧
      (∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0) ∧
      (∀ t ∈ Ioo 0 T, dx ℓ u t 0 = dx ℓ uTilde t 0) ∧
      (∀ t ∈ Ioo 0 T, 0 < (u t ℓ).re) ∧
      (∀ x ∈ Icc 0 (ℓ / 2),
        P x + (1 / 4 : ℂ) * r x ^ 2 - (1 / 2 : ℂ) * derivWithin r (Icc 0 ℓ) x ≠
          Q x + (1 / 4 : ℂ) * rTilde x ^ 2 - (1 / 2 : ℂ) * derivWithin rTilde (Icc 0 ℓ) x) := by
  obtain ⟨P, Q, u, uTilde, hP, hQ, _, _, hu, huT, hu_t, huT_t, hu_m, huT_m, _, _,
    hu_pos, _, hu_pde, huT_pde, hu_0, huT_0, hu_dx, huT_dx, hu_dir, hPQ⟩ :=
    zero_initial_counterexample_remark hT hℓ
  refine ⟨1, 0, 0, P, Q, u, uTilde, one_ne_zero, contDiffOn_const, contDiffOn_const, hP, hQ, rfl,
    hu, huT, hu_t m, huT_t m, hu_m m, huT_m m, ?_, ?_,
    fun x hx ↦ hu_0 x (Ioo_subset_Icc_self hx),
    fun x hx ↦ huT_0 x (Ioo_subset_Icc_self hx),
    fun t ht ↦ hu_dir t (Ioo_subset_Icc_self ht),
    fun t ht ↦ (hu_dx t (Ioo_subset_Icc_self ht)).trans
      (huT_dx t (Ioo_subset_Icc_self ht)).symm,
    hu_pos, ?_⟩
  · intro t ht x hx
    simpa [scalarEvolutionOp_def] using hu_pde t ht x hx
  · intro t ht x hx
    simpa [scalarEvolutionOp_def] using huT_pde t ht x hx
  · intro x hx
    simpa using hPQ x hx

end Counterexamples

end Papers.arxiv_2407_12205
