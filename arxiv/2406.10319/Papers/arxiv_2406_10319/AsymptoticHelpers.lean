module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic and Asymptotic Helpers for Constrained Stable Matchings

This module develops the real-analytic inequalities, exponential-kernel estimates, log-concave
integral bounds, Jensen-type lower bounds, and Laplace-method upper bounds used in the asymptotic
analysis of constrained random stable matchings, all verified under standard Lean axioms.

## Main declarations

* Elementary bounds: `one_sub_le_exp_sub_sq_half`, `exp_sub_sq_sub_cube_le_one_sub`,
  `choose_le_exp_mul_div_pow`, `choose_le_exp_mul_log`.
* Exponential kernel `kernelF z = (1 - exp (-z)) / z`: `kernelF`, `kernelF_def`,
  `kernelF_apply`, `kernelF_zero`, `kernelF_of_ne_zero`, `kernelF_pos`, `kernelF_le_one`,
  `kernelF_antitone`, `kernelF_antitoneOn`, `continuous_kernelF`, `measurable_kernelF`,
  `integral_exp_neg_mul_Ioc_zero_one`, `log_kernelF_deriv_bound`, `log_kernelF_sub_le`,
  `kernelF_le_exp_mul_kernelF`, `prod_kernelF_le_exp_mul_pow`.
* Log-concave Φ-integral bound: `phiIntegral_denom_pos`, `integrableOn_phiIntegrand`,
  `phiIntegral_le`.
* Jensen lower bounds: `integrableOn_mul_exp_neg_sub_sq_Ioi`,
  `integral_mul_exp_neg_sub_sq_Ioi_ge`, `integrableOn_exp_neg_sub_sq_Ioc`,
  `integral_exp_neg_sub_sq_Ioc_ge`.
* Gamma and Laplace upper bounds: `integrableOn_pow_mul_exp_neg_Ioi`,
  `integral_pow_mul_exp_neg_Ioi`, `integrableOn_exp_concave`, `integral_exp_concave_le`.

## Source correspondence

Formalizes analytic estimates used across `arXiv:2406.10319`:
the quadratic/cubic `log (1 - x)` bounds (Eq. `(9)` and Proof of Theorem 1(ii)),
`binom(n, j) ≤ (e n / j)^j`, the logarithmic-derivative estimate Eq. `(9.1)` for
`F(z) = (1 - e^{-z}) / z`, the log-concave integral bound for `Φ_n(η)` in Theorems 1(i) and 5,
the Jensen bounds in Theorem 1(i)–(ii), and the Laplace concave bound used in Theorem 3.
-/

public section

namespace Papers.arxiv_2406_10319

open Real Set MeasureTheory Filter
open scoped Topology ENNReal

/-! ### Elementary `log`, `exp`, and binomial inequalities -/

/-- On `[0, 1]`, `1 - x ≤ exp (-x - x^2 / 2)`. -/
theorem one_sub_le_exp_sub_sq_half {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - x ≤ Real.exp (-x - x ^ 2 / 2) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp only [sub_self]
    positivity
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2
  have hg_cont : ContinuousOn g (Set.Ico 0 1) := by
    refine ((ContinuousOn.log ?_ fun t ht ↦ ?_).add continuousOn_id).add ?_
    · fun_prop
    · linarith [ht.2]
    · fun_prop
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (-t ^ 2 / (1 - t)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-(1 - t)⁻¹) t := by
      convert h1.log h1t using 1
      ring
    have hquad : HasDerivAt (fun u : ℝ ↦ u + u ^ 2 / 2) (1 + t) t := by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1
        ring
      exact (hasDerivAt_id' t).fun_add hp
    have hsum := hlog.fun_add hquad
    have hfun : (fun u : ℝ ↦ Real.log (1 - u) + (u + u ^ 2 / 2)) = g := by
      ext u
      dsimp only [g]
      ring
    rw [hfun] at hsum
    refine hsum.congr_deriv ?_
    field_simp
    ring
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo (0 : ℝ) 1) := fun t ht ↦
    (hg_deriv t ht).differentiableAt.differentiableWithinAt
  have hg_nonpos : ∀ t ∈ interior (Set.Ico (0 : ℝ) 1), deriv g t ≤ 0 := by
    intro t ht
    rw [interior_Ico] at ht
    rw [(hg_deriv t ht).deriv]
    have h1t : 0 < 1 - t := by linarith [ht.2]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) h1t.le
  have hg_anti : AntitoneOn g (Set.Ico (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hg_cont (by rwa [interior_Ico]) hg_nonpos
  have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1, hx1⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hgx : g x ≤ g 0 := hg_anti h0_mem hx_mem hx.1
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hgx
  have hlog : Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by
    dsimp only [g] at hgx
    linarith
  have h1x : 0 < 1 - x := by linarith
  calc
    1 - x = Real.exp (Real.log (1 - x)) := (Real.exp_log h1x).symm
    _ ≤ Real.exp (-x - x ^ 2 / 2) := Real.exp_le_exp.mpr hlog

/-- On `[0, 1 / 2]`, `exp (-x - x^2 / 2 - x^3) ≤ 1 - x`. -/
theorem exp_sub_sq_sub_cube_le_one_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Real.exp (-x - x ^ 2 / 2 - x ^ 3) ≤ 1 - x := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2 + t ^ 3
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) := by
    refine (((ContinuousOn.log ?_ fun t ht ↦ ?_).add continuousOn_id).add ?_).add ?_
    · fun_prop
    · linarith [ht.2]
    · fun_prop
    · fun_prop
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt g (t ^ 2 * (2 - 3 * t) / (1 - t)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-(1 - t)⁻¹) t := by
      convert h1.log h1t using 1
      ring
    have hpoly : HasDerivAt (fun u : ℝ ↦ u + u ^ 2 / 2 + u ^ 3) (1 + t + 3 * t ^ 2) t := by
      have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1
        ring
      have hp3 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      exact ((hasDerivAt_id' t).fun_add hp2).fun_add hp3
    have hsum := hlog.fun_add hpoly
    have hfun : (fun u : ℝ ↦ Real.log (1 - u) + (u + u ^ 2 / 2 + u ^ 3)) = g := by
      ext u
      dsimp only [g]
      ring
    rw [hfun] at hsum
    refine hsum.congr_deriv ?_
    field_simp
    ring
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo (0 : ℝ) (1 / 2)) := fun t ht ↦
    (hg_deriv t ht).differentiableAt.differentiableWithinAt
  have hg_nonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 2)), 0 ≤ deriv g t := by
    intro t ht
    rw [interior_Icc] at ht
    rw [(hg_deriv t ht).deriv]
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h23 : 0 ≤ 2 - 3 * t := by linarith [ht.2]
    exact div_nonneg (mul_nonneg (sq_nonneg t) h23) h1t.le
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hg_cont (by rwa [interior_Icc]) hg_nonneg
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hgx : g 0 ≤ g x := hg_mono h0_mem hx hx.1
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hgx
  have hlog : -x - x ^ 2 / 2 - x ^ 3 ≤ Real.log (1 - x) := by
    dsimp only [g] at hgx
    linarith
  have h1x : 0 < 1 - x := by linarith [hx.2]
  calc
    Real.exp (-x - x ^ 2 / 2 - x ^ 3) ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.mpr hlog
    _ = 1 - x := Real.exp_log h1x

/-- Binomial upper bound `choose n j ≤ (exp 1 * n / j) ^ j` for `1 ≤ j ≤ n`. -/
theorem choose_le_exp_mul_div_pow {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (n.choose j : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (j : ℝ)) ^ j := by
  have hn : 1 ≤ n := hj.trans hjn
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let x : ℝ := (j : ℝ) / (n : ℝ)
  have hx_nonneg : 0 ≤ x := by positivity
  have h_sum : (n.choose j : ℝ) * x ^ j ≤ (1 + x) ^ n := by
    have h_term : (n.choose j : ℝ) * x ^ j =
        x ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ) := by ring
    rw [h_term, add_comm 1 x, add_pow]
    exact Finset.single_le_sum (f := fun k ↦ x ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
  have h_exp : (1 + x) ^ n ≤ Real.exp (j : ℝ) := by
    calc
      (1 + x) ^ n ≤ (Real.exp x) ^ n := by
        gcongr
        linarith [Real.add_one_le_exp x]
      _ = Real.exp ((n : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (j : ℝ) := by
        congr 1
        dsimp only [x]
        field_simp
  have h_pow : (n.choose j : ℝ) * x ^ j ≤ (Real.exp 1) ^ j := by
    calc
      (n.choose j : ℝ) * x ^ j ≤ (1 + x) ^ n := h_sum
      _ ≤ Real.exp (j : ℝ) := h_exp
      _ = (Real.exp 1) ^ j := by rw [← Real.exp_nat_mul, mul_one]
  calc
    (n.choose j : ℝ) = (n.choose j : ℝ) * x ^ j * ((n : ℝ) / (j : ℝ)) ^ j := by
      dsimp only [x]
      rw [mul_assoc, ← mul_pow]
      field_simp
      simp
    _ ≤ (Real.exp 1) ^ j * ((n : ℝ) / (j : ℝ)) ^ j := by gcongr
    _ = (Real.exp 1 * (n : ℝ) / (j : ℝ)) ^ j := by rw [← mul_pow, mul_div_assoc]

/-- Exponential-logarithmic form of the binomial upper bound for `1 ≤ j ≤ n`. -/
theorem choose_le_exp_mul_log {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (n.choose j : ℝ) ≤ Real.exp ((j : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (j : ℝ))) := by
  have hn : 1 ≤ n := hj.trans hjn
  have hbase_pos : 0 < Real.exp 1 * (n : ℝ) / (j : ℝ) := by positivity
  calc
    (n.choose j : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (j : ℝ)) ^ j :=
      choose_le_exp_mul_div_pow hj hjn
    _ = Real.exp ((j : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (j : ℝ))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]

/-! ### Exponential kernel `kernelF` and logarithmic derivative estimate -/

/-- Smooth exponential kernel `(1 - exp (-z)) / z`, extended by `1` at `z = 0`. -/
@[expose] noncomputable def kernelF (z : ℝ) : ℝ :=
  if z = 0 then 1 else (1 - Real.exp (-z)) / z

/-- Unapplied definitional equality for `kernelF`. -/
theorem kernelF_def :
    kernelF = fun z : ℝ ↦ if z = 0 then 1 else (1 - Real.exp (-z)) / z :=
  rfl

@[simp, grind =]
theorem kernelF_apply (z : ℝ) :
    kernelF z = if z = 0 then 1 else (1 - Real.exp (-z)) / z :=
  rfl

/-- Value of `kernelF` at `0`. -/
theorem kernelF_zero : kernelF 0 = 1 := by
  simp

/-- Evaluation of `kernelF` away from `0`. -/
theorem kernelF_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    kernelF z = (1 - Real.exp (-z)) / z := by
  simp [kernelF_apply, hz]

/-- `kernelF z` is strictly positive for all `z : ℝ`. -/
theorem kernelF_pos (z : ℝ) : 0 < kernelF z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [kernelF_of_ne_zero hz.ne]
    have h1 : 1 < Real.exp (-z) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hz)
    exact div_pos_of_neg_of_neg (by linarith) hz
  · simp
  · rw [kernelF_of_ne_zero hz.ne']
    have h1 : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)
    exact div_pos (by linarith) hz

/-- For `z ≥ 0`, `kernelF z ≤ 1`. -/
theorem kernelF_le_one {z : ℝ} (hz : 0 ≤ z) : kernelF z ≤ 1 := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp
  · rw [kernelF_of_ne_zero hz_pos.ne', div_le_one hz_pos]
    linarith [Real.one_sub_le_exp_neg z]

/-- Integral representation `∫ y in (0, 1], exp (-y * a) dy = kernelF a`. -/
theorem integral_exp_neg_mul_Ioc_zero_one (a : ℝ) :
    ∫ y in Set.Ioc (0 : ℝ) 1, Real.exp (-(y * a)) = kernelF a := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  by_cases ha : a = 0
  · subst ha
    simp
  · have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ -Real.exp (-(t * a)) / a) (Real.exp (-(y * a))) y := by
      intro y _
      have hd : HasDerivAt (fun t : ℝ ↦ -(t * a)) (-a) y := by
        simpa using ((hasDerivAt_id' y).mul_const a).fun_neg
      convert (hd.exp.fun_neg).div_const a using 1
      field_simp
    have hint : IntervalIntegrable (fun y ↦ Real.exp (-(y * a))) volume 0 1 :=
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(y * a))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, kernelF_of_ne_zero ha]
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]
    field_simp
    ring

/-- `kernelF` is antitone on `ℝ`. -/
theorem kernelF_antitone : Antitone kernelF := by
  intro a b hab
  rw [← integral_exp_neg_mul_Ioc_zero_one a, ← integral_exp_neg_mul_Ioc_zero_one b]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun y hy ↦ ?_
  · exact (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(y * b))).integrableOn_Ioc
  · exact (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(y * a))).integrableOn_Ioc
  · exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hab hy.1.le))

/-- `kernelF` is antitone on `[0, ∞)`. -/
theorem kernelF_antitoneOn : AntitoneOn kernelF (Set.Ici 0) :=
  kernelF_antitone.antitoneOn _

/-- `kernelF` is continuous on `ℝ`. -/
theorem continuous_kernelF : Continuous kernelF := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).fun_neg.exp
    have hslope : (fun z : ℝ ↦ (Real.exp (-z) - 1) / z) =
        slope (fun t : ℝ ↦ Real.exp (-t)) 0 := by
      ext z
      simp [slope_def_field]
    have htend : Tendsto (fun z : ℝ ↦ (Real.exp (-z) - 1) / z) (𝓝[≠] 0) (𝓝 (-1)) := by
      rw [hslope]
      exact hasDerivAt_iff_tendsto_slope.mp hderiv
    have htend' : Tendsto (fun z : ℝ ↦ (1 - Real.exp (-z)) / z) (𝓝[≠] 0) (𝓝 1) := by
      convert htend.neg using 1
      · ext z
        ring
      · norm_num
    rw [continuousAt_iff_punctured_nhds, kernelF_zero]
    refine htend'.congr' ?_
    exact eventually_nhdsWithin_of_forall fun z hz ↦ (kernelF_of_ne_zero hz).symm
  · have hcont : ContinuousAt (fun z : ℝ ↦ (1 - Real.exp (-z)) / z) z₀ := by
      fun_prop (disch := exact hz₀)
    refine hcont.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz₀] with z hz
    exact (kernelF_of_ne_zero hz).symm

/-- `kernelF` is Borel measurable on `ℝ`. -/
theorem measurable_kernelF : Measurable kernelF :=
  continuous_kernelF.measurable

/-- Logarithmic-derivative estimate for `kernelF`: for `z > 0`,
`0 ≤ 1 / z - 1 / (exp z - 1) ≤ 2 / (z + 1)`. -/
theorem log_kernelF_deriv_bound {z : ℝ} (hz : 0 < z) :
    0 ≤ 1 / z - 1 / (Real.exp z - 1) ∧ 1 / z - 1 / (Real.exp z - 1) ≤ 2 / (z + 1) := by
  have hexp_ge : z ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
  have hexp_pos : 0 < Real.exp z - 1 := by linarith
  have hnonneg : 0 ≤ 1 / z - 1 / (Real.exp z - 1) := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hz hexp_ge
  have hle_half : 1 / z - 1 / (Real.exp z - 1) ≤ 1 / 2 := by
    let g : ℝ → ℝ := fun t ↦ (2 + t) - (2 - t) * Real.exp t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (1 - (1 - t) * Real.exp t) t := by
      intro t
      have h1 : HasDerivAt (fun u : ℝ ↦ 2 + u) 1 t := by
        simpa using (hasDerivAt_const t (2 : ℝ)).fun_add (hasDerivAt_id' t)
      have h2 : HasDerivAt (fun u : ℝ ↦ 2 - u) (-1) t := by
        simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id' t)
      have h3 : HasDerivAt (fun u : ℝ ↦ (2 - u) * Real.exp u)
          ((-1) * Real.exp t + (2 - t) * Real.exp t) t :=
        h2.fun_mul (Real.hasDerivAt_exp t)
      convert h1.fun_sub h3 using 1
      ring
    have hg_nonneg : ∀ t : ℝ, 0 ≤ 1 - (1 - t) * Real.exp t := by
      intro t
      have hsub : (1 - t) * Real.exp t ≤ 1 := by
        have h1t : 1 - t ≤ Real.exp (-t) := Real.one_sub_le_exp_neg t
        calc
          (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t := by gcongr
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    have hg_mono : Monotone g := monotone_of_hasDerivAt_nonneg hg_deriv hg_nonneg
    have hg0 : g 0 ≤ g z := hg_mono hz.le
    have hgz : (2 - z) * Real.exp z ≤ 2 + z := by
      have : g 0 = 0 := by simp [g]
      dsimp only [g] at hg0
      linarith
    rw [div_sub_div _ _ hz.ne' hexp_pos.ne', div_le_div_iff₀ (mul_pos hz hexp_pos) zero_lt_two]
    nlinarith
  have hle_inv : 1 / z - 1 / (Real.exp z - 1) ≤ 1 / z := by
    have hpos : 0 < 1 / (Real.exp z - 1) := one_div_pos.mpr hexp_pos
    linarith
  refine ⟨hnonneg, ?_⟩
  rcases le_or_gt z 1 with hz1 | hz1
  · calc
      1 / z - 1 / (Real.exp z - 1) ≤ 1 / 2 := hle_half
      _ ≤ 2 / (z + 1) := by
        rw [div_le_div_iff₀ zero_lt_two (by positivity)]
        linarith
  · calc
      1 / z - 1 / (Real.exp z - 1) ≤ 1 / z := hle_inv
      _ ≤ 2 / (z + 1) := by
        rw [div_le_div_iff₀ hz (by positivity)]
        linarith

/-- Logarithmic Lipschitz bound for `kernelF`: for `0 ≤ a ≤ b`,
`log (kernelF a) - log (kernelF b) ≤ 2 * (b - a) / (a + 1)`. -/
theorem log_kernelF_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.log (kernelF a) - Real.log (kernelF b) ≤ 2 * (b - a) / (a + 1) := by
  let h : ℝ → ℝ := fun t ↦ Real.log (kernelF t)
  have hh_cont : ContinuousOn h (Set.Icc a b) :=
    continuous_kernelF.continuousOn.log fun t _ ↦ (kernelF_pos t).ne'
  have hh_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt h (1 / (Real.exp t - 1) - 1 / t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_le_of_lt ha ht.1
    have h1et_pos : 0 < 1 - Real.exp (-t) := by
      linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht_pos)]
    have h1et : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
      have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).fun_neg.exp
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub hd using 1
      ring
    have h_id : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_frac : Real.exp (-t) / (1 - Real.exp (-t)) = 1 / (Real.exp t - 1) := by
      calc
        Real.exp (-t) / (1 - Real.exp (-t)) =
            (Real.exp (-t) * Real.exp t) / ((1 - Real.exp (-t)) * Real.exp t) := by
          rw [mul_div_mul_right _ _ (Real.exp_pos t).ne']
        _ = 1 / (Real.exp t - 1) := by
          rw [h_id, sub_mul, one_mul, h_id]
    have hlog_eq : HasDerivAt (fun u : ℝ ↦ Real.log (1 - Real.exp (-u)) - Real.log u)
        (1 / (Real.exp t - 1) - 1 / t) t := by
      have hlog1 := h1et.log h1et_pos.ne'
      have hlog2 := Real.hasDerivAt_log ht_pos.ne'
      refine (hlog1.fun_sub hlog2).congr_deriv ?_
      simp only [hexp_frac, one_div]
    refine hlog_eq.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with u hu
    have hu_pos : 0 < u := hu
    have h1eu_pos : 0 < 1 - Real.exp (-u) := by
      linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu_pos)]
    dsimp only [h]
    rw [kernelF_of_ne_zero hu_pos.ne', Real.log_div h1eu_pos.ne' hu_pos.ne']
  have hh_diff : DifferentiableOn ℝ h (interior (Set.Icc a b)) := by
    rw [interior_Icc]
    exact fun t ht ↦ (hh_deriv t ht).differentiableAt.differentiableWithinAt
  have hh_ge : ∀ t ∈ interior (Set.Icc a b), -(2 / (a + 1)) ≤ deriv h t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := lt_of_le_of_lt ha ht.1
    rw [(hh_deriv t ht).deriv]
    have hbd := (log_kernelF_deriv_bound ht_pos).2
    have hcmp : 2 / (t + 1) ≤ 2 / (a + 1) := by
      gcongr
      exact ht.1.le
    linarith
  have hmvt := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hh_cont hh_diff hh_ge
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  dsimp only [h] at hmvt
  linarith [show -(2 / (a + 1)) * (b - a) = -(2 * (b - a) / (a + 1)) by ring]

/-- Multiplicative comparison for `kernelF`: for `0 ≤ a ≤ b`,
`kernelF a ≤ exp (2 * (b - a) / (a + 1)) * kernelF b`. -/
theorem kernelF_le_exp_mul_kernelF {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    kernelF a ≤ Real.exp (2 * (b - a) / (a + 1)) * kernelF b := by
  have ha_pos : 0 < kernelF a := kernelF_pos a
  have hb_pos : 0 < kernelF b := kernelF_pos b
  have hlog := log_kernelF_sub_le ha hab
  have hdiv : kernelF a / kernelF b ≤ Real.exp (2 * (b - a) / (a + 1)) := by
    calc
      kernelF a / kernelF b = Real.exp (Real.log (kernelF a) - Real.log (kernelF b)) := by
        rw [← Real.log_div ha_pos.ne' hb_pos.ne', Real.exp_log (div_pos ha_pos hb_pos)]
      _ ≤ Real.exp (2 * (b - a) / (a + 1)) := Real.exp_le_exp.mpr hlog
  exact (div_le_iff₀ hb_pos).mp hdiv

/-- Product bound for `kernelF` at leave-one-out sums `s_j = s - x_j` when `0 ≤ a * x_j ≤ 1`. -/
theorem prod_kernelF_le_exp_mul_pow {ℓ : ℕ} {x : Fin ℓ → ℝ} (hx : ∀ j, 0 ≤ x j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hax : ∀ j, a * x j ≤ 1) :
    ∏ j : Fin ℓ, kernelF (a * ((∑ i : Fin ℓ, x i) - x j) + b) ≤
      Real.exp 2 * (kernelF (a * (∑ i : Fin ℓ, x i) + b)) ^ ℓ := by
  set s : ℝ := ∑ i : Fin ℓ, x i
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hx i) with hs0 | hs_pos
  · have hxj : ∀ j, x j = 0 := fun j ↦
      le_antisymm (by
        have hle := Finset.single_le_sum (f := x) (fun i _ ↦ hx i) (Finset.mem_univ j)
        linarith) (hx j)
    have hprod : ∏ j : Fin ℓ, kernelF (a * (s - x j) + b) = (kernelF (a * s + b)) ^ ℓ := by
      have hs_zero : s = 0 := hs0.symm
      simp only [hs_zero, hxj, sub_zero, Finset.prod_const, Finset.card_fin]
    rw [hprod]
    have hexp : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hpow : 0 ≤ (kernelF (a * s + b)) ^ ℓ := pow_nonneg (kernelF_pos _).le _
    calc
      (kernelF (a * s + b)) ^ ℓ = 1 * (kernelF (a * s + b)) ^ ℓ := (one_mul _).symm
      _ ≤ Real.exp 2 * (kernelF (a * s + b)) ^ ℓ := mul_le_mul_of_nonneg_right hexp hpow
  · have hterm : ∀ j : Fin ℓ,
        kernelF (a * (s - x j) + b) ≤ Real.exp (2 * x j / s) * kernelF (a * s + b) := by
      intro j
      have hle_s : x j ≤ s := Finset.single_le_sum (fun i _ ↦ hx i) (Finset.mem_univ j)
      have haj : 0 ≤ a * (s - x j) + b := add_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hle_s)) hb
      have haj_le : a * (s - x j) + b ≤ a * s + b := by
        linarith [mul_nonneg ha.le (hx j)]
      have hcmp := kernelF_le_exp_mul_kernelF haj haj_le
      have hdiff : (a * s + b) - (a * (s - x j) + b) = a * x j := by ring
      have hden : a * s ≤ a * (s - x j) + b + 1 := by
        linarith [hax j]
      have hexp_le : 2 * ((a * s + b) - (a * (s - x j) + b)) / (a * (s - x j) + b + 1) ≤
          2 * x j / s := by
        rw [hdiff]
        have has_pos : 0 < a * s := mul_pos ha hs_pos
        calc
          2 * (a * x j) / (a * (s - x j) + b + 1) ≤ 2 * (a * x j) / (a * s) := by
            gcongr
            exact mul_nonneg zero_le_two (mul_nonneg ha.le (hx j))
          _ = 2 * x j / s := by
            field_simp [ha.ne']
      calc
        kernelF (a * (s - x j) + b) ≤
            Real.exp (2 * ((a * s + b) - (a * (s - x j) + b)) / (a * (s - x j) + b + 1)) *
              kernelF (a * s + b) := hcmp
        _ ≤ Real.exp (2 * x j / s) * kernelF (a * s + b) := by
          gcongr
          exact (kernelF_pos _).le
    calc
      ∏ j : Fin ℓ, kernelF (a * (s - x j) + b) ≤
          ∏ j : Fin ℓ, (Real.exp (2 * x j / s) * kernelF (a * s + b)) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ (kernelF_pos _).le) fun j _ ↦ hterm j
      _ = (∏ j : Fin ℓ, Real.exp (2 * x j / s)) * (kernelF (a * s + b)) ^ ℓ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      _ = Real.exp (∑ j : Fin ℓ, 2 * x j / s) * (kernelF (a * s + b)) ^ ℓ := by
        rw [← Real.exp_sum]
      _ = Real.exp 2 * (kernelF (a * s + b)) ^ ℓ := by
        congr 2
        rw [← Finset.sum_div, ← Finset.mul_sum]
        change 2 * s / s = 2
        rw [mul_div_assoc, div_self hs_pos.ne', mul_one]

/-! ### Log-concave `Φ_n` integral bound -/

/-- Positivity of the denominator `n / (exp b - 1) - 1 / b` when `n ≥ 4`, `0 < b`, and
`exp b ≤ n / 2`. -/
theorem phiIntegral_denom_pos {n : ℕ} {b : ℝ} (hn : 4 ≤ n) (hb : 0 < b)
    (hbn : Real.exp b ≤ (n : ℝ) / 2) :
    0 < (n : ℝ) / (Real.exp b - 1) - 1 / b := by
  have hexp_pos : 0 < Real.exp b - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hb)
  have h1 : 1 - b < Real.exp (-b) := Real.one_sub_lt_exp_neg hb.ne'
  have h2 : (1 - b) * Real.exp b < 1 := by
    calc
      (1 - b) * Real.exp b < Real.exp (-b) * Real.exp b := by gcongr
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlt : Real.exp b - 1 < (n : ℝ) * b := by
    have h_eb : Real.exp b - 1 < b * Real.exp b := by linarith
    have h_half : b * Real.exp b ≤ b * ((n : ℝ) / 2) := by gcongr
    have h_nb : b * ((n : ℝ) / 2) < (n : ℝ) * b := by nlinarith
    linarith
  rw [sub_pos, div_lt_div_iff₀ hb hexp_pos]
  linarith

/-- Integrability of `(1 - exp (-η)) ^ n / η` on `(0, b)` for `n ≥ 1`. -/
theorem integrableOn_phiIntegrand {n : ℕ} {b : ℝ} (hn : 1 ≤ n) :
    IntegrableOn (fun η : ℝ ↦ (1 - Real.exp (-η)) ^ n / η) (Set.Ioo 0 b) := by
  have hcont : ContinuousOn (fun η : ℝ ↦ (1 - Real.exp (-η)) ^ n / η) (Set.Ioo 0 b) := by
    intro η hη
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := exact hη.1.ne')
  refine (integrableOn_const (C := b ^ (n - 1)) measure_Ioo_lt_top.ne).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
  have h1 : 0 ≤ 1 - Real.exp (-η) := by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hη.1.le)]
  have h2 : 1 - Real.exp (-η) ≤ η := by linarith [Real.one_sub_le_exp_neg η]
  have hpow : (1 - Real.exp (-η)) ^ n ≤ η ^ n := by gcongr
  have hdiv : (1 - Real.exp (-η)) ^ n / η ≤ η ^ (n - 1) := by
    calc
      (1 - Real.exp (-η)) ^ n / η ≤ η ^ n / η := by gcongr; exact hη.1.le
      _ = η ^ (n - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        simp [pow_succ, hη.1.ne']
  have hnn : 0 ≤ (1 - Real.exp (-η)) ^ n / η := div_nonneg (pow_nonneg h1 n) hη.1.le
  rw [Real.norm_of_nonneg hnn]
  exact hdiv.trans (pow_le_pow_left₀ hη.1.le hη.2.le (n - 1))

private lemma exp_half_sub_neg_half_sq_le {n : ℕ} {b η : ℝ} (hn : 4 ≤ n) (hη0 : 0 < η)
    (hηb : η ≤ b) (hbn : Real.exp b ≤ (n : ℝ) / 2) :
    (Real.exp (η / 2) - Real.exp (-η / 2)) ^ 2 ≤ (n : ℝ) * η ^ 2 := by
  have hdiff_nn : 0 ≤ Real.exp (η / 2) - Real.exp (-η / 2) := by
    linarith [Real.exp_le_exp.mpr (show -η / 2 ≤ η / 2 by linarith)]
  rcases le_or_gt η 1 with hη1 | hη1
  · let k : ℝ → ℝ := fun t ↦ 2 * t - (Real.exp (t / 2) - Real.exp (-t / 2))
    have hk_cont : ContinuousOn k (Set.Icc 0 1) := by fun_prop
    have hk_deriv : ∀ t : ℝ,
        HasDerivAt k (2 - (Real.exp (t / 2) + Real.exp (-t / 2)) / 2) t := by
      intro t
      have ha : HasDerivAt (fun u : ℝ ↦ Real.exp (u / 2)) (Real.exp (t / 2) / 2) t := by
        have h := ((hasDerivAt_id' t).div_const 2).exp
        simpa [div_eq_mul_inv, mul_comm] using h
      have hb' : HasDerivAt (fun u : ℝ ↦ Real.exp (-u / 2)) (-Real.exp (-t / 2) / 2) t := by
        have h := (((hasDerivAt_id' t).fun_neg).div_const 2).exp
        simpa [div_eq_mul_inv, neg_div, mul_comm] using h
      have h2t : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      convert h2t.fun_sub (ha.fun_sub hb') using 1
      ring
    have he_half : Real.exp (1 / 2) ≤ 2 := by
      have hsq : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    have hk_mono : MonotoneOn k (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hk_cont (fun t _ ↦
        (hk_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hk_deriv t).deriv]
      have h1 : Real.exp (t / 2) ≤ Real.exp (1 / 2) :=
        Real.exp_le_exp.mpr (by linarith [ht.2])
      have h2 : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      linarith
    have hk0 : k 0 ≤ k η := hk_mono ⟨le_rfl, zero_le_one⟩ ⟨hη0.le, hη1⟩ hη0.le
    have hlin : Real.exp (η / 2) - Real.exp (-η / 2) ≤ 2 * η := by
      have : k 0 = 0 := by simp [k]
      dsimp only [k] at hk0
      linarith
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc
      (Real.exp (η / 2) - Real.exp (-η / 2)) ^ 2 ≤ (2 * η) ^ 2 := by gcongr
      _ = 4 * η ^ 2 := by ring
      _ ≤ (n : ℝ) * η ^ 2 := by gcongr
  · have hle : Real.exp (η / 2) - Real.exp (-η / 2) ≤ Real.exp (b / 2) := by
      have hpos : 0 < Real.exp (-η / 2) := Real.exp_pos _
      have hexp : Real.exp (η / 2) ≤ Real.exp (b / 2) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hsq : (Real.exp (b / 2)) ^ 2 = Real.exp b := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
    have hη_sq : 1 ≤ η ^ 2 := by nlinarith
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
    calc
      (Real.exp (η / 2) - Real.exp (-η / 2)) ^ 2 ≤ (Real.exp (b / 2)) ^ 2 := by gcongr
      _ = Real.exp b := hsq
      _ ≤ (n : ℝ) / 2 := hbn
      _ ≤ (n : ℝ) := by linarith
      _ ≤ (n : ℝ) * η ^ 2 := le_mul_of_one_le_right hn_nonneg hη_sq

/-- Log-concave integral upper bound: for `n ≥ 4`, `0 < b`, and `exp b ≤ n / 2`,
`∫ η in Ioo 0 b, (1 - exp (-η))^n / η ≤ ((1 - exp (-b))^n / b) / (n / (exp b - 1) - 1 / b)`. -/
theorem phiIntegral_le {n : ℕ} {b : ℝ} (hn : 4 ≤ n) (hb : 0 < b)
    (hbn : Real.exp b ≤ (n : ℝ) / 2) :
    ∫ η in Set.Ioo (0 : ℝ) b, (1 - Real.exp (-η)) ^ n / η ≤
      ((1 - Real.exp (-b)) ^ n / b) / ((n : ℝ) / (Real.exp b - 1) - 1 / b) := by
  let Φ : ℝ → ℝ := fun η ↦ (n : ℝ) * Real.log (1 - Real.exp (-η)) - Real.log η
  let Φ' : ℝ → ℝ := fun η ↦ (n : ℝ) / (Real.exp η - 1) - 1 / η
  let m : ℝ := Φ' b
  have hm_pos : 0 < m := phiIntegral_denom_pos hn hb hbn
  have hΦ_deriv : ∀ η : ℝ, 0 < η → HasDerivAt Φ (Φ' η) η := by
    intro η hη
    have h1e_pos : 0 < 1 - Real.exp (-η) := by
      linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη)]
    have h1e : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-η)) η := by
      have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-η)) η := by
        simpa using (hasDerivAt_id' η).fun_neg.exp
      convert (hasDerivAt_const η (1 : ℝ)).fun_sub hd using 1
      ring
    have h_id : Real.exp (-η) * Real.exp η = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_frac : Real.exp (-η) / (1 - Real.exp (-η)) = 1 / (Real.exp η - 1) := by
      calc
        Real.exp (-η) / (1 - Real.exp (-η)) =
            (Real.exp (-η) * Real.exp η) / ((1 - Real.exp (-η)) * Real.exp η) := by
          rw [mul_div_mul_right _ _ (Real.exp_pos η).ne']
        _ = 1 / (Real.exp η - 1) := by
          rw [h_id, sub_mul, one_mul, h_id]
    have hlog1 := (h1e.log h1e_pos.ne').const_mul (n : ℝ)
    have hlog2 := Real.hasDerivAt_log hη.ne'
    refine (hlog1.fun_sub hlog2).congr_deriv ?_
    dsimp only [Φ']
    rw [hexp_frac, mul_one_div, one_div]
  have hΦ'_deriv : ∀ η : ℝ, 0 < η →
      HasDerivAt Φ' (-(n : ℝ) * Real.exp η / (Real.exp η - 1) ^ 2 + 1 / η ^ 2) η := by
    intro η hη
    have hexp_sub_ne : Real.exp η - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hη]
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp u - 1) (Real.exp η) η := by
      simpa using (hasDerivAt_id' η).exp.sub_const 1
    have hinv1 := (h1.inv hexp_sub_ne).const_mul (n : ℝ)
    have hinv2 := (hasDerivAt_id' η).inv hη.ne'
    have hsum : HasDerivAt Φ'
        ((n : ℝ) * (-Real.exp η / (Real.exp η - 1) ^ 2) - -1 / η ^ 2) η := by
      convert hinv1.fun_sub hinv2 using 1
      ext u
      simp [Φ', div_eq_mul_inv]
    refine hsum.congr_deriv ?_
    field_simp
    ring
  have hΦ'_cont : ContinuousOn Φ' (Set.Ioc 0 b) := fun η hη ↦
    (hΦ'_deriv η hη.1).continuousAt.continuousWithinAt
  have hΦ'_anti : AntitoneOn Φ' (Set.Ioc 0 b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 b) hΦ'_cont (fun η hη ↦ by
      rw [interior_Ioc] at hη
      exact (hΦ'_deriv η hη.1).differentiableAt.differentiableWithinAt) fun η hη ↦ ?_
    rw [interior_Ioc] at hη
    rw [(hΦ'_deriv η hη.1).deriv]
    have hexp_sub_pos : 0 < Real.exp η - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hη.1)
    have hsq_eq : (Real.exp η - 1) ^ 2 =
        (Real.exp (η / 2) - Real.exp (-η / 2)) ^ 2 * Real.exp η := by
      have h1 : (Real.exp (η / 2) - Real.exp (-η / 2)) * Real.exp (η / 2) = Real.exp η - 1 := by
        have ha : Real.exp (η / 2) * Real.exp (η / 2) = Real.exp η := by
          rw [← Real.exp_add]
          ring_nf
        have hb' : Real.exp (-η / 2) * Real.exp (η / 2) = 1 := by
          rw [← Real.exp_add]
          ring_nf
          simp
        linarith [show (Real.exp (η / 2) - Real.exp (-η / 2)) * Real.exp (η / 2) =
          Real.exp (η / 2) * Real.exp (η / 2) - Real.exp (-η / 2) * Real.exp (η / 2) by ring]
      calc
        (Real.exp η - 1) ^ 2 =
            ((Real.exp (η / 2) - Real.exp (-η / 2)) * Real.exp (η / 2)) ^ 2 := by
          rw [h1]
        _ = (Real.exp (η / 2) - Real.exp (-η / 2)) ^ 2 * (Real.exp (η / 2)) ^ 2 := by ring
        _ = (Real.exp (η / 2) - Real.exp (-η / 2)) ^ 2 * Real.exp η := by
          congr 1
          rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
    have hmain : (Real.exp η - 1) ^ 2 ≤ (n : ℝ) * η ^ 2 * Real.exp η := by
      rw [hsq_eq]
      exact mul_le_mul_of_nonneg_right
        (exp_half_sub_neg_half_sq_le hn hη.1 hη.2.le hbn) (Real.exp_pos η).le
    have hden_pos : 0 < (Real.exp η - 1) ^ 2 * η ^ 2 :=
      mul_pos (pow_pos hexp_sub_pos 2) (pow_pos hη.1 2)
    rw [div_add_div _ _ (pow_pos hexp_sub_pos 2).ne' (pow_pos hη.1 2).ne',
      div_nonpos_iff]
    right
    exact ⟨by nlinarith, hden_pos.le⟩
  let G : ℝ → ℝ := fun η ↦ Φ η - m * η
  have hG_deriv : ∀ η : ℝ, 0 < η → HasDerivAt G (Φ' η - m) η := fun η hη ↦
    (hΦ_deriv η hη).fun_sub (by simpa using (hasDerivAt_id' η).const_mul m)
  have hG_cont : ContinuousOn G (Set.Ioc 0 b) := fun η hη ↦
    (hG_deriv η hη.1).continuousAt.continuousWithinAt
  have hG_mono : MonotoneOn G (Set.Ioc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 b) hG_cont (fun η hη ↦ by
      rw [interior_Ioc] at hη
      exact (hG_deriv η hη.1).differentiableAt.differentiableWithinAt) fun η hη ↦ ?_
    rw [interior_Ioc] at hη
    rw [(hG_deriv η hη.1).deriv]
    exact sub_nonneg.mpr (hΦ'_anti ⟨hη.1, hη.2.le⟩ ⟨hb, le_rfl⟩ hη.2.le)
  have h_ptwise : ∀ η ∈ Set.Ioo (0 : ℝ) b,
      (1 - Real.exp (-η)) ^ n / η ≤
        ((1 - Real.exp (-b)) ^ n / b) * Real.exp (m * (η - b)) := by
    intro η hη
    have hG_le : G η ≤ G b := hG_mono ⟨hη.1, hη.2.le⟩ ⟨hb, le_rfl⟩ hη.2.le
    have hΦ_le : Φ η ≤ Φ b + m * (η - b) := by
      dsimp only [G] at hG_le
      linarith
    have hexp_eq : ∀ u : ℝ, 0 < u → Real.exp (Φ u) = (1 - Real.exp (-u)) ^ n / u := by
      intro u hu
      have h1eu_pos : 0 < 1 - Real.exp (-u) := by
        linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)]
      dsimp only [Φ]
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log h1eu_pos, Real.exp_log hu]
    rw [← hexp_eq η hη.1, ← hexp_eq b hb, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hΦ_le
  have hint_lhs : IntegrableOn (fun η : ℝ ↦ (1 - Real.exp (-η)) ^ n / η) (Set.Ioo 0 b) :=
    integrableOn_phiIntegrand (by omega)
  let C : ℝ := (1 - Real.exp (-b)) ^ n / b
  have hint_rhs : IntegrableOn (fun η : ℝ ↦ C * Real.exp (m * (η - b))) (Set.Ioo 0 b) :=
    ((by fun_prop : Continuous fun η : ℝ ↦
      C * Real.exp (m * (η - b))).continuousOn).integrableOn_Icc.mono
      Ioo_subset_Icc_self le_rfl
  have hmono : ∫ η in Set.Ioo (0 : ℝ) b, (1 - Real.exp (-η)) ^ n / η ≤
      ∫ η in Set.Ioo (0 : ℝ) b, C * Real.exp (m * (η - b)) :=
    setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo h_ptwise
  have hrhs_eval : ∫ η in Set.Ioo (0 : ℝ) b, C * Real.exp (m * (η - b)) ≤ C / m := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le]
    have hderiv : ∀ η ∈ Set.uIcc (0 : ℝ) b,
        HasDerivAt (fun t ↦ C * Real.exp (m * (t - b)) / m) (C * Real.exp (m * (η - b))) η := by
      intro η _
      have hd : HasDerivAt (fun t : ℝ ↦ m * (t - b)) m η := by
        simpa using ((hasDerivAt_id' η).sub_const b).const_mul m
      convert (hd.exp.const_mul C).div_const m using 1
      field_simp [hm_pos.ne']
    have hint_iv : IntervalIntegrable (fun η : ℝ ↦ C * Real.exp (m * (η - b))) volume 0 b :=
      (by fun_prop : Continuous fun η : ℝ ↦ C * Real.exp (m * (η - b))).intervalIntegrable 0 b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hC_nn : 0 ≤ C := by
      dsimp only [C]
      have h1eb : 0 ≤ 1 - Real.exp (-b) := by
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le)]
      exact div_nonneg (pow_nonneg h1eb n) hb.le
    have hexp_nn : 0 ≤ C * Real.exp (m * (0 - b)) / m :=
      div_nonneg (mul_nonneg hC_nn (Real.exp_pos _).le) hm_pos.le
    linarith
  exact hmono.trans hrhs_eval

/-! ### Gamma integrals and Jensen exponential lower bounds -/

/-- Integrability of `u ^ k * exp (-(a * u))` on `(0, ∞)` for `a > 0`. -/
theorem integrableOn_pow_mul_exp_neg_Ioi (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-(a * u))) (Set.Ioi 0) := by
  have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := a)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos ha
  refine hint.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast, Real.rpow_one, neg_mul]

/-- Exact Gamma integral evaluation: for `k ≥ 1` and `a > 0`,
`∫ u in Ioi 0, u ^ (k - 1) * exp (-(a * u)) = ((k - 1)! : ℝ) / a ^ k`. -/
theorem integral_pow_mul_exp_neg_Ioi {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (k - 1) * Real.exp (-(a * u)) =
      ((k - 1).factorial : ℝ) / a ^ k := by
  have heval := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := ((k - 1 : ℕ) : ℝ)) (b := a)
    one_pos (by linarith [Nat.cast_nonneg (α := ℝ) (k - 1)]) ha
  have hcongr : ∫ u in Set.Ioi (0 : ℝ), u ^ (k - 1) * Real.exp (-(a * u)) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ ((k - 1 : ℕ) : ℝ) * Real.exp (-a * u ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [Real.rpow_natCast, Real.rpow_one, neg_mul]
  rw [hcongr, heval]
  have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hk
  simp only [div_one, mul_one]
  rw [Real.Gamma_nat_eq_factorial, hk_eq, Real.rpow_neg ha.le, Real.rpow_natCast, inv_mul_eq_div]

/-- Helper applying Jensen's inequality to a nonnegative normalized weight `w` on `s`. -/
private lemma integral_exp_le_of_weight {s : Set ℝ} (hs : MeasurableSet s)
    {w f : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x ∈ s, 0 ≤ w x)
    (hw_int : IntegrableOn w s) {Z : ℝ} (hZ : Z = ∫ x in s, w x) (hZ_pos : 0 < Z)
    (hwf_int : IntegrableOn (fun x ↦ w x * f x) s)
    (hwef_int : IntegrableOn (fun x ↦ w x * Real.exp (f x)) s) :
    Z * Real.exp (Z⁻¹ * ∫ x in s, w x * f x) ≤ ∫ x in s, w x * Real.exp (f x) := by
  let p : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w x / Z)
  let μ : Measure ℝ := (volume.restrict s).withDensity p
  have hp_meas : Measurable p := (hw_meas.div_const Z).ennreal_ofReal
  have hp_lt : ∀ x, p x < ∞ := fun _ ↦ ENNReal.ofReal_lt_top
  have hp_ae : ∀ᵐ x ∂(volume.restrict s), (p x).toReal = w x / Z := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact ENNReal.toReal_ofReal (div_nonneg (hw_nn x hx) hZ_pos.le)
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hdiv_nn : 0 ≤ᵐ[volume.restrict s] fun x ↦ w x / Z := by
      filter_upwards [ae_restrict_mem hs] with x hx
      exact div_nonneg (hw_nn x hx) hZ_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal (hw_int.div_const Z) hdiv_nn]
    rw [integral_div, ← hZ, div_self hZ_pos.ne', ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hf_μ : Integrable f μ := by
    rw [integrable_withDensity_iff hp_meas (Eventually.of_forall hp_lt)]
    refine (integrable_congr ?_).mpr (hwf_int.const_mul Z⁻¹)
    filter_upwards [hp_ae] with x hx
    rw [hx]
    ring
  have hef_μ : Integrable (fun x ↦ Real.exp (f x)) μ := by
    rw [integrable_withDensity_iff hp_meas (Eventually.of_forall hp_lt)]
    refine (integrable_congr ?_).mpr (hwef_int.const_mul Z⁻¹)
    filter_upwards [hp_ae] with x hx
    rw [hx]
    ring
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ Set.mem_univ _) hf_μ hef_μ
  have hint_f : ∫ x, f x ∂μ = Z⁻¹ * ∫ x in s, w x * f x := by
    rw [integral_withDensity_eq_integral_toReal_smul hp_meas (Eventually.of_forall hp_lt)]
    calc
      ∫ x in s, (p x).toReal • f x = ∫ x in s, Z⁻¹ * (w x * f x) := by
        refine integral_congr_ae ?_
        filter_upwards [hp_ae] with x hx
        rw [smul_eq_mul, hx]
        ring
      _ = Z⁻¹ * ∫ x in s, w x * f x := integral_const_mul _ _
  have hint_ef : ∫ x, Real.exp (f x) ∂μ = Z⁻¹ * ∫ x in s, w x * Real.exp (f x) := by
    rw [integral_withDensity_eq_integral_toReal_smul hp_meas (Eventually.of_forall hp_lt)]
    calc
      ∫ x in s, (p x).toReal • Real.exp (f x) = ∫ x in s, Z⁻¹ * (w x * Real.exp (f x)) := by
        refine integral_congr_ae ?_
        filter_upwards [hp_ae] with x hx
        rw [smul_eq_mul, hx]
        ring
      _ = Z⁻¹ * ∫ x in s, w x * Real.exp (f x) := integral_const_mul _ _
  rw [hint_f, hint_ef] at hjensen
  calc
    Z * Real.exp (Z⁻¹ * ∫ x in s, w x * f x) ≤ Z * (Z⁻¹ * ∫ x in s, w x * Real.exp (f x)) :=
      mul_le_mul_of_nonneg_left hjensen hZ_pos.le
    _ = ∫ x in s, w x * Real.exp (f x) := by
      rw [← mul_assoc, mul_inv_cancel₀ hZ_pos.ne', one_mul]

/-- Integrability of `η * exp (-η - c * η^2)` on `(0, ∞)` for `c ≥ 0`. -/
theorem integrableOn_mul_exp_neg_sub_sq_Ioi {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun η : ℝ ↦ η * Real.exp (-η - c * η ^ 2)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun η : ℝ ↦ η ^ 1 * Real.exp (-(1 * η))) (Set.Ioi 0) :=
    integrableOn_pow_mul_exp_neg_Ioi 1 zero_lt_one
  refine hdom.mono'
    (by fun_prop : Continuous fun η : ℝ ↦ η * Real.exp (-η - c * η ^ 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with η hη
  have hη_nn : 0 ≤ η := (Set.mem_Ioi.mp hη).le
  have hnn : 0 ≤ η * Real.exp (-η - c * η ^ 2) := mul_nonneg hη_nn (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn, pow_one, one_mul]
  gcongr
  linarith [mul_nonneg hc (sq_nonneg η)]

/-- Jensen lower bound: for `c ≥ 0`,
`exp (-6 * c) ≤ ∫ η in Ioi 0, η * exp (-η - c * η^2)`. -/
theorem integral_mul_exp_neg_sub_sq_Ioi_ge {c : ℝ} (hc : 0 ≤ c) :
    Real.exp (-6 * c) ≤ ∫ η in Set.Ioi (0 : ℝ), η * Real.exp (-η - c * η ^ 2) := by
  let w : ℝ → ℝ := fun η ↦ η * Real.exp (-η)
  let f : ℝ → ℝ := fun η ↦ -c * η ^ 2
  have hw_int : IntegrableOn w (Set.Ioi 0) := by
    simpa [w] using integrableOn_pow_mul_exp_neg_Ioi 1 zero_lt_one
  have hZ : (1 : ℝ) = ∫ η in Set.Ioi (0 : ℝ), w η := by
    have heval := integral_pow_mul_exp_neg_Ioi (k := 2) (by omega) zero_lt_one
    simpa [w] using heval.symm
  have hwf_int : IntegrableOn (fun η ↦ w η * f η) (Set.Ioi 0) := by
    have h3 : IntegrableOn (fun η : ℝ ↦ -c * (η ^ 3 * Real.exp (-(1 * η)))) (Set.Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_Ioi 3 zero_lt_one).const_mul (-c)
    refine h3.congr_fun (fun η _ ↦ ?_) measurableSet_Ioi
    dsimp only [w, f]
    rw [one_mul]
    ring
  have hwef_int : IntegrableOn (fun η ↦ w η * Real.exp (f η)) (Set.Ioi 0) := by
    refine (integrableOn_mul_exp_neg_sub_sq_Ioi hc).congr_fun (fun η _ ↦ ?_) measurableSet_Ioi
    dsimp only [w, f]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hj := integral_exp_le_of_weight measurableSet_Ioi (by fun_prop)
    (fun η hη ↦ mul_nonneg hη.le (Real.exp_pos _).le) hw_int hZ zero_lt_one hwf_int hwef_int
  have h_eval : ∫ η in Set.Ioi (0 : ℝ), w η * f η = -6 * c := by
    have h3 := integral_pow_mul_exp_neg_Ioi (k := 4) (by omega) zero_lt_one
    have hcongr : ∫ η in Set.Ioi (0 : ℝ), w η * f η =
        -c * ∫ η in Set.Ioi (0 : ℝ), η ^ 3 * Real.exp (-(1 * η)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ ?_
      dsimp only [w, f]
      rw [one_mul]
      ring
    rw [hcongr, h3]
    norm_num
    ring
  have h_rhs : ∫ η in Set.Ioi (0 : ℝ), w η * Real.exp (f η) =
      ∫ η in Set.Ioi (0 : ℝ), η * Real.exp (-η - c * η ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ ?_
    dsimp only [w, f]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [h_eval, h_rhs, inv_one, one_mul, one_mul] at hj
  exact hj

/-- Integrability of `exp (-η - c * η^2)` on `(0, M]`. -/
theorem integrableOn_exp_neg_sub_sq_Ioc (M c : ℝ) :
    IntegrableOn (fun η : ℝ ↦ Real.exp (-η - c * η ^ 2)) (Set.Ioc 0 M) :=
  (by fun_prop : Continuous fun η : ℝ ↦ Real.exp (-η - c * η ^ 2)).integrableOn_Ioc

/-- Jensen lower bound on `(0, M]`: for `M > 0` and `c ≥ 0`,
`(1 - exp (-M)) * exp (-2 * c / (1 - exp (-M))) ≤ ∫ η in Ioc 0 M, exp (-η - c * η^2)`. -/
theorem integral_exp_neg_sub_sq_Ioc_ge {M c : ℝ} (hM : 0 < M) (hc : 0 ≤ c) :
    (1 - Real.exp (-M)) * Real.exp (-2 * c / (1 - Real.exp (-M))) ≤
      ∫ η in Set.Ioc (0 : ℝ) M, Real.exp (-η - c * η ^ 2) := by
  let w : ℝ → ℝ := fun η ↦ Real.exp (-η)
  let f : ℝ → ℝ := fun η ↦ -c * η ^ 2
  let Z : ℝ := 1 - Real.exp (-M)
  have hZ_pos : 0 < Z := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hM))
  have hw_int : IntegrableOn w (Set.Ioc 0 M) :=
    (by fun_prop : Continuous w).integrableOn_Ioc
  have hZ_eq : Z = ∫ η in Set.Ioc (0 : ℝ) M, w η := by
    rw [← intervalIntegral.integral_of_le hM.le]
    have hderiv : ∀ η ∈ Set.uIcc (0 : ℝ) M, HasDerivAt (fun t ↦ -Real.exp (-t)) (w η) η := by
      intro η _
      simpa [w] using (hasDerivAt_id' η).fun_neg.exp.fun_neg
    have hint : IntervalIntegrable w volume 0 M :=
      (by fun_prop : Continuous w).intervalIntegrable 0 M
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [neg_zero, Real.exp_zero, Z]
    ring
  have hwf_int : IntegrableOn (fun η ↦ w η * f η) (Set.Ioc 0 M) :=
    (by fun_prop : Continuous fun η ↦ w η * f η).integrableOn_Ioc
  have hwef_int : IntegrableOn (fun η ↦ w η * Real.exp (f η)) (Set.Ioc 0 M) :=
    (by fun_prop : Continuous fun η ↦ w η * Real.exp (f η)).integrableOn_Ioc
  have hj := integral_exp_le_of_weight measurableSet_Ioc (by fun_prop)
    (fun _ _ ↦ (Real.exp_pos _).le) hw_int hZ_eq hZ_pos hwf_int hwef_int
  have h_tail : ∫ η in Set.Ioc (0 : ℝ) M, η ^ 2 * Real.exp (-η) ≤ 2 := by
    have hle := setIntegral_mono_set (f := fun η : ℝ ↦ η ^ 2 * Real.exp (-η))
      (by simpa using integrableOn_pow_mul_exp_neg_Ioi 2 zero_lt_one)
      (Eventually.of_forall fun η ↦ mul_nonneg (sq_nonneg η) (Real.exp_pos _).le)
      (Eventually.of_forall fun η (hη : η ∈ Set.Ioc 0 M) ↦ hη.1)
    have heval := integral_pow_mul_exp_neg_Ioi (k := 3) (by omega) zero_lt_one
    simp only [Nat.reduceSub, Nat.factorial_two, Nat.cast_ofNat, one_mul, one_pow,
      div_one] at heval
    exact hle.trans_eq heval
  have h_exp_ge : -2 * c / Z ≤ Z⁻¹ * ∫ η in Set.Ioc (0 : ℝ) M, w η * f η := by
    have hint_eq : ∫ η in Set.Ioc (0 : ℝ) M, w η * f η =
        -c * ∫ η in Set.Ioc (0 : ℝ) M, η ^ 2 * Real.exp (-η) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun η _ ↦ ?_
      dsimp only [w, f]
      ring
    rw [hint_eq]
    have hmul : -2 * c ≤ -c * ∫ η in Set.Ioc (0 : ℝ) M, η ^ 2 * Real.exp (-η) := by nlinarith
    calc
      -2 * c / Z = Z⁻¹ * (-2 * c) := by ring
      _ ≤ Z⁻¹ * (-c * ∫ η in Set.Ioc (0 : ℝ) M, η ^ 2 * Real.exp (-η)) := by
        gcongr
  have h_rhs : ∫ η in Set.Ioc (0 : ℝ) M, w η * Real.exp (f η) =
      ∫ η in Set.Ioc (0 : ℝ) M, Real.exp (-η - c * η ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun η _ ↦ ?_
    dsimp only [w, f]
    rw [← Real.exp_add]
    ring_nf
  rw [h_rhs] at hj
  calc
    Z * Real.exp (-2 * c / Z) ≤ Z * Real.exp (Z⁻¹ * ∫ η in Set.Ioc (0 : ℝ) M, w η * f η) := by
      gcongr
    _ ≤ ∫ η in Set.Ioc (0 : ℝ) M, Real.exp (-η - c * η ^ 2) := hj

/-! ### Laplace concave integral upper bound -/

private lemma concave_quadratic_and_tail_bounds {H : ℝ → ℝ} (hH : ContDiffOn ℝ 2 H (Set.Ioi 0))
    {u₀ κ : ℝ} (hu₀ : 0 < u₀) (hH' : deriv H u₀ = 0) (hκ : 0 < κ)
    (hH''_κ : ∀ u ∈ Set.Ioc 0 (2 * u₀), deriv (deriv H) u ≤ -κ)
    (hH''_nonpos : ∀ u ∈ Set.Ioi 0, deriv (deriv H) u ≤ 0) :
    (∀ u ∈ Set.Ioc 0 (2 * u₀), H u ≤ H u₀ - κ / 2 * (u - u₀) ^ 2) ∧
      (∀ u ∈ Set.Ici (2 * u₀), H u ≤ H u₀ - (κ * u₀) * (u - 2 * u₀)) := by
  have hH_diff : DifferentiableOn ℝ H (Set.Ioi 0) :=
    hH.differentiableOn (by norm_num)
  have hH'_c1 : ContDiffOn ℝ 1 (deriv H) (Set.Ioi 0) :=
    hH.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hH'_diff : DifferentiableOn ℝ (deriv H) (Set.Ioi 0) :=
    hH'_c1.differentiableOn (by norm_num)
  have hH_has : ∀ u : ℝ, 0 < u → HasDerivAt H (deriv H u) u := fun u hu ↦
    (hH_diff.differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hH'_has : ∀ u : ℝ, 0 < u → HasDerivAt (deriv H) (deriv (deriv H) u) u := fun u hu ↦
    (hH'_diff.differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  let g' : ℝ → ℝ := fun u ↦ deriv H u + κ * (u - u₀)
  have hg'_deriv : ∀ u : ℝ, 0 < u → HasDerivAt g' (deriv (deriv H) u + κ) u := by
    intro u hu
    have hd : HasDerivAt (fun t : ℝ ↦ κ * (t - u₀)) κ u := by
      simpa using ((hasDerivAt_id' u).sub_const u₀).const_mul κ
    exact (hH'_has u hu).fun_add hd
  have hg'_cont : ContinuousOn g' (Set.Ioc 0 (2 * u₀)) := fun u hu ↦
    (hg'_deriv u hu.1).continuousAt.continuousWithinAt
  have hg'_anti : AntitoneOn g' (Set.Ioc 0 (2 * u₀)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (2 * u₀)) hg'_cont (fun u hu ↦ by
      rw [interior_Ioc] at hu
      exact (hg'_deriv u hu.1).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Ioc] at hu
    rw [(hg'_deriv u hu.1).deriv]
    linarith [hH''_κ u (Ioo_subset_Ioc_self hu)]
  have hg'0 : g' u₀ = 0 := by simp [g', hH']
  have hu₀_mem : u₀ ∈ Set.Ioc 0 (2 * u₀) := ⟨hu₀, by linarith⟩
  let g : ℝ → ℝ := fun u ↦ H u - H u₀ + κ / 2 * (u - u₀) ^ 2
  have hg_deriv : ∀ u : ℝ, 0 < u → HasDerivAt g (g' u) u := by
    intro u hu
    have hd1 : HasDerivAt (fun t : ℝ ↦ H t - H u₀) (deriv H u) u :=
      (hH_has u hu).sub_const (H u₀)
    have hd2 : HasDerivAt (fun t : ℝ ↦ κ / 2 * (t - u₀) ^ 2) (κ * (u - u₀)) u := by
      have hsq : HasDerivAt (fun t : ℝ ↦ (t - u₀) ^ 2) (2 * (u - u₀) ^ 1 * 1) u :=
        ((hasDerivAt_id' u).sub_const u₀).fun_pow 2
      convert hsq.const_mul (κ / 2) using 1
      ring
    exact hd1.fun_add hd2
  have hquad : ∀ u ∈ Set.Ioc 0 (2 * u₀), H u ≤ H u₀ - κ / 2 * (u - u₀) ^ 2 := by
    intro u hu
    rcases le_or_gt u u₀ with hu_le | hu_gt
    · have hg_mono : MonotoneOn g (Set.Ioc 0 u₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 u₀)
          (fun t ht ↦ (hg_deriv t ht.1).continuousAt.continuousWithinAt)
          (fun t ht ↦ by
            rw [interior_Ioc] at ht
            exact (hg_deriv t ht.1).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Ioc] at ht
        rw [(hg_deriv t ht.1).deriv, ← hg'0]
        exact hg'_anti ⟨ht.1, by linarith [ht.2]⟩ hu₀_mem ht.2.le
      have hgu : g u ≤ g u₀ := hg_mono ⟨hu.1, hu_le⟩ ⟨hu₀, le_rfl⟩ hu_le
      have hgu0 : g u₀ = 0 := by simp [g]
      dsimp only [g] at hgu
      linarith
    · have hg_anti : AntitoneOn g (Set.Icc u₀ (2 * u₀)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc u₀ (2 * u₀))
          (fun t ht ↦ (hg_deriv t (lt_of_lt_of_le hu₀ ht.1)).continuousAt.continuousWithinAt)
          (fun t ht ↦ by
            rw [interior_Icc] at ht
            exact (hg_deriv t (lt_trans hu₀ ht.1)).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hg_deriv t (lt_trans hu₀ ht.1)).deriv, ← hg'0]
        exact hg'_anti hu₀_mem ⟨lt_trans hu₀ ht.1, ht.2.le⟩ ht.1.le
      have hgu : g u ≤ g u₀ := hg_anti ⟨le_rfl, by linarith⟩ ⟨hu_gt.le, hu.2⟩ hu_gt.le
      have hgu0 : g u₀ = 0 := by simp [g]
      dsimp only [g] at hgu
      linarith
  have h2u₀_mem : 2 * u₀ ∈ Set.Ioc 0 (2 * u₀) := ⟨by positivity, le_rfl⟩
  have hderiv_2u₀ : deriv H (2 * u₀) ≤ -(κ * u₀) := by
    have hg'_le : g' (2 * u₀) ≤ g' u₀ := hg'_anti hu₀_mem h2u₀_mem (by linarith)
    rw [hg'0] at hg'_le
    dsimp only [g'] at hg'_le
    linarith
  have hH_2u₀ : H (2 * u₀) ≤ H u₀ := by
    have hq := hquad (2 * u₀) h2u₀_mem
    have hsq_nn : 0 ≤ κ / 2 * (2 * u₀ - u₀) ^ 2 := by positivity
    linarith
  have hH'_anti_all : AntitoneOn (deriv H) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hH'_diff.continuousOn (by
      rw [interior_Ioi]
      exact hH'_diff) fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    exact hH''_nonpos t ht
  let h : ℝ → ℝ := fun u ↦ H u + (κ * u₀) * (u - 2 * u₀)
  have hh_deriv : ∀ u : ℝ, 2 * u₀ ≤ u → HasDerivAt h (deriv H u + κ * u₀) u := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    have hd : HasDerivAt (fun t : ℝ ↦ (κ * u₀) * (t - 2 * u₀)) (κ * u₀) u := by
      simpa using ((hasDerivAt_id' u).sub_const (2 * u₀)).const_mul (κ * u₀)
    exact (hH_has u hu_pos).fun_add hd
  have hh_anti : AntitoneOn h (Set.Ici (2 * u₀)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (2 * u₀))
      (fun u hu ↦ (hh_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [interior_Ici] at hu
        exact (hh_deriv u hu.le).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ici] at hu
    rw [(hh_deriv u hu.le).deriv]
    have hu_gt : 2 * u₀ < u := Set.mem_Ioi.mp hu
    have hle : deriv H u ≤ deriv H (2 * u₀) :=
      hH'_anti_all (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by linarith)) hu_gt.le
    linarith
  have htail : ∀ u ∈ Set.Ici (2 * u₀), H u ≤ H u₀ - (κ * u₀) * (u - 2 * u₀) := by
    intro u hu
    have hhu : h u ≤ h (2 * u₀) := hh_anti (Set.mem_Ici.mpr le_rfl) hu hu
    have hh2 : h (2 * u₀) = H (2 * u₀) := by simp [h]
    dsimp only [h] at hhu
    linarith
  exact ⟨hquad, htail⟩

/-- Integrability of `exp (H u)` on `(0, ∞)` under global concavity and local strong concavity. -/
theorem integrableOn_exp_concave {H : ℝ → ℝ} (hH : ContDiffOn ℝ 2 H (Set.Ioi 0))
    {u₀ κ : ℝ} (hu₀ : 0 < u₀) (hH' : deriv H u₀ = 0) (hκ : 0 < κ)
    (hH''_κ : ∀ u ∈ Set.Ioc 0 (2 * u₀), deriv (deriv H) u ≤ -κ)
    (hH''_nonpos : ∀ u ∈ Set.Ioi 0, deriv (deriv H) u ≤ 0) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (H u)) (Set.Ioi 0) := by
  have hbds := concave_quadratic_and_tail_bounds hH hu₀ hH' hκ hH''_κ hH''_nonpos
  have hH_cont : ContinuousOn (fun u : ℝ ↦ Real.exp (H u)) (Set.Ioi 0) :=
    Real.continuous_exp.comp_continuousOn hH.continuousOn
  have hint_left : IntegrableOn (fun u : ℝ ↦ Real.exp (H u)) (Set.Ioc 0 (2 * u₀)) := by
    refine (integrableOn_const (C := Real.exp (H u₀)) measure_Ioc_lt_top.ne).mono'
      ((hH_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    linarith [hbds.1 u hu, show 0 ≤ κ / 2 * (u - u₀) ^ 2 by positivity]
  have hint_right : IntegrableOn (fun u : ℝ ↦ Real.exp (H u)) (Set.Ioi (2 * u₀)) := by
    have hdom : IntegrableOn
        (fun u : ℝ ↦ Real.exp (H u₀ + 2 * κ * u₀ ^ 2) * Real.exp (-(κ * u₀) * u))
        (Set.Ioi (2 * u₀)) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hκ hu₀)) (2 * u₀)).const_mul _
    refine hdom.mono'
      ((hH_cont.mono (Ioi_subset_Ioi (by linarith))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have ht := hbds.2 u (Set.mem_Ioi.mp hu).le
    linarith
  rw [← Ioc_union_Ioi_eq_Ioi (show 0 ≤ 2 * u₀ by positivity)]
  exact hint_left.union hint_right

/-- Laplace concave upper bound: for `H` `C^2` on `(0, ∞)` with `H'(u₀) = 0`, `H'' ≤ -κ` on
`(0, 2 u₀]`, and `H'' ≤ 0` on `(0, ∞)`,
`∫ u in Ioi 0, exp (H u) ≤ exp (H u₀) * (√(2 * π / κ) + (κ * u₀)⁻¹)`. -/
theorem integral_exp_concave_le {H : ℝ → ℝ} (hH : ContDiffOn ℝ 2 H (Set.Ioi 0))
    {u₀ κ : ℝ} (hu₀ : 0 < u₀) (hH' : deriv H u₀ = 0) (hκ : 0 < κ)
    (hH''_κ : ∀ u ∈ Set.Ioc 0 (2 * u₀), deriv (deriv H) u ≤ -κ)
    (hH''_nonpos : ∀ u ∈ Set.Ioi 0, deriv (deriv H) u ≤ 0) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (H u) ≤
      Real.exp (H u₀) * (Real.sqrt (2 * Real.pi / κ) + (κ * u₀)⁻¹) := by
  have hbds := concave_quadratic_and_tail_bounds hH hu₀ hH' hκ hH''_κ hH''_nonpos
  have hint_all := integrableOn_exp_concave hH hu₀ hH' hκ hH''_κ hH''_nonpos
  have hint_left : IntegrableOn (fun u : ℝ ↦ Real.exp (H u)) (Set.Ioc 0 (2 * u₀)) :=
    hint_all.mono_set Ioc_subset_Ioi_self
  have hint_right : IntegrableOn (fun u : ℝ ↦ Real.exp (H u)) (Set.Ioi (2 * u₀)) :=
    hint_all.mono_set (Ioi_subset_Ioi (by positivity))
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), Real.exp (H u) =
      (∫ u in Set.Ioc 0 (2 * u₀), Real.exp (H u)) +
        ∫ u in Set.Ioi (2 * u₀), Real.exp (H u) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show 0 ≤ 2 * u₀ by positivity)]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_left hint_right
  have hleft_le : ∫ u in Set.Ioc 0 (2 * u₀), Real.exp (H u) ≤
      Real.exp (H u₀) * Real.sqrt (2 * Real.pi / κ) := by
    have hint_g : IntegrableOn
        (fun u : ℝ ↦ Real.exp (H u₀) * Real.exp (-(κ / 2) * (u - u₀) ^ 2))
        (Set.Ioc 0 (2 * u₀)) :=
      (by fun_prop : Continuous fun u : ℝ ↦
        Real.exp (H u₀) * Real.exp (-(κ / 2) * (u - u₀) ^ 2)).integrableOn_Ioc
    have h1 : ∫ u in Set.Ioc 0 (2 * u₀), Real.exp (H u) ≤
        ∫ u in Set.Ioc 0 (2 * u₀), Real.exp (H u₀) * Real.exp (-(κ / 2) * (u - u₀) ^ 2) := by
      refine setIntegral_mono_on hint_left hint_g measurableSet_Ioc fun u hu ↦ ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hbds.1 u hu])
    have h2 : ∫ u in Set.Ioc 0 (2 * u₀), Real.exp (H u₀) * Real.exp (-(κ / 2) * (u - u₀) ^ 2) =
        Real.exp (H u₀) * ∫ u in Set.Ioc (-u₀) u₀, Real.exp (-(κ / 2) * u ^ 2) := by
      rw [integral_const_mul,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * u₀)]
      rw [intervalIntegral.integral_comp_sub_right (fun u ↦ Real.exp (-(κ / 2) * u ^ 2)) u₀]
      rw [show (0 : ℝ) - u₀ = -u₀ by ring, show 2 * u₀ - u₀ = u₀ by ring]
      rw [intervalIntegral.integral_of_le (by linarith : -u₀ ≤ u₀)]
    have h3 : ∫ u in Set.Ioc (-u₀) u₀, Real.exp (-(κ / 2) * u ^ 2) ≤
        Real.sqrt (2 * Real.pi / κ) := by
      have hfull : ∫ u in Set.Ioc (-u₀) u₀, Real.exp (-(κ / 2) * u ^ 2) ≤
          ∫ u : ℝ, Real.exp (-(κ / 2) * u ^ 2) :=
        setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity))
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      rw [integral_gaussian (κ / 2), show Real.pi / (κ / 2) = 2 * Real.pi / κ by ring] at hfull
      exact hfull
    calc
      ∫ u in Set.Ioc 0 (2 * u₀), Real.exp (H u) ≤
          Real.exp (H u₀) * ∫ u in Set.Ioc (-u₀) u₀, Real.exp (-(κ / 2) * u ^ 2) :=
        h1.trans_eq h2
      _ ≤ Real.exp (H u₀) * Real.sqrt (2 * Real.pi / κ) := by gcongr
  have hright_le : ∫ u in Set.Ioi (2 * u₀), Real.exp (H u) ≤ Real.exp (H u₀) * (κ * u₀)⁻¹ := by
    have hC_int : IntegrableOn
        (fun u : ℝ ↦ Real.exp (H u₀ + 2 * κ * u₀ ^ 2) * Real.exp (-(κ * u₀) * u))
        (Set.Ioi (2 * u₀)) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hκ hu₀)) (2 * u₀)).const_mul _
    have h1 : ∫ u in Set.Ioi (2 * u₀), Real.exp (H u) ≤
        ∫ u in Set.Ioi (2 * u₀),
          Real.exp (H u₀ + 2 * κ * u₀ ^ 2) * Real.exp (-(κ * u₀) * u) := by
      refine setIntegral_mono_on hint_right hC_int measurableSet_Ioi fun u hu ↦ ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hbds.2 u hu.le])
    have h2 : ∫ u in Set.Ioi (2 * u₀),
          Real.exp (H u₀ + 2 * κ * u₀ ^ 2) * Real.exp (-(κ * u₀) * u) =
        Real.exp (H u₀) * (κ * u₀)⁻¹ := by
      rw [integral_const_mul,
        integral_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hκ hu₀)) (2 * u₀)]
      have hexp_cancel : Real.exp (H u₀ + 2 * κ * u₀ ^ 2) *
          Real.exp (-(κ * u₀) * (2 * u₀)) = Real.exp (H u₀) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        Real.exp (H u₀ + 2 * κ * u₀ ^ 2) *
            (-Real.exp (-(κ * u₀) * (2 * u₀)) / -(κ * u₀)) =
          (Real.exp (H u₀ + 2 * κ * u₀ ^ 2) * Real.exp (-(κ * u₀) * (2 * u₀))) *
            (κ * u₀)⁻¹ := by ring
        _ = Real.exp (H u₀) * (κ * u₀)⁻¹ := by rw [hexp_cancel]
    exact h1.trans_eq h2
  rw [hsplit]
  linarith [mul_add (Real.exp (H u₀)) (Real.sqrt (2 * Real.pi / κ)) (κ * u₀)⁻¹]

end Papers.arxiv_2406_10319
