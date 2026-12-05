module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "Asymptotic expansions for the
   reciprocal Hardy-Littlewood logarithmic integrals", arXiv:2412.19866,
   https://arxiv.org/abs/2412.19866. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.Asymptotics.AsymptoticExpansion
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Exponential and Hardy–Littlewood Logarithmic Integrals

This module formalizes Section 2 (`main.tex:271-312`) of Glenn Bruda,
*"Asymptotic expansions for the reciprocal Hardy-Littlewood logarithmic integrals"*
(`arXiv:2412.19866`), reusing `Real.cauchyExpIntegral` and `Real.pvLogIntegral` from
`PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic` (and bridging to
`TauCeti.Real.logIntegral`):

- **Definition 2.3** (`main.tex:271-277`): the exponential integral
  $\mathrm{Ei}(x) = \dashint_{-\infty}^x \frac{e^t}{t}\,dt$ (`expIntegral`, aliasing
  `Real.cauchyExpIntegral`) as a Cauchy principal value, with convergence
  (`tendsto_cauchyPVEiApprox`) and derivative (`hasDerivAt_expIntegral`).
- **Proposition 2.4** (`main.tex:279-284`, DLMF 6.12.2): the Poincaré asymptotic expansion
  $\mathrm{Ei}(x) \sim \frac{e^x}{x}\sum_{n \ge 0} \frac{n!}{x^n}$ as $x \to +\infty$
  (`expIntegral_hasAsymptoticExpansion`), proved unconditionally by repeated integration by parts.
- **Definition 2.5** (`main.tex:287-293`): the logarithmic integral $\mathrm{li}(x)$ (`logIntegral`,
  aliasing `Real.pvLogIntegral`, $k = 1$) satisfying $\mathrm{li}(x) = \mathrm{Ei}(\log x)$
  (`logIntegral_eq_expIntegral_log`), together with the proof that the literal Cauchy principal
  value of $\int_0^x (\log t)^{-k}\,dt$ diverges to $+\infty$ for every $k \ge 2$ and $x > 1$
  (`tendsto_cauchyPVLiApprox_atTop`, `not_exists_limit_cauchyPVLiApprox`).
- **Lemma 2.6** (`main.tex:295-312`): proved in full generality for both
  1. the genuine Hadamard finite-part regularization `liFinitePart k x` on $(0, 1) \cup (1, \infty)$
     (`liFinitePart_eq`), which equals `logIntegral` at $k = 1$ and $\int_0^x (\log t)^{-k}\,dt$
     on $(0, 1)$; and
  2. the offset Hardy–Littlewood integral `offsetLogIntegral k c x := ∫ t in c..x, (log t)⁻¹ ^ k`
     for any $c > 1$ (`offsetLogIntegral_eq_sub_liFinitePart`, matching Conjecture 1.3 at $c = 2$
     and `TauCeti.Real.logIntegral` at $k = 1, c = 2$).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace Papers.arxiv_2412_19866

/-! ### Section 1: Asymptotic Expansion (Definition 1.1, `main.tex:141-150`) -/

/-- A Poincaré asymptotic sequence `φ : ℕ → α → E` along a filter `l` satisfying
`φ (n + 1) =o[l] φ n` for every `n : ℕ` (Definition 1.1, `main.tex:141-142`), reusing
`Asymptotics.IsAsymptoticSeq` from `PaperLib.Analysis.Asymptotics.AsymptoticExpansion`. -/
abbrev IsAsymptoticSeq {α E : Type*} [Norm E] (l : Filter α) (φ : ℕ → α → E) : Prop :=
  Asymptotics.IsAsymptoticSeq l φ

/-- `f` has the Poincaré asymptotic expansion `∑_{n ≥ 0} a n • φ n` along `l`
(Definition 1.1, `main.tex:141-150`), reusing `Asymptotics.HasAsymptoticExpansion` from
`PaperLib.Analysis.Asymptotics.AsymptoticExpansion`. -/
abbrev HasAsymptoticExpansion {α 𝕜 E : Type*} [SeminormedAddCommGroup E] [SMul 𝕜 E]
    (l : Filter α) (f : α → E) (a : ℕ → 𝕜) (φ : ℕ → α → E) : Prop :=
  Asymptotics.HasAsymptoticExpansion l f a φ

/-! ### Section 2.1: Exponential Integral (Definition 2.3) and Proposition 2.4 -/

/-- The Cauchy principal value approximant for the exponential integral `Ei(x)` (Definition 2.3,
`main.tex:271-277`). For `x < 0` the integral is proper on `(-∞, x]`; for `x > 0` it excises the
symmetric interval `(-ε, ε)` around `0`. -/
noncomputable def cauchyPVEiApprox (x ε : ℝ) : ℝ :=
  if x < 0 then
    ∫ t in Iic x, Real.exp t / t
  else
    (∫ t in Iic (-ε), Real.exp t / t) + ∫ t in ε..x, Real.exp t / t

/-- Evaluation of `cauchyPVEiApprox` on the negative half-line `x < 0`. -/
theorem cauchyPVEiApprox_of_neg {x : ℝ} (hx : x < 0) (ε : ℝ) :
    cauchyPVEiApprox x ε = ∫ t in Iic x, Real.exp t / t := by
  simp [cauchyPVEiApprox, hx]

/-- Evaluation of `cauchyPVEiApprox` for `0 ≤ x`. -/
theorem cauchyPVEiApprox_of_nonneg {x : ℝ} (hx : 0 ≤ x) (ε : ℝ) :
    cauchyPVEiApprox x ε =
      (∫ t in Iic (-ε), Real.exp t / t) + ∫ t in ε..x, Real.exp t / t := by
  rw [cauchyPVEiApprox, ite_eq_right fun h ↦ absurd h (not_lt.mpr hx)]

/-- The exponential integral $\mathrm{Ei}(x) = \dashint_{-\infty}^x \frac{e^t}{t}\,dt$
(Definition 2.3, `main.tex:271-277`), reusing `Real.cauchyExpIntegral` from
`PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic`. -/
noncomputable abbrev expIntegral : ℝ → ℝ :=
  Real.cauchyExpIntegral

/-- Derivative of `expIntegral`: `(d/dx) Ei(x) = e^x / x` for every `x ≠ 0`. -/
theorem hasDerivAt_expIntegral {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt expIntegral (Real.exp x / x) x :=
  Real.hasDerivAt_cauchyExpIntegral hx

/-- Exact formula for `expIntegral x` when `x < 0`: `Ei(x) = ∫_{-∞}^x (e^t / t) dt`. -/
theorem expIntegral_of_neg {x : ℝ} (hx : x < 0) :
    expIntegral x = ∫ t in Iic x, Real.exp t / t := by
  rw [expIntegral, Real.cauchyExpIntegral_eq_neg_expIntegralE1_neg hx, Real.expIntegralE1_apply]
  have hpre : (Neg.neg ⁻¹' Iio x : Set ℝ) = Ioi (-x) := by
    ext t
    simp only [mem_preimage, mem_Iio, mem_Ioi]
    constructor <;> intro h <;> linarith
  have hmap := MeasureTheory.setIntegral_map (μ := (volume : Measure ℝ)) (g := Neg.neg)
    (f := fun t : ℝ ↦ Real.exp t / t) (s := Iio x) measurableSet_Iio
    (Measurable.aestronglyMeasurable (by fun_prop)) measurable_neg.aemeasurable
  rw [Measure.map_neg_eq_self, hpre] at hmap
  rw [← MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic, hmap, ← MeasureTheory.integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-- Convergence of the Cauchy principal value defining `expIntegral x` for every `x ≠ 0`
(Definition 2.3, `main.tex:271-277`). -/
theorem tendsto_cauchyPVEiApprox {x : ℝ} (hx : x ≠ 0) :
    Tendsto (cauchyPVEiApprox x) (𝓝[>] (0 : ℝ)) (𝓝 (expIntegral x)) := by
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · have hconst : cauchyPVEiApprox x = fun _ ↦ expIntegral x := by
      ext ε
      rw [cauchyPVEiApprox_of_neg hxneg, expIntegral_of_neg hxneg]
    rw [hconst]
    exact tendsto_const_nhds
  · refine (Real.tendsto_cauchyPV_expIntegral_Iio hxpos).congr fun ε ↦ ?_
    rw [cauchyPVEiApprox_of_nonneg hxpos.le,
      MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic]

/-- Difference of `expIntegral` on `(0, ∞)` equals the definite integral `∫_a^b (e^t / t) dt`. -/
theorem expIntegral_sub_expIntegral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    expIntegral b - expIntegral a = ∫ t in a..b, Real.exp t / t := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt expIntegral (Real.exp t / t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (lt_min ha hb) ht.left
    exact hasDerivAt_expIntegral ht0.ne'
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp t / t) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have ht0 : 0 < t := lt_of_lt_of_le (lt_min ha hb) ht.left
    exact (Real.continuous_exp.continuousAt.div continuousAt_id ht0.ne').continuousWithinAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-- Exact integral formula for `expIntegral x` when `x > 0`:
`Ei(x) = Ei(1) + ∫_1^x (e^t / t) dt`. -/
theorem expIntegral_eq_add_integral_one {x : ℝ} (hx : 0 < x) :
    expIntegral x = expIntegral 1 + ∫ t in (1 : ℝ)..x, Real.exp t / t := by
  linarith [expIntegral_sub_expIntegral zero_lt_one hx]

/-! #### Proposition 2.4 (`exp_int_asymptotic_expansion`, DLMF 6.12.2) -/

private lemma integral_exp_div_pow_step {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 1 ≤ x) :
    (∫ t in (1 : ℝ)..x, Real.exp t / t ^ m) =
      Real.exp x / x ^ m - Real.exp 1 +
        (m : ℝ) * ∫ t in (1 : ℝ)..x, Real.exp t / t ^ (m + 1) := by
  have hu : ∀ t ∈ [[(1 : ℝ), x]],
      HasDerivAt (fun s : ℝ ↦ s⁻¹ ^ m) (-((m : ℝ) * t⁻¹ ^ (m + 1))) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have htne : t ≠ 0 := by linarith [ht.left]
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv htne
    have hpow := hinv.pow m
    have hsimp : (m : ℝ) * t⁻¹ ^ (m - 1) * -(t ^ 2)⁻¹ = -((m : ℝ) * t⁻¹ ^ (m + 1)) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
      have h1 : t⁻¹ ^ (r + 1 - 1) = t⁻¹ ^ r := by simp
      rw [h1, inv_pow, inv_pow]
      field_simp [htne]
      rw [Nat.succ_eq_add_one, pow_succ]
      ring
    rwa [hsimp] at hpow
  have hv : ∀ t ∈ [[(1 : ℝ), x]], HasDerivAt Real.exp (Real.exp t) t :=
    fun t _ ↦ Real.hasDerivAt_exp t
  have hu' : IntervalIntegrable (fun t : ℝ ↦ -((m : ℝ) * t⁻¹ ^ (m + 1))) volume 1 x := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    rw [uIcc_of_le hx] at ht
    have htne : t ≠ 0 := by linarith [ht.left]
    exact (((continuousAt_id.inv₀ htne).pow (m + 1)).const_mul (m : ℝ)).neg.continuousWithinAt
  have hv' : IntervalIntegrable Real.exp volume 1 x := Real.continuous_exp.intervalIntegrable 1 x
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hL : (∫ t in (1 : ℝ)..x, t⁻¹ ^ m * Real.exp t) =
      ∫ t in (1 : ℝ)..x, Real.exp t / t ^ m := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [div_eq_mul_inv, inv_pow, mul_comm]
  have hR : (∫ t in (1 : ℝ)..x, -((m : ℝ) * t⁻¹ ^ (m + 1)) * Real.exp t) =
      -((m : ℝ) * ∫ t in (1 : ℝ)..x, Real.exp t / t ^ (m + 1)) := by
    have hfn : (fun t : ℝ ↦ -((m : ℝ) * t⁻¹ ^ (m + 1)) * Real.exp t) =
        fun t : ℝ ↦ -(m : ℝ) * (Real.exp t / t ^ (m + 1)) := by
      ext t; rw [div_eq_mul_inv, inv_pow]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
    ring
  rw [hL, hR] at hibp
  have hb : x⁻¹ ^ m * Real.exp x - (1 : ℝ)⁻¹ ^ m * Real.exp 1 =
      Real.exp x / x ^ m - Real.exp 1 := by
    rw [inv_one, one_pow, one_mul, inv_pow, div_eq_mul_inv, mul_comm]
  linarith [hibp, hb]

private lemma integral_exp_div_id_expansion (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∫ t in (1 : ℝ)..x, Real.exp t / t) =
      (∑ n ∈ Finset.range N, (n.factorial : ℝ) * (Real.exp x / x ^ (n + 1) - Real.exp 1)) +
        (N.factorial : ℝ) * ∫ t in (1 : ℝ)..x, Real.exp t / t ^ (N + 1) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hstep := integral_exp_div_pow_step (m := N + 1) (Nat.succ_pos N) hx
    rw [hstep]
    push_cast
    ring

private lemma integral_exp_div_pow_bound (N : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    ‖∫ t in (1 : ℝ)..x, Real.exp t / t ^ (N + 1)‖ ≤
      (x / 2) * Real.exp (x / 2) + (2 : ℝ) ^ (N + 1) * (Real.exp x / x ^ (N + 1)) := by
  have hx1 : 1 ≤ x / 2 := by linarith
  have hxh : x / 2 ≤ x := by linarith
  have hcont : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      ContinuousOn (fun t : ℝ ↦ Real.exp t / t ^ (N + 1)) (uIcc a b) := by
    intro a b ha hab t ht
    rw [uIcc_of_le hab] at ht
    have htne : t ≠ 0 := by linarith [ht.left]
    exact (Real.continuous_exp.continuousAt.div (continuousAt_id.pow (N + 1))
      (pow_ne_zero _ htne)).continuousWithinAt
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp t / t ^ (N + 1)) volume 1 (x / 2) :=
    (hcont 1 (x / 2) le_rfl hx1).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp t / t ^ (N + 1)) volume (x / 2) x :=
    (hcont (x / 2) x hx1 hxh).intervalIntegrable
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hnorm1 : ‖∫ t in (1 : ℝ)..(x / 2), Real.exp t / t ^ (N + 1)‖ ≤
        Real.exp (x / 2) * |x / 2 - 1| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le hx1] at ht
      have ht1 : 1 ≤ t := ht.left.le
      have hpow : 1 ≤ t ^ (N + 1) := one_le_pow₀ ht1
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos t) (by positivity))]
      exact (div_le_self (Real.exp_pos t).le hpow).trans (Real.exp_le_exp.mpr ht.right)
    have habs : |x / 2 - 1| ≤ x / 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    calc ‖∫ t in (1 : ℝ)..(x / 2), Real.exp t / t ^ (N + 1)‖
        ≤ Real.exp (x / 2) * |x / 2 - 1| := hnorm1
      _ ≤ Real.exp (x / 2) * (x / 2) := mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
      _ = (x / 2) * Real.exp (x / 2) := mul_comm _ _
  · have hnonneg : 0 ≤ ∫ t in (x / 2)..x, Real.exp t / t ^ (N + 1) :=
      intervalIntegral.integral_nonneg hxh fun t ht ↦
        div_nonneg (Real.exp_pos t).le (pow_nonneg (by linarith [ht.left]) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hle : (∫ t in (x / 2)..x, Real.exp t / t ^ (N + 1)) ≤
        ∫ t in (x / 2)..x, ((2 : ℝ) ^ (N + 1) / x ^ (N + 1)) * Real.exp t := by
      refine intervalIntegral.integral_mono_on hxh hi2
        ((Real.continuous_exp.const_mul _).intervalIntegrable (x / 2) x) fun t ht ↦ ?_
      have htx : x / 2 ≤ t := ht.left
      have hpos : 0 < x / 2 := by linarith
      have hpow : (x / 2) ^ (N + 1) ≤ t ^ (N + 1) := pow_le_pow_left₀ hpos.le htx (N + 1)
      have hinv : (t ^ (N + 1))⁻¹ ≤ ((x / 2) ^ (N + 1))⁻¹ :=
        inv_anti₀ (pow_pos hpos _) hpow
      have hdiv : ((x / 2) ^ (N + 1))⁻¹ = (2 : ℝ) ^ (N + 1) / x ^ (N + 1) := by
        rw [div_pow, inv_div]
      rw [div_eq_mul_inv, mul_comm, ← hdiv]
      exact mul_le_mul_of_nonneg_right hinv (Real.exp_pos t).le
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_exp]
    have hexp : Real.exp x - Real.exp (x / 2) ≤ Real.exp x := by
      linarith [Real.exp_pos (x / 2)]
    calc ((2 : ℝ) ^ (N + 1) / x ^ (N + 1)) * (Real.exp x - Real.exp (x / 2))
        ≤ ((2 : ℝ) ^ (N + 1) / x ^ (N + 1)) * Real.exp x :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (2 : ℝ) ^ (N + 1) * (Real.exp x / x ^ (N + 1)) := by ring

/-- The exponential-integral asymptotic scale `φ n x = e^x / x^(n + 1)` is a Poincaré asymptotic
sequence as `x → +∞`. -/
theorem isAsymptoticSeq_expIntegralScale :
    Asymptotics.IsAsymptoticSeq (atTop : Filter ℝ) (fun n x ↦ Real.exp x / x ^ (n + 1)) := by
  rw [Asymptotics.isAsymptoticSeq_iff]
  intro n
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hne : x ≠ 0 := hx.ne'
    have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    field_simp [hne, hexp]
    rw [pow_succ']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx hzero
    exact absurd hzero (div_pos (Real.exp_pos x) (pow_pos hx _)).ne'

/-- Proposition 2.4 (`exp_int_asymptotic_expansion`, `main.tex:279-284`, DLMF 6.12.2):
as `x → +∞`, $\mathrm{Ei}(x) \sim \frac{e^x}{x}\sum_{n \ge 0} \frac{n!}{x^n}$. -/
theorem expIntegral_hasAsymptoticExpansion :
    Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ) expIntegral
      (fun n ↦ (n.factorial : ℝ)) (fun n x ↦ Real.exp x / x ^ (n + 1)) := by
  rw [Asymptotics.hasAsymptoticExpansion_iff_forall_isBigO isAsymptoticSeq_expIntegralScale]
  intro N
  have hconst_O : (fun _ : ℝ ↦
      expIntegral 1 - ∑ n ∈ Finset.range N, (n.factorial : ℝ) * Real.exp 1)
      =O[atTop] (fun x : ℝ ↦ Real.exp x / x ^ (N + 1)) := by
    have htend : Tendsto (fun x : ℝ ↦ x ^ (N + 1) * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 1)
    have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] (fun x : ℝ ↦ Real.exp x / x ^ (N + 1)) := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · refine htend.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.exp_neg, div_div_eq_mul_div, one_mul, div_eq_mul_inv]
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx hzero
        exact absurd hzero (div_pos (Real.exp_pos x) (pow_pos hx _)).ne'
    simpa [smul_eq_mul] using
      (h1.isBigO.const_mul_left
        (expIntegral 1 - ∑ n ∈ Finset.range N, (n.factorial : ℝ) * Real.exp 1))
  have hhalf_O : (fun x : ℝ ↦ (x / 2) * Real.exp (x / 2))
      =O[atTop] (fun x : ℝ ↦ Real.exp x / x ^ (N + 1)) := by
    have htend : Tendsto (fun x : ℝ ↦ (x / 2) ^ (N + 2) * Real.exp (-(x / 2))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 2)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have hscaled : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ (N + 1) *
        ((x / 2) ^ (N + 2) * Real.exp (-(x / 2)))) atTop (𝓝 0) := by
      simpa using htend.const_mul ((2 : ℝ) ^ (N + 1))
    have ho : (fun x : ℝ ↦ (x / 2) * Real.exp (x / 2))
        =o[atTop] (fun x : ℝ ↦ Real.exp x / x ^ (N + 1)) := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · refine hscaled.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hexp : Real.exp (x / 2) / Real.exp x = Real.exp (-(x / 2)) := by
          rw [← Real.exp_sub]; ring_nf
        have hpow : (x / 2) ^ (N + 2) = (x / 2) * (x / 2) ^ (N + 1) := pow_succ' (x / 2) (N + 1)
        calc (2 : ℝ) ^ (N + 1) * ((x / 2) ^ (N + 2) * Real.exp (-(x / 2)))
            = (2 : ℝ) ^ (N + 1) *
                ((x / 2) * (x / 2) ^ (N + 1) * (Real.exp (x / 2) / Real.exp x)) := by
              rw [hpow, hexp]
          _ = (x / 2) * Real.exp (x / 2) / (Real.exp x / x ^ (N + 1)) := by
              rw [div_pow]
              field_simp [hx.ne', (Real.exp_pos x).ne']
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx hzero
        exact absurd hzero (div_pos (Real.exp_pos x) (pow_pos hx _)).ne'
    exact ho.isBigO
  have htail_O : (fun x : ℝ ↦ ∫ t in (1 : ℝ)..x, Real.exp t / t ^ (N + 1))
      =O[atTop] (fun x : ℝ ↦ Real.exp x / x ^ (N + 1)) := by
    have hsum_O : (fun x : ℝ ↦ (x / 2) * Real.exp (x / 2) +
        (2 : ℝ) ^ (N + 1) * (Real.exp x / x ^ (N + 1)))
        =O[atTop] (fun x : ℝ ↦ Real.exp x / x ^ (N + 1)) :=
      hhalf_O.add ((Asymptotics.isBigO_refl _ _).const_mul_left _)
    refine Asymptotics.IsBigO.trans ?_ hsum_O
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [one_mul]
    exact (integral_exp_div_pow_bound N hx).trans (le_abs_self _)
  have hcomb := hconst_O.add (htail_O.const_mul_left (N.factorial : ℝ))
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  rw [expIntegral_eq_add_integral_one hx0, integral_exp_div_id_expansion N hx]
  simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Rescaled form of Proposition 2.4 (`main.tex:333`):
`x * exp (-x) * Ei(x) ~ ∑_{n ≥ 0} n! * x⁻¹ ^ n` as `x → +∞`. -/
theorem expIntegral_scaled_hasAsymptoticExpansion :
    Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ)
      (fun x ↦ x * Real.exp (-x) * expIntegral x)
      (fun n ↦ (n.factorial : ℝ)) (fun n x ↦ x⁻¹ ^ n) := by
  rw [Asymptotics.hasAsymptoticExpansion_iff]
  intro N
  have hN := Asymptotics.hasAsymptoticExpansion_iff.mp expIntegral_hasAsymptoticExpansion N
  have hmul := (Asymptotics.isBigO_refl (fun x : ℝ ↦ x * Real.exp (-x)) atTop).mul_isLittleO hN
  refine hmul.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [pow_succ', div_eq_mul_inv, mul_inv, ← inv_pow]
    have hxne : x ≠ 0 := hx.ne'
    calc x * Real.exp (-x) * ((n.factorial : ℝ) * (Real.exp x * (x⁻¹ * x⁻¹ ^ n)))
        = (n.factorial : ℝ) * ((x * x⁻¹) * (Real.exp (-x) * Real.exp x) * x⁻¹ ^ n) := by ring
      _ = (n.factorial : ℝ) * x⁻¹ ^ n := by rw [mul_inv_cancel₀ hxne, hexp, one_mul, one_mul]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hexp : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [pow_succ', div_eq_mul_inv, mul_inv, ← inv_pow]
    have hxne : x ≠ 0 := hx.ne'
    calc x * Real.exp (-x) * (Real.exp x * (x⁻¹ * x⁻¹ ^ N))
        = (x * x⁻¹) * (Real.exp (-x) * Real.exp x) * x⁻¹ ^ N := by ring
      _ = x⁻¹ ^ N := by rw [mul_inv_cancel₀ hxne, hexp, one_mul, one_mul]

/-! ### Section 2.2: Hardy–Littlewood Logarithmic Integrals (Definition 2.5) and Divergence -/

private lemma continuousOn_inv_log_pow_Icc {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha1 : a < 1) :
    ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹ ^ k) (Icc 0 a) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    have hzero : (Real.log (0 : ℝ))⁻¹ ^ k = 0 := by
      rw [Real.log_zero, inv_zero, zero_pow (Nat.pos_iff_ne_zero.mp hk)]
    rw [ContinuousWithinAt, hzero]
    have hlog : Tendsto Real.log (𝓝[>] (0 : ℝ)) atBot := Real.tendsto_log_nhdsGT_zero
    have hinv : Tendsto (fun u : ℝ ↦ (Real.log u)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp hlog
    have hpow : Tendsto (fun u : ℝ ↦ (Real.log u)⁻¹ ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [zero_pow (Nat.pos_iff_ne_zero.mp hk)] using hinv.pow k
    rw [Metric.tendsto_nhds] at hpow ⊢
    intro ε hε
    have hmem : ∀ᶠ u in 𝓝[>] (0 : ℝ), dist ((Real.log u)⁻¹ ^ k) 0 < ε := hpow ε hε
    rw [eventually_nhdsWithin_iff] at hmem ⊢
    filter_upwards [hmem] with u hu huIcc
    rcases eq_or_lt_of_le huIcc.left with rfl | hupos
    · rw [hzero, dist_self]
      exact hε
    · exact hu hupos
  · have htpos : 0 < t := lt_of_le_of_ne ht.left (Ne.symm ht0)
    have htlt1 : t < 1 := lt_of_le_of_lt ht.right ha1
    have hlogne : Real.log t ≠ 0 := (Real.log_neg htpos htlt1).ne
    exact (((Real.continuousAt_log htpos.ne').inv₀ hlogne).pow k).continuousWithinAt

private lemma continuousOn_inv_log_pow_of_gt_one {k : ℕ} {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹ ^ k) (uIcc a b) := by
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le (lt_min ha hb) ht.left
  have htpos : 0 < t := lt_trans zero_lt_one ht1
  have hlogne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  exact (((Real.continuousAt_log htpos.ne').inv₀ hlogne).pow k).continuousWithinAt

private lemma tendsto_integral_left_zero_of_continuousOn {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : ContinuousOn f (Icc 0 x)) :
    Tendsto (fun a : ℝ ↦ ∫ t in a..x, f t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..x, f t)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hMpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt : 0 < min x (ε / max M 1) := lt_min hx (div_pos hε hMpos)
  filter_upwards [Ioo_mem_nhdsGT hlt] with a ha
  have ha0 : 0 < a := ha.left
  have hax : a < x := lt_of_lt_of_le ha.right (min_le_left _ _)
  have haε : a < ε / max M 1 := lt_of_lt_of_le ha.right (min_le_right _ _)
  have hi1 : IntervalIntegrable f volume 0 a :=
    (hf.mono (by rw [uIcc_of_le ha0.le]; exact Icc_subset_Icc_right hax.le)).intervalIntegrable
  have hi2 : IntervalIntegrable f volume a x :=
    (hf.mono (by rw [uIcc_of_le hax.le]; exact Icc_subset_Icc_left ha0.le)).intervalIntegrable
  have hsub : (∫ t in a..x, f t) - (∫ t in (0 : ℝ)..x, f t) = -(∫ t in (0 : ℝ)..a, f t) := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  rw [Real.dist_eq, hsub, abs_neg]
  have hbound : ‖∫ t in (0 : ℝ)..a, f t‖ ≤ max M 1 * |a - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le ha0.le] at ht
    exact (hM t ⟨ht.left.le, ht.right.trans hax.le⟩).trans (le_max_left _ _)
  rw [sub_zero, abs_of_pos ha0] at hbound
  calc |∫ t in (0 : ℝ)..a, f t| = ‖∫ t in (0 : ℝ)..a, f t‖ := rfl
    _ ≤ max M 1 * a := hbound
    _ < max M 1 * (ε / max M 1) := mul_lt_mul_of_pos_left haε hMpos
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

/-- The literal Cauchy principal value approximant for $\dashint_0^x (\log t)^{-k}\,dt$
(Definition 2.5, `main.tex:287-293`). -/
noncomputable def cauchyPVLiApprox (k : ℕ) (x ε : ℝ) : ℝ :=
  if x < 1 then
    ∫ t in (0 : ℝ)..x, (Real.log t)⁻¹ ^ k
  else
    (∫ t in (0 : ℝ)..(1 - ε), (Real.log t)⁻¹ ^ k) +
      ∫ t in (1 + ε)..x, (Real.log t)⁻¹ ^ k

/-- Evaluation of `cauchyPVLiApprox` for `x < 1` (proper integral on `[0, x]`). -/
theorem cauchyPVLiApprox_of_lt_one (k : ℕ) {x : ℝ} (hx : x < 1) (ε : ℝ) :
    cauchyPVLiApprox k x ε = ∫ t in (0 : ℝ)..x, (Real.log t)⁻¹ ^ k := by
  simp [cauchyPVLiApprox, hx]

/-- Evaluation of `cauchyPVLiApprox` for `1 ≤ x` (symmetric excision around `t = 1`). -/
theorem cauchyPVLiApprox_of_one_le (k : ℕ) {x : ℝ} (hx : 1 ≤ x) (ε : ℝ) :
    cauchyPVLiApprox k x ε =
      (∫ t in (0 : ℝ)..(1 - ε), (Real.log t)⁻¹ ^ k) +
        ∫ t in (1 + ε)..x, (Real.log t)⁻¹ ^ k := by
  rw [cauchyPVLiApprox, ite_eq_right fun h ↦ absurd h (not_lt.mpr hx)]

/-- The usual logarithmic integral $\mathrm{li}(x) = \dashint_0^x \frac{dt}{\log t}$
(Definition 2.5 at `k = 1`, `main.tex:290-292`), reusing `Real.pvLogIntegral` from
`PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic`. -/
noncomputable abbrev logIntegral : ℝ → ℝ :=
  Real.pvLogIntegral

/-- Identity $\mathrm{li}(x) = \mathrm{Ei}(\log x)$ for all `x : ℝ`. -/
theorem logIntegral_eq_expIntegral_log (x : ℝ) :
    logIntegral x = expIntegral (Real.log x) :=
  Real.pvLogIntegral_eq_cauchyExpIntegral_log x

/-- Identity $\mathrm{Ei}(u) = \mathrm{li}(e^u)$ for all `u : ℝ` (`main.tex:338`). -/
theorem expIntegral_eq_logIntegral_exp (u : ℝ) :
    expIntegral u = logIntegral (Real.exp u) := by
  rw [logIntegral_eq_expIntegral_log, Real.log_exp]

/-- Derivative of `logIntegral`: `(d/dx) li(x) = (log x)⁻¹` for all `x > 0, x ≠ 1`. -/
theorem hasDerivAt_logIntegral {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    HasDerivAt logIntegral (Real.log x)⁻¹ x :=
  Real.hasDerivAt_pvLogIntegral hx0 hx1

/-- Convergence of the Cauchy principal value for `li(x)` (`k = 1`, Definition 2.5,
`main.tex:287-293`) to `Ei(log x)` for every `x > 0, x ≠ 1`. -/
theorem tendsto_cauchyPVLiApprox_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    Tendsto (cauchyPVLiApprox 1 x) (𝓝[>] (0 : ℝ)) (𝓝 (expIntegral (Real.log x))) := by
  rcases lt_or_gt_of_ne hx1 with hxlt | hxgt
  · have hconst : cauchyPVLiApprox 1 x = fun _ ↦ expIntegral (Real.log x) := by
      ext ε
      rw [cauchyPVLiApprox_of_lt_one 1 hxlt, expIntegral,
        ← Real.pvLogIntegral_eq_cauchyExpIntegral_log,
        Real.pvLogIntegral_eq_integral_of_mem_Ioo hx0 hxlt]
      simp only [pow_one]
    rw [hconst]
    exact tendsto_const_nhds
  · have hlim := Real.tendsto_cauchyPV_logIntegral hxgt
    rw [Real.pvLogIntegral_eq_cauchyExpIntegral_log] at hlim
    refine hlim.congr fun ε ↦ ?_
    rw [cauchyPVLiApprox_of_one_le 1 hxgt.le]
    simp only [pow_one]

/-! #### Divergence of the literal Cauchy principal value for `k ≥ 2` and `x > 1` -/

private lemma log_one_sub_ge_neg_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -(2 * t) ≤ Real.log (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have hinv_pos : 0 < (1 - t)⁻¹ := inv_pos.mpr hpos
  have hlog := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at hlog
  have hfrac : (1 - t)⁻¹ - 1 ≤ 2 * t := by
    have hmul : 1 - (1 - t) ≤ 2 * t * (1 - t) := by nlinarith
    have h1 : (1 - t)⁻¹ - 1 = t / (1 - t) := by
      field_simp [hpos.ne']
      ring
    rw [h1, div_le_iff₀ hpos]
    linarith
  linarith

private lemma inv_log_pair_lower_bound {k : ℕ} (hk : 2 ≤ k) {h : ℝ} (hh0 : 0 < h)
    (hh2 : h ≤ 1 / 2) :
    (2 : ℝ)⁻¹ ^ k * h⁻¹ ^ 2 ≤ (Real.log (1 - h))⁻¹ ^ k + (Real.log (1 + h))⁻¹ ^ k := by
  set a : ℝ := Real.log (1 + h)
  set b : ℝ := -Real.log (1 - h)
  have ha0 : 0 < a := Real.log_pos (by linarith)
  have hb0 : 0 < b := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have ha_le : a ≤ h := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + h)
    linarith
  have hb_le : b ≤ 2 * h := by
    have := log_one_sub_ge_neg_two_mul hh0.le hh2
    linarith
  have hba : h ^ 2 ≤ b - a := by
    have hsum : Real.log (1 - h) + Real.log (1 + h) = Real.log (1 - h ^ 2) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      ring_nf
    have hlog : Real.log (1 - h ^ 2) ≤ -h ^ 2 := by
      have := Real.log_le_sub_one_of_pos (by nlinarith : (0 : ℝ) < 1 - h ^ 2)
      linarith
    dsimp only [a, b]
    linarith
  have hab : a < b := by nlinarith
  have hlog_neg : Real.log (1 - h) = -b := by dsimp only [b]; ring
  rw [hlog_neg]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have heven : (-b)⁻¹ ^ (m + m) = b⁻¹ ^ (m + m) := by
      rw [inv_neg, neg_pow, Even.neg_one_pow ⟨m, rfl⟩, one_mul]
    rw [heven]
    have hpos_b : 0 ≤ b⁻¹ ^ (m + m) := by positivity
    have h1 : h⁻¹ ^ (m + m) ≤ a⁻¹ ^ (m + m) :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ ha0 ha_le) _
    have h2 : h⁻¹ ^ 2 ≤ h⁻¹ ^ (m + m) := by
      have hge1 : 1 ≤ h⁻¹ := by
        rw [one_le_inv₀ hh0]
        linarith
      exact pow_le_pow_right₀ hge1 hk
    have h3 : (2 : ℝ)⁻¹ ^ (m + m) * h⁻¹ ^ 2 ≤ 1 * h⁻¹ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · have hodd : (-b)⁻¹ ^ (2 * m + 1) = -(b⁻¹ ^ (2 * m + 1)) := by
      rw [inv_neg, neg_pow, Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul]
    rw [hodd, neg_add_eq_sub]
    have hpow_sub : (b - a) * a ^ (2 * m) ≤ b ^ (2 * m + 1) - a ^ (2 * m + 1) := by
      have hgeom : b ^ (2 * m + 1) - a ^ (2 * m + 1) =
          (b - a) * ∑ j ∈ Finset.range (2 * m + 1), b ^ j * a ^ (2 * m - j) := by
        have h := geom_sum₂_mul b a (2 * m + 1)
        rw [mul_comm] at h
        simpa using h.symm
      rw [hgeom]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have hmem : 0 ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      calc a ^ (2 * m) = b ^ 0 * a ^ (2 * m - 0) := by simp
        _ ≤ ∑ j ∈ Finset.range (2 * m + 1), b ^ j * a ^ (2 * m - j) :=
          Finset.single_le_sum (f := fun j ↦ b ^ j * a ^ (2 * m - j))
            (fun j _ ↦ by positivity) hmem
    have hdiff_eq : a⁻¹ ^ (2 * m + 1) - b⁻¹ ^ (2 * m + 1) =
        (b ^ (2 * m + 1) - a ^ (2 * m + 1)) / (a ^ (2 * m + 1) * b ^ (2 * m + 1)) := by
      rw [inv_pow, inv_pow]
      field_simp [ha0.ne', hb0.ne']
    rw [hdiff_eq]
    have hstep1 : (b - a) / (a * b ^ (2 * m + 1)) ≤
        (b ^ (2 * m + 1) - a ^ (2 * m + 1)) / (a ^ (2 * m + 1) * b ^ (2 * m + 1)) := by
      have hrewrite : (b - a) / (a * b ^ (2 * m + 1)) =
          ((b - a) * a ^ (2 * m)) / (a ^ (2 * m + 1) * b ^ (2 * m + 1)) := by
        have hapow : a ^ (2 * m + 1) = a * a ^ (2 * m) := pow_succ' a (2 * m)
        rw [hapow]
        field_simp [ha0.ne', hb0.ne']
      rw [hrewrite]
      exact div_le_div_of_nonneg_right hpow_sub (by positivity)
    have hdenom : a * b ^ (2 * m + 1) ≤ (2 : ℝ) ^ (2 * m + 1) * h ^ (2 * m + 2) := by
      have hbpow : b ^ (2 * m + 1) ≤ (2 * h) ^ (2 * m + 1) :=
        pow_le_pow_left₀ hb0.le hb_le _
      calc a * b ^ (2 * m + 1)
          ≤ h * (2 * h) ^ (2 * m + 1) := mul_le_mul ha_le hbpow (by positivity) hh0.le
        _ = (2 : ℝ) ^ (2 * m + 1) * h ^ (2 * m + 2) := by rw [mul_pow, pow_succ']; ring
    have hstep2 : h ^ 2 / ((2 : ℝ) ^ (2 * m + 1) * h ^ (2 * m + 2)) ≤
        (b - a) / (a * b ^ (2 * m + 1)) := by
      calc h ^ 2 / ((2 : ℝ) ^ (2 * m + 1) * h ^ (2 * m + 2))
          ≤ h ^ 2 / (a * b ^ (2 * m + 1)) :=
            div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) hdenom
        _ ≤ (b - a) / (a * b ^ (2 * m + 1)) :=
            div_le_div_of_nonneg_right hba (by positivity)
    have hstep3 : (2 : ℝ)⁻¹ ^ (2 * m + 1) * h⁻¹ ^ 2 ≤
        h ^ 2 / ((2 : ℝ) ^ (2 * m + 1) * h ^ (2 * m + 2)) := by
      have hsimp : h ^ 2 / ((2 : ℝ) ^ (2 * m + 1) * h ^ (2 * m + 2)) =
          (2 : ℝ)⁻¹ ^ (2 * m + 1) * h⁻¹ ^ (2 * m) := by
        rw [inv_pow, inv_pow]
        have hpow_split : h ^ (2 * m + 2) = h ^ 2 * h ^ (2 * m) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_split]
        field_simp [hh0.ne']
      rw [hsimp]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hge1 : 1 ≤ h⁻¹ := by rw [one_le_inv₀ hh0]; linarith
      exact pow_le_pow_right₀ hge1 (by omega)
    exact hstep3.trans (hstep2.trans hstep1)

/-- Counterexample to the Cauchy principal value formulation of Definition 2.5 (`main.tex:287-293`)
for `k ≥ 2` and `x > 1`: the symmetric principal-value approximant diverges to `+∞` as `ε → 0⁺`. -/
theorem tendsto_cauchyPVLiApprox_atTop {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 1 < x) :
    Tendsto (cauchyPVLiApprox k x) (𝓝[>] (0 : ℝ)) atTop := by
  set δ : ℝ := min (1 / 2 : ℝ) ((x - 1) / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_x : 1 + δ < x := by
    have : δ ≤ (x - 1) / 2 := min_le_right _ _
    linarith
  set C : ℝ :=
    (∫ t in (0 : ℝ)..(1 - δ), (Real.log t)⁻¹ ^ k) +
      ∫ t in (1 + δ)..x, (Real.log t)⁻¹ ^ k
  have hdiv : Tendsto (fun ε : ℝ ↦ C + (2 : ℝ)⁻¹ ^ k * (ε⁻¹ - δ⁻¹)) (𝓝[>] (0 : ℝ)) atTop := by
    have hinv : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hsub : Tendsto (fun ε : ℝ ↦ ε⁻¹ - δ⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      hinv.atTop_add tendsto_const_nhds
    have hmul : Tendsto (fun ε : ℝ ↦ (2 : ℝ)⁻¹ ^ k * (ε⁻¹ - δ⁻¹)) (𝓝[>] (0 : ℝ)) atTop :=
      hsub.const_mul_atTop (by positivity)
    exact tendsto_const_nhds.add_atTop hmul
  refine tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_ hdiv
  filter_upwards [Ioo_mem_nhdsGT hδ0] with ε hε
  have hε0 : 0 < ε := hε.left
  have hεδ : ε < δ := hε.right
  have hk1 : 1 ≤ k := by omega
  rw [cauchyPVLiApprox_of_one_le k hx.le]
  have hcontL : ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹ ^ k) (Icc 0 (1 - ε)) :=
    continuousOn_inv_log_pow_Icc hk1 (by linarith)
  have hsplitL : (∫ t in (0 : ℝ)..(1 - ε), (Real.log t)⁻¹ ^ k) =
      (∫ t in (0 : ℝ)..(1 - δ), (Real.log t)⁻¹ ^ k) +
        ∫ t in (1 - δ)..(1 - ε), (Real.log t)⁻¹ ^ k := by
    have hsub1 : uIcc (0 : ℝ) (1 - δ) ⊆ Icc 0 (1 - ε) := by
      rw [uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right (by linarith)
    have hsub2 : uIcc (1 - δ) (1 - ε) ⊆ Icc 0 (1 - ε) := by
      rw [uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left (by linarith)
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹ ^ k) volume 0 (1 - δ) :=
      (hcontL.mono hsub1).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹ ^ k) volume (1 - δ) (1 - ε) :=
      (hcontL.mono hsub2).intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hsplitR : (∫ t in (1 + ε)..x, (Real.log t)⁻¹ ^ k) =
      (∫ t in (1 + ε)..(1 + δ), (Real.log t)⁻¹ ^ k) +
        ∫ t in (1 + δ)..x, (Real.log t)⁻¹ ^ k := by
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹ ^ k) volume (1 + ε) (1 + δ) :=
      (continuousOn_inv_log_pow_of_gt_one (by linarith) (by linarith)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹ ^ k) volume (1 + δ) x :=
      (continuousOn_inv_log_pow_of_gt_one (by linarith) hx).intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hsubL : (∫ t in (1 - δ)..(1 - ε), (Real.log t)⁻¹ ^ k) =
      ∫ h in ε..δ, (Real.log (1 - h))⁻¹ ^ k :=
    (intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ (Real.log t)⁻¹ ^ k) (1 : ℝ)).symm
  have hsubR : (∫ t in (1 + ε)..(1 + δ), (Real.log t)⁻¹ ^ k) =
      ∫ h in ε..δ, (Real.log (1 + h))⁻¹ ^ k := by
    have h := intervalIntegral.integral_comp_add_left (fun t : ℝ ↦ (Real.log t)⁻¹ ^ k) (1 : ℝ)
      (a := ε) (b := δ)
    exact h.symm
  have hiL : IntervalIntegrable (fun h : ℝ ↦ (Real.log (1 - h))⁻¹ ^ k) volume ε δ := by
    refine ContinuousOn.intervalIntegrable ?_
    intro h hh
    rw [uIcc_of_le hεδ.le] at hh
    have hpos : 0 < 1 - h := by linarith [hh.right]
    have hlt1 : 1 - h < 1 := by linarith [hh.left]
    have hlogne : Real.log (1 - h) ≠ 0 := (Real.log_neg hpos hlt1).ne
    exact ((((Real.continuousAt_log hpos.ne').comp
      (continuousAt_const.sub continuousAt_id)).inv₀ hlogne).pow k).continuousWithinAt
  have hiR : IntervalIntegrable (fun h : ℝ ↦ (Real.log (1 + h))⁻¹ ^ k) volume ε δ := by
    refine ContinuousOn.intervalIntegrable ?_
    intro h hh
    rw [uIcc_of_le hεδ.le] at hh
    have hgt1 : 1 < 1 + h := by linarith [hh.left]
    have hpos : 0 < 1 + h := by linarith
    have hlogne : Real.log (1 + h) ≠ 0 := (Real.log_pos hgt1).ne'
    exact ((((Real.continuousAt_log hpos.ne').comp
      (continuousAt_const.add continuousAt_id)).inv₀ hlogne).pow k).continuousWithinAt
  have hiLower : IntervalIntegrable (fun h : ℝ ↦ (2 : ℝ)⁻¹ ^ k * h⁻¹ ^ 2) volume ε δ := by
    refine ContinuousOn.intervalIntegrable ?_
    intro h hh
    rw [uIcc_of_le hεδ.le] at hh
    have hne : h ≠ 0 := by linarith [hh.left]
    exact (((continuousAt_id.inv₀ hne).pow 2).const_mul _).continuousWithinAt
  have hmono : (∫ h in ε..δ, (2 : ℝ)⁻¹ ^ k * h⁻¹ ^ 2) ≤
      ∫ h in ε..δ, ((Real.log (1 - h))⁻¹ ^ k + (Real.log (1 + h))⁻¹ ^ k) := by
    refine intervalIntegral.integral_mono_on hεδ.le hiLower (hiL.add hiR) fun h hh ↦ ?_
    exact inv_log_pair_lower_bound hk (lt_of_lt_of_le hε0 hh.left) (hh.right.trans hδ_half)
  have heval : (∫ h in ε..δ, (2 : ℝ)⁻¹ ^ k * h⁻¹ ^ 2) = (2 : ℝ)⁻¹ ^ k * (ε⁻¹ - δ⁻¹) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ h ∈ uIcc ε δ, HasDerivAt (fun t : ℝ ↦ -t⁻¹) (h⁻¹ ^ 2) h := by
      intro h hh
      rw [uIcc_of_le hεδ.le] at hh
      have hne : h ≠ 0 := by linarith [hh.left]
      have hd := (hasDerivAt_inv hne).fun_neg
      simpa [inv_pow] using hd
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
      refine ContinuousOn.intervalIntegrable ?_
      intro h hh
      rw [uIcc_of_le hεδ.le] at hh
      have hne : h ≠ 0 := by linarith [hh.left]
      exact ((continuousAt_id.inv₀ hne).pow 2).continuousWithinAt)
    rw [hFTC]
    ring
  rw [hsplitL, hsplitR, hsubL, hsubR]
  have hsum_int := intervalIntegral.integral_add hiL hiR
  dsimp only [C]
  linarith [hmono, heval, hsum_int]

/-- For `k ≥ 2` and `x > 1`, the literal Cauchy principal value of Definition 2.5
(`main.tex:287-293`) has no finite real limit as `ε → 0⁺`. -/
theorem not_exists_limit_cauchyPVLiApprox {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 1 < x) :
    ¬ ∃ L : ℝ, Tendsto (cauchyPVLiApprox k x) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_cauchyPVLiApprox_atTop hk hx) L hL

/-! ### Section 2.3: Hadamard Finite-Part Regularization, Offset Integral, and Lemma 2.6 -/

private noncomputable def liTailSum (k : ℕ) (t : ℝ) : ℝ :=
  t * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / (Real.log t) ^ (i + 1)

private lemma hasDerivAt_div_log_pow (i : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≠ 1) :
    HasDerivAt (fun s : ℝ ↦ s / (Real.log s) ^ (i + 1))
      (1 / (Real.log t) ^ (i + 1) - ((i + 1 : ℕ) : ℝ) / (Real.log t) ^ (i + 2)) t := by
  have hlogne : Real.log t ≠ 0 := by
    intro h
    exact ht1 ((Real.log_eq_zero.mp h).resolve_left ht0.ne' |>.resolve_right (by linarith))
  have hnum : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have hden : HasDerivAt (fun s : ℝ ↦ (Real.log s) ^ (i + 1))
      (((i + 1 : ℕ) : ℝ) * (Real.log t) ^ i * t⁻¹) t := by
    simpa [Nat.add_sub_cancel] using (Real.hasDerivAt_log ht0.ne').fun_pow (i + 1)
  have hq := hnum.div hden (pow_ne_zero (i + 1) hlogne)
  have hEq :
      (1 * (Real.log t) ^ (i + 1) - t * (((i + 1 : ℕ) : ℝ) * (Real.log t) ^ i * t⁻¹)) /
        ((Real.log t) ^ (i + 1)) ^ 2 =
      1 / (Real.log t) ^ (i + 1) - ((i + 1 : ℕ) : ℝ) / (Real.log t) ^ (i + 2) := by
    have htne : t ≠ 0 := ht0.ne'
    have hpow2 : (Real.log t) ^ (i + 2) = (Real.log t) ^ (i + 1) * Real.log t := by
      rw [pow_succ]
    have hpow1 : (Real.log t) ^ (i + 1) = (Real.log t) ^ i * Real.log t := by
      rw [pow_succ]
    field_simp [htne, hlogne]
    ring
  rwa [hEq] at hq

private lemma hasDerivAt_liTailSum {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≠ 1) :
    HasDerivAt (liTailSum k)
      ((Real.log t)⁻¹ - ((k - 1).factorial : ℝ) * (Real.log t)⁻¹ ^ k) t := by
  have hfn : liTailSum k = fun s : ℝ ↦
      ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) * (s / (Real.log s) ^ (i + 1)) := by
    ext s
    rw [liTailSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfn]
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) * (s / (Real.log s) ^ (i + 1)))
      (∑ i ∈ Finset.range (k - 1),
        (i.factorial : ℝ) *
          (1 / (Real.log t) ^ (i + 1) - ((i + 1 : ℕ) : ℝ) / (Real.log t) ^ (i + 2))) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (hasDerivAt_div_log_pow i ht0 ht1).const_mul (i.factorial : ℝ)
  have htel :
      (∑ i ∈ Finset.range (k - 1),
        (i.factorial : ℝ) *
          (1 / (Real.log t) ^ (i + 1) - ((i + 1 : ℕ) : ℝ) / (Real.log t) ^ (i + 2))) =
      (Real.log t)⁻¹ - ((k - 1).factorial : ℝ) * (Real.log t)⁻¹ ^ k := by
    have hterm : ∀ i : ℕ,
        (i.factorial : ℝ) *
          (1 / (Real.log t) ^ (i + 1) - ((i + 1 : ℕ) : ℝ) / (Real.log t) ^ (i + 2)) =
        (i.factorial : ℝ) / (Real.log t) ^ (i + 1) -
          ((i + 1).factorial : ℝ) / (Real.log t) ^ (i + 2) := by
      intro i
      rw [Nat.factorial_succ, Nat.cast_mul]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun i : ℕ ↦ (i.factorial : ℝ) / (Real.log t) ^ (i + 1)) (k - 1)]
    have hksub : k - 1 + 1 = k := by omega
    rw [hksub, Nat.factorial_zero, Nat.cast_one, pow_one, one_div, div_eq_mul_inv, inv_pow]
  rwa [htel] at hsum

private lemma integral_inv_log_pow_eq_of_not_mem_one {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h1 : (1 : ℝ) ∉ uIcc a b) :
    ((k - 1).factorial : ℝ) * (∫ t in a..b, (Real.log t)⁻¹ ^ k) =
      (∫ t in a..b, (Real.log t)⁻¹) - (liTailSum k b - liTailSum k a) := by
  have hcont_pow : ∀ m : ℕ, ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹ ^ m) (uIcc a b) := by
    intro m t ht
    have ht0 : 0 < t := lt_of_lt_of_le (lt_min ha hb) ht.left
    have ht1 : t ≠ 1 := fun heq ↦ h1 (heq ▸ ht)
    have hlogne : Real.log t ≠ 0 := by
      intro h
      exact ht1 ((Real.log_eq_zero.mp h).resolve_left ht0.ne' |>.resolve_right (by linarith))
    exact (((Real.continuousAt_log ht0.ne').inv₀ hlogne).pow m).continuousWithinAt
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (liTailSum k)
        ((Real.log t)⁻¹ - ((k - 1).factorial : ℝ) * (Real.log t)⁻¹ ^ k) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (lt_min ha hb) ht.left
    have ht1 : t ≠ 1 := fun heq ↦ h1 (heq ▸ ht)
    exact hasDerivAt_liTailSum hk ht0 ht1
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume a b := by
    simpa [pow_one] using (hcont_pow 1).intervalIntegrable
  have hintk : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹ ^ k) volume a b :=
    (hcont_pow k).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hint1.sub (hintk.const_mul _))
  rw [intervalIntegral.integral_sub hint1 (hintk.const_mul _),
    intervalIntegral.integral_const_mul] at hFTC
  linarith

private lemma tendsto_liTailSum_zero (k : ℕ) :
    Tendsto (liTailSum k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hterm : ∀ i : ℕ,
      Tendsto (fun t : ℝ ↦ (i.factorial : ℝ) / (Real.log t) ^ (i + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro i
    have hinv : Tendsto (fun t : ℝ ↦ (Real.log t)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
    have hpow : Tendsto (fun t : ℝ ↦ (Real.log t)⁻¹ ^ (i + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [zero_pow (Nat.succ_ne_zero i)] using hinv.pow (i + 1)
    have hmul : Tendsto (fun t : ℝ ↦ (i.factorial : ℝ) * (Real.log t)⁻¹ ^ (i + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hpow.const_mul (i.factorial : ℝ)
    refine hmul.congr fun t ↦ ?_
    rw [div_eq_mul_inv, inv_pow]
  have hsum : ∀ m : ℕ, Tendsto
      (fun t : ℝ ↦ ∑ i ∈ Finset.range m, (i.factorial : ℝ) / (Real.log t) ^ (i + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hadd := ih.add (hterm m)
      rw [add_zero] at hadd
      refine hadd.congr fun t ↦ ?_
      rw [Finset.sum_range_succ]
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun t : ℝ ↦ t * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / (Real.log t) ^ (i + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hid.mul (hsum (k - 1))
  exact hprod

/-- Exact Lemma 2.6 (`main.tex:295-312`) on the proper domain `0 < x < 1`, where no principal
value or regularization is required:
`∫_0^x (log t)⁻¹ ^ k dt = (1 / (k - 1)!) * (li(x) - x * ∑_{i=0}^{k-2} i! / (log x)^(i+1))`. -/
theorem integral_zero_inv_log_pow_eq {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (∫ t in (0 : ℝ)..x, (Real.log t)⁻¹ ^ k) =
      ((k - 1).factorial : ℝ)⁻¹ *
        (logIntegral x -
          x * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / (Real.log x) ^ (i + 1)) := by
  have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcontk := continuousOn_inv_log_pow_Icc hk hx1
  have hcont1 : ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹) (Icc 0 x) := by
    simpa [pow_one] using continuousOn_inv_log_pow_Icc (k := 1) le_rfl hx1
  have hLHS : Tendsto (fun a : ℝ ↦ ((k - 1).factorial : ℝ) * ∫ t in a..x, (Real.log t)⁻¹ ^ k)
      (𝓝[>] (0 : ℝ)) (𝓝 (((k - 1).factorial : ℝ) * ∫ t in (0 : ℝ)..x, (Real.log t)⁻¹ ^ k)) :=
    (tendsto_integral_left_zero_of_continuousOn hx0 hcontk).const_mul _
  have hRHS : Tendsto (fun a : ℝ ↦ (∫ t in a..x, (Real.log t)⁻¹) - (liTailSum k x - liTailSum k a))
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ t in (0 : ℝ)..x, (Real.log t)⁻¹) - liTailSum k x)) := by
    have h1 := tendsto_integral_left_zero_of_continuousOn hx0 hcont1
    have h2 : Tendsto (fun a : ℝ ↦ liTailSum k x - liTailSum k a) (𝓝[>] (0 : ℝ))
        (𝓝 (liTailSum k x)) := by
      simpa using tendsto_const_nhds.sub (tendsto_liTailSum_zero k)
    exact h1.sub h2
  have heq :
      (fun a : ℝ ↦ ((k - 1).factorial : ℝ) * ∫ t in a..x, (Real.log t)⁻¹ ^ k) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun a : ℝ ↦ (∫ t in a..x, (Real.log t)⁻¹) - (liTailSum k x - liTailSum k a)) := by
    filter_upwards [Ioo_mem_nhdsGT hx0] with a ha
    refine integral_inv_log_pow_eq_of_not_mem_one hk ha.left hx0 ?_
    rw [uIcc_of_le ha.right.le]
    intro hmem; linarith [hmem.right]
  have hrel := tendsto_nhds_unique (hLHS.congr' heq) hRHS
  rw [logIntegral, Real.pvLogIntegral_eq_integral_of_mem_Ioo hx0 hx1]
  dsimp only [liTailSum] at hrel
  exact (eq_inv_mul_iff_mul_eq₀ hfac_ne).mpr hrel

/-- The odd meromorphic Hadamard counterterm at `1 ± ε` that cancels the divergent boundary
terms of `∫_0^{1-ε} + ∫_{1+ε}^x (log t)⁻¹ ^ k dt` for `k ≥ 2` without altering the constant term
of the Laurent expansion at `ε = 0` (its regular odd tail is `O(ε)`). Vanishes when `k = 1`. -/
noncomputable def hadamardCounterterm (k : ℕ) (ε : ℝ) : ℝ :=
  ((k - 1).factorial : ℝ)⁻¹ *
    ∑ i ∈ Finset.range (k - 1),
      (i.factorial : ℝ) *
        ((1 - ε) / (Real.log (1 - ε)) ^ (i + 1) - (1 + ε) / (Real.log (1 + ε)) ^ (i + 1))

/-- Explicit evaluation formula for `hadamardCounterterm`. -/
theorem hadamardCounterterm_apply (k : ℕ) (ε : ℝ) :
    hadamardCounterterm k ε =
      ((k - 1).factorial : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (k - 1),
          (i.factorial : ℝ) *
            ((1 - ε) / (Real.log (1 - ε)) ^ (i + 1) - (1 + ε) / (Real.log (1 + ε)) ^ (i + 1)) := by
  rfl

/-- At `k = 1`, the Hadamard counterterm vanishes identically. -/
@[simp]
theorem hadamardCounterterm_one (ε : ℝ) : hadamardCounterterm 1 ε = 0 := by
  simp [hadamardCounterterm]

/-- The Hadamard counterterm is an odd function of `ε`, confirming its Laurent expansion at
`ε = 0` has zero constant term. -/
theorem hadamardCounterterm_neg (k : ℕ) (ε : ℝ) :
    hadamardCounterterm k (-ε) = -hadamardCounterterm k ε := by
  simp only [hadamardCounterterm, sub_neg_eq_add, ← sub_eq_add_neg, ← mul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The Hadamard finite-part approximant for $\mathrm{li}_k^{\mathrm{pf}}(x)$: equals
`∫_0^x (log t)⁻¹ ^ k dt` for `x < 1`, and `cauchyPVLiApprox k x ε + hadamardCounterterm k ε`
for `x ≥ 1`. At `k = 1` it reduces identically to `cauchyPVLiApprox 1 x ε`. -/
noncomputable def hadamardLiApprox (k : ℕ) (x ε : ℝ) : ℝ :=
  if x < 1 then
    ∫ t in (0 : ℝ)..x, (Real.log t)⁻¹ ^ k
  else
    cauchyPVLiApprox k x ε + hadamardCounterterm k ε

/-- Evaluation of `hadamardLiApprox` for `x < 1`. -/
theorem hadamardLiApprox_of_lt_one (k : ℕ) {x : ℝ} (hx : x < 1) (ε : ℝ) :
    hadamardLiApprox k x ε = ∫ t in (0 : ℝ)..x, (Real.log t)⁻¹ ^ k := by
  simp [hadamardLiApprox, hx]

/-- Evaluation of `hadamardLiApprox` for `1 ≤ x`. -/
theorem hadamardLiApprox_of_one_le (k : ℕ) {x : ℝ} (hx : 1 ≤ x) (ε : ℝ) :
    hadamardLiApprox k x ε = cauchyPVLiApprox k x ε + hadamardCounterterm k ε := by
  rw [hadamardLiApprox, ite_eq_right fun h ↦ absurd h (not_lt.mpr hx)]

/-- The Hadamard finite-part Hardy–Littlewood logarithmic integral
$\mathrm{li}_k^{\mathrm{pf}}(x)$ on `(0, 1) ∪ (1, ∞)`. At `k = 1` it agrees with `logIntegral x`
on `(0, 1) ∪ (1, ∞)`; on `(0, 1)` it agrees with `∫_0^x (log t)⁻¹ ^ k dt`; and on `(0, 1) ∪ (1, ∞)`
it satisfies Lemma 2.6 (`main.tex:295-312`) verbatim. -/
noncomputable def liFinitePart (k : ℕ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (hadamardLiApprox k x)

/-- Definitional limit characterization of `liFinitePart`. -/
theorem liFinitePart_def (k : ℕ) (x : ℝ) :
    liFinitePart k x = limUnder (𝓝[>] (0 : ℝ)) (hadamardLiApprox k x) := by
  rfl

private lemma hadamardLiApprox_eq_of_gt_one {k : ℕ} (hk : 1 ≤ k) {x ε : ℝ} (hx : 1 < x)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hεx : 1 + ε < x) :
    hadamardLiApprox k x ε =
      ((k - 1).factorial : ℝ)⁻¹ *
        (cauchyPVLiApprox 1 x ε -
          x * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / (Real.log x) ^ (i + 1)) := by
  rw [hadamardLiApprox_of_one_le k hx.le, cauchyPVLiApprox_of_one_le k hx.le,
    cauchyPVLiApprox_of_one_le 1 hx.le]
  have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hleft := integral_zero_inv_log_pow_eq hk (x := 1 - ε) (by linarith) (by linarith)
  have hli_left : logIntegral (1 - ε) = ∫ t in (0 : ℝ)..(1 - ε), (Real.log t)⁻¹ :=
    Real.pvLogIntegral_eq_integral_of_mem_Ioo (by linarith) (by linarith)
  rw [hli_left] at hleft
  have hright := integral_inv_log_pow_eq_of_not_mem_one hk (a := 1 + ε) (b := x)
    (by linarith) (by linarith) (by
      rw [uIcc_of_le hεx.le]
      intro hmem; linarith [hmem.left])
  have hright_div : (∫ t in (1 + ε)..x, (Real.log t)⁻¹ ^ k) =
      ((k - 1).factorial : ℝ)⁻¹ *
        ((∫ t in (1 + ε)..x, (Real.log t)⁻¹) - (liTailSum k x - liTailSum k (1 + ε))) :=
    (eq_inv_mul_iff_mul_eq₀ hfac_ne).mpr hright
  have hct : hadamardCounterterm k ε =
      ((k - 1).factorial : ℝ)⁻¹ * (liTailSum k (1 - ε) - liTailSum k (1 + ε)) := by
    rw [hadamardCounterterm, liTailSum, liTailSum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hleft, hright_div, hct]
  simp only [pow_one, liTailSum]
  ring

/-- Convergence of the Hadamard finite-part approximant `hadamardLiApprox k x ε` as `ε → 0⁺` for
all `k ≥ 1` and `x ∈ (0, 1) ∪ (1, ∞)`. -/
theorem tendsto_hadamardLiApprox {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    Tendsto (hadamardLiApprox k x) (𝓝[>] (0 : ℝ))
      (𝓝 (((k - 1).factorial : ℝ)⁻¹ *
        (logIntegral x -
          x * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / (Real.log x) ^ (i + 1)))) := by
  rcases lt_or_gt_of_ne hx1 with hxlt | hxgt
  · have hconst : hadamardLiApprox k x = fun _ ↦
        ((k - 1).factorial : ℝ)⁻¹ *
          (logIntegral x -
            x * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / (Real.log x) ^ (i + 1)) := by
      ext ε
      rw [hadamardLiApprox_of_lt_one k hxlt]
      exact integral_zero_inv_log_pow_eq hk hx0 hxlt
    rw [hconst]
    exact tendsto_const_nhds
  · have h1 := tendsto_cauchyPVLiApprox_one hx0 hx1
    rw [← logIntegral_eq_expIntegral_log x] at h1
    have htend := (h1.sub (tendsto_const_nhds (x :=
      x * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / (Real.log x) ^ (i + 1)))).const_mul
      ((k - 1).factorial : ℝ)⁻¹
    refine htend.congr' ?_
    have hδ : 0 < min (1 : ℝ) (x - 1) := lt_min zero_lt_one (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hε1 : ε < 1 := lt_of_lt_of_le hε.right (min_le_left _ _)
    have hεx : 1 + ε < x := by
      have : ε < x - 1 := lt_of_lt_of_le hε.right (min_le_right _ _)
      linarith
    exact (hadamardLiApprox_eq_of_gt_one hk hxgt hε.left hε1 hεx).symm

/-- Lemma 2.6 (`formula_for_li_k`, `main.tex:295-312`) for the Hadamard finite-part integral
`liFinitePart k x`: for all `k ≥ 1` and `x > 0, x ≠ 1`,
$$\mathrm{li}_k^{\mathrm{pf}}(x) = \frac{1}{(k-1)!}\left(\mathrm{li}(x) -
x \sum_{i=0}^{k-2} \frac{i!}{(\log x)^{i+1}}\right).$$ -/
theorem liFinitePart_eq {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    liFinitePart k x =
      ((k - 1).factorial : ℝ)⁻¹ *
        (logIntegral x -
          x * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / (Real.log x) ^ (i + 1)) :=
  (tendsto_hadamardLiApprox hk hx0 hx1).limUnder_eq

/-- At `k = 1`, `liFinitePart 1` agrees with `logIntegral` on `(0, 1) ∪ (1, ∞)`. -/
theorem liFinitePart_one_eq_logIntegral {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    liFinitePart 1 x = logIntegral x := by
  simpa using liFinitePart_eq (k := 1) le_rfl hx0 hx1

/-- On `(0, 1)`, `liFinitePart k x` equals the ordinary proper integral
`∫_0^x (log t)⁻¹ ^ k dt`. -/
theorem liFinitePart_eq_integral_zero_of_lt_one {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) :
    liFinitePart k x = ∫ t in (0 : ℝ)..x, (Real.log t)⁻¹ ^ k := by
  rw [liFinitePart_eq hk hx0 hx1.ne, integral_zero_inv_log_pow_eq hk hx0 hx1]

/-- Derivative of `liFinitePart k`: `(d/dx) li_k^{pf}(x) = (log x)⁻¹ ^ k` for all `k ≥ 1` and
`x > 0, x ≠ 1`. -/
theorem hasDerivAt_liFinitePart {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    HasDerivAt (liFinitePart k) ((Real.log x)⁻¹ ^ k) x := by
  have hli_deriv : HasDerivAt logIntegral ((Real.log x)⁻¹) x :=
    hasDerivAt_logIntegral hx0 hx1
  have htail := hasDerivAt_liTailSum hk hx0 hx1
  have hsub := (hli_deriv.sub htail).const_mul ((k - 1).factorial : ℝ)⁻¹
  have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hval : ((k - 1).factorial : ℝ)⁻¹ *
      ((Real.log x)⁻¹ - ((Real.log x)⁻¹ - ((k - 1).factorial : ℝ) * (Real.log x)⁻¹ ^ k)) =
      (Real.log x)⁻¹ ^ k := by
    rw [sub_sub_cancel, inv_mul_cancel_left₀ hfac_ne]
  rw [hval] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx0, eventually_ne_nhds hx1] with t ht0 ht1
  exact liFinitePart_eq hk ht0 ht1

/-- The offset Hardy–Littlewood logarithmic integral `∫_c^x (log t)⁻¹ ^ k dt` for `c > 1`
(matching Conjecture 1.3 at `c = 2`, `main.tex:181`). -/
noncomputable def offsetLogIntegral (k : ℕ) (c x : ℝ) : ℝ :=
  ∫ t in c..x, (Real.log t)⁻¹ ^ k

/-- Explicit integral evaluation lemma for `offsetLogIntegral`. -/
theorem offsetLogIntegral_eq_integral (k : ℕ) (c x : ℝ) :
    offsetLogIntegral k c x = ∫ t in c..x, (Real.log t)⁻¹ ^ k := by
  rfl

/-- At `k = 1` and `c = 2`, `offsetLogIntegral` agrees identically with `TauCeti.Real.logIntegral`.
-/
theorem offsetLogIntegral_one_two_eq_tauCeti (x : ℝ) :
    offsetLogIntegral 1 2 x = TauCeti.Real.logIntegral x := by
  rw [offsetLogIntegral_eq_integral, TauCeti.Real.logIntegral_def]
  simp only [pow_one]

/-- Exact relation between the offset Hardy–Littlewood integral and the Hadamard finite-part
integral on `(1, ∞)`: for all `k ≥ 1`, `c > 1`, and `x > 1`,
`∫_c^x (log t)⁻¹ ^ k dt = li_k^{pf}(x) - li_k^{pf}(c)`. -/
theorem offsetLogIntegral_eq_sub_liFinitePart {k : ℕ} (hk : 1 ≤ k) {c x : ℝ} (hc : 1 < c)
    (hx : 1 < x) :
    offsetLogIntegral k c x = liFinitePart k x - liFinitePart k c := by
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hrel := integral_inv_log_pow_eq_of_not_mem_one hk hc0 hx0 (by
    intro hmem
    have hgt : 1 < min c x := lt_min hc hx
    linarith [hmem.left])
  have hli_diff : (∫ t in c..x, (Real.log t)⁻¹) = logIntegral x - logIntegral c := by
    have hderiv : ∀ t ∈ uIcc c x, HasDerivAt logIntegral (Real.log t)⁻¹ t := by
      intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le (lt_min hc hx) ht.left
      exact hasDerivAt_logIntegral (lt_trans zero_lt_one ht1) ht1.ne'
    have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume c x := by
      simpa [pow_one] using (continuousOn_inv_log_pow_of_gt_one (k := 1) hc hx).intervalIntegrable
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [offsetLogIntegral, liFinitePart_eq hk hx0 hx.ne', liFinitePart_eq hk hc0 hc.ne', ← mul_sub]
  dsimp only [liTailSum] at hrel
  rw [hli_diff] at hrel
  refine (eq_inv_mul_iff_mul_eq₀ hfac_ne).mpr ?_
  linarith [hrel]

/-- Explicit closed form of Lemma 2.6 for the offset Hardy–Littlewood integral
`∫_c^x (log t)⁻¹ ^ k dt` on `(1, ∞)` (`c > 1`, `x > 1`). -/
theorem offsetLogIntegral_eq {k : ℕ} (hk : 1 ≤ k) {c x : ℝ} (hc : 1 < c) (hx : 1 < x) :
    offsetLogIntegral k c x =
      ((k - 1).factorial : ℝ)⁻¹ *
        (logIntegral x -
          x * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / (Real.log x) ^ (i + 1)) -
      liFinitePart k c := by
  rw [offsetLogIntegral_eq_sub_liFinitePart hk hc hx,
    liFinitePart_eq hk (lt_trans zero_lt_one hx) hx.ne']

/-- Derivative of `offsetLogIntegral k c` on `(1, ∞)`:
`(d/dx) ∫_c^x (log t)⁻¹ ^ k dt = (log x)⁻¹ ^ k`. -/
theorem hasDerivAt_offsetLogIntegral {k : ℕ} (hk : 1 ≤ k) {c x : ℝ} (hc : 1 < c) (hx : 1 < x) :
    HasDerivAt (offsetLogIntegral k c) ((Real.log x)⁻¹ ^ k) x := by
  have hd :=
    (hasDerivAt_liFinitePart hk (lt_trans zero_lt_one hx) hx.ne').sub_const (liFinitePart k c)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact offsetLogIntegral_eq_sub_liFinitePart hk hc hy

end Papers.arxiv_2412_19866
