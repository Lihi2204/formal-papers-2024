module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian C. Kiedrowski, Emily H. Vu,
   "Transit-Length Distribution for Particle Transport in Binary Markovian Mixed Media",
   arXiv:2412.19359 (v1), https://arxiv.org/abs/2412.19359. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19359.Defs
public import PaperLib.Analysis.Calculus.JumpCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Derivation of the Transit-Length Distribution (Section 2.1)

Formalization of Section 2.1 of Brian C. Kiedrowski and Emily H. Vu, *Transit-Length Distribution
for Particle Transport in Binary Markovian Mixed Media*, `arXiv:2412.19359v1` (2024): weak
transport PDEs (`p_A^0`, `p_B^0`) and `m = 0 → 1` jump integral, characteristic integral
identities and inductive PDE verification, Neumann series summation via `Real.besselI`, boundary
limits `ℓ → 0⁺` and `ℓ → s⁻`, and the erratum witness for `\Theta(\ell(\ell - s))`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Real
open scoped Nat Topology

namespace Papers.arxiv_2412_19359

/-! ### Base case (`m = 0`), weak PDEs, and first-transition characteristic jump -/

/-- Zero-crossing net-distance measure `p_A^0(x, s) = exp (-α s) δ(x - s)`. -/
@[expose] def p0MeasureA (α s : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-α * s)) • Measure.dirac s

theorem p0MeasureA_def (α s : ℝ) :
    p0MeasureA α s = ENNReal.ofReal (Real.exp (-α * s)) • Measure.dirac s := rfl

/-- Zero-crossing net-distance measure `p_B^0(x, s) = exp (-β s) δ(x + s)`. -/
@[expose] def p0MeasureB (β s : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-β * s)) • Measure.dirac (-s)

theorem p0MeasureB_def (β s : ℝ) :
    p0MeasureB β s = ENNReal.ofReal (Real.exp (-β * s)) • Measure.dirac (-s) := rfl

/-- Initial condition `p_A^0(x, 0) = δ(x)`. -/
@[simp] theorem p0MeasureA_zero (α : ℝ) : p0MeasureA α 0 = Measure.dirac 0 := by
  simp [p0MeasureA_def]

/-- Initial condition `p_B^0(x, 0) = δ(x)`. -/
@[simp] theorem p0MeasureB_zero (β : ℝ) : p0MeasureB β 0 = Measure.dirac 0 := by
  simp [p0MeasureB_def]

/-- Integration against `p0MeasureA α s`. -/
@[simp] theorem integral_p0MeasureA (f : ℝ → ℝ) (α s : ℝ) :
    ∫ x, f x ∂(p0MeasureA α s) = Real.exp (-α * s) * f s := by
  rw [p0MeasureA_def, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

/-- Integration against `p0MeasureB β s`. -/
@[simp] theorem integral_p0MeasureB (f : ℝ → ℝ) (β s : ℝ) :
    ∫ x, f x ∂(p0MeasureB β s) = Real.exp (-β * s) * f (-s) := by
  rw [p0MeasureB_def, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

private lemma hasDerivAt_uncurry_line {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (c s : ℝ) :
    HasDerivAt (fun t ↦ f (c * t) t)
      (c * deriv (fun x ↦ f x s) (c * s) + deriv (fun t ↦ f (c * s) t) s) s := by
  let D := fderiv ℝ (Function.uncurry f) (c * s, s)
  have hD := ((hf.differentiable one_ne_zero) (c * s, s)).hasFDerivAt
  have hline := hD.comp_hasDerivAt (f := fun t ↦ (c * t, t)) s
    ((((hasDerivAt_id' s).const_mul c).congr_deriv (mul_one c)).prodMk (hasDerivAt_id' s))
  have hx := hD.comp_hasDerivAt (f := fun x ↦ (x, s)) (c * s)
    ((hasDerivAt_id' (c * s)).prodMk (hasDerivAt_const (c * s) s))
  have hs := hD.comp_hasDerivAt (f := fun t ↦ (c * s, t)) s
    ((hasDerivAt_const s (c * s)).prodMk (hasDerivAt_id' s))
  rw [show D (c, 1) = c * D (1, 0) + D (0, 1) by
    rw [show (c, (1 : ℝ)) = c • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      D.map_add, D.map_smul, smul_eq_mul], ← hx.deriv, ← hs.deriv] at hline; exact hline

/-- Weak transport PDE for `p_A^0` tested against a `C¹` function `f(x, s)`. -/
theorem hasDerivAt_integral_p0MeasureA {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (α s : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, f x t ∂(p0MeasureA α t))
      (Real.exp (-α * s) *
        (deriv (fun t ↦ f s t) s + deriv (fun x ↦ f x s) s - α * f s s)) s := by
  simp only [integral_p0MeasureA]
  exact (((((hasDerivAt_id' s).const_mul (-α)).exp).fun_mul
    (by simpa using hasDerivAt_uncurry_line hf 1 s)).congr_deriv (by ring))

/-- Weak transport PDE for `p_A^0` written in integral pairing form. -/
theorem hasDerivAt_integral_p0MeasureA_eq_integral {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (α s : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, f x t ∂(p0MeasureA α t))
      (∫ x, (deriv (fun t ↦ f x t) s + deriv (fun y ↦ f y s) x - α * f x s)
        ∂(p0MeasureA α s)) s := by
  simpa [integral_p0MeasureA] using hasDerivAt_integral_p0MeasureA hf α s

/-- Weak transport PDE for `p_B^0` tested against a `C¹` function `f(x, s)`. -/
theorem hasDerivAt_integral_p0MeasureB {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (β s : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, f x t ∂(p0MeasureB β t))
      (Real.exp (-β * s) *
        (deriv (fun t ↦ f (-s) t) s - deriv (fun x ↦ f x s) (-s) - β * f (-s) s)) s := by
  simp only [integral_p0MeasureB]
  exact (((((hasDerivAt_id' s).const_mul (-β)).exp).fun_mul
    (by simpa using hasDerivAt_uncurry_line hf (-1) s)).congr_deriv (by ring))

/-- Weak transport PDE for `p_B^0` written in integral pairing form. -/
theorem hasDerivAt_integral_p0MeasureB_eq_integral {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (β s : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, f x t ∂(p0MeasureB β t))
      (∫ x, (deriv (fun t ↦ f x t) s - deriv (fun y ↦ f y s) x - β * f x s)
        ∂(p0MeasureB β s)) s := by
  simpa [integral_p0MeasureB] using hasDerivAt_integral_p0MeasureB hf β s

/-- Change of variables along `x(t) = x + s - t`, `s(t) = t` for a kernel depending on
`x(t) - s(t) = -(2 * t - (x + s))`, producing the Jacobian factor `1 / 2`. -/
theorem integral_comp_characteristic_red (K ψ : ℝ → ℝ) (x s : ℝ) :
    ∫ t in (0 : ℝ)..s, K (2 * t - (x + s)) * ψ t =
      (1 / 2 : ℝ) * ∫ u in (-(x + s))..(s - x), K u * ψ ((u + x + s) / 2) := by
  have h := intervalIntegral.integral_comp_mul_sub (fun u ↦ K u * ψ ((u + x + s) / 2))
    (a := (0 : ℝ)) (b := s) (c := (2 : ℝ)) two_ne_zero (x + s)
  rw [show (fun t ↦ K (2 * t - (x + s)) * ψ ((2 * t - (x + s) + x + s) / 2)) =
    fun t ↦ K (2 * t - (x + s)) * ψ t by ext t; congr 2; ring] at h
  rw [h, smul_eq_mul, one_div, show 2 * (0 : ℝ) - (x + s) = -(x + s) by ring,
    show 2 * s - (x + s) = s - x by ring]

/-- Characteristic pullback of `δ(x(t) - s(t))` along `x(t) = x + s - t`, `s(t) = t` on `(0, s)`
yields `tildeOddTerm α β 0 x s`. -/
theorem tildeOddTerm_zero_eq_jump_integral (α β x s : ℝ) :
    α * ∫ t, Set.indicator (Ioo 0 s)
        (fun t ↦ Real.exp (-halfRateDiff α β * (t - (x + s - t)))) t
        ∂(Measure.map (fun u : ℝ ↦ (u + x + s) / 2)
          (ENNReal.ofReal (1 / 2) • Measure.dirac 0)) =
      tildeOddTerm α β 0 x s := by
  have hm : Measurable (fun u : ℝ ↦ (u + x + s) / 2) := by fun_prop
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm 0, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, zero_add]
  have hmem : (x + s) / 2 ∈ Ioo 0 s ↔ |x| < s := by
    rw [abs_lt_iff_transitFromNet_mem_Ioo, transitFromNet_def]
  by_cases hxs : |x| < s
  · rw [Set.indicator_of_mem (hmem.mpr hxs), tildeOddTerm_zero hxs,
      show (x + s) / 2 - (x + s - (x + s) / 2) = 0 by ring, mul_zero, Real.exp_zero]; ring
  · simp [Set.indicator_of_notMem (fun h ↦ hxs (hmem.mp h)), tildeOddTerm_of_not_lt 0 hxs]

/-- Nascent-delta approximation on `[0, s]` for the `m = 0 → 1` characteristic jump integral
along `x(t) = x + s - t`, `s(t) = t` when `|x| < s`. -/
theorem tendsto_jump_integral_tildeP0A {α β x s : ℝ} (hxs : |x| < s) :
    Tendsto
      (fun ε : ℝ ↦ α * ∫ t in (0 : ℝ)..s,
        ((2 * ε)⁻¹ * (Icc (-ε) ε).indicator (1 : ℝ → ℝ) (2 * t - (x + s))) *
          Real.exp (-halfRateDiff α β * (t - (x + s - t))))
      (𝓝[>] 0) (𝓝 (tildeOddTerm α β 0 x s)) := by
  rw [tildeOddTerm_zero hxs]
  let g : ℝ → ℝ := fun u ↦ Real.exp (-halfRateDiff α β * u)
  let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, g u
  have hev : (fun ε : ℝ ↦ α * ∫ t in (0 : ℝ)..s,
      ((2 * ε)⁻¹ * (Icc (-ε) ε).indicator (1 : ℝ → ℝ) (2 * t - (x + s))) *
        Real.exp (-halfRateDiff α β * (t - (x + s - t)))) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ (α / 2) * ((2 * ε)⁻¹ * ∫ u in (-ε)..ε, g u)) := by
    rcases abs_lt.mp hxs with ⟨hx1, hx2⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min (by linarith : 0 < s + x) (by linarith : 0 < s - x))]
      with ε hε
    have ⟨hεp, hεm⟩ := lt_min_iff.mp hε.2
    rw [integral_comp_characteristic_red (fun u ↦ (2 * ε)⁻¹ * (Icc (-ε) ε).indicator 1 u)
        (fun t ↦ Real.exp (-halfRateDiff α β * (t - (x + s - t)))) x s,
      show (fun u ↦ ((2 * ε)⁻¹ * (Icc (-ε) ε).indicator (1 : ℝ → ℝ) u) *
        Real.exp (-halfRateDiff α β * ((u + x + s) / 2 - (x + s - (u + x + s) / 2)))) =
        fun u ↦ (2 * ε)⁻¹ * (Icc (-ε) ε).indicator g u by
        ext u; rw [show (u + x + s) / 2 - (x + s - (u + x + s) / 2) = u by ring]
        by_cases hu : u ∈ Icc (-ε) ε <;> simp [g, hu],
      intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith),
      setIntegral_indicator measurableSet_Icc, show Ioc (-(x + s)) (s - x) ∩ Icc (-ε) ε =
        Icc (-ε) ε by ext u; exact ⟨fun h ↦ h.2, fun hu ↦ ⟨⟨by linarith [hu.1],
          by linarith [hu.2]⟩, hu⟩⟩, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hε.1] : -ε ≤ ε)]; ring
  refine Tendsto.congr' hev.symm ?_
  have hg : Continuous g := by fun_prop
  have hG : HasDerivAt G 1 0 := by
    simpa [G, g] using intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 0) (hg.stronglyMeasurableAtFilter volume (𝓝 0)) hg.continuousAt
  have hpos : Tendsto (fun ε : ℝ ↦ slope G 0 ε) (𝓝[>] 0) (𝓝 1) :=
    hG.tendsto_slope.mono_left (nhdsWithin_mono 0 fun _ (h : 0 < _) ↦ h.ne')
  have hneg : Tendsto (fun ε : ℝ ↦ slope G 0 (-ε)) (𝓝[>] 0) (𝓝 1) := hG.tendsto_slope.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(by
      simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))),
      by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact neg_ne_zero.mpr hε.ne'⟩)
  have havg : Tendsto (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ u in (-ε)..ε, g u) (𝓝[>] 0) (𝓝 1) := by
    refine Tendsto.congr' ?_ (by simpa using (hpos.add hneg).div_const 2)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [show ∫ u in (-ε)..ε, g u = G ε - G (-ε) by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable (-ε) 0) (hg.intervalIntegrable 0 ε),
          intervalIntegral.integral_symm 0 (-ε)]; ring,
      slope_def_field, slope_def_field, show G 0 = 0 by simp [G], sub_zero, sub_zero]
    field_simp [hε.ne']; ring
  simpa using havg.const_mul (α / 2)

/-- Symmetric zero-transition value `tildeOddTerm β α 0 (-x) s = β / 2` on `|x| < s`. -/
theorem tildeOddTerm_zero_symm {α β x s : ℝ} (hxs : |x| < s) :
    tildeOddTerm β α 0 (-x) s = β / 2 :=
  tildeOddTerm_zero (by simpa [abs_neg] using hxs)

/-! ### Characteristic integral identities -/

/-- Odd-transition characteristic integral identity on `[(s + x) / 2, s]` for `n ≥ 1`. -/
theorem integral_char_odd (n : ℕ) (hn : 1 ≤ n) (x s : ℝ) :
    ∫ t in ((s + x) / 2)..s, (2 * t - x - s) ^ (n - 1) * (s + x) ^ n =
      ((s + x) ^ n * (s - x) ^ n) / (2 * n) := by
  rw [intervalIntegral.integral_mul_const]
  have h := intervalIntegral.integral_comp_mul_sub (fun u : ℝ ↦ u ^ (n - 1))
    (a := (s + x) / 2) (b := s) (c := (2 : ℝ)) two_ne_zero (x + s)
  simp_rw [show ∀ t : ℝ, 2 * t - (x + s) = 2 * t - x - s by intro; ring] at h
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  rw [h, smul_eq_mul, show 2 * ((s + x) / 2) - x - s = 0 by ring,
    show 2 * s - x - s = s - x by ring, integral_pow, Nat.sub_add_cancel hn,
    zero_pow (by omega), sub_zero, hcast]; ring

/-- Even-transition characteristic integral identity on `[(s - x) / 2, s]`. -/
theorem integral_char_even (n : ℕ) (x s : ℝ) :
    ∫ t in ((s - x) / 2)..s, (2 * t + x - s) ^ n * (s - x) ^ n =
      ((s + x) ^ (n + 1) * (s - x) ^ n) / (2 * (n + 1)) := by
  rw [intervalIntegral.integral_mul_const]
  have h := intervalIntegral.integral_comp_mul_sub (fun u : ℝ ↦ u ^ n)
    (a := (s - x) / 2) (b := s) (c := (2 : ℝ)) two_ne_zero (s - x)
  simp_rw [show ∀ t : ℝ, 2 * t - (s - x) = 2 * t + x - s by intro; ring] at h
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [h, smul_eq_mul, show 2 * ((s - x) / 2) + x - s = 0 by ring,
    show 2 * s + x - s = s + x by ring, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  field_simp

/-- Symmetric odd-transition characteristic integral identity (starting in `B`). -/
theorem integral_char_odd_symm (n : ℕ) (hn : 1 ≤ n) (x s : ℝ) :
    ∫ t in ((s - x) / 2)..s, (2 * t + x - s) ^ (n - 1) * (s - x) ^ n =
      ((s - x) ^ n * (s + x) ^ n) / (2 * n) := by
  simpa [← sub_eq_add_neg, sub_neg_eq_add, mul_comm ((s + x) ^ n),
    show ∀ t : ℝ, 2 * t + x - s = 2 * t - -x - s by intro; ring] using
    integral_char_odd n hn (-x) s

/-- Symmetric even-transition characteristic integral identity (starting in `B`). -/
theorem integral_char_even_symm (n : ℕ) (x s : ℝ) :
    ∫ t in ((s + x) / 2)..s, (2 * t - x - s) ^ n * (s + x) ^ n =
      ((s - x) ^ (n + 1) * (s + x) ^ n) / (2 * (n + 1)) := by
  simpa [← sub_eq_add_neg, sub_neg_eq_add,
    show ∀ t : ℝ, 2 * t - x - s = 2 * t + -x - s by intro; ring] using
    integral_char_even n (-x) s

/-! ### Inductive characteristic recursion and PDE verification -/

private lemma tildeOddTerm_blue_ae (r₁ r₂ : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    ∀ t ∈ Set.uIoc ((s - x) / 2) s, tildeOddTerm r₁ r₂ n (x - s + t) t =
      (r₁ ^ (n + 1) * r₂ ^ n / (2 * 2 ^ (2 * n) * ((n ! : ℝ) ^ 2))) *
        ((2 * t + x - s) ^ n * (s - x) ^ n) := by
  intro t ht
  rw [Set.uIoc_of_le (by linarith [abs_lt.mp hxs] : (s - x) / 2 ≤ s), Set.mem_Ioc] at ht
  rw [tildeOddTerm_of_lt n (by rw [abs_lt]; constructor <;> linarith [abs_lt.mp hxs, ht.1]),
    show t + (x - s + t) = 2 * t + x - s by ring, show t - (x - s + t) = s - x by ring]; ring

private lemma integral_zero_to_s_eq_tail {f g : ℝ → ℝ} {a s : ℝ}
    (hz : ∀ t ∈ Set.uIoc (0 : ℝ) a, f t = 0)
    (hae : ∀ t ∈ Set.uIoc a s, f t = g t) (hcont : Continuous g) :
    ∫ t in (0 : ℝ)..s, f t = ∫ t in a..s, f t := by
  have hint0 : IntervalIntegrable f volume 0 a := (intervalIntegrable_const (c := 0)).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t ht ↦ (hz t ht).symm))
  have hint1 : IntervalIntegrable f volume a s := (hcont.intervalIntegrable a s).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t ht ↦ (hae t ht).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hint1,
    intervalIntegral.integral_congr_ae (ae_of_all _ hz), intervalIntegral.integral_zero, zero_add]

/-- Characteristic integral recursion for `tildeEvenTerm` along `x(t) = x - s + t`. -/
theorem tildeEvenTerm_eq_integral_char (r₁ r₂ : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    tildeEvenTerm r₁ r₂ n x s =
      r₂ * ∫ t in ((s - x) / 2)..s, tildeOddTerm r₁ r₂ n (x - s + t) t := by
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ (tildeOddTerm_blue_ae r₁ r₂ n hxs)),
    intervalIntegral.integral_const_mul, integral_char_even, tildeEvenTerm_of_lt n hxs,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) (2 * n)]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), (by positivity : (n : ℝ) + 1 ≠ 0)]
  ring

/-- Characteristic integral recursion for `tildeEvenTerm` written on `[0, s]`. -/
theorem tildeEvenTerm_eq_integral_zero_to_s (r₁ r₂ : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    tildeEvenTerm r₁ r₂ n x s =
      r₂ * ∫ t in (0 : ℝ)..s, tildeOddTerm r₁ r₂ n (x - s + t) t := by
  rw [integral_zero_to_s_eq_tail (fun t ht ↦ tildeOddTerm_of_not_lt n (by
      rw [Set.uIoc_of_le (by linarith [abs_lt.mp hxs] : (0 : ℝ) ≤ (s - x) / 2), Set.mem_Ioc]
        at ht
      rw [abs_lt, not_and_or, not_lt]; exact Or.inl (by linarith [ht.2])))
    (tildeOddTerm_blue_ae r₁ r₂ n hxs) (by fun_prop),
    tildeEvenTerm_eq_integral_char r₁ r₂ n hxs]

private lemma tildeEvenTerm_red_ae (r₁ r₂ : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    ∀ t ∈ Set.uIoc ((s + x) / 2) s, tildeEvenTerm r₁ r₂ n (x + s - t) t =
      ((r₁ * r₂) ^ (n + 1) / (2 * 2 ^ (2 * n + 1) * ((n ! : ℝ) * ((n + 1)! : ℝ)))) *
        ((2 * t - x - s) ^ n * (s + x) ^ (n + 1)) := by
  intro t ht
  rw [Set.uIoc_of_le (by linarith [abs_lt.mp hxs] : (s + x) / 2 ≤ s), Set.mem_Ioc] at ht
  rw [tildeEvenTerm_of_lt n (by rw [abs_lt]; constructor <;> linarith [abs_lt.mp hxs, ht.1]),
    show t + (x + s - t) = s + x by ring, show t - (x + s - t) = 2 * t - x - s by ring]; ring

/-- Characteristic integral recursion for `tildeOddTerm (n + 1)` along `x(t) = x + s - t`. -/
theorem tildeOddTerm_succ_eq_integral_char (r₁ r₂ : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    tildeOddTerm r₁ r₂ (n + 1) x s =
      r₁ * ∫ t in ((s + x) / 2)..s, tildeEvenTerm r₁ r₂ n (x + s - t) t := by
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ (tildeEvenTerm_red_ae r₁ r₂ n hxs)),
    intervalIntegral.integral_const_mul]
  have hint := integral_char_odd (n + 1) (Nat.succ_pos n) x s
  simp only [Nat.add_sub_cancel] at hint
  rw [hint, tildeOddTerm_of_lt (n + 1) hxs, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, show (2 : ℝ) ^ (2 * (n + 1)) = (2 : ℝ) ^ (2 * n + 1) * 2 by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), (by positivity : (n : ℝ) + 1 ≠ 0)]
  ring

/-- Characteristic integral recursion for `tildeOddTerm (n + 1)` written on `[0, s]`. -/
theorem tildeOddTerm_succ_eq_integral_zero_to_s (r₁ r₂ : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    tildeOddTerm r₁ r₂ (n + 1) x s =
      r₁ * ∫ t in (0 : ℝ)..s, tildeEvenTerm r₁ r₂ n (x + s - t) t := by
  rw [integral_zero_to_s_eq_tail (fun t ht ↦ tildeEvenTerm_of_not_lt n (by
      rw [Set.uIoc_of_le (by linarith [abs_lt.mp hxs] : (0 : ℝ) ≤ (s + x) / 2), Set.mem_Ioc]
        at ht
      rw [abs_lt, not_and_or, not_lt]; exact Or.inr (by linarith [ht.2])))
    (tildeEvenTerm_red_ae r₁ r₂ n hxs) (by fun_prop),
    tildeOddTerm_succ_eq_integral_char r₁ r₂ n hxs]

/-- Zero initial condition `tildeOddTerm r₁ r₂ n x 0 = 0` at `s = 0`. -/
theorem tildeOddTerm_at_zero (r₁ r₂ : ℝ) (n : ℕ) (x : ℝ) : tildeOddTerm r₁ r₂ n x 0 = 0 :=
  tildeOddTerm_of_not_lt n (not_lt.mpr (abs_nonneg x))

/-- Zero initial condition `tildeEvenTerm r₁ r₂ n x 0 = 0` at `s = 0`. -/
theorem tildeEvenTerm_at_zero (r₁ r₂ : ℝ) (n : ℕ) (x : ℝ) : tildeEvenTerm r₁ r₂ n x 0 = 0 :=
  tildeEvenTerm_of_not_lt n (not_lt.mpr (abs_nonneg x))

private lemma abs_lt_nhds_fst {x s : ℝ} (hxs : |x| < s) : ∀ᶠ y in 𝓝 x, |y| < s :=
  continuous_abs.continuousAt.eventually_lt continuousAt_const hxs

private lemma abs_lt_nhds_snd {x s : ℝ} (hxs : |x| < s) : ∀ᶠ t in 𝓝 s, |x| < t :=
  continuousAt_const.eventually_lt continuous_id.continuousAt hxs

private lemma hasDerivAt_poly_s (c x s : ℝ) (p q : ℕ) :
    HasDerivAt (fun t ↦ c * (t + x) ^ p * (t - x) ^ q) (c * ((p : ℝ) * (s + x) ^ (p - 1) *
      (s - x) ^ q + (s + x) ^ p * (q : ℝ) * (s - x) ^ (q - 1))) s := by
  have hp := (((hasDerivAt_id' s).add_const x).fun_pow p).const_mul c
  exact (hp.fun_mul (((hasDerivAt_id' s).sub_const x).fun_pow q)).congr_deriv (by simp; ring)

private lemma hasDerivAt_poly_x (c x s : ℝ) (p q : ℕ) :
    HasDerivAt (fun y ↦ c * (s + y) ^ p * (s - y) ^ q) (c * ((p : ℝ) * (s + x) ^ (p - 1) *
      (s - x) ^ q - (s + x) ^ p * (q : ℝ) * (s - x) ^ (q - 1))) x := by
  have hp := (((hasDerivAt_const x s).fun_add (hasDerivAt_id' x)).fun_pow p).const_mul c
  exact (hp.fun_mul (((hasDerivAt_const x s).fun_sub (hasDerivAt_id' x)).fun_pow q)).congr_deriv
    (by simp; ring)

/-- Partial `s`-derivative of `tildeEvenTerm` on `|x| < s`. -/
theorem hasDerivAt_tildeEvenTerm_s (r₁ r₂ : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    HasDerivAt (fun t ↦ tildeEvenTerm r₁ r₂ n x t)
      ((r₁ * r₂) ^ (n + 1) / (2 * 2 ^ (2 * n + 1) * ((n ! : ℝ) * ((n + 1)! : ℝ))) *
        (((n : ℝ) + 1) * (s + x) ^ n * (s - x) ^ n +
          (s + x) ^ (n + 1) * (n : ℝ) * (s - x) ^ (n - 1))) s := by
  simpa [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using (hasDerivAt_poly_s
    ((r₁ * r₂) ^ (n + 1) / (2 * 2 ^ (2 * n + 1) * ((n ! : ℝ) * ((n + 1)! : ℝ)))) x s (n + 1)
    n).congr_of_eventuallyEq (by filter_upwards [abs_lt_nhds_snd hxs] with t ht; simp [ht])

/-- Partial `x`-derivative of `tildeEvenTerm` on `|x| < s`. -/
theorem hasDerivAt_tildeEvenTerm_x (r₁ r₂ : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    HasDerivAt (fun y ↦ tildeEvenTerm r₁ r₂ n y s)
      ((r₁ * r₂) ^ (n + 1) / (2 * 2 ^ (2 * n + 1) * ((n ! : ℝ) * ((n + 1)! : ℝ))) *
        (((n : ℝ) + 1) * (s + x) ^ n * (s - x) ^ n -
          (s + x) ^ (n + 1) * (n : ℝ) * (s - x) ^ (n - 1))) x := by
  simpa [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using (hasDerivAt_poly_x
    ((r₁ * r₂) ^ (n + 1) / (2 * 2 ^ (2 * n + 1) * ((n ! : ℝ) * ((n + 1)! : ℝ)))) x s (n + 1)
    n).congr_of_eventuallyEq (by filter_upwards [abs_lt_nhds_fst hxs] with y hy; simp [hy])

/-- Classical transformed PDE `(∂_s + ∂_x) tildeEvenTerm = r₂ * tildeOddTerm` on `|x| < s`. -/
theorem pde_tildeEvenTerm (r₁ r₂ : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    deriv (fun t ↦ tildeEvenTerm r₁ r₂ n x t) s +
        deriv (fun y ↦ tildeEvenTerm r₁ r₂ n y s) x = r₂ * tildeOddTerm r₁ r₂ n x s := by
  rw [(hasDerivAt_tildeEvenTerm_s r₁ r₂ n hxs).deriv,
    (hasDerivAt_tildeEvenTerm_x r₁ r₂ n hxs).deriv, tildeOddTerm_of_lt n hxs,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) (2 * n)]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), (by positivity : (n : ℝ) + 1 ≠ 0)]
  ring

/-- Partial `s`-derivative of `tildeOddTerm (n + 1)` on `|x| < s`. -/
theorem hasDerivAt_tildeOddTerm_succ_s (r₁ r₂ : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    HasDerivAt (fun t ↦ tildeOddTerm r₁ r₂ (n + 1) x t)
      (r₁ ^ (n + 2) * r₂ ^ (n + 1) / (2 * 2 ^ (2 * (n + 1)) * (((n + 1)! : ℝ) ^ 2)) *
        (((n : ℝ) + 1) * (s + x) ^ n * (s - x) ^ (n + 1) +
          (s + x) ^ (n + 1) * ((n : ℝ) + 1) * (s - x) ^ n)) s := by
  simpa [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using (hasDerivAt_poly_s
    (r₁ ^ (n + 2) * r₂ ^ (n + 1) / (2 * 2 ^ (2 * (n + 1)) * (((n + 1)! : ℝ) ^ 2))) x s (n + 1)
    (n + 1)).congr_of_eventuallyEq (by filter_upwards [abs_lt_nhds_snd hxs] with t ht; simp [ht])

/-- Partial `x`-derivative of `tildeOddTerm (n + 1)` on `|x| < s`. -/
theorem hasDerivAt_tildeOddTerm_succ_x (r₁ r₂ : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    HasDerivAt (fun y ↦ tildeOddTerm r₁ r₂ (n + 1) y s)
      (r₁ ^ (n + 2) * r₂ ^ (n + 1) / (2 * 2 ^ (2 * (n + 1)) * (((n + 1)! : ℝ) ^ 2)) *
        (((n : ℝ) + 1) * (s + x) ^ n * (s - x) ^ (n + 1) -
          (s + x) ^ (n + 1) * ((n : ℝ) + 1) * (s - x) ^ n)) x := by
  simpa [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using (hasDerivAt_poly_x
    (r₁ ^ (n + 2) * r₂ ^ (n + 1) / (2 * 2 ^ (2 * (n + 1)) * (((n + 1)! : ℝ) ^ 2))) x s (n + 1)
    (n + 1)).congr_of_eventuallyEq (by filter_upwards [abs_lt_nhds_fst hxs] with y hy; simp [hy])

/-- Classical transformed PDE `(∂_s - ∂_x) tildeOddTerm (n + 1) = r₁ * tildeEvenTerm n`
on `|x| < s`. -/
theorem pde_tildeOddTerm_succ (r₁ r₂ : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    deriv (fun t ↦ tildeOddTerm r₁ r₂ (n + 1) x t) s -
        deriv (fun y ↦ tildeOddTerm r₁ r₂ (n + 1) y s) x = r₁ * tildeEvenTerm r₁ r₂ n x s := by
  rw [(hasDerivAt_tildeOddTerm_succ_s r₁ r₂ n hxs).deriv,
    (hasDerivAt_tildeOddTerm_succ_x r₁ r₂ n hxs).deriv, tildeEvenTerm_of_lt n hxs,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    show (2 : ℝ) ^ (2 * (n + 1)) = (2 : ℝ) ^ (2 * n + 1) * 2 by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), (by positivity : (n : ℝ) + 1 ≠ 0)]
  ring

/-- Classical transformed PDE `(∂_s - ∂_x) tildeOddTerm 0 = 0` on `|x| < s`. -/
theorem pde_tildeOddTerm_zero (r₁ r₂ : ℝ) {x s : ℝ} (hxs : |x| < s) :
    deriv (fun t ↦ tildeOddTerm r₁ r₂ 0 x t) s -
        deriv (fun y ↦ tildeOddTerm r₁ r₂ 0 y s) x = 0 := by
  have hs : HasDerivAt (fun t ↦ tildeOddTerm r₁ r₂ 0 x t) 0 s :=
    (hasDerivAt_const s (r₁ / 2)).congr_of_eventuallyEq (by
      filter_upwards [abs_lt_nhds_snd hxs] with t ht; exact tildeOddTerm_zero ht)
  have hx : HasDerivAt (fun y ↦ tildeOddTerm r₁ r₂ 0 y s) 0 x :=
    (hasDerivAt_const x (r₁ / 2)).congr_of_eventuallyEq (by
      filter_upwards [abs_lt_nhds_fst hxs] with y hy; exact tildeOddTerm_zero hy)
  rw [hs.deriv, hx.deriv, sub_zero]

/-- Untransformed even-transition net-distance density term `p_{A|A}^{2n+2}(x, s)`. -/
@[expose] def pEvenTerm (α β : ℝ) (n : ℕ) (x s : ℝ) : ℝ :=
  mocFactorA α β x s * tildeEvenTerm α β n x s

theorem pEvenTerm_def (α β : ℝ) (n : ℕ) (x s : ℝ) :
    pEvenTerm α β n x s = mocFactorA α β x s * tildeEvenTerm α β n x s := rfl

/-- Untransformed odd-transition net-distance density term `p_{B|A}^{2n+1}(x, s)`. -/
@[expose] def pOddTerm (α β : ℝ) (n : ℕ) (x s : ℝ) : ℝ :=
  mocFactorB α β x s * tildeOddTerm α β n x s

theorem pOddTerm_def (α β : ℝ) (n : ℕ) (x s : ℝ) :
    pOddTerm α β n x s = mocFactorB α β x s * tildeOddTerm α β n x s := rfl

private lemma hasDerivAt_mocFactorB_s (α β x s : ℝ) :
    HasDerivAt (fun t ↦ mocFactorB α β x t)
      ((-β - halfRateDiff α β) * mocFactorB α β x s) s := by
  simp_rw [mocFactorB_def]
  exact (((((hasDerivAt_id' s).const_mul (-β)).fun_sub
    (((hasDerivAt_id' s).add_const x).const_mul (halfRateDiff α β))).exp)).congr_deriv
    (by simp; ring)

private lemma hasDerivAt_mocFactorB_x (α β x s : ℝ) :
    HasDerivAt (fun y ↦ mocFactorB α β y s)
      ((-halfRateDiff α β) * mocFactorB α β x s) x := by
  simp_rw [mocFactorB_def]
  exact (((((hasDerivAt_const x (-β * s)).fun_sub (((hasDerivAt_const x s).fun_add
    (hasDerivAt_id' x)).const_mul (halfRateDiff α β))).exp))).congr_deriv (by simp; ring)

/-- Untransformed transport PDE `(∂_s + ∂_x + α) pEvenTerm = β * pOddTerm` on `|x| < s`. -/
theorem pde_pEvenTerm (α β : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    deriv (fun t ↦ pEvenTerm α β n x t) s +
        deriv (fun y ↦ pEvenTerm α β n y s) x + α * pEvenTerm α β n x s =
      β * pOddTerm α β n x s := by
  have hs := hasDerivAt_tildeEvenTerm_s α β n hxs
  have hx := hasDerivAt_tildeEvenTerm_x α β n hxs
  have hpde := pde_tildeEvenTerm α β n hxs; rw [hs.deriv, hx.deriv] at hpde
  simp_rw [pEvenTerm_def, pOddTerm_def, mocFactorA_eq_mocFactorB]
  rw [((hasDerivAt_mocFactorB_s α β x s).fun_mul hs).deriv,
    ((hasDerivAt_mocFactorB_x α β x s).fun_mul hx).deriv]
  linear_combination (mocFactorB α β x s) * hpde +
    (mocFactorB α β x s * tildeEvenTerm α β n x s) *
      (by rw [halfRateDiff_def]; ring : α - β - 2 * halfRateDiff α β = 0)

/-- Untransformed transport PDE `(∂_s - ∂_x + β) pOddTerm (n + 1) = α * pEvenTerm n`
on `|x| < s`. -/
theorem pde_pOddTerm_succ (α β : ℝ) (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    deriv (fun t ↦ pOddTerm α β (n + 1) x t) s -
        deriv (fun y ↦ pOddTerm α β (n + 1) y s) x + β * pOddTerm α β (n + 1) x s =
      α * pEvenTerm α β n x s := by
  have hs := hasDerivAt_tildeOddTerm_succ_s α β n hxs
  have hx := hasDerivAt_tildeOddTerm_succ_x α β n hxs
  have hpde := pde_tildeOddTerm_succ α β n hxs; rw [hs.deriv, hx.deriv] at hpde
  simp_rw [pOddTerm_def, pEvenTerm_def, mocFactorA_eq_mocFactorB]
  rw [((hasDerivAt_mocFactorB_s α β x s).fun_mul hs).deriv,
    ((hasDerivAt_mocFactorB_x α β x s).fun_mul hx).deriv]
  linear_combination (mocFactorB α β x s) * hpde

/-- Untransformed transport PDE `(∂_s - ∂_x + β) pOddTerm 0 = 0` on `|x| < s`. -/
theorem pde_pOddTerm_zero (α β : ℝ) {x s : ℝ} (hxs : |x| < s) :
    deriv (fun t ↦ pOddTerm α β 0 x t) s -
        deriv (fun y ↦ pOddTerm α β 0 y s) x + β * pOddTerm α β 0 x s = 0 := by
  have hds := (hasDerivAt_mocFactorB_s α β x s).fun_mul
    ((hasDerivAt_const s (α / 2)).congr_of_eventuallyEq (by
      filter_upwards [abs_lt_nhds_snd hxs] with t ht; exact tildeOddTerm_zero (r₂ := β) ht))
  have hdx := (hasDerivAt_mocFactorB_x α β x s).fun_mul
    ((hasDerivAt_const x (α / 2)).congr_of_eventuallyEq (by
      filter_upwards [abs_lt_nhds_fst hxs] with y hy; exact tildeOddTerm_zero (r₂ := β) hy))
  simp_rw [pOddTerm_def]; rw [hds.deriv, hdx.deriv]; ring

/-! ### Neumann series summation and Bessel identification -/

/-- Neumann series of `tildeOddTerm` sums to `α / 2 * I₀(√(α β (s + x)(s - x)))`. -/
theorem hasSum_tildeOddTerm {α β x s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hxs : |x| < s) :
    HasSum (fun n ↦ tildeOddTerm α β n x s)
      (α / 2 * Real.besselI 0 (√(α * β * (s + x) * (s - x)))) := by
  have ⟨hsp, hsm⟩ : 0 < s + x ∧ 0 < s - x := by constructor <;> linarith [abs_lt.mp hxs]
  let z : ℝ := √(α * β * (s + x) * (s - x))
  have hzsq : z ^ 2 = α * β * (s + x) * (s - x) := Real.sq_sqrt (by positivity)
  refine ((by simpa using Real.hasSum_besselI_natCast 0 z :
    HasSum (fun n ↦ (z / 2) ^ (2 * n) / (n ! * n !)) (Real.besselI 0 z)).mul_left
    (α / 2)).congr_fun fun n ↦ ?_
  rw [tildeOddTerm_of_lt n hxs, div_pow, pow_mul z 2 n, hzsq, mul_pow, mul_pow, mul_pow]; ring

/-- Neumann series of `tildeEvenTerm` sums to
`1 / 2 * √(α β (s + x) / (s - x)) * I₁(√(α β (s + x)(s - x)))`. -/
theorem hasSum_tildeEvenTerm {α β x s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hxs : |x| < s) :
    HasSum (fun n ↦ tildeEvenTerm α β n x s)
      (1 / 2 * √(α * β * (s + x) / (s - x)) *
        Real.besselI 1 (√(α * β * (s + x) * (s - x)))) := by
  have ⟨hsp, hsm⟩ : 0 < s + x ∧ 0 < s - x := by constructor <;> linarith [abs_lt.mp hxs]
  let z : ℝ := √(α * β * (s + x) * (s - x))
  have hzsq : z ^ 2 = α * β * (s + x) * (s - x) := Real.sq_sqrt (by positivity)
  have hprod : √(α * β * (s + x) / (s - x)) * z = α * β * (s + x) := by
    rw [← Real.sqrt_mul (by positivity), show α * β * (s + x) / (s - x) *
      (α * β * (s + x) * (s - x)) = (α * β * (s + x)) ^ 2 by field_simp [hsm.ne'],
      Real.sqrt_sq (by positivity)]
  refine ((by simpa using Real.hasSum_besselI_natCast 1 z :
    HasSum (fun n ↦ (z / 2) ^ (2 * n + 1) / (n ! * (n + 1)!)) (Real.besselI 1 z)).mul_left
    (1 / 2 * √(α * β * (s + x) / (s - x)))).congr_fun fun n ↦ ?_
  have hlhs : 1 / 2 * √(α * β * (s + x) / (s - x)) * ((α * β * (s + x) * (s - x)) ^ n * z /
      (2 ^ (2 * n) * 2) / ((n ! : ℝ) * ((n + 1)! : ℝ))) =
      ((α * β * (s + x) * (s - x)) ^ n * (√(α * β * (s + x) / (s - x)) * z)) /
        (2 * (2 ^ (2 * n) * 2) * ((n ! : ℝ) * ((n + 1)! : ℝ))) := by ring
  rw [tildeEvenTerm_of_lt n hxs, div_pow, pow_add z (2 * n) 1, pow_one, pow_mul z 2 n, hzsq,
    pow_succ (2 : ℝ) (2 * n), hlhs, hprod, mul_pow, mul_pow, mul_pow]; ring

/-- Full Neumann series summation for `netDistDensityA` on `|x| < s`. -/
theorem hasSum_netDistDensityA {α β x s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hxs : |x| < s) :
    HasSum (fun n ↦ mocFactorA α β x s * (tildeOddTerm α β n x s + tildeEvenTerm α β n x s))
      (netDistDensityA α β x s) := by
  have hmem : x ∈ {y : ℝ | |y| < s} := hxs
  simpa [netDistDensityA_def, Set.indicator_of_mem hmem] using
    ((hasSum_tildeOddTerm hα hβ hxs).add
      (hasSum_tildeEvenTerm hα hβ hxs)).mul_left (mocFactorA α β x s)

private lemma mocFactorB_eq_mocFactorA_swap (α β x s : ℝ) :
    mocFactorB α β x s = mocFactorA β α (-x) s := by
  rw [mocFactorB_def, mocFactorA_def, halfRateDiff_def, halfRateDiff_def]; congr 1; ring

/-- Symmetry between `netDistDensityB` and `netDistDensityA` under `(α, β, x) ↦ (β, α, -x)`. -/
theorem netDistDensityB_eq_netDistDensityA_swap (α β x s : ℝ) :
    netDistDensityB α β x s = netDistDensityA β α (-x) s := by
  rw [netDistDensityB_def, netDistDensityA_def]; by_cases hxs : |x| < s
  · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem (by simpa [abs_neg] using hxs),
      mocFactorB_eq_mocFactorA_swap]; congr 2 <;> ring_nf
  · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem (by simpa [abs_neg] using hxs)]

/-- Full Neumann series summation for `netDistDensityB` on `|x| < s`. -/
theorem hasSum_netDistDensityB {α β x s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hxs : |x| < s) :
    HasSum (fun n ↦
        mocFactorB α β x s * (tildeOddTerm β α n (-x) s + tildeEvenTerm β α n (-x) s))
      (netDistDensityB α β x s) := by
  rw [netDistDensityB_eq_netDistDensityA_swap]; simpa [mocFactorB_eq_mocFactorA_swap] using
    hasSum_netDistDensityA hβ hα (by simpa [abs_neg] using hxs)

private lemma two_mul_sqrt_netDist (α β ℓ s : ℝ) :
    √(α * β * (2 * ℓ) * (2 * (s - ℓ))) = 2 * √(α * β * ℓ * (s - ℓ)) := by
  rw [show α * β * (2 * ℓ) * (2 * (s - ℓ)) = 2 ^ 2 * (α * β * ℓ * (s - ℓ)) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Coordinate transformation `f_{A|A}(ℓ, s) = 2 p_{X_A}(2ℓ - s, s)`. -/
theorem transitDensityAA_eq_two_mul_netDistDensityA (α β ℓ s : ℝ) :
    transitDensityAA α β ℓ s = 2 * netDistDensityA α β (netDist ℓ s) s := by
  by_cases hℓ : ℓ ∈ Ioo 0 s
  · rw [transitDensityAA_of_mem hℓ, netDistDensityA_def,
      Set.indicator_of_mem (abs_netDist_lt_iff.mpr hℓ), mocFactorA_netDist, netDist_def,
      show s + (2 * ℓ - s) = 2 * ℓ by ring, show s - (2 * ℓ - s) = 2 * (s - ℓ) by ring,
      two_mul_sqrt_netDist, show α * β * (2 * ℓ) / (2 * (s - ℓ)) = α * β * ℓ / (s - ℓ) by
        field_simp]; ring
  · simp [hℓ, netDistDensityA_def, abs_netDist_lt_iff]

/-- Coordinate transformation `f_{A|B}(ℓ, s) = 2 p_{X_B}(2ℓ - s, s)`. -/
theorem transitDensityAB_eq_two_mul_netDistDensityB (α β ℓ s : ℝ) :
    transitDensityAB α β ℓ s = 2 * netDistDensityB α β (netDist ℓ s) s := by
  by_cases hℓ : ℓ ∈ Ioo 0 s
  · rw [transitDensityAB_of_mem hℓ, netDistDensityB_def,
      Set.indicator_of_mem (abs_netDist_lt_iff.mpr hℓ), ← mocFactorA_eq_mocFactorB,
      mocFactorA_netDist, netDist_def,
      show s + (2 * ℓ - s) = 2 * ℓ by ring, show s - (2 * ℓ - s) = 2 * (s - ℓ) by ring,
      two_mul_sqrt_netDist, show α * β * (2 * (s - ℓ)) / (2 * ℓ) = α * β * (s - ℓ) / ℓ by
        field_simp]; ring
  · simp [hℓ, netDistDensityB_def, abs_netDist_lt_iff]

private lemma sqrt_mul_div_eq (c : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(c * a / b) = √c * (a / √(a * b)) := by
  rcases le_or_gt 0 c with hc | hc
  · rw [mul_div_assoc, Real.sqrt_mul hc, show a / b = a ^ 2 / (a * b) by
      field_simp [ha.ne', hb.ne'], Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le]
  · simp [Real.sqrt_eq_zero_of_nonpos hc.le, Real.sqrt_eq_zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc.le ha.le) hb.le)]

/-- Expanded combined transit-length density `f_A(ℓ, s)` on `ℓ ∈ (0, s)`. -/
theorem transitDensityA_eq_expanded {α β ω ℓ s : ℝ} (hℓ : ℓ ∈ Ioo 0 s) :
    transitDensityA α β ω ℓ s =
      Real.exp (-α * ℓ - β * (s - ℓ)) *
        ((ω * α + (1 - ω) * β) * Real.besselI 0 (2 * √(α * β * ℓ * (s - ℓ))) +
          √(α * β) * (((2 * ω - 1) * ℓ + (1 - ω) * s) / √(ℓ * (s - ℓ))) *
            Real.besselI 1 (2 * √(α * β * ℓ * (s - ℓ)))) := by
  rw [transitDensityA_def, transitDensityAA_of_mem hℓ, transitDensityAB_of_mem hℓ,
    sqrt_mul_div_eq (α * β) hℓ.1 (sub_pos.mpr hℓ.2),
    sqrt_mul_div_eq (α * β) (sub_pos.mpr hℓ.2) hℓ.1, mul_comm (s - ℓ) ℓ]; ring

/-! ### Boundary limits at `ℓ → 0⁺` and `ℓ → s⁻` -/

/-- Complementary coordinate symmetry `f_{A|A}(s - ℓ, s) = f_{A|B}(ℓ, s)`. -/
theorem transitDensityAA_sub (α β ℓ s : ℝ) :
    transitDensityAA α β (s - ℓ) s = transitDensityAB β α ℓ s := by
  have hmem : s - ℓ ∈ Ioo 0 s ↔ ℓ ∈ Ioo 0 s := by
    simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hℓ : ℓ ∈ Ioo 0 s
  · rw [transitDensityAA_of_mem (hmem.mpr hℓ), transitDensityAB_of_mem hℓ]; congr 2 <;> ring_nf
  · rw [transitDensityAA_of_notMem (fun h ↦ hℓ (hmem.mp h)), transitDensityAB_of_notMem hℓ]

/-- Complementary coordinate symmetry `f_{A|B}(s - ℓ, s) = f_{A|A}(ℓ, s)`. -/
theorem transitDensityAB_sub (α β ℓ s : ℝ) :
    transitDensityAB α β (s - ℓ) s = transitDensityAA β α ℓ s := by
  simpa [sub_sub_cancel] using (transitDensityAA_sub β α (s - ℓ) s).symm

/-- Complementary coordinate symmetry `f_A(s - ℓ, s)` under `(α, β, ω) ↦ (β, α, 1 - ω)`. -/
theorem transitDensityA_sub (α β ω ℓ s : ℝ) :
    transitDensityA α β ω (s - ℓ) s = transitDensityA β α (1 - ω) ℓ s := by
  rw [transitDensityA_def, transitDensityA_def, transitDensityAA_sub, transitDensityAB_sub]; ring

private lemma Ioo_mem_nhdsGT {s : ℝ} (hs : 0 < s) : Ioo 0 s ∈ 𝓝[>] 0 :=
  inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hs))

/-- Right-hand boundary limit of `transitDensityAA` as `ℓ → 0⁺`. -/
theorem tendsto_transitDensityAA_nhdsGT_zero {α β s : ℝ} (hs : 0 < s) :
    Tendsto (fun ℓ ↦ transitDensityAA α β ℓ s) (𝓝[>] 0) (𝓝 (α * Real.exp (-β * s))) := by
  refine Tendsto.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hs] with ℓ hℓ; exact (transitDensityAA_of_mem hℓ).symm) ?_
  have h0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have h1 : Continuous (Real.besselI 1) := by simpa using Real.continuous_besselI_natCast 1
  have hcont : ContinuousAt (fun ℓ : ℝ ↦ Real.exp (-α * ℓ - β * (s - ℓ)) *
      (α * Real.besselI 0 (2 * √(α * β * ℓ * (s - ℓ))) +
        √(α * β * ℓ / (s - ℓ)) * Real.besselI 1 (2 * √(α * β * ℓ * (s - ℓ))))) 0 :=
    (by fun_prop : ContinuousAt (fun ℓ : ℝ ↦ Real.exp (-α * ℓ - β * (s - ℓ))) 0).mul
      (((h0.comp (by fun_prop)).continuousAt.const_mul α).add
        ((Real.continuous_sqrt.continuousAt.comp ((continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) (by simpa using hs.ne'))).mul
          (h1.comp (by fun_prop)).continuousAt))
  simpa [Real.besselI_zero, mul_comm] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand boundary limit of `transitDensityAB` as `ℓ → 0⁺`. -/
theorem tendsto_transitDensityAB_nhdsGT_zero {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) :
    Tendsto (fun ℓ ↦ transitDensityAB α β ℓ s) (𝓝[>] 0)
      (𝓝 (β * (1 + α * s) * Real.exp (-β * s))) := by
  let z : ℝ → ℝ := fun ℓ ↦ 2 * √(α * β * ℓ * (s - ℓ))
  have hev : (fun ℓ ↦ transitDensityAB α β ℓ s) =ᶠ[𝓝[>] 0]
      (fun ℓ ↦ Real.exp (-α * ℓ - β * (s - ℓ)) * (β * Real.besselI 0 (z ℓ) +
        (α * β * (s - ℓ)) * ((z ℓ / 2) ^ (-1 : ℝ) * Real.besselI 1 (z ℓ)))) := by
    filter_upwards [Ioo_mem_nhdsGT hs] with ℓ hℓ
    have ⟨hℓ0, hsℓ⟩ : 0 < ℓ ∧ 0 < s - ℓ := ⟨hℓ.1, sub_pos.mpr hℓ.2⟩
    rw [transitDensityAB_of_mem hℓ, show √(α * β * (s - ℓ) / ℓ) = α * β * (s - ℓ) *
      (z ℓ / 2) ^ (-1 : ℝ) by rw [show z ℓ / 2 = √(α * β * ℓ * (s - ℓ)) by dsimp only [z]; ring,
        Real.rpow_neg_one, ← div_eq_mul_inv, show α * β * (s - ℓ) / ℓ = (α * β * (s - ℓ)) ^ 2 /
          (α * β * ℓ * (s - ℓ)) by field_simp [hα.ne', hβ.ne', hℓ0.ne', hsℓ.ne'],
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]]
    dsimp only [z]; ring
  refine Tendsto.congr' hev.symm ?_
  have h0z : Tendsto z (𝓝 0) (𝓝 0) := by simpa [z] using (by fun_prop : Continuous z).tendsto 0
  have hz : Tendsto z (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨h0z.mono_left nhdsWithin_le_nhds, (by
      filter_upwards [Ioo_mem_nhdsGT hs] with ℓ hℓ
      have ⟨hℓ0, hsℓ⟩ : 0 < ℓ ∧ 0 < s - ℓ := ⟨hℓ.1, sub_pos.mpr hℓ.2⟩
      change 0 < 2 * √(α * β * ℓ * (s - ℓ)); positivity)⟩
  have hB1 : Tendsto (fun ℓ ↦ (z ℓ / 2) ^ (-1 : ℝ) * Real.besselI 1 (z ℓ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two] using
      (Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero 1).comp hz
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have h0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have hB0 := ((h0.continuousAt (x := 0)).tendsto.comp h0z).mono_left hle
  have hexp := ((by fun_prop : Continuous (fun ℓ ↦ Real.exp (-α * ℓ - β * (s - ℓ)))).tendsto
    0).mono_left hle
  have hlin := ((by fun_prop : Continuous (fun ℓ ↦ α * β * (s - ℓ))).tendsto 0).mono_left hle
  simpa [Function.comp_def, Real.besselI_zero, mul_add, add_mul, mul_comm, mul_left_comm,
    mul_assoc] using hexp.mul ((hB0.const_mul β).add (hlin.mul hB1))

/-- Right-hand boundary limit of `transitDensityA` as `ℓ → 0⁺`. -/
theorem tendsto_transitDensityA_nhdsGT_zero {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) (ω : ℝ) :
    Tendsto (fun ℓ ↦ transitDensityA α β ω ℓ s) (𝓝[>] 0)
      (𝓝 ((ω * α + (1 - ω) * β * (1 + α * s)) * Real.exp (-β * s))) := by
  simp_rw [transitDensityA_def]
  simpa [mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc] using
    ((tendsto_transitDensityAA_nhdsGT_zero (α := α) (β := β) hs).const_mul ω).add
      ((tendsto_transitDensityAB_nhdsGT_zero hα hβ hs).const_mul (1 - ω))

/-- Left-hand boundary limit of `transitDensityA` as `ℓ → s⁻`. -/
theorem tendsto_transitDensityA_nhdsLT_self {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) (ω : ℝ) :
    Tendsto (fun ℓ ↦ transitDensityA α β ω ℓ s) (𝓝[<] s)
      (𝓝 (((1 - ω) * β + ω * α * (1 + β * s)) * Real.exp (-α * s))) := by
  have hsub : Tendsto (fun ℓ : ℝ ↦ s - ℓ) (𝓝[<] s) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(by
        simpa using ((by fun_prop : Continuous (fun ℓ : ℝ ↦ s - ℓ)).tendsto s).mono_left
          nhdsWithin_le_nhds),
      (by filter_upwards [self_mem_nhdsWithin] with ℓ hℓ; exact sub_pos.mpr hℓ)⟩
  simpa [Function.comp_def, transitDensityA_sub] using
    (tendsto_transitDensityA_nhdsGT_zero hβ hα hs (1 - ω)).comp hsub

/-! ### Erratum witness for the sign-inverted Heaviside factor `\Theta(\ell(\ell - s))` -/

/-- Literal continuous part of `f_{A|A}(ℓ, s)` using `heavisideStep (ℓ * (ℓ - s))`. -/
@[expose] def literalTransitDensityAA (α β ℓ s : ℝ) : ℝ :=
  heavisideStep (ℓ * (ℓ - s)) * Real.exp (-α * ℓ - β * (s - ℓ)) *
    (α * Real.besselI 0 (2 * √(α * β * ℓ * (s - ℓ))) +
      √(α * β * ℓ / (s - ℓ)) * Real.besselI 1 (2 * √(α * β * ℓ * (s - ℓ))))

theorem literalTransitDensityAA_def (α β ℓ s : ℝ) : literalTransitDensityAA α β ℓ s =
    heavisideStep (ℓ * (ℓ - s)) * Real.exp (-α * ℓ - β * (s - ℓ)) *
      (α * Real.besselI 0 (2 * √(α * β * ℓ * (s - ℓ))) +
        √(α * β * ℓ / (s - ℓ)) * Real.besselI 1 (2 * √(α * β * ℓ * (s - ℓ)))) := rfl

/-- Literal `f_{A|A}` measure using `literalTransitDensityAA`. -/
@[expose] def literalTransitMeasureAA (α β s : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-α * s)) • Measure.dirac s +
    volume.withDensity (fun ℓ ↦ ENNReal.ofReal (literalTransitDensityAA α β ℓ s))

theorem literalTransitMeasureAA_def (α β s : ℝ) :
    literalTransitMeasureAA α β s = ENNReal.ofReal (Real.exp (-α * s)) • Measure.dirac s +
      volume.withDensity (fun ℓ ↦ ENNReal.ofReal (literalTransitDensityAA α β ℓ s)) := rfl

/-- On `(0, s)`, `literalTransitDensityAA` vanishes identically since `ℓ * (ℓ - s) < 0`. -/
theorem literalTransitDensityAA_eq_zero_of_mem_Ioo (α β : ℝ) {ℓ s : ℝ} (hℓ : ℓ ∈ Ioo 0 s) :
    literalTransitDensityAA α β ℓ s = 0 := by
  simp [literalTransitDensityAA_def, mul_neg_of_pos_of_neg hℓ.1 (sub_neg.mpr hℓ.2)]

/-- The integral of `literalTransitDensityAA` over `[0, s]` is zero for all `s ≥ 0`. -/
theorem integral_literalTransitDensityAA_eq_zero (α β : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ℓ in (0 : ℝ)..s, literalTransitDensityAA α β ℓ s = 0 := by
  refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
  filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ ℓ : ℝ, ℓ ≠ s)] with ℓ hℓ hmem
  rw [Set.uIoc_of_le hs, Set.mem_Ioc] at hmem
  exact literalTransitDensityAA_eq_zero_of_mem_Ioo α β ⟨hmem.1, lt_of_le_of_ne hmem.2 hℓ⟩

/-- On `[0, s]`, the literal measure assigns only the atom mass `exp (-α * s)`. -/
theorem literalTransitMeasureAA_Icc_eq (α β : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    literalTransitMeasureAA α β s (Icc 0 s) = ENNReal.ofReal (Real.exp (-α * s)) := by
  rw [literalTransitMeasureAA_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (⟨hs, le_rfl⟩ : s ∈ Icc 0 s), mul_one,
    withDensity_apply _ measurableSet_Icc, lintegral_congr_ae (show (fun ℓ ↦ ENNReal.ofReal
      (literalTransitDensityAA α β ℓ s)) =ᵐ[volume.restrict (Icc 0 s)] 0 by
      filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ ℓ : ℝ, ℓ ≠ 0),
        ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ ℓ : ℝ, ℓ ≠ s),
        ae_restrict_mem measurableSet_Icc] with ℓ h0 hs' hm
      simp [literalTransitDensityAA_eq_zero_of_mem_Ioo α β
        ⟨lt_of_le_of_ne hm.1 h0.symm, lt_of_le_of_ne hm.2 hs'⟩])]; simp

/-- Failure of probability normalization on `[0, s]` for `literalTransitMeasureAA` when
`α, s > 0`. -/
theorem literalTransitMeasureAA_Icc_lt_one {α : ℝ} (hα : 0 < α) (β : ℝ) {s : ℝ} (hs : 0 < s) :
    literalTransitMeasureAA α β s (Icc 0 s) < 1 := by
  rw [literalTransitMeasureAA_Icc_eq α β hs.le, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; exact Real.exp_lt_one_iff.mpr (by nlinarith)

/-- Concrete numerical erratum witness at `α = 1`, `β = 1`, `s = 2`, `ℓ = 1`. -/
theorem literalTransitDensityAA_erratum_witness :
    literalTransitDensityAA 1 1 1 2 = 0 ∧ 0 < transitDensityAA 1 1 1 2 ∧
      literalTransitMeasureAA 1 1 2 (Icc 0 2) = ENNReal.ofReal (Real.exp (-2)) ∧
      Real.exp (-2) < 1 := by
  refine ⟨literalTransitDensityAA_eq_zero_of_mem_Ioo 1 1 (by norm_num), ?_,
    (by simpa using literalTransitMeasureAA_Icc_eq 1 1 (by norm_num)),
    Real.exp_lt_one_iff.mpr (by norm_num)⟩
  rw [transitDensityAA_of_mem (by norm_num)]
  have := Real.besselI_zero_left_pos (2 * √(1 * 1 * 1 * (2 - 1)))
  have := (Real.besselI_pos (ν := 1) (x := 2 * √(1 * 1 * 1 * (2 - 1)))
    (by norm_num) (by norm_num)).le
  have := Real.exp_pos (-1 * 1 - 1 * (2 - 1)); positivity

end Papers.arxiv_2412_19359

end
