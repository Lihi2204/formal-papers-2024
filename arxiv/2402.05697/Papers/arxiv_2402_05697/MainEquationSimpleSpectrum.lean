module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.MainEquationScaling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Form Solutions and Simple Spectrum of `zeroPotentialJumpSL`

This module derives the closed-form solutions `phiLeft` and `phiRight` on `zeroPotentialJumpSL`
(`T = 2, b = 1, q ≡ 0, a₁ = 2i, a₂ = 1, h = H = 0, d₁ = 1, d₂ = 0`) and proves that every zero
of its characteristic function `zeroPotentialJumpSL.charDelta` is simple
(`Δ(λ) = 0 ⇒ Δ'(λ) ≠ 0`).

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 264 and 358–360.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

/-- Closed-form left solution `φ(x, ρ²) = cosh (2 * ρ * x)` on `zeroPotentialJumpSL` for
`x ∈ [0, 1]`. -/
theorem zeroPotentialJumpSL_phiLeft_eq (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    zeroPotentialJumpSL.phiLeft (ρ ^ 2) x = Complex.cosh (2 * ρ * (x : ℂ)) ∧
      zeroPotentialJumpSL.phiDerivLeft (ρ ^ 2) x =
        2 * ρ * Complex.sinh (2 * ρ * (x : ℂ)) := by
  let L := zeroPotentialJumpSL
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let y : ℝ → ℂ := fun t ↦ Complex.cosh (2 * ρ * (t : ℂ))
  let y' : ℝ → ℂ := fun t ↦ 2 * ρ * Complex.sinh (2 * ρ * (t : ℂ))
  have harg : Continuous (fun t : ℝ ↦ 2 * ρ * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have hy_sol : IsIntervalODESol L.q L.a₁ (ρ ^ 2) 0 1 y y' := by
    refine ⟨(Complex.continuous_cosh.comp harg).continuousOn,
      (continuous_const.mul (Complex.continuous_sinh.comp harg)).continuousOn,
      fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ ↦ 2 * ρ * (s : ℂ)) (2 * ρ) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (2 * ρ)
      have hc := (Complex.hasDerivAt_cosh (2 * ρ * (t : ℂ))).comp t h1
      have hd : Complex.sinh (2 * ρ * (t : ℂ)) * (2 * ρ) = y' t := by dsimp only [y']; ring
      exact (hc.congr_deriv hd).hasDerivWithinAt
    · have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt y' ((0 - ρ ^ 2 * L.a₁ ^ 2) * y s) s := by
        intro s _
        have h1 : HasDerivAt (fun u : ℝ ↦ 2 * ρ * (u : ℂ)) (2 * ρ) s := by
          simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (2 * ρ)
        have hs := ((Complex.hasDerivAt_sinh (2 * ρ * (s : ℂ))).comp s h1).const_mul (2 * ρ)
        refine hs.congr_deriv ?_
        dsimp only [y, L]
        rw [zeroPotentialJumpSL_a₁]
        have hi : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination 4 * ρ ^ 2 * Complex.cosh (2 * ρ * (s : ℂ)) * hi
      have hint : IntervalIntegrable (fun s ↦ (0 - ρ ^ 2 * L.a₁ ^ 2) * y s) volume 0 t :=
        ((Complex.continuous_cosh.comp harg).const_mul _).intervalIntegrable _ _
      simpa [y', L, zeroPotentialJumpSL_q, zeroPotentialJumpSL_a₁] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hphi_sol : IsIntervalODESol L.q L.a₁ (ρ ^ 2) 0 1
      (L.phiLeft (ρ ^ 2)) (L.phiDerivLeft (ρ ^ 2)) := by
    simpa [L, zeroPotentialJumpSL_b] using (L.phi_isJumpODESol (ρ ^ 2)).1
  have hphi_int : IntervalIntegrable L.q volume 0 1 := by
    simpa [L, zeroPotentialJumpSL_b] using L.hq_int_left
  exact intervalODESol_unique_forward h01 hphi_int hphi_sol hy_sol
    (by simp [y, L]) (by simp [y', L]) x hx

/-- Closed-form right solution on `zeroPotentialJumpSL` for `x ∈ [1, 2]`:
`φ(x, ρ²) = cosh (2 * ρ) * cos (ρ * (x - 1)) + 2 * sinh (2 * ρ) * sin (ρ * (x - 1))`. -/
theorem zeroPotentialJumpSL_phiRight_eq (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    zeroPotentialJumpSL.phiRight (ρ ^ 2) x =
      Complex.cosh (2 * ρ) * Complex.cos (ρ * ((x - 1 : ℝ) : ℂ)) +
        2 * Complex.sinh (2 * ρ) * Complex.sin (ρ * ((x - 1 : ℝ) : ℂ)) ∧
      zeroPotentialJumpSL.phiDerivRight (ρ ^ 2) x =
        -ρ * Complex.cosh (2 * ρ) * Complex.sin (ρ * ((x - 1 : ℝ) : ℂ)) +
          2 * ρ * Complex.sinh (2 * ρ) * Complex.cos (ρ * ((x - 1 : ℝ) : ℂ)) := by
  let L := zeroPotentialJumpSL
  have h12 : (1 : ℝ) ≤ 2 := one_le_two
  let y : ℝ → ℂ := fun t ↦
    Complex.cosh (2 * ρ) * Complex.cos (ρ * ((t - 1 : ℝ) : ℂ)) +
      2 * Complex.sinh (2 * ρ) * Complex.sin (ρ * ((t - 1 : ℝ) : ℂ))
  let y' : ℝ → ℂ := fun t ↦
    -ρ * Complex.cosh (2 * ρ) * Complex.sin (ρ * ((t - 1 : ℝ) : ℂ)) +
      2 * ρ * Complex.sinh (2 * ρ) * Complex.cos (ρ * ((t - 1 : ℝ) : ℂ))
  have harg : Continuous (fun t : ℝ ↦ ρ * ((t - 1 : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))
  have hy_sol : IsIntervalODESol L.q L.a₂ (ρ ^ 2) 1 2 y y' := by
    refine ⟨((continuous_const.mul (Complex.continuous_cos.comp harg)).add
        (continuous_const.mul (Complex.continuous_sin.comp harg))).continuousOn,
      ((continuous_const.mul (Complex.continuous_sin.comp harg)).add
        (continuous_const.mul (Complex.continuous_cos.comp harg))).continuousOn,
      fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ ↦ ρ * ((s - 1 : ℝ) : ℂ)) ρ t := by
        simpa using (((hasDerivAt_id t).sub_const (1 : ℝ)).ofReal_comp).const_mul ρ
      have hc := ((Complex.hasDerivAt_cos (ρ * ((t - 1 : ℝ) : ℂ))).comp t h1).const_mul
        (Complex.cosh (2 * ρ))
      have hs := ((Complex.hasDerivAt_sin (ρ * ((t - 1 : ℝ) : ℂ))).comp t h1).const_mul
        (2 * Complex.sinh (2 * ρ))
      exact ((hc.add hs).congr_deriv (by dsimp only [y']; ring)).hasDerivWithinAt
    · have hderiv : ∀ s ∈ uIcc (1 : ℝ) t,
          HasDerivAt y' ((0 - ρ ^ 2 * L.a₂ ^ 2) * y s) s := by
        intro s _
        have h1 : HasDerivAt (fun u : ℝ ↦ ρ * ((u - 1 : ℝ) : ℂ)) ρ s := by
          simpa using (((hasDerivAt_id s).sub_const (1 : ℝ)).ofReal_comp).const_mul ρ
        have hs := ((Complex.hasDerivAt_sin (ρ * ((s - 1 : ℝ) : ℂ))).comp s h1).const_mul
          (-ρ * Complex.cosh (2 * ρ))
        have hc := ((Complex.hasDerivAt_cos (ρ * ((s - 1 : ℝ) : ℂ))).comp s h1).const_mul
          (2 * ρ * Complex.sinh (2 * ρ))
        refine (hs.add hc).congr_deriv ?_
        dsimp only [y, L]
        rw [zeroPotentialJumpSL_a₂]
        ring
      have hint : IntervalIntegrable (fun s ↦ (0 - ρ ^ 2 * L.a₂ ^ 2) * y s) volume 1 t :=
        (((continuous_const.mul (Complex.continuous_cos.comp harg)).add
          (continuous_const.mul (Complex.continuous_sin.comp harg))).const_mul
            _).intervalIntegrable _ _
      have hy't := (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
      simpa [y', L, zeroPotentialJumpSL_q, zeroPotentialJumpSL_a₂] using hy't
  have hphiR_sol : IsIntervalODESol L.q L.a₂ (ρ ^ 2) 1 2
      (L.phiRight (ρ ^ 2)) (L.phiDerivRight (ρ ^ 2)) := by
    simpa [L, zeroPotentialJumpSL_b, zeroPotentialJumpSL_T] using (L.phi_isJumpODESol (ρ ^ 2)).2.1
  have hphiR_int : IntervalIntegrable L.q volume 1 2 := by
    simpa [L, zeroPotentialJumpSL_b, zeroPotentialJumpSL_T] using L.hq_int_right
  obtain ⟨hphiL1, hphiL'1⟩ := zeroPotentialJumpSL_phiLeft_eq ρ (right_mem_Icc.mpr zero_le_one)
  have hy1 : L.phiRight (ρ ^ 2) 1 = y 1 := by
    have hj := (L.phi_isJumpODESol (ρ ^ 2)).2.2.1
    change L.phiRight (ρ ^ 2) 1 = 1 * L.phiLeft (ρ ^ 2) 1 at hj
    rw [hj, hphiL1]
    simp [y]
  have hy'1 : L.phiDerivRight (ρ ^ 2) 1 = y' 1 := by
    have hj := (L.phi_isJumpODESol (ρ ^ 2)).2.2.2
    change L.phiDerivRight (ρ ^ 2) 1 =
      L.phiDerivLeft (ρ ^ 2) 1 / 1 + 0 * L.phiLeft (ρ ^ 2) 1 at hj
    rw [hj, hphiL'1]
    simp [y']
  exact intervalODESol_unique_forward h12 hphiR_int hphiR_sol hy_sol hy1 hy'1 x hx

private lemma zeroPotentialJumpSL_charDelta_deriv_at_zero :
    deriv zeroPotentialJumpSL.charDelta 0 = -3 := by
  have h_diff := zeroPotentialJumpSL.differentiable_charDelta
  have hd : HasDerivAt zeroPotentialJumpSL.charDelta (deriv zeroPotentialJumpSL.charDelta 0) 0 :=
    (h_diff 0).hasDerivAt
  have hslope : Tendsto (fun t : ℝ ↦ zeroPotentialJumpSL.charDelta ((t : ℂ) ^ 2) / (t : ℂ) ^ 2)
      (𝓝[≠] 0) (𝓝 (deriv zeroPotentialJumpSL.charDelta 0)) := by
    have h0 : zeroPotentialJumpSL.charDelta 0 = 0 := by
      simpa using zeroPotentialJumpSL_charDelta_eq 0
    have hlim : Tendsto (fun z : ℂ ↦ zeroPotentialJumpSL.charDelta z / z)
        (𝓝[≠] 0) (𝓝 (deriv zeroPotentialJumpSL.charDelta 0)) := by
      have hsl := hd.tendsto_slope_zero
      simpa only [zero_add, smul_eq_mul, h0, sub_zero, inv_mul_eq_div] using hsl
    have hsq : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ ↦ (t : ℂ) ^ 2) := Complex.continuous_ofReal.pow 2
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht)
    exact hlim.comp hsq
  have hsin_lim : Tendsto (fun t : ℝ ↦ Complex.sin (t : ℂ) / (t : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
    have hs : HasDerivAt Complex.sin (Complex.cos 0) 0 := Complex.hasDerivAt_sin 0
    have hsl := hs.tendsto_slope_zero
    have hsl' : Tendsto (fun z : ℂ ↦ Complex.sin z / z) (𝓝[≠] 0) (𝓝 1) := by
      simpa only [zero_add, smul_eq_mul, Complex.sin_zero, sub_zero, inv_mul_eq_div,
        Complex.cos_zero] using hsl
    have hcoe : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht ↦ Complex.ofReal_ne_zero.mpr ht⟩
    exact hsl'.comp hcoe
  have hsinh_lim : Tendsto (fun t : ℝ ↦ Complex.sinh (2 * (t : ℂ)) / (t : ℂ)) (𝓝[≠] 0) (𝓝 2) := by
    have hs : HasDerivAt (fun z : ℂ ↦ Complex.sinh (2 * z)) (2 * Complex.cosh 0) 0 := by
      have h2z : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
      have h1 := (Complex.hasDerivAt_sinh (2 * (0 : ℂ))).comp 0 h2z
      refine h1.congr_deriv ?_
      simp [mul_comm]
    have hsl := hs.tendsto_slope_zero
    have hsl' : Tendsto (fun z : ℂ ↦ Complex.sinh (2 * z) / z) (𝓝[≠] 0) (𝓝 2) := by
      simpa only [zero_add, smul_eq_mul, mul_zero, Complex.sinh_zero, sub_zero, inv_mul_eq_div,
        Complex.cosh_zero, mul_one] using hsl
    have hcoe : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht ↦ Complex.ofReal_ne_zero.mpr ht⟩
    exact hsl'.comp hcoe
  have hcosh_lim : Tendsto (fun t : ℝ ↦ Complex.cosh (2 * (t : ℂ))) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ Complex.cosh (2 * (t : ℂ))) :=
      Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcos_lim : Tendsto (fun t : ℝ ↦ Complex.cos (t : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ Complex.cos (t : ℂ)) :=
      Complex.continuous_cos.comp Complex.continuous_ofReal
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hformula : Tendsto (fun t : ℝ ↦
      (Complex.sin (t : ℂ) / (t : ℂ)) * Complex.cosh (2 * (t : ℂ)) -
        2 * Complex.cos (t : ℂ) * (Complex.sinh (2 * (t : ℂ)) / (t : ℂ)))
      (𝓝[≠] 0) (𝓝 (-3)) := by
    have hlim :=
      (hsin_lim.mul hcosh_lim).sub (((tendsto_const_nhds (x :=
        (2 : ℂ))).mul hcos_lim).mul hsinh_lim)
    have hval : (1 : ℂ) * 1 - 2 * 1 * 2 = -3 := by norm_num
    rwa [hval] at hlim
  have heq : (fun t : ℝ ↦ zeroPotentialJumpSL.charDelta ((t : ℂ) ^ 2) / (t : ℂ) ^ 2) =ᶠ[𝓝[≠] 0]
      (fun t : ℝ ↦
        (Complex.sin (t : ℂ) / (t : ℂ)) * Complex.cosh (2 * (t : ℂ)) -
          2 * Complex.cos (t : ℂ) * (Complex.sinh (2 * (t : ℂ)) / (t : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [zeroPotentialJumpSL_charDelta_eq]
    field_simp [htc]
  exact tendsto_nhds_unique hslope (hformula.congr' heq.symm)

private lemma real_cosh_gt_four_thirds_of_one_le {u : ℝ} (hu : 1 ≤ |u|) :
    4 / 3 < Real.cosh u := by
  have hexp_ge : 8 / 3 ≤ Real.exp |u| := by
    have hpow := Real.sum_le_exp_of_nonneg (abs_nonneg u) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at hpow
    norm_num at hpow
    rw [← sq_abs u] at hpow
    have h2 : 1 ≤ |u| ^ 2 := by nlinarith
    have h3 : 1 ≤ |u| ^ 3 := by nlinarith
    linarith
  have hcosh_eq : Real.cosh u = (Real.exp |u| + Real.exp (-|u|)) / 2 := by
    rw [← Real.cosh_abs, Real.cosh_eq]
  have hpos : 0 < Real.exp (-|u|) := Real.exp_pos _
  linarith

private lemma zeroPotentialJumpSL_charDelta_rho_ne_both_zero {ρ : ℂ} (hρ : ρ ≠ 0)
    (h0 : zeroPotentialJumpSL.charDelta (ρ ^ 2) = 0)
    (hd : deriv zeroPotentialJumpSL.charDelta (ρ ^ 2) = 0) : False := by
  let g : ℂ → ℂ := fun z ↦
    Complex.sin z * Complex.cosh (2 * z) - 2 * Complex.cos z * Complex.sinh (2 * z)
  let g' : ℂ → ℂ := fun z ↦
    4 * Complex.sin z * Complex.sinh (2 * z) - 3 * Complex.cos z * Complex.cosh (2 * z)
  have hg_deriv : HasDerivAt g (g' ρ) ρ := by
    have h1 : HasDerivAt (fun z ↦ Complex.sin z * Complex.cosh (2 * z))
        (Complex.cos ρ * Complex.cosh (2 * ρ) +
          Complex.sin ρ * (Complex.sinh (2 * ρ) * 2)) ρ := by
      exact (Complex.hasDerivAt_sin ρ).mul
        ((Complex.hasDerivAt_cosh (2 * ρ)).comp ρ (by simpa using (hasDerivAt_id ρ).const_mul 2))
    have h2 : HasDerivAt (fun z ↦ 2 * Complex.cos z * Complex.sinh (2 * z))
        (2 * (-Complex.sin ρ) * Complex.sinh (2 * ρ) +
          2 * Complex.cos ρ * (Complex.cosh (2 * ρ) * 2)) ρ := by
      exact ((Complex.hasDerivAt_cos ρ).const_mul 2).mul
        ((Complex.hasDerivAt_sinh (2 * ρ)).comp ρ (by simpa using (hasDerivAt_id ρ).const_mul 2))
    exact (h1.sub h2).congr_deriv (by dsimp only [g']; ring)
  have hΔ_deriv : HasDerivAt (fun z ↦ zeroPotentialJumpSL.charDelta (z ^ 2))
      (deriv zeroPotentialJumpSL.charDelta (ρ ^ 2) * (2 * ρ)) ρ := by
    have houter := (zeroPotentialJumpSL.differentiable_charDelta (ρ ^ 2)).hasDerivAt
    have hsq : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * ρ) ρ := by
      simpa using (hasDerivAt_pow 2 ρ)
    exact houter.comp (h := fun z : ℂ ↦ z ^ 2) ρ hsq
  have hfg_deriv : HasDerivAt (fun z ↦ z * g z) (g ρ + ρ * g' ρ) ρ := by
    have h1 := (hasDerivAt_id ρ).mul hg_deriv
    exact h1.congr_deriv (by dsimp only [id]; ring)
  have heq : (fun z ↦ zeroPotentialJumpSL.charDelta (z ^ 2)) = fun z ↦ z * g z := by
    ext z; exact zeroPotentialJumpSL_charDelta_eq z
  have hderiv_eq : deriv zeroPotentialJumpSL.charDelta (ρ ^ 2) * (2 * ρ) = g ρ + ρ * g' ρ :=
    (hΔ_deriv.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (congrFun heq z).symm)).unique
      hfg_deriv
  have hg0 : g ρ = 0 := by
    rw [zeroPotentialJumpSL_charDelta_eq] at h0
    exact (mul_eq_zero.mp h0).resolve_left hρ
  have hg'0 : g' ρ = 0 := by
    rw [hd, zero_mul, hg0, zero_add] at hderiv_eq
    exact (mul_eq_zero.mp hderiv_eq.symm).resolve_left hρ
  have hcos_ne : Complex.cos ρ ≠ 0 := by
    intro hcos
    have hsin_ne : Complex.sin ρ ≠ 0 := by
      intro hsin
      have h1 := Complex.sin_sq_add_cos_sq ρ
      rw [hsin, hcos] at h1
      norm_num at h1
    dsimp only [g, g'] at hg0 hg'0
    rw [hcos, mul_zero, zero_mul, sub_zero] at hg0 hg'0
    have hcosh0 : Complex.cosh (2 * ρ) = 0 := (mul_eq_zero.mp hg0).resolve_left hsin_ne
    have hsinh0 : Complex.sinh (2 * ρ) = 0 := by
      have hmul : 4 * Complex.sin ρ * Complex.sinh (2 * ρ) = 0 := hg'0
      have h4s : 4 * Complex.sin ρ ≠ 0 := mul_ne_zero (by norm_num) hsin_ne
      exact (mul_eq_zero.mp hmul).resolve_left h4s
    have hsq := Complex.cosh_sq_sub_sinh_sq (2 * ρ)
    rw [hcosh0, hsinh0] at hsq
    norm_num at hsq
  have hcosh_ne : Complex.cosh (2 * ρ) ≠ 0 := by
    intro hcosh
    dsimp only [g] at hg0
    rw [hcosh, mul_zero, zero_sub] at hg0
    have h2cos : 2 * Complex.cos ρ ≠ 0 := mul_ne_zero two_ne_zero hcos_ne
    have hsinh0 : Complex.sinh (2 * ρ) = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp hg0)).resolve_left h2cos
    have hsq := Complex.cosh_sq_sub_sinh_sq (2 * ρ)
    rw [hcosh, hsinh0] at hsq
    norm_num at hsq
  have hrel1 : Complex.sin ρ * Complex.cosh (2 * ρ) = 2 * Complex.cos ρ * Complex.sinh (2 * ρ) :=
    sub_eq_zero.mp hg0
  have hrel2 : 4 * Complex.sin ρ * Complex.sinh (2 * ρ) =
      3 * Complex.cos ρ * Complex.cosh (2 * ρ) :=
    sub_eq_zero.mp hg'0
  have hsinh_ne : Complex.sinh (2 * ρ) ≠ 0 := by
    intro hsinh
    rw [hsinh, mul_zero] at hrel2
    have h3cos : 3 * Complex.cos ρ ≠ 0 := mul_ne_zero (by norm_num) hcos_ne
    exact hcosh_ne ((mul_eq_zero.mp hrel2.symm).resolve_left h3cos)
  have h46 : 4 * (Complex.sin ρ) ^ 2 = 6 * (Complex.cos ρ) ^ 2 := by
    have hid : (Complex.sin ρ * Complex.cosh (2 * ρ)) * (4 * Complex.sin ρ * Complex.sinh (2 * ρ)) =
        (2 * Complex.cos ρ * Complex.sinh (2 * ρ)) *
          (3 * Complex.cos ρ * Complex.cosh (2 * ρ)) := by rw [hrel1, hrel2]
    have hfactor : (4 * (Complex.sin ρ) ^ 2 - 6 * (Complex.cos ρ) ^ 2) *
        (Complex.cosh (2 * ρ) * Complex.sinh (2 * ρ)) = 0 := by
      linear_combination hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (mul_ne_zero hcosh_ne hsinh_ne))
  have hsin_sq : (Complex.sin ρ) ^ 2 = (3 / 5 : ℂ) := by
    linear_combination (h46 + 6 * Complex.sin_sq_add_cos_sq ρ) / 10
  have hcos_sq : (Complex.cos ρ) ^ 2 = (2 / 5 : ℂ) := by
    linear_combination Complex.sin_sq_add_cos_sq ρ - hsin_sq
  have hcos_im : (Complex.cos ρ).im = 0 := by
    have hre : ((Complex.cos ρ) * (Complex.cos ρ)).re = 2 / 5 := by rw [← sq, hcos_sq]; norm_num
    have him : ((Complex.cos ρ) * (Complex.cos ρ)).im = 0 := by rw [← sq, hcos_sq]; norm_num
    rw [Complex.mul_re] at hre
    rw [Complex.mul_im] at him
    have h0 : 2 * (Complex.cos ρ).re * (Complex.cos ρ).im = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hre0 | him0
    · have hre' : (Complex.cos ρ).re = 0 := by linarith
      rw [hre'] at hre
      nlinarith [sq_nonneg (Complex.cos ρ).im]
    · exact him0
  have hsin_im : (Complex.sin ρ).im = 0 := by
    have hre : ((Complex.sin ρ) * (Complex.sin ρ)).re = 3 / 5 := by rw [← sq, hsin_sq]; norm_num
    have him : ((Complex.sin ρ) * (Complex.sin ρ)).im = 0 := by rw [← sq, hsin_sq]; norm_num
    rw [Complex.mul_re] at hre
    rw [Complex.mul_im] at him
    have h0 : 2 * (Complex.sin ρ).re * (Complex.sin ρ).im = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hre0 | him0
    · have hre' : (Complex.sin ρ).re = 0 := by linarith
      rw [hre'] at hre
      nlinarith [sq_nonneg (Complex.sin ρ).im]
    · exact him0
  have hρ_im : ρ.im = 0 := by
    have hsplit : ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im ρ).symm
    have hsim : (Complex.sin ρ).im = Real.cos ρ.re * Real.sinh ρ.im := by
      conv_lhs => rw [hsplit, Complex.sin_add]
      rw [Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hcim : (Complex.cos ρ).im = -(Real.sin ρ.re * Real.sinh ρ.im) := by
      conv_lhs => rw [hsplit, Complex.cos_add]
      rw [Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hsin_im] at hsim
    rw [hcos_im] at hcim
    by_contra him_ne
    have hsinh_r_ne : Real.sinh ρ.im ≠ 0 := Real.sinh_ne_zero.mpr him_ne
    have hrcos : Real.cos ρ.re = 0 := (mul_eq_zero.mp hsim.symm).resolve_right hsinh_r_ne
    have hrsin : Real.sin ρ.re = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp hcim.symm)).resolve_right hsinh_r_ne
    have h1 := Real.sin_sq_add_cos_sq ρ.re
    rw [hrsin, hrcos] at h1
    norm_num at h1
  set t : ℝ := ρ.re
  have hρ_real : ρ = (t : ℂ) := Complex.ext rfl hρ_im
  have h1 : (Complex.sin ρ) ^ 2 * (Complex.cosh (2 * ρ)) ^ 2 =
      4 * (Complex.cos ρ) ^ 2 * (Complex.sinh (2 * ρ)) ^ 2 := by
    have hsq : (Complex.sin ρ * Complex.cosh (2 * ρ)) ^ 2 =
        (2 * Complex.cos ρ * Complex.sinh (2 * ρ)) ^ 2 := by rw [hrel1]
    linear_combination hsq
  have h2 : (3 / 5 : ℂ) * (Complex.cosh (2 * ρ)) ^ 2 =
      4 * (2 / 5 : ℂ) * (Complex.sinh (2 * ρ)) ^ 2 := by
    rw [hsin_sq, hcos_sq] at h1; exact h1
  have h3 : 3 * (Complex.cosh (2 * ρ)) ^ 2 = 8 * (Complex.sinh (2 * ρ)) ^ 2 := by
    linear_combination 5 * h2
  have h4 : (Complex.cosh (2 * ρ)) ^ 2 = 8 / 5 := by
    have hsub := Complex.cosh_sq_sub_sinh_sq (2 * ρ)
    calc
      (Complex.cosh (2 * ρ)) ^ 2
          = (8 * ((Complex.cosh (2 * ρ)) ^ 2 - (Complex.sinh (2 * ρ)) ^ 2) -
              (3 * (Complex.cosh (2 * ρ)) ^ 2 - 8 * (Complex.sinh (2 * ρ)) ^ 2)) / 5 := by ring
      _ = 8 / 5 := by rw [hsub, h3]; ring
  rw [hρ_real] at h4
  have hre4 := congr_arg Complex.re h4
  have hcosh_eq : Real.cosh (2 * t) ^ 2 = 8 / 5 := by
    simpa [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_cosh,
      ← Complex.ofReal_pow, Complex.ofReal_re] using hre4
  have hcosh_lt : Real.cosh (2 * t) ≤ 4 / 3 := by
    have hpos : 0 < Real.cosh (2 * t) := Real.cosh_pos (2 * t)
    nlinarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlt_abs : |2 * t| < 1 := by
    by_contra! hge
    have := real_cosh_gt_four_thirds_of_one_le hge
    linarith
  have ht_bound : |t| < Real.pi / 4 := by
    have h1' : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos zero_lt_two]
    linarith
  have hcos_gt : (1 / 2 : ℝ) < Real.cos t ^ 2 := by
    have hcos_gt0 : Real.cos (Real.pi / 4) < Real.cos t := by
      rw [← Real.cos_abs t]
      exact Real.strictAntiOn_cos ⟨abs_nonneg t, by linarith⟩
        ⟨by linarith, by linarith⟩ ht_bound
    rw [Real.cos_pi_div_four] at hcos_gt0
    have hsq_pos : 0 < Real.sqrt 2 / 2 := by positivity
    have h1' : (Real.sqrt 2 / 2) ^ 2 < Real.cos t ^ 2 := by nlinarith
    nlinarith [Real.sq_sqrt zero_le_two]
  have hcos_t_eq : Real.cos t ^ 2 = 2 / 5 := by
    rw [hρ_real] at hcos_sq
    have hre := congr_arg Complex.re hcos_sq
    simpa [← Complex.ofReal_cos, ← Complex.ofReal_pow] using hre
  linarith

/-- **Simple spectrum of the benchmark model `zeroPotentialJumpSL`**:
every zero of `zeroPotentialJumpSL.charDelta` is simple (`Δ(λ) = 0 ⇒ Δ'(λ) ≠ 0`). -/
theorem zeroPotentialJumpSL_simple_zeros :
    ∀ lam : ℂ, zeroPotentialJumpSL.charDelta lam = 0 →
      deriv zeroPotentialJumpSL.charDelta lam ≠ 0 := by
  intro lam hΔ hderiv
  by_cases h0 : lam = 0
  · subst h0
    rw [zeroPotentialJumpSL_charDelta_deriv_at_zero] at hderiv
    norm_num at hderiv
  · set ρ := sqrtUpperHalf lam
    have hρsq : ρ ^ 2 = lam := sq_sqrtUpperHalf lam
    have hρne : ρ ≠ 0 := fun h ↦ h0 (by rw [← hρsq, h]; norm_num)
    rw [← hρsq] at hΔ hderiv
    exact zeroPotentialJumpSL_charDelta_rho_ne_both_zero hρne hΔ hderiv

end Papers.arxiv_2402_05697
