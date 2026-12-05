module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15705.LyapunovIdentities

import PaperLib.Analysis.Sobolev.IntervalDirichletCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Constructive Lyapunov Exponential Stabilization (`Theorem th:ExpDec`)

This module formalizes the constructive Lyapunov exponential decay argument for small-data global
mild solutions of the delayed Hirota–Satsuma system (`arXiv:2408.15705v1`, Section 3.1,
Theorem `th:ExpDec`, Remark `re:mu`, `main.tex:178–184`, `540–624`):

1. **Spatial Morawetz nonlinear pairing identity (`hsForcing_morawetz_pairing_eq`)**: applies
   `inner_hsForcing_spatialH1PairValueCLM_eq_zero` and
   `IntervalSobolev.three_mul_setIntegral_sub_mul_value_sq_mul_gradient` on `[H_0^1(0, L)]^2` to
   rewrite the nonlinear Morawetz source terms into `∫ u^3 + 3 ∫ (L - 2x) u v v_x`.
2. **Cubic and mixed Morawetz estimates (`\eqref{eq:nlT.1}`, `\eqref{eq:nlT.2}`)**: proves
   `setIntegral_value_pow_three_le` and `three_mul_setIntegral_morawetz_mixed_le` via
   `IntervalSobolev.norm_intervalRepresentativeL_le_sqrt_mul_norm_gradient_Ioo_zero` and
   Cauchy–Schwarz.
3. **Explicit decay rate and exponential stabilization (`Theorem th:ExpDec`, `Remark re:mu`)**:
   defines `lyapunovDecayRateBound`, combines `exp_mul_lyapunovFunctional_inhomStateTraj_sub_le`
   with Dirichlet Poincaré's inequality across unit time blocks `[m, m + 1]` of
   `globalNonlinearState`, and establishes `exponential_stabilization_lyapunov_of_params`,
   `exponential_stabilization_lyapunov_of_re_mu`, and `exponential_stabilization_lyapunov`.

## Main declarations

* `Papers.«arxiv-2408.15705».lyapunovDecayRateBound`: explicit upper bound
  `min (π^2 μ₁ (3 - 16 L^(3/2) r) / (2 L^2 (1 + L μ₁))) (μ₂ / (h (1 + μ₂)))` (`\eqref{eq:lambda}`).
* `Papers.«arxiv-2408.15705».hsForcing_morawetz_pairing_eq`: exact nonlinear Morawetz spatial
  pairing identity on `[H_0^1(0, L)]^2`.
* `Papers.«arxiv-2408.15705».setIntegral_value_pow_three_le`,
  `Papers.«arxiv-2408.15705».three_mul_setIntegral_morawetz_mixed_le`: estimates `\eqref{eq:nlT.1}`
  and `\eqref{eq:nlT.2}`.
* `Papers.«arxiv-2408.15705».exponential_stabilization_lyapunov_of_params`,
  `Papers.«arxiv-2408.15705».exponential_stabilization_lyapunov_of_re_mu`,
  `Papers.«arxiv-2408.15705».exponential_stabilization_lyapunov`: Theorem `th:ExpDec` and
  Remark `re:mu`.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v1`):
  * Section 1.1 & Section 3.1, Theorem `th:ExpDec` (`main.tex:178–184`, `540–611`),
    `\label{eq:lambda}` (`main.tex:181`), `\label{eq:nlT.1}` (`main.tex:591–593`),
    `\label{eq:nlT.2}` (`main.tex:595–601`), Remark `re:mu` (`main.tex:614–624`).

## Formalization notes

* In `arXiv:2408.15705v1` (`main.tex:179`), the smallness bound is printed `3/16L^{\frac{3}{2}}`
  without parentheses around the denominator; the mathematical proof (`main.tex:591–608`) uses
  `3 / (16 * (L * Real.sqrt L))`, matching `lyapunovDecayRateBound`.
* In Remark `re:mu` (`main.tex:617`), dividing by `2 L α^2` assumes `α ≠ 0`, whereas
  `IsAdmissibleGain α β` allows `α = 0`. Both the `α ≠ 0` quotient regime
  (`exponential_stabilization_lyapunov_of_re_mu`) and the unconditional regime valid for all `α`
  (`exponential_stabilization_lyapunov`) are proved here.
-/

public section

noncomputable section

open Filter IntervalSobolev MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2408_15705

/-! ### 1. Explicit Decay Rate and Spatial Morawetz Nonlinear Estimates -/

section MorawetzNonlinearBounds

/-- Explicit Lyapunov exponential decay rate threshold (`\eqref{eq:lambda}`, `Theorem th:ExpDec`):
`min (π^2 μ₁ (3 - 16 L^(3/2) r) / (2 L^2 (1 + L μ₁))) (μ₂ / (h (1 + μ₂)))`. -/
@[expose] def lyapunovDecayRateBound (L h μ₁ μ₂ r : ℝ) : ℝ :=
  min (Real.pi ^ 2 * μ₁ * (3 - 16 * (L * Real.sqrt L) * r) / (2 * L ^ 2 * (1 + L * μ₁)))
    (μ₂ / (h * (1 + μ₂)))

/-- Definitional unfolding of `lyapunovDecayRateBound`. -/
theorem lyapunovDecayRateBound_def (L h μ₁ μ₂ r : ℝ) :
    lyapunovDecayRateBound L h μ₁ μ₂ r =
      min (Real.pi ^ 2 * μ₁ * (3 - 16 * (L * Real.sqrt L) * r) / (2 * L ^ 2 * (1 + L * μ₁)))
        (μ₂ / (h * (1 + μ₂))) := rfl

/-- Positivity of `lyapunovDecayRateBound L h μ₁ μ₂ r` when `0 < L`, `0 < h`, `0 < μ₁`, `0 < μ₂`,
and `r < 3 / (16 * (L * Real.sqrt L))`. -/
theorem lyapunovDecayRateBound_pos {L h μ₁ μ₂ r : ℝ} (hL : 0 < L) (hh : 0 < h)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : r < 3 / (16 * (L * Real.sqrt L))) :
    0 < lyapunovDecayRateBound L h μ₁ μ₂ r := by
  have h16L : 0 < 16 * (L * Real.sqrt L) := by positivity
  have hnum : 0 < 3 - 16 * (L * Real.sqrt L) * r := by
    linarith [(lt_div_iff₀' h16L).mp hr]
  rw [lyapunovDecayRateBound_def]
  exact lt_min (div_pos (mul_pos (mul_pos (sq_pos_of_pos Real.pi_pos) hμ₁) hnum) (by positivity))
    (div_pos hμ₂ (by positivity))

private lemma ae_abs_value_le_sqrt_mul_norm_grad {L : ℝ} (hL : 0 < L)
    {u : SpatialH1 L}
    (hu : u ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      |W1p.value u x| ≤ Real.sqrt L * ‖W1p.gradient u‖ := by
  have hinf := norm_intervalRepresentativeL_le_sqrt_mul_norm_gradient_Ioo_zero hL hu
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hL u] with x hx
  rw [hx, ← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans hinf

private lemma setIntegral_norm_value_le_sqrt_mul_norm {L : ℝ} (hL : 0 < L) (f : SpatialL2 L) :
    ∫ x in Ioo 0 L, ‖f x‖ ≤ Real.sqrt L * ‖f‖ := by
  have h := Lp.integral_norm_le_mul_norm f
  simpa only [Measure.restrict_apply_univ, Opens.coe_mk, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hL.le, ← Real.sqrt_eq_rpow] using h

private lemma setIntegral_norm_mul_norm_le {L : ℝ} (f g : SpatialL2 L) :
    ∫ x in Ioo 0 L, ‖f x‖ * ‖g x‖ ≤ ‖f‖ * ‖g‖ := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (Lp.memLp f).norm (Lp.memLp g).norm
  have hf : ∫ x in Ioo 0 L, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := Lp.integral_norm_sq_eq_norm_sq f
  have hg : ∫ x in Ioo 0 L, ‖g x‖ ^ 2 = ‖g‖ ^ 2 := Lp.integral_norm_sq_eq_norm_sq g
  have hsq : (∫ x in Ioo 0 L, ‖f x‖ * ‖g x‖) ^ 2 ≤ (‖f‖ * ‖g‖) ^ 2 := by
    rw [mul_pow, ← hf, ← hg]
    exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Exact spatial Morawetz nonlinear pairing identity on `[H_0^1(0, L)]^2` (`main.tex:555`):
`⟪hsForcing hL p, spatialH1PairValueCLM L p⟫_ℝ + μ₁ * (B_u(u, f₁) + B_v(v, f₂)) =`
`μ₁ * (∫₀ᴸ u³ dx + 3 ∫₀ᴸ (L - 2x) u v v_x dx)`. -/
theorem hsForcing_morawetz_pairing_eq {L : ℝ} [Fact (0 < L)] {p : SpatialH1Pair L}
    (hu : SpatialH1Pair.fst p ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2)
    (μ₁ : ℝ) :
    ⟪hsForcing (Fact.out : 0 < L) p, spatialH1PairValueCLM L p⟫_ℝ +
      μ₁ * (affineWeightBilinear L L (-1) (W1p.value (SpatialH1Pair.fst p))
          (SpatialPairL2.fst (hsForcing (Fact.out : 0 < L) p)) +
        affineWeightBilinear L 0 1 (W1p.value (SpatialH1Pair.snd p))
          (SpatialPairL2.snd (hsForcing (Fact.out : 0 < L) p))) =
      μ₁ * ((∫ x in Ioo 0 L, (W1p.value (SpatialH1Pair.fst p) x) ^ 3) +
        3 * ∫ x in Ioo 0 L, (L - 2 * x) * W1p.value (SpatialH1Pair.fst p) x *
          W1p.value (SpatialH1Pair.snd p) x * W1p.gradient (SpatialH1Pair.snd p) x) := by
  have hL : 0 < L := Fact.out
  let u := SpatialH1Pair.fst p
  let v := SpatialH1Pair.snd p
  have hinner0 : ⟪hsForcing hL p, spatialH1PairValueCLM L p⟫_ℝ = 0 :=
    inner_hsForcing_spatialH1PairValueCLM_eq_zero hu
  let C_u : ℝ := 3 * L * (sobolevLInftyConst L * ‖u‖)
  have hw_u_bd : ∀ᵐ x ∂volume.restrict (Ioo 0 L), ‖3 * (L - x) * W1p.value u x‖ ≤ C_u := by
    filter_upwards [ae_abs_value_le_sobolevLInftyConst hL u,
      ae_restrict_mem measurableSet_Ioo] with x hxu hxI
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (by linarith [hxI.2] : 0 ≤ L - x)]
    calc 3 * (L - x) * |W1p.value u x| ≤ 3 * L * |W1p.value u x| := by
          gcongr; linarith [hxI.1]
      _ ≤ 3 * L * (sobolevLInftyConst L * ‖u‖) := by gcongr
  have hw_u_meas : AEStronglyMeasurable (fun x ↦ 3 * (L - x) * W1p.value u x)
      (volume.restrict (Ioo 0 L)) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (W1p.value u))
  have hi_u3 : Integrable (fun x ↦ (3 * (L - x) * W1p.value u x) *
      W1p.value u x * W1p.gradient u x) (volume.restrict (Ioo 0 L)) :=
    integrable_weighted_mul _ C_u hw_u_meas hw_u_bd (W1p.value u) (W1p.gradient u)
  have hi_lmx : Integrable (fun x ↦ (3 * (L - x) * W1p.value u x) *
      W1p.value v x * W1p.gradient v x) (volume.restrict (Ioo 0 L)) :=
    integrable_weighted_mul _ C_u hw_u_meas hw_u_bd (W1p.value v) (W1p.gradient v)
  have hwx_bd : ∀ᵐ x ∂volume.restrict (Ioo 0 L), ‖-3 * x * W1p.value u x‖ ≤ C_u := by
    filter_upwards [ae_abs_value_le_sobolevLInftyConst hL u,
      ae_restrict_mem measurableSet_Ioo] with x hxu hxI
    rw [Real.norm_eq_abs, abs_mul, abs_mul, show |-3| = (3 : ℝ) by norm_num,
      abs_of_pos hxI.1]
    calc 3 * x * |W1p.value u x| ≤ 3 * L * |W1p.value u x| := by
          gcongr; exact hxI.2.le
      _ ≤ 3 * L * (sobolevLInftyConst L * ‖u‖) := by gcongr
  have hwx_meas : AEStronglyMeasurable (fun x ↦ -3 * x * W1p.value u x)
      (volume.restrict (Ioo 0 L)) :=
    ((continuous_const.mul continuous_id).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (W1p.value u))
  have hi_negx : Integrable (fun x ↦ (-3 * x * W1p.value u x) *
      W1p.value v x * W1p.gradient v x) (volume.restrict (Ioo 0 L)) :=
    integrable_weighted_mul _ C_u hwx_meas hwx_bd (W1p.value v) (W1p.gradient v)
  have hbu : affineWeightBilinear L L (-1) (W1p.value u) (SpatialPairL2.fst (hsForcing hL p)) =
      (∫ x in Ioo 0 L, (W1p.value u x) ^ 3) +
        3 * ∫ x in Ioo 0 L, (L - x) * W1p.value u x * W1p.value v x * W1p.gradient v x := by
    rw [affineWeightBilinear_apply]
    have hsplit : ∫ x in Ioo 0 L, (L + -1 * x) * W1p.value u x *
          SpatialPairL2.fst (hsForcing hL p) x =
        ∫ x in Ioo 0 L, ((3 * (L - x) * W1p.value u x) * W1p.value u x * W1p.gradient u x +
          (3 * (L - x) * W1p.value u x) * W1p.value v x * W1p.gradient v x) := by
      refine integral_congr_ae ?_
      filter_upwards [fst_hsForcing_ae hL p] with x hx
      dsimp only [u, v] at hx ⊢
      rw [hx]; ring
    rw [hsplit, integral_add hi_u3 hi_lmx]
    have h1 : ∫ x in Ioo 0 L, (3 * (L - x) * W1p.value u x) * W1p.value u x * W1p.gradient u x =
        3 * ∫ x in Ioo 0 L, (L - x) * (W1p.value u x) ^ 2 * W1p.gradient u x := by
      rw [← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have h2 : ∫ x in Ioo 0 L, (3 * (L - x) * W1p.value u x) * W1p.value v x * W1p.gradient v x =
        3 * ∫ x in Ioo 0 L, (L - x) * W1p.value u x * W1p.value v x * W1p.gradient v x := by
      rw [← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [h1, h2, three_mul_setIntegral_sub_mul_value_sq_mul_gradient hL hu]
  have hbv : affineWeightBilinear L 0 1 (W1p.value v) (SpatialPairL2.snd (hsForcing hL p)) =
      3 * ∫ x in Ioo 0 L, (-x) * W1p.value u x * W1p.value v x * W1p.gradient v x := by
    rw [affineWeightBilinear_apply]
    have hcongr : ∫ x in Ioo 0 L, (0 + 1 * x) * W1p.value v x *
          SpatialPairL2.snd (hsForcing hL p) x =
        3 * ∫ x in Ioo 0 L, (-x) * W1p.value u x * W1p.value v x * W1p.gradient v x := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [snd_hsForcing_ae hL p] with x hx
      dsimp only [u, v] at hx ⊢
      rw [hx]; ring
    exact hcongr
  have hi_l : Integrable (fun x ↦ (L - x) * W1p.value u x * W1p.value v x * W1p.gradient v x)
      (volume.restrict (Ioo 0 L)) := by
    have h3 : (1 / 3 : ℝ) • (fun x ↦ (3 * (L - x) * W1p.value u x) *
        W1p.value v x * W1p.gradient v x) =
        fun x ↦ (L - x) * W1p.value u x * W1p.value v x * W1p.gradient v x := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [← h3]; exact hi_lmx.smul (1 / 3 : ℝ)
  have hi_r : Integrable (fun x ↦ (-x) * W1p.value u x * W1p.value v x * W1p.gradient v x)
      (volume.restrict (Ioo 0 L)) := by
    have h3 : (1 / 3 : ℝ) • (fun x ↦ (-3 * x * W1p.value u x) *
        W1p.value v x * W1p.gradient v x) =
        fun x ↦ (-x) * W1p.value u x * W1p.value v x * W1p.gradient v x := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [← h3]; exact hi_negx.smul (1 / 3 : ℝ)
  have hcomb : (∫ x in Ioo 0 L, (L - x) * W1p.value u x * W1p.value v x * W1p.gradient v x) +
      (∫ x in Ioo 0 L, (-x) * W1p.value u x * W1p.value v x * W1p.gradient v x) =
      ∫ x in Ioo 0 L, (L - 2 * x) * W1p.value u x * W1p.value v x * W1p.gradient v x := by
    rw [← integral_add hi_l hi_r]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hinner0, zero_add, hbu, hbv]
  dsimp only [u, v] at hcomb ⊢
  rw [← hcomb]; ring

/-- Cubic $H_0^1(0, L)$ Morawetz bound (`\eqref{eq:nlT.1}`, `main.tex:591–593`):
`∫₀ᴸ u³ dx ≤ L^(3/2) * ‖u‖_{L²} * ‖u_x‖_{L²}^2` for all `u ∈ H_0^1(0, L)`. -/
theorem setIntegral_value_pow_three_le {L : ℝ} (hL : 0 < L) {u : SpatialH1 L}
    (hu : u ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    ∫ x in Ioo 0 L, (W1p.value u x) ^ 3 ≤
      (L * Real.sqrt L) * ‖W1p.value u‖ * ‖W1p.gradient u‖ ^ 2 := by
  have : Fact (0 < L) := ⟨hL⟩
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo 0 L, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    ⟨by simp⟩
  have hi3 : Integrable (fun x ↦ (W1p.value u x) ^ 3) (volume.restrict (Ioo 0 L)) := by
    have hcongr : (fun x ↦ W1p.value u x * W1p.value u x * W1p.value u x) =
        fun x ↦ (W1p.value u x) ^ 3 := funext fun x ↦ by ring
    rw [← hcongr]
    exact integrable_weighted_mul (W1p.value u) (sobolevLInftyConst L * ‖u‖)
      (Lp.aestronglyMeasurable _) (ae_abs_value_le_sobolevLInftyConst hL u)
      (W1p.value u) (W1p.value u)
  have hi_dom : Integrable (fun x ↦ (L * ‖W1p.gradient u‖ ^ 2) * ‖W1p.value u x‖)
      (volume.restrict (Ioo 0 L)) :=
    ((Lp.memLp (W1p.value u)).norm.integrable (by simp)).const_mul _
  have hmono : ∫ x in Ioo 0 L, (W1p.value u x) ^ 3 ≤
      ∫ x in Ioo 0 L, (L * ‖W1p.gradient u‖ ^ 2) * ‖W1p.value u x‖ := by
    refine integral_mono_ae hi3 hi_dom ?_
    filter_upwards [ae_abs_value_le_sqrt_mul_norm_grad hL hu] with x hx
    have hsq : |W1p.value u x| ^ 2 ≤ L * ‖W1p.gradient u‖ ^ 2 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rwa [mul_pow, Real.sq_sqrt hL.le] at hp
    calc (W1p.value u x) ^ 3 ≤ |(W1p.value u x) ^ 3| := le_abs_self _
      _ = |W1p.value u x| ^ 3 := abs_pow _ 3
      _ = |W1p.value u x| ^ 2 * ‖W1p.value u x‖ := by rw [Real.norm_eq_abs]; ring
      _ ≤ (L * ‖W1p.gradient u‖ ^ 2) * ‖W1p.value u x‖ :=
          mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
  have h1 := hmono.trans_eq (MeasureTheory.integral_const_mul _ _)
  have h2 := mul_le_mul_of_nonneg_left (setIntegral_norm_value_le_sqrt_mul_norm hL (W1p.value u))
    (by positivity : 0 ≤ L * ‖W1p.gradient u‖ ^ 2)
  linarith [h1.trans h2]

/-- Mixed Morawetz $H_0^1(0, L)$ bound (`\eqref{eq:nlT.2}`, `main.tex:595–601`):
`3 ∫₀ᴸ (L - 2x) u v v_x dx ≤ 3 L^(3/2) * ‖u‖_{L²} * ‖v_x‖_{L²}^2` for `u ∈ H¹`, `v ∈ H_0^1`. -/
theorem three_mul_setIntegral_morawetz_mixed_le {L : ℝ} (hL : 0 < L) {u v : SpatialH1 L}
    (hv : v ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    3 * ∫ x in Ioo 0 L, (L - 2 * x) * W1p.value u x * W1p.value v x * W1p.gradient v x ≤
      3 * (L * Real.sqrt L) * ‖W1p.value u‖ * ‖W1p.gradient v‖ ^ 2 := by
  have : Fact (0 < L) := ⟨hL⟩
  have hw_bd : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      ‖(L - 2 * x) * W1p.value v x‖ ≤ L * (Real.sqrt L * ‖W1p.gradient v‖) := by
    filter_upwards [ae_abs_value_le_sqrt_mul_norm_grad hL hv,
      ae_restrict_mem measurableSet_Ioo] with x hxv hxI
    rw [Real.norm_eq_abs, abs_mul]
    have hl2x : |L - 2 * x| ≤ L := abs_le.mpr ⟨by linarith [hxI.2], by linarith [hxI.1]⟩
    exact mul_le_mul hl2x hxv (abs_nonneg _) hL.le
  have hw_meas : AEStronglyMeasurable (fun x ↦ (L - 2 * x) * W1p.value v x)
      (volume.restrict (Ioo 0 L)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (W1p.value v))
  have hi : Integrable (fun x ↦ (L - 2 * x) * W1p.value u x * W1p.value v x * W1p.gradient v x)
      (volume.restrict (Ioo 0 L)) := by
    have hcongr : (fun x ↦ ((L - 2 * x) * W1p.value v x) * W1p.value u x * W1p.gradient v x) =
        fun x ↦ (L - 2 * x) * W1p.value u x * W1p.value v x * W1p.gradient v x :=
      funext fun x ↦ by ring
    rw [← hcongr]
    exact integrable_weighted_mul _ (L * (Real.sqrt L * ‖W1p.gradient v‖)) hw_meas hw_bd
      (W1p.value u) (W1p.gradient v)
  have hi_dom : Integrable (fun x ↦ (L * (Real.sqrt L * ‖W1p.gradient v‖)) *
      (‖W1p.value u x‖ * ‖W1p.gradient v x‖)) (volume.restrict (Ioo 0 L)) :=
    ((Lp.memLp (W1p.value u)).norm.integrable_mul (Lp.memLp (W1p.gradient v)).norm).const_mul _
  have hmono : ∫ x in Ioo 0 L, (L - 2 * x) * W1p.value u x * W1p.value v x * W1p.gradient v x ≤
      ∫ x in Ioo 0 L, (L * (Real.sqrt L * ‖W1p.gradient v‖)) *
        (‖W1p.value u x‖ * ‖W1p.gradient v x‖) := by
    refine integral_mono_ae hi hi_dom ?_
    filter_upwards [hw_bd] with x hx
    rw [Real.norm_eq_abs, abs_mul] at hx
    calc (L - 2 * x) * W1p.value u x * W1p.value v x * W1p.gradient v x
        ≤ |(L - 2 * x) * W1p.value u x * W1p.value v x * W1p.gradient v x| := le_abs_self _
      _ = (|L - 2 * x| * |W1p.value v x|) * (‖W1p.value u x‖ * ‖W1p.gradient v x‖) := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]; ring
      _ ≤ (L * (Real.sqrt L * ‖W1p.gradient v‖)) * (‖W1p.value u x‖ * ‖W1p.gradient v x‖) :=
          mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h1 := hmono.trans_eq (MeasureTheory.integral_const_mul _ _)
  have h2 := mul_le_mul_of_nonneg_left
    (setIntegral_norm_mul_norm_le (W1p.value u) (W1p.gradient v))
    (by positivity : 0 ≤ L * (Real.sqrt L * ‖W1p.gradient v‖))
  linarith [h1.trans h2]

end MorawetzNonlinearBounds

/-! ### 2. Constructive Lyapunov Exponential Decay (`Theorem th:ExpDec` & `Remark re:mu`) -/

section LyapunovExponentialDecay

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

private local instance instFactPosOneLS : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma integrableOn_exp_lp_norm_sq {E : Type*} [NormedAddCommGroup E]
    (lam T : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T)
    (g : Lp E 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun r ↦ Real.exp (lam * r) * ‖g r‖ ^ 2) (Ioo s t) volume := by
  let M : ℝ := Real.exp (|lam| * T)
  have hdom : IntegrableOn (fun r ↦ M * ‖g r‖ ^ 2) (Ioo s t) volume :=
    IntegrableOn.mono_set ((Lp.memLp g).norm.integrable_sq.const_mul M) (Ioo_subset_Ioo hs ht)
  have hexp_meas : AEStronglyMeasurable (fun r : ℝ ↦ Real.exp (lam * r))
      (volume.restrict (Ioo s t)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun r ↦ ‖g r‖ ^ 2) (volume.restrict (Ioo s t)) :=
    ((Lp.aestronglyMeasurable g).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo hs ht) le_rfl)).norm.pow 2
  refine hdom.mono' (hexp_meas.mul hgm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr0 := Ioo_subset_Ioo hs ht hr
  rw [norm_mul, Real.norm_eq_abs, norm_pow, norm_norm, Real.abs_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)) (sq_nonneg _)
  rw [abs_mul, abs_of_pos hr0.1]; exact mul_le_mul_of_nonneg_left hr0.2.le (abs_nonneg _)

omit [Fact (0 < L)] in
private lemma integrableOn_exp_state_norm_sq
    (lam T : ℝ) [Fact (0 < T)] {s t : ℝ} (_hs : 0 ≤ s) (_ht : t ≤ T)
    (U : C(Icc 0 T, HirotaSatsumaState L β h)) :
    IntegrableOn (fun r ↦ Real.exp (lam * r) *
      ‖HirotaSatsumaState.spatialPairCLM (U (Set.projIcc 0 T (Fact.out : 0 < T).le r))‖ ^ 2)
      (Ioo s t) volume := by
  have hT : 0 < T := Fact.out
  have hcont : Continuous fun r : ℝ ↦ Real.exp (lam * r) *
      ‖HirotaSatsumaState.spatialPairCLM (U (Set.projIcc 0 T hT.le r))‖ ^ 2 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((HirotaSatsumaState.spatialPairCLM.continuous.comp
        (U.continuous.comp continuous_projIcc)).norm.pow 2)
  exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma integrableOn_exp_forcing_pairing
    (lam μ₁ T : ℝ) [Fact (0 < T)] {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)))
    (U : C(Icc 0 T, HirotaSatsumaState L β h)) :
    IntegrableOn (fun r ↦ Real.exp (lam * r) *
      (⟪f r, HirotaSatsumaState.spatialPairCLM
          (U (Set.projIcc 0 T (Fact.out : 0 < T).le r))⟫_ℝ +
        μ₁ * (affineWeightBilinear L L (-1)
            (U (Set.projIcc 0 T (Fact.out : 0 < T).le r)).u (SpatialPairL2.fst (f r)) +
          affineWeightBilinear L 0 1
            (U (Set.projIcc 0 T (Fact.out : 0 < T).le r)).v (SpatialPairL2.snd (f r)))))
      (Ioo s t) volume := by
  have hT : 0 < T := Fact.out
  let Bu := affineWeightBilinear L L (-1)
  let Bv := affineWeightBilinear L 0 1
  let M : ℝ := Real.exp (|lam| * T)
  let C : ℝ := M * (1 + |μ₁| * (‖Bu‖ + ‖Bv‖)) * ‖U‖
  have hproj : Continuous fun r : ℝ ↦ U (Set.projIcc 0 T hT.le r) :=
    U.continuous.comp continuous_projIcc
  have hf_meas : AEStronglyMeasurable (⇑f) (volume.restrict (Ioo s t)) :=
    (Lp.aestronglyMeasurable f).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hs ht) le_rfl)
  have h1_meas : AEStronglyMeasurable (fun r ↦
      ⟪f r, HirotaSatsumaState.spatialPairCLM (U (Set.projIcc 0 T hT.le r))⟫_ℝ)
      (volume.restrict (Ioo s t)) :=
    hf_meas.inner (HirotaSatsumaState.spatialPairCLM.continuous.comp hproj).aestronglyMeasurable
  have h2_meas : AEStronglyMeasurable (fun r ↦
      Bu (U (Set.projIcc 0 T hT.le r)).u (SpatialPairL2.fst (f r)))
      (volume.restrict (Ioo s t)) :=
    (Bu.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      ((HirotaSatsumaState.uCLM.continuous.comp hproj).aestronglyMeasurable.prodMk
        ((SpatialPairL2.fstCLM L).continuous.comp_aestronglyMeasurable hf_meas))).congr
      (ae_of_all _ fun r ↦ by
        simp only [Function.comp_apply, HirotaSatsumaState.uCLM_apply, SpatialPairL2.fstCLM_apply])
  have h3_meas : AEStronglyMeasurable (fun r ↦
      Bv (U (Set.projIcc 0 T hT.le r)).v (SpatialPairL2.snd (f r)))
      (volume.restrict (Ioo s t)) :=
    (Bv.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      ((HirotaSatsumaState.vCLM.continuous.comp hproj).aestronglyMeasurable.prodMk
        ((SpatialPairL2.sndCLM L).continuous.comp_aestronglyMeasurable hf_meas))).congr
      (ae_of_all _ fun r ↦ by
        simp only [Function.comp_apply, HirotaSatsumaState.vCLM_apply, SpatialPairL2.sndCLM_apply])
  have hexp_meas : AEStronglyMeasurable (fun r : ℝ ↦ Real.exp (lam * r))
      (volume.restrict (Ioo s t)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hdom : IntegrableOn (fun r ↦ C * ‖f r‖) (Ioo s t) volume :=
    IntegrableOn.mono_set (((Lp.memLp f).integrable le_rfl).norm.const_mul C)
      (Ioo_subset_Ioo hs ht)
  refine hdom.mono' (hexp_meas.mul (h1_meas.add ((h2_meas.add h3_meas).const_mul μ₁))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr0 := Ioo_subset_Ioo hs ht hr
  let τ := Set.projIcc 0 T hT.le r
  have hexp : |Real.exp (lam * r)| ≤ M := by
    rw [Real.abs_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
      rw [abs_mul, abs_of_pos hr0.1]; exact mul_le_mul_of_nonneg_left hr0.2.le (abs_nonneg _))
  have hsp : ‖HirotaSatsumaState.spatialPairCLM (U τ)‖ ≤ ‖U‖ := by
    have hsq : ‖HirotaSatsumaState.spatialPairCLM (U τ)‖ ^ 2 ≤ ‖U τ‖ ^ 2 := by
      rw [HirotaSatsumaState.spatialPairCLM_apply, SpatialPairL2.norm_sq_mkPair,
        HirotaSatsumaState.norm_sq_eq]
      have hβ : 0 < β := Fact.out; have hh : 0 < h := Fact.out
      linarith [mul_nonneg (mul_nonneg hβ.le hh.le) (sq_nonneg ‖(U τ).z‖)]
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans (ContinuousMap.norm_coe_le_norm U τ)
  have hu_le : ‖(U τ).u‖ ≤ ‖U‖ := by
    have hsq : ‖(U τ).u‖ ^ 2 ≤ ‖U τ‖ ^ 2 := by
      rw [HirotaSatsumaState.norm_sq_eq]
      have hβ : 0 < β := Fact.out; have hh : 0 < h := Fact.out
      linarith [sq_nonneg ‖(U τ).v‖, mul_nonneg (mul_nonneg hβ.le hh.le) (sq_nonneg ‖(U τ).z‖)]
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans (ContinuousMap.norm_coe_le_norm U τ)
  have hv_le : ‖(U τ).v‖ ≤ ‖U‖ := by
    have hsq : ‖(U τ).v‖ ^ 2 ≤ ‖U τ‖ ^ 2 := by
      rw [HirotaSatsumaState.norm_sq_eq]
      have hβ : 0 < β := Fact.out; have hh : 0 < h := Fact.out
      linarith [sq_nonneg ‖(U τ).u‖, mul_nonneg (mul_nonneg hβ.le hh.le) (sq_nonneg ‖(U τ).z‖)]
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans (ContinuousMap.norm_coe_le_norm U τ)
  have hf1 : ‖SpatialPairL2.fst (f r)‖ ≤ ‖f r‖ := by
    have hsq : ‖SpatialPairL2.fst (f r)‖ ^ 2 ≤ ‖f r‖ ^ 2 := by
      rw [SpatialPairL2.norm_sq_eq]; linarith [sq_nonneg ‖SpatialPairL2.snd (f r)‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hf2 : ‖SpatialPairL2.snd (f r)‖ ≤ ‖f r‖ := by
    have hsq : ‖SpatialPairL2.snd (f r)‖ ^ 2 ≤ ‖f r‖ ^ 2 := by
      rw [SpatialPairL2.norm_sq_eq]; linarith [sq_nonneg ‖SpatialPairL2.fst (f r)‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hin : |⟪f r, HirotaSatsumaState.spatialPairCLM (U τ)⟫_ℝ| ≤ ‖U‖ * ‖f r‖ := by
    rw [mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hsp (norm_nonneg _))
  have hbu : |Bu (U τ).u (SpatialPairL2.fst (f r))| ≤ ‖Bu‖ * ‖U‖ * ‖f r‖ := by
    calc |Bu (U τ).u (SpatialPairL2.fst (f r))|
        = ‖Bu (U τ).u (SpatialPairL2.fst (f r))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Bu‖ * ‖(U τ).u‖ * ‖SpatialPairL2.fst (f r)‖ := Bu.le_opNorm₂ _ _
      _ ≤ ‖Bu‖ * ‖U‖ * ‖f r‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)) hf1
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hbv : |Bv (U τ).v (SpatialPairL2.snd (f r))| ≤ ‖Bv‖ * ‖U‖ * ‖f r‖ := by
    calc |Bv (U τ).v (SpatialPairL2.snd (f r))|
        = ‖Bv (U τ).v (SpatialPairL2.snd (f r))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Bv‖ * ‖(U τ).v‖ * ‖SpatialPairL2.snd (f r)‖ := Bv.le_opNorm₂ _ _
      _ ≤ ‖Bv‖ * ‖U‖ * ‖f r‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)) hf2
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [Real.norm_eq_abs, abs_mul]
  calc |Real.exp (lam * r)| *
          |⟪f r, HirotaSatsumaState.spatialPairCLM (U τ)⟫_ℝ +
            μ₁ * (Bu (U τ).u (SpatialPairL2.fst (f r)) + Bv (U τ).v (SpatialPairL2.snd (f r)))|
      ≤ M * (‖U‖ * ‖f r‖ + |μ₁| * (‖Bu‖ * ‖U‖ * ‖f r‖ + ‖Bv‖ * ‖U‖ * ‖f r‖)) := by
        refine mul_le_mul hexp ((abs_add_le _ _).trans ?_) (abs_nonneg _) (Real.exp_nonneg _)
        refine add_le_add hin ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hbu hbv))
          (abs_nonneg _)
    _ = C * ‖f r‖ := by dsimp only [C]; ring

private lemma exp_mul_lyapunovFunctional_local_antitone
    {lam μ₁ μ₂ r : ℝ} (hlam : 0 ≤ lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hPsi : ∀ x y : ℝ, quadForm2 (lyapunovMatrix L α β μ₁ μ₂) x y ≤ 0)
    (hr_pos : 0 < r) (_hr_lt : r < 3 / (16 * (L * Real.sqrt L)))
    (hlam_bd : lam ≤ lyapunovDecayRateBound L h μ₁ μ₂ r)
    {U₀ : HirotaSatsumaState L β h} (hU₀_r : ‖U₀‖ ≤ r)
    (hU₀_wp : ‖U₀‖ ≤ nonlinearSmallRadius L α β 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Real.exp (lam * t) * lyapunovFunctional L β h μ₁ μ₂
        (localNonlinearTraj L α β h hcond 1 hU₀_wp ⟨t, hs.trans hst, ht⟩) ≤
      Real.exp (lam * s) * lyapunovFunctional L β h μ₁ μ₂
        (localNonlinearTraj L α β h hcond 1 hU₀_wp ⟨s, hs, hst.trans ht⟩) := by
  let hL : 0 < L := Fact.out
  let hβ : 0 < β := Fact.out
  let hh : 0 < h := Fact.out
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let fstLp : Lp (SpatialPairL2 L) 2 μ →L[ℝ] Lp (SpatialL2 L) 2 μ :=
    (SpatialPairL2.fstCLM L).compLpL 2 μ
  let sndLp : Lp (SpatialPairL2 L) 2 μ →L[ℝ] Lp (SpatialL2 L) 2 μ :=
    (SpatialPairL2.sndCLM L).compLpL 2 μ
  let w := localNonlinearKato L α β h hcond 1 hU₀_wp
  let U := localNonlinearTraj L α β h hcond 1 hU₀_wp
  let f := katoHSForcing hL w
  have hen := exp_mul_lyapunovFunctional_inhomStateTraj_sub_le hcond 1 lam μ₁ μ₂
    hlam hμ₁.le hμ₂.le hPsi U₀ f hs hst ht
  have hU_eq : inhomStateTrajCLM L α β h hcond 1 (U₀, f) = U :=
    ContinuousMap.ext fun τ ↦
      (inhomStateTrajCLM_apply_eq_bochnerDuhamel L α β h hcond 1 U₀ f τ).trans
        (localNonlinearTraj_eq_bochnerDuhamel L α β h hcond 1 hU₀_wp τ).symm
  have hfix : inhomKatoCLM L α β h hcond 1 (U₀, f) = w :=
    KatoSpace.ext_traj <| ContinuousMap.ext fun τ ↦ by
      rw [inhomKatoCLM_traj_apply, hU_eq, localNonlinearKato_traj_apply]
  dsimp only at hen
  rw [hU_eq, hfix] at hen
  have hz_term : (β / 2 : ℝ) * (lam * h * (1 + μ₂) - μ₂) * (∫ τ in Ioo s t,
      Real.exp (lam * τ) * ‖(U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)).z‖ ^ 2) ≤ 0 := by
    have hlam_z : lam * h * (1 + μ₂) - μ₂ ≤ 0 := by
      have h1 := le_trans hlam_bd (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < h * (1 + μ₂))).mp h1
      linarith
    have hint_nn : 0 ≤ ∫ τ in Ioo s t, Real.exp (lam * τ) *
        ‖(U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)).z‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlam_z)
      hint_nn
  have hi_u := integrableOn_exp_lp_norm_sq lam 1 hs ht (fstLp w.spatialDeriv)
  have hi_v := integrableOn_exp_lp_norm_sq lam 1 hs ht (sndLp w.spatialDeriv)
  have hi_sp := integrableOn_exp_state_norm_sq L β h lam 1 hs ht U
  have hi_src := integrableOn_exp_forcing_pairing L β h lam μ₁ 1 hs ht f U
  have hae_sub : ∀ᵐ τ ∂volume.restrict (Ioo s t),
      (lam / 2 : ℝ) * (1 + L * μ₁) * (Real.exp (lam * τ) *
          ‖HirotaSatsumaState.spatialPairCLM
            (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ))‖ ^ 2) +
        Real.exp (lam * τ) * (⟪f τ, HirotaSatsumaState.spatialPairCLM
            (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ))⟫_ℝ +
          μ₁ * (affineWeightBilinear L L (-1)
              (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)).u
              (SpatialPairL2.fst (f τ)) +
            affineWeightBilinear L 0 1
              (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)).v
              (SpatialPairL2.snd (f τ)))) -
        (3 / 4 : ℝ) * μ₁ * (Real.exp (lam * τ) * ‖fstLp w.spatialDeriv τ‖ ^ 2) -
        (3 / 2 : ℝ) * μ₁ * (Real.exp (lam * τ) * ‖sndLp w.spatialDeriv τ‖ ^ 2) ≤ 0 := by
    have hae_1 : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) 1),
        (lam / 2 : ℝ) * (1 + L * μ₁) * (Real.exp (lam * τ) *
            ‖HirotaSatsumaState.spatialPairCLM
              (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ))‖ ^ 2) +
          Real.exp (lam * τ) * (⟪f τ, HirotaSatsumaState.spatialPairCLM
              (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ))⟫_ℝ +
            μ₁ * (affineWeightBilinear L L (-1)
                (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)).u
                (SpatialPairL2.fst (f τ)) +
              affineWeightBilinear L 0 1
                (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)).v
                (SpatialPairL2.snd (f τ)))) -
          (3 / 4 : ℝ) * μ₁ * (Real.exp (lam * τ) * ‖fstLp w.spatialDeriv τ‖ ^ 2) -
          (3 / 2 : ℝ) * μ₁ * (Real.exp (lam * τ) * ‖sndLp w.spatialDeriv τ‖ ^ 2) ≤ 0 := by
      filter_upwards [(KatoSpace.isZeroBoundary_iff w).mp
          (localNonlinearKato_isZeroBoundary L α β h hcond 1 hU₀_wp),
        katoHSForcing_apply_ae hL w, w.spatialValue_ae_eq_traj,
        (SpatialPairL2.fstCLM L).coeFn_compLpL w.spatialDeriv,
        (SpatialPairL2.sndCLM L).coeFn_compLpL w.spatialDeriv,
        w.spatialDeriv_apply_ae] with τ hzb hf hv hfst hsnd hsd
      let p := w.sobolev τ
      let u := SpatialH1Pair.fst p
      let v := SpatialH1Pair.snd p
      have hu0 : u ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := hzb.1
      have hv0 : v ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := hzb.2
      have htraj_pt : spatialH1PairValueCLM L p =
          HirotaSatsumaState.spatialPairCLM
            (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)) := by
        rw [hv, ← localNonlinearKato_traj_apply L α β h hcond 1 hU₀_wp]
      have hu_pt : (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)).u = W1p.value u := by
        have h := congrArg SpatialPairL2.fst htraj_pt
        rw [spatialH1PairValueCLM_apply, HirotaSatsumaState.spatialPairCLM_apply,
          SpatialPairL2.fst_mkPair, SpatialPairL2.fst_mkPair] at h
        exact h.symm
      have hv_pt : (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)).v = W1p.value v := by
        have h := congrArg SpatialPairL2.snd htraj_pt
        rw [spatialH1PairValueCLM_apply, HirotaSatsumaState.spatialPairCLM_apply,
          SpatialPairL2.snd_mkPair, SpatialPairL2.snd_mkPair] at h
        exact h.symm
      have hgu_pt : fstLp w.spatialDeriv τ = W1p.gradient u := by
        dsimp only [fstLp]
        rw [hfst, hsd, spatialH1PairGradCLM_apply, SpatialPairL2.fstCLM_apply,
          SpatialPairL2.fst_mkPair]
      have hgv_pt : sndLp w.spatialDeriv τ = W1p.gradient v := by
        dsimp only [sndLp]
        rw [hsnd, hsd, spatialH1PairGradCLM_apply, SpatialPairL2.sndCLM_apply,
          SpatialPairL2.snd_mkPair]
      have hsp_sq : ‖HirotaSatsumaState.spatialPairCLM
            (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ))‖ ^ 2 =
          ‖W1p.value u‖ ^ 2 + ‖W1p.value v‖ ^ 2 := by
        rw [HirotaSatsumaState.spatialPairCLM_apply, SpatialPairL2.norm_sq_mkPair, hu_pt, hv_pt]
      have hmor := hsForcing_morawetz_pairing_eq (L := L) hu0 μ₁
      have hu_norm_le : ‖W1p.value u‖ ≤ r := by
        rw [← hu_pt]
        have hsq : ‖(U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)).u‖ ^ 2 ≤
            ‖U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)‖ ^ 2 := by
          rw [HirotaSatsumaState.norm_sq_eq]
          linarith [sq_nonneg ‖(U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)).v‖,
            mul_nonneg (mul_nonneg hβ.le hh.le)
              (sq_nonneg ‖(U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)).z‖)]
        exact ((le_of_sq_le_sq hsq (norm_nonneg _)).trans
          (norm_localNonlinearTraj_le hcond hU₀_wp _)).trans hU₀_r
      have hp_u := norm_value_sq_le_div_pi_sq_mul_norm_gradient_sq_Ioo_zero hL hu0
      have hp_v := norm_value_sq_le_div_pi_sq_mul_norm_gradient_sq_Ioo_zero hL hv0
      have hcub : ∫ x in Ioo 0 L, (W1p.value u x) ^ 3 ≤
          (L * Real.sqrt L) * r * ‖W1p.gradient u‖ ^ 2 :=
        (setIntegral_value_pow_three_le hL hu0).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu_norm_le (by positivity)) (sq_nonneg _))
      have hmix : 3 * ∫ x in Ioo 0 L, (L - 2 * x) * W1p.value u x * W1p.value v x *
            W1p.gradient v x ≤ 3 * (L * Real.sqrt L) * r * ‖W1p.gradient v‖ ^ 2 :=
        (three_mul_setIntegral_morawetz_mixed_le hL hv0).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu_norm_le (by positivity)) (sq_nonneg _))
      have hlam_u : (lam / 2 : ℝ) * (1 + L * μ₁) * (L / Real.pi) ^ 2 +
          4 * μ₁ * (L * Real.sqrt L) * r - (3 / 4 : ℝ) * μ₁ ≤ 0 := by
        have h1 := le_trans hlam_bd (min_le_left _ _)
        have hden : 0 < 2 * L ^ 2 * (1 + L * μ₁) := by positivity
        have h2 := (le_div_iff₀ hden).mp h1
        have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hL0 : L ≠ 0 := hL.ne'
        have hmul : (lam / 2 : ℝ) * (1 + L * μ₁) * (L / Real.pi) ^ 2 ≤
            μ₁ * (3 - 16 * (L * Real.sqrt L) * r) / 4 := by
          have hpi4 : 0 < 4 * Real.pi ^ 2 := by positivity
          refine le_of_mul_le_mul_right ?_ hpi4
          calc (lam / 2 : ℝ) * (1 + L * μ₁) * (L / Real.pi) ^ 2 * (4 * Real.pi ^ 2)
              = lam * (2 * L ^ 2 * (1 + L * μ₁)) := by field_simp [hpi0, hL0]; ring
            _ ≤ Real.pi ^ 2 * μ₁ * (3 - 16 * (L * Real.sqrt L) * r) := h2
            _ = (μ₁ * (3 - 16 * (L * Real.sqrt L) * r) / 4) * (4 * Real.pi ^ 2) := by ring
        linarith only [hmul]
      have hnn1 : 0 ≤ (lam / 2 : ℝ) * (1 + L * μ₁) := by positivity
      have hnn2 : 0 ≤ μ₁ * (L * Real.sqrt L) * r := by positivity
      have h_core : (lam / 2 : ℝ) * (1 + L * μ₁) * (‖W1p.value u‖ ^ 2 + ‖W1p.value v‖ ^ 2) +
          (⟪hsForcing hL p, spatialH1PairValueCLM L p⟫_ℝ +
            μ₁ * (affineWeightBilinear L L (-1) (W1p.value u) (SpatialPairL2.fst (hsForcing hL p)) +
              affineWeightBilinear L 0 1 (W1p.value v) (SpatialPairL2.snd (hsForcing hL p)))) -
          (3 / 4 : ℝ) * μ₁ * ‖W1p.gradient u‖ ^ 2 -
          (3 / 2 : ℝ) * μ₁ * ‖W1p.gradient v‖ ^ 2 ≤ 0 := by
        rw [hmor]
        have hsp_le : (lam / 2 : ℝ) * (1 + L * μ₁) * (‖W1p.value u‖ ^ 2 + ‖W1p.value v‖ ^ 2) ≤
            (lam / 2 : ℝ) * (1 + L * μ₁) * ((L / Real.pi) ^ 2 *
              (‖W1p.gradient u‖ ^ 2 + ‖W1p.gradient v‖ ^ 2)) := by
          gcongr; linarith only [hp_u, hp_v]
        have hnl_le : μ₁ * ((∫ x in Ioo 0 L, (W1p.value u x) ^ 3) +
              3 * ∫ x in Ioo 0 L, (L - 2 * x) * W1p.value u x * W1p.value v x *
                W1p.gradient v x) ≤
            μ₁ * ((L * Real.sqrt L) * r * ‖W1p.gradient u‖ ^ 2 +
              3 * (L * Real.sqrt L) * r * ‖W1p.gradient v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hcub hmix) hμ₁.le
        have hcoeff_u : ((lam / 2 : ℝ) * (1 + L * μ₁) * (L / Real.pi) ^ 2 +
            μ₁ * (L * Real.sqrt L) * r - (3 / 4 : ℝ) * μ₁) * ‖W1p.gradient u‖ ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith only [hlam_u, hnn2]) (sq_nonneg _)
        have hcoeff_v : ((lam / 2 : ℝ) * (1 + L * μ₁) * (L / Real.pi) ^ 2 +
            3 * μ₁ * (L * Real.sqrt L) * r - (3 / 2 : ℝ) * μ₁) * ‖W1p.gradient v‖ ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith only [hlam_u, hnn2, hμ₁]) (sq_nonneg _)
        have hid : (lam / 2 : ℝ) * (1 + L * μ₁) * ((L / Real.pi) ^ 2 *
              (‖W1p.gradient u‖ ^ 2 + ‖W1p.gradient v‖ ^ 2)) +
            μ₁ * ((L * Real.sqrt L) * r * ‖W1p.gradient u‖ ^ 2 +
              3 * (L * Real.sqrt L) * r * ‖W1p.gradient v‖ ^ 2) -
            (3 / 4 : ℝ) * μ₁ * ‖W1p.gradient u‖ ^ 2 -
            (3 / 2 : ℝ) * μ₁ * ‖W1p.gradient v‖ ^ 2 =
          ((lam / 2 : ℝ) * (1 + L * μ₁) * (L / Real.pi) ^ 2 +
              μ₁ * (L * Real.sqrt L) * r - (3 / 4 : ℝ) * μ₁) * ‖W1p.gradient u‖ ^ 2 +
            ((lam / 2 : ℝ) * (1 + L * μ₁) * (L / Real.pi) ^ 2 +
              3 * μ₁ * (L * Real.sqrt L) * r - (3 / 2 : ℝ) * μ₁) * ‖W1p.gradient v‖ ^ 2 := by
          ring
        linarith only [hsp_le, hnl_le, hcoeff_u, hcoeff_v, hid]
      rw [hf, hsp_sq, ← htraj_pt, hu_pt, hv_pt, hgu_pt, hgv_pt]
      rw [show (lam / 2 : ℝ) * (1 + L * μ₁) *
            (Real.exp (lam * τ) * (‖W1p.value u‖ ^ 2 + ‖W1p.value v‖ ^ 2)) +
          Real.exp (lam * τ) *
            (⟪hsForcing hL p, spatialH1PairValueCLM L p⟫_ℝ +
              μ₁ * (affineWeightBilinear L L (-1) (W1p.value u)
                  (SpatialPairL2.fst (hsForcing hL p)) +
                affineWeightBilinear L 0 1 (W1p.value v)
                  (SpatialPairL2.snd (hsForcing hL p)))) -
          (3 / 4 : ℝ) * μ₁ * (Real.exp (lam * τ) * ‖W1p.gradient u‖ ^ 2) -
          (3 / 2 : ℝ) * μ₁ * (Real.exp (lam * τ) * ‖W1p.gradient v‖ ^ 2) =
        Real.exp (lam * τ) * ((lam / 2 : ℝ) * (1 + L * μ₁) *
            (‖W1p.value u‖ ^ 2 + ‖W1p.value v‖ ^ 2) +
          (⟪hsForcing hL p, spatialH1PairValueCLM L p⟫_ℝ +
            μ₁ * (affineWeightBilinear L L (-1) (W1p.value u)
                (SpatialPairL2.fst (hsForcing hL p)) +
              affineWeightBilinear L 0 1 (W1p.value v)
                (SpatialPairL2.snd (hsForcing hL p)))) -
          (3 / 4 : ℝ) * μ₁ * ‖W1p.gradient u‖ ^ 2 -
          (3 / 2 : ℝ) * μ₁ * ‖W1p.gradient v‖ ^ 2) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) h_core
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht) hae_1
  have hint_nonpos :
      (lam / 2 : ℝ) * (1 + L * μ₁) * (∫ τ in Ioo s t, Real.exp (lam * τ) *
          ‖HirotaSatsumaState.spatialPairCLM
            (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ))‖ ^ 2) +
        (∫ τ in Ioo s t, Real.exp (lam * τ) *
          (⟪f τ, HirotaSatsumaState.spatialPairCLM
              (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ))⟫_ℝ +
            μ₁ * (affineWeightBilinear L L (-1)
                (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)).u
                (SpatialPairL2.fst (f τ)) +
              affineWeightBilinear L 0 1
                (U (Set.projIcc 0 1 (Fact.out : 0 < (1 : ℝ)).le τ)).v
                (SpatialPairL2.snd (f τ))))) -
        (3 / 4 : ℝ) * μ₁ * (∫ τ in Ioo s t, Real.exp (lam * τ) * ‖fstLp w.spatialDeriv τ‖ ^ 2) -
        (3 / 2 : ℝ) * μ₁ * (∫ τ in Ioo s t, Real.exp (lam * τ) *
          ‖sndLp w.spatialDeriv τ‖ ^ 2) ≤ 0 := by
    have h1 := integral_add (hi_sp.const_mul ((lam / 2 : ℝ) * (1 + L * μ₁))) hi_src
    have h2 := integral_sub ((hi_sp.const_mul ((lam / 2 : ℝ) * (1 + L * μ₁))).add hi_src)
      (hi_u.const_mul ((3 / 4 : ℝ) * μ₁))
    have h3 := integral_sub
      (((hi_sp.const_mul ((lam / 2 : ℝ) * (1 + L * μ₁))).add hi_src).sub
        (hi_u.const_mul ((3 / 4 : ℝ) * μ₁)))
      (hi_v.const_mul ((3 / 2 : ℝ) * μ₁))
    simp only [Pi.add_apply, Pi.sub_apply, MeasureTheory.integral_const_mul] at h1 h2 h3
    rw [← h1, ← h2, ← h3]
    exact integral_nonpos_of_ae hae_sub
  linarith

/-- Explicit Lyapunov exponential decay along `globalNonlinearState L α β h hcond 1` whenever
`μ₁, μ₂ > 0` make `lyapunovMatrix L α β μ₁ μ₂` negative semi-definite, `0 < r < 3 / (16 L^(3/2))`
satisfies `r ≤ nonlinearSmallRadius L α β 1`, `‖U₀‖ ≤ r`, and `0 ≤ lam ≤ lyapunovDecayRateBound`:
`E(U(t)) ≤ (1 + max (μ₁ * L) μ₂) * E(U₀) * exp (-lam * t)` for all `t ≥ 0` (`Theorem th:ExpDec`).
-/
theorem exponential_stabilization_lyapunov_of_params
    {μ₁ μ₂ r lam : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hPsi : ∀ x y : ℝ, quadForm2 (lyapunovMatrix L α β μ₁ μ₂) x y ≤ 0)
    (hr_pos : 0 < r) (hr_lt : r < 3 / (16 * (L * Real.sqrt L)))
    (hr_wp : r ≤ nonlinearSmallRadius L α β 1)
    (hlam : 0 ≤ lam) (hlam_bd : lam ≤ lyapunovDecayRateBound L h μ₁ μ₂ r)
    {U₀ : HirotaSatsumaState L β h} (hU₀ : ‖U₀‖ ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    let U := globalNonlinearState L α β h hcond 1 (hU₀.trans hr_wp)
    HirotaSatsumaState.totalEnergy (U t) ≤
      (1 + max (μ₁ * L) μ₂) * HirotaSatsumaState.totalEnergy U₀ * Real.exp (-lam * t) := by
  let hβ : 0 < β := Fact.out
  let hh : 0 < h := Fact.out
  let hU₀_wp : ‖U₀‖ ≤ nonlinearSmallRadius L α β 1 := hU₀.trans hr_wp
  let U := globalNonlinearState L α β h hcond 1 hU₀_wp
  have hblock_V : ∀ m : ℕ, ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1 →
      lyapunovFunctional L β h μ₁ μ₂ (U ((m : ℝ) + τ)) ≤
        Real.exp (-lam * τ) * lyapunovFunctional L β h μ₁ μ₂ (U (m : ℝ)) := by
    intro m τ hτ0 hτ1
    have hbl := globalNonlinearState_block_eq L α β h hcond 1 hU₀_wp m hτ0 hτ1
    obtain ⟨hm_bd, hbl_eq⟩ := hbl
    have hm_r : ‖U ((m : ℝ) * 1)‖ ≤ r :=
      (norm_globalNonlinearState_le L α β h hcond 1 hU₀_wp (by positivity)).trans hU₀
    have hdec := exp_mul_lyapunovFunctional_local_antitone L α β h hcond hlam hμ₁ hμ₂ hPsi
      hr_pos hr_lt hlam_bd hm_r hm_bd le_rfl hτ0 hτ1
    rw [localNonlinearTraj_zero, mul_zero, Real.exp_zero, one_mul] at hdec
    have hexp_pos : 0 < Real.exp (lam * τ) := Real.exp_pos _
    have hinv : (Real.exp (lam * τ))⁻¹ * (Real.exp (lam * τ) *
        lyapunovFunctional L β h μ₁ μ₂
          (localNonlinearTraj L α β h hcond 1 hm_bd ⟨τ, hτ0, hτ1⟩)) ≤
        (Real.exp (lam * τ))⁻¹ * lyapunovFunctional L β h μ₁ μ₂ (U ((m : ℝ) * 1)) :=
      mul_le_mul_of_nonneg_left hdec (inv_nonneg.2 hexp_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul, ← Real.exp_neg, ← hbl_eq] at hinv
    simpa only [mul_one, neg_mul] using hinv
  have hgrid : ∀ m : ℕ,
      lyapunovFunctional L β h μ₁ μ₂ (U (m : ℝ)) ≤
        Real.exp (-lam * (m : ℝ)) * lyapunovFunctional L β h μ₁ μ₂ U₀ := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul, U, globalNonlinearState_zero]
      exact le_rfl
    | succ m ih =>
      have h1 := hblock_V m zero_le_one le_rfl
      have hV_nn : 0 ≤ Real.exp (-lam * 1) := (Real.exp_pos _).le
      have h2 := h1.trans (mul_le_mul_of_nonneg_left ih hV_nn)
      rw [← mul_assoc, ← Real.exp_add] at h2
      simpa only [Nat.cast_add, Nat.cast_one, mul_one, mul_add, add_comm] using h2
  let m : ℕ := Nat.floor t
  let τ : ℝ := t - (m : ℝ)
  have hm_le : (m : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  have hτ0 : 0 ≤ τ := sub_nonneg.2 hm_le
  have hτ1 : τ ≤ 1 := by dsimp only [τ]; linarith
  have hV_step := hblock_V m hτ0 hτ1
  rw [show (m : ℝ) + τ = t by dsimp only [τ]; ring] at hV_step
  have hV_t : lyapunovFunctional L β h μ₁ μ₂ (U t) ≤
      Real.exp (-lam * t) * lyapunovFunctional L β h μ₁ μ₂ U₀ := by
    have h2 := hV_step.trans (mul_le_mul_of_nonneg_left (hgrid m) (Real.exp_pos _).le)
    rw [← mul_assoc, ← Real.exp_add] at h2
    refine h2.trans_eq ?_
    congr 2; dsimp only [τ]; ring
  have hlow := totalEnergy_le_lyapunovFunctional (L := L) hβ.le hh.le hμ₁.le hμ₂.le (U t)
  have hup := lyapunovFunctional_le_mul_totalEnergy (L := L) hβ.le hh.le hμ₁.le hμ₂.le U₀
  have hlast := hlow.trans (hV_t.trans (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le))
  linarith [hlast, show Real.exp (-lam * t) * ((1 + max (μ₁ * L) μ₂) *
      HirotaSatsumaState.totalEnergy U₀) =
    (1 + max (μ₁ * L) μ₂) * HirotaSatsumaState.totalEnergy U₀ * Real.exp (-lam * t) by ring]

/-- Quotient-form Lyapunov stabilization corresponding to `Remark re:mu` (`main.tex:614–624`) when
`α ≠ 0`: any `μ₁` below the two-term minimum and `μ₂ ∈ (0, lyapunovMu2Bound L α β μ₁)` produce
exponential decay at rate `lyapunovDecayRateBound L h μ₁ μ₂ r`. -/
theorem exponential_stabilization_lyapunov_of_re_mu
    (hα : α ≠ 0) {μ₁ μ₂ r lam : ℝ} (hμ₁ : 0 < μ₁)
    (hμ₁_lt : μ₁ < min ((1 - 2 * β - 2 * α ^ 2) / (2 * L * α ^ 2))
      ((1 - 2 * α ^ 2 - 3 * β) / (L * (2 * α ^ 2 + β))))
    (hμ₂ : 0 < μ₂) (hμ₂_lt : μ₂ < lyapunovMu2Bound L α β μ₁)
    (hr_pos : 0 < r) (hr_lt : r < 3 / (16 * (L * Real.sqrt L)))
    (hr_wp : r ≤ nonlinearSmallRadius L α β 1)
    (hlam : 0 ≤ lam) (hlam_bd : lam ≤ lyapunovDecayRateBound L h μ₁ μ₂ r)
    {U₀ : HirotaSatsumaState L β h} (hU₀ : ‖U₀‖ ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    let U := globalNonlinearState L α β h hcond 1 (hU₀.trans hr_wp)
    HirotaSatsumaState.totalEnergy (U t) ≤
      (1 + max (μ₁ * L) μ₂) * HirotaSatsumaState.totalEnergy U₀ * Real.exp (-lam * t) := by
  have hPsi := (exists_mu2_lyapunovMatrix_negDef_of_ne_zero (Fact.out : 0 < L)
    (Fact.out : 0 < β) hα hμ₁ hμ₁_lt).2 μ₂ hμ₂ hμ₂_lt |>.2.2
  exact exponential_stabilization_lyapunov_of_params L α β h hcond hμ₁ hμ₂ hPsi hr_pos hr_lt
    hr_wp hlam hlam_bd hU₀ ht

include hcond in
/-- **Theorem `th:ExpDec` (`arXiv:2408.15705v1`, Section 1.1 & Section 3.1, `main.tex:178–184`,
`540–611`)**: for any `L > 0`, `h > 0`, and admissible gains `(α, β)` satisfying `IsAdmissibleGain`,
there exists a radius `0 < r < 3 / (16 * L^(3/2))` and parameter thresholds `μ₁₀ > 0`, `μ₂₀ > 0`
such that every small-data global mild solution `U` (reproducing the local nonlinear Kato
fixed-point solution on every unit block `[m, m + 1]`) with `‖U₀‖ ≤ r` satisfies
`E(U(t)) ≤ (1 + max (μ₁ * L) μ₂) * E(U₀) * exp (-lam * t)` for all `t ≥ 0` and all
`0 ≤ lam ≤ lyapunovDecayRateBound L h μ₁ μ₂ r`. -/
theorem exponential_stabilization_lyapunov :
    ∃ r > 0, r < 3 / (16 * (L * Real.sqrt L)) ∧
      ∃ μ₁₀ > 0,
        ∀ U₀ : HirotaSatsumaState L β h, ‖U₀‖ ≤ r →
          ∃ U : ℝ → HirotaSatsumaState L β h,
            U 0 = U₀ ∧ ContinuousOn U (Ici 0) ∧
            (∀ t ≥ 0, ‖U t‖ ≤ ‖U₀‖) ∧
            (∀ s t, 0 ≤ s → s ≤ t →
              HirotaSatsumaState.totalEnergy (U t) ≤ HirotaSatsumaState.totalEnergy (U s)) ∧
            (∀ [Fact (0 < (1 : ℝ))],
              ∀ m : ℕ, ∃ hm : ‖U ((m : ℝ) * 1)‖ ≤ nonlinearSmallRadius L α β 1,
                ∀ τ : ℝ, ∀ hτ0 : 0 ≤ τ, ∀ hτ1 : τ ≤ 1,
                  U ((m : ℝ) * 1 + τ) = localNonlinearTraj L α β h hcond 1 hm ⟨τ, hτ0, hτ1⟩) ∧
            ∀ μ₁, 0 < μ₁ → μ₁ < μ₁₀ →
              ∃ μ₂₀ > 0, ∀ μ₂, 0 < μ₂ → μ₂ < μ₂₀ →
                ∀ lam, 0 ≤ lam → lam ≤ lyapunovDecayRateBound L h μ₁ μ₂ r →
                  ∀ t ≥ 0, HirotaSatsumaState.totalEnergy (U t) ≤
                    (1 + max (μ₁ * L) μ₂) * HirotaSatsumaState.totalEnergy U₀ *
                      Real.exp (-lam * t) := by
  let hL : 0 < L := Fact.out
  let hβ : 0 < β := Fact.out
  let r₀ : ℝ := min (nonlinearSmallRadius L α β 1) (3 / (32 * (L * Real.sqrt L)))
  have hr₀_pos : 0 < r₀ :=
    lt_min (nonlinearSmallRadius_pos hcond) (div_pos (by norm_num) (by positivity))
  have hr₀_lt : r₀ < 3 / (16 * (L * Real.sqrt L)) := by
    have h1 : r₀ ≤ 3 / (32 * (L * Real.sqrt L)) := min_le_right _ _
    have h2 : 3 / (32 * (L * Real.sqrt L)) < 3 / (16 * (L * Real.sqrt L)) := by
      have h16 : 0 < 16 * (L * Real.sqrt L) := by positivity
      exact div_lt_div_of_pos_left (by norm_num) h16 (by linarith)
    exact lt_of_le_of_lt h1 h2
  have hr₀_wp : r₀ ≤ nonlinearSmallRadius L α β 1 := min_le_left _ _
  let μ₁₀ : ℝ := (1 - 2 * α ^ 2 - 3 * β) / (L * (2 * α ^ 2 + β + 1))
  have hden_pos : 0 < L * (2 * α ^ 2 + β + 1) := by positivity
  have hμ₁₀_pos : 0 < μ₁₀ :=
    div_pos hcond.one_sub_two_alpha_sq_sub_three_beta_pos hden_pos
  refine ⟨r₀, hr₀_pos, hr₀_lt, μ₁₀, hμ₁₀_pos, fun U₀ hU₀ ↦ ?_⟩
  let hU₀_wp : ‖U₀‖ ≤ nonlinearSmallRadius L α β 1 := hU₀.trans hr₀_wp
  refine ⟨globalNonlinearState L α β h hcond 1 hU₀_wp,
    globalNonlinearState_zero L α β h hcond 1 hU₀_wp,
    continuousOn_globalNonlinearState L α β h hcond 1 hU₀_wp,
    fun t ht ↦ norm_globalNonlinearState_le L α β h hcond 1 hU₀_wp ht,
    fun s t hs hst ↦ totalEnergy_globalNonlinearState_antitone L α β h hcond 1 hU₀_wp hs hst,
    fun {_} m ↦ by
      obtain ⟨hm, _⟩ := globalNonlinearState_block_eq L α β h hcond 1 hU₀_wp m le_rfl zero_le_one
      refine ⟨hm, fun τ hτ0 hτ1 ↦ (globalNonlinearState_block_eq L α β h hcond 1 hU₀_wp m hτ0
        hτ1).2.trans ?_⟩
      rfl,
    fun μ₁ hμ₁ hμ₁_lt ↦ ?_⟩
  have hmul_lt : μ₁ * (L * (2 * α ^ 2 + β + 1)) < 1 - 2 * α ^ 2 - 3 * β :=
    (lt_div_iff₀ hden_pos).mp hμ₁_lt
  have hLμ : 0 ≤ L * μ₁ := mul_nonneg hL.le hμ₁.le
  have hLβμ : 0 ≤ L * β * μ₁ := mul_nonneg (mul_nonneg hL.le hβ.le) hμ₁.le
  have ha : 2 * L * α ^ 2 * μ₁ < 1 - 2 * β - 2 * α ^ 2 := by
    linarith [hmul_lt, hLμ, hLβμ, hβ]
  have hb : L * (2 * α ^ 2 + β) * μ₁ < 1 - 2 * α ^ 2 - 3 * β := by
    linarith [hmul_lt, hLμ]
  obtain ⟨hμ₂₀_pos, hneg⟩ := exists_mu2_lyapunovMatrix_negDef_of_mul_lt hL hβ hμ₁ ha hb
  exact ⟨lyapunovMu2Bound L α β μ₁, hμ₂₀_pos, fun μ₂ hμ₂ hμ₂_lt lam hlam hlam_bd t ht ↦
    exponential_stabilization_lyapunov_of_params L α β h hcond hμ₁ hμ₂
      (hneg μ₂ hμ₂ hμ₂_lt).2.2 hr₀_pos hr₀_lt hr₀_wp hlam hlam_bd hU₀ ht⟩

end LyapunovExponentialDecay

end Papers.arxiv_2408_15705

end
