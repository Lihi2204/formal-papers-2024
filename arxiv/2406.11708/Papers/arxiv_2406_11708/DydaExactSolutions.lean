module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Kenji Kawaguchi, Zhongqiang
   Zhang, George Em Karniadakis, "Tackling the Curse of Dimensionality in Fractional and
   Tempered Fractional PDEs with Physics-Informed Neural Networks", arXiv:2406.11708,
   https://arxiv.org/abs/2406.11708, DOI: https://doi.org/10.1016/j.cma.2024.117448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11708.PdeAndBenchmarks

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Dyda (2012) Unit-Ball Analytical Solutions and Exact Origin Evaluations

This module formalizes the Dyda (2012) unit-ball basis functions, the anisotropic exact fractional
Poisson solution (Eq. (26)), linearity of the fractional Laplacian, and exact origin evaluations
for all four rows of Table 1 and Eq. (26) from Zheyuan Hu, Kenji Kawaguchi,
Zhongqiang Zhang, and George Em Karniadakis, *Tackling the Curse of Dimensionality in Fractional
and Tempered Fractional PDEs with Physics-Informed Neural Networks* (`arXiv:2406.11708v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_11708.dydaRadial₀`, `Papers.arxiv_2406_11708.dydaRadial₀_def`,
  `Papers.arxiv_2406_11708.dydaRadial₁`, `Papers.arxiv_2406_11708.dydaLinear₀`,
  `Papers.arxiv_2406_11708.dydaLinear₁`, `Papers.arxiv_2406_11708.dydaAnisotropicExact`:
  Dyda (2012) unit-ball basis functions (Table 1, rows 1–4) and anisotropic exact solution
  (Eq. (26), line 423).
* `Papers.arxiv_2406_11708.fracLaplacian_dydaRadial₀_zero`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaRadial₀_zero_pos`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaRadial₀_zero_ne_neg`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaRadial₁_zero`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaRadial₁_zero_ne_neg`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaLinear₀_zero`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaLinear₁_zero`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaAnisotropicExact_zero`:
  exact origin evaluations of Table 1 (`\label{tab:dyda}`, rows 1–4) and Eq. (26), together with
  verification of the Table 1 sign discrepancy against Eq. (11).

## Source correspondence

`0_main_tfPINN.tex` (`arXiv:2406.11708v1`):
* Section 5.1, Eq. (26) and Table 1 `\label{tab:dyda}` (lines 421–437): `dydaRadial₀`,
  `dydaRadial₁`, `dydaLinear₀`, `dydaLinear₁`, `dydaAnisotropicExact`,
  `fracLaplacian_dydaRadial₀_zero`, `fracLaplacian_dydaRadial₁_zero`,
  `fracLaplacian_dydaLinear₀_zero`, `fracLaplacian_dydaLinear₁_zero`, and
  `fracLaplacian_dydaAnisotropicExact_zero`.

## Formalization Notes

* Table 1 (`\label{tab:dyda}`, lines 428–434 of `0_main_tfPINN.tex`, `arXiv:2406.11708v1`)
  lists negative right-hand sides `-2^α Γ(...)` under the column heading `(-Δ)^{α/2} u(x)` (the
  convention of Dyda (2012) for `Δ^{α/2} u = -(-Δ)^{α/2} u`), opposite in sign to the positive
  hypersingular operator `(-Δ)^{α/2} u` defined in Eq. (11) (line 276). At `x = 0`,
  `fracLaplacian_dydaRadial₀_zero` and `fracLaplacian_dydaRadial₁_zero` prove strictly positive
  values, whereas Table 1 rows 1–2 state their negations (`fracLaplacian_dydaRadial₀_zero_ne_neg`,
  `fracLaplacian_dydaRadial₁_zero_ne_neg`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_11708

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

section DydaExactSolutions

/-- First radial Dyda basis function `(1 - ‖x‖²)_+^{α / 2}` (Table 1, row 1). -/
def dydaRadial₀ {F : Type*} [NormedAddCommGroup F] (α : ℝ) (x : F) : ℝ :=
  (unitBallHardFactor x) ^ (α / 2)

/-- Definitional expansion of `dydaRadial₀`. -/
theorem dydaRadial₀_def {F : Type*} [NormedAddCommGroup F] (α : ℝ) (x : F) :
    dydaRadial₀ α x = (unitBallHardFactor x) ^ (α / 2) :=
  rfl

/-- Second radial Dyda basis function `(1 - ‖x‖²)_+^{1 + α / 2}` (Table 1, row 2). -/
def dydaRadial₁ {F : Type*} [NormedAddCommGroup F] (α : ℝ) (x : F) : ℝ :=
  (unitBallHardFactor x) ^ (1 + α / 2)

/-- First directional Dyda basis function `(1 - ‖x‖²)_+^{α / 2} x_i` (Table 1, row 3). -/
def dydaLinear₀ {d : ℕ} (α : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dydaRadial₀ α x * x i

/-- Second directional Dyda basis function `(1 - ‖x‖²)_+^{1 + α / 2} x_i` (Table 1, row 4). -/
def dydaLinear₁ {d : ℕ} (α : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dydaRadial₁ α x * x i

/-- Anisotropic exact fractional Poisson solution (Eq. (26), line 423):
`u_exact(x) = (1 - ‖x‖²)_+^{α / 2} (c₁₀ + ∑ c₁ᵢ xᵢ) + (1 - ‖x‖²)_+^{1 + α / 2} (c₂₀ + ∑ c₂ᵢ xᵢ)`. -/
def dydaAnisotropicExact {d : ℕ} (α c₁₀ : ℝ) (c₁ : Fin d → ℝ) (c₂₀ : ℝ) (c₂ : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dydaRadial₀ α x * (c₁₀ + ∑ i : Fin d, c₁ i * x i) +
    dydaRadial₁ α x * (c₂₀ + ∑ i : Fin d, c₂ i * x i)

private lemma contDiffOn_dydaRadial₀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (dydaRadial₀ (F := E) α) (Metric.ball 0 1) :=
  contDiffOn_unitBallHardFactor.rpow_const_of_ne fun _ hx ↦
    (unitBallHardFactor_pos_of_mem_ball hx).ne'

private lemma continuous_dydaRadial₀ {F : Type*} [NormedAddCommGroup F] {α : ℝ} (hα0 : 0 < α) :
    Continuous (dydaRadial₀ (F := F) α) :=
  continuous_unitBallHardFactor.rpow_const fun _ ↦ Or.inr (by linarith)

private lemma dydaRadial₀_mem_Icc {F : Type*} [NormedAddCommGroup F] {α : ℝ} (hα0 : 0 < α) (x : F) :
    dydaRadial₀ α x ∈ Icc (0 : ℝ) 1 := by
  have h := unitBallHardFactor_mem_Icc x
  rw [dydaRadial₀_def]
  exact ⟨Real.rpow_nonneg h.1 _, Real.rpow_le_one h.1 h.2 (by linarith)⟩

private lemma integral_Ioi_one_rpow_neg_one_sub {α : ℝ} (hα0 : 0 < α) :
    ∫ r in Ioi (1 : ℝ), r ^ (-(1 + α)) = 1 / α := by
  have h := integral_Ioi_rpow_of_lt (by linarith : -(1 + α) < -1) zero_lt_one
  rw [Real.one_rpow, show -(1 + α) + 1 = -α by ring, div_neg, neg_div, neg_neg] at h
  exact h

private lemma integral_Ioo_one_sub_rpow_half_div {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∫ r in Ioo (0 : ℝ) 1, (1 - (1 - r ^ 2) ^ (α / 2)) * r ^ (-(1 + α)) =
      -(1 / α) + ∫ r in Ioo (0 : ℝ) 1, r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2 - 1) := by
  let F : ℝ → ℝ := fun r ↦ -(1 - (1 - r ^ 2) ^ (α / 2)) * r ^ (-α) / α
  let f : ℝ → ℝ := fun r ↦
    (1 - (1 - r ^ 2) ^ (α / 2)) * r ^ (-(1 + α)) - r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2 - 1)
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f r) r := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hr1 : 0 < 1 - r ^ 2 := by nlinarith [hr.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t ^ 2) ^ (α / 2))
        (α * r * (1 - r ^ 2) ^ (α / 2 - 1)) r := by
      have hsq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r := by
        simpa using ((hasDerivAt_pow 2 r).const_sub (1 : ℝ))
      have hp := (Real.hasDerivAt_rpow_const (p := α / 2) (Or.inl hr1.ne')).comp r hsq
      exact (hp.const_sub (1 : ℝ)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) (-α * r ^ (-(1 + α))) r := by
      simpa [show -α - 1 = -(1 + α) by ring] using
        Real.hasDerivAt_rpow_const (p := -α) (Or.inl hr0.ne')
    have hprod : HasDerivAt (fun x : ℝ ↦ -(1 - (1 - x ^ 2) ^ (α / 2)) * x ^ (-α) / α)
        (-(α * r * (1 - r ^ 2) ^ (α / 2 - 1) * r ^ (-α) +
            (1 - (1 - r ^ 2) ^ (α / 2)) * (-α * r ^ (-(1 + α)))) / α) r :=
      ((hd1.mul hd2).neg.div_const α).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.neg_apply, Pi.mul_apply]; ring)
    refine hprod.congr_deriv ?_
    have hrpow : r * r ^ (-α) = r ^ (1 - α) := by
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr0, show (1 : ℝ) + -α = 1 - α by ring]
    calc -(α * r * (1 - r ^ 2) ^ (α / 2 - 1) * r ^ (-α) +
            (1 - (1 - r ^ 2) ^ (α / 2)) * (-α * r ^ (-(1 + α)))) / α
        = (α * ((1 - (1 - r ^ 2) ^ (α / 2)) * r ^ (-(1 + α))) -
            α * ((r * r ^ (-α)) * (1 - r ^ 2) ^ (α / 2 - 1))) / α := by ring
      _ = (1 - (1 - r ^ 2) ^ (α / 2)) * r ^ (-(1 + α)) -
            r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2 - 1) := by
          rw [hrpow]; field_simp [hα0.ne']
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h0_le : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ -F r := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hr1_le : (1 - r ^ 2) ^ (α / 2) ≤ 1 :=
        Real.rpow_le_one (by nlinarith [hr.1, hr.2]) (by nlinarith [hr.1]) (by linarith)
      have hnonneg : 0 ≤ (1 - (1 - r ^ 2) ^ (α / 2)) * r ^ (-α) / α :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hr1_le) (Real.rpow_nonneg hr.1.le _)) hα0.le
      have hneg : -F r = (1 - (1 - r ^ 2) ^ (α / 2)) * r ^ (-α) / α := by
        dsimp only [F]; ring
      rwa [hneg]
    have h_ub : ∀ᶠ r in 𝓝[>] (0 : ℝ), -F r ≤ r ^ (2 - α) / α := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hbern : 1 - r ^ 2 ≤ (1 - r ^ 2) ^ (α / 2) := by
        have h1 := Real.rpow_le_rpow_of_exponent_ge h1r2_pos (by nlinarith [hr.1])
          (by linarith : α / 2 ≤ 1)
        simpa only [Real.rpow_one] using h1
      have hnum : 1 - (1 - r ^ 2) ^ (α / 2) ≤ r ^ 2 := by linarith
      have hr2 : r ^ 2 * r ^ (-α) = r ^ (2 - α) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr.1, Nat.cast_two,
          show (2 : ℝ) + -α = 2 - α by ring]
      have hstep : (1 - (1 - r ^ 2) ^ (α / 2)) * r ^ (-α) / α ≤ r ^ (2 - α) / α := by
        rw [← hr2]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hr.1.le _)) hα0.le
      have hneg : -F r = (1 - (1 - r ^ 2) ^ (α / 2)) * r ^ (-α) / α := by
        dsimp only [F]; ring
      rwa [hneg]
    have ht0 : Tendsto (fun r : ℝ ↦ r ^ (2 - α) / α) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ r ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 2 - α)).comp
          tendsto_inv_nhdsGT_zero |>.inv_tendsto_atTop |>.congr' (by
            filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
            simp [Real.inv_rpow hr.le])
      simpa using h0.div_const α
    have hnegF : Tendsto (fun r ↦ -F r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0 h0_le h_ub
    simpa using hnegF.neg
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 (-(1 / α))) := by
    have hcont : ContinuousAt F 1 := by
      have h1 : Continuous (fun r : ℝ ↦ -(1 - (1 - r ^ 2) ^ (α / 2))) :=
        (continuous_const.sub ((continuous_const.sub (continuous_id.pow 2)).rpow_const
          fun _ ↦ Or.inr (by linarith))).neg
      have h2 : ContinuousAt (fun r : ℝ ↦ r ^ (-α)) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      exact ((h1.continuousAt.mul h2).div_const α)
    have hval : F 1 = -(1 / α) := by
      simp [F, Real.zero_rpow (by linarith : α / 2 ≠ 0), neg_div]
    rw [← hval]
    exact hcont.continuousWithinAt
  have hidR : Measurable (fun r : ℝ ↦ r) := measurable_id
  have h1subSq : Measurable (fun r : ℝ ↦ 1 - r ^ 2) :=
    (continuous_const.sub (continuous_id.pow 2)).measurable
  have hint_beta : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2 - 1))
      (Ioo 0 1) := by
    have hdom : IntegrableOn (fun r : ℝ ↦ (2 : ℝ) * (r ^ (1 - α) * (1 - r) ^ (α / 2 - 1)))
        (Ioo 0 1) := by
      have hbeta_base : IntegrableOn
          (fun r : ℝ ↦ r ^ ((2 - α) - 1) * (1 - r) ^ (α / 2 - 1)) (Ioo 0 1) :=
        TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith [hα2], by linarith [hα0]⟩
      have hcongr : (fun r : ℝ ↦ r ^ ((2 - α) - 1) * (1 - r) ^ (α / 2 - 1)) =
          fun r : ℝ ↦ r ^ (1 - α) * (1 - r) ^ (α / 2 - 1) := by
        ext r; congr 1; congr 1; ring
      rw [hcongr] at hbeta_base
      exact hbeta_base.const_mul 2
    have hm : AEStronglyMeasurable
        (fun r : ℝ ↦ r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2 - 1)) volume :=
      ((hidR.pow_const (1 - α)).mul (h1subSq.pow_const (α / 2 - 1))).aestronglyMeasurable
    refine hdom.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr1_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have h1r_pos : 0 < 1 + r := by linarith [hr.1]
    have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    have hrpow_pos : 0 ≤ r ^ (1 - α) * (1 - r) ^ (α / 2 - 1) :=
      mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hr1_pos.le _)
    rw [Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hr.1 _)
        (Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _)),
      hfac, Real.mul_rpow hr1_pos.le h1r_pos.le]
    have hrpow_le : (1 + r) ^ (α / 2 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hr.1]) (by linarith)
    calc r ^ (1 - α) * ((1 - r) ^ (α / 2 - 1) * (1 + r) ^ (α / 2 - 1))
        = (r ^ (1 - α) * (1 - r) ^ (α / 2 - 1)) * (1 + r) ^ (α / 2 - 1) := by ring
      _ ≤ (r ^ (1 - α) * (1 - r) ^ (α / 2 - 1)) * 1 :=
          mul_le_mul_of_nonneg_left hrpow_le hrpow_pos
      _ ≤ 2 * (r ^ (1 - α) * (1 - r) ^ (α / 2 - 1)) := by linarith
  have hint_main : IntegrableOn (fun r : ℝ ↦ (1 - (1 - r ^ 2) ^ (α / 2)) * r ^ (-(1 + α)))
      (Ioo 0 1) := by
    have hdom : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α)) (Ioo 0 1) := by
      have heq : (fun r : ℝ ↦ r ^ (1 - α)) =
          fun r : ℝ ↦ r ^ ((2 - α) - 1) * (1 - r) ^ ((1 : ℝ) - 1) := by
        ext r; simp [show 2 - α - 1 = 1 - α by ring]
      rw [heq]
      exact TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
        ⟨by linarith [hα2], zero_lt_one⟩
    have hm : AEStronglyMeasurable
        (fun r : ℝ ↦ (1 - (1 - r ^ 2) ^ (α / 2)) * r ^ (-(1 + α))) volume :=
      ((measurable_const.sub (h1subSq.pow_const (α / 2))).mul
        (hidR.pow_const (-(1 + α)))).aestronglyMeasurable
    refine hdom.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hbern : 1 - r ^ 2 ≤ (1 - r ^ 2) ^ (α / 2) := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge h1r2_pos (by nlinarith [hr.1])
        (by linarith : α / 2 ≤ 1)
      simpa only [Real.rpow_one] using h1
    have hnum_nonneg : 0 ≤ 1 - (1 - r ^ 2) ^ (α / 2) :=
      sub_nonneg.mpr (Real.rpow_le_one h1r2_pos.le (by nlinarith [hr.1]) (by linarith))
    have hnum_le : 1 - (1 - r ^ 2) ^ (α / 2) ≤ r ^ 2 := by linarith
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hnum_nonneg (Real.rpow_nonneg hr.1.le _))]
    calc (1 - (1 - r ^ 2) ^ (α / 2)) * r ^ (-(1 + α))
        ≤ r ^ 2 * r ^ (-(1 + α)) :=
          mul_le_mul_of_nonneg_right hnum_le (Real.rpow_nonneg hr.1.le _)
      _ = r ^ (1 - α) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr.1, Nat.cast_two]
          congr 1; ring
  have hint_f : IntegrableOn f (Ioo 0 1) := hint_main.sub hint_beta
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let v : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    dsimp only [Function.comp_apply, u]
    push_cast
    ring
  have hv_lim : Tendsto v atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - u n) atTop (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub hu_lim
    rwa [sub_zero] at h1
  have huv_le_all : ∀ n : ℕ, u n ≤ v n := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn
    have hhalf : (1 : ℝ) / 2 ≤ 1 - 1 / 2 := by norm_num
    change 1 / ((n : ℝ) + 2) ≤ 1 - 1 / ((n : ℝ) + 2)
    linarith
  have huv_sub : ∀ n : ℕ, Icc (u n) (v n) ⊆ Ioo 0 1 := by
    intro n r hr
    have hu_pos : 0 < u n := by dsimp only [u]; positivity
    have hv_lt : v n < 1 := by
      dsimp only [v]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    exact ⟨hu_pos.trans_le hr.1, hr.2.trans_lt hv_lt⟩
  have hseq_eq : ∀ n : ℕ, ∫ r in Ioo (u n) (v n), f r = F (v n) - F (u n) := by
    intro n
    have huv : u n ≤ v n := huv_le_all n
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ ?_)
      (intervalIntegrable_iff_integrableOn_Ioc_of_le huv |>.mpr
        (hint_f.mono_set (Ioc_subset_Icc_self.trans (huv_sub n))))
    rw [uIcc_of_le huv] at hr
    exact hderiv r (huv_sub n hr)
  have hseq_lim : Tendsto (fun n : ℕ ↦ F (v n) - F (u n)) atTop (𝓝 (-(1 / α))) := by
    have hu_nhds : Tendsto u atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
        (Eventually.of_forall fun n ↦ by change 0 < 1 / ((n : ℝ) + 2); positivity)
    have hv_nhds : Tendsto v atTop (𝓝[<] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv_lim
        (Eventually.of_forall fun n ↦ by
          change 1 - 1 / ((n : ℝ) + 2) < 1
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
    have hsub := (hlim1.comp hv_nhds).sub (hlim0.comp hu_nhds)
    rwa [sub_zero] at hsub
  have hint_lim : Tendsto (fun n : ℕ ↦ ∫ r in Ioo (u n) (v n), f r) atTop
      (𝓝 (∫ r in Ioo (0 : ℝ) 1, f r)) := by
    have h_ind : ∀ n : ℕ, ∫ r in Ioo (u n) (v n), f r =
        ∫ r : ℝ, (Ioo (u n) (v n)).indicator f r := fun n ↦
      (integral_indicator measurableSet_Ioo).symm
    have hint_ind : Integrable ((Ioo (0 : ℝ) 1).indicator f) volume :=
      (integrableOn_iff_integrable_of_support_subset
        (support_indicator_subset (s := Ioo 0 1) (f := f))).mp
        (hint_f.indicator measurableSet_Ioo)
    rw [← integral_indicator measurableSet_Ioo]
    simp_rw [h_ind]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r ↦ ‖(Ioo (0 : ℝ) 1).indicator f r‖) ?_ ?_ hint_ind.norm ?_
    · exact Eventually.of_forall fun n ↦
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
          (hint_f.mono_set (Ioo_subset_Icc_self.trans (huv_sub n))).aestronglyMeasurable
    · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun r ↦ by
        by_cases hr : r ∈ Ioo (u n) (v n)
        · have hr01 : r ∈ Ioo (0 : ℝ) 1 := huv_sub n (Ioo_subset_Icc_self hr)
          simp [hr, hr01]
        · simp [hr]
    · refine Eventually.of_forall fun r ↦ ?_
      by_cases hr01 : r ∈ Ioo (0 : ℝ) 1
      · have hev : ∀ᶠ n : ℕ in atTop, (Ioo (u n) (v n)).indicator f r =
            (Ioo (0 : ℝ) 1).indicator f r := by
          filter_upwards [(hu_lim.eventually (gt_mem_nhds hr01.1)).and
            (hv_lim.eventually (lt_mem_nhds hr01.2))] with n ⟨hun, hvn⟩
          simp [hr01, hun, hvn]
        exact (tendsto_congr' hev).mpr tendsto_const_nhds
      · have hnot : ∀ n : ℕ, r ∉ Ioo (u n) (v n) := fun n hmem ↦
          hr01 (huv_sub n (Ioo_subset_Icc_self hmem))
        simp [hr01, hnot]
  have hftc : ∫ r in Ioo (0 : ℝ) 1, f r = -(1 / α) :=
    tendsto_nhds_unique hint_lim (hseq_lim.congr fun n ↦ (hseq_eq n).symm)
  rw [integral_sub hint_main hint_beta] at hftc
  linarith

private lemma integral_Ioo_rpow_one_sub_mul_one_sub_sq {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2 - 1) =
      (1 / 2 : ℝ) * (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2)) := by
  have himg : (fun r : ℝ ↦ r ^ 2) '' Ioo 0 1 = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨r, ⟨hr0, hr1⟩, hrt⟩ ↦ hrt ▸ ⟨sq_pos_of_pos hr0, by nlinarith⟩,
      fun ⟨ht0, ht1⟩ ↦ ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt ht0.le⟩⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun r : ℝ ↦ r ^ 2) (2 * r) (Ioo 0 1) r :=
    fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioo (0 : ℝ) 1) :=
    fun r₁ hr₁ r₂ hr₂ h ↦ (sq_eq_sq₀ hr₁.1.le hr₂.1.le).mp h
  have hcov : ∫ t in Ioo (0 : ℝ) 1, t ^ ((1 - α / 2) - 1) * (1 - t) ^ (α / 2 - 1) =
      2 * ∫ r in Ioo (0 : ℝ) 1, r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2 - 1) := by
    have hcov_raw := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun t : ℝ ↦ t ^ ((1 - α / 2) - 1) * (1 - t) ^ (α / 2 - 1))
    rw [himg] at hcov_raw
    rw [hcov_raw, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦ ?_
    rw [abs_of_pos (mul_pos two_pos hr.1), smul_eq_mul]
    nth_rw 1 [← Real.rpow_natCast r 2]
    rw [← Real.rpow_mul hr.1.le]
    have hr1 : r * r ^ ((2 : ℕ) * ((1 - α / 2) - 1)) = r ^ (1 - α) := by
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr.1, Nat.cast_two]
      congr 1; ring
    calc (2 * r) * (r ^ ((2 : ℕ) * ((1 - α / 2) - 1)) * (1 - r ^ 2) ^ (α / 2 - 1))
        = 2 * ((r * r ^ ((2 : ℕ) * ((1 - α / 2) - 1))) * (1 - r ^ 2) ^ (α / 2 - 1)) := by ring
      _ = 2 * (r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2 - 1)) := by rw [hr1]
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (a := 1 - α / 2) (b := α / 2)
    (by linarith) (by linarith)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ProbabilityTheory.beta, show 1 - α / 2 + α / 2 = 1 by ring, Real.Gamma_one, div_one] at hbeta
  linarith

private lemma integral_Ioi_one_sub_rpow_half_div {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∫ r in Ioi (0 : ℝ), (1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) * r ^ (-(1 + α)) =
      (1 / 2 : ℝ) * (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2)) := by
  have hIoi1 : ∫ r in Ioi (1 : ℝ), (1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) * r ^ (-(1 + α)) =
      1 / α := by
    rw [← integral_Ioi_one_rpow_neg_one_sub hα0]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 1 < r) ↦ ?_
    rw [max_eq_left (by nlinarith), Real.zero_rpow (by linarith : α / 2 ≠ 0), sub_zero, one_mul]
  have hIoo1 : ∫ r in Ioo (0 : ℝ) 1, (1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) * r ^ (-(1 + α)) =
      -(1 / α) + (1 / 2 : ℝ) * (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2)) := by
    rw [← integral_Ioo_rpow_one_sub_mul_one_sub_sq hα0 hα2,
      ← integral_Ioo_one_sub_rpow_half_div hα0 hα2]
    refine setIntegral_congr_fun measurableSet_Ioo fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦ ?_
    rw [max_eq_right (by nlinarith [hr.1, hr.2])]
  have hidR : Measurable (fun r : ℝ ↦ r) := measurable_id
  have hmaxSq : Measurable (fun r : ℝ ↦ max (0 : ℝ) (1 - r ^ 2)) :=
    (continuous_const.max (continuous_const.sub (continuous_id.pow 2))).measurable
  have hint_rad : IntegrableOn
      (fun r : ℝ ↦ (1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) * r ^ (-(1 + α))) (Ioi 0) := by
    have h1 : IntegrableOn
        (fun r : ℝ ↦ (1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) * r ^ (-(1 + α))) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      have hdom : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α)) (Ioo 0 1) := by
        have heq : (fun r : ℝ ↦ r ^ (1 - α)) =
            fun r : ℝ ↦ r ^ ((2 - α) - 1) * (1 - r) ^ ((1 : ℝ) - 1) := by
          ext r; simp [show 2 - α - 1 = 1 - α by ring]
        rw [heq]
        exact TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
          ⟨by linarith [hα2], zero_lt_one⟩
      have hm : AEStronglyMeasurable
          (fun r : ℝ ↦ (1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) * r ^ (-(1 + α))) volume :=
        ((measurable_const.sub (hmaxSq.pow_const (α / 2))).mul
          (hidR.pow_const (-(1 + α)))).aestronglyMeasurable
      refine hdom.mono' hm.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hbern : 1 - r ^ 2 ≤ (1 - r ^ 2) ^ (α / 2) := by
        have hb := Real.rpow_le_rpow_of_exponent_ge h1r2_pos (by nlinarith [hr.1])
          (by linarith : α / 2 ≤ 1)
        simpa only [Real.rpow_one] using hb
      have hnum_nonneg : 0 ≤ 1 - (1 - r ^ 2) ^ (α / 2) :=
        sub_nonneg.mpr (Real.rpow_le_one h1r2_pos.le (by nlinarith [hr.1]) (by linarith))
      rw [max_eq_right h1r2_pos.le, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hnum_nonneg (Real.rpow_nonneg hr.1.le _))]
      calc (1 - (1 - r ^ 2) ^ (α / 2)) * r ^ (-(1 + α))
          ≤ r ^ 2 * r ^ (-(1 + α)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr.1.le _)
        _ = r ^ (1 - α) := by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr.1, Nat.cast_two]; congr 1; ring
    have h2 : IntegrableOn
        (fun r : ℝ ↦ (1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) * r ^ (-(1 + α))) (Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + α) < -1) zero_lt_one).congr_fun
        (fun r (hr : 1 < r) ↦ ?_) measurableSet_Ioi
      rw [max_eq_left (by nlinarith), Real.zero_rpow (by linarith : α / 2 ≠ 0), sub_zero, one_mul]
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h2
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_rad.mono_set Ioc_subset_Ioi_self) (hint_rad.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_eq_integral_Ioo, hIoo1, hIoi1]
  ring

private lemma toSphere_real_univ_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (volume : Measure E).toSphere.real Set.univ =
      2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (μ := (volume : Measure E)) (R := 1)
  have hint1 : ∫ s in Ioo (0 : ℝ) 1, s ^ (d - 1) = (d : ℝ)⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow, Nat.sub_add_cancel hd, zero_pow (Nat.pos_iff_ne_zero.mp hd), one_pow,
      sub_zero, Nat.cast_sub hd, Nat.cast_one, sub_add_cancel, one_div]
  rw [hint1] at h
  have hball : (volume : Measure E).real (Metric.ball (0 : E) 1) =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [Measure.real, InnerProductSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast (Real.sqrt Real.pi) d,
      Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_nonneg]
    congr 1; congr 1; ring
  have hΓ : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) := by
    rw [Real.Gamma_add_one (by positivity)]
  have hΓ_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hS : (volume : Measure E).toSphere.real Set.univ =
      (d : ℝ) * (volume : Measure E).real (Metric.ball (0 : E) 1) := by
    rw [← h]; field_simp [hd_pos.ne']
  rw [hS, hball, hΓ]
  field_simp [hd_pos.ne', hΓ_ne]

/-- **Table 1 (`\label{tab:dyda}`, row 1) exact origin evaluation**: for any nontrivial
finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E` and
`0 < α < 2`,
`(-Δ)^{α / 2}((1 - ‖x‖²)_+^{α / 2})(0) = 2^α Γ(α / 2 + 1) Γ((α + d) / 2) / Γ(d / 2)`. -/
theorem fracLaplacian_dydaRadial₀_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    fracLaplacian α (dydaRadial₀ (F := E) α) 0 =
      (2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
        Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hu_diff : ContDiffAt ℝ 2 (dydaRadial₀ (F := E) α) 0 :=
    contDiffOn_dydaRadial₀.contDiffAt (Metric.ball_mem_nhds 0 zero_lt_one)
  have hu_cont : Continuous (dydaRadial₀ (F := E) α) := continuous_dydaRadial₀ hα0
  have hu_bdd : Bornology.IsBounded (Set.range (dydaRadial₀ (F := E) α)) :=
    Metric.isBounded_of_bddAbove_of_bddBelow
      ⟨1, by rintro _ ⟨x, rfl⟩; exact (dydaRadial₀_mem_Icc hα0 x).2⟩
      ⟨0, by rintro _ ⟨x, rfl⟩; exact (dydaRadial₀_mem_Icc hα0 x).1⟩
  have hint := integrable_secondDiff_tempered (x := (0 : E)) (lam := 0) (α := α)
    hu_diff hu_cont.aestronglyMeasurable hu_bdd hα0 hα2 le_rfl
  simp only [zero_mul, Real.exp_zero, one_mul] at hint
  have hsd0 : ∀ h : E, secondDiff (dydaRadial₀ α) 0 h = 2 * (1 - dydaRadial₀ α h) := fun h ↦ by
    rw [secondDiff_def, zero_sub, zero_add]
    have hu0 : dydaRadial₀ α (0 : E) = 1 := by simp [dydaRadial₀_def, unitBallHardFactor_def]
    have huneg : dydaRadial₀ α (-h) = dydaRadial₀ α h := by
      simp [dydaRadial₀_def, unitBallHardFactor_def]
    rw [hu0, huneg]; ring
  set G : E → ℝ := fun h ↦ (1 - dydaRadial₀ α h) / ‖h‖ ^ ((d : ℝ) + α)
  have hG_meas : Measurable G :=
    (measurable_const.sub (hu_cont.measurable)).div (measurable_norm.pow_const _)
  have hG_nonneg : ∀ h : E, 0 ≤ G h := fun h ↦
    div_nonneg (sub_nonneg.mpr (dydaRadial₀_mem_Icc hα0 h).2)
      (Real.rpow_nonneg (norm_nonneg h) _)
  have hG_int : Integrable G volume := by
    have heq : (fun h : E ↦ secondDiff (dydaRadial₀ α) 0 h / ‖h‖ ^ ((d : ℝ) + α)) =
        fun h : E ↦ 2 * G h := by ext h; simp [G, hsd0 h]; ring
    rw [heq] at hint
    simpa [mul_inv_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using hint.const_mul (1 / 2 : ℝ)
  have hG_polar : ∫ h : E, G h =
      (volume : Measure E).toSphere.real Set.univ *
        ∫ r in Ioi (0 : ℝ), (1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) * r ^ (-(1 + α)) := by
    have hof := ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ hG_nonneg)
    have hlt : ∫⁻ h : E, ENNReal.ofReal (G h) =
        ∫⁻ _ : Metric.sphere (0 : E) 1,
          (∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal ((1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) * r ^ (-(1 + α))))
          ∂(volume : Measure E).toSphere := by
      rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hG_meas.ennreal_ofReal]
      refine lintegral_congr fun ξ ↦
        setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have hnorm : ‖r • (ξ : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.le]
      dsimp only [G]
      rw [dydaRadial₀_def, unitBallHardFactor_def, hnorm, ← Real.rpow_natCast r (d - 1),
        Nat.cast_sub hd, Nat.cast_one, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      congr 1
      calc r ^ ((d : ℝ) - 1) * ((1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) / r ^ ((d : ℝ) + α))
          = (1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) *
              (r ^ ((d : ℝ) - 1) / r ^ ((d : ℝ) + α)) := by ring
        _ = (1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) * r ^ (-(1 + α)) := by
              rw [← Real.rpow_sub hr, show (d : ℝ) - 1 - ((d : ℝ) + α) = -(1 + α) by ring]
    rw [hlt, lintegral_const, mul_comm] at hof
    set J := ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal ((1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) * r ^ (-(1 + α)))
    have hJ_top : J ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))]
        at hof
      exact ENNReal.ofReal_ne_top hof
    have hidR : Measurable (fun r : ℝ ↦ r) := measurable_id
    have hmaxSq : Measurable (fun r : ℝ ↦ max (0 : ℝ) (1 - r ^ 2)) :=
      (continuous_const.max (continuous_const.sub (continuous_id.pow 2))).measurable
    have hJ_eq : ∫ r in Ioi (0 : ℝ), (1 - (max 0 (1 - r ^ 2)) ^ (α / 2)) * r ^ (-(1 + α)) =
        J.toReal := by
      refine integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_)
        (((measurable_const.sub (hmaxSq.pow_const (α / 2))).mul
          (hidR.pow_const (-(1 + α)))).aestronglyMeasurable.restrict)
      have hmax_le : max (0 : ℝ) (1 - r ^ 2) ≤ 1 :=
        max_le zero_le_one (by nlinarith [sq_nonneg r])
      exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_one (le_max_left _ _) hmax_le (by linarith)))
        (Real.rpow_nonneg hr.le _)
    rw [hJ_eq]
    have htoReal := congrArg ENNReal.toReal hof
    dsimp only [Measure.real]
    rw [ENNReal.toReal_ofReal (integral_nonneg hG_nonneg), ENNReal.toReal_mul] at htoReal
    exact htoReal
  rw [fracLaplacian_def, temperedSingularIntegral_def]
  have hint_eq : (1 / 2 : ℝ) *
      ∫ h : E, secondDiff (dydaRadial₀ α) 0 h /
        (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((d : ℝ) + α)) = ∫ h : E, G h := by
    have hcongr : (fun h : E ↦ secondDiff (dydaRadial₀ α) 0 h /
          (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((d : ℝ) + α))) =
        fun h : E ↦ 2 * G h := by
      ext h; simp [G, hsd0 h]; ring
    rw [hcongr, integral_const_mul]; ring
  rw [hint_eq, hG_polar, integral_Ioi_one_sub_rpow_half_div hα0 hα2,
    fracLaplacianConst_eq_fractionalKernelConst d hα0 hα2,
    MeasureTheory.fractionalKernelConst_def, toSphere_real_univ_eq]
  have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hΓd : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ1 : Real.Gamma (1 - α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓα : Real.Gamma (α / 2 + 1) = (α / 2) * Real.Gamma (α / 2) := by
    rw [Real.Gamma_add_one (by linarith : α / 2 ≠ 0)]
  have hpow : (2 : ℝ) ^ α = 2 * (2 : ℝ) ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring]
    rw [Real.rpow_add two_pos, Real.rpow_one]
  set Gda := Real.Gamma (((d : ℝ) + α) / 2)
  have hGda : Gda = Real.Gamma ((α + (d : ℝ)) / 2) := by dsimp [Gda]; ring_nf
  calc α * (2 : ℝ) ^ (α - 1) * Gda / (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (1 - α / 2)) *
        (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
          (1 / 2 * (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2))))
      = (2 * (2 : ℝ) ^ (α - 1)) * ((α / 2) * Real.Gamma (α / 2)) * Gda /
          Real.Gamma ((d : ℝ) / 2) *
          ((Real.pi ^ ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) *
            (Real.Gamma (1 - α / 2) / Real.Gamma (1 - α / 2))) := by ring
    _ = (2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) * Real.Gamma ((α + (d : ℝ)) / 2) /
          Real.Gamma ((d : ℝ) / 2) := by
          rw [div_self hpi, div_self hΓ1, ← hpow, ← hΓα, hGda]; ring

/-- Strict positivity of `(-Δ)^{α / 2}((1 - ‖x‖²)_+^{α / 2})(0)` for `[Nontrivial E]` and
`0 < α < 2`. -/
theorem fracLaplacian_dydaRadial₀_zero_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < fracLaplacian α (dydaRadial₀ (F := E) α) 0 := by
  rw [fracLaplacian_dydaRadial₀_zero hα0 hα2]
  have hd : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h1 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < Real.Gamma (α / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Sign discrepancy in Table 1 (`\label{tab:dyda}`, row 1, line 430): under the positive-definite
convention of Eq. (11), `fracLaplacian α (dydaRadial₀ α) 0 > 0`, whereas Table 1 row 1 writes
`-2^α Γ(α / 2 + 1) Γ((α + d) / 2) Γ(d / 2)^{-1} < 0`. -/
theorem fracLaplacian_dydaRadial₀_zero_ne_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    fracLaplacian α (dydaRadial₀ (F := E) α) 0 ≠
      -((2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
        Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) := by
  have hpos := fracLaplacian_dydaRadial₀_zero_pos (E := E) hα0 hα2
  rw [fracLaplacian_dydaRadial₀_zero hα0 hα2] at hpos ⊢
  linarith

/-- Scalar homogeneity of `fracLaplacian α`. -/
theorem fracLaplacian_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α c : ℝ) (u : E → ℝ) (x : E) :
    fracLaplacian α (fun y ↦ c * u y) x = c * fracLaplacian α u x := by
  rw [fracLaplacian_def, fracLaplacian_def, temperedSingularIntegral_def,
    temperedSingularIntegral_def]
  have hcongr : (fun h : E ↦ secondDiff (fun y ↦ c * u y) x h /
        (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) =
      fun h : E ↦ c * (secondDiff u x h /
        (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) := by
    ext h; simp [secondDiff_def]; ring
  rw [hcongr, integral_const_mul]; ring

/-- Additivity of `fracLaplacian α` for locally `C^2`, measurable, globally bounded functions. -/
theorem fracLaplacian_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} {u v : E → ℝ} {x : E}
    (hu_diff : ContDiffAt ℝ 2 u x) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hv_diff : ContDiffAt ℝ 2 v x) (hv_meas : AEStronglyMeasurable v volume)
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hα0 : 0 < α) (hα2 : α < 2) :
    fracLaplacian α (fun y ↦ u y + v y) x =
      fracLaplacian α u x + fracLaplacian α v x := by
  have hiu := integrable_secondDiff_tempered (x := x) (lam := 0) (α := α)
    hu_diff hu_meas hu_bdd hα0 hα2 le_rfl
  have hiv := integrable_secondDiff_tempered (x := x) (lam := 0) (α := α)
    hv_diff hv_meas hv_bdd hα0 hα2 le_rfl
  rw [fracLaplacian_def, fracLaplacian_def, fracLaplacian_def,
    temperedSingularIntegral_def, temperedSingularIntegral_def, temperedSingularIntegral_def]
  have hcongr : (fun h : E ↦ secondDiff (fun y ↦ u y + v y) x h /
        (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) =
      fun h : E ↦
        secondDiff u x h / (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)) +
        secondDiff v x h / (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)) := by
    ext h; simp [secondDiff_def]; ring
  rw [hcongr, integral_add hiu hiv]; ring

private lemma fracLaplacian_eq_zero_of_odd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : ℝ) {u : E → ℝ} (hu0 : u 0 = 0) (hu_odd : ∀ h : E, u (-h) = -u h) :
    fracLaplacian α u 0 = 0 := by
  rw [fracLaplacian_def, temperedSingularIntegral_def]
  have hsd : ∀ h : E, secondDiff u 0 h = 0 := fun h ↦ by
    rw [secondDiff_def, zero_sub, zero_add, hu0, hu_odd]; ring
  simp [hsd]

/-- **Table 1 (`\label{tab:dyda}`, row 3) exact origin evaluation**: for every coordinate
`i : Fin d`, `(-Δ)^{α / 2}((1 - ‖x‖²)_+^{α / 2} x_i)(0) = 0`. -/
theorem fracLaplacian_dydaLinear₀_zero {d : ℕ} (α : ℝ) (i : Fin d) :
    fracLaplacian α (dydaLinear₀ α i) 0 = 0 :=
  fracLaplacian_eq_zero_of_odd α
    (by simp [dydaLinear₀])
    (fun h ↦ by simp [dydaLinear₀, dydaRadial₀_def, unitBallHardFactor_def])

/-- **Table 1 (`\label{tab:dyda}`, row 4) exact origin evaluation**: for every coordinate
`i : Fin d`, `(-Δ)^{α / 2}((1 - ‖x‖²)_+^{1 + α / 2} x_i)(0) = 0`. -/
theorem fracLaplacian_dydaLinear₁_zero {d : ℕ} (α : ℝ) (i : Fin d) :
    fracLaplacian α (dydaLinear₁ α i) 0 = 0 :=
  fracLaplacian_eq_zero_of_odd α
    (by simp [dydaLinear₁])
    (fun h ↦ by simp [dydaLinear₁, dydaRadial₁, unitBallHardFactor_def])

private lemma contDiffOn_dydaRadial₁ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (dydaRadial₁ (F := E) α) (Metric.ball 0 1) :=
  contDiffOn_unitBallHardFactor.rpow_const_of_ne fun _ hx ↦
    (unitBallHardFactor_pos_of_mem_ball hx).ne'

private lemma continuous_dydaRadial₁ {F : Type*} [NormedAddCommGroup F] {α : ℝ} (hα0 : 0 < α) :
    Continuous (dydaRadial₁ (F := F) α) :=
  continuous_unitBallHardFactor.rpow_const fun _ ↦ Or.inr (by linarith)

private lemma dydaRadial₁_mem_Icc {F : Type*} [NormedAddCommGroup F] {α : ℝ} (hα0 : 0 < α) (x : F) :
    dydaRadial₁ α x ∈ Icc (0 : ℝ) 1 := by
  have h := unitBallHardFactor_mem_Icc x
  rw [dydaRadial₁]
  exact ⟨Real.rpow_nonneg h.1 _, Real.rpow_le_one h.1 h.2 (by linarith)⟩

private lemma integral_Ioo_rpow_one_sub_mul_one_sub_sq_half {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2) =
      (1 / 2 : ℝ) * (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2 + 1)) := by
  have himg : (fun r : ℝ ↦ r ^ 2) '' Ioo 0 1 = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨r, ⟨hr0, hr1⟩, hrt⟩ ↦ hrt ▸ ⟨sq_pos_of_pos hr0, by nlinarith⟩,
      fun ⟨ht0, ht1⟩ ↦ ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt ht0.le⟩⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun r : ℝ ↦ r ^ 2) (2 * r) (Ioo 0 1) r :=
    fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioo (0 : ℝ) 1) :=
    fun r₁ hr₁ r₂ hr₂ h ↦ (sq_eq_sq₀ hr₁.1.le hr₂.1.le).mp h
  have hcov : ∫ t in Ioo (0 : ℝ) 1, t ^ ((1 - α / 2) - 1) * (1 - t) ^ ((α / 2 + 1) - 1) =
      2 * ∫ r in Ioo (0 : ℝ) 1, r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2) := by
    have hcov_raw := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun t : ℝ ↦ t ^ ((1 - α / 2) - 1) * (1 - t) ^ ((α / 2 + 1) - 1))
    rw [himg] at hcov_raw
    rw [hcov_raw, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦ ?_
    rw [abs_of_pos (mul_pos two_pos hr.1), smul_eq_mul, add_sub_cancel_right]
    nth_rw 1 [← Real.rpow_natCast r 2]
    rw [← Real.rpow_mul hr.1.le]
    have hr1 : r * r ^ ((2 : ℕ) * ((1 - α / 2) - 1)) = r ^ (1 - α) := by
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr.1, Nat.cast_two]
      congr 1; ring
    calc (2 * r) * (r ^ ((2 : ℕ) * ((1 - α / 2) - 1)) * (1 - r ^ 2) ^ (α / 2))
        = 2 * ((r * r ^ ((2 : ℕ) * ((1 - α / 2) - 1))) * (1 - r ^ 2) ^ (α / 2)) := by ring
      _ = 2 * (r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2)) := by rw [hr1]
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (a := 1 - α / 2) (b := α / 2 + 1)
    (by linarith) (by linarith)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ProbabilityTheory.beta, show 1 - α / 2 + (α / 2 + 1) = 2 by ring,
    show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
    Real.Gamma_one, mul_one, div_one] at hbeta
  linarith

private lemma integral_Ioi_one_sub_rpow_one_add_half_div {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∫ r in Ioi (0 : ℝ), (1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) * r ^ (-(1 + α)) =
      ((2 + α) / (2 * α)) * (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2 + 1)) := by
  let F : ℝ → ℝ := fun r ↦ -(1 - (1 - r ^ 2) ^ (1 + α / 2)) * r ^ (-α) / α
  let f : ℝ → ℝ := fun r ↦
    (1 - (1 - r ^ 2) ^ (1 + α / 2)) * r ^ (-(1 + α)) -
      ((2 + α) / α) * (r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2))
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f r) r := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hr1 : 0 < 1 - r ^ 2 := by nlinarith [hr.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t ^ 2) ^ (1 + α / 2))
        ((2 + α) * r * (1 - r ^ 2) ^ (α / 2)) r := by
      have hsq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r := by
        simpa using ((hasDerivAt_pow 2 r).const_sub (1 : ℝ))
      have hp := (Real.hasDerivAt_rpow_const (p := 1 + α / 2) (Or.inl hr1.ne')).comp r hsq
      exact (hp.const_sub (1 : ℝ)).congr_deriv (by
        rw [show 1 + α / 2 - 1 = α / 2 by ring]; ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) (-α * r ^ (-(1 + α))) r := by
      simpa [show -α - 1 = -(1 + α) by ring] using
        Real.hasDerivAt_rpow_const (p := -α) (Or.inl hr0.ne')
    have hprod : HasDerivAt (fun x : ℝ ↦ -(1 - (1 - x ^ 2) ^ (1 + α / 2)) * x ^ (-α) / α)
        (-((2 + α) * r * (1 - r ^ 2) ^ (α / 2) * r ^ (-α) +
            (1 - (1 - r ^ 2) ^ (1 + α / 2)) * (-α * r ^ (-(1 + α)))) / α) r :=
      ((hd1.mul hd2).neg.div_const α).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.neg_apply, Pi.mul_apply]; ring)
    refine hprod.congr_deriv ?_
    have hrpow : r * r ^ (-α) = r ^ (1 - α) := by
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr0, show (1 : ℝ) + -α = 1 - α by ring]
    calc -((2 + α) * r * (1 - r ^ 2) ^ (α / 2) * r ^ (-α) +
            (1 - (1 - r ^ 2) ^ (1 + α / 2)) * (-α * r ^ (-(1 + α)))) / α
        = (α * ((1 - (1 - r ^ 2) ^ (1 + α / 2)) * r ^ (-(1 + α))) -
            (2 + α) * ((r * r ^ (-α)) * (1 - r ^ 2) ^ (α / 2))) / α := by ring
      _ = (1 - (1 - r ^ 2) ^ (1 + α / 2)) * r ^ (-(1 + α)) -
            ((2 + α) / α) * (r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2)) := by
          rw [hrpow]; field_simp [hα0.ne']
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h0_le : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ -F r := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hr1_le : (1 - r ^ 2) ^ (1 + α / 2) ≤ 1 :=
        Real.rpow_le_one (by nlinarith [hr.1, hr.2]) (by nlinarith [hr.1]) (by linarith)
      have hnonneg : 0 ≤ (1 - (1 - r ^ 2) ^ (1 + α / 2)) * r ^ (-α) / α :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hr1_le) (Real.rpow_nonneg hr.1.le _)) hα0.le
      have hneg : -F r = (1 - (1 - r ^ 2) ^ (1 + α / 2)) * r ^ (-α) / α := by
        dsimp only [F]; ring
      rwa [hneg]
    have h_ub : ∀ᶠ r in 𝓝[>] (0 : ℝ), -F r ≤ (2 + α) * r ^ (2 - α) / α := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have h1r2_le : 1 - r ^ 2 ≤ 1 := by nlinarith [hr.1]
      have hpow2 : (1 - r ^ 2) ^ 2 ≤ (1 - r ^ 2) ^ (1 + α / 2) := by
        have h1 := Real.rpow_le_rpow_of_exponent_ge h1r2_pos h1r2_le (by linarith : 1 + α / 2 ≤ 2)
        simpa only [Real.rpow_ofNat] using h1
      have hnum : 1 - (1 - r ^ 2) ^ (1 + α / 2) ≤ (2 + α) * r ^ 2 := by nlinarith [sq_nonneg r]
      have hr2 : r ^ 2 * r ^ (-α) = r ^ (2 - α) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr.1, Nat.cast_two,
          show (2 : ℝ) + -α = 2 - α by ring]
      have hneg : -F r = (1 - (1 - r ^ 2) ^ (1 + α / 2)) * r ^ (-α) / α := by
        dsimp only [F]; ring
      rw [hneg]
      calc (1 - (1 - r ^ 2) ^ (1 + α / 2)) * r ^ (-α) / α
          ≤ ((2 + α) * r ^ 2) * r ^ (-α) / α :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hr.1.le _)) hα0.le
        _ = (2 + α) * r ^ (2 - α) / α := by rw [mul_assoc, hr2]
    have ht0 : Tendsto (fun r : ℝ ↦ (2 + α) * r ^ (2 - α) / α) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ r ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 2 - α)).comp
          tendsto_inv_nhdsGT_zero |>.inv_tendsto_atTop |>.congr' (by
            filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
            simp [Real.inv_rpow hr.le])
      simpa using (h0.const_mul (2 + α)).div_const α
    have hnegF : Tendsto (fun r ↦ -F r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0 h0_le h_ub
    simpa using hnegF.neg
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 (-(1 / α))) := by
    have hcont : ContinuousAt F 1 := by
      have h1 : Continuous (fun r : ℝ ↦ -(1 - (1 - r ^ 2) ^ (1 + α / 2))) :=
        (continuous_const.sub ((continuous_const.sub (continuous_id.pow 2)).rpow_const
          fun _ ↦ Or.inr (by linarith))).neg
      have h2 : ContinuousAt (fun r : ℝ ↦ r ^ (-α)) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      exact ((h1.continuousAt.mul h2).div_const α)
    have hval : F 1 = -(1 / α) := by
      simp [F, Real.zero_rpow (by linarith : 1 + α / 2 ≠ 0), neg_div]
    rw [← hval]
    exact hcont.continuousWithinAt
  have hidR : Measurable (fun r : ℝ ↦ r) := measurable_id
  have h1subSq : Measurable (fun r : ℝ ↦ 1 - r ^ 2) :=
    (continuous_const.sub (continuous_id.pow 2)).measurable
  have hmaxSq : Measurable (fun r : ℝ ↦ max (0 : ℝ) (1 - r ^ 2)) :=
    (continuous_const.max (continuous_const.sub (continuous_id.pow 2))).measurable
  have hdom_base : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α)) (Ioo 0 1) := by
    have heq : (fun r : ℝ ↦ r ^ (1 - α)) =
        fun r : ℝ ↦ r ^ ((2 - α) - 1) * (1 - r) ^ ((1 : ℝ) - 1) := by
      ext r; simp [show 2 - α - 1 = 1 - α by ring]
    rw [heq]
    exact TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith [hα2], zero_lt_one⟩
  have hint_beta : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2)) (Ioo 0 1) := by
    have hm : AEStronglyMeasurable (fun r : ℝ ↦ r ^ (1 - α) * (1 - r ^ 2) ^ (α / 2)) volume :=
      ((hidR.pow_const (1 - α)).mul (h1subSq.pow_const (α / 2))).aestronglyMeasurable
    refine hdom_base.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hle1 : (1 - r ^ 2) ^ (α / 2) ≤ 1 :=
      Real.rpow_le_one h1r2_pos.le (by nlinarith [hr.1]) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _)
      (Real.rpow_nonneg h1r2_pos.le _))]
    exact (mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg hr.1.le _)).trans_eq (mul_one _)
  have hint_main : IntegrableOn
      (fun r : ℝ ↦ (1 - (1 - r ^ 2) ^ (1 + α / 2)) * r ^ (-(1 + α))) (Ioo 0 1) := by
    have hm : AEStronglyMeasurable
        (fun r : ℝ ↦ (1 - (1 - r ^ 2) ^ (1 + α / 2)) * r ^ (-(1 + α))) volume :=
      ((measurable_const.sub (h1subSq.pow_const (1 + α / 2))).mul
        (hidR.pow_const (-(1 + α)))).aestronglyMeasurable
    refine (hdom_base.const_mul (2 + α)).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1r2_le : 1 - r ^ 2 ≤ 1 := by nlinarith [hr.1]
    have hpow2 : (1 - r ^ 2) ^ 2 ≤ (1 - r ^ 2) ^ (1 + α / 2) := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge h1r2_pos h1r2_le (by linarith : 1 + α / 2 ≤ 2)
      simpa only [Real.rpow_ofNat] using h1
    have hnum_nonneg : 0 ≤ 1 - (1 - r ^ 2) ^ (1 + α / 2) :=
      sub_nonneg.mpr (Real.rpow_le_one h1r2_pos.le h1r2_le (by linarith))
    have hnum_le : 1 - (1 - r ^ 2) ^ (1 + α / 2) ≤ (2 + α) * r ^ 2 := by nlinarith [sq_nonneg r]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnum_nonneg (Real.rpow_nonneg hr.1.le _))]
    calc (1 - (1 - r ^ 2) ^ (1 + α / 2)) * r ^ (-(1 + α))
        ≤ ((2 + α) * r ^ 2) * r ^ (-(1 + α)) :=
          mul_le_mul_of_nonneg_right hnum_le (Real.rpow_nonneg hr.1.le _)
      _ = (2 + α) * r ^ (1 - α) := by
          rw [mul_assoc, ← Real.rpow_natCast r 2, ← Real.rpow_add hr.1, Nat.cast_two]
          congr 2; ring
  have hint_f : IntegrableOn f (Ioo 0 1) := hint_main.sub (hint_beta.const_mul ((2 + α) / α))
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let v : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    dsimp only [Function.comp_apply, u]; push_cast; ring
  have hv_lim : Tendsto v atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - u n) atTop (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub hu_lim
    rwa [sub_zero] at h1
  have huv_sub : ∀ n : ℕ, Icc (u n) (v n) ⊆ Ioo 0 1 := by
    intro n r hr
    have hu_pos : 0 < u n := by dsimp only [u]; positivity
    have hv_lt : v n < 1 := by
      dsimp only [v]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    exact ⟨hu_pos.trans_le hr.1, hr.2.trans_lt hv_lt⟩
  have hseq_eq : ∀ n : ℕ, ∫ r in Ioo (u n) (v n), f r = F (v n) - F (u n) := by
    intro n
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn
    have hhalf : (1 : ℝ) / 2 ≤ 1 - 1 / 2 := by norm_num
    have huv : u n ≤ v n := by change 1 / ((n : ℝ) + 2) ≤ 1 - 1 / ((n : ℝ) + 2); linarith
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ ?_)
      (intervalIntegrable_iff_integrableOn_Ioc_of_le huv |>.mpr
        (hint_f.mono_set (Ioc_subset_Icc_self.trans (huv_sub n))))
    rw [uIcc_of_le huv] at hr
    exact hderiv r (huv_sub n hr)
  have hseq_lim : Tendsto (fun n : ℕ ↦ F (v n) - F (u n)) atTop (𝓝 (-(1 / α))) := by
    have hu_nhds : Tendsto u atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
        (Eventually.of_forall fun n ↦ by change 0 < 1 / ((n : ℝ) + 2); positivity)
    have hv_nhds : Tendsto v atTop (𝓝[<] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv_lim
        (Eventually.of_forall fun n ↦ by
          change 1 - 1 / ((n : ℝ) + 2) < 1
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
    have hsub := (hlim1.comp hv_nhds).sub (hlim0.comp hu_nhds)
    rwa [sub_zero] at hsub
  have hint_lim : Tendsto (fun n : ℕ ↦ ∫ r in Ioo (u n) (v n), f r) atTop
      (𝓝 (∫ r in Ioo (0 : ℝ) 1, f r)) := by
    have h_ind : ∀ n : ℕ, ∫ r in Ioo (u n) (v n), f r =
        ∫ r : ℝ, (Ioo (u n) (v n)).indicator f r := fun n ↦
      (integral_indicator measurableSet_Ioo).symm
    have hint_ind : Integrable ((Ioo (0 : ℝ) 1).indicator f) volume :=
      (integrableOn_iff_integrable_of_support_subset
        (support_indicator_subset (s := Ioo 0 1) (f := f))).mp
        (hint_f.indicator measurableSet_Ioo)
    rw [← integral_indicator measurableSet_Ioo]
    simp_rw [h_ind]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r ↦ ‖(Ioo (0 : ℝ) 1).indicator f r‖) ?_ ?_ hint_ind.norm ?_
    · exact Eventually.of_forall fun n ↦
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
          (hint_f.mono_set (Ioo_subset_Icc_self.trans (huv_sub n))).aestronglyMeasurable
    · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun r ↦ by
        by_cases hr : r ∈ Ioo (u n) (v n)
        · have hr01 : r ∈ Ioo (0 : ℝ) 1 := huv_sub n (Ioo_subset_Icc_self hr)
          simp [hr, hr01]
        · simp [hr]
    · refine Eventually.of_forall fun r ↦ ?_
      by_cases hr01 : r ∈ Ioo (0 : ℝ) 1
      · have hev : ∀ᶠ n : ℕ in atTop, (Ioo (u n) (v n)).indicator f r =
            (Ioo (0 : ℝ) 1).indicator f r := by
          filter_upwards [(hu_lim.eventually (gt_mem_nhds hr01.1)).and
            (hv_lim.eventually (lt_mem_nhds hr01.2))] with n ⟨hun, hvn⟩
          simp [hr01, hun, hvn]
        exact (tendsto_congr' hev).mpr tendsto_const_nhds
      · have hnot : ∀ n : ℕ, r ∉ Ioo (u n) (v n) := fun n hmem ↦
          hr01 (huv_sub n (Ioo_subset_Icc_self hmem))
        simp [hr01, hnot]
  have hftc : ∫ r in Ioo (0 : ℝ) 1, f r = -(1 / α) :=
    tendsto_nhds_unique hint_lim (hseq_lim.congr fun n ↦ (hseq_eq n).symm)
  rw [integral_sub hint_main (hint_beta.const_mul ((2 + α) / α)), integral_const_mul,
    integral_Ioo_rpow_one_sub_mul_one_sub_sq_half hα0 hα2] at hftc
  have hIoo1 : ∫ r in Ioo (0 : ℝ) 1, (1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) * r ^ (-(1 + α)) =
      -(1 / α) + ((2 + α) / (2 * α)) * (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2 + 1)) := by
    have hcongr : ∫ r in Ioo (0 : ℝ) 1, (1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) * r ^ (-(1 + α)) =
        ∫ r in Ioo (0 : ℝ) 1, (1 - (1 - r ^ 2) ^ (1 + α / 2)) * r ^ (-(1 + α)) :=
      setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        rw [max_eq_right (by nlinarith [hr.1, hr.2])]
    rw [hcongr]
    have hcoeff : (2 + α) / α * (1 / 2 * (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2 + 1))) =
        ((2 + α) / (2 * α)) * (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2 + 1)) := by ring
    linarith
  have hIoi1 : ∫ r in Ioi (1 : ℝ), (1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) * r ^ (-(1 + α)) =
      1 / α := by
    rw [← integral_Ioi_one_rpow_neg_one_sub hα0]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 1 < r) ↦ ?_
    rw [max_eq_left (by nlinarith), Real.zero_rpow (by linarith : 1 + α / 2 ≠ 0), sub_zero, one_mul]
  have hint_rad : IntegrableOn
      (fun r : ℝ ↦ (1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) * r ^ (-(1 + α))) (Ioi 0) := by
    have h1 : IntegrableOn
        (fun r : ℝ ↦ (1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) * r ^ (-(1 + α))) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      refine hint_main.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
      rw [max_eq_right (by nlinarith [hr.1, hr.2])]
    have h2 : IntegrableOn
        (fun r : ℝ ↦ (1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) * r ^ (-(1 + α))) (Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + α) < -1) zero_lt_one).congr_fun
        (fun r (hr : 1 < r) ↦ ?_) measurableSet_Ioi
      rw [max_eq_left (by nlinarith), Real.zero_rpow (by linarith : 1 + α / 2 ≠ 0), sub_zero,
        one_mul]
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h2
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_rad.mono_set Ioc_subset_Ioi_self) (hint_rad.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_eq_integral_Ioo, hIoo1, hIoi1]
  ring

/-- **Table 1 (`\label{tab:dyda}`, row 2) exact origin evaluation**: for any nontrivial
finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E` and
`0 < α < 2`,
`(-Δ)^{α / 2}((1 - ‖x‖²)_+^{1 + α / 2})(0) = 2^α Γ(α / 2 + 2) Γ((α + d) / 2) / Γ(d / 2)`. -/
theorem fracLaplacian_dydaRadial₁_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    fracLaplacian α (dydaRadial₁ (F := E) α) 0 =
      (2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
        Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hu_diff : ContDiffAt ℝ 2 (dydaRadial₁ (F := E) α) 0 :=
    contDiffOn_dydaRadial₁.contDiffAt (Metric.ball_mem_nhds 0 zero_lt_one)
  have hu_cont : Continuous (dydaRadial₁ (F := E) α) := continuous_dydaRadial₁ hα0
  have hu_bdd : Bornology.IsBounded (Set.range (dydaRadial₁ (F := E) α)) :=
    Metric.isBounded_of_bddAbove_of_bddBelow
      ⟨1, by rintro _ ⟨x, rfl⟩; exact (dydaRadial₁_mem_Icc hα0 x).2⟩
      ⟨0, by rintro _ ⟨x, rfl⟩; exact (dydaRadial₁_mem_Icc hα0 x).1⟩
  have hint := integrable_secondDiff_tempered (x := (0 : E)) (lam := 0) (α := α)
    hu_diff hu_cont.aestronglyMeasurable hu_bdd hα0 hα2 le_rfl
  simp only [zero_mul, Real.exp_zero, one_mul] at hint
  have hsd0 : ∀ h : E, secondDiff (dydaRadial₁ α) 0 h = 2 * (1 - dydaRadial₁ α h) := fun h ↦ by
    rw [secondDiff_def, zero_sub, zero_add]
    have hu0 : dydaRadial₁ α (0 : E) = 1 := by simp [dydaRadial₁, unitBallHardFactor_def]
    have huneg : dydaRadial₁ α (-h) = dydaRadial₁ α h := by
      simp [dydaRadial₁, unitBallHardFactor_def]
    rw [hu0, huneg]; ring
  set G : E → ℝ := fun h ↦ (1 - dydaRadial₁ α h) / ‖h‖ ^ ((d : ℝ) + α)
  have hG_meas : Measurable G :=
    (measurable_const.sub (hu_cont.measurable)).div (measurable_norm.pow_const _)
  have hG_nonneg : ∀ h : E, 0 ≤ G h := fun h ↦
    div_nonneg (sub_nonneg.mpr (dydaRadial₁_mem_Icc hα0 h).2)
      (Real.rpow_nonneg (norm_nonneg h) _)
  have hG_int : Integrable G volume := by
    have heq : (fun h : E ↦ secondDiff (dydaRadial₁ α) 0 h / ‖h‖ ^ ((d : ℝ) + α)) =
        fun h : E ↦ 2 * G h := by ext h; simp [G, hsd0 h]; ring
    rw [heq] at hint
    simpa [mul_inv_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using hint.const_mul (1 / 2 : ℝ)
  have hG_polar : ∫ h : E, G h =
      (volume : Measure E).toSphere.real Set.univ *
        ∫ r in Ioi (0 : ℝ), (1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) * r ^ (-(1 + α)) := by
    have hof := ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ hG_nonneg)
    have hlt : ∫⁻ h : E, ENNReal.ofReal (G h) =
        ∫⁻ _ : Metric.sphere (0 : E) 1,
          (∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal ((1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) * r ^ (-(1 + α))))
          ∂(volume : Measure E).toSphere := by
      rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hG_meas.ennreal_ofReal]
      refine lintegral_congr fun ξ ↦
        setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have hnorm : ‖r • (ξ : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.le]
      dsimp only [G]
      rw [dydaRadial₁, unitBallHardFactor_def, hnorm, ← Real.rpow_natCast r (d - 1),
        Nat.cast_sub hd, Nat.cast_one, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      congr 1
      calc r ^ ((d : ℝ) - 1) * ((1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) / r ^ ((d : ℝ) + α))
          = (1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) *
              (r ^ ((d : ℝ) - 1) / r ^ ((d : ℝ) + α)) := by ring
        _ = (1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) * r ^ (-(1 + α)) := by
              rw [← Real.rpow_sub hr, show (d : ℝ) - 1 - ((d : ℝ) + α) = -(1 + α) by ring]
    rw [hlt, lintegral_const, mul_comm] at hof
    set J := ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal ((1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) * r ^ (-(1 + α)))
    have hJ_top : J ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))]
        at hof
      exact ENNReal.ofReal_ne_top hof
    have hidR : Measurable (fun r : ℝ ↦ r) := measurable_id
    have hmaxSq : Measurable (fun r : ℝ ↦ max (0 : ℝ) (1 - r ^ 2)) :=
      (continuous_const.max (continuous_const.sub (continuous_id.pow 2))).measurable
    have hJ_eq : ∫ r in Ioi (0 : ℝ), (1 - (max 0 (1 - r ^ 2)) ^ (1 + α / 2)) * r ^ (-(1 + α)) =
        J.toReal := by
      refine integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_)
        (((measurable_const.sub (hmaxSq.pow_const (1 + α / 2))).mul
          (hidR.pow_const (-(1 + α)))).aestronglyMeasurable.restrict)
      have hmax_le : max (0 : ℝ) (1 - r ^ 2) ≤ 1 :=
        max_le zero_le_one (by nlinarith [sq_nonneg r])
      exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_one (le_max_left _ _) hmax_le (by linarith)))
        (Real.rpow_nonneg hr.le _)
    rw [hJ_eq]
    have htoReal := congrArg ENNReal.toReal hof
    dsimp only [Measure.real]
    rw [ENNReal.toReal_ofReal (integral_nonneg hG_nonneg), ENNReal.toReal_mul] at htoReal
    exact htoReal
  rw [fracLaplacian_def, temperedSingularIntegral_def]
  have hint_eq : (1 / 2 : ℝ) *
      ∫ h : E, secondDiff (dydaRadial₁ α) 0 h /
        (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((d : ℝ) + α)) = ∫ h : E, G h := by
    have hcongr : (fun h : E ↦ secondDiff (dydaRadial₁ α) 0 h /
          (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((d : ℝ) + α))) =
        fun h : E ↦ 2 * G h := by
      ext h; simp [G, hsd0 h]; ring
    rw [hcongr, integral_const_mul]; ring
  rw [hint_eq, hG_polar, integral_Ioi_one_sub_rpow_one_add_half_div hα0 hα2,
    fracLaplacianConst_eq_fractionalKernelConst d hα0 hα2,
    MeasureTheory.fractionalKernelConst_def, toSphere_real_univ_eq]
  have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hΓd : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ1 : Real.Gamma (1 - α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓα2 : Real.Gamma (α / 2 + 2) = (α / 2 + 1) * Real.Gamma (α / 2 + 1) := by
    rw [show α / 2 + 2 = (α / 2 + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hpow : (2 : ℝ) ^ α = 2 * (2 : ℝ) ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring]
    rw [Real.rpow_add two_pos, Real.rpow_one]
  set Gda := Real.Gamma (((d : ℝ) + α) / 2)
  have hGda : Gda = Real.Gamma ((α + (d : ℝ)) / 2) := by dsimp [Gda]; ring_nf
  calc α * (2 : ℝ) ^ (α - 1) * Gda / (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (1 - α / 2)) *
        (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
          (((2 + α) / (2 * α)) * (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2 + 1))))
      = (2 * (2 : ℝ) ^ (α - 1)) * ((α / 2 + 1) * Real.Gamma (α / 2 + 1)) * Gda /
          Real.Gamma ((d : ℝ) / 2) *
          ((α / α) * (Real.pi ^ ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) *
            (Real.Gamma (1 - α / 2) / Real.Gamma (1 - α / 2))) := by ring
    _ = (2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) * Real.Gamma ((α + (d : ℝ)) / 2) /
          Real.Gamma ((d : ℝ) / 2) := by
          rw [div_self hα0.ne', div_self hpi, div_self hΓ1, ← hpow, ← hΓα2, hGda]; ring

/-- Sign discrepancy in Table 1 (`\label{tab:dyda}`, row 2, line 431) at `x = 0`: under Eq. (11),
`fracLaplacian α (dydaRadial₁ α) 0 > 0`, whereas Table 1 row 2 writes its negation. -/
theorem fracLaplacian_dydaRadial₁_zero_ne_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    fracLaplacian α (dydaRadial₁ (F := E) α) 0 ≠
      -((2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
        Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) := by
  have hd : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h1 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < Real.Gamma (α / 2 + 2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  rw [fracLaplacian_dydaRadial₁_zero hα0 hα2]
  have hpos : 0 < (2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
      Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by positivity
  linarith

private lemma fracLaplacian_add_odd_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : ℝ) (u v : E → ℝ) (hv0 : v 0 = 0) (hv_odd : ∀ h : E, v (-h) = -v h) :
    fracLaplacian α (fun x ↦ u x + v x) 0 = fracLaplacian α u 0 := by
  rw [fracLaplacian_def, fracLaplacian_def, temperedSingularIntegral_def,
    temperedSingularIntegral_def]
  have hsd : ∀ h : E, secondDiff (fun x ↦ u x + v x) 0 h = secondDiff u 0 h := fun h ↦ by
    have hv_sd : secondDiff v 0 h = 0 := by
      rw [secondDiff_def, zero_sub, zero_add, hv0, hv_odd]; ring
    have hlin : secondDiff (fun x ↦ u x + v x) 0 h = secondDiff u 0 h + secondDiff v 0 h := by
      simp [secondDiff_def]; ring
    rw [hlin, hv_sd, add_zero]
  simp_rw [hsd]

/-- **Eq. (26) (`\label{tab:dyda}`, line 423) exact origin evaluation**: for every nontrivial
dimension `d ≥ 1` (`[NeZero d]`) and `0 < α < 2`,
`(-Δ)^{α / 2} u_exact(0) =
  c₁₀ * 2^α Γ(α / 2 + 1) Γ((α + d) / 2) / Γ(d / 2) +
  c₂₀ * 2^α Γ(α / 2 + 2) Γ((α + d) / 2) / Γ(d / 2)`. -/
theorem fracLaplacian_dydaAnisotropicExact_zero {d : ℕ} [NeZero d]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (c₁₀ : ℝ) (c₁ : Fin d → ℝ) (c₂₀ : ℝ) (c₂ : Fin d → ℝ) :
    fracLaplacian α (dydaAnisotropicExact α c₁₀ c₁ c₂₀ c₂) 0 =
      c₁₀ * ((2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
        Real.Gamma ((α + (d : ℝ)) / 2) / Real.Gamma ((d : ℝ) / 2)) +
      c₂₀ * ((2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
        Real.Gamma ((α + (d : ℝ)) / 2) / Real.Gamma ((d : ℝ) / 2)) := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hdecomp : dydaAnisotropicExact α c₁₀ c₁ c₂₀ c₂ =
      fun x ↦ (c₁₀ * dydaRadial₀ α x + c₂₀ * dydaRadial₁ α x) +
        ((∑ i : Fin d, c₁ i * dydaLinear₀ α i x) + (∑ i : Fin d, c₂ i * dydaLinear₁ α i x)) := by
    ext x
    simp only [dydaAnisotropicExact, dydaLinear₀, dydaLinear₁, mul_add, Finset.mul_sum]
    simp only [← mul_assoc]
    ring
  have hr0_diff : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ c₁₀ * dydaRadial₀ α x) 0 :=
    ((contDiffOn_dydaRadial₀ (n := 2)).contDiffAt (Metric.ball_mem_nhds 0 zero_lt_one)).const_smul
      c₁₀
  have hr0_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ c₁₀ * dydaRadial₀ α x) volume :=
    ((continuous_dydaRadial₀ hα0).const_smul c₁₀).aestronglyMeasurable
  have hr0_bdd : Bornology.IsBounded
      (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ c₁₀ * dydaRadial₀ α x) := by
    refine Metric.isBounded_of_bddAbove_of_bddBelow ⟨|c₁₀|, ?_⟩ ⟨-|c₁₀|, ?_⟩
    · rintro _ ⟨x, rfl⟩
      have h := dydaRadial₀_mem_Icc hα0 x
      have habs : |c₁₀ * dydaRadial₀ α x| ≤ |c₁₀| := by
        rw [abs_mul, abs_of_nonneg h.1]
        exact (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)).trans_eq (mul_one _)
      exact (abs_le.mp habs).2
    · rintro _ ⟨x, rfl⟩
      have h := dydaRadial₀_mem_Icc hα0 x
      have habs : |c₁₀ * dydaRadial₀ α x| ≤ |c₁₀| := by
        rw [abs_mul, abs_of_nonneg h.1]
        exact (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)).trans_eq (mul_one _)
      exact (abs_le.mp habs).1
  have hr1_diff : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ c₂₀ * dydaRadial₁ α x) 0 :=
    ((contDiffOn_dydaRadial₁ (n := 2)).contDiffAt (Metric.ball_mem_nhds 0 zero_lt_one)).const_smul
      c₂₀
  have hr1_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ c₂₀ * dydaRadial₁ α x) volume :=
    ((continuous_dydaRadial₁ hα0).const_smul c₂₀).aestronglyMeasurable
  have hr1_bdd : Bornology.IsBounded
      (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ c₂₀ * dydaRadial₁ α x) := by
    refine Metric.isBounded_of_bddAbove_of_bddBelow ⟨|c₂₀|, ?_⟩ ⟨-|c₂₀|, ?_⟩
    · rintro _ ⟨x, rfl⟩
      have h := dydaRadial₁_mem_Icc hα0 x
      have habs : |c₂₀ * dydaRadial₁ α x| ≤ |c₂₀| := by
        rw [abs_mul, abs_of_nonneg h.1]
        exact (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)).trans_eq (mul_one _)
      exact (abs_le.mp habs).2
    · rintro _ ⟨x, rfl⟩
      have h := dydaRadial₁_mem_Icc hα0 x
      have habs : |c₂₀ * dydaRadial₁ α x| ≤ |c₂₀| := by
        rw [abs_mul, abs_of_nonneg h.1]
        exact (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)).trans_eq (mul_one _)
      exact (abs_le.mp habs).1
  rw [hdecomp, fracLaplacian_add_odd_zero α _ _
      (by simp [dydaLinear₀, dydaLinear₁])
      (fun h ↦ by
        simp [dydaLinear₀, dydaLinear₁, dydaRadial₀_def, dydaRadial₁,
          unitBallHardFactor_def, mul_neg, Finset.sum_neg_distrib, add_comm]),
    fracLaplacian_add hr0_diff hr0_meas hr0_bdd hr1_diff hr1_meas hr1_bdd hα0 hα2,
    fracLaplacian_const_mul, fracLaplacian_const_mul,
    fracLaplacian_dydaRadial₀_zero hα0 hα2, fracLaplacian_dydaRadial₁_zero hα0 hα2, hd]

end DydaExactSolutions

end Papers.arxiv_2406_11708
