module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuo Aoki, Vincent Giovangigli, François
   Golse, Shingo Kosuge, "The Physisorbate-Layer Problem Arising in Kinetic Theory of
   Gas-Surface Interaction", arXiv:2404.09099v1, https://arxiv.org/abs/2404.09099v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09099.Existence
public import Papers.arxiv_2404_09099.ExponentialConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Concrete Physical Models and Intended-Domain Non-Vacuity

This module instantiates the standing structures `Potential` and `RelaxationTime` on the
explicit physical models used in Section 4.1 of Aoki, Giovangigli, Golse, and Kosuge
(arXiv:2404.09099):
- the Lennard-Jones (12, 6) potential `W(ζ) = 4 (ζ⁻¹² - ζ⁻⁶)` (eq. (58a) with `κ = 1`),
  having minimum `W_min = -1` at `ζ_min = 2^(1/6)`;
- the exponential relaxation time `τ(ζ) = exp(ζ)` (eq. (59b) with `κ_τ = σ = 1`),
  having total inverse relaxation integral `ℓ = 1`;
- the equilibrium Maxwellian boundary datum `F_∞(c_z) = 𝓜(c_z)` (Table 1, case (viii)),

and applies `thm_exist`, `thrm_exp_conv`, `lem_monoton`, and
`counterexample_thm_exist_discontinuous` to verify joint satisfiability of all hypotheses on a
genuine non-degenerate physical instance.

## Main declarations

- `lj126Potential`: `Potential` instance for the Lennard-Jones (12, 6) potential (`κ = 1`).
- `expRelaxationTime`: `RelaxationTime` instance for `τ(ζ) = exp(ζ)`.
- `lj126_exp_thm_exist`: instantiation of Theorem 1 on `(lj126Potential, expRelaxationTime)`.
- `lj126_exp_thrm_exp_conv`: instantiation of Theorem 2 on `(lj126Potential, expRelaxationTime)`.
- `lj126_exp_discontinuous_counterexample`: concrete counterexample for discontinuous `F_∞`.
-/

public section

namespace Papers.arxiv_2404_09099

open MeasureTheory Set Filter Topology Real

/-! ### Lennard-Jones (12, 6) Potential (eq. (58a), `κ = 1`) -/

/-- The dimensionless Lennard-Jones (12, 6) potential `W(ζ) = 4 (ζ⁻¹² - ζ⁻⁶)` (eq. (58a)). -/
noncomputable def lj126W (ζ : ℝ) : ℝ :=
  4 * (ζ ^ (-12 : ℤ) - ζ ^ (-6 : ℤ))

lemma lj126W_def (ζ : ℝ) : lj126W ζ = 4 * (ζ ^ (-12 : ℤ) - ζ ^ (-6 : ℤ)) := by rw [lj126W]

/-- Equilibrium minimum position `ζ_min = 2^(1/6)` of the Lennard-Jones (12, 6) potential. -/
noncomputable def lj126ζMin : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 6)

private lemma lj126ζMin_pos : 0 < lj126ζMin := by
  rw [lj126ζMin]; positivity

private lemma lj126ζMin_pow_six : lj126ζMin ^ (6 : ℕ) = 2 := by
  rw [lj126ζMin, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma lj126W_eq_inv_pow {ζ : ℝ} :
    lj126W ζ = 4 * ((ζ ^ (12 : ℕ))⁻¹ - (ζ ^ (6 : ℕ))⁻¹) := by
  rw [lj126W_def]
  simp [zpow_neg]

private lemma lj126W_deriv {ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt lj126W (24 * (ζ ^ (6 : ℕ) - 2) / ζ ^ (13 : ℕ)) ζ := by
  have hne : ζ ≠ 0 := hζ.ne'
  have hfun : lj126W = fun x => 4 * ((x ^ (12 : ℕ))⁻¹ - (x ^ (6 : ℕ))⁻¹) :=
    funext fun x => lj126W_eq_inv_pow
  rw [hfun]
  have hd12 : HasDerivAt (fun x : ℝ => (x ^ (12 : ℕ))⁻¹)
      (-(12 * ζ ^ (11 : ℕ)) / (ζ ^ (12 : ℕ)) ^ 2) ζ :=
    (hasDerivAt_pow 12 ζ).inv (pow_ne_zero 12 hne)
  have hd6 : HasDerivAt (fun x : ℝ => (x ^ (6 : ℕ))⁻¹)
      (-(6 * ζ ^ (5 : ℕ)) / (ζ ^ (6 : ℕ)) ^ 2) ζ :=
    (hasDerivAt_pow 6 ζ).inv (pow_ne_zero 6 hne)
  have h := (hd12.sub hd6).const_mul 4
  convert h using 1
  field_simp [hne]
  ring

private lemma lj126W_deriv2 {ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt (fun x => 24 * (x ^ (6 : ℕ) - 2) / x ^ (13 : ℕ))
      (24 * (26 - 7 * ζ ^ (6 : ℕ)) / ζ ^ (14 : ℕ)) ζ := by
  have hne : ζ ≠ 0 := hζ.ne'
  have hnum : HasDerivAt (fun x : ℝ => 24 * (x ^ (6 : ℕ) - 2)) (24 * (6 * ζ ^ (5 : ℕ))) ζ := by
    simpa using ((hasDerivAt_pow 6 ζ).sub_const 2).const_mul 24
  have hden : HasDerivAt (fun x : ℝ => x ^ (13 : ℕ)) (13 * ζ ^ (12 : ℕ)) ζ := by
    simpa using hasDerivAt_pow 13 ζ
  have h := hnum.div hden (pow_ne_zero 13 hne)
  convert h using 1
  field_simp [hne]
  ring

private lemma lj126W_contDiffOn : ContDiffOn ℝ 1 lj126W (Ioi 0) := by
  have hfun : lj126W = fun x => 4 * ((x ^ (12 : ℕ))⁻¹ - (x ^ (6 : ℕ))⁻¹) :=
    funext fun x => lj126W_eq_inv_pow
  rw [hfun]
  have h12 : ContDiffOn ℝ 1 (fun x : ℝ => (x ^ (12 : ℕ))⁻¹) (Ioi 0) :=
    (contDiffOn_id.pow 12).inv fun x hx => pow_ne_zero 12 (mem_Ioi.mp hx).ne'
  have h6 : ContDiffOn ℝ 1 (fun x : ℝ => (x ^ (6 : ℕ))⁻¹) (Ioi 0) :=
    (contDiffOn_id.pow 6).inv fun x hx => pow_ne_zero 6 (mem_Ioi.mp hx).ne'
  exact contDiffOn_const.mul (h12.sub h6)

private lemma lj126W_tendsto_zero : Tendsto lj126W (𝓝[>] 0) atTop := by
  have hfun : lj126W = fun x => 4 * (x ^ (6 : ℕ))⁻¹ * ((x ^ (6 : ℕ))⁻¹ - 1) := by
    ext x
    rw [lj126W_eq_inv_pow]
    have h12 : (x ^ (12 : ℕ))⁻¹ = (x ^ (6 : ℕ))⁻¹ * (x ^ (6 : ℕ))⁻¹ := by
      rw [← mul_inv, ← pow_add]
    rw [h12]; ring
  rw [hfun]
  have hpow : Tendsto (fun x : ℝ => x ^ (6 : ℕ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun x : ℝ => x ^ (6 : ℕ)) := continuous_pow 6
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact pow_pos hx 6
  have hinv : Tendsto (fun x : ℝ => (x ^ (6 : ℕ))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hpow
  have h1 : Tendsto (fun x : ℝ => 4 * (x ^ (6 : ℕ))⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) hinv
  have h2 : Tendsto (fun x : ℝ => (x ^ (6 : ℕ))⁻¹ - 1) (𝓝[>] 0) atTop :=
    hinv.atTop_add tendsto_const_nhds
  exact h1.atTop_mul_atTop₀ h2

private lemma lj126W_tendsto_atTop : Tendsto lj126W atTop (𝓝 0) := by
  have hfun : lj126W = fun x => 4 * ((x ^ (12 : ℕ))⁻¹ - (x ^ (6 : ℕ))⁻¹) :=
    funext fun x => lj126W_eq_inv_pow
  rw [hfun]
  have h12 : Tendsto (fun x : ℝ => (x ^ (12 : ℕ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  have h6 : Tendsto (fun x : ℝ => (x ^ (6 : ℕ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  simpa using tendsto_const_nhds.mul (h12.sub h6)

/-- Concrete `Potential` instance for the Lennard-Jones (12, 6) potential `4 (ζ⁻¹² - ζ⁻⁶)`
from Section 4.1 (eq. (58a) with `κ = 1`). -/
noncomputable def lj126Potential : Potential where
  W := lj126W
  ζMin := lj126ζMin
  ζMin_pos := lj126ζMin_pos
  WMin_neg := by
    rw [lj126W_eq_inv_pow]
    have h6 : lj126ζMin ^ (6 : ℕ) = 2 := lj126ζMin_pow_six
    have h12 : lj126ζMin ^ (12 : ℕ) = 4 := by
      rw [show (12 : ℕ) = 6 + 6 by rfl, pow_add, h6]; norm_num
    rw [h6, h12]; norm_num
  contDiffOn_W := lj126W_contDiffOn
  tendsto_zero := lj126W_tendsto_zero
  tendsto_atTop := lj126W_tendsto_atTop
  strictAntiOn_left := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 lj126ζMin)
      (lj126W_contDiffOn.continuousOn.mono Ioc_subset_Ioi_self) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [(lj126W_deriv hx.1).deriv]
    have h6 : x ^ (6 : ℕ) < 2 := by
      calc x ^ (6 : ℕ) < lj126ζMin ^ (6 : ℕ) :=
            pow_lt_pow_left₀ hx.2 hx.1.le (by norm_num)
        _ = 2 := lj126ζMin_pow_six
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos hx.1 13)
  strictMonoOn_right := by
    refine strictMonoOn_of_deriv_pos (convex_Ici lj126ζMin)
      (lj126W_contDiffOn.continuousOn.mono (fun x hx => lt_of_lt_of_le lj126ζMin_pos hx)) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans lj126ζMin_pos hx
    rw [(lj126W_deriv hx_pos).deriv]
    have h6 : 2 < x ^ (6 : ℕ) := by
      calc (2 : ℝ) = lj126ζMin ^ (6 : ℕ) := lj126ζMin_pow_six.symm
        _ < x ^ (6 : ℕ) := pow_lt_pow_left₀ hx lj126ζMin_pos.le (by norm_num)
    exact div_pos (by linarith) (pow_pos hx_pos 13)
  deriv_W_pos_right := fun ζ hζ => by
    have hζ_pos : 0 < ζ := lt_trans lj126ζMin_pos hζ
    rw [(lj126W_deriv hζ_pos).deriv]
    have h6 : 2 < ζ ^ (6 : ℕ) := by
      calc (2 : ℝ) = lj126ζMin ^ (6 : ℕ) := lj126ζMin_pow_six.symm
        _ < ζ ^ (6 : ℕ) := pow_lt_pow_left₀ hζ lj126ζMin_pos.le (by norm_num)
    exact div_pos (by linarith) (pow_pos hζ_pos 13)
  convexOn_left := by
    refine convexOn_of_deriv2_nonneg (convex_Ioc 0 lj126ζMin)
      (lj126W_contDiffOn.continuousOn.mono Ioc_subset_Ioi_self)
      ((lj126W_contDiffOn.differentiableOn one_ne_zero).mono
        (by rw [interior_Ioc]; exact Ioo_subset_Ioi_self)) ?_ ?_
    · rw [interior_Ioc]
      intro x hx
      have hloc : deriv lj126W =ᶠ[𝓝 x] fun t => 24 * (t ^ (6 : ℕ) - 2) / t ^ (13 : ℕ) := by
        filter_upwards [Ioi_mem_nhds hx.1] with t ht
        exact (lj126W_deriv ht).deriv
      exact ((lj126W_deriv2 hx.1).congr_of_eventuallyEq
        hloc).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hloc : deriv lj126W =ᶠ[𝓝 x] fun t => 24 * (t ^ (6 : ℕ) - 2) / t ^ (13 : ℕ) := by
        filter_upwards [Ioi_mem_nhds hx.1] with t ht
        exact (lj126W_deriv ht).deriv
      have hd2 := ((lj126W_deriv2 hx.1).congr_of_eventuallyEq hloc).deriv
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd2]
      have h6 : x ^ (6 : ℕ) ≤ 2 := by
        calc x ^ (6 : ℕ) ≤ lj126ζMin ^ (6 : ℕ) :=
              pow_le_pow_left₀ hx.1.le hx.2.le 6
          _ = 2 := lj126ζMin_pow_six
      exact div_nonneg (by linarith) (pow_nonneg hx.1.le 14)

lemma lj126Potential_WMin : lj126Potential.WMin = -1 := by
  rw [Potential.WMin_def]
  change lj126W lj126ζMin = -1
  rw [lj126W_eq_inv_pow]
  have h6 : lj126ζMin ^ (6 : ℕ) = 2 := lj126ζMin_pow_six
  have h12 : lj126ζMin ^ (12 : ℕ) = 4 := by
    rw [show (12 : ℕ) = 6 + 6 by rfl, pow_add, h6]; norm_num
  rw [h6, h12]; norm_num

/-! ### Exponential Relaxation Time (eq. (59b), `κ_τ = σ = 1`) -/

/-- Concrete `RelaxationTime` instance for the exponential relaxation time `τ(ζ) = exp(ζ)`
from Section 4.1 (eq. (59b) with `κ_τ = σ = 1`). -/
noncomputable def expRelaxationTime : RelaxationTime where
  τ := Real.exp
  τ_zero_pos := by simp
  continuousOn_τ := Real.continuous_exp.continuousOn
  monotoneOn_τ := fun _ _ _ _ h => Real.exp_le_exp.mpr h
  tendsto_atTop := Real.tendsto_exp_atTop
  integrableOn_inv := by
    have hfun : (fun s : ℝ => (Real.exp s)⁻¹) = fun s => Real.exp (-s) := by
      ext s; rw [Real.exp_neg]
    rw [hfun]
    exact integrableOn_exp_neg_Ioi 0

lemma expRelaxationTime_ℓ : expRelaxationTime.ℓ = 1 := by
  rw [RelaxationTime.ℓ_def]
  change ∫ s in Ioi (0 : ℝ), (Real.exp s)⁻¹ = 1
  have hfun : (fun s : ℝ => (Real.exp s)⁻¹) = fun s => Real.exp (-s) := by
    ext s; rw [Real.exp_neg]
  rw [hfun, integral_exp_neg_Ioi_zero]

/-! ### Joint Non-Vacuity Instantiations of Main Results -/

private lemma measurable_maxwellian1D : Measurable maxwellian1D := by
  have hfun : maxwellian1D = fun cz => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-cz ^ 2 / 2) :=
    funext maxwellian1D_def
  rw [hfun]
  exact measurable_const.mul (Real.continuous_exp.measurable.comp
    (((measurable_id.pow_const 2).neg).div_const 2))

private lemma continuousOn_maxwellian1D : ContinuousOn maxwellian1D (Iio 0) := by
  have hfun : maxwellian1D = fun cz => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-cz ^ 2 / 2) :=
    funext maxwellian1D_def
  rw [hfun]
  exact (continuous_const.mul (Real.continuous_exp.comp
    (((continuous_id.pow 2).neg).div_const 2))).continuousOn

/-- Non-vacuity check for Theorem 1 (`thm_exist`): on the Lennard-Jones (12, 6) potential,
exponential relaxation time `τ(ζ) = exp(ζ)`, and equilibrium wall-Maxwellian incoming datum
`F_∞(c_z) = 𝓜(c_z)` (Table 1, case (viii)), all hypotheses of `thm_exist` hold jointly. -/
theorem lj126_exp_thm_exist :
    ∃ F : ℝ → ℝ → ℝ,
      IsSolutionHS2 lj126Potential expRelaxationTime maxwellian1D F ∧
      (∃ C, ∀ ζ > 0, ∀ cz, 0 ≤ F ζ cz ∧ F ζ cz ≤ C * eqMaxwellian lj126Potential ζ cz) ∧
      (∀ cz > 0, ∃ L, Tendsto (fun ζ => F ζ cz) atTop (𝓝 L)) := by
  obtain ⟨F, hsol, hbdd, _, hlim⟩ := thm_exist lj126Potential expRelaxationTime (A := 1)
    one_pos measurable_maxwellian1D continuousOn_maxwellian1D fun cz _ => by
      rw [maxwellian1D_def, one_div]
      exact ⟨by positivity, le_rfl⟩
  exact ⟨F, hsol, hbdd, hlim⟩

/-- Non-vacuity check for Theorem 2 (`thrm_exp_conv`): on `(lj126Potential, expRelaxationTime)`
with `F_∞ = 𝓜`, the iteration scheme converges exponentially in weighted `L¹` with explicit
constant `A * ℓ * exp(|W_min|) = e` and contraction factor `0 < 𝓛 < 1`. -/
theorem lj126_exp_thrm_exp_conv :
    (0 < Lrate lj126Potential expRelaxationTime ∧ Lrate lj126Potential expRelaxationTime < 1) ∧
    (∀ k : ℕ,
      ∫ ζ in Ioi (0 : ℝ),
        |nLim lj126Potential expRelaxationTime maxwellian1D ζ -
          nIter lj126Potential expRelaxationTime maxwellian1D k ζ| /
          expRelaxationTime.τ ζ <
      Real.exp 1 * (Lrate lj126Potential expRelaxationTime) ^ k) := by
  have hFinf : ∀ ε > 0, 0 ≤ maxwellian1D (-Real.sqrt (2 * ε)) ∧
      maxwellian1D (-Real.sqrt (2 * ε)) ≤ 1 * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by
    intro ε hε
    rw [maxwellian1D_def, neg_sq, Real.sq_sqrt (by linarith)]
    have heq : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 * ε) / 2) =
        1 * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by ring_nf
    rw [heq]
    exact ⟨by positivity, le_rfl⟩
  have h := thrm_exp_conv lj126Potential expRelaxationTime measurable_maxwellian1D one_pos hFinf
  refine ⟨h.1, fun k => ?_⟩
  have hk := h.2.2.2.1 k
  rw [expRelaxationTime_ℓ, lj126Potential_WMin] at hk
  simpa using hk

/-- Concrete instantiation of the discontinuous-`F_∞` counterexample on the Lennard-Jones (12, 6)
potential and exponential relaxation time. -/
theorem lj126_exp_discontinuous_counterexample :
    let Finf_step : ℝ → ℝ := fun cz => if cz ≤ -1 then maxwellian1D cz else 0
    Measurable Finf_step ∧
    (∀ cz : ℝ, 0 ≤ Finf_step cz ∧
      Finf_step cz ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-cz ^ 2 / 2)) ∧
    ¬ ∃ F : ℝ → ℝ → ℝ, IsSolutionHS2 lj126Potential expRelaxationTime Finf_step F ∧
      ∃ C, ∀ ζ > 0, ∀ cz, |F ζ cz| ≤ C * eqMaxwellian lj126Potential ζ cz :=
  counterexample_thm_exist_discontinuous lj126Potential expRelaxationTime

end Papers.arxiv_2404_09099

end
