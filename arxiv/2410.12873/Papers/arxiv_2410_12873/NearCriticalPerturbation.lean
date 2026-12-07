module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugene Kogan, "The exact travelling wave
   solutions of a KPP equation", arXiv:2410.12873 (v8), https://arxiv.org/abs/2410.12873, DOI:
   https://doi.org/10.3390/sym1010000. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Near-Critical-Speed Perturbation Expansion (`n = 1`)

Formalizes Appendix D (Eqs. (71)–(76)) of Eugene Kogan, "The exact travelling
wave solutions of a KPP equation" (`arXiv:2410.12873v8`):

* The exact `O(δc)` linearization of `p p_u + (c₀ + δc) p = u (u - 1) (u + a)` around
  `p₀(u) = (1 / √2) u (u - 1)` (`Eq. (71)`), together with a counterexample exhibiting the
  missing factors of `√2` in `Eq. (72)`.
* Exact integrating-factor solution and boundary asymptotics both for the unamended `Eq. (72)`
  (`nearCriticalSol`, threshold `c₀ = 2`) and for the repaired `O(δc)` ODE
  `u (u - 1) p₁' + (2 u - 1 + √2 c₀) p₁ + √2 u (u - 1) = 0` (`nearCriticalSolCorr`, shifted
  threshold `√2 c₀ = 2`, i.e., `c₀ = √2`, corresponding to `a = 1 / 2`).
* Direct `O(δc^2)` Abel residual verification (`nearCriticalSolCorr_abel_residual`) connecting
  `nearCriticalSolCorr` back to `nearCritical_linearization_identity`.

## Main declarations

* `Papers.arxiv_2410_12873.nearCritical_linearization_identity`: exact `O(δc)` expansion around
  `p₀(u) = (1 / √2) u (u - 1)`.
* `Papers.arxiv_2410_12873.nearCritical_paper_ode_counterexample`: counterexample to the paper's
  omission of `√2` in `Eq. (72)`.
* `Papers.arxiv_2410_12873.nearCriticalIntegrand`,
  `Papers.arxiv_2410_12873.nearCriticalGeneral`, `Papers.arxiv_2410_12873.nearCriticalSol`,
  `Papers.arxiv_2410_12873.nearCriticalGeneralCorr`,
  `Papers.arxiv_2410_12873.nearCriticalSolCorr`: integrating-factor weight and solutions for
  unamended `Eq. (72)` and the repaired `√2`-corrected `O(δc)` ODE.
* `Papers.arxiv_2410_12873.hasDerivAt_nearCriticalSol`,
  `Papers.arxiv_2410_12873.hasDerivAt_nearCriticalSolCorr`,
  `Papers.arxiv_2410_12873.nearCriticalSolCorr_abel_residual`: ODE and `O(δc^2)` Abel-residual
  verifications on `(0, 1)`.
* `Papers.arxiv_2410_12873.tendsto_nearCriticalSol_div_one_sub`,
  `Papers.arxiv_2410_12873.tendsto_nearCriticalSol_div_self_of_two_lt`,
  `Papers.arxiv_2410_12873.tendsto_nearCriticalSol_div_rpow_of_lt_two`,
  `Papers.arxiv_2410_12873.tendsto_nearCriticalSolCorr_div_one_sub`,
  `Papers.arxiv_2410_12873.tendsto_nearCriticalSolCorr_div_self_of_sqrt_two_lt`,
  `Papers.arxiv_2410_12873.tendsto_nearCriticalSolCorr_div_rpow_of_lt_sqrt_two`: boundary
  asymptotics at `u → 1⁻` and `u → 0⁺` for both the unamended (`c₀ = 2`) and repaired
  (`√2 c₀ = 2`) thresholds.

## Source correspondence

* Appendix D (Eqs. (71)–(76), lines 590–640):
  `nearCritical_linearization_identity`, `nearCritical_paper_ode_counterexample`,
  `nearCriticalIntegrand`, `nearCriticalGeneral`, `nearCriticalSol`, `hasDerivAt_nearCriticalSol`,
  `tendsto_nearCriticalSol_div_one_sub`, `tendsto_nearCriticalSol_div_self_of_two_lt`,
  `tendsto_nearCriticalSol_div_rpow_of_lt_two`, `nearCriticalGeneralCorr`,
  `nearCriticalSolCorr`, `hasDerivAt_nearCriticalSolCorr`, `nearCriticalSolCorr_abel_residual`,
  `tendsto_nearCriticalSolCorr_div_one_sub`,
  `tendsto_nearCriticalSolCorr_div_self_of_sqrt_two_lt`,
  `tendsto_nearCriticalSolCorr_div_rpow_of_lt_sqrt_two`.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2410_12873

public section

/-- Exact `O(δc)` linearization identity for `n = 1` around `p₀(u) = (1 / √2) u (u - 1)`
(`Eq. (71)`): substituting `p(u) = p₀(u) + (δc / √2) p₁(u)` into
`p(u) p'(u) + (c₀ + δc) p(u) - u (u - 1) (u + a)` produces the exact linear operator
`(δc / 2) * (u (u - 1) p₁'(u) + (2 u - 1 + √2 c₀) p₁(u) + √2 u (u - 1))`. -/
theorem nearCritical_linearization_identity (a c₀ δc u p₁_val p₁_deriv : ℝ) :
    let p₀ := (1 / Real.sqrt 2) * u * (u - 1)
    let p₀' := (1 / Real.sqrt 2) * (2 * u - 1)
    let p := p₀ + (δc / Real.sqrt 2) * p₁_val
    let p' := p₀' + (δc / Real.sqrt 2) * p₁_deriv
    p * p' + (c₀ + δc) * p - u * (u - 1) * (u + a) =
      (p₀ * p₀' + c₀ * p₀ - u * (u - 1) * (u + a)) +
        (δc / 2) * (u * (u - 1) * p₁_deriv + (2 * u - 1 + Real.sqrt 2 * c₀) * p₁_val +
          Real.sqrt 2 * u * (u - 1)) +
        (δc ^ 2 / 2) * (p₁_val * p₁_deriv + Real.sqrt 2 * p₁_val) := by
  dsimp only
  set s := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  apply mul_left_cancel₀ (pow_ne_zero 2 hs_ne)
  have h1 : s * (1 / s * u * (u - 1) + δc / s * p₁_val) = u * (u - 1) + δc * p₁_val := by
    field_simp [hs_ne]
  have h2 : s * (1 / s * (2 * u - 1) + δc / s * p₁_deriv) = 2 * u - 1 + δc * p₁_deriv := by
    field_simp [hs_ne]
  have hL : s ^ 2 * ((1 / s * u * (u - 1) + δc / s * p₁_val) *
          (1 / s * (2 * u - 1) + δc / s * p₁_deriv) +
          (c₀ + δc) * (1 / s * u * (u - 1) + δc / s * p₁_val) - u * (u - 1) * (u + a)) =
      (u * (u - 1) + δc * p₁_val) * (2 * u - 1 + δc * p₁_deriv) +
        s * (c₀ + δc) * (u * (u - 1) + δc * p₁_val) - 2 * (u * (u - 1) * (u + a)) := by
    calc s ^ 2 * ((1 / s * u * (u - 1) + δc / s * p₁_val) *
            (1 / s * (2 * u - 1) + δc / s * p₁_deriv) +
            (c₀ + δc) * (1 / s * u * (u - 1) + δc / s * p₁_val) - u * (u - 1) * (u + a))
        = (s * (1 / s * u * (u - 1) + δc / s * p₁_val)) *
            (s * (1 / s * (2 * u - 1) + δc / s * p₁_deriv)) +
            s * (c₀ + δc) * (s * (1 / s * u * (u - 1) + δc / s * p₁_val)) -
            s ^ 2 * (u * (u - 1) * (u + a)) := by ring
      _ = (u * (u - 1) + δc * p₁_val) * (2 * u - 1 + δc * p₁_deriv) +
            s * (c₀ + δc) * (u * (u - 1) + δc * p₁_val) -
            2 * (u * (u - 1) * (u + a)) := by rw [h1, h2, hs2]
  have h3 : s ^ 2 * (1 / s * u * (u - 1) * (1 / s * (2 * u - 1))) =
      u * (u - 1) * (2 * u - 1) := by field_simp [hs_ne]
  have h4 : s ^ 2 * (c₀ * (1 / s * u * (u - 1))) = s * c₀ * (u * (u - 1)) := by
    field_simp [hs_ne]
  have hR : s ^ 2 * ((1 / s * u * (u - 1) * (1 / s * (2 * u - 1)) +
          c₀ * (1 / s * u * (u - 1)) - u * (u - 1) * (u + a)) +
        δc / 2 * (u * (u - 1) * p₁_deriv + (2 * u - 1 + s * c₀) * p₁_val + s * u * (u - 1)) +
        δc ^ 2 / 2 * (p₁_val * p₁_deriv + s * p₁_val)) =
      u * (u - 1) * (2 * u - 1) + s * c₀ * (u * (u - 1)) - 2 * (u * (u - 1) * (u + a)) +
        δc * (u * (u - 1) * p₁_deriv + (2 * u - 1 + s * c₀) * p₁_val + s * u * (u - 1)) +
        δc ^ 2 * (p₁_val * p₁_deriv + s * p₁_val) := by
    calc s ^ 2 * ((1 / s * u * (u - 1) * (1 / s * (2 * u - 1)) +
            c₀ * (1 / s * u * (u - 1)) - u * (u - 1) * (u + a)) +
          δc / 2 * (u * (u - 1) * p₁_deriv + (2 * u - 1 + s * c₀) * p₁_val + s * u * (u - 1)) +
          δc ^ 2 / 2 * (p₁_val * p₁_deriv + s * p₁_val))
        = s ^ 2 * (1 / s * u * (u - 1) * (1 / s * (2 * u - 1))) +
            s ^ 2 * (c₀ * (1 / s * u * (u - 1))) - s ^ 2 * (u * (u - 1) * (u + a)) +
            s ^ 2 * (δc / 2 * (u * (u - 1) * p₁_deriv + (2 * u - 1 + s * c₀) * p₁_val +
              s * u * (u - 1))) + s ^ 2 * (δc ^ 2 / 2 * (p₁_val * p₁_deriv + s * p₁_val)) := by
          ring
      _ = u * (u - 1) * (2 * u - 1) + s * c₀ * (u * (u - 1)) - 2 * (u * (u - 1) * (u + a)) +
            δc * (u * (u - 1) * p₁_deriv + (2 * u - 1 + s * c₀) * p₁_val + s * u * (u - 1)) +
            δc ^ 2 * (p₁_val * p₁_deriv + s * p₁_val) := by rw [h3, h4, hs2]; ring
  rw [hL, hR]
  ring

/-- Counterexample showing that `Eq. (72)` (`u (u - 1) p₁' + (2 u - 1 + c₀) p₁ + u (u - 1) = 0`)
differs by a factor of `√2` from the exact `O(δc)` coefficient
`u (u - 1) p₁' + (2 u - 1 + √2 c₀) p₁ + √2 u (u - 1) = 0` when `a = 1`, `c₀ = 1 / √2 + √2`,
`u = 1 / 2`, `p₁(1/2) = 1`, `p₁'(1/2) = 0`. -/
theorem nearCritical_paper_ode_counterexample :
    let a : ℝ := 1
    let c₀ : ℝ := 1 / Real.sqrt 2 + a * Real.sqrt 2
    let u : ℝ := 1 / 2
    let p₁_val : ℝ := 1
    let p₁_deriv : ℝ := 0
    u * (u - 1) * p₁_deriv + (2 * u - 1 + Real.sqrt 2 * c₀) * p₁_val +
        Real.sqrt 2 * u * (u - 1) ≠
      u * (u - 1) * p₁_deriv + (2 * u - 1 + c₀) * p₁_val + u * (u - 1) := by
  dsimp only
  set s := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_gt : 1 < s := by
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hs_ne : s ≠ 0 := by linarith
  intro h
  have hmul := congrArg (fun x ↦ 4 * s * x) h
  have hL : 4 * s * (1 / 2 * (1 / 2 - 1) * 0 + (2 * (1 / 2) - 1 + s * (1 / s + 1 * s)) * 1 +
      s * (1 / 2) * (1 / 2 - 1)) = 12 * s - 2 := by
    calc 4 * s * (1 / 2 * (1 / 2 - 1) * 0 + (2 * (1 / 2) - 1 + s * (1 / s + 1 * s)) * 1 +
          s * (1 / 2) * (1 / 2 - 1))
        = 4 * s * (s * (1 / s)) + 4 * s * (s * s) - s ^ 2 := by ring
      _ = 4 * s * 1 + 4 * s * 2 - 2 := by
          rw [mul_one_div_cancel hs_ne, show s * s = s ^ 2 by ring, hs2]
      _ = 12 * s - 2 := by ring
  have hR : 4 * s * (1 / 2 * (1 / 2 - 1) * 0 + (2 * (1 / 2) - 1 + (1 / s + 1 * s)) * 1 +
      1 / 2 * (1 / 2 - 1)) = 12 - s := by
    calc 4 * s * (1 / 2 * (1 / 2 - 1) * 0 + (2 * (1 / 2) - 1 + (1 / s + 1 * s)) * 1 +
          1 / 2 * (1 / 2 - 1))
        = 4 * (s * (1 / s)) + 4 * s ^ 2 - s := by ring
      _ = 4 * 1 + 4 * 2 - s := by rw [mul_one_div_cancel hs_ne, hs2]
      _ = 12 - s := by ring
  rw [hL, hR] at hmul
  nlinarith [hs2]

/-- Integrating factor weight `(1 - v)^{c₀ + 1} / v^{c₀ - 1}` appearing in the paper's
unamended `Eq. (75)` and `Eq. (76)` (with parameter `c₀` in place of `√2 c₀`). -/
noncomputable def nearCriticalIntegrand (c₀ v : ℝ) : ℝ :=
  (1 - v) ^ (c₀ + 1) / v ^ (c₀ - 1)

@[simp]
theorem nearCriticalIntegrand_apply (c₀ v : ℝ) :
    nearCriticalIntegrand c₀ v = (1 - v) ^ (c₀ + 1) / v ^ (c₀ - 1) := by
  unfold nearCriticalIntegrand
  rfl

/-- General solution `Eq. (75)` of the unamended `Eq. (72)` on `(0, 1)` with integration
constant `C` and reference point `1 / 2` (see `nearCriticalGeneralCorr` for the `√2`-corrected
`O(δc)` ODE). -/
noncomputable def nearCriticalGeneral (c₀ C u : ℝ) : ℝ :=
  (u ^ (c₀ - 1) / (1 - u) ^ (c₀ + 1)) * (C - ∫ v in (1 / 2 : ℝ)..u, nearCriticalIntegrand c₀ v)

@[simp]
theorem nearCriticalGeneral_apply (c₀ C u : ℝ) :
    nearCriticalGeneral c₀ C u =
      (u ^ (c₀ - 1) / (1 - u) ^ (c₀ + 1)) *
        (C - ∫ v in (1 / 2 : ℝ)..u, nearCriticalIntegrand c₀ v) := by
  unfold nearCriticalGeneral
  rfl

/-- Particular boundary-value solution `Eq. (76)` of the unamended `Eq. (72)` on `(0, 1)`
satisfying `p₁(1) = 0`:
`p₁(u) = (u^{c₀ - 1} / (1 - u)^{c₀ + 1}) ∫_u^1 ((1 - v)^{c₀ + 1} / v^{c₀ - 1}) dv`
(see `nearCriticalSolCorr` for the `√2`-corrected `O(δc)` solution). -/
noncomputable def nearCriticalSol (c₀ u : ℝ) : ℝ :=
  (u ^ (c₀ - 1) / (1 - u) ^ (c₀ + 1)) * ∫ v in u..1, nearCriticalIntegrand c₀ v

@[simp]
theorem nearCriticalSol_apply (c₀ u : ℝ) :
    nearCriticalSol c₀ u =
      (u ^ (c₀ - 1) / (1 - u) ^ (c₀ + 1)) * ∫ v in u..1, nearCriticalIntegrand c₀ v := by
  unfold nearCriticalSol
  rfl

private lemma continuousOn_nearCriticalIntegrand_Ioc {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ContinuousOn (nearCriticalIntegrand c₀) (Set.Ioc 0 1) := by
  intro v hv
  refine ContinuousAt.continuousWithinAt ?_
  unfold nearCriticalIntegrand
  refine ContinuousAt.div ?_ ?_ ?_
  · exact ((continuous_const.sub continuous_id).continuousAt).rpow_const
      (Or.inr (by linarith))
  · exact (continuous_id.continuousAt).rpow continuousAt_const (Or.inl (ne_of_gt hv.1))
  · exact ne_of_gt (Real.rpow_pos_of_pos hv.1 _)

private lemma hasDerivAt_nearCriticalFactor {c₀ u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun x ↦ x ^ (c₀ - 1) / (1 - x) ^ (c₀ + 1))
      (((c₀ - 1) * (1 - u) + (c₀ + 1) * u) * u ^ (c₀ - 2) / (1 - u) ^ (c₀ + 2)) u := by
  have h1u : 0 < 1 - u := by linarith
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ (c₀ - 1)) ((c₀ - 1) * u ^ (c₀ - 1 - 1)) u := by
    simpa using (hasDerivAt_id u).rpow_const (p := c₀ - 1) (Or.inl (ne_of_gt hu0))
  have hsub1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (c₀ + 1))
      ((-1) * (c₀ + 1) * (1 - u) ^ (c₀ + 1 - 1)) u :=
    hsub1.rpow_const (p := c₀ + 1) (Or.inl (ne_of_gt h1u))
  have hquot := hnum.div hden (ne_of_gt (Real.rpow_pos_of_pos h1u _))
  convert hquot using 1
  have hu_pow : u ^ (c₀ - 1) = u * u ^ (c₀ - 2) := by
    rw [show c₀ - 1 = 1 + (c₀ - 2) by ring, Real.rpow_add hu0, Real.rpow_one]
  have h1u_pow1 : (1 - u) ^ (c₀ + 1) = (1 - u) * (1 - u) ^ c₀ := by
    rw [show c₀ + 1 = 1 + c₀ by ring, Real.rpow_add h1u, Real.rpow_one]
  have h1u_pow2 : (1 - u) ^ (c₀ + 2) = (1 - u) ^ 2 * (1 - u) ^ c₀ := by
    rw [show c₀ + 2 = 2 + c₀ by ring, Real.rpow_add h1u, Real.rpow_two]
  have hsub_a : c₀ - 1 - 1 = c₀ - 2 := by ring
  have hsub_b : c₀ + 1 - 1 = c₀ := by ring
  rw [hsub_a, hsub_b, hu_pow, h1u_pow1, h1u_pow2]
  have hp1 : u ^ (c₀ - 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu0 _)
  have hp2 : (1 - u) ^ c₀ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1u _)
  field_simp [hp1, hp2, ne_of_gt h1u]
  ring

private lemma hasDerivAt_nearCritical_tail {c₀ u : ℝ} (hc₀ : 0 < c₀) (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun x ↦ ∫ v in x..1, nearCriticalIntegrand c₀ v)
      (-nearCriticalIntegrand c₀ u) u := by
  let a : ℝ := u / 2
  let b : ℝ := (u + 1) / 2
  have hau : a < u := by dsimp [a]; linarith
  have hub : u < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hab : a ≤ b := le_of_lt (lt_trans hau hub)
  have hcont_Ioc := continuousOn_nearCriticalIntegrand_Ioc hc₀
  have hcont_ab : ContinuousOn (nearCriticalIntegrand c₀) (Set.Icc a b) :=
    hcont_Ioc.mono fun x hx ↦ ⟨by dsimp [a] at hx; linarith [hx.1], by linarith [hx.2]⟩
  have hcont_at : ContinuousAt (nearCriticalIntegrand c₀) u :=
    hcont_ab.continuousAt (Icc_mem_nhds hau hub)
  have hsub_ub : Set.uIcc u b ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (le_of_lt hub)]
    exact Set.Icc_subset_Icc (le_of_lt hau) le_rfl
  have hint_deriv : HasDerivAt (fun x ↦ ∫ v in x..b, nearCriticalIntegrand c₀ v)
      (-nearCriticalIntegrand c₀ u) u :=
    intervalIntegral.integral_hasDerivAt_left
      ((hcont_ab.intervalIntegrable_of_Icc hab).mono_set hsub_ub)
      ((hcont_ab.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u ⟨hau, hub⟩)
      hcont_at
  have hconst := hint_deriv.add_const (∫ v in b..1, nearCriticalIntegrand c₀ v)
  refine hconst.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hau hub] with x hx
  have hcont_x1 : ContinuousOn (nearCriticalIntegrand c₀) (Set.Icc x 1) :=
    hcont_Ioc.mono fun t ht ↦ ⟨by dsimp [a] at hx; linarith [hx.1, ht.1], ht.2⟩
  have hx1 : x ≤ 1 := by linarith [hx.2]
  have hint_x1 := hcont_x1.intervalIntegrable_of_Icc (μ := volume) hx1
  have hxb : Set.uIcc x b ⊆ Set.uIcc x 1 := by
    rw [Set.uIcc_of_le hx1, Set.uIcc_of_le (le_of_lt hx.2)]
    exact Set.Icc_subset_Icc le_rfl (le_of_lt hb1)
  have hb1_sub : Set.uIcc b 1 ⊆ Set.uIcc x 1 := by
    rw [Set.uIcc_of_le hx1, Set.uIcc_of_le (le_of_lt hb1)]
    exact Set.Icc_subset_Icc (le_of_lt hx.2) le_rfl
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hint_x1.mono_set hxb) (hint_x1.mono_set hb1_sub)).symm

/-- For every `c₀ > 0` and `u ∈ (0, 1)`, `nearCriticalSol c₀` is differentiable at `u` and
satisfies the unamended `Eq. (72)`: `u (u - 1) p₁'(u) + (2 u - 1 + c₀) p₁(u) + u (u - 1) = 0`
(see `hasDerivAt_nearCriticalSolCorr` for the `√2`-corrected `O(δc)` ODE). -/
theorem hasDerivAt_nearCriticalSol {c₀ : ℝ} (hc₀ : 0 < c₀) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    DifferentiableAt ℝ (nearCriticalSol c₀) u ∧
      u * (u - 1) * deriv (nearCriticalSol c₀) u +
        (2 * u - 1 + c₀) * nearCriticalSol c₀ u + u * (u - 1) = 0 := by
  have h1u : 0 < 1 - u := by linarith
  have hprod : HasDerivAt (nearCriticalSol c₀)
      ((((c₀ - 1) * (1 - u) + (c₀ + 1) * u) * u ^ (c₀ - 2) / (1 - u) ^ (c₀ + 2)) *
          (∫ v in u..1, nearCriticalIntegrand c₀ v) +
        (u ^ (c₀ - 1) / (1 - u) ^ (c₀ + 1)) * (-nearCriticalIntegrand c₀ u)) u := by
    unfold nearCriticalSol
    exact (hasDerivAt_nearCriticalFactor (c₀ := c₀) hu0 hu1).mul
      (hasDerivAt_nearCritical_tail hc₀ hu0 hu1)
  refine ⟨hprod.differentiableAt, ?_⟩
  rw [hprod.deriv, nearCriticalSol_apply]
  have hu_pow1 : u ^ (c₀ - 1) = u * u ^ (c₀ - 2) := by
    rw [show c₀ - 1 = 1 + (c₀ - 2) by ring, Real.rpow_add hu0, Real.rpow_one]
  have h1u_pow1 : (1 - u) ^ (c₀ + 1) = (1 - u) * (1 - u) ^ c₀ := by
    rw [show c₀ + 1 = 1 + c₀ by ring, Real.rpow_add h1u, Real.rpow_one]
  have h1u_pow2 : (1 - u) ^ (c₀ + 2) = (1 - u) ^ 2 * (1 - u) ^ c₀ := by
    rw [show c₀ + 2 = 2 + c₀ by ring, Real.rpow_add h1u, Real.rpow_two]
  rw [nearCriticalIntegrand_apply, hu_pow1, h1u_pow1, h1u_pow2]
  have hp1 : u ^ (c₀ - 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu0 _)
  have hp2 : (1 - u) ^ c₀ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1u _)
  field_simp [hp1, hp2, ne_of_gt h1u]
  ring

/-- Boundary asymptotic at `u → 1⁻` for the unamended `Eq. (76)` (line 632): for `c₀ > 0`,
`p₁(u) / (1 - u) → 1 / (c₀ + 2)` as `u → 1⁻` (see `tendsto_nearCriticalSolCorr_div_one_sub`
for the `√2`-corrected limit `√2 / (√2 c₀ + 2)`). -/
theorem tendsto_nearCriticalSol_div_one_sub {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun u ↦ nearCriticalSol c₀ u / (1 - u)) (𝓝[<] 1) (𝓝 (1 / (c₀ + 2))) := by
  have hc2 : 0 < c₀ + 2 := by linarith
  have hcont_Ioc := continuousOn_nearCriticalIntegrand_Ioc hc₀
  let num : ℝ → ℝ := fun u ↦ ∫ v in u..1, nearCriticalIntegrand c₀ v
  let den : ℝ → ℝ := fun u ↦ (1 - u) ^ (c₀ + 2)
  have hnum_deriv : ∀ᶠ u in 𝓝[<] (1 : ℝ), HasDerivAt num (-nearCriticalIntegrand c₀ u) u := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with u hu
    exact hasDerivAt_nearCritical_tail hc₀ hu.1 hu.2
  have hden_deriv : ∀ᶠ u in 𝓝[<] (1 : ℝ),
      HasDerivAt den (-(c₀ + 2) * (1 - u) ^ (c₀ + 1)) u := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with u hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hsub1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hraw := hsub1.rpow_const (p := c₀ + 2) (Or.inl (ne_of_gt h1u))
    convert hraw using 1
    rw [show c₀ + 2 - 1 = c₀ + 1 by ring]
    ring
  have hden_ne : ∀ᶠ u in 𝓝[<] (1 : ℝ), -(c₀ + 2) * (1 - u) ^ (c₀ + 1) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with u hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    exact mul_ne_zero (by linarith) (ne_of_gt (Real.rpow_pos_of_pos h1u _))
  have hnum_lim : Tendsto num (𝓝[<] 1) (𝓝 0) := by
    have hcont_half : ContinuousOn (nearCriticalIntegrand c₀) (Set.Icc (1 / 2) 1) :=
      hcont_Ioc.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    have hint_cont : ContinuousOn (fun u ↦ ∫ v in (1 / 2 : ℝ)..u, nearCriticalIntegrand c₀ v)
        (Set.Icc (1 / 2) 1) := by
      rw [← Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      exact intervalIntegral.continuousOn_primitive_interval'
        (hcont_half.intervalIntegrable_of_Icc (by norm_num)) Set.left_mem_uIcc
    have hlim1 : Tendsto
        (fun u ↦ (∫ v in (1 / 2 : ℝ)..1, nearCriticalIntegrand c₀ v) -
          ∫ v in (1 / 2 : ℝ)..u, nearCriticalIntegrand c₀ v)
        (𝓝[<] 1) (𝓝 0) := by
      have hc1 : ContinuousWithinAt
          (fun u ↦ ∫ v in (1 / 2 : ℝ)..u, nearCriticalIntegrand c₀ v) (Set.Icc (1 / 2) 1) 1 :=
        hint_cont 1 ⟨by norm_num, le_rfl⟩
      have hmono : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc (1 / 2) 1] 1 := by
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
        exact ⟨le_of_lt hu.1, le_of_lt hu.2⟩
      have hsub := tendsto_const_nhds
        (x := ∫ v in (1 / 2 : ℝ)..1, nearCriticalIntegrand c₀ v) |>.sub
        (hc1.tendsto.mono_left hmono)
      simpa [sub_self] using hsub
    refine hlim1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
    have hint := hcont_half.intervalIntegrable_of_Icc (μ := volume) (by norm_num)
    have h1 : Set.uIcc (1 / 2) u ⊆ Set.uIcc (1 / 2) 1 := by
      rw [Set.uIcc_of_le (le_of_lt hu.1), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc le_rfl (le_of_lt hu.2)
    have h2 : Set.uIcc u 1 ⊆ Set.uIcc (1 / 2) 1 := by
      rw [Set.uIcc_of_le (le_of_lt hu.2), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (le_of_lt hu.1) le_rfl
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set h1) (hint.mono_set h2)
    dsimp [num]
    linarith
  have hden_lim : Tendsto den (𝓝[<] 1) (𝓝 0) := by
    have h0 : ((1 : ℝ) - 1) ^ (c₀ + 2) = 0 := by
      rw [sub_self, Real.zero_rpow (ne_of_gt hc2)]
    rw [← h0]
    exact (((continuous_const.sub continuous_id).continuousAt).rpow_const
      (Or.inr (le_of_lt hc2))).tendsto.mono_left nhdsWithin_le_nhds
  have hratio_deriv : Tendsto
      (fun u ↦ -nearCriticalIntegrand c₀ u / (-(c₀ + 2) * (1 - u) ^ (c₀ + 1)))
      (𝓝[<] 1) (𝓝 (1 / (c₀ + 2))) := by
    have hpow : Tendsto (fun u : ℝ ↦ (u ^ (c₀ - 1))⁻¹ / (c₀ + 2)) (𝓝[<] 1) (𝓝 (1 / (c₀ + 2))) := by
      have h1 : (((1 : ℝ) ^ (c₀ - 1))⁻¹ / (c₀ + 2)) = 1 / (c₀ + 2) := by simp
      rw [← h1]
      refine Tendsto.div_const (Tendsto.inv₀ ?_ (by simp)) _
      have ht := ((continuous_id.continuousAt).rpow_const (p := c₀ - 1)
        (Or.inl (by norm_num : (1 : ℝ) ≠ 0))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa using ht
    refine hpow.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with u hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hp : (1 - u) ^ (c₀ + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1u _)
    have hp_u : u ^ (c₀ - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu.1 _)
    rw [nearCriticalIntegrand_apply]
    field_simp [hp, hp_u, ne_of_gt hc2]
  have hlhop := HasDerivAt.lhopital_zero_nhdsLT hnum_deriv hden_deriv hden_ne
    hnum_lim hden_lim hratio_deriv
  have hfac_lim : Tendsto (fun u : ℝ ↦ u ^ (c₀ - 1)) (𝓝[<] 1) (𝓝 1) := by
    have ht := ((continuous_id.continuousAt).rpow_const (p := c₀ - 1)
      (Or.inl (by norm_num : (1 : ℝ) ≠ 0))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using ht
  have hprod_lim := hfac_lim.mul hlhop
  rw [one_mul] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with u hu
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have h1u_pow : (1 - u) ^ (c₀ + 2) = (1 - u) ^ (c₀ + 1) * (1 - u) := by
    rw [show c₀ + 2 = (c₀ + 1) + 1 by ring, Real.rpow_add h1u, Real.rpow_one]
  dsimp [num, den]
  rw [nearCriticalSol_apply, h1u_pow]
  have hp : (1 - u) ^ (c₀ + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1u _)
  field_simp [hp, ne_of_gt h1u]

/-- Boundary asymptotic at `u → 0⁺` for the unamended `Eq. (76)` (lines 632–634) when `c₀ > 2`:
`p₁(u) / u → 1 / (c₀ - 2)` as `u → 0⁺` (see
`tendsto_nearCriticalSolCorr_div_self_of_sqrt_two_lt` for the shifted threshold `√2 c₀ > 2`). -/
theorem tendsto_nearCriticalSol_div_self_of_two_lt {c₀ : ℝ} (hc₀ : 2 < c₀) :
    Tendsto (fun u ↦ nearCriticalSol c₀ u / u) (𝓝[>] 0) (𝓝 (1 / (c₀ - 2))) := by
  have hc0_pos : 0 < c₀ := by linarith
  have hc2 : 0 < c₀ - 2 := by linarith
  have hc_ne : c₀ - 2 ≠ 0 := ne_of_gt hc2
  have hcont_Ioc := continuousOn_nearCriticalIntegrand_Ioc hc0_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose δ ∈ (0, 1) so that 1 - ε' ≤ (1 - v)^{c₀ + 1} ≤ 1 on (0, δ], with ε' > 0 small enough.
  let ε' : ℝ := min (1 / 2) (ε * (c₀ - 2) / 3)
  have hε'_pos : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hcont_w : ContinuousAt (fun v : ℝ ↦ (1 - v) ^ (c₀ + 1)) 0 :=
    ((continuous_const.sub continuous_id).continuousAt).rpow_const
      (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_w ε' hε'_pos
  let δ : ℝ := min (1 / 2) (δ₀ / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_bound : ∀ v ∈ Set.Ioc 0 δ, 1 - ε' ≤ (1 - v) ^ (c₀ + 1) ∧ (1 - v) ^ (c₀ + 1) ≤ 1 := by
    intro v hv
    have hv_dist : dist v 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hv.1]
      exact lt_of_le_of_lt hv.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hclose := hδ₀ hv_dist
    rw [sub_zero, Real.one_rpow, Real.dist_eq] at hclose
    have h1v : 0 ≤ 1 - v := by linarith [hv.2, hδ1]
    exact ⟨by linarith [(abs_lt.mp hclose).1],
      Real.rpow_le_one h1v (by linarith [hv.1]) (by linarith)⟩
  let C_tail : ℝ := ∫ v in δ..1, nearCriticalIntegrand c₀ v
  have hfac_lim : Tendsto (fun u : ℝ ↦ ((1 - u) ^ (c₀ + 1))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hinv_cont : ContinuousAt (fun v : ℝ ↦ ((1 - v) ^ (c₀ + 1))⁻¹) 0 :=
      ContinuousAt.inv₀ hcont_w (by norm_num : (1 - (0 : ℝ)) ^ (c₀ + 1) ≠ 0)
    have hraw := hinv_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using hraw
  have hu_pow_lim : Tendsto (fun u : ℝ ↦ u ^ (c₀ - 2)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (c₀ - 2) = 0 := Real.zero_rpow hc_ne
    conv_rhs => rw [← h0]
    exact (continuous_id.continuousAt.rpow_const (Or.inr (le_of_lt hc2))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hrem_lim : Tendsto (fun u : ℝ ↦
      ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) * (C_tail - δ ^ (2 - c₀) / (c₀ - 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : (1 : ℝ) * 0 * (C_tail - δ ^ (2 - c₀) / (c₀ - 2)) = 0 := by ring
    conv_rhs => rw [← h0]
    exact ((hfac_lim.mul hu_pow_lim).mul_const _)
  have hmain_lim : Tendsto (fun u : ℝ ↦ ((1 - u) ^ (c₀ + 1))⁻¹ / (c₀ - 2)) (𝓝[>] 0)
      (𝓝 (1 / (c₀ - 2))) := hfac_lim.div_const (c₀ - 2)
  have hcomb_lim : Tendsto (fun u : ℝ ↦
      ((1 - u) ^ (c₀ + 1))⁻¹ / (c₀ - 2) +
        ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) * (C_tail - δ ^ (2 - c₀) / (c₀ - 2)))
      (𝓝[>] 0) (𝓝 (1 / (c₀ - 2))) := by
    simpa using hmain_lim.add hrem_lim
  have hcomb_ev : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      dist (((1 - u) ^ (c₀ + 1))⁻¹ / (c₀ - 2) +
        ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) * (C_tail - δ ^ (2 - c₀) / (c₀ - 2)))
        (1 / (c₀ - 2)) < ε / 3 :=
    (Metric.tendsto_nhds.mp hcomb_lim) (ε / 3) (by positivity)
  have hfac_ev : ∀ᶠ u in 𝓝[>] (0 : ℝ), ((1 - u) ^ (c₀ + 1))⁻¹ < 2 := by
    have h2 : (1 : ℝ) < 2 := by norm_num
    exact hfac_lim (gt_mem_nhds h2)
  have hu_delta_ev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioo 0 δ :=
    Ioo_mem_nhdsGT hδ0
  filter_upwards [hcomb_ev, hfac_ev, hu_delta_ev] with u hcomb hfac2 hu
  have hu0 : 0 < u := hu.1
  have huδ : u < δ := hu.2
  have hu1 : u < 1 := lt_trans huδ hδ1
  have h1u : 0 < 1 - u := by linarith
  have hp1 : (1 - u) ^ (c₀ + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1u _)
  have hcont_u1 : ContinuousOn (nearCriticalIntegrand c₀) (Set.Icc u 1) :=
    hcont_Ioc.mono fun x hx ↦ ⟨lt_of_lt_of_le hu0 hx.1, hx.2⟩
  have hint_u1 := hcont_u1.intervalIntegrable_of_Icc (μ := volume) (le_of_lt hu1)
  have hsub_uδ : Set.uIcc u δ ⊆ Set.uIcc u 1 := by
    rw [Set.uIcc_of_le (le_of_lt hu1), Set.uIcc_of_le (le_of_lt huδ)]
    exact Set.Icc_subset_Icc le_rfl (le_of_lt hδ1)
  have hsub_δ1 : Set.uIcc δ 1 ⊆ Set.uIcc u 1 := by
    rw [Set.uIcc_of_le (le_of_lt hu1), Set.uIcc_of_le (le_of_lt hδ1)]
    exact Set.Icc_subset_Icc (le_of_lt huδ) le_rfl
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hint_u1.mono_set hsub_uδ) (hint_u1.mono_set hsub_δ1)).symm
  have hcont_pow : ContinuousOn (fun v : ℝ ↦ v ^ (1 - c₀)) (Set.Icc u δ) := fun v hv ↦
    (continuous_id.continuousAt.rpow_const
      (Or.inl (ne_of_gt (lt_of_lt_of_le hu0 hv.1)))).continuousWithinAt
  have hint_pow : IntervalIntegrable (fun v : ℝ ↦ v ^ (1 - c₀)) volume u δ :=
    hcont_pow.intervalIntegrable_of_Icc (μ := volume) (le_of_lt huδ)
  have hrpow_int : ∫ v in u..δ, v ^ (1 - c₀) = (u ^ (2 - c₀) - δ ^ (2 - c₀)) / (c₀ - 2) := by
    have hprim : ∀ v ∈ Set.uIcc u δ,
        HasDerivAt (fun x : ℝ ↦ x ^ (2 - c₀) / (2 - c₀)) (v ^ (1 - c₀)) v := by
      intro v hv
      rw [Set.uIcc_of_le (le_of_lt huδ)] at hv
      have hv0 : 0 < v := lt_of_lt_of_le hu0 hv.1
      have h2c : 2 - c₀ ≠ 0 := by linarith
      have hraw := ((hasDerivAt_id v).rpow_const (p := 2 - c₀) (Or.inl (ne_of_gt hv0))).div_const
        (2 - c₀)
      convert hraw using 1
      · rfl
      · have hexp : 2 - c₀ - 1 = 1 - c₀ := by ring
        rw [hexp]
        dsimp only [id_eq]
        field_simp [h2c]
    have h2c : 2 - c₀ ≠ 0 := by linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_pow]
    field_simp [hc_ne, h2c]
    ring
  have hint_low : (1 - ε') * ∫ v in u..δ, v ^ (1 - c₀) ≤
      ∫ v in u..δ, nearCriticalIntegrand c₀ v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (le_of_lt huδ) (hint_pow.const_mul (1 - ε'))
      (hint_u1.mono_set hsub_uδ) fun v hv ↦ ?_
    have hv0 : 0 < v := lt_of_lt_of_le hu0 hv.1
    have hb := (hδ_bound v ⟨hv0, hv.2⟩).1
    rw [nearCriticalIntegrand_apply, show 1 - c₀ = -(c₀ - 1) by ring, Real.rpow_neg (le_of_lt hv0),
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hb (Real.rpow_nonneg (le_of_lt hv0) _)
  have hint_high : ∫ v in u..δ, nearCriticalIntegrand c₀ v ≤ ∫ v in u..δ, v ^ (1 - c₀) := by
    refine intervalIntegral.integral_mono_on (le_of_lt huδ) (hint_u1.mono_set hsub_uδ) hint_pow
      fun v hv ↦ ?_
    have hv0 : 0 < v := lt_of_lt_of_le hu0 hv.1
    have hb := (hδ_bound v ⟨hv0, hv.2⟩).2
    rw [nearCriticalIntegrand_apply, show 1 - c₀ = -(c₀ - 1) by ring, Real.rpow_neg (le_of_lt hv0),
      ← one_div]
    exact div_le_div_of_nonneg_right hb (Real.rpow_nonneg (le_of_lt hv0) _)
  have hu_factor : u ^ (c₀ - 1) / u = u ^ (c₀ - 2) := by
    rw [show c₀ - 1 = 1 + (c₀ - 2) by ring, Real.rpow_add hu0, Real.rpow_one,
      mul_div_cancel_left₀ _ (ne_of_gt hu0)]
  have hu_pow_cancel : u ^ (c₀ - 2) * u ^ (2 - c₀) = 1 := by
    rw [← Real.rpow_add hu0, show (c₀ - 2) + (2 - c₀) = 0 by ring, Real.rpow_zero]
  have hsol_eq : nearCriticalSol c₀ u / u =
      ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) *
        ((∫ v in u..δ, nearCriticalIntegrand c₀ v) + C_tail) := by
    rw [nearCriticalSol_apply, hsplit]
    dsimp [C_tail]
    calc u ^ (c₀ - 1) / (1 - u) ^ (c₀ + 1) *
            ((∫ v in u..δ, nearCriticalIntegrand c₀ v) +
              ∫ v in δ..1, nearCriticalIntegrand c₀ v) / u
        = ((1 - u) ^ (c₀ + 1))⁻¹ * (u ^ (c₀ - 1) / u) *
            ((∫ v in u..δ, nearCriticalIntegrand c₀ v) +
              ∫ v in δ..1, nearCriticalIntegrand c₀ v) := by
          field_simp [hp1, ne_of_gt hu0]
      _ = ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) *
            ((∫ v in u..δ, nearCriticalIntegrand c₀ v) +
              ∫ v in δ..1, nearCriticalIntegrand c₀ v) := by
          rw [hu_factor]
  have hcomb_eq : ((1 - u) ^ (c₀ + 1))⁻¹ / (c₀ - 2) +
      ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) * (C_tail - δ ^ (2 - c₀) / (c₀ - 2)) =
      ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) * ((∫ v in u..δ, v ^ (1 - c₀)) + C_tail) := by
    rw [hrpow_int]
    calc ((1 - u) ^ (c₀ + 1))⁻¹ / (c₀ - 2) +
          ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) * (C_tail - δ ^ (2 - c₀) / (c₀ - 2))
        = ((1 - u) ^ (c₀ + 1))⁻¹ * (u ^ (c₀ - 2) * u ^ (2 - c₀)) / (c₀ - 2) +
          ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) * (C_tail - δ ^ (2 - c₀) / (c₀ - 2)) := by
          rw [hu_pow_cancel, mul_one]
      _ = ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) *
            ((u ^ (2 - c₀) - δ ^ (2 - c₀)) / (c₀ - 2) + C_tail) := by ring
  have hdiff_bound :
      |nearCriticalSol c₀ u / u -
        (((1 - u) ^ (c₀ + 1))⁻¹ / (c₀ - 2) +
          ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) * (C_tail - δ ^ (2 - c₀) / (c₀ - 2)))| ≤
      2 * ε' / (c₀ - 2) := by
    rw [hsol_eq, hcomb_eq, ← mul_sub]
    have hsub_eq : (∫ v in u..δ, nearCriticalIntegrand c₀ v) + C_tail -
        ((∫ v in u..δ, v ^ (1 - c₀)) + C_tail) =
        (∫ v in u..δ, nearCriticalIntegrand c₀ v) - ∫ v in u..δ, v ^ (1 - c₀) := by ring
    rw [hsub_eq, abs_mul, abs_mul]
    have hfac_nn : 0 ≤ ((1 - u) ^ (c₀ + 1))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg (le_of_lt h1u) _)
    have hpow_nn : 0 ≤ u ^ (c₀ - 2) := Real.rpow_nonneg (le_of_lt hu0) _
    have hint_nn : 0 ≤ ∫ v in u..δ, v ^ (1 - c₀) :=
      intervalIntegral.integral_nonneg (le_of_lt huδ) fun v hv ↦
        Real.rpow_nonneg (le_trans (le_of_lt hu0) hv.1) _
    have habs_int : |(∫ v in u..δ, nearCriticalIntegrand c₀ v) - ∫ v in u..δ, v ^ (1 - c₀)| ≤
        ε' * ∫ v in u..δ, v ^ (1 - c₀) := by
      rw [abs_le]
      constructor <;> linarith
    have hprod_le : u ^ (c₀ - 2) * ∫ v in u..δ, v ^ (1 - c₀) ≤ 1 / (c₀ - 2) := by
      rw [hrpow_int]
      have hδ_pos : 0 ≤ u ^ (c₀ - 2) * δ ^ (2 - c₀) :=
        mul_nonneg hpow_nn (Real.rpow_nonneg (le_of_lt hδ0) _)
      calc u ^ (c₀ - 2) * ((u ^ (2 - c₀) - δ ^ (2 - c₀)) / (c₀ - 2))
          = (u ^ (c₀ - 2) * u ^ (2 - c₀) - u ^ (c₀ - 2) * δ ^ (2 - c₀)) / (c₀ - 2) := by ring
        _ = (1 - u ^ (c₀ - 2) * δ ^ (2 - c₀)) / (c₀ - 2) := by rw [hu_pow_cancel]
        _ ≤ 1 / (c₀ - 2) := by gcongr; linarith
    rw [abs_of_nonneg hfac_nn, abs_of_nonneg hpow_nn]
    calc ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) *
          |(∫ v in u..δ, nearCriticalIntegrand c₀ v) - ∫ v in u..δ, v ^ (1 - c₀)|
        ≤ ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) * (ε' * ∫ v in u..δ, v ^ (1 - c₀)) := by gcongr
      _ = ((1 - u) ^ (c₀ + 1))⁻¹ * ε' * (u ^ (c₀ - 2) * ∫ v in u..δ, v ^ (1 - c₀)) := by ring
      _ ≤ 2 * ε' * (1 / (c₀ - 2)) := by gcongr
      _ = 2 * ε' / (c₀ - 2) := by ring
  have hε'_bound : 2 * ε' / (c₀ - 2) ≤ 2 * ε / 3 := by
    have h1 : ε' ≤ ε * (c₀ - 2) / 3 := min_le_right _ _
    calc 2 * ε' / (c₀ - 2) ≤ 2 * (ε * (c₀ - 2) / 3) / (c₀ - 2) := by gcongr
      _ = 2 * ε / 3 := by field_simp [hc_ne]
  rw [Real.dist_eq] at hcomb ⊢
  linarith [abs_sub_le (nearCriticalSol c₀ u / u)
    (((1 - u) ^ (c₀ + 1))⁻¹ / (c₀ - 2) +
      ((1 - u) ^ (c₀ + 1))⁻¹ * u ^ (c₀ - 2) * (C_tail - δ ^ (2 - c₀) / (c₀ - 2)))
    (1 / (c₀ - 2))]

/-- Boundary asymptotic at `u → 0⁺` for the unamended `Eq. (76)` (line 635) when `0 < c₀ < 2`:
the integral `I(c₀) = ∫_0^1 (1 - v)^{c₀ + 1} / v^{c₀ - 1} dv` is finite and strictly positive,
and `p₁(u) / u^{c₀ - 1} → I(c₀)` as `u → 0⁺` (see
`tendsto_nearCriticalSolCorr_div_rpow_of_lt_sqrt_two` for the shifted threshold `√2 c₀ < 2`). -/
theorem tendsto_nearCriticalSol_div_rpow_of_lt_two {c₀ : ℝ} (hc₀0 : 0 < c₀) (hc₀2 : c₀ < 2) :
    ∃ I > 0, Tendsto (fun u ↦ nearCriticalSol c₀ u / u ^ (c₀ - 1)) (𝓝[>] 0) (𝓝 I) := by
  have h1c : -1 < 1 - c₀ := by linarith
  have hint_dom : IntervalIntegrable (fun v : ℝ ↦ v ^ (1 - c₀)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' h1c
  have hmeas : AEStronglyMeasurable (nearCriticalIntegrand c₀)
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    rw [Set.uIoc_of_le (by norm_num)]
    exact (continuousOn_nearCriticalIntegrand_Ioc hc₀0).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ v ∂volume.restrict (Set.uIoc (0 : ℝ) 1),
      ‖nearCriticalIntegrand c₀ v‖ ≤ ‖v ^ (1 - c₀)‖ := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun v hv ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hv
    have hv0 : 0 < v := hv.1
    have hv1 : 0 ≤ 1 - v := by linarith [hv.2]
    have hpow_le : (1 - v) ^ (c₀ + 1) ≤ 1 :=
      Real.rpow_le_one hv1 (by linarith) (by linarith)
    have hnonneg : 0 ≤ nearCriticalIntegrand c₀ v := by
      rw [nearCriticalIntegrand_apply]
      exact div_nonneg (Real.rpow_nonneg hv1 _) (Real.rpow_nonneg (le_of_lt hv0) _)
    rw [Real.norm_of_nonneg hnonneg,
      Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hv0) _),
      nearCriticalIntegrand_apply,
      show 1 - c₀ = -(c₀ - 1) by ring, Real.rpow_neg (le_of_lt hv0), ← one_div]
    exact div_le_div_of_nonneg_right hpow_le (Real.rpow_nonneg (le_of_lt hv0) _)
  have hint_01 : IntervalIntegrable (nearCriticalIntegrand c₀) volume 0 1 :=
    hint_dom.mono_fun hmeas hbound
  let I : ℝ := ∫ v in (0 : ℝ)..1, nearCriticalIntegrand c₀ v
  have hI_pos : 0 < I := by
    have hsub_quarter : IntervalIntegrable (nearCriticalIntegrand c₀) volume 0 (1 / 4) :=
      hint_01.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc le_rfl (by norm_num))
    have hsub_rest : IntervalIntegrable (nearCriticalIntegrand c₀) volume (1 / 4) 1 :=
      hint_01.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (by norm_num) le_rfl)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hsub_quarter hsub_rest).symm
    have hq_nonneg : 0 ≤ ∫ v in (0 : ℝ)..(1 / 4), nearCriticalIntegrand c₀ v := by
      refine intervalIntegral.integral_nonneg (by norm_num) fun v hv ↦ ?_
      rw [nearCriticalIntegrand_apply]
      by_cases hv0 : v = 0
      · subst hv0
        exact div_nonneg (by simp) (Real.rpow_nonneg le_rfl _)
      · have hv_pos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
        exact div_nonneg (Real.rpow_nonneg (by linarith [hv.2]) _)
          (Real.rpow_nonneg (le_of_lt hv_pos) _)
    have hcont_mid : ContinuousOn (nearCriticalIntegrand c₀) (Set.Icc (1 / 4) 1) :=
      (continuousOn_nearCriticalIntegrand_Ioc hc₀0).mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    have hrest_pos : 0 < ∫ v in (1 / 4 : ℝ)..1, nearCriticalIntegrand c₀ v := by
      refine intervalIntegral.integral_pos (by norm_num) hcont_mid ?_ ?_
      · intro v hv
        rw [nearCriticalIntegrand_apply]
        exact div_nonneg (Real.rpow_nonneg (by linarith [hv.2]) _)
          (Real.rpow_nonneg (by linarith [hv.1]) _)
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [nearCriticalIntegrand_apply]
        exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
    dsimp [I]
    linarith
  refine ⟨I, hI_pos, ?_⟩
  have hprim : ContinuousOn (fun u ↦ ∫ v in (0 : ℝ)..u, nearCriticalIntegrand c₀ v)
      (Set.Icc 0 1) := by
    rw [← Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.continuousOn_primitive_interval' hint_01 Set.left_mem_uIcc
  have hint_lim : Tendsto (fun u ↦ ∫ v in u..1, nearCriticalIntegrand c₀ v) (𝓝[>] 0) (𝓝 I) := by
    have hsub_lim : Tendsto (fun u ↦ I - ∫ v in (0 : ℝ)..u, nearCriticalIntegrand c₀ v)
        (𝓝[>] 0) (𝓝 I) := by
      have hc0_at : ContinuousWithinAt
          (fun u ↦ ∫ v in (0 : ℝ)..u, nearCriticalIntegrand c₀ v) (Set.Icc 0 1) 0 :=
        hprim 0 ⟨le_rfl, by norm_num⟩
      have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 := by
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
        exact ⟨le_of_lt hu.1, le_of_lt hu.2⟩
      simpa using tendsto_const_nhds.sub (hc0_at.tendsto.mono_left hmono)
    refine hsub_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
    have h1 : Set.uIcc 0 u ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le (le_of_lt hu.1), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc le_rfl (le_of_lt hu.2)
    have h2 : Set.uIcc u 1 ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le (le_of_lt hu.2), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (le_of_lt hu.1) le_rfl
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_01.mono_set h1) (hint_01.mono_set h2)
    dsimp [I]
    linarith
  have hfac_lim : Tendsto (fun u : ℝ ↦ ((1 - u) ^ (c₀ + 1))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hsub : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[>] (0 : ℝ)) (𝓝 (1 - 0)) :=
      (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hp := (((continuous_id.continuousAt).rpow_const (p := c₀ + 1)
      (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))).tendsto.comp hsub).inv₀ (by simp)
    simpa using hp
  have hprod_lim := hfac_lim.mul hint_lim
  rw [one_mul] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
  rw [nearCriticalSol_apply]
  have hp : u ^ (c₀ - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu.1 _)
  field_simp [hp]

/-! ### Repaired `O(δc)` solution and shifted `√2 c₀ = 2` threshold -/

/-- General solution on `(0, 1)` of the repaired `O(δc)` ODE
`u (u - 1) p₁' + (2 u - 1 + √2 c₀) p₁ + √2 u (u - 1) = 0` (restoring the `√2` factors omitted
in `Eq. (72)`): `√2 * nearCriticalGeneral (√2 * c₀) (C / √2) u`. -/
noncomputable def nearCriticalGeneralCorr (c₀ C u : ℝ) : ℝ :=
  Real.sqrt 2 * nearCriticalGeneral (Real.sqrt 2 * c₀) (C / Real.sqrt 2) u

@[simp]
theorem nearCriticalGeneralCorr_apply (c₀ C u : ℝ) :
    nearCriticalGeneralCorr c₀ C u =
      Real.sqrt 2 * nearCriticalGeneral (Real.sqrt 2 * c₀) (C / Real.sqrt 2) u := by
  unfold nearCriticalGeneralCorr
  rfl

/-- Particular boundary-value solution on `(0, 1)` satisfying `p₁(1) = 0` for the repaired
`O(δc)` ODE `u (u - 1) p₁' + (2 u - 1 + √2 c₀) p₁ + √2 u (u - 1) = 0`:
`nearCriticalSolCorr c₀ u = √2 * nearCriticalSol (√2 * c₀) u`. -/
noncomputable def nearCriticalSolCorr (c₀ u : ℝ) : ℝ :=
  Real.sqrt 2 * nearCriticalSol (Real.sqrt 2 * c₀) u

@[simp]
theorem nearCriticalSolCorr_apply (c₀ u : ℝ) :
    nearCriticalSolCorr c₀ u = Real.sqrt 2 * nearCriticalSol (Real.sqrt 2 * c₀) u := by
  unfold nearCriticalSolCorr
  rfl

/-- For every `c₀ > 0` and `u ∈ (0, 1)`, `nearCriticalSolCorr c₀` is differentiable at `u` and
solves the exact `O(δc)` linearized ODE
`u (u - 1) p₁'(u) + (2 u - 1 + √2 c₀) p₁(u) + √2 u (u - 1) = 0`. -/
theorem hasDerivAt_nearCriticalSolCorr {c₀ : ℝ} (hc₀ : 0 < c₀) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    DifferentiableAt ℝ (nearCriticalSolCorr c₀) u ∧
      u * (u - 1) * deriv (nearCriticalSolCorr c₀) u +
        (2 * u - 1 + Real.sqrt 2 * c₀) * nearCriticalSolCorr c₀ u +
        Real.sqrt 2 * u * (u - 1) = 0 := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc₀' : 0 < Real.sqrt 2 * c₀ := mul_pos hsqrt2 hc₀
  obtain ⟨hdiff, hode⟩ := hasDerivAt_nearCriticalSol hc₀' hu0 hu1
  have hfun : nearCriticalSolCorr c₀ = fun x ↦ Real.sqrt 2 * nearCriticalSol (Real.sqrt 2 * c₀) x :=
    rfl
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hdiff.const_mul (Real.sqrt 2)
  · have hderiv : deriv (nearCriticalSolCorr c₀) u =
        Real.sqrt 2 * deriv (nearCriticalSol (Real.sqrt 2 * c₀)) u := by
      rw [hfun]
      exact (hdiff.hasDerivAt.const_mul (Real.sqrt 2)).deriv
    rw [hderiv, nearCriticalSolCorr_apply]
    linear_combination Real.sqrt 2 * hode

/-- Direct `O(δc^2)` Abel residual for `p(u) = p₀(u) + (δc / √2) * nearCriticalSolCorr c₀ u`
when `c₀ = 1 / √2 + a √2 > 0` and `u ∈ (0, 1)`: both the `O(1)` and `O(δc)` terms in
`p(u) p'(u) + (c₀ + δc) p(u) - u (u - 1) (u + a)` vanish identically. -/
theorem nearCriticalSolCorr_abel_residual {a δc u : ℝ}
    (hc₀ : 0 < 1 / Real.sqrt 2 + a * Real.sqrt 2) (hu0 : 0 < u) (hu1 : u < 1) :
    let c₀ := 1 / Real.sqrt 2 + a * Real.sqrt 2
    let p₀ := (1 / Real.sqrt 2) * u * (u - 1)
    let p₀' := (1 / Real.sqrt 2) * (2 * u - 1)
    let p₁_val := nearCriticalSolCorr c₀ u
    let p₁_deriv := deriv (nearCriticalSolCorr c₀) u
    let p := p₀ + (δc / Real.sqrt 2) * p₁_val
    let p' := p₀' + (δc / Real.sqrt 2) * p₁_deriv
    p * p' + (c₀ + δc) * p - u * (u - 1) * (u + a) =
      (δc ^ 2 / 2) * (p₁_val * p₁_deriv + Real.sqrt 2 * p₁_val) := by
  dsimp only
  set c₀ := 1 / Real.sqrt 2 + a * Real.sqrt 2
  have hid := nearCritical_linearization_identity a c₀ δc u
    (nearCriticalSolCorr c₀ u) (deriv (nearCriticalSolCorr c₀) u)
  dsimp only at hid
  rw [hid]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h0 : ((1 / Real.sqrt 2) * u * (u - 1)) * ((1 / Real.sqrt 2) * (2 * u - 1)) +
      c₀ * ((1 / Real.sqrt 2) * u * (u - 1)) - u * (u - 1) * (u + a) = 0 := by
    dsimp [c₀]
    calc ((1 / Real.sqrt 2) * u * (u - 1)) * ((1 / Real.sqrt 2) * (2 * u - 1)) +
          (1 / Real.sqrt 2 + a * Real.sqrt 2) * ((1 / Real.sqrt 2) * u * (u - 1)) -
          u * (u - 1) * (u + a)
        = (1 / Real.sqrt 2 ^ 2) * (u * (u - 1) * (2 * u)) +
            (Real.sqrt 2 / Real.sqrt 2) * (a * u * (u - 1)) - u * (u - 1) * (u + a) := by ring
      _ = (1 / 2) * (u * (u - 1) * (2 * u)) + 1 * (a * u * (u - 1)) -
            u * (u - 1) * (u + a) := by rw [hs2, div_self hs_ne]
      _ = 0 := by ring
  obtain ⟨_, h1⟩ := hasDerivAt_nearCriticalSolCorr hc₀ hu0 hu1
  rw [h0, h1]
  ring

/-- Boundary asymptotic at `u → 1⁻` for the repaired `O(δc)` solution: for `c₀ > 0`,
`nearCriticalSolCorr c₀ u / (1 - u) → √2 / (√2 c₀ + 2)` as `u → 1⁻`. -/
theorem tendsto_nearCriticalSolCorr_div_one_sub {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun u ↦ nearCriticalSolCorr c₀ u / (1 - u)) (𝓝[<] 1)
      (𝓝 (Real.sqrt 2 / (Real.sqrt 2 * c₀ + 2))) := by
  have hc₀' : 0 < Real.sqrt 2 * c₀ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hc₀
  have hlim := (tendsto_nearCriticalSol_div_one_sub hc₀').const_mul (Real.sqrt 2)
  rw [show Real.sqrt 2 * (1 / (Real.sqrt 2 * c₀ + 2)) =
    Real.sqrt 2 / (Real.sqrt 2 * c₀ + 2) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards with u
  rw [nearCriticalSolCorr_apply]
  ring

/-- Boundary asymptotic at `u → 0⁺` for the repaired `O(δc)` solution above the shifted
threshold `c₀ > √2` (i.e., `√2 c₀ > 2`, corresponding to `a > 1 / 2` when `c₀ = 1 / √2 + a √2`):
`nearCriticalSolCorr c₀ u / u → √2 / (√2 c₀ - 2)` as `u → 0⁺`. -/
theorem tendsto_nearCriticalSolCorr_div_self_of_sqrt_two_lt {c₀ : ℝ} (hc₀ : Real.sqrt 2 < c₀) :
    Tendsto (fun u ↦ nearCriticalSolCorr c₀ u / u) (𝓝[>] 0)
      (𝓝 (Real.sqrt 2 / (Real.sqrt 2 * c₀ - 2))) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc₀' : 2 < Real.sqrt 2 * c₀ := by
    have hmul := mul_lt_mul_of_pos_left hc₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    nlinarith [hs2]
  have hlim := (tendsto_nearCriticalSol_div_self_of_two_lt hc₀').const_mul (Real.sqrt 2)
  rw [show Real.sqrt 2 * (1 / (Real.sqrt 2 * c₀ - 2)) =
    Real.sqrt 2 / (Real.sqrt 2 * c₀ - 2) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards with u
  rw [nearCriticalSolCorr_apply]
  ring

/-- Boundary asymptotic at `u → 0⁺` for the repaired `O(δc)` solution below the shifted
threshold `0 < c₀ < √2` (i.e., `0 < √2 c₀ < 2`, corresponding to `0 ≤ a < 1 / 2` when
`c₀ = 1 / √2 + a √2`):
`∃ I > 0, Tendsto (fun u ↦ nearCriticalSolCorr c₀ u / u ^ (√2 c₀ - 1)) (𝓝[>] 0) (𝓝 I)`. -/
theorem tendsto_nearCriticalSolCorr_div_rpow_of_lt_sqrt_two {c₀ : ℝ}
    (hc₀0 : 0 < c₀) (hc₀2 : c₀ < Real.sqrt 2) :
    ∃ I > 0, Tendsto (fun u ↦ nearCriticalSolCorr c₀ u / u ^ (Real.sqrt 2 * c₀ - 1))
      (𝓝[>] 0) (𝓝 I) := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc₀0' : 0 < Real.sqrt 2 * c₀ := mul_pos hsqrt2 hc₀0
  have hc₀2' : Real.sqrt 2 * c₀ < 2 := by
    have hmul := mul_lt_mul_of_pos_left hc₀2 hsqrt2
    nlinarith [hs2]
  obtain ⟨I₀, hI₀, hlim⟩ := tendsto_nearCriticalSol_div_rpow_of_lt_two hc₀0' hc₀2'
  refine ⟨Real.sqrt 2 * I₀, mul_pos hsqrt2 hI₀, ?_⟩
  refine (hlim.const_mul (Real.sqrt 2)).congr' ?_
  filter_upwards with u
  rw [nearCriticalSolCorr_apply]
  ring

end

end Papers.arxiv_2410_12873
