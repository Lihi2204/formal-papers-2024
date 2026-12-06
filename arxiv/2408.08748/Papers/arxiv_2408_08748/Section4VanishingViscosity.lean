module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section4RobinHeatKernel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Section 4 (Part III): Vanishing-Viscosity Convergence (`ε → 0^+`) and Theorem 4.1

This module proves pointwise vanishing-viscosity convergence across the initial-wave, boundary-wave,
and rarefaction-fan regimes (including resonant `\bar{u}_0 + \bar{u}_b = 0`), almost-everywhere
pointwise and distributional convergence of `(u^ε, σ^ε)`, and Theorem 4.1
(`theorem_4_1_riemann_vanishing_viscosity`, `main.tex`, lines 850–911).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory ProbabilityTheory

/-! ### 4.6 Vanishing-viscosity asymptotics (`ε → 0^+`) and Theorem 4.1 -/

/-- Standard exponential decay: for `c > 0` and any power `p : ℕ`, `(1 / ε)^p * exp(-c / ε) → 0` as
`ε → 0^+` (`𝓝[>] 0`). -/
theorem tendsto_inv_pow_mul_exp_neg_div_nhdsGT {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ ^ p * Real.exp (-c / ε)) (𝓝[>] 0) (𝓝 0) := by
  -- Substitute `u = c / ε → +∞` and use `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p`
  have hu : Tendsto (fun ε : ℝ ↦ c / ε) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
  have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp hu
  have hm := hbase.const_mul ((c⁻¹) ^ p)
  rw [mul_zero] at hm
  refine hm.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  dsimp only [Function.comp_def]
  have hε_pos : 0 < ε := hε
  have h1 : c⁻¹ ^ p * ((c / ε) ^ p * Real.exp (-(c / ε))) =
      (c⁻¹ * (c / ε)) ^ p * Real.exp (-c / ε) := by
    rw [← mul_assoc, ← mul_pow, neg_div]
  rw [h1]
  have h2 : c⁻¹ * (c / ε) = ε⁻¹ := by field_simp [hc.ne', hε_pos.ne']
  rw [h2]

/-- Basic exponential decay `exp(-c / ε) → 0` as `ε → 0^+` for `c > 0`. -/
private theorem tendsto_exp_neg_div_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ Real.exp (-c / ε)) (𝓝[>] 0) (𝓝 0) := by
  simpa using tendsto_inv_pow_mul_exp_neg_div_nhdsGT hc 0

/-- For any `c > 0` and `t > 0`, `(c / √(2 ε t)) → +∞` as `ε → 0^+`. -/
theorem tendsto_const_div_sqrt_two_eps_nhdsGT {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Tendsto (fun ε : ℝ ↦ c / Real.sqrt (2 * ε * t)) (𝓝[>] 0) atTop := by
  have h0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * ε * t)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt (2 * ε * t)) :=
      ((continuous_const.mul continuous_id).mul continuous_const).sqrt
    have h := hcont.continuousWithinAt (x := 0) (s := Ioi 0)
    simpa using h.tendsto
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < Real.sqrt (2 * ε * t) :=
    eventually_nhdsWithin_of_forall fun ε hε ↦ by
      rw [mem_Ioi] at hε
      exact Real.sqrt_pos.mpr (by positivity)
  have hnhdsGT : Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * ε * t)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, hpos⟩
  exact Filter.Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hnhdsGT)

/-- Ratio bound for `riemannHeatMode` vs. a strictly smaller quadratic action `S_0`: if the
effective action of `riemannHeatMode ε γ (sgn * x) t` strictly exceeds `S_0`, then
`riemannHeatMode ε γ (sgn * x) t / exp(-S_0 / (2 ε)) → 0` as `ε → 0^+`. -/
theorem tendsto_riemannHeatMode_div_exp_nhdsGT {t : ℝ} (ht : 0 < t)
    (γ x S₀ : ℝ)
    (hgap : S₀ < if γ * t ≤ x then γ * x - γ ^ 2 * t / 2 else x ^ 2 / (2 * t)) :
    Tendsto (fun ε : ℝ ↦ riemannHeatMode ε γ x t / Real.exp (-S₀ / (2 * ε)))
      (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun ε : ℝ ↦
    Real.exp (-(((if γ * t ≤ x then γ * x - γ ^ 2 * t / 2 else x ^ 2 / (2 * t)) -
      S₀) / 2) / ε))
    ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
    have hε_pos : 0 < ε := hε
    have hm_nn : 0 ≤ riemannHeatMode ε γ x t := by
      simp_rw [riemannHeatMode_def]
      exact mul_nonneg (Real.exp_pos _).le (gaussianQ_nonneg _)
    rw [Real.norm_of_nonneg (div_nonneg hm_nn (Real.exp_pos _).le)]
    by_cases hle : γ * t ≤ x
    · simp only [hle, ↓reduceIte]
      simp_rw [riemannHeatMode_def]
      have hq1 : gaussianQ ((γ * t - x) / Real.sqrt (2 * ε * t)) ≤ 1 := (gaussianQ_lt_one _).le
      calc
        Real.exp (-(γ * x - γ ^ 2 * t / 2) / (2 * ε)) *
            gaussianQ ((γ * t - x) / Real.sqrt (2 * ε * t)) / Real.exp (-S₀ / (2 * ε))
            ≤ Real.exp (-(γ * x - γ ^ 2 * t / 2) / (2 * ε)) / Real.exp (-S₀ / (2 * ε)) := by
              refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
              exact mul_le_of_le_one_right (Real.exp_pos _).le hq1
        _ = Real.exp (-((γ * x - γ ^ 2 * t / 2 - S₀) / 2) / ε) := by
              rw [← Real.exp_sub]
              congr 1
              field_simp [hε_pos.ne']
              ring
    · simp only [hle, ↓reduceIte]
      have hgt : x < γ * t := not_le.mp hle
      have hz_nn : 0 ≤ (γ * t - x) / Real.sqrt (2 * ε * t) :=
        div_nonneg (by linarith) (Real.sqrt_nonneg _)
      have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two hz_nn
      simp_rw [riemannHeatMode_def]
      have hexp_prod : Real.exp (-(γ * x - γ ^ 2 * t / 2) / (2 * ε)) *
          ((1 / 2) * Real.exp (-((γ * t - x) / Real.sqrt (2 * ε * t)) ^ 2 / 2)) ≤
          Real.exp (-(x ^ 2 / (2 * t)) / (2 * ε)) := by
        have hsq : Real.sqrt (2 * ε * t) ^ 2 = 2 * ε * t := Real.sq_sqrt (by positivity)
        have heq_e : Real.exp (-(γ * x - γ ^ 2 * t / 2) / (2 * ε)) *
            Real.exp (-((γ * t - x) / Real.sqrt (2 * ε * t)) ^ 2 / 2) =
            Real.exp (-(x ^ 2 / (2 * t)) / (2 * ε)) := by
          rw [← Real.exp_add]
          congr 1
          rw [div_pow, hsq]
          field_simp [hε_pos.ne', ht.ne']
          ring
        have hpos_e := Real.exp_pos (-(x ^ 2 / (2 * t)) / (2 * ε))
        linarith
      calc
        Real.exp (-(γ * x - γ ^ 2 * t / 2) / (2 * ε)) *
            gaussianQ ((γ * t - x) / Real.sqrt (2 * ε * t)) / Real.exp (-S₀ / (2 * ε))
            ≤ Real.exp (-(x ^ 2 / (2 * t)) / (2 * ε)) / Real.exp (-S₀ / (2 * ε)) := by
              refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
              exact le_trans (mul_le_mul_of_nonneg_left hch (Real.exp_pos _).le) hexp_prod
        _ = Real.exp (-((x ^ 2 / (2 * t) - S₀) / 2) / ε) := by
              rw [← Real.exp_sub]
              congr 1
              field_simp [hε_pos.ne']
              ring
  · exact tendsto_exp_neg_div_nhdsGT (by positivity)

/-- **Pointwise vanishing-viscosity convergence of `hopfColeVelocity`** across all three open
regimes of `(x, t) ∈ quarterPlane`:
1. **Initial-wave regime**: `α * t < x` and `riemannAmin α x t < riemannB0 β x t` ⇒ `v^ε → α`.
2. **Boundary-wave regime**: `0 < β`, `x < β * t`, `0 < α + β`, and `riemannB0 β < riemannAmin α`
   ⇒ `v^ε → β`.
3. **Rarefaction-fan regime**: `0 < α` and `max β 0 * t < x < α * t` ⇒ `v^ε → x / t`. -/
theorem tendsto_hopfCole_riemannRobinHeatSol_regimes {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (α β : ℝ) :
    ((α * t < x ∧ riemannAmin α x t < riemannB0 β x t) →
      Tendsto (fun ε ↦ hopfColeVelocity ε (riemannRobinHeatSol ε α β) x t)
        (𝓝[>] 0) (𝓝 α)) ∧
    ((0 < β ∧ x < β * t ∧ 0 < α + β ∧ riemannB0 β x t < riemannAmin α x t) →
      Tendsto (fun ε ↦ hopfColeVelocity ε (riemannRobinHeatSol ε α β) x t)
        (𝓝[>] 0) (𝓝 β)) ∧
    ((0 < α ∧ max β 0 * t < x ∧ x < α * t) →
      Tendsto (fun ε ↦ hopfColeVelocity ε (riemannRobinHeatSol ε α β) x t)
        (𝓝[>] 0) (𝓝 (x / t))) := by
  have hhc_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      hopfColeVelocity ε (riemannRobinHeatSol ε α β) x t =
        β + (α - β) *
          ((riemannHeatMode ε α x t - riemannHeatMode ε α (-x) t) /
            riemannRobinHeatSol ε α β x t) :=
    eventually_nhdsWithin_of_forall fun ε hε ↦
      (riemannRobinHeatSol_pos_and_hopfCole_bounds hε ht α β hx.le).2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · -- Regime I: `α * t < x` and `S_A = α x - α^2 t / 2 < riemannB0 β x t`
    rintro ⟨hαx, hAB⟩
    set S_A := α * x - α ^ 2 * t / 2
    have hAmin_eq : riemannAmin α x t = S_A := by
      simp_rw [riemannAmin_def]; simp only [hαx.le, ↓reduceIte, S_A]
    rw [hAmin_eq] at hAB
    have hSA_lt_quad : S_A < x ^ 2 / (2 * t) := by
      have hid_q : x ^ 2 / (2 * t) - S_A = (x - α * t) ^ 2 / (2 * t) := by
        dsimp only [S_A]; field_simp [ht.ne']; ring
      have hpos_q : 0 < (x - α * t) ^ 2 / (2 * t) :=
        div_pos (pow_pos (by linarith) 2) (by positivity)
      linarith
    -- `E(α, x, t) / exp(-S_A / (2 ε)) = gaussianQ((α t - x) / √(2 ε t)) → 1`
    have hE1 : Tendsto (fun ε : ℝ ↦ riemannHeatMode ε α x t / Real.exp (-S_A / (2 * ε)))
        (𝓝[>] 0) (𝓝 1) := by
      have harg : Tendsto (fun ε : ℝ ↦ (α * t - x) / Real.sqrt (2 * ε * t)) (𝓝[>] 0) atBot := by
        have htop := tendsto_const_div_sqrt_two_eps_nhdsGT (c := x - α * t) (by linarith) ht
        exact tendsto_neg_atTop_atBot.comp htop |>.congr
          (fun ε ↦ by dsimp only [Function.comp_def]; ring)
      have hq := tendsto_gaussianQ_atBot.comp harg
      refine hq.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
      simp_rw [riemannHeatMode_def]
      dsimp only [S_A, Function.comp_def]
      rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    -- `E(α, -x, t) / exp(-S_A / (2 ε)) → 0`
    have hE2 : Tendsto (fun ε : ℝ ↦ riemannHeatMode ε α (-x) t / Real.exp (-S_A / (2 * ε)))
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_riemannHeatMode_div_exp_nhdsGT ht α (-x) S_A ?_
      split_ifs with hle
      · have hα_neg : α < 0 := by nlinarith
        dsimp only [S_A]
        nlinarith
      · rwa [neg_sq]
    -- Denominator `w^ε / exp(-S_A / (2 ε)) → 1`
    have hw_lim : Tendsto (fun ε : ℝ ↦ riemannRobinHeatSol ε α β x t / Real.exp (-S_A / (2 * ε)))
        (𝓝[>] 0) (𝓝 1) := by
      by_cases hsum : α + β ≠ 0
      · have hE3 : Tendsto
            (fun ε : ℝ ↦ riemannHeatMode ε (-β) (-x) t / Real.exp (-S_A / (2 * ε)))
            (𝓝[>] 0) (𝓝 0) := by
          refine tendsto_riemannHeatMode_div_exp_nhdsGT ht (-β) (-x) S_A ?_
          split_ifs with hle
          · -- `-β * t ≤ -x` means `x ≤ β * t` (`β > 0`), so `S_A < β x - β^2 t / 2`:
            -- if `x = β * t`, `β x - β^2 t/2 = x^2/(2 t) > S_A`!
            have hβ_pos : 0 < β := pos_of_mul_pos_left (by linarith : 0 < β * t) ht.le
            rcases lt_or_eq_of_le (by linarith : x ≤ β * t) with hlt_β | rfl
            · simp_rw [riemannB0_def] at hAB
              simp only [hβ_pos, hlt_β, and_self, ↓reduceIte] at hAB
              linarith
            · have hid_b : -β * -(β * t) - (-β) ^ 2 * t / 2 = (β * t) ^ 2 / (2 * t) := by
                field_simp [ht.ne']; ring
              linarith
          · rwa [neg_sq]
        have hcomb := (hE1.add (hE2.const_mul ((α - β) / (α + β)))).add
          (hE3.const_mul (2 * β / (α + β)))
        simp only [mul_zero, add_zero] at hcomb
        refine hcomb.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
        simp only [riemannRobinHeatSol_def, ne_eq, hsum, not_false_eq_true, ↓reduceIte]
        ring
      · have hα_eq : α = -β := by push Not at hsum; linarith
        -- When `α = -β`, `(1 + β(β t - x)/ε) E(-β, -x, t) / exp(-S_A/(2ε)) → 0` and
        -- `2 β t G / exp(-S_A/(2ε)) → 0`
        have hG_lim : Tendsto
            (fun ε : ℝ ↦ (2 * β * t * riemannHeatKernel ε x t) / Real.exp (-S_A / (2 * ε)))
            (𝓝[>] 0) (𝓝 0) := by
          set c_g := (x ^ 2 / (2 * t) - S_A) / 2
          have hcg_pos : 0 < c_g := by dsimp only [c_g]; linarith
          have hpow := (tendsto_inv_pow_mul_exp_neg_div_nhdsGT hcg_pos 1).const_mul
            (2 * |β| * t + 1)
          rw [mul_zero] at hpow
          refine squeeze_zero_norm' ?_ hpow
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 4 * Real.pi * t
              by positivity))] with ε hε_pos hε_small
          rw [mem_Ioi] at hε_pos
          rw [mem_Iio] at hε_small
          dsimp only [riemannHeatKernel_def]
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_two,
            abs_of_pos ht, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
            abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
          have hinv_le : (Real.sqrt (4 * Real.pi * ε * t))⁻¹ ≤ ε⁻¹ := by
            rw [inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) hε_pos]
            have h1 : ε ^ 2 < 4 * Real.pi * ε * t := by
              have hm := mul_lt_mul_of_pos_left hε_small hε_pos
              linarith [show ε * ε = ε ^ 2 by ring,
                show ε * (4 * Real.pi * t) = 4 * Real.pi * ε * t by ring]
            exact Real.le_sqrt_of_sq_le h1.le
          have hexp_eq : Real.exp (-x ^ 2 / (4 * ε * t)) / Real.exp (-S_A / (2 * ε)) =
              Real.exp (-c_g / ε) := by
            rw [← Real.exp_sub]
            congr 1
            dsimp only [c_g]
            field_simp [hε_pos.ne', ht.ne']
            ring
          rw [← mul_assoc (2 * |β| * t), mul_div_assoc, hexp_eq, pow_one, ← mul_assoc]
          have hcoeff : 2 * |β| * t * (Real.sqrt (4 * Real.pi * ε * t))⁻¹ ≤
              (2 * |β| * t + 1) * ε⁻¹ := by
            have h1 := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 2 * |β| * t)
            have h2 : 0 ≤ 1 * ε⁻¹ := by positivity
            linarith
          exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
        have hE2_poly : Tendsto (fun ε : ℝ ↦
            ((1 + β * (β * t - x) / ε) * riemannHeatMode ε (-β) (-x) t) /
              Real.exp (-S_A / (2 * ε))) (𝓝[>] 0) (𝓝 0) := by
          -- Bound `riemannHeatMode / exp(-S_A / (2 ε)) ≤ exp(-c_m / ε)` with `c_m > 0`
          set S_ref := if -β * t ≤ -x then -β * (-x) - (-β) ^ 2 * t / 2 else x ^ 2 / (2 * t)
          have hSA_lt_Sref : S_A < S_ref := by
            dsimp only [S_ref]
            split_ifs with hle
            · have hβ_pos : 0 < β := pos_of_mul_pos_left (by linarith : 0 < β * t) ht.le
              dsimp only [S_A]
              rw [hα_eq]
              nlinarith
            · exact hSA_lt_quad
          set c_m := (S_ref - S_A) / 2
          have hcm_pos : 0 < c_m := by dsimp only [c_m]; linarith
          have hdom0 := tendsto_exp_neg_div_nhdsGT hcm_pos
          have hdom1 := (tendsto_inv_pow_mul_exp_neg_div_nhdsGT hcm_pos 1).const_mul
            (|β * (β * t - x)|)
          have hdom := hdom0.add hdom1
          simp only [mul_zero, add_zero] at hdom
          refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun ε hε_pos ↦ ?_) hdom
          rw [mem_Ioi] at hε_pos
          have hmode_le : riemannHeatMode ε (-β) (-x) t / Real.exp (-S_A / (2 * ε)) ≤
              Real.exp (-c_m / ε) := by
            dsimp only [c_m, S_ref]
            by_cases hle : -β * t ≤ -x
            · simp only [hle, ↓reduceIte]
              simp_rw [riemannHeatMode_def]
              have hq1 : gaussianQ ((-β * t - -x) / Real.sqrt (2 * ε * t)) ≤ 1 :=
                (gaussianQ_lt_one _).le
              calc
                Real.exp (-(-β * -x - (-β) ^ 2 * t / 2) / (2 * ε)) *
                    gaussianQ ((-β * t - -x) / Real.sqrt (2 * ε * t)) /
                      Real.exp (-S_A / (2 * ε))
                    ≤ Real.exp (-(-β * -x - (-β) ^ 2 * t / 2) / (2 * ε)) /
                        Real.exp (-S_A / (2 * ε)) :=
                      div_le_div_of_nonneg_right
                        (mul_le_of_le_one_right (Real.exp_pos _).le hq1) (Real.exp_pos _).le
                _ = Real.exp (-((-β * -x - (-β) ^ 2 * t / 2 - S_A) / 2) / ε) := by
                      rw [← Real.exp_sub]; congr 1; field_simp [hε_pos.ne']; ring
            · simp only [hle, ↓reduceIte]
              have hz_nn : 0 ≤ (-β * t - -x) / Real.sqrt (2 * ε * t) :=
                div_nonneg (by linarith [not_le.mp hle]) (Real.sqrt_nonneg _)
              have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two hz_nn
              simp_rw [riemannHeatMode_def]
              have hsq : Real.sqrt (2 * ε * t) ^ 2 = 2 * ε * t := Real.sq_sqrt (by positivity)
              have heq_e : Real.exp (-(-β * -x - (-β) ^ 2 * t / 2) / (2 * ε)) *
                  Real.exp (-((-β * t - -x) / Real.sqrt (2 * ε * t)) ^ 2 / 2) =
                  Real.exp (-(x ^ 2 / (2 * t)) / (2 * ε)) := by
                rw [← Real.exp_add]; congr 1; rw [div_pow, hsq]
                field_simp [hε_pos.ne', ht.ne']; ring
              have hexp_prod : Real.exp (-(-β * -x - (-β) ^ 2 * t / 2) / (2 * ε)) *
                  (1 / 2 * Real.exp (-((-β * t - -x) / Real.sqrt (2 * ε * t)) ^ 2 / 2)) ≤
                  Real.exp (-(x ^ 2 / (2 * t)) / (2 * ε)) := by
                have h1 : Real.exp (-(-β * -x - (-β) ^ 2 * t / 2) / (2 * ε)) *
                    (1 / 2 * Real.exp (-((-β * t - -x) / Real.sqrt (2 * ε * t)) ^ 2 / 2)) =
                    (1 / 2) * (Real.exp (-(-β * -x - (-β) ^ 2 * t / 2) / (2 * ε)) *
                      Real.exp (-((-β * t - -x) / Real.sqrt (2 * ε * t)) ^ 2 / 2)) := by ring
                have hp := Real.exp_pos (-(x ^ 2 / (2 * t)) / (2 * ε))
                rw [h1, heq_e]
                linarith
              calc
                Real.exp (-(-β * -x - (-β) ^ 2 * t / 2) / (2 * ε)) *
                    gaussianQ ((-β * t - -x) / Real.sqrt (2 * ε * t)) /
                      Real.exp (-S_A / (2 * ε))
                    ≤ Real.exp (-(x ^ 2 / (2 * t)) / (2 * ε)) / Real.exp (-S_A / (2 * ε)) := by
                      refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
                      exact le_trans (mul_le_mul_of_nonneg_left hch (Real.exp_pos _).le) hexp_prod
                _ = Real.exp (-((x ^ 2 / (2 * t) - S_A) / 2) / ε) := by
                      rw [← Real.exp_sub]; congr 1; field_simp [hε_pos.ne']; ring
          have hm_nn : 0 ≤ riemannHeatMode ε (-β) (-x) t / Real.exp (-S_A / (2 * ε)) := by
            simp_rw [riemannHeatMode_def]
            exact div_nonneg (mul_nonneg (Real.exp_pos _).le (gaussianQ_nonneg _))
              (Real.exp_pos _).le
          rw [mul_div_assoc, Real.norm_eq_abs, abs_mul, abs_of_nonneg hm_nn]
          have htri : |1 + β * (β * t - x) / ε| ≤ 1 + |β * (β * t - x)| * ε⁻¹ ^ 1 := by
            have h1 := abs_add_le 1 (β * (β * t - x) / ε)
            rw [abs_one, abs_div, abs_of_pos hε_pos] at h1
            rw [pow_one, ← div_eq_mul_inv]
            exact h1
          calc
            |1 + β * (β * t - x) / ε| *
                (riemannHeatMode ε (-β) (-x) t / Real.exp (-S_A / (2 * ε)))
                ≤ (1 + |β * (β * t - x)| * ε⁻¹ ^ 1) * Real.exp (-c_m / ε) :=
                  mul_le_mul htri hmode_le hm_nn (by positivity)
            _ = Real.exp (-c_m / ε) + |β * (β * t - x)| * (ε⁻¹ ^ 1 * Real.exp (-c_m / ε)) := by
                  ring
        have hE1' : Tendsto
            (fun ε : ℝ ↦ riemannHeatMode ε (-β) x t / Real.exp (-S_A / (2 * ε)))
            (𝓝[>] 0) (𝓝 1) := by rwa [← hα_eq]
        have hcomb := (hE1'.add hE2_poly).add hG_lim
        simp only [add_zero] at hcomb
        refine hcomb.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
        simp only [riemannRobinHeatSol_def, hsum, ↓reduceIte]
        ring
    -- Quotient `(E_+ - E_-) / w → (1 - 0) / 1 = 1`, so `β + (α - β) * 1 = α`
    have hnum_lim := hE1.sub hE2
    rw [sub_zero] at hnum_lim
    have hquot := hnum_lim.div hw_lim one_ne_zero
    rw [div_one] at hquot
    have hfin := (tendsto_const_nhds (x := β)).add (hquot.const_mul (α - β))
    have hval_α : β + (α - β) * 1 = α := by ring
    rw [hval_α] at hfin
    refine hfin.congr' (hhc_eq.mp (eventually_nhdsWithin_of_forall fun ε hε hhc ↦ ?_))
    dsimp only [Pi.div_apply]; rw [hhc]
    congr 2
    rw [← sub_div, div_div_div_cancel_right₀ (Real.exp_pos _).ne']
  · -- Regime II: `0 < β`, `x < β * t`, `0 < α + β`, and `S_B = β x - β^2 t / 2 < riemannAmin α x t`
    rintro ⟨hβ_pos, hxβ, hsum_pos, hBA⟩
    have hsum_ne : α + β ≠ 0 := hsum_pos.ne'
    set S_B := β * x - β ^ 2 * t / 2
    have hB0_eq : riemannB0 β x t = S_B := by
      simp_rw [riemannB0_def]; simp only [hβ_pos, hxβ, and_self, ↓reduceIte, S_B]
    rw [hB0_eq] at hBA
    have hSB_lt_quad : S_B < x ^ 2 / (2 * t) := by
      have hid_q : x ^ 2 / (2 * t) - S_B = (x - β * t) ^ 2 / (2 * t) := by
        dsimp only [S_B]; field_simp [ht.ne']; ring
      have hpos_q : 0 < (x - β * t) ^ 2 / (2 * t) :=
        div_pos (sq_pos_of_ne_zero (by linarith)) (by positivity)
      linarith
    -- `E(-β, -x, t) / exp(-S_B / (2 ε)) → 1`
    have hE3 : Tendsto (fun ε : ℝ ↦ riemannHeatMode ε (-β) (-x) t / Real.exp (-S_B / (2 * ε)))
        (𝓝[>] 0) (𝓝 1) := by
      have harg : Tendsto (fun ε : ℝ ↦ (-β * t - -x) / Real.sqrt (2 * ε * t))
          (𝓝[>] 0) atBot := by
        have htop := tendsto_const_div_sqrt_two_eps_nhdsGT (c := β * t - x) (by linarith) ht
        exact tendsto_neg_atTop_atBot.comp htop |>.congr
          (fun ε ↦ by dsimp only [Function.comp_def]; ring)
      have hq := tendsto_gaussianQ_atBot.comp harg
      refine hq.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
      simp_rw [riemannHeatMode_def]
      dsimp only [Function.comp_def]
      have hexp_eq : -(-β * -x - (-β) ^ 2 * t / 2) = -S_B := by dsimp only [S_B]; ring
      rw [hexp_eq, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    -- `E(α, x, t) / exp(-S_B / (2 ε)) → 0` since `S_B < riemannAmin α x t`
    have hE1 : Tendsto (fun ε : ℝ ↦ riemannHeatMode ε α x t / Real.exp (-S_B / (2 * ε)))
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_riemannHeatMode_div_exp_nhdsGT ht α x S_B (by rwa [riemannAmin_def] at hBA)
    -- `E(α, -x, t) / exp(-S_B / (2 ε)) → 0`
    have hE2 : Tendsto (fun ε : ℝ ↦ riemannHeatMode ε α (-x) t / Real.exp (-S_B / (2 * ε)))
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_riemannHeatMode_div_exp_nhdsGT ht α (-x) S_B ?_
      split_ifs with hle
      · -- `α * t ≤ -x < 0`: `(-α x - α^2 t / 2) - S_B = (α + β) * ((β - α) t / 2 - x) > 0`
        have hid_diff : (α * -x - α ^ 2 * t / 2) - S_B =
            (α + β) * ((β - α) * t / 2 - x) := by dsimp only [S_B]; ring
        have h1 : x ≤ -α * t := by linarith
        have h2 : -α * t < (β - α) * t / 2 := by nlinarith
        have hpos_rhs : 0 < (α + β) * ((β - α) * t / 2 - x) := mul_pos hsum_pos (by linarith)
        linarith
      · rwa [neg_sq]
    set c₃ := 2 * β / (α + β)
    have hc₃_ne : c₃ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hβ_pos.ne') hsum_ne
    have hw_lim : Tendsto (fun ε : ℝ ↦ riemannRobinHeatSol ε α β x t / Real.exp (-S_B / (2 * ε)))
        (𝓝[>] 0) (𝓝 c₃) := by
      have hcomb := (hE1.add (hE2.const_mul ((α - β) / (α + β)))).add (hE3.const_mul c₃)
      simp only [mul_zero, add_zero, zero_add, mul_one] at hcomb
      refine hcomb.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
      simp only [riemannRobinHeatSol_def, ne_eq, hsum_ne, not_false_eq_true, ↓reduceIte, c₃]
      ring
    have hquot := (hE1.sub hE2).div hw_lim hc₃_ne
    simp only [sub_self, zero_div] at hquot
    have hfin := (tendsto_const_nhds (x := β)).add (hquot.const_mul (α - β))
    simp only [mul_zero, add_zero] at hfin
    refine hfin.congr' (hhc_eq.mp (eventually_nhdsWithin_of_forall fun ε _ hhc ↦ ?_))
    dsimp only [Pi.div_apply]; rw [hhc]
    congr 2
    rw [← sub_div, div_div_div_cancel_right₀ (Real.exp_pos _).ne']
  · -- Regime III: Rarefaction fan `0 < α` and `max β 0 * t < x < α * t`
    rintro ⟨hα_pos, hmax_x, hx_α⟩
    have hβt_lt_x : β * t < x := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
      hmax_x
    have hβ_lt_α : β < α := by
      have := lt_trans hβt_lt_x hx_α
      exact (mul_lt_mul_iff_left₀ ht).mp this
    -- Divide `(E_+ - E_-)` and `w` by `2 * ε * t * riemannHeatKernel ε x t`!
    -- For any `γ` with `s_γ := γ * t - sgn * x > 0`,
    -- `riemannHeatMode ε γ (sgn * x) t / (2 * ε * t * riemannHeatKernel ε x t)`
    -- converges to `1 / (γ * t - sgn * x)` by `tendsto_mul_millsRatio_atTop`!
    have hmode_fan : ∀ γ sgn : ℝ, 0 < γ * t - sgn * x → (sgn = 1 ∨ sgn = -1) →
        Tendsto (fun ε : ℝ ↦
          riemannHeatMode ε γ (sgn * x) t / (2 * ε * t * riemannHeatKernel ε x t))
          (𝓝[>] 0) (𝓝 (1 / (γ * t - sgn * x))) := by
      intro γ sgn hpos_c hsgn
      have harg := tendsto_const_div_sqrt_two_eps_nhdsGT hpos_c ht
      have hm := (tendsto_mul_millsRatio_atTop.comp harg).div_const (γ * t - sgn * x)
      refine hm.congr' (eventually_nhdsWithin_of_forall fun ε hε_pos ↦ ?_)
      rw [mem_Ioi] at hε_pos
      dsimp only [Function.comp_def]
      rw [riemannHeatMode_eq_sqrt_mul_heatKernel_mul_millsRatio hε_pos ht γ (sgn * x)]
      have hker_eq : riemannHeatKernel ε (sgn * x) t = riemannHeatKernel ε x t := by
        rcases hsgn with rfl | rfl
        · rw [one_mul]
        · rw [neg_one_mul, riemannHeatKernel_neg_x]
      rw [hker_eq]
      set σ := Real.sqrt (2 * ε * t)
      have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
      have hσ_sq : σ ^ 2 = 2 * ε * t := Real.sq_sqrt (by positivity)
      have hG_ne : riemannHeatKernel ε x t ≠ 0 := (riemannHeatKernel_pos hε_pos ht x).ne'
      rw [← hσ_sq]
      field_simp [hσ_pos.ne', hpos_c.ne', hG_ne]
    have hM1 := hmode_fan α 1 (by linarith) (Or.inl rfl)
    have hM2 := hmode_fan α (-1) (by linarith) (Or.inr rfl)
    have hnum_fan : Tendsto (fun ε : ℝ ↦
        (riemannHeatMode ε α x t - riemannHeatMode ε α (-x) t) /
          (2 * ε * t * riemannHeatKernel ε x t))
        (𝓝[>] 0) (𝓝 (1 / (α * t - x) - 1 / (α * t + x))) := by
      have h := hM1.sub hM2
      have hc : 1 / (α * t - 1 * x) - 1 / (α * t - -1 * x) =
          1 / (α * t - x) - 1 / (α * t + x) := by ring_nf
      rw [hc] at h
      refine h.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
      simp only [one_mul, neg_one_mul, sub_div]
    by_cases hsum : α + β ≠ 0
    · have hM3 := hmode_fan (-β) (-1) (by linarith) (Or.inr rfl)
      set den_val := 1 / (α * t - x) + ((α - β) / (α + β)) * (1 / (α * t + x)) +
        (2 * β / (α + β)) * (1 / (x - β * t))
      have hden_fan : Tendsto (fun ε : ℝ ↦
          riemannRobinHeatSol ε α β x t / (2 * ε * t * riemannHeatKernel ε x t))
          (𝓝[>] 0) (𝓝 den_val) := by
        have h := (hM1.add (hM2.const_mul ((α - β) / (α + β)))).add
          (hM3.const_mul (2 * β / (α + β)))
        have hc : 1 / (α * t - 1 * x) + (α - β) / (α + β) * (1 / (α * t - -1 * x)) +
            2 * β / (α + β) * (1 / (-β * t - -1 * x)) = den_val := by
          dsimp only [den_val]; ring_nf
        rw [hc] at h
        refine h.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
        simp only [riemannRobinHeatSol_def, ne_eq, hsum, not_false_eq_true, ↓reduceIte,
          one_mul, neg_one_mul]
        ring
      obtain ⟨A1, hA1⟩ : ∃ A1, A1 = α * t - x := ⟨_, rfl⟩
      obtain ⟨A2, hA2⟩ : ∃ A2, A2 = α * t + x := ⟨_, rfl⟩
      obtain ⟨A3, hA3⟩ : ∃ A3, A3 = x - β * t := ⟨_, rfl⟩
      obtain ⟨S, hS⟩ : ∃ S, S = α + β := ⟨_, rfl⟩
      have hc1 : A1 ≠ 0 := by rw [hA1]; linarith
      have hc2 : A2 ≠ 0 := by rw [hA2]; linarith
      have hc3 : A3 ≠ 0 := by rw [hA3]; linarith
      have hS_ne : S ≠ 0 := by rwa [hS]
      have hden_eq : den_val = 2 * x * (α - β) * t / (A1 * A2 * A3) := by
        dsimp only [den_val]
        rw [← hA1, ← hA2, ← hA3, ← hS]
        field_simp [hS_ne, hc1, hc2, hc3]
        rw [hA1, hA2, hA3, hS]
        ring
      have hden_ne : den_val ≠ 0 := by
        rw [hden_eq]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx.ne')
          (by linarith)) ht.ne') (mul_ne_zero (mul_ne_zero hc1 hc2) hc3)
      have hquot := hnum_fan.div hden_fan hden_ne
      have hfin := (tendsto_const_nhds (x := β)).add (hquot.const_mul (α - β))
      have halg_lim : β + (α - β) * ((1 / (α * t - x) - 1 / (α * t + x)) / den_val) = x / t := by
        rw [hden_eq, ← hA1, ← hA2]
        have hαβ_ne : α - β ≠ 0 := by linarith
        field_simp [hc1, hc2, hc3, hx.ne', ht.ne', hαβ_ne]
        rw [hA1, hA2, hA3]
        ring
      rw [halg_lim] at hfin
      refine hfin.congr' (hhc_eq.mp (eventually_nhdsWithin_of_forall fun ε hε_pos hhc ↦ ?_))
      rw [mem_Ioi] at hε_pos
      dsimp only [Pi.div_apply]; rw [hhc]
      congr 2
      have hscale_ne : 2 * ε * t * riemannHeatKernel ε x t ≠ 0 :=
        mul_ne_zero (by positivity) (riemannHeatKernel_pos hε_pos ht x).ne'
      rw [div_div_div_cancel_right₀ hscale_ne]
    · -- Resonant rarefaction `α + β = 0` (`β = -α < 0`, `0 < x < α * t`):
      have hβ_eq : β = -α := by push Not at hsum; linarith
      have hnegβ : -β = α := by linarith
      have hres_term : Tendsto (fun ε : ℝ ↦
          ((β * (β * t - x) / ε) * riemannHeatMode ε (-β) (-x) t +
            2 * β * t * riemannHeatKernel ε x t) /
            (2 * ε * t * riemannHeatKernel ε x t))
          (𝓝[>] 0) (𝓝 (-(2 * α * t) / (α * t + x) ^ 2)) := by
        have harg2 := tendsto_const_div_sqrt_two_eps_nhdsGT (c := α * t + x) (by linarith) ht
        have hm2 := (tendsto_sq_mul_one_sub_mul_millsRatio_atTop.comp harg2).const_mul
          (-(2 * α * t) / (α * t + x) ^ 2)
        rw [mul_one] at hm2
        refine hm2.congr' (eventually_nhdsWithin_of_forall fun ε hε_pos ↦ ?_)
        rw [mem_Ioi] at hε_pos
        dsimp only [Function.comp_def]
        rw [hnegβ, riemannHeatMode_eq_sqrt_mul_heatKernel_mul_millsRatio hε_pos ht α (-x),
          riemannHeatKernel_neg_x, hβ_eq]
        obtain ⟨σ, hσ_def⟩ : ∃ σ, σ = Real.sqrt (2 * ε * t) := ⟨_, rfl⟩
        obtain ⟨G, hG_def⟩ : ∃ G, G = riemannHeatKernel ε x t := ⟨_, rfl⟩
        obtain ⟨C, hC_def⟩ : ∃ C, C = α * t + x := ⟨_, rfl⟩
        have hσ_pos : 0 < σ := by rw [hσ_def]; exact Real.sqrt_pos.mpr (by positivity)
        have hσ_sq : σ ^ 2 = 2 * ε * t := by rw [hσ_def]; exact Real.sq_sqrt (by positivity)
        have hG_ne : G ≠ 0 := by rw [hG_def]; exact (riemannHeatKernel_pos hε_pos ht x).ne'
        have hc2 : C ≠ 0 := by rw [hC_def]; linarith
        have h1 : α * t - -x = C := by rw [hC_def]; ring
        rw [← hσ_def, ← hG_def, h1, ← hC_def]
        have hε_eq : ε = σ ^ 2 / (2 * t) := by rw [hσ_sq]; field_simp [ht.ne']
        have h2εt_eq : 2 * ε * t = σ ^ 2 := hσ_sq.symm
        rw [h2εt_eq, hε_eq]
        field_simp [hσ_pos.ne', ht.ne', hc2, hG_ne]
        rw [hC_def]
        ring
      set den_res := 1 / (α * t - x) + 1 / (α * t + x) + -(2 * α * t) / (α * t + x) ^ 2
      have hden_fan : Tendsto (fun ε : ℝ ↦
          riemannRobinHeatSol ε α β x t / (2 * ε * t * riemannHeatKernel ε x t))
          (𝓝[>] 0) (𝓝 den_res) := by
        have h := (hM1.add hM2).add hres_term
        have hc : 1 / (α * t - 1 * x) + 1 / (α * t - -1 * x) +
            -(2 * α * t) / (α * t + x) ^ 2 = den_res := by
          dsimp only [den_res]; ring_nf
        rw [hc] at h
        refine h.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
        simp only [riemannRobinHeatSol_def, hsum, ↓reduceIte]
        rw [hnegβ]
        simp only [one_mul, neg_one_mul]
        ring
      have hc1 : α * t - x ≠ 0 := by linarith
      have hc1' : -x + α * t ≠ 0 := by linarith
      have hc2 : α * t + x ≠ 0 := by linarith
      have hc2' : x + α * t ≠ 0 := by linarith
      have hden_eq : den_res = 4 * α * x * t / ((α * t - x) * (α * t + x) ^ 2) := by
        dsimp only [den_res]
        field_simp [hc1, hc1', hc2, hc2']
        ring
      have hden_ne : den_res ≠ 0 := by
        rw [hden_eq]
        exact div_ne_zero (by positivity) (mul_ne_zero hc1 (pow_ne_zero 2 hc2))
      have hquot := hnum_fan.div hden_fan hden_ne
      have hfin := (tendsto_const_nhds (x := β)).add (hquot.const_mul (α - β))
      have halg_lim : β + (α - β) * ((1 / (α * t - x) - 1 / (α * t + x)) / den_res) = x / t := by
        rw [hden_eq, hβ_eq]
        field_simp [hc1, hc1', hc2, hc2', hx.ne', ht.ne', hα_pos.ne']
        ring
      rw [halg_lim] at hfin
      refine hfin.congr' (hhc_eq.mp (eventually_nhdsWithin_of_forall fun ε hε_pos hhc ↦ ?_))
      rw [mem_Ioi] at hε_pos
      dsimp only [Pi.div_apply]; rw [hhc]
      congr 2
      have hscale_ne : 2 * ε * t * riemannHeatKernel ε x t ≠ 0 :=
        mul_ne_zero (by positivity) (riemannHeatKernel_pos hε_pos ht x).ne'
      rw [div_div_div_cancel_right₀ hscale_ne]

/-- The single Rankine–Hugoniot ray `{p ∈ ℝ × ℝ | p.1 = s * p.2}` has 2D Lebesgue measure zero for
every speed `s : ℝ`. -/
theorem volume_shockRay_eq_zero (s : ℝ) :
    volume {p : ℝ × ℝ | p.1 = s * p.2} = 0 := by
  let S := {p : ℝ × ℝ | p.1 = s * p.2}
  have hmeas : MeasurableSet S := isClosed_eq continuous_fst (continuous_const.mul continuous_snd)
    |>.measurableSet
  -- Swap `(x, t) ↔ (t, x)` and integrate the indicator over `t`, where each slice is `{s * t}`!
  have heq : volume S = ∫⁻ t : ℝ, volume {x : ℝ | x = s * t} := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_apply_symm hmeas]
    rfl
  rw [heq]
  simp only [ofPred_eq_eq_singleton, Real.volume_singleton, lintegral_zero]

/-- **Pointwise convergence outside the shock ray and almost-everywhere convergence on
`quarterPlane` (`main.tex`, lines 854–859)**: for ALL constant `(u₀_val, u_b_val) ∈ ℝ^2`, at every
`(x, t) ∈ quarterPlane` with `x ≠ riemannShockSpeed k j u₀_val u_b_val * t` (and `x ≠ \bar{u}_0 t`,
`x ≠ \bar{u}_b t`, hence almost everywhere on `quarterPlane`), `riemannViscousVelocity →
variationalVelocity` and `riemannViscousStress → variationalStress` as `ε → 0^+`! -/
theorem riemannViscous_tendsto_ae (k c u₀_val u_b_val : ℝ) (j : ℕ) :
    ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ quarterPlane →
      Tendsto (fun ε ↦ riemannViscousVelocity ε k j u₀_val u_b_val p.1 p.2)
        (𝓝[>] 0) (𝓝 (variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) p.1 p.2)) ∧
      Tendsto (fun ε ↦ riemannViscousStress ε k c j u₀_val u_b_val p.1 p.2)
        (𝓝[>] 0) (𝓝 (variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) p.1 p.2)) := by
  set α := shiftedBurgersVel k j u₀_val
  set β := shiftedBurgersVel k j u_b_val
  set s := riemannShockSpeed k j u₀_val u_b_val
  -- Exclude the three measure-zero rays `x = α t`, `x = β t`, and `x = s t`
  have hnull : volume ({p : ℝ × ℝ | p.1 = α * p.2} ∪
      {p : ℝ × ℝ | p.1 = β * p.2} ∪ {p : ℝ × ℝ | p.1 = s * p.2}) = 0 := by
    refine measure_union_null (measure_union_null (volume_shockRay_eq_zero α)
      (volume_shockRay_eq_zero β)) (volume_shockRay_eq_zero s)
  rw [← compl_mem_ae_iff] at hnull
  filter_upwards [hnull] with ⟨x, t⟩ hnot ⟨hx, ht⟩
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hnot
  obtain ⟨⟨hne_α, hne_β⟩, hne_s⟩ := hnot
  -- Suffices to show `hopfColeVelocity → variationalSlope` at `(x, t)`
  suffices hslope : Tendsto
      (fun ε ↦ hopfColeVelocity ε (riemannRobinHeatSol ε α β) x t)
      (𝓝[>] 0) (𝓝 (variationalSlope k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t)) by
    have hu : Tendsto (fun ε ↦ riemannViscousVelocity ε k j u₀_val u_b_val x t)
        (𝓝[>] 0) (𝓝 (variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t)) :=
      hslope.add_const _
    have hcont_st : Continuous (levelSetStress k c j) :=
      (continuous_const.mul continuous_id).add continuous_const
    exact ⟨hu, hcont_st.continuousAt.tendsto.comp hu⟩
  obtain ⟨hreg1, hreg2, hreg3⟩ := tendsto_hopfCole_riemannRobinHeatSol_regimes hx ht α β
  -- Partition `(x, t)` outside `{x = α t} ∪ {x = β t} ∪ {x = s t}` into the three regimes!
  rcases lt_or_gt_of_ne (Ne.symm hne_α) with hα_lt_x | hx_lt_α
  · -- `α * t < x`: compare `riemannAmin α x t` vs `riemannB0 β x t`
    by_cases hβ_cond : 0 < β ∧ x < β * t
    · obtain ⟨hβ_pos, hx_lt_β⟩ := hβ_cond
      have hα_lt_β : α < β := (mul_lt_mul_iff_left₀ ht).mp (lt_trans hα_lt_x hx_lt_β)
      rcases le_or_gt (α + β) 0 with hsum_le | hsum_pos
      · -- `0 < β` and `α + β ≤ 0`: Regime I (`riemannAmin < riemannB0`)
        have hAB : riemannAmin α x t < riemannB0 β x t := by
          simp_rw [riemannAmin_def, riemannB0_def]
          simp only [hα_lt_x.le, hβ_pos, hx_lt_β, and_self, ↓reduceIte]
          have hid : (β * x - β ^ 2 * t / 2) - (α * x - α ^ 2 * t / 2) =
              (β - α) * (x - (α + β) * t / 2) := by ring
          have h2 : 0 < x - (α + β) * t / 2 := by
            have : (α + β) * t / 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hsum_le ht.le) zero_le_two
            linarith
          nlinarith
        have hconst := riemannConstantRegimes_velocity_stress k c u₀_val u_b_val j
          (Or.inr (Or.inr ⟨hβ_pos, hsum_le⟩)) x hx t ht
        have hp_eq : variationalSlope k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = α := by
          have := hconst.2.1
          simp_rw [variationalVelocity_def] at this
          dsimp only [α, shiftedBurgersVel_def]
          linarith
        rw [hp_eq]
        exact hreg1 ⟨hα_lt_x, hAB⟩
      · -- `α < β` and `0 < α + β` (Case 6): split at `x < s * t` vs `s * t < x`!
        have hs_eq : s = (α + β) / 2 := riemannShockSpeed_eq_avg_bar k j u₀_val u_b_val
        have hc6 := riemannCase6_velocity_stress k c u₀_val u_b_val j hα_lt_β hsum_pos
        rcases lt_or_gt_of_ne hne_s with hx_lt_s | hs_lt_x
        · -- `x < s * t`: Regime II (`riemannB0 < riemannAmin`), slope `= β`
          have hBA : riemannB0 β x t < riemannAmin α x t := by
            simp_rw [riemannAmin_def, riemannB0_def]
            simp only [hα_lt_x.le, hβ_pos, hx_lt_β, and_self, ↓reduceIte]
            have hid : (α * x - α ^ 2 * t / 2) - (β * x - β ^ 2 * t / 2) =
                (β - α) * (s * t - x) := by rw [hs_eq]; ring
            nlinarith
          have hp_eq : variationalSlope k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = β := by
            have hu := (hc6.2.1 x t ht hx hx_lt_s).1
            simp_rw [variationalVelocity_def] at hu
            dsimp only [β, shiftedBurgersVel_def]
            linarith
          rw [hp_eq]
          exact hreg2 ⟨hβ_pos, hx_lt_β, hsum_pos, hBA⟩
        · -- `s * t < x`: Regime I (`riemannAmin < riemannB0`), slope `= α`
          have hAB : riemannAmin α x t < riemannB0 β x t := by
            simp_rw [riemannAmin_def, riemannB0_def]
            simp only [hα_lt_x.le, hβ_pos, hx_lt_β, and_self, ↓reduceIte]
            have hid : (β * x - β ^ 2 * t / 2) - (α * x - α ^ 2 * t / 2) =
                (β - α) * (x - s * t) := by rw [hs_eq]; ring
            nlinarith
          have hp_eq : variationalSlope k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = α := by
            have hu := (hc6.2.2 x t ht hs_lt_x).1
            simp_rw [variationalVelocity_def] at hu
            dsimp only [α, shiftedBurgersVel_def]
            linarith
          rw [hp_eq]
          exact hreg1 ⟨hα_lt_x, hAB⟩
    · -- `¬ (0 < β ∧ x < β * t)`: `riemannB0 = x^2 / (2 t) > riemannAmin` (Regime I!)
      have hAB : riemannAmin α x t < riemannB0 β x t := by
        simp_rw [riemannAmin_def, riemannB0_def]
        simp only [hα_lt_x.le, hβ_cond, ↓reduceIte]
        have hid : x ^ 2 / (2 * t) - (α * x - α ^ 2 * t / 2) =
            (x - α * t) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
        have hpos_q : 0 < (x - α * t) ^ 2 / (2 * t) :=
          div_pos (pow_pos (by linarith) 2) (by positivity)
        linarith
      have hev_clean :
          (fun z ↦ variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t) =ᶠ[𝓝 x]
            fun z ↦ α * z + (-α ^ 2 * t / 2) := by
        have hnhds_β : {z : ℝ | ¬ (0 < β ∧ z < β * t)} ∈ 𝓝 x := by
          rcases le_or_gt β 0 with hβ0 | hβ_pos
          · exact Filter.Eventually.of_forall fun z h ↦ not_lt.mpr hβ0 h.1
          · have hge : β * t ≤ x := not_lt.mp (fun hlt ↦ hβ_cond ⟨hβ_pos, hlt⟩)
            have hgt : β * t < x := lt_of_le_of_ne hge (Ne.symm hne_β)
            filter_upwards [Ioi_mem_nhds hgt] with z hz h
            rw [mem_Ioi] at hz
            exact not_lt.mpr hz.le h.2
        filter_upwards [Ioi_mem_nhds hx, Ioi_mem_nhds hα_lt_x, hnhds_β] with z hz0 hz_α hz_notβ
        rw [mem_Ioi] at hz0 hz_α
        rw [variationalPotential_const_eq_min k u₀_val u_b_val j hz0 ht]
        change min (riemannAmin α z t) (riemannB0 β z t) = _
        simp_rw [riemannAmin_def, riemannB0_def]
        simp only [hz_α.le, hz_notβ, ↓reduceIte]
        have hle_z : α * z - α ^ 2 * t / 2 ≤ z ^ 2 / (2 * t) := by
          have hsq : 0 ≤ (z - α * t) ^ 2 / (2 * t) := by positivity
          have hid : z ^ 2 / (2 * t) - (α * z - α ^ 2 * t / 2) =
              (z - α * t) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
          linarith
        rw [min_eq_left hle_z]
        ring
      have hp_eq := (variationalVelocity_stress_of_potential_eventually_affine (c := c) hev_clean).1
      rw [hp_eq]
      exact hreg1 ⟨hα_lt_x, hAB⟩
  · -- `x < α * t` (so `0 < α`): either `x < β * t` (Regime II) or `max β 0 * t < x` (Regime III)!
    have hα_pos : 0 < α := pos_of_mul_pos_left (lt_trans hx hx_lt_α) ht.le
    rcases le_or_gt β 0 with hβ_le | hβ_pos
    · -- `β ≤ 0 < α` (Case 4 rarefaction sector `0 < x < α * t`): Regime III, slope `= x / t`
      have hmax : max β 0 * t < x := by rw [max_eq_right hβ_le, zero_mul]; exact hx
      have hc4 :=
        (riemannCase4_velocity_stress k c u₀_val u_b_val j hβ_le hα_pos).1 x t ht hx hx_lt_α
      have hp_eq : variationalSlope k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = x / t := by
        have hu := hc4.2.1
        simp_rw [variationalVelocity_def] at hu
        linarith
      rw [hp_eq]
      exact hreg3 ⟨hα_pos, hmax, hx_lt_α⟩
    · -- `0 < β` and `x < α * t`: split at `x < β * t` vs `β * t < x`!
      rcases lt_or_gt_of_ne hne_β with hx_lt_β | hβ_lt_x
      · -- `x < β * t` and `x < α * t` (`0 < α, 0 < β`, so `0 < α + β`): Regime II, slope `= β`
        have hsum_pos : 0 < α + β := add_pos hα_pos hβ_pos
        have hBA : riemannB0 β x t < riemannAmin α x t := by
          simp_rw [riemannAmin_def, riemannB0_def]
          have hnα : ¬ α * t ≤ x := not_le.mpr hx_lt_α
          simp only [hnα, hβ_pos, hx_lt_β, and_self, ↓reduceIte]
          have hid : x ^ 2 / (2 * t) - (β * x - β ^ 2 * t / 2) =
              (x - β * t) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
          have hpos_q : 0 < (x - β * t) ^ 2 / (2 * t) :=
            div_pos (sq_pos_of_ne_zero (by linarith)) (by positivity)
          linarith
        have hev :
            (fun z ↦ variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t) =ᶠ[𝓝 x]
              fun z ↦ β * z + (-β ^ 2 * t / 2) := by
          filter_upwards [Ioi_mem_nhds hx, Iio_mem_nhds hx_lt_α, Iio_mem_nhds hx_lt_β]
            with z hz0 hz_α hz_β
          rw [mem_Ioi] at hz0
          rw [mem_Iio] at hz_α hz_β
          rw [variationalPotential_const_eq_min k u₀_val u_b_val j hz0 ht]
          change min (riemannAmin α z t) (riemannB0 β z t) = _
          simp_rw [riemannAmin_def, riemannB0_def]
          simp only [not_le.mpr hz_α, hβ_pos, hz_β, and_self, ↓reduceIte]
          have hle_z : β * z - β ^ 2 * t / 2 ≤ z ^ 2 / (2 * t) := by
            have hsq : 0 ≤ (z - β * t) ^ 2 / (2 * t) := by positivity
            have hid : z ^ 2 / (2 * t) - (β * z - β ^ 2 * t / 2) =
                (z - β * t) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
            linarith
          rw [min_eq_right hle_z]
          ring
        have hp_eq := (variationalVelocity_stress_of_potential_eventually_affine (c := c) hev).1
        rw [hp_eq]
        exact hreg2 ⟨hβ_pos, hx_lt_β, hsum_pos, hBA⟩
      · -- `β * t < x < α * t` (Case 3 rarefaction sector): Regime III, slope `= x / t`
        have hmax : max β 0 * t < x := by rw [max_eq_left hβ_pos.le]; exact hβ_lt_x
        have hβ_lt_α : β < α := (mul_lt_mul_iff_left₀ ht).mp (lt_trans hβ_lt_x hx_lt_α)
        have hc3 := (riemannCase3_velocity_stress k c u₀_val u_b_val j hβ_pos hβ_lt_α).2.1
          x t ht hβ_lt_x hx_lt_α
        have hp_eq : variationalSlope k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = x / t := by
          have hu := hc3.1
          simp_rw [variationalVelocity_def] at hu
          linarith
        rw [hp_eq]
        exact hreg3 ⟨hα_pos, hmax, hx_lt_α⟩

/-- **Distributional convergence of `(riemannViscousVelocity, riemannViscousStress)` (`main.tex`,
lines 856–858)**: for every continuous compactly supported test function `φ` on `quarterPlane` and
every sequence `ε_n → 0^+`, `∫∫ u^{ε_n} φ → ∫∫ u φ` and `∫∫ σ^{ε_n} φ → ∫∫ σ φ` (with explicit
`#3132` `IntegrableOn` guards). -/
theorem riemannViscous_tendsto_distributions (k c u₀_val u_b_val : ℝ) (j : ℕ)
    {εSeq : ℕ → ℝ} (hε_pos : ∀ n, 0 < εSeq n) (hε_lim : Tendsto εSeq atTop (𝓝 0))
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_comp : HasCompactSupport φ) :
    let u := variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val)
    let σ := variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val)
    (∀ n, IntegrableOn (fun p : ℝ × ℝ ↦
        riemannViscousVelocity (εSeq n) k j u₀_val u_b_val p.1 p.2 * φ p) quarterPlane volume ∧
      IntegrableOn (fun p : ℝ × ℝ ↦
        riemannViscousStress (εSeq n) k c j u₀_val u_b_val p.1 p.2 * φ p) quarterPlane volume) ∧
    IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * φ p) quarterPlane volume ∧
    IntegrableOn (fun p : ℝ × ℝ ↦ σ p.1 p.2 * φ p) quarterPlane volume ∧
    Tendsto (fun n ↦ ∫ p in quarterPlane,
      riemannViscousVelocity (εSeq n) k j u₀_val u_b_val p.1 p.2 * φ p)
      atTop (𝓝 (∫ p in quarterPlane, u p.1 p.2 * φ p)) ∧
    Tendsto (fun n ↦ ∫ p in quarterPlane,
      riemannViscousStress (εSeq n) k c j u₀_val u_b_val p.1 p.2 * φ p)
      atTop (𝓝 (∫ p in quarterPlane, σ p.1 p.2 * φ p)) := by
  set α := shiftedBurgersVel k j u₀_val
  set β := shiftedBurgersVel k j u_b_val
  set u := variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val)
  set σ := variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val)
  set M_u := max |α| |β| + |k| + 1
  have hMu_pos : 0 < M_u := by dsimp only [M_u]; positivity
  set M_σ := |k| * M_u + |c| + 1
  have hφ_int : IntegrableOn φ quarterPlane volume :=
    (hφ_cont.integrable_of_hasCompactSupport hφ_comp).integrableOn
  -- Uniform bound `|u^ε(x, t)| ≤ M_u` and `|σ^ε(x, t)| ≤ M_σ` on `quarterPlane`
  have hub_visc : ∀ n, ∀ p ∈ quarterPlane,
      |riemannViscousVelocity (εSeq n) k j u₀_val u_b_val p.1 p.2| ≤ M_u ∧
      |riemannViscousStress (εSeq n) k c j u₀_val u_b_val p.1 p.2| ≤ M_σ := by
    intro n ⟨x, t⟩ ⟨hx, ht⟩
    dsimp only at hx ht ⊢
    obtain ⟨_, _, _, _, hmin, hmax⟩ :=
      riemannRobinHeatSol_pos_and_hopfCole_bounds (hε_pos n) ht α β hx.le
    have hv_abs : |hopfColeVelocity (εSeq n) (riemannRobinHeatSol (εSeq n) α β) x t| ≤
        max |α| |β| := by
      rw [abs_le]
      constructor
      · rcases min_choice α β with h | h <;> rw [h] at hmin
        · linarith [neg_abs_le α, le_max_left |α| |β|]
        · linarith [neg_abs_le β, le_max_right |α| |β|]
      · rcases max_choice α β with h | h <;> rw [h] at hmax
        · linarith [le_abs_self α, le_max_left |α| |β|]
        · linarith [le_abs_self β, le_max_right |α| |β|]
    have hu_le : |riemannViscousVelocity (εSeq n) k j u₀_val u_b_val x t| ≤ M_u := by
      simp_rw [riemannViscousVelocity_def, viscousLevelSetVelocity_def]
      have htri := abs_add_le
        (hopfColeVelocity (εSeq n) (riemannRobinHeatSol (εSeq n) α β) x t)
        ((-1 : ℝ) ^ (j + 1) * k)
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at htri
      dsimp only [M_u]
      linarith
    refine ⟨hu_le, ?_⟩
    change |(-1 : ℝ) ^ (j + 1) * k *
      riemannViscousVelocity (εSeq n) k j u₀_val u_b_val x t + c| ≤ M_σ
    have htri := abs_add_le
      ((-1 : ℝ) ^ (j + 1) * k * riemannViscousVelocity (εSeq n) k j u₀_val u_b_val x t) c
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at htri
    have hm := mul_le_mul_of_nonneg_left hu_le (abs_nonneg k)
    dsimp only [M_σ]
    linarith
  -- Measurability of each smooth `u^{ε_n}, σ^{ε_n}` on `quarterPlane`
  have hmeas_u : ∀ n, AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ riemannViscousVelocity (εSeq n) k j u₀_val u_b_val p.1 p.2)
      (volume.restrict quarterPlane) := by
    intro n
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ ↦ riemannViscousVelocity (εSeq n) k j u₀_val u_b_val p.1 p.2)
        quarterPlane := by
      intro p ⟨hx, ht⟩
      simp_rw [riemannViscousVelocity_def, viscousLevelSetVelocity_def, hopfColeVelocity_def]
      -- Use the algebraic formula `β + (α - β) * ((E_+ - E_-) / w)` on `quarterPlane`!
      have heq_on : Set.EqOn
          (fun q : ℝ × ℝ ↦ -2 * εSeq n *
            deriv (fun z ↦ riemannRobinHeatSol (εSeq n) α β z q.2) q.1 /
              riemannRobinHeatSol (εSeq n) α β q.1 q.2 + (-1 : ℝ) ^ (j + 1) * k)
          (fun q : ℝ × ℝ ↦ (β + (α - β) *
            ((riemannHeatMode (εSeq n) α q.1 q.2 - riemannHeatMode (εSeq n) α (-q.1) q.2) /
              riemannRobinHeatSol (εSeq n) α β q.1 q.2)) + (-1 : ℝ) ^ (j + 1) * k)
          quarterPlane := by
        rintro ⟨z, s⟩ ⟨hz, hs⟩
        exact congrArg (· + (-1 : ℝ) ^ (j + 1) * k)
          (riemannRobinHeatSol_pos_and_hopfCole_bounds (hε_pos n) hs α β hz.le).2.2.2.1
      refine ContinuousWithinAt.congr ?_ (fun q hq ↦ heq_on hq) (heq_on ⟨hx, ht⟩)
      have hc_mode : ∀ γ sgn : ℝ, ContinuousAt
          (fun q : ℝ × ℝ ↦ riemannHeatMode (εSeq n) γ (sgn * q.1) q.2) p := by
        intro γ sgn
        simp_rw [riemannHeatMode_def]
        have h1 : ContinuousAt
            (fun q : ℝ × ℝ ↦
              Real.exp (-(γ * (sgn * q.1) - γ ^ 2 * q.2 / 2) / (2 * εSeq n))) p :=
          (Real.continuous_exp.comp
            ((((continuous_const.mul (continuous_const.mul continuous_fst)).sub
              ((continuous_const.mul continuous_snd).div_const 2)).neg).div_const
                (2 * εSeq n))).continuousAt
        have h2 : ContinuousAt
            (fun q : ℝ × ℝ ↦
              gaussianQ ((γ * q.2 - sgn * q.1) / Real.sqrt (2 * εSeq n * q.2))) p :=
          continuous_gaussianQ.continuousAt.comp
            (((continuous_const.mul continuous_snd).sub
              (continuous_const.mul continuous_fst)).continuousAt.div
                ((continuous_const.mul continuous_snd).sqrt.continuousAt)
                (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos (hε_pos n)) ht)).ne')
        exact h1.fun_mul h2
      have hc_ker : ContinuousAt
          (fun q : ℝ × ℝ ↦ riemannHeatKernel (εSeq n) q.1 q.2) p := by
        simp_rw [riemannHeatKernel_def]
        have hrad_p : 0 < 4 * Real.pi * εSeq n * p.2 :=
          mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (hε_pos n)) ht
        have h1 : ContinuousAt
            (fun q : ℝ × ℝ ↦ (Real.sqrt (4 * Real.pi * εSeq n * q.2))⁻¹) p :=
          ((continuous_const.mul continuous_snd).sqrt.continuousAt).inv₀
            (Real.sqrt_pos.mpr hrad_p).ne'
        have h2 : ContinuousAt
            (fun q : ℝ × ℝ ↦ Real.exp (-q.1 ^ 2 / (4 * εSeq n * q.2))) p :=
          Real.continuous_exp.continuousAt.comp
            ((continuous_fst.pow 2).neg.continuousAt.div
              (continuous_const.mul continuous_snd).continuousAt
              (mul_pos (mul_pos (by norm_num) (hε_pos n)) ht).ne')
        exact h1.fun_mul h2
      have hc_w : ContinuousAt
          (fun q : ℝ × ℝ ↦ riemannRobinHeatSol (εSeq n) α β q.1 q.2) p := by
        by_cases hsum : α + β ≠ 0
        · have hw_eq : (fun q : ℝ × ℝ ↦ riemannRobinHeatSol (εSeq n) α β q.1 q.2) =
              fun q ↦ riemannHeatMode (εSeq n) α (1 * q.1) q.2 +
                ((α - β) / (α + β)) * riemannHeatMode (εSeq n) α ((-1) * q.1) q.2 +
                (2 * β / (α + β)) * riemannHeatMode (εSeq n) (-β) ((-1) * q.1) q.2 := by
            ext q; simp only [riemannRobinHeatSol_def, ne_eq, hsum, not_false_eq_true, ↓reduceIte,
              one_mul, neg_one_mul]
          rw [hw_eq]
          exact ((hc_mode α 1).fun_add (continuousAt_const.fun_mul (hc_mode α (-1)))).fun_add
            (continuousAt_const.fun_mul (hc_mode (-β) (-1)))
        · have hw_eq : (fun q : ℝ × ℝ ↦ riemannRobinHeatSol (εSeq n) α β q.1 q.2) =
              fun q ↦ riemannHeatMode (εSeq n) (-β) (1 * q.1) q.2 +
                (1 + β * (β * q.2 - q.1) / εSeq n) *
                  riemannHeatMode (εSeq n) (-β) ((-1) * q.1) q.2 +
                (2 * β * q.2) * riemannHeatKernel (εSeq n) q.1 q.2 := by
            ext q; simp only [riemannRobinHeatSol_def, hsum, ↓reduceIte, one_mul, neg_one_mul]
          rw [hw_eq]
          have hp1 : ContinuousAt (fun q : ℝ × ℝ ↦ 1 + β * (β * q.2 - q.1) / εSeq n) p :=
            (continuous_const.add (((continuous_const.mul
              ((continuous_const.mul continuous_snd).sub continuous_fst))).div_const
                (εSeq n))).continuousAt
          have hp2 : ContinuousAt (fun q : ℝ × ℝ ↦ 2 * β * q.2) p :=
            (continuous_const.mul continuous_snd).continuousAt
          exact ((hc_mode (-β) 1).fun_add (hp1.fun_mul (hc_mode (-β) (-1)))).fun_add
            (hp2.fun_mul hc_ker)
      have hw_ne : riemannRobinHeatSol (εSeq n) α β p.1 p.2 ≠ 0 :=
        (riemannRobinHeatSol_pos_and_hopfCole_bounds (hε_pos n) ht α β hx.le).2.2.1.ne'
      have hc_num : ContinuousAt
          (fun q : ℝ × ℝ ↦ riemannHeatMode (εSeq n) α (1 * q.1) q.2 -
            riemannHeatMode (εSeq n) α ((-1) * q.1) q.2) p :=
        (hc_mode α 1).fun_sub (hc_mode α (-1))
      simp only [one_mul, neg_one_mul] at hc_num
      exact ((continuousAt_const.fun_add
        (continuousAt_const.fun_mul (hc_num.div hc_w hw_ne))).fun_add
          continuousAt_const).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_quarterPlane
  have hmeas_σ : ∀ n, AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ riemannViscousStress (εSeq n) k c j u₀_val u_b_val p.1 p.2)
      (volume.restrict quarterPlane) := fun n ↦
    ((hmeas_u n).const_mul ((-1 : ℝ) ^ (j + 1) * k)).add_const c
  -- Almost-everywhere sequential convergence along `εSeq → 0^+`
  have hε_gt : Tendsto εSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Filter.Eventually.of_forall hε_pos⟩
  have hae_seq : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict quarterPlane),
      Tendsto (fun n ↦ riemannViscousVelocity (εSeq n) k j u₀_val u_b_val p.1 p.2)
        atTop (𝓝 (u p.1 p.2)) ∧
      Tendsto (fun n ↦ riemannViscousStress (εSeq n) k c j u₀_val u_b_val p.1 p.2)
        atTop (𝓝 (σ p.1 p.2)) := by
    rw [ae_restrict_iff' measurableSet_quarterPlane]
    filter_upwards [riemannViscous_tendsto_ae k c u₀_val u_b_val j] with p hp hp_mem
    obtain ⟨hu_p, hσ_p⟩ := hp hp_mem
    exact ⟨hu_p.comp hε_gt, hσ_p.comp hε_gt⟩
  have hmeas_lim_u : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2)
      (volume.restrict quarterPlane) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_u (hae_seq.mono fun _ h ↦ h.1)
  have hmeas_lim_σ : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ σ p.1 p.2)
      (volume.restrict quarterPlane) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_σ (hae_seq.mono fun _ h ↦ h.2)
  -- Integrability and dominated convergence for `u^{ε_n} φ` and `σ^{ε_n} φ`
  have hint_visc : ∀ n, IntegrableOn (fun p : ℝ × ℝ ↦
      riemannViscousVelocity (εSeq n) k j u₀_val u_b_val p.1 p.2 * φ p) quarterPlane volume ∧
    IntegrableOn (fun p : ℝ × ℝ ↦
      riemannViscousStress (εSeq n) k c j u₀_val u_b_val p.1 p.2 * φ p) quarterPlane volume := by
    intro n
    refine ⟨?_, ?_⟩
    · refine Integrable.mono' (hφ_int.norm.const_mul M_u)
        ((hmeas_u n).mul hφ_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_quarterPlane] with p hp
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hub_visc n p hp).1 (norm_nonneg _)
    · refine Integrable.mono' (hφ_int.norm.const_mul M_σ)
        ((hmeas_σ n).mul hφ_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_quarterPlane] with p hp
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hub_visc n p hp).2 (norm_nonneg _)
  have hae_lim_bdd : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict quarterPlane),
      |u p.1 p.2| ≤ M_u ∧ |σ p.1 p.2| ≤ M_σ := by
    filter_upwards [ae_restrict_mem measurableSet_quarterPlane, hae_seq] with p hp ⟨hu_p, hσ_p⟩
    exact ⟨le_of_tendsto hu_p.abs (Filter.Eventually.of_forall fun n ↦ (hub_visc n p hp).1),
      le_of_tendsto hσ_p.abs (Filter.Eventually.of_forall fun n ↦ (hub_visc n p hp).2)⟩
  have hint_u : IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * φ p) quarterPlane volume := by
    refine Integrable.mono' (hφ_int.norm.const_mul M_u)
      (hmeas_lim_u.mul hφ_int.aestronglyMeasurable) ?_
    filter_upwards [hae_lim_bdd] with p hp
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hp.1 (norm_nonneg _)
  have hint_σ : IntegrableOn (fun p : ℝ × ℝ ↦ σ p.1 p.2 * φ p) quarterPlane volume := by
    refine Integrable.mono' (hφ_int.norm.const_mul M_σ)
      (hmeas_lim_σ.mul hφ_int.aestronglyMeasurable) ?_
    filter_upwards [hae_lim_bdd] with p hp
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _)
  have hconv_u := tendsto_integral_of_dominated_convergence
    (fun p ↦ M_u * ‖φ p‖)
    (fun n ↦ (hmeas_u n).mul hφ_int.aestronglyMeasurable)
    (hφ_int.norm.const_mul M_u)
    (fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_quarterPlane] with p hp
      dsimp only [Pi.mul_apply]
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hub_visc n p hp).1 (norm_nonneg _))
    (hae_seq.mono fun p hp ↦ hp.1.mul_const (φ p))
  have hconv_σ := tendsto_integral_of_dominated_convergence
    (fun p ↦ M_σ * ‖φ p‖)
    (fun n ↦ (hmeas_σ n).mul hφ_int.aestronglyMeasurable)
    (hφ_int.norm.const_mul M_σ)
    (fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_quarterPlane] with p hp
      dsimp only [Pi.mul_apply]
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hub_visc n p hp).2 (norm_nonneg _))
    (hae_seq.mono fun p hp ↦ hp.2.mul_const (φ p))
  exact ⟨hint_visc, hint_u, hint_σ, hconv_u, hconv_σ⟩

/-- **Theorem 4.1 (`theorem_4_1_riemann_vanishing_viscosity`, repaired `main.tex`,
lines 850–911)**:
For ANY constant Riemann initial and boundary states `(u_0, σ_0)` and `(u_b, σ_b)` lying on the
`c`-level set of the `j`-th Riemann invariant:
1. For every `ε > 0`, `(riemannViscousVelocity ε, riemannViscousStress ε)` defined via (3.18) is a
   classical solution of the parabolic elastodynamics system (3.1) on `quarterPlane` with exact
   boundary trace `(u_b, σ_b)` at `x = 0` (`t > 0`) and exact initial trace (`w^ε(x, t) →
   exp(-\bar{u}_0 x₀ / (2 ε))` and `(u^ε(x, t), σ^ε(x, t)) → (u_0, σ_0)` both jointly in
   `quarterPlane` and along `t → 0^+` for every `x₀ > 0`).
2. As `ε → 0^+`, `u^ε(x, t) → variationalVelocity(x, t)` and `σ^ε(x, t) → variationalStress(x, t)`
   pointwise almost everywhere on `quarterPlane` AND in the sense of distributions against every
   compactly supported continuous test function `φ`.
3. The limit `(u, σ)` is given explicitly across all regimes by
   `riemannConstantRegimes_velocity_stress`,
   `riemannCase3_velocity_stress`, `riemannCase4_velocity_stress`, `riemannCase6_velocity_stress`,
   solves system (1.1) weakly on `quarterPlane`, and satisfies the initial condition (1.2). -/
theorem theorem_4_1_riemann_vanishing_viscosity (k c u₀_val u_b_val : ℝ) (j : ℕ) :
    let u := variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val)
    let σ := variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val)
    (∀ ε > 0,
      IsParabolicElastodynamicsSolution ε k quarterPlane
        (riemannViscousVelocity ε k j u₀_val u_b_val)
        (riemannViscousStress ε k c j u₀_val u_b_val) ∧
      (∀ t > 0,
        riemannViscousVelocity ε k j u₀_val u_b_val 0 t = u_b_val ∧
        riemannViscousStress ε k c j u₀_val u_b_val 0 t = levelSetStress k c j u_b_val) ∧
      (∀ x₀ > 0,
        Tendsto (fun p : ℝ × ℝ ↦
            riemannRobinHeatSol ε (shiftedBurgersVel k j u₀_val) (shiftedBurgersVel k j u_b_val)
              p.1 p.2)
          (𝓝[quarterPlane] (x₀, 0))
          (𝓝 (Real.exp (-shiftedBurgersVel k j u₀_val * x₀ / (2 * ε)))) ∧
        Tendsto (fun t ↦
            riemannRobinHeatSol ε (shiftedBurgersVel k j u₀_val) (shiftedBurgersVel k j u_b_val)
              x₀ t)
          (𝓝[>] 0)
          (𝓝 (Real.exp (-shiftedBurgersVel k j u₀_val * x₀ / (2 * ε)))) ∧
        Tendsto (fun p : ℝ × ℝ ↦ riemannViscousVelocity ε k j u₀_val u_b_val p.1 p.2)
          (𝓝[quarterPlane] (x₀, 0)) (𝓝 u₀_val) ∧
        Tendsto (fun p : ℝ × ℝ ↦ riemannViscousStress ε k c j u₀_val u_b_val p.1 p.2)
          (𝓝[quarterPlane] (x₀, 0)) (𝓝 (levelSetStress k c j u₀_val)) ∧
        Tendsto (fun t ↦ riemannViscousVelocity ε k j u₀_val u_b_val x₀ t)
          (𝓝[>] 0) (𝓝 u₀_val) ∧
        Tendsto (fun t ↦ riemannViscousStress ε k c j u₀_val u_b_val x₀ t)
          (𝓝[>] 0) (𝓝 (levelSetStress k c j u₀_val)))) ∧
    (∀ᵐ p : ℝ × ℝ ∂volume, p ∈ quarterPlane →
      Tendsto (fun ε ↦ riemannViscousVelocity ε k j u₀_val u_b_val p.1 p.2)
        (𝓝[>] 0) (𝓝 (u p.1 p.2)) ∧
      Tendsto (fun ε ↦ riemannViscousStress ε k c j u₀_val u_b_val p.1 p.2)
        (𝓝[>] 0) (𝓝 (σ p.1 p.2))) ∧
    IsWeakLevelSetElastodynamicsSolution k c j u σ ∧
    (∀ x₀ > 0,
      let D := {p : ℝ × ℝ | p ∈ quarterPlane ∧
        DifferentiableAt ℝ
          (Function.uncurry (variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val))) p}
      Tendsto (fun p : ℝ × ℝ ↦ u p.1 p.2) (𝓝[D] (x₀, 0)) (𝓝 u₀_val) ∧
      Tendsto (fun p : ℝ × ℝ ↦ σ p.1 p.2) (𝓝[D] (x₀, 0)) (𝓝 (levelSetStress k c j u₀_val))) :=
  ⟨fun _ hε ↦
      let ⟨hpar, hbc⟩ := riemannViscous_parabolic_and_boundary hε j u₀_val u_b_val
      ⟨hpar, hbc, fun _ hx₀ ↦
        let ⟨hwq, hwt⟩ := riemannRobinHeatSol_tendsto_initial hε
          (shiftedBurgersVel k j u₀_val) (shiftedBurgersVel k j u_b_val) hx₀
        let ⟨huq, hσq, hut, hσt⟩ := riemannViscous_initial_trace hε j u₀_val u_b_val hx₀
        ⟨hwq, hwt, huq, hσq, hut, hσt⟩⟩,
    riemannViscous_tendsto_ae k c u₀_val u_b_val j,
    variational_isWeakLevelSetElastodynamicsSolution
      (isBoundedIntegrableInitial_const u₀_val) continuous_const,
    fun _ hx₀ ↦ variationalVelocity_tendsto_initial_at_continuousAt
      (isBoundedIntegrableInitial_const u₀_val) continuous_const hx₀ continuousAt_const⟩

end Papers.arxiv_2408_08748
