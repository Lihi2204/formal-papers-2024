module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Jiang, Xiao Li, Andre Milzarek, Junwen
   Qiu, "A Generalized Version of Chung's Lemma and its Applications", arXiv:2406.05637,
   https://arxiv.org/abs/2406.05637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05637.DescentBase
public import Papers.arxiv_2406_05637.DescentRR

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Nonlinear-to-Linear PL Relaxation, SGD/RR Constants, and Noise-Free GD Rates

This module formalizes the nonlinear-to-linear $(\theta, \mu)$-PL relaxation roadmap, the
canonical parameter packages and maximum step-size bounds for SGD and Random Reshuffling,
deterministic noise-free gradient descent convergence rates, and concrete non-vacuous quadratic
witnesses in Lean 4 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05637.plAuxFactor`, `Papers.arxiv_2406_05637.plVarro`,
  `Papers.arxiv_2406_05637.plOmega`, `Papers.arxiv_2406_05637.plZeta`,
  `Papers.arxiv_2406_05637.plXi`, `Papers.arxiv_2406_05637.SatisfiesPLRelaxationBound`,
  `Papers.arxiv_2406_05637.pl_nonlinear_to_linear_step`:
  auxiliary factor $\mathfrak{p}(\theta)$ on $[1/2, 1]$ and one-step nonlinear-to-linear PL
  relaxation.
* `Papers.arxiv_2406_05637.sgdVarro`, `Papers.arxiv_2406_05637.sgdOmega`,
  `Papers.arxiv_2406_05637.sgdZeta`, `Papers.arxiv_2406_05637.sgdXi`,
  `Papers.arxiv_2406_05637.sgdAlphaBar`, `Papers.arxiv_2406_05637.rrVarro`,
  `Papers.arxiv_2406_05637.rrOmega`, `Papers.arxiv_2406_05637.rrZetaBar`,
  `Papers.arxiv_2406_05637.rrZeta`, `Papers.arxiv_2406_05637.rrXiBar`,
  `Papers.arxiv_2406_05637.rrXi`, `Papers.arxiv_2406_05637.rrAlphaBar`,
  `Papers.arxiv_2406_05637.sgd_params_eq_generic`,
  `Papers.arxiv_2406_05637.rr_params_eq_generic`:
  method-specific SGD and RR step-size and rate constants.
* `Papers.arxiv_2406_05637.IsGDTrajectory`, `Papers.arxiv_2406_05637.gd_pl_descent_step`,
  `Papers.arxiv_2406_05637.gd_rate_theta_half`,
  `Papers.arxiv_2406_05637.gd_rate_theta_gt_half`,
  `Papers.arxiv_2406_05637.gd_rate_eq_zero_of_init_eq_zero`:
  deterministic noise-free gradient descent rates under $(\theta, \mu)$-PL.
* `Papers.arxiv_2406_05637.exists_quadratic_smooth_thetaPL_witness`,
  `Papers.arxiv_2406_05637.exists_nontrivial_rr_quadratic_witness`,
  `Papers.arxiv_2406_05637.exists_quartic_thetaPLOn_gd_witness`,
  `Papers.arxiv_2406_05637.exists_nontrivial_quartic_rr_thetaPLOn_witness`:
  concrete non-vacuous quadratic (`θ = 1 / 2`) and convex-domain quartic (`θ = 3 / 4`) witnesses.

## Source correspondence

From `main.tex`:

* `\label{sec:recursion&roadmap}`: `plAuxFactor`, `plVarro`,
  `plOmega`, `plZeta`, `plXi`, `SatisfiesPLRelaxationBound`, `pl_nonlinear_to_linear_step`.
* `\label{eq:notation-sgd}`, `\label{eq:stepsize-ub}`:
  `sgdVarro`, `sgdOmega`, `sgdZeta`, `sgdXi`, `sgdAlphaBar`, `rrVarro`, `rrOmega`, `rrZetaBar`,
  `rrZeta`, `rrXiBar`, `rrXi`, `rrAlphaBar`, `sgd_params_eq_generic`, `rr_params_eq_generic`.
* `\label{sec:noise-adaptivity}`, `\label{proof:noise-free}`:
  `IsGDTrajectory`, `gd_pl_descent_step`, `gd_rate_theta_half`, `gd_rate_theta_gt_half`,
  `gd_rate_eq_zero_of_init_eq_zero`.

## Formalization Notes

* Under global `L`-smoothness (`L > 0`) and global `(θ, μ)`-PL with `θ > 1 / 2`, any objective
  collapses to constant (`eq_fStar_of_hasLipschitzGrad_of_thetaPL_gt_half`), making the `θ > 1 / 2`
  regime of `\label{lem:noise-free}` (`main.tex` line 1900) vacuous when stated globally. The
  theorems below state `HasLipschitzGradOn D` and `SatisfiesThetaPLOn D` on a convex domain `D`
  containing the trajectory (`D = Set.univ` recovers the global `θ = 1 / 2` statement).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_05637

/-! ### Nonlinear-to-Linear PL Relaxation Roadmap and SGD / RR Constants -/

/-- Auxiliary exponent factor `𝔭(θ) := (2 * θ - 1) ^ (2 * θ - 1)` for `θ > 1 / 2`, continuously
extended by `1` for `θ ≤ 1 / 2`. -/
def plAuxFactor (θ : ℝ) : ℝ :=
  if 1 / 2 < θ then (2 * θ - 1) ^ (2 * θ - 1) else 1

/-- Definitional formula for `plAuxFactor`. -/
@[simp, grind =]
theorem plAuxFactor_def (θ : ℝ) :
    plAuxFactor θ = if 1 / 2 < θ then (2 * θ - 1) ^ (2 * θ - 1) else 1 := by
  rfl

/-- At `θ = 1 / 2`, `plAuxFactor (1 / 2) = 1`. -/
theorem plAuxFactor_half : plAuxFactor (1 / 2 : ℝ) = 1 := by
  simp [plAuxFactor_def]

/-- At `θ = 1`, `plAuxFactor 1 = 1`. -/
theorem plAuxFactor_one : plAuxFactor (1 : ℝ) = 1 := by
  rw [plAuxFactor_def, ite_eq_left_iff.mpr fun h ↦ (h (by norm_num)).elim]
  norm_num

/-- Strict positivity `0 < plAuxFactor θ` for every `θ : ℝ`. -/
theorem plAuxFactor_pos (θ : ℝ) : 0 < plAuxFactor θ := by
  rw [plAuxFactor_def]
  split_ifs with h
  · exact Real.rpow_pos_of_pos (by linarith) _
  · exact zero_lt_one

/-- Lower bound `exp (-exp (-1)) ≤ plAuxFactor θ` for all `θ : ℝ`. -/
theorem exp_neg_exp_neg_one_le_plAuxFactor (θ : ℝ) :
    Real.exp (-Real.exp (-1)) ≤ plAuxFactor θ := by
  rw [plAuxFactor_def]
  split_ifs with h
  · have ht_pos : 0 < 2 * θ - 1 := by linarith
    rw [Real.rpow_def_of_pos ht_pos, mul_comm, Real.exp_le_exp]
    have hmullog := Real.self_sub_one_le_mul_log (mul_nonneg ht_pos.le (Real.exp_pos 1).le)
    rw [Real.log_mul ht_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hmullog
    have he1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have hm := mul_le_mul_of_nonneg_left hmullog (Real.exp_pos (-1)).le
    have hmul_eq : Real.exp (-1) * ((2 * θ - 1) * Real.exp 1) = 2 * θ - 1 := by
      calc Real.exp (-1) * ((2 * θ - 1) * Real.exp 1)
          = (2 * θ - 1) * (Real.exp (-1) * Real.exp 1) := by ring
        _ = 2 * θ - 1 := by rw [he1, mul_one]
    have hmul_eq2 : Real.exp (-1) * ((2 * θ - 1) * Real.exp 1 * (Real.log (2 * θ - 1) + 1)) =
        (2 * θ - 1) * (Real.log (2 * θ - 1) + 1) := by
      calc Real.exp (-1) * ((2 * θ - 1) * Real.exp 1 * (Real.log (2 * θ - 1) + 1))
          = Real.exp (-1) * ((2 * θ - 1) * Real.exp 1) * (Real.log (2 * θ - 1) + 1) := by ring
        _ = (2 * θ - 1) * (Real.log (2 * θ - 1) + 1) := by rw [hmul_eq]
    rw [mul_sub, mul_one, hmul_eq, hmul_eq2] at hm
    linarith
  · rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Real.exp_pos (-1)).le

/-- Upper bound `plAuxFactor θ ≤ 1` for all `θ ∈ [1 / 2, 1]`. -/
theorem plAuxFactor_le_one {θ : ℝ} (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    plAuxFactor θ ≤ 1 := by
  rw [plAuxFactor_def]
  split_ifs with h
  · exact Real.rpow_le_one (by linarith) (by linarith [hθ.2]) (by linarith)
  · exact le_rfl

/-- Right-hand limit `lim_{θ → (1/2)⁺} plAuxFactor θ = 1 = plAuxFactor (1 / 2)`. -/
theorem tendsto_plAuxFactor_nhdsGT_half :
    Tendsto plAuxFactor (𝓝[>] (1 / 2 : ℝ)) (𝓝 1) := by
  have heq : plAuxFactor =ᶠ[𝓝[>] (1 / 2 : ℝ)]
      fun θ ↦ Real.exp ((2 * θ - 1) * Real.log (2 * θ - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hgt : 1 / 2 < θ := hθ
    rw [plAuxFactor_def, ite_eq_left_iff.mpr (fun h ↦ (h hgt).elim),
      Real.rpow_def_of_pos (by linarith), mul_comm]
  rw [tendsto_congr' heq]
  have hsub : Tendsto (fun θ : ℝ ↦ 2 * θ - 1) (𝓝[>] (1 / 2 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun θ : ℝ ↦ 2 * θ - 1) := by fun_prop
    simpa using hc.tendsto (1 / 2 : ℝ) |>.mono_left nhdsWithin_le_nhds
  have hmullog : Tendsto (fun θ : ℝ ↦ (2 * θ - 1) * Real.log (2 * θ - 1))
      (𝓝[>] (1 / 2 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp hsub
  have hexp := (Real.continuous_exp.tendsto 0).comp hmullog
  simpa only [Real.exp_zero, Function.comp_def] using hexp

/-- Continuity of `plAuxFactor` on `ℝ`. -/
theorem continuous_plAuxFactor : Continuous plAuxFactor := by
  have heq : plAuxFactor = fun θ : ℝ ↦
      if 1 / 2 < θ then Real.exp ((2 * θ - 1) * Real.log (2 * θ - 1)) else 1 := by
    ext θ
    rw [plAuxFactor_def]
    split_ifs with h
    · rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    · rfl
  rw [heq]
  refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
  rcases lt_trichotomy θ (1 / 2) with hlt | rfl | hgt
  · have hev : (fun x : ℝ ↦
        if 1 / 2 < x then Real.exp ((2 * x - 1) * Real.log (2 * x - 1)) else 1) =ᶠ[𝓝 θ]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt] with x hx
      exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx.le h).elim
    exact continuousAt_const.congr hev.symm
  · rw [ContinuousAt, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim, ← nhdsWithin_univ]
    have huniv : (Set.univ : Set ℝ) = Set.Iic (1 / 2) ∪ Set.Ioi (1 / 2) := by
      ext x; simp
    rw [huniv, nhdsWithin_union, Filter.tendsto_sup]
    refine ⟨?_, ?_⟩
    · have hev : (fun x : ℝ ↦
          if 1 / 2 < x then Real.exp ((2 * x - 1) * Real.log (2 * x - 1)) else 1)
          =ᶠ[𝓝[≤] (1 / 2 : ℝ)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx h).elim
      exact tendsto_const_nhds.congr' hev.symm
    · have hev : plAuxFactor =ᶠ[𝓝[>] (1 / 2 : ℝ)] fun x : ℝ ↦
          if 1 / 2 < x then Real.exp ((2 * x - 1) * Real.log (2 * x - 1)) else 1 := by
        rw [heq]
      exact tendsto_plAuxFactor_nhdsGT_half.congr' hev
  · have hev : (fun x : ℝ ↦
        if 1 / 2 < x then Real.exp ((2 * x - 1) * Real.log (2 * x - 1)) else 1) =ᶠ[𝓝 θ]
        fun x : ℝ ↦ Real.exp ((2 * x - 1) * Real.log (2 * x - 1)) := by
      filter_upwards [lt_mem_nhds hgt] with x hx
      exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim
    have hcont : ContinuousAt
        (fun x : ℝ ↦ Real.exp ((2 * x - 1) * Real.log (2 * x - 1))) θ :=
      (Real.continuous_exp.comp (Real.continuous_mul_log.comp
        (by fun_prop : Continuous fun x : ℝ ↦ 2 * x - 1))).continuousAt
    exact hcont.congr hev.symm

/-- Continuity of `plAuxFactor` restricted to `[1 / 2, 1]`. -/
theorem continuousOn_plAuxFactor : ContinuousOn plAuxFactor (Set.Icc (1 / 2 : ℝ) 1) :=
  continuous_plAuxFactor.continuousOn

/-- Generic relaxation exponent `ϱ(θ, τ) := 2 * θ / ((2 * θ - 1) * τ + 1)`. -/
def plVarro (θ τ : ℝ) : ℝ :=
  (2 * θ) / ((2 * θ - 1) * τ + 1)

/-- Definitional formula for `plVarro`. -/
@[simp, grind =]
theorem plVarro_def (θ τ : ℝ) : plVarro θ τ = (2 * θ) / ((2 * θ - 1) * τ + 1) := by
  rfl

/-- Generic relaxation rate exponent `ω(θ, τ) := (τ - 1) / ((2 * θ - 1) * τ + 1)`. -/
def plOmega (θ τ : ℝ) : ℝ :=
  (τ - 1) / ((2 * θ - 1) * τ + 1)

/-- Definitional formula for `plOmega`. -/
@[simp, grind =]
theorem plOmega_def (θ τ : ℝ) : plOmega θ τ = (τ - 1) / ((2 * θ - 1) * τ + 1) := by
  rfl

/-- Generic auxiliary scale
`ζ(θ, δ, ℓ₂, ℓ₃) := max ((2 * θ - 1) * δ) ((ℓ₃ / ℓ₂) ^ (1 / (2 * θ)))`. -/
def plZeta (θ δ l₂ l₃ : ℝ) : ℝ :=
  max ((2 * θ - 1) * δ) ((l₃ / l₂) ^ (1 / (2 * θ)))

/-- Definitional formula for `plZeta`. -/
@[simp, grind =]
theorem plZeta_def (θ δ l₂ l₃ : ℝ) :
    plZeta θ δ l₂ l₃ = max ((2 * θ - 1) * δ) ((l₃ / l₂) ^ (1 / (2 * θ))) := by
  rfl

/-- Generic contraction scale `ξ(θ, δ, ℓ₂, ℓ₃) := θ * ℓ₂ * (plZeta θ δ ℓ₂ ℓ₃) ^ (2 * θ - 1)`,
with `0 ^ 0 = 1` at `θ = 1 / 2`. -/
def plXi (θ δ l₂ l₃ : ℝ) : ℝ :=
  θ * l₂ * (plZeta θ δ l₂ l₃) ^ (2 * θ - 1)

/-- Definitional formula for `plXi`. -/
@[simp, grind =]
theorem plXi_def (θ δ l₂ l₃ : ℝ) :
    plXi θ δ l₂ l₃ = θ * l₂ * (plZeta θ δ l₂ l₃) ^ (2 * θ - 1) := by
  rfl

/-- Explicit `max` representation of `plXi` across `θ ∈ [1 / 2, 1]` for `0 < δ`, `0 < ℓ₂`,
and `0 ≤ ℓ₃` (using Mathlib's `0 ^ 0 = 1` at `θ = 1 / 2`). -/
theorem plXi_eq_max {θ δ l₂ l₃ : ℝ} (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hδ : 0 < δ)
    (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃) :
    plXi θ δ l₂ l₃ =
      max (θ * plAuxFactor θ * l₂ * δ ^ (2 * θ - 1))
        (θ * l₂ ^ (1 / (2 * θ)) * l₃ ^ ((2 * θ - 1) / (2 * θ))) := by
  have h2θ_pos : 0 < 2 * θ := by linarith [hθ.1]
  rcases eq_or_lt_of_le hθ.1 with rfl | hgt
  · simp [plXi_def, max_self]
  · have ht_pos : 0 < 2 * θ - 1 := by linarith
    have ha_nonneg : 0 ≤ (2 * θ - 1) * δ := by positivity
    have hb_nonneg : 0 ≤ (l₃ / l₂) ^ (1 / (2 * θ)) :=
      Real.rpow_nonneg (div_nonneg hl₃ hl₂.le) _
    have hmono : ((max ((2 * θ - 1) * δ) ((l₃ / l₂) ^ (1 / (2 * θ)))) ^ (2 * θ - 1)) =
        max (((2 * θ - 1) * δ) ^ (2 * θ - 1))
          (((l₃ / l₂) ^ (1 / (2 * θ))) ^ (2 * θ - 1)) := by
      rcases le_total ((2 * θ - 1) * δ) ((l₃ / l₂) ^ (1 / (2 * θ))) with hle | hle
      · rw [max_eq_right hle, max_eq_right (Real.rpow_le_rpow ha_nonneg hle ht_pos.le)]
      · rw [max_eq_left hle, max_eq_left (Real.rpow_le_rpow hb_nonneg hle ht_pos.le)]
    rw [plXi_def, plZeta_def, hmono, mul_max_of_nonneg _ _ (by positivity)]
    congr 1
    · rw [Real.mul_rpow ht_pos.le hδ.le, plAuxFactor_def,
        ite_eq_left_iff.mpr fun h ↦ (h hgt).elim]
      ring
    · rw [← Real.rpow_mul (div_nonneg hl₃ hl₂.le), div_eq_mul_inv,
        Real.mul_rpow hl₃ (inv_nonneg.mpr hl₂.le), Real.inv_rpow hl₂.le]
      have hexp : 1 / (2 * θ) * (2 * θ - 1) = (2 * θ - 1) / (2 * θ) := by ring
      rw [hexp]
      have hl₂_pow : l₂ * (l₂ ^ ((2 * θ - 1) / (2 * θ)))⁻¹ = l₂ ^ (1 / (2 * θ)) := by
        have hsum : l₂ ^ (1 / (2 * θ)) * l₂ ^ ((2 * θ - 1) / (2 * θ)) = l₂ := by
          rw [← Real.rpow_add hl₂]
          have : 1 / (2 * θ) + (2 * θ - 1) / (2 * θ) = 1 := by
            field_simp [h2θ_pos.ne']
            ring
          rw [this, Real.rpow_one]
        have hpos : 0 < l₂ ^ ((2 * θ - 1) / (2 * θ)) := Real.rpow_pos_of_pos hl₂ _
        rw [mul_inv_eq_iff_eq_mul₀ hpos.ne']
        exact hsum.symm
      calc θ * l₂ * (l₃ ^ ((2 * θ - 1) / (2 * θ)) * (l₂ ^ ((2 * θ - 1) / (2 * θ)))⁻¹)
          = θ * (l₂ * (l₂ ^ ((2 * θ - 1) / (2 * θ)))⁻¹) * l₃ ^ ((2 * θ - 1) / (2 * θ)) := by
            ring
        _ = θ * l₂ ^ (1 / (2 * θ)) * l₃ ^ ((2 * θ - 1) / (2 * θ)) := by rw [hl₂_pow]

/-- Convexity lower bound `(y : ℝ) ^ (2 * θ) ≥ u ^ (2 * θ) + (2 * θ) * u ^ (2 * θ - 1) * (y - u)`
for all `y, u ≥ 0` and `θ ∈ (1 / 2, 1]`. -/
theorem rpow_two_mul_theta_ge_linear {θ y u : ℝ} (hθ_gt : 1 / 2 < θ)
    (hy : 0 ≤ y) (hu : 0 ≤ u) :
    u ^ (2 * θ) + (2 * θ) * u ^ (2 * θ - 1) * (y - u) ≤ y ^ (2 * θ) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have h2θ_pos : 0 < 2 * θ := by linarith
    have ht_pos : 0 < 2 * θ - 1 := by linarith
    simp [Real.zero_rpow h2θ_pos.ne', Real.zero_rpow ht_pos.ne', Real.rpow_nonneg hy]
  · have h2θ_pos : 0 < 2 * θ := by linarith
    have ht_pos : 0 < 2 * θ - 1 := by linarith
    let p : ℝ := 1 / (2 * θ)
    let q : ℝ := (2 * θ - 1) / (2 * θ)
    have hpq : p + q = 1 := by dsimp [p, q]; field_simp [h2θ_pos.ne']; ring
    have hamgm := Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ p by dsimp [p]; positivity) (show 0 ≤ q by dsimp [q]; positivity)
      (Real.rpow_nonneg hy (2 * θ)) (Real.rpow_nonneg hu_pos.le (2 * θ)) hpq
    have hap : (y ^ (2 * θ)) ^ p = y := by
      dsimp [p]; rw [← Real.rpow_mul hy]
      have : (2 * θ) * (1 / (2 * θ)) = 1 := by field_simp [h2θ_pos.ne']
      rw [this, Real.rpow_one]
    have hbq : (u ^ (2 * θ)) ^ q = u ^ (2 * θ - 1) := by
      dsimp [q]; rw [← Real.rpow_mul hu_pos.le]
      have : (2 * θ) * ((2 * θ - 1) / (2 * θ)) = 2 * θ - 1 := by field_simp [h2θ_pos.ne']
      rw [this]
    rw [hap, hbq] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm h2θ_pos.le
    have hrhs : (2 * θ) * (p * y ^ (2 * θ) + q * u ^ (2 * θ)) =
        y ^ (2 * θ) + (2 * θ - 1) * u ^ (2 * θ) := by
      dsimp [p, q]; field_simp [h2θ_pos.ne']
    have hu_mul : u ^ (2 * θ - 1) * u = u ^ (2 * θ) := by
      rw [← Real.rpow_add_one hu_pos.ne']
      congr 1; ring
    have hexp : u ^ (2 * θ) + (2 * θ) * u ^ (2 * θ - 1) * (y - u) =
        2 * θ * (y * u ^ (2 * θ - 1)) - (2 * θ - 1) * u ^ (2 * θ) := by
      calc u ^ (2 * θ) + (2 * θ) * u ^ (2 * θ - 1) * (y - u)
          = u ^ (2 * θ) + 2 * θ * (y * u ^ (2 * θ - 1)) - 2 * θ * (u ^ (2 * θ - 1) * u) := by
            ring
        _ = u ^ (2 * θ) + 2 * θ * (y * u ^ (2 * θ - 1)) - 2 * θ * u ^ (2 * θ) := by rw [hu_mul]
        _ = 2 * θ * (y * u ^ (2 * θ - 1)) - (2 * θ - 1) * u ^ (2 * θ) := by ring
    rw [hrhs] at hmul
    rw [hexp]
    linarith

/-- Step-size condition for the nonlinear-to-linear PL relaxation:
`l₁ * α ^ ((τ - 1) / (2 * θ)) ≤ θ * plAuxFactor θ * l₂ * δ ^ (2 * θ - 1)` and
`plXi θ δ l₂ l₃ * α ^ (1 / plVarro θ τ) ≤ 1`. -/
def SatisfiesPLRelaxationBound (θ τ δ l₁ l₂ l₃ α : ℝ) : Prop :=
  l₁ * α ^ ((τ - 1) / (2 * θ)) ≤ θ * plAuxFactor θ * l₂ * δ ^ (2 * θ - 1) ∧
    plXi θ δ l₂ l₃ * α ^ (1 / plVarro θ τ) ≤ 1

/-- Definitional expansion of `SatisfiesPLRelaxationBound`. -/
@[simp, grind =]
theorem satisfiesPLRelaxationBound_def (θ τ δ l₁ l₂ l₃ α : ℝ) :
    SatisfiesPLRelaxationBound θ τ δ l₁ l₂ l₃ α ↔
      l₁ * α ^ ((τ - 1) / (2 * θ)) ≤ θ * plAuxFactor θ * l₂ * δ ^ (2 * θ - 1) ∧
        plXi θ δ l₂ l₃ * α ^ (1 / plVarro θ τ) ≤ 1 := Iff.rfl

/-- Core nonlinear-to-linear `(θ, μ)`-PL relaxation theorem transforming the nonlinear
`y^{2θ}` descent recursion into a linear Chung-type contraction step. -/
theorem pl_nonlinear_to_linear_step {θ τ δ l₁ l₂ l₃ αBar α y yNext : ℝ}
    (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hτ : 1 < τ) (hδ : 0 < δ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃)
    (hBar : SatisfiesPLRelaxationBound θ τ δ l₁ l₂ l₃ αBar)
    (hα_pos : 0 < α) (hα_le : α ≤ αBar) (hy : 0 ≤ y)
    (hrec : yNext ≤ (1 + l₁ * α ^ τ) * y - l₂ * α * y ^ (2 * θ) + l₃ * α ^ τ) :
    yNext ≤ (1 - plXi θ δ l₂ l₃ * α ^ (1 / plVarro θ τ)) * y +
      2 * plZeta θ δ l₂ l₃ * plXi θ δ l₂ l₃ * α ^ τ := by
  have h2θ_pos : 0 < 2 * θ := by linarith [hθ.1]
  rcases eq_or_lt_of_le hθ.1 with rfl | hgt
  · have hvarro : plVarro (1 / 2) τ = 1 := by simp [plVarro_def]
    have hxi : plXi (1 / 2) δ l₂ l₃ = l₂ / 2 := by simp [plXi_def]; ring
    have hzeta : plZeta (1 / 2) δ l₂ l₃ = l₃ / l₂ := by
      rw [plZeta_def]
      have : (2 * (1 / 2 : ℝ) - 1) * δ = 0 := by ring
      have h1 : (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 := by norm_num
      rw [this, h1, Real.rpow_one, max_eq_right (div_nonneg hl₃ hl₂.le)]
    have h1 : l₁ * α ^ (τ - 1) ≤ l₂ / 2 := by
      have hb := hBar.1
      have hexp : (τ - 1) / (2 * (1 / 2 : ℝ)) = τ - 1 := by ring
      rw [hexp, plAuxFactor_half] at hb
      have h0 : (2 * (1 / 2 : ℝ) - 1) = 0 := by ring
      rw [h0, Real.rpow_zero] at hb
      have hα_pow : α ^ (τ - 1) ≤ αBar ^ (τ - 1) :=
        Real.rpow_le_rpow hα_pos.le hα_le (by linarith)
      have hm := mul_le_mul_of_nonneg_left hα_pow hl₁
      linarith
    have hα_tau : l₁ * α ^ τ ≤ (l₂ / 2) * α := by
      have hsplit : α ^ τ = α ^ (τ - 1) * α := by
        rw [← Real.rpow_add_one hα_pos.ne']
        congr 1; ring
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 hα_pos.le
    have hy_pow : y ^ (2 * (1 / 2 : ℝ)) = y := by norm_num
    rw [hy_pow] at hrec
    rw [hvarro, div_self one_ne_zero, Real.rpow_one, hxi, hzeta]
    have h2zx : 2 * (l₃ / l₂) * (l₂ / 2) = l₃ := by field_simp [hl₂.ne']
    rw [h2zx]
    have hdiff : (1 + l₁ * α ^ τ) * y - l₂ * α * y ≤ (1 - l₂ / 2 * α) * y := by
      have heq1 : (1 + l₁ * α ^ τ) * y - l₂ * α * y = (1 + l₁ * α ^ τ - l₂ * α) * y := by ring
      rw [heq1]
      exact mul_le_mul_of_nonneg_right (by linarith) hy
    linarith
  · have ht_pos : 0 < 2 * θ - 1 := by linarith
    let ζ := plZeta θ δ l₂ l₃
    let ξ := plXi θ δ l₂ l₃
    have hζ_ge1 : (2 * θ - 1) * δ ≤ ζ := le_max_left _ _
    have hζ_ge2 : (l₃ / l₂) ^ (1 / (2 * θ)) ≤ ζ := le_max_right _ _
    have hζ_pos : 0 < ζ := lt_of_lt_of_le (by positivity) hζ_ge1
    let u : ℝ := ζ * α ^ ((τ - 1) / (2 * θ))
    have hu_pos : 0 < u := mul_pos hζ_pos (Real.rpow_pos_of_pos hα_pos _)
    have hlin := rpow_two_mul_theta_ge_linear hgt hy hu_pos.le
    have hu_mul : u ^ (2 * θ - 1) * u = u ^ (2 * θ) := by
      rw [← Real.rpow_add_one hu_pos.ne']
      congr 1; ring
    have hstep1 : yNext ≤
        (1 + l₁ * α ^ τ - 2 * θ * l₂ * α * u ^ (2 * θ - 1)) * y +
          ((2 * θ - 1) * l₂ * α * u ^ (2 * θ) + l₃ * α ^ τ) := by
      have hm := mul_le_mul_of_nonneg_left hlin (mul_nonneg hl₂.le hα_pos.le)
      have hexp1 : l₂ * α * (u ^ (2 * θ) + 2 * θ * u ^ (2 * θ - 1) * (y - u)) =
          2 * θ * l₂ * α * u ^ (2 * θ - 1) * y - (2 * θ - 1) * l₂ * α * u ^ (2 * θ) := by
        calc l₂ * α * (u ^ (2 * θ) + 2 * θ * u ^ (2 * θ - 1) * (y - u))
            = l₂ * α * u ^ (2 * θ) + 2 * θ * l₂ * α * u ^ (2 * θ - 1) * y -
                2 * θ * l₂ * α * (u ^ (2 * θ - 1) * u) := by ring
          _ = l₂ * α * u ^ (2 * θ) + 2 * θ * l₂ * α * u ^ (2 * θ - 1) * y -
                2 * θ * l₂ * α * u ^ (2 * θ) := by rw [hu_mul]
          _ = 2 * θ * l₂ * α * u ^ (2 * θ - 1) * y - (2 * θ - 1) * l₂ * α * u ^ (2 * θ) := by
              ring
      rw [hexp1] at hm
      linarith
    have hvarro_inv : 1 / plVarro θ τ = 1 + ((τ - 1) / (2 * θ)) * (2 * θ - 1) := by
      rw [plVarro_def]
      field_simp [h2θ_pos.ne']
      ring
    have hu_pow1 : α * u ^ (2 * θ - 1) = ζ ^ (2 * θ - 1) * α ^ (1 / plVarro θ τ) := by
      dsimp only [u]
      rw [Real.mul_rpow hζ_pos.le (Real.rpow_nonneg hα_pos.le _), ← Real.rpow_mul hα_pos.le,
        hvarro_inv, Real.rpow_add hα_pos, Real.rpow_one]
      ring
    have hu_pow2 : α * u ^ (2 * θ) = ζ ^ (2 * θ) * α ^ τ := by
      dsimp only [u]
      rw [Real.mul_rpow hζ_pos.le (Real.rpow_nonneg hα_pos.le _), ← Real.rpow_mul hα_pos.le]
      have hexp : (τ - 1) / (2 * θ) * (2 * θ) = τ - 1 := by field_simp [h2θ_pos.ne']
      have htau : 1 + (τ - 1) = τ := by ring
      rw [hexp, mul_comm (ζ ^ (2 * θ)) _, ← mul_assoc,
        ← Real.rpow_one_add' hα_pos.le (by linarith), htau]
      ring
    have hl₁_dom : l₁ * α ^ τ ≤ ξ * α ^ (1 / plVarro θ τ) := by
      have hα_sub : α ^ ((τ - 1) / (2 * θ)) ≤ αBar ^ ((τ - 1) / (2 * θ)) :=
        Real.rpow_le_rpow hα_pos.le hα_le (by positivity)
      have hb1 : l₁ * α ^ ((τ - 1) / (2 * θ)) ≤ θ * plAuxFactor θ * l₂ * δ ^ (2 * θ - 1) :=
        (mul_le_mul_of_nonneg_left hα_sub hl₁).trans hBar.1
      have hb_xi : θ * plAuxFactor θ * l₂ * δ ^ (2 * θ - 1) ≤ ξ := by
        dsimp only [ξ]
        rw [plXi_eq_max hθ hδ hl₂ hl₃]
        exact le_max_left _ _
      have htau_split : τ = (τ - 1) / (2 * θ) + 1 / plVarro θ τ := by
        rw [hvarro_inv]; field_simp [h2θ_pos.ne']; ring
      have hpow_split : α ^ τ = α ^ ((τ - 1) / (2 * θ)) * α ^ (1 / plVarro θ τ) := by
        conv_lhs => rw [htau_split]
        exact Real.rpow_add hα_pos _ _
      rw [hpow_split, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb1.trans hb_xi) (Real.rpow_nonneg hα_pos.le _)
    have hl₃_dom : l₃ ≤ l₂ * ζ ^ (2 * θ) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hl₃ hl₂.le) _)
        hζ_ge2 h2θ_pos.le
      rw [← Real.rpow_mul (div_nonneg hl₃ hl₂.le)] at hpow
      have hexp : 1 / (2 * θ) * (2 * θ) = 1 := by field_simp [h2θ_pos.ne']
      rw [hexp, Real.rpow_one, div_le_iff₀ hl₂] at hpow
      linarith
    have hlin_coef : 1 + l₁ * α ^ τ - 2 * θ * l₂ * α * u ^ (2 * θ - 1) ≤
        1 - ξ * α ^ (1 / plVarro θ τ) := by
      have h2xi : 2 * θ * l₂ * α * u ^ (2 * θ - 1) = 2 * (ξ * α ^ (1 / plVarro θ τ)) := by
        calc 2 * θ * l₂ * α * u ^ (2 * θ - 1)
            = 2 * θ * l₂ * (α * u ^ (2 * θ - 1)) := by ring
          _ = 2 * (θ * l₂ * ζ ^ (2 * θ - 1)) * α ^ (1 / plVarro θ τ) := by
            rw [hu_pow1]; ring
          _ = 2 * (ξ * α ^ (1 / plVarro θ τ)) := by dsimp only [ξ, plXi]; ring
      linarith
    have hnoise_coef : (2 * θ - 1) * l₂ * α * u ^ (2 * θ) + l₃ * α ^ τ ≤
        2 * ζ * ξ * α ^ τ := by
      have hzx : 2 * ζ * ξ = 2 * θ * l₂ * ζ ^ (2 * θ) := by
        dsimp only [ξ, plXi]
        have hpow_add : ζ * ζ ^ (2 * θ - 1) = ζ ^ (2 * θ) := by
          have := (Real.rpow_one_add' hζ_pos.le (by linarith : 1 + (2 * θ - 1) ≠ 0)).symm
          rw [show (1 : ℝ) + (2 * θ - 1) = 2 * θ by ring] at this
          exact this
        calc 2 * ζ * (θ * l₂ * ζ ^ (2 * θ - 1))
            = 2 * θ * l₂ * (ζ * ζ ^ (2 * θ - 1)) := by ring
          _ = 2 * θ * l₂ * ζ ^ (2 * θ) := by rw [hpow_add]
      have hl₃_mul : l₃ * α ^ τ ≤ l₂ * ζ ^ (2 * θ) * α ^ τ :=
        mul_le_mul_of_nonneg_right hl₃_dom (Real.rpow_nonneg hα_pos.le _)
      have hu2_mul : (2 * θ - 1) * l₂ * α * u ^ (2 * θ) =
          (2 * θ - 1) * l₂ * ζ ^ (2 * θ) * α ^ τ := by
        calc (2 * θ - 1) * l₂ * α * u ^ (2 * θ)
            = (2 * θ - 1) * l₂ * (α * u ^ (2 * θ)) := by ring
          _ = (2 * θ - 1) * l₂ * ζ ^ (2 * θ) * α ^ τ := by rw [hu_pow2]; ring
      rw [hzx, hu2_mul]
      linarith
    have hy_step := mul_le_mul_of_nonneg_right hlin_coef hy
    dsimp only [ζ, ξ] at hy_step hnoise_coef
    linarith

/-! ### Canonical Notations and Step-Size Bounds for SGD and RR -/

/-- SGD exponent `ϱ_s(θ) := 2 * θ / (4 * θ - 1)`. -/
def sgdVarro (θ : ℝ) : ℝ :=
  (2 * θ) / (4 * θ - 1)

/-- Definitional formula for `sgdVarro`. -/
@[simp, grind =]
theorem sgdVarro_def (θ : ℝ) : sgdVarro θ = (2 * θ) / (4 * θ - 1) := by
  rfl

/-- SGD rate exponent `ω_s(θ) := 1 / (4 * θ - 1)`. -/
def sgdOmega (θ : ℝ) : ℝ :=
  1 / (4 * θ - 1)

/-- Definitional formula for `sgdOmega`. -/
@[simp, grind =]
theorem sgdOmega_def (θ : ℝ) : sgdOmega θ = 1 / (4 * θ - 1) := by
  rfl

/-- SGD auxiliary scale
`ζ_s(θ, L, μ, σ) := max (2 * θ - 1) ((L * σ ^ 2 / (2 * μ)) ^ (1 / (2 * θ)))`. -/
def sgdZeta (θ L μ σ : ℝ) : ℝ :=
  max (2 * θ - 1) ((L * σ ^ 2 / (2 * μ)) ^ (1 / (2 * θ)))

/-- Definitional formula for `sgdZeta`. -/
@[simp, grind =]
theorem sgdZeta_def (θ L μ σ : ℝ) :
    sgdZeta θ L μ σ = max (2 * θ - 1) ((L * σ ^ 2 / (2 * μ)) ^ (1 / (2 * θ))) := by
  rfl

/-- SGD contraction scale `ξ_s(θ, L, μ, σ) := θ * μ * (sgdZeta θ L μ σ) ^ (2 * θ - 1)`. -/
def sgdXi (θ L μ σ : ℝ) : ℝ :=
  θ * μ * (sgdZeta θ L μ σ) ^ (2 * θ - 1)

/-- Definitional formula for `sgdXi`. -/
@[simp, grind =]
theorem sgdXi_def (θ L μ σ : ℝ) :
    sgdXi θ L μ σ = θ * μ * (sgdZeta θ L μ σ) ^ (2 * θ - 1) := by
  rfl

/-- SGD maximum admissible step size `ᾱ_s`, with the `A = 0` case
handled cleanly by omitting the `A * L` branch when `A ≤ 0`. -/
def sgdAlphaBar (θ L A μ σ : ℝ) : ℝ :=
  if 0 < A then
    min ((2 * θ * plAuxFactor θ * μ / (A * L)) ^ (2 * θ))
      (min ((sgdXi θ L μ σ) ^ (-sgdVarro θ)) (1 / L))
  else
    min ((sgdXi θ L μ σ) ^ (-sgdVarro θ)) (1 / L)

/-- Definitional formula for `sgdAlphaBar`. -/
@[simp, grind =]
theorem sgdAlphaBar_def (θ L A μ σ : ℝ) :
    sgdAlphaBar θ L A μ σ =
      if 0 < A then
        min ((2 * θ * plAuxFactor θ * μ / (A * L)) ^ (2 * θ))
          (min ((sgdXi θ L μ σ) ^ (-sgdVarro θ)) (1 / L))
      else
        min ((sgdXi θ L μ σ) ^ (-sgdVarro θ)) (1 / L) := by
  rfl

/-- RR exponent `ϱ_r(θ) := θ / (3 * θ - 1)`. -/
def rrVarro (θ : ℝ) : ℝ :=
  θ / (3 * θ - 1)

/-- Definitional formula for `rrVarro`. -/
@[simp, grind =]
theorem rrVarro_def (θ : ℝ) : rrVarro θ = θ / (3 * θ - 1) := by
  rfl

/-- RR rate exponent `ω_r(θ) := 1 / (3 * θ - 1)`. -/
def rrOmega (θ : ℝ) : ℝ :=
  1 / (3 * θ - 1)

/-- Definitional formula for `rrOmega`. -/
@[simp, grind =]
theorem rrOmega_def (θ : ℝ) : rrOmega θ = 1 / (3 * θ - 1) := by
  rfl

/-- RR dimension-free auxiliary scale
`ζ̄_r(θ, L, μ, σ) := max (2 * θ - 1) ((L ^ 2 * σ ^ 2 / μ) ^ (1 / (2 * θ)))`. -/
def rrZetaBar (θ L μ σ : ℝ) : ℝ :=
  max (2 * θ - 1) ((L ^ 2 * σ ^ 2 / μ) ^ (1 / (2 * θ)))

/-- Definitional formula for `rrZetaBar`. -/
@[simp, grind =]
theorem rrZetaBar_def (θ L μ σ : ℝ) :
    rrZetaBar θ L μ σ = max (2 * θ - 1) ((L ^ 2 * σ ^ 2 / μ) ^ (1 / (2 * θ))) := by
  rfl

/-- RR auxiliary scale `ζ_r(N, θ, L, μ, σ) := (N : ℝ) ^ (-1 / (2 * θ)) * rrZetaBar θ L μ σ`. -/
def rrZeta (N : ℕ) (θ L μ σ : ℝ) : ℝ :=
  (N : ℝ) ^ (-1 / (2 * θ)) * rrZetaBar θ L μ σ

/-- Definitional formula for `rrZeta`. -/
@[simp, grind =]
theorem rrZeta_def (N : ℕ) (θ L μ σ : ℝ) :
    rrZeta N θ L μ σ = (N : ℝ) ^ (-1 / (2 * θ)) * rrZetaBar θ L μ σ := by
  rfl

/-- RR dimension-free contraction scale
`ξ̄_r(θ, L, μ, σ) := θ * μ * (rrZetaBar θ L μ σ) ^ (2 * θ - 1) / 2`. -/
def rrXiBar (θ L μ σ : ℝ) : ℝ :=
  θ * μ * (rrZetaBar θ L μ σ) ^ (2 * θ - 1) / 2

/-- Definitional formula for `rrXiBar`. -/
@[simp, grind =]
theorem rrXiBar_def (θ L μ σ : ℝ) :
    rrXiBar θ L μ σ = θ * μ * (rrZetaBar θ L μ σ) ^ (2 * θ - 1) / 2 := by
  rfl

/-- RR contraction scale `ξ_r(N, θ, L, μ, σ) := rrXiBar θ L μ σ / (N : ℝ) ^ (1 - 1 / (2 * θ))`. -/
def rrXi (N : ℕ) (θ L μ σ : ℝ) : ℝ :=
  rrXiBar θ L μ σ / (N : ℝ) ^ (1 - 1 / (2 * θ))

/-- Definitional formula for `rrXi`. -/
@[simp, grind =]
theorem rrXi_def (N : ℕ) (θ L μ σ : ℝ) :
    rrXi N θ L μ σ = rrXiBar θ L μ σ / (N : ℝ) ^ (1 - 1 / (2 * θ)) := by
  rfl

/-- RR maximum admissible step size `ᾱ_r`, handling `A ≤ 0` without division by zero. -/
def rrAlphaBar (N : ℕ) (θ L A μ σ : ℝ) : ℝ :=
  if 0 < A then
    min (((θ * plAuxFactor θ * μ * (N : ℝ) ^ (1 / (2 * θ))) / (A * L ^ 2)) ^ θ)
      (min (((N : ℝ) ^ (1 - 1 / (2 * θ)) / rrXiBar θ L μ σ) ^ (rrVarro θ)) (1 / (2 * L)))
  else
    min (((N : ℝ) ^ (1 - 1 / (2 * θ)) / rrXiBar θ L μ σ) ^ (rrVarro θ)) (1 / (2 * L))

/-- Definitional formula for `rrAlphaBar`. -/
@[simp, grind =]
theorem rrAlphaBar_def (N : ℕ) (θ L A μ σ : ℝ) :
    rrAlphaBar N θ L A μ σ =
      if 0 < A then
        min (((θ * plAuxFactor θ * μ * (N : ℝ) ^ (1 / (2 * θ))) / (A * L ^ 2)) ^ θ)
          (min (((N : ℝ) ^ (1 - 1 / (2 * θ)) / rrXiBar θ L μ σ) ^ (rrVarro θ)) (1 / (2 * L)))
      else
        min (((N : ℝ) ^ (1 - 1 / (2 * θ)) / rrXiBar θ L μ σ) ^ (rrVarro θ)) (1 / (2 * L)) := by
  rfl

/-- Matching identity between `sgdVarro`, `sgdOmega`, `sgdZeta`, `sgdXi` and the generic
parameters `(τ = 2, δ = 1, l₁ = A * L / 2, l₂ = μ, l₃ = L * σ ^ 2 / 2)`. -/
theorem sgd_params_eq_generic (θ L μ σ : ℝ) :
    sgdVarro θ = plVarro θ 2 ∧
      sgdOmega θ = plOmega θ 2 ∧
      sgdZeta θ L μ σ = plZeta θ 1 μ (L * σ ^ 2 / 2) ∧
      sgdXi θ L μ σ = plXi θ 1 μ (L * σ ^ 2 / 2) := by
  refine ⟨by rw [sgdVarro_def, plVarro_def]; ring,
    by rw [sgdOmega_def, plOmega_def]; ring, ?_, ?_⟩
  · rw [sgdZeta_def, plZeta_def]
    have h1 : (2 * θ - 1) * 1 = 2 * θ - 1 := mul_one _
    have h2 : L * σ ^ 2 / 2 / μ = L * σ ^ 2 / (2 * μ) := div_div _ _ _
    rw [h1, h2]
  · simp [sgdXi_def, plXi_def, sgdZeta_def, plZeta_def, div_div]

/-- Matching identity between `rrVarro`, `rrOmega`, `rrZeta`, `rrXi` and the generic parameters
`(τ = 3, δ = N ^ (-1 / (2 * θ)), l₁ = A * L ^ 2 / (2 * N), l₂ = μ / 2,
l₃ = L ^ 2 * σ ^ 2 / (2 * N))` for `1 ≤ N`, `θ ∈ [1 / 2, 1]`, `0 < μ`, `0 ≤ L`, `0 ≤ σ`. -/
theorem rr_params_eq_generic {N : ℕ} (hN : 1 ≤ N) {θ L μ σ : ℝ}
    (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hμ : 0 < μ) :
    rrVarro θ = plVarro θ 3 ∧
      rrOmega θ = plOmega θ 3 ∧
      rrZeta N θ L μ σ = plZeta θ ((N : ℝ) ^ (-1 / (2 * θ))) (μ / 2)
        (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) ∧
      rrXi N θ L μ σ = plXi θ ((N : ℝ) ^ (-1 / (2 * θ))) (μ / 2)
        (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2θ_pos : 0 < 2 * θ := by linarith [hθ.1]
  have hθ_ne : θ ≠ 0 := by linarith [hθ.1]
  have hzeta_eq : rrZeta N θ L μ σ = plZeta θ ((N : ℝ) ^ (-1 / (2 * θ))) (μ / 2)
      (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) := by
    rw [rrZeta_def, rrZetaBar_def, plZeta_def,
      mul_max_of_nonneg _ _ (Real.rpow_nonneg hNpos.le _)]
    congr 1
    · ring
    · have hquot : L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) / (μ / 2) =
          (N : ℝ)⁻¹ * (L ^ 2 * σ ^ 2 / μ) := by
        field_simp [hNpos.ne', hμ.ne']
      have hneg_div : (-1 : ℝ) / (2 * θ) = -(1 / (2 * θ)) := neg_div _ _
      rw [hquot, Real.mul_rpow (inv_nonneg.mpr hNpos.le) (by positivity),
        Real.inv_rpow hNpos.le, hneg_div, Real.rpow_neg hNpos.le]
  refine ⟨?_, ?_, hzeta_eq, ?_⟩
  · rw [rrVarro_def, plVarro_def]
    have h1 : (2 * θ - 1) * 3 + 1 = 2 * (3 * θ - 1) := by ring
    rw [h1]
    field_simp
  · rw [rrOmega_def, plOmega_def]
    have h1 : (2 * θ - 1) * 3 + 1 = 2 * (3 * θ - 1) := by ring
    rw [h1]
    have h2 : (3 : ℝ) - 1 = 2 := by norm_num
    rw [h2]
    field_simp
  · rw [rrXi_def, rrXiBar_def, plXi_def, ← hzeta_eq, rrZeta_def,
      Real.mul_rpow (Real.rpow_nonneg hNpos.le _) (by
        rw [rrZetaBar_def]
        exact le_trans (by linarith [hθ.1]) (le_max_left _ _)),
      ← Real.rpow_mul hNpos.le]
    have hexp : (-1 : ℝ) / (2 * θ) * (2 * θ - 1) = -(1 - 1 / (2 * θ)) := by
      field_simp [h2θ_pos.ne', hθ_ne]
    rw [hexp, Real.rpow_neg hNpos.le]
    ring

/-! ### Noise-Free Gradient Descent Rates under `(θ, μ)`-PL -/

/-- A sequence `x : ℕ → E` is a deterministic gradient-descent trajectory over `K` steps with
step sizes `α : ℕ → ℝ` and gradient map `gradF : E → E`. -/
def IsGDTrajectory {E : Type*} [Sub E] [SMul ℝ E] (K : ℕ) (gradF : E → E) (α : ℕ → ℝ)
    (x : ℕ → E) : Prop :=
  ∀ k < K, x (k + 1) = x k - α k • gradF (x k)

/-- Definitional expansion of `IsGDTrajectory`. -/
@[simp, grind =]
theorem isGDTrajectory_def {E : Type*} [Sub E] [SMul ℝ E] (K : ℕ) (gradF : E → E)
    (α : ℕ → ℝ) (x : ℕ → E) :
    IsGDTrajectory K gradF α x ↔ ∀ k < K, x (k + 1) = x k - α k • gradF (x k) := Iff.rfl

/-- Smooth one-step deterministic gradient descent inequality on a convex domain `D`
(`0 < α k ≤ 1 / L`):
`f (x (k + 1)) - fStar f ≤ (f (x k) - fStar f) - μ * α k * (f (x k) - fStar f) ^ (2 * θ)`. -/
theorem gd_pl_descent_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {K : ℕ} {L θ μ : ℝ} (hL : 0 < L) {f : E → ℝ} {gradF : E → E}
    (hsmooth : HasLipschitzGradOn D L f gradF)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF) {α : ℕ → ℝ} {x : ℕ → E}
    (htraj : IsGDTrajectory K gradF α x) {k : ℕ} (hk : k < K)
    (hxk : x k ∈ D) (hxk1 : x (k + 1) ∈ D)
    (hα_pos : 0 < α k) (hα_le : α k ≤ 1 / L) :
    f (x (k + 1)) - fStar f ≤
      (f (x k) - fStar f) - μ * α k * (f (x k) - fStar f) ^ (2 * θ) := by
  have hs := hsmooth.apply_le_add_inner_add_div_norm_sq hxk hxk1
  have hupd : x (k + 1) - x k = -(α k • gradF (x k)) := by
    rw [htraj k hk]; abel
  rw [hupd, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg hα_pos.le] at hs
  have hLα : L * α k ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hα_le hL.le
    rwa [mul_one_div_cancel hL.ne'] at h
  have hdamp : (L / 2 * (α k * ‖gradF (x k)‖) ^ 2 - α k * ‖gradF (x k)‖ ^ 2) ≤
      -(α k / 2) * ‖gradF (x k)‖ ^ 2 := by
    have hcoef : L * (α k) ^ 2 / 2 - α k ≤ -(α k / 2) := by nlinarith
    have heq : L / 2 * (α k * ‖gradF (x k)‖) ^ 2 - α k * ‖gradF (x k)‖ ^ 2 =
        (L * (α k) ^ 2 / 2 - α k) * ‖gradF (x k)‖ ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hpl := mul_le_mul_of_nonneg_left (hPL.two_mul_le_norm_sq hxk)
    (show 0 ≤ α k / 2 by positivity)
  linarith

/-- Noise-free gradient descent convergence rate at `θ = 1 / 2` on a convex domain `D`:
for all `k ≤ K`, `f (x k) - fStar f ≤ (f (x 0) - fStar f) * exp (-μ * ∑ i ∈ range k, α i)`. -/
theorem gd_rate_theta_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {K : ℕ} {L μ : ℝ} (hL : 0 < L) {f : E → ℝ} {gradF : E → E}
    (hsmooth : HasLipschitzGradOn D L f gradF)
    (hPL : SatisfiesThetaPLOn D (1 / 2) μ f gradF) {α : ℕ → ℝ} {x : ℕ → E}
    (htraj : IsGDTrajectory K gradF α x)
    (hxD : ∀ i ≤ K, x i ∈ D)
    (hα_pos : ∀ i < K, 0 < α i) (hα_le : ∀ i < K, α i ≤ 1 / L)
    {k : ℕ} (hk : k ≤ K) :
    f (x k) - fStar f ≤
      (f (x 0) - fStar f) * Real.exp (-μ * ∑ i ∈ Finset.range k, α i) := by
  have hbdd : BddBelow (Set.range f) := hPL.2.2.1
  induction k with
  | zero => simp
  | succ j ih =>
    have hjK : j < K := Nat.lt_of_succ_le hk
    have hstep := gd_pl_descent_step hL hsmooth hPL htraj hjK
      (hxD j hjK.le) (hxD (j + 1) (Nat.succ_le_of_lt hjK)) (hα_pos j hjK) (hα_le j hjK)
    have hpow : (f (x j) - fStar f) ^ (2 * (1 / 2 : ℝ)) = f (x j) - fStar f := by norm_num
    rw [hpow] at hstep
    have hnonneg_j1 : 0 ≤ f (x (j + 1)) - fStar f := sub_fStar_nonneg hbdd (x (j + 1))
    have hnonneg_j : 0 ≤ f (x j) - fStar f := sub_fStar_nonneg hbdd (x j)
    by_cases h1 : 1 - μ * α j ≤ 0
    · have h0 : f (x (j + 1)) - fStar f = 0 := by
        have : f (x (j + 1)) - fStar f ≤ (1 - μ * α j) * (f (x j) - fStar f) := by linarith
        exact le_antisymm (this.trans (mul_nonpos_of_nonpos_of_nonneg h1 hnonneg_j)) hnonneg_j1
      rw [h0]
      exact mul_nonneg (sub_fStar_nonneg hbdd (x 0)) (Real.exp_pos _).le
    · push Not at h1
      have hcontr : f (x (j + 1)) - fStar f ≤ (1 - μ * α j) * (f (x j) - fStar f) := by linarith
      have hexp_bound : 1 - μ * α j ≤ Real.exp (-(μ * α j)) := by
        have h := Real.add_one_le_exp (-(μ * α j))
        linarith
      calc f (x (j + 1)) - fStar f
          ≤ (1 - μ * α j) * (f (x j) - fStar f) := hcontr
        _ ≤ Real.exp (-(μ * α j)) *
              ((f (x 0) - fStar f) * Real.exp (-μ * ∑ i ∈ Finset.range j, α i)) :=
            mul_le_mul hexp_bound (ih hjK.le) hnonneg_j (Real.exp_pos _).le
        _ = (f (x 0) - fStar f) * Real.exp (-μ * ∑ i ∈ Finset.range (j + 1), α i) := by
            rw [mul_left_comm, ← Real.exp_add, Finset.sum_range_succ]
            ring_nf

private lemma rpow_neg_convex_step {θ a b : ℝ} (hθ_gt : 1 / 2 < θ)
    (ha : 0 < a) (hb : 0 < b) :
    (1 - 2 * θ) * a ^ (-2 * θ) * (b - a) ≤ b ^ (1 - 2 * θ) - a ^ (1 - 2 * θ) := by
  let r : ℝ := 2 * θ - 1
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr1_pos : 0 < r + 1 := by linarith
  let p : ℝ := 1 / (r + 1)
  let q : ℝ := r / (r + 1)
  have hpq : p + q = 1 := by dsimp [p, q]; field_simp [hr1_pos.ne']; ring
  let x₁ : ℝ := (a / b) ^ r
  let x₂ : ℝ := b / a
  have hx₁_pos : 0 < x₁ := Real.rpow_pos_of_pos (div_pos ha hb) _
  have hx₂_pos : 0 < x₂ := div_pos hb ha
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (show 0 ≤ p by dsimp [p]; positivity) (show 0 ≤ q by dsimp [q]; positivity)
    hx₁_pos.le hx₂_pos.le hpq
  have hprod : x₁ ^ p * x₂ ^ q = 1 := by
    dsimp [x₁, x₂, p, q]
    rw [← Real.rpow_mul (div_nonneg ha.le hb.le)]
    have he1 : r * (1 / (r + 1)) = r / (r + 1) := by ring
    have hdiv1 : (a / b) * (b / a) = 1 := by field_simp [ha.ne', hb.ne']
    rw [he1, ← Real.mul_rpow (div_nonneg ha.le hb.le) (div_nonneg hb.le ha.le),
      hdiv1, Real.one_rpow]
  rw [hprod] at hamgm
  have hmul := mul_le_mul_of_nonneg_left hamgm hr1_pos.le
  have hrhs : (r + 1) * (p * x₁ + q * x₂) = x₁ + r * x₂ := by
    dsimp [p, q]; field_simp [hr1_pos.ne']
  rw [mul_one, hrhs] at hmul
  have har_pos : 0 < a ^ (-r) := Real.rpow_pos_of_pos ha _
  have hscaled := mul_le_mul_of_nonneg_left hmul har_pos.le
  have ht1 : a ^ (-r) * x₁ = b ^ (-r) := by
    dsimp [x₁]
    rw [div_eq_mul_inv, Real.mul_rpow ha.le (inv_nonneg.mpr hb.le), ← mul_assoc,
      ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul,
      Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
  have ht2 : a ^ (-r) * (r * x₂) = r * a ^ (-(r + 1)) * b := by
    dsimp [x₂]
    have ha_sub : a ^ (-r) * a⁻¹ = a ^ (-(r + 1)) := by
      rw [← Real.rpow_neg_one a, ← Real.rpow_add ha]
      congr 1; ring
    calc a ^ (-r) * (r * (b / a))
        = r * (a ^ (-r) * a⁻¹) * b := by rw [div_eq_mul_inv]; ring
      _ = r * a ^ (-(r + 1)) * b := by rw [ha_sub]
  have ht3 : a ^ (-r) * (r + 1) = a ^ (-r) + r * a ^ (-(r + 1)) * a := by
    have ha_add : a ^ (-(r + 1)) * a = a ^ (-r) := by
      have := Real.rpow_add_one ha.ne' (-(r + 1))
      have hexp : -(r + 1) + 1 = -r := by ring
      rw [hexp] at this
      exact this.symm
    calc a ^ (-r) * (r + 1) = a ^ (-r) + r * a ^ (-r) := by ring
      _ = a ^ (-r) + r * (a ^ (-(r + 1)) * a) := by rw [ha_add]
      _ = a ^ (-r) + r * a ^ (-(r + 1)) * a := by ring
  rw [ht3, mul_add, ht1, ht2] at hscaled
  have he1 : 1 - 2 * θ = -r := by dsimp [r]; ring
  have he2 : -2 * θ = -(r + 1) := by dsimp [r]; ring
  rw [he1, he2]
  linarith

/-- Noise-free gradient descent sublinear convergence rate for `θ ∈ (1 / 2, 1]` on a convex
domain `D`: when `0 < f (x 0) - fStar f`, for all `k ≤ K`,
`f (x k) - fStar f ≤ ((f (x 0) - fStar f) ^ (1 - 2 * θ) +`
`(2 * θ - 1) * μ * ∑ i ∈ range k, α i) ^ (-1 / (2 * θ - 1))`. -/
theorem gd_rate_theta_gt_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {K : ℕ} {L θ μ : ℝ} (hL : 0 < L) (hθ_gt : 1 / 2 < θ) {f : E → ℝ} {gradF : E → E}
    (hsmooth : HasLipschitzGradOn D L f gradF)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF) {α : ℕ → ℝ} {x : ℕ → E}
    (htraj : IsGDTrajectory K gradF α x)
    (hxD : ∀ i ≤ K, x i ∈ D)
    (hα_pos : ∀ i < K, 0 < α i) (hα_le : ∀ i < K, α i ≤ 1 / L)
    (ha0_pos : 0 < f (x 0) - fStar f) {k : ℕ} (hk : k ≤ K) :
    f (x k) - fStar f ≤
      ((f (x 0) - fStar f) ^ (1 - 2 * θ) +
        (2 * θ - 1) * μ * ∑ i ∈ Finset.range k, α i) ^ (-1 / (2 * θ - 1)) := by
  have hμ : 0 < μ := hPL.2.1
  have hbdd : BddBelow (Set.range f) := hPL.2.2.1
  have ht_pos : 0 < 2 * θ - 1 := by linarith
  suffices hrec_inv : ∀ m ≤ K, f (x m) - fStar f = 0 ∨
      (0 < f (x m) - fStar f ∧
        (f (x 0) - fStar f) ^ (1 - 2 * θ) + (2 * θ - 1) * μ * ∑ i ∈ Finset.range m, α i ≤
          (f (x m) - fStar f) ^ (1 - 2 * θ)) by
    have hbase_pos : 0 < (f (x 0) - fStar f) ^ (1 - 2 * θ) +
        (2 * θ - 1) * μ * ∑ i ∈ Finset.range k, α i := by
      refine add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos ha0_pos _) ?_
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦
        (hα_pos i (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hk)).le)
    rcases hrec_inv k hk with hzero | ⟨hak_pos, hinv⟩
    · rw [hzero]
      exact (Real.rpow_pos_of_pos hbase_pos _).le
    · have hanti := Real.rpow_le_rpow_of_nonpos hbase_pos hinv
        (show -1 / (2 * θ - 1) ≤ 0 by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      have hcancel : ((f (x k) - fStar f) ^ (1 - 2 * θ)) ^ (-1 / (2 * θ - 1)) =
          f (x k) - fStar f := by
        rw [← Real.rpow_mul hak_pos.le]
        have : (1 - 2 * θ) * (-1 / (2 * θ - 1)) = 1 := by
          field_simp [ht_pos.ne']; ring
        rw [this, Real.rpow_one]
      rwa [hcancel] at hanti
  intro m hm
  induction m with
  | zero =>
    right
    exact ⟨ha0_pos, by simp⟩
  | succ j ih =>
    have hjK : j < K := Nat.lt_of_succ_le hm
    have hstep := gd_pl_descent_step hL hsmooth hPL htraj hjK
      (hxD j hjK.le) (hxD (j + 1) (Nat.succ_le_of_lt hjK)) (hα_pos j hjK) (hα_le j hjK)
    have hnonneg_j1 : 0 ≤ f (x (j + 1)) - fStar f := sub_fStar_nonneg hbdd (x (j + 1))
    rcases ih hjK.le with hj0 | ⟨haj_pos, hj_inv⟩
    · left
      have hpow0 : (0 : ℝ) ^ (2 * θ) = 0 := Real.zero_rpow (by linarith)
      rw [hj0, hpow0] at hstep
      exact le_antisymm (by linarith) hnonneg_j1
    · rcases eq_or_lt_of_le hnonneg_j1 with hj1_zero | haj1_pos
      · exact Or.inl hj1_zero.symm
      · right
        refine ⟨haj1_pos, ?_⟩
        have hconv := rpow_neg_convex_step hθ_gt haj_pos haj1_pos
        have hdiff_le : f (x (j + 1)) - fStar f - (f (x j) - fStar f) ≤
            -μ * α j * (f (x j) - fStar f) ^ (2 * θ) := by linarith
        have hneg_coef : 1 - 2 * θ ≤ 0 := by linarith
        have hprod_nonpos : (1 - 2 * θ) * (f (x j) - fStar f) ^ (-2 * θ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg_coef (Real.rpow_nonneg haj_pos.le _)
        have hmul_step := mul_le_mul_of_nonpos_left hdiff_le hprod_nonpos
        have hcancel : (1 - 2 * θ) * (f (x j) - fStar f) ^ (-2 * θ) *
            (-μ * α j * (f (x j) - fStar f) ^ (2 * θ)) = (2 * θ - 1) * μ * α j := by
          have hrpow_canc : (f (x j) - fStar f) ^ (-2 * θ) * (f (x j) - fStar f) ^ (2 * θ) = 1 := by
            rw [← Real.rpow_add haj_pos, show -2 * θ + 2 * θ = 0 by ring, Real.rpow_zero]
          calc (1 - 2 * θ) * (f (x j) - fStar f) ^ (-2 * θ) *
                (-μ * α j * (f (x j) - fStar f) ^ (2 * θ))
              = (2 * θ - 1) * μ * α j *
                  ((f (x j) - fStar f) ^ (-2 * θ) * (f (x j) - fStar f) ^ (2 * θ)) := by ring
            _ = (2 * θ - 1) * μ * α j := by rw [hrpow_canc, mul_one]
        rw [hcancel] at hmul_step
        rw [Finset.sum_range_succ, mul_add]
        linarith

/-- Companion zero-gap preservation on a convex domain `D`: if `f (x 0) - fStar f = 0`, then
every iterate `x k` (`k ≤ K`) satisfies `f (x k) - fStar f = 0`. -/
theorem gd_rate_eq_zero_of_init_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} {K : ℕ} {L θ μ : ℝ} (hL : 0 < L) {f : E → ℝ}
    {gradF : E → E} (hsmooth : HasLipschitzGradOn D L f gradF)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF) {α : ℕ → ℝ} {x : ℕ → E}
    (htraj : IsGDTrajectory K gradF α x)
    (hxD : ∀ i ≤ K, x i ∈ D)
    (hα_pos : ∀ i < K, 0 < α i) (hα_le : ∀ i < K, α i ≤ 1 / L)
    (ha0 : f (x 0) - fStar f = 0) {k : ℕ} (hk : k ≤ K) :
    f (x k) - fStar f = 0 := by
  have hθ : 1 / 2 ≤ θ := hPL.1.1
  have hbdd : BddBelow (Set.range f) := hPL.2.2.1
  induction k with
  | zero => exact ha0
  | succ j ih =>
    have hjK : j < K := Nat.lt_of_succ_le hk
    have hstep := gd_pl_descent_step hL hsmooth hPL htraj hjK
      (hxD j hjK.le) (hxD (j + 1) (Nat.succ_le_of_lt hjK)) (hα_pos j hjK) (hα_le j hjK)
    rw [ih hjK.le, Real.zero_rpow (by linarith)] at hstep
    exact le_antisymm (by linarith) (sub_fStar_nonneg hbdd (x (j + 1)))

/-! ### Non-Vacuous Benchmark Witnesses (`θ = 1 / 2` Global and `θ = 3 / 4` Convex Domain) -/

private lemma hasFDerivAt_quadratic_shift (c x : ℝ) :
    HasFDerivAt (fun t : ℝ ↦ (t + c) ^ 2 / 2) (innerSL ℝ (x + c)) x := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ (t + c) ^ 2) ((2 : ℕ) * (x + c) ^ (2 - 1) * 1) x :=
    ((hasDerivAt_id x).add_const c).pow 2
  have hd : HasDerivAt (fun t : ℝ ↦ (t + c) ^ 2 / 2) (x + c) x :=
    (hd0.div_const 2).congr_deriv (by ring)
  refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [ContinuousLinearMap.toSpanSingleton_apply, RCLike.inner_apply, smul_eq_mul]
  ring

/-- Non-vacuous witness: the scalar quadratic `f(x) = x^2 / 2` on `ℝ` is `1`-smooth and satisfies
the `(1 / 2, 1)`-PL condition with `f^* = 0`. -/
theorem exists_quadratic_smooth_thetaPL_witness :
    ∃ (f gradF : ℝ → ℝ),
      TauCeti.HasLipschitzGrad 1 f gradF ∧
        SatisfiesThetaPL (1 / 2) 1 f gradF ∧
        fStar f = 0 ∧ f 1 - fStar f = 1 / 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  let gradF : ℝ → ℝ := fun x ↦ x
  have hsmooth : TauCeti.HasLipschitzGrad 1 f gradF := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · simpa [f, gradF] using hasFDerivAt_quadratic_shift 0 x
    · simp [gradF]
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; dsimp [f]; positivity⟩
  have hfStar : fStar f = 0 := by
    rw [fStar_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le hbdd ⟨0, by simp [f]⟩
    · exact le_csInf ⟨0, 0, by simp [f]⟩ (by rintro _ ⟨x, rfl⟩; dsimp [f]; positivity)
  have hPL : SatisfiesThetaPL (1 / 2) 1 f gradF := by
    refine ⟨⟨le_rfl, by norm_num⟩, zero_lt_one, hbdd, fun x _ ↦ ?_⟩
    rw [hfStar]
    have hpow : (x ^ 2 / 2 - 0) ^ (1 / 2 : ℝ) = |x| / Real.sqrt 2 := by
      rw [sub_zero, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg x), Real.sqrt_sq_eq_abs]
    dsimp [f, gradF]
    rw [hpow]
    have hsqrt2 : Real.sqrt (2 * 1) = Real.sqrt 2 := by norm_num
    have h1 : Real.sqrt 2 / Real.sqrt 2 = 1 := div_self (Real.sqrt_pos.mpr zero_lt_two).ne'
    calc Real.sqrt (2 * 1) * (|x| / Real.sqrt 2)
        = (Real.sqrt 2 / Real.sqrt 2) * |x| := by rw [hsqrt2]; ring
      _ ≤ |x| := by rw [h1, one_mul]
  exact ⟨f, gradF, hsmooth, hPL, hfStar, by rw [hfStar]; dsimp [f]; norm_num⟩

/-- Non-vacuous witness for `RRAssumptionsOn` and `rr_perm_avg_descent_step` on `N = 2`
heterogeneous components `f_0(x) = (x - 1)^2 / 2`, `f_1(x) = (x + 1)^2 / 2` over `ℝ` with
`TauCeti.finiteSumObj f x = x^2 / 2 + 1/2` and nonzero component variance `σ = 1`. -/
theorem exists_nontrivial_rr_quadratic_witness :
    ∃ (f : Fin 2 → ℝ → ℝ) (gradF : Fin 2 → ℝ → ℝ),
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (gradF i)) ∧
        SatisfiesThetaPL (1 / 2) 1 (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF) ∧
        (∀ z : ℝ, (2 : ℝ)⁻¹ * ∑ i : Fin 2,
          ‖gradF i z - TauCeti.finiteSumGrad gradF z‖ ^ 2 ≤
          0 * (TauCeti.finiteSumObj f z - fStar (TauCeti.finiteSumObj f)) + (1 : ℝ) ^ 2) ∧
        (Nat.factorial 2 : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin 2),
              (TauCeti.finiteSumObj f (rrEpochStep gradF (1 / 4) π 2) -
                fStar (TauCeti.finiteSumObj f)) ≤
          (TauCeti.finiteSumObj f 2 - fStar (TauCeti.finiteSumObj f)) -
            ((1 / 4 : ℝ) / 4) * ‖TauCeti.finiteSumGrad gradF 2‖ ^ 2 +
            (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 3 / (2 * (2 : ℝ)) := by
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then (x - 1) ^ 2 / 2 else (x + 1) ^ 2 / 2
  let gradF : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x - 1 else x + 1
  have hf : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (gradF i) := by
    intro i
    by_cases hi : i = 0
    · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
      · simpa [f, gradF, hi, sub_eq_add_neg] using hasFDerivAt_quadratic_shift (-1) x
      · simp only [gradF, hi, ↓reduceIte, one_mul]
        exact le_of_eq (congr_arg norm (by ring))
    · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
      · simpa [f, gradF, hi] using hasFDerivAt_quadratic_shift 1 x
      · simp only [gradF, hi, ↓reduceIte, one_mul]
        exact le_of_eq (congr_arg norm (by ring))
  have hF_eq : ∀ z : ℝ, TauCeti.finiteSumObj f z = z ^ 2 / 2 + 1 / 2 := by
    intro z
    rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]
    simp only [f, ↓reduceIte, Fin.reduceEq]
    ring
  have hG_eq : ∀ z : ℝ, TauCeti.finiteSumGrad gradF z = z := by
    intro z
    rw [TauCeti.finiteSumGrad_def, Fin.sum_univ_two]
    simp only [gradF, ↓reduceIte, Fin.reduceEq, smul_eq_mul]
    ring
  have hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f)) :=
    ⟨1 / 2, by rintro _ ⟨z, rfl⟩; rw [hF_eq]; linarith [sq_nonneg z]⟩
  have hfStar : fStar (TauCeti.finiteSumObj f) = 1 / 2 := by
    rw [fStar_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le hbdd ⟨0, by rw [hF_eq]; norm_num⟩
    · exact le_csInf ⟨1 / 2, 0, by rw [hF_eq]; norm_num⟩
        (by rintro _ ⟨z, rfl⟩; rw [hF_eq]; linarith [sq_nonneg z])
  have hPL : SatisfiesThetaPL (1 / 2) 1 (TauCeti.finiteSumObj f)
      (TauCeti.finiteSumGrad gradF) := by
    refine ⟨⟨le_rfl, by norm_num⟩, zero_lt_one, hbdd, fun z _ ↦ ?_⟩
    rw [hF_eq z, hG_eq z, hfStar]
    have hsub : z ^ 2 / 2 + 1 / 2 - 1 / 2 = z ^ 2 / 2 := by ring
    rw [hsub, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg z), Real.sqrt_sq_eq_abs,
      Real.norm_eq_abs]
    have hsqrt2 : Real.sqrt (2 * 1) = Real.sqrt 2 := by norm_num
    have h1 : Real.sqrt 2 / Real.sqrt 2 = 1 := div_self (Real.sqrt_pos.mpr zero_lt_two).ne'
    calc Real.sqrt (2 * 1) * (|z| / Real.sqrt 2)
        = (Real.sqrt 2 / Real.sqrt 2) * |z| := by rw [hsqrt2]; ring
      _ ≤ |z| := by rw [h1, one_mul]
  have hvar : ∀ z : ℝ, (2 : ℝ)⁻¹ * ∑ i : Fin 2,
        ‖gradF i z - TauCeti.finiteSumGrad gradF z‖ ^ 2 ≤
      0 * (TauCeti.finiteSumObj f z - fStar (TauCeti.finiteSumObj f)) + (1 : ℝ) ^ 2 := by
    intro z
    rw [Fin.sum_univ_two, hG_eq z]
    simp only [gradF, ↓reduceIte, Fin.reduceEq, Real.norm_eq_abs]
    have h1 : |z - 1 - z| ^ 2 = 1 := by
      have : z - 1 - z = -1 := by ring
      rw [this]; norm_num
    have h2 : |z + 1 - z| ^ 2 = 1 := by
      have : z + 1 - z = 1 := by ring
      rw [this]; norm_num
    rw [h1, h2]
    norm_num
  have hdesc := rr_perm_avg_descent_step (D := Set.univ) (by omega) zero_lt_one
    (fun i ↦ HasLipschitzGradOn.of_hasLipschitzGrad convex_univ (hf i))
    (fun z _ ↦ hvar z) (show (0 : ℝ) < 1 / 4 by norm_num)
    (show (1 / 4 : ℝ) ≤ 1 / (2 * 1) by norm_num) 2 (fun _ _ _ ↦ trivial)
  exact ⟨f, gradF, hf, hPL, hvar, by simpa using hdesc⟩

private lemma hasFDerivAt_quartic_shift (c x : ℝ) :
    HasFDerivAt (fun t : ℝ ↦ t ^ 4 / 4 + c * t) (innerSL ℝ (x ^ 3 + c)) x := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 4 + c * t) (x ^ 3 + c) x := by
    have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 4) (x ^ 3) x := by
      simpa [show ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 4 = x ^ 3 by ring] using
        (hasDerivAt_pow 4 x).div_const 4
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    exact h4.add hlin
  refine hd0.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [ContinuousLinearMap.toSpanSingleton_apply, RCLike.inner_apply, smul_eq_mul]
  ring

private lemma cube_sub_cube_norm_le_Icc {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ‖x ^ 3 - y ^ 3‖ ≤ 3 * ‖x - y‖ := by
  have hid : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hid, abs_mul, mul_comm 3 |x - y|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hnn : 0 ≤ x ^ 2 + x * y + y ^ 2 := by nlinarith [sq_nonneg (x + y)]
  have hub : x ^ 2 + x * y + y ^ 2 ≤ 3 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    nlinarith [sq_nonneg (x - y)]
  rwa [abs_of_nonneg hnn]

private lemma quartic_inner_mem_Icc {z η s : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 3) (hs : s = 1 ∨ s = -1) :
    z - η * (z ^ 3 + s) ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1mz : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
  have h1pz : 0 ≤ 1 + z := by linarith [hz.1]
  have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have hp_nonneg : 0 ≤ 1 - η * (1 + z + z ^ 2) := by nlinarith
  have hm_nonneg : 0 ≤ 1 - η * (1 - z + z ^ 2) := by nlinarith
  have hup0 : z - η * (z ^ 3 - 1) ≤ 1 := by
    have hfac : 1 - (z - η * (z ^ 3 - 1)) = (1 - z) * (1 - η * (1 + z + z ^ 2)) := by ring
    linarith [mul_nonneg h1mz hp_nonneg]
  have hlo0 : -1 ≤ z - η * (z ^ 3 + 1) := by
    have hfac : (z - η * (z ^ 3 + 1)) + 1 = (1 + z) * (1 - η * (1 - z + z ^ 2)) := by ring
    linarith [mul_nonneg h1pz hm_nonneg]
  rcases hs with rfl | rfl
  · refine ⟨hlo0, by linarith⟩
  · refine ⟨by linarith, hup0⟩

/-- Non-vacuous witness for `θ = 3 / 4 > 1 / 2` and `gd_rate_theta_gt_half` on the convex
domain `D = Set.Icc (-1 : ℝ) 1`: the quartic `f(z) = z^4 / 4` satisfies
`HasLipschitzGradOn D 3 f (fun z ↦ z^3)` and `SatisfiesThetaPLOn D (3 / 4) 4 f (fun z ↦ z^3)`
with `fStar f = 0` and strictly positive initial optimality gap `f (x 0) - fStar f = 1 / 4`. -/
theorem exists_quartic_thetaPLOn_gd_witness :
    ∃ (f gradF : ℝ → ℝ) (D : Set ℝ) (x : ℕ → ℝ),
      HasLipschitzGradOn D 3 f gradF ∧
        SatisfiesThetaPLOn D (3 / 4) 4 f gradF ∧
        (∀ k : ℕ, x k ∈ D) ∧
        IsGDTrajectory 2 gradF (fun _ ↦ 1 / 3) x ∧
        fStar f = 0 ∧ 0 < f (x 0) - fStar f ∧
        f (x 2) - fStar f ≤
          ((f (x 0) - fStar f) ^ (1 - 2 * (3 / 4 : ℝ)) +
            (2 * (3 / 4 : ℝ) - 1) * 4 * ∑ _i ∈ Finset.range 2, (1 / 3 : ℝ)) ^
            (-1 / (2 * (3 / 4 : ℝ) - 1)) := by
  let D : Set ℝ := Set.Icc (-1 : ℝ) 1
  let f : ℝ → ℝ := fun z ↦ z ^ 4 / 4
  let gradF : ℝ → ℝ := fun z ↦ z ^ 3
  let x : ℕ → ℝ := Nat.rec 1 (fun _ prev ↦ prev - (1 / 3 : ℝ) * prev ^ 3)
  have hsmooth : HasLipschitzGradOn D 3 f gradF := by
    refine ⟨by norm_num, convex_Icc (-1) 1, fun z ↦ ?_, continuous_pow 3, fun a ha b hb ↦ ?_⟩
    · simpa [f, gradF] using hasFDerivAt_quartic_shift 0 z
    · exact cube_sub_cube_norm_le_Icc ha hb
  have hbdd : BddBelow (Set.range f) := by
    refine ⟨0, by rintro _ ⟨z, rfl⟩; dsimp [f]; positivity⟩
  have hfStar : fStar f = 0 := by
    rw [fStar_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le hbdd ⟨0, by simp [f]⟩
    · exact le_csInf ⟨0, 0, by simp [f]⟩ (by rintro _ ⟨z, rfl⟩; dsimp [f]; positivity)
  have hPL : SatisfiesThetaPLOn D (3 / 4) 4 f gradF := by
    rw [satisfiesThetaPLOn_iff_sq]
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, hbdd, fun z _ ↦ ?_⟩
    rw [hfStar, sub_zero]
    have hexp : (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 := by norm_num
    have hsq : f z = (z ^ 2 / 2) ^ (2 : ℕ) := by dsimp [f]; ring
    rw [hexp, hsq, ← Real.rpow_natCast (z ^ 2 / 2) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp [gradF]
    rw [sq_abs]
    linarith [show 2 * 4 * (z ^ 2 / 2) ^ 3 = (z ^ 3) ^ 2 by ring]
  have hxD : ∀ k : ℕ, x k ∈ D := by
    intro k
    induction k with
    | zero => change (1 : ℝ) ∈ D; exact ⟨by norm_num, by norm_num⟩
    | succ j ih =>
      change x j - (1 / 3 : ℝ) * (x j) ^ 3 ∈ D
      have hx2 : (x j) ^ 2 ≤ 1 := by nlinarith [ih.1, ih.2]
      constructor <;> nlinarith [ih.1, ih.2]
  have htraj : IsGDTrajectory 2 gradF (fun _ ↦ 1 / 3) x := fun _ _ ↦ by
    change x _ - _ = _; rfl
  have ha0_pos : 0 < f (x 0) - fStar f := by
    rw [hfStar]; change 0 < (1 : ℝ) ^ 4 / 4 - 0; norm_num
  have hrate := gd_rate_theta_gt_half (by norm_num) (by norm_num) hsmooth hPL htraj
    (fun i _ ↦ hxD i) (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl) ha0_pos (k := 2) le_rfl
  exact ⟨f, gradF, D, x, hsmooth, hPL, hxD, htraj, hfStar, ha0_pos, hrate⟩

/-- Non-vacuous witness for `θ = 3 / 4 > 1 / 2`, `RRAssumptionsOn`, and
`rr_perm_avg_descent_step` on `D = Set.Icc (-1 : ℝ) 1` with `N = 2` heterogeneous quartic
components `f_0(z) = z^4 / 4 + z`, `f_1(z) = z^4 / 4 - z`, `L = 3`, `μ = 4`, `σ = 1`, `α = 1 / 6`,
and `0 < F 1 - fStar F = 1 / 4`. -/
theorem exists_nontrivial_quartic_rr_thetaPLOn_witness :
    ∃ (f : Fin 2 → ℝ → ℝ) (gradF : Fin 2 → ℝ → ℝ) (D : Set ℝ),
      (∀ i : Fin 2, HasLipschitzGradOn D 3 (f i) (gradF i)) ∧
        SatisfiesThetaPLOn D (3 / 4) 4 (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF) ∧
        (∀ z ∈ D, (2 : ℝ)⁻¹ * ∑ i : Fin 2,
          ‖gradF i z - TauCeti.finiteSumGrad gradF z‖ ^ 2 ≤
          0 * (TauCeti.finiteSumObj f z - fStar (TauCeti.finiteSumObj f)) + (1 : ℝ) ^ 2) ∧
        (∀ (σ₀ : Equiv.Perm (Fin 2)) (i : ℕ), i ≤ 2 →
          rrInnerIter gradF (1 / 6) σ₀ 1 i ∈ D) ∧
        0 < TauCeti.finiteSumObj f 1 - fStar (TauCeti.finiteSumObj f) ∧
        (Nat.factorial 2 : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin 2),
              (TauCeti.finiteSumObj f (rrEpochStep gradF (1 / 6) π 1) -
                fStar (TauCeti.finiteSumObj f)) ≤
          (TauCeti.finiteSumObj f 1 - fStar (TauCeti.finiteSumObj f)) -
            ((1 / 6 : ℝ) / 4) * ‖TauCeti.finiteSumGrad gradF 1‖ ^ 2 +
            (3 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 / 6 : ℝ) ^ 3 / (2 * (2 : ℝ)) := by
  let D : Set ℝ := Set.Icc (-1 : ℝ) 1
  let f : Fin 2 → ℝ → ℝ := fun i z ↦ if i = 0 then z ^ 4 / 4 + z else z ^ 4 / 4 - z
  let gradF : Fin 2 → ℝ → ℝ := fun i z ↦ if i = 0 then z ^ 3 + 1 else z ^ 3 - 1
  have hcont_add : Continuous (fun z : ℝ ↦ z ^ 3 + 1) := (continuous_pow 3).add continuous_const
  have hcont_sub : Continuous (fun z : ℝ ↦ z ^ 3 - 1) := (continuous_pow 3).sub continuous_const
  have hf : ∀ i : Fin 2, HasLipschitzGradOn D 3 (f i) (gradF i) := by
    intro i
    by_cases hi : i = 0
    · refine ⟨by norm_num, convex_Icc (-1) 1, fun z ↦ ?_, ?_, fun a ha b hb ↦ ?_⟩
      · simpa [f, gradF, hi] using hasFDerivAt_quartic_shift 1 z
      · simpa only [gradF, hi, ↓reduceIte] using hcont_add
      · simp only [gradF, hi, ↓reduceIte, add_sub_add_right_eq_sub]
        exact cube_sub_cube_norm_le_Icc ha hb
    · refine ⟨by norm_num, convex_Icc (-1) 1, fun z ↦ ?_, ?_, fun a ha b hb ↦ ?_⟩
      · simpa [f, gradF, hi, sub_eq_add_neg] using hasFDerivAt_quartic_shift (-1) z
      · simpa only [gradF, hi, ↓reduceIte] using hcont_sub
      · simp only [gradF, hi, ↓reduceIte, sub_sub_sub_cancel_right]
        exact cube_sub_cube_norm_le_Icc ha hb
  have hF_eq : ∀ z : ℝ, TauCeti.finiteSumObj f z = z ^ 4 / 4 := by
    intro z
    rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]
    simp only [f, ↓reduceIte, Fin.reduceEq]
    ring
  have hG_eq : ∀ z : ℝ, TauCeti.finiteSumGrad gradF z = z ^ 3 := by
    intro z
    rw [TauCeti.finiteSumGrad_def, Fin.sum_univ_two]
    simp only [gradF, ↓reduceIte, Fin.reduceEq, smul_eq_mul]
    ring
  have hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f)) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; rw [hF_eq]; positivity⟩
  have hfStar : fStar (TauCeti.finiteSumObj f) = 0 := by
    rw [fStar_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le hbdd ⟨0, by rw [hF_eq]; norm_num⟩
    · exact le_csInf ⟨0, 0, by rw [hF_eq]; norm_num⟩
        (by rintro _ ⟨z, rfl⟩; rw [hF_eq]; positivity)
  have hPL : SatisfiesThetaPLOn D (3 / 4) 4 (TauCeti.finiteSumObj f)
      (TauCeti.finiteSumGrad gradF) := by
    rw [satisfiesThetaPLOn_iff_sq]
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, hbdd, fun z _ ↦ ?_⟩
    rw [hF_eq z, hG_eq z, hfStar, sub_zero]
    have hexp : (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 := by norm_num
    have hsq : z ^ 4 / 4 = (z ^ 2 / 2) ^ (2 : ℕ) := by ring
    rw [hexp, hsq, ← Real.rpow_natCast (z ^ 2 / 2) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, sq_abs]
    linarith [show 2 * 4 * (z ^ 2 / 2) ^ 3 = (z ^ 3) ^ 2 by ring]
  have hvar : ∀ z ∈ D, (2 : ℝ)⁻¹ * ∑ i : Fin 2,
        ‖gradF i z - TauCeti.finiteSumGrad gradF z‖ ^ 2 ≤
      0 * (TauCeti.finiteSumObj f z - fStar (TauCeti.finiteSumObj f)) + (1 : ℝ) ^ 2 := by
    intro z _
    rw [Fin.sum_univ_two, hG_eq z]
    simp only [gradF, ↓reduceIte, Fin.reduceEq, Real.norm_eq_abs]
    have h1 : |z ^ 3 + 1 - z ^ 3| ^ 2 = 1 := by
      have : z ^ 3 + 1 - z ^ 3 = 1 := by ring
      rw [this]; norm_num
    have h2 : |z ^ 3 - 1 - z ^ 3| ^ 2 = 1 := by
      have : z ^ 3 - 1 - z ^ 3 = -1 := by ring
      rw [this]; norm_num
    rw [h1, h2]; norm_num
  have hD_inner : ∀ (σ₀ : Equiv.Perm (Fin 2)) (i : ℕ), i ≤ 2 →
      rrInnerIter gradF (1 / 6) σ₀ 1 i ∈ D := by
    intro σ₀ i hi
    induction i with
    | zero => exact ⟨by norm_num, by norm_num⟩
    | succ j ih =>
      have hj2 : j < 2 := Nat.lt_of_succ_le hi
      rw [rrInnerIter_succ_of_lt gradF (1 / 6) σ₀ 1 hj2]
      have hz := ih hj2.le
      have hs : gradF (σ₀ ⟨j, hj2⟩) (rrInnerIter gradF (1 / 6) σ₀ 1 j) =
          (rrInnerIter gradF (1 / 6) σ₀ 1 j) ^ 3 +
            if σ₀ ⟨j, hj2⟩ = 0 then (1 : ℝ) else -1 := by
        by_cases h0 : σ₀ ⟨j, hj2⟩ = 0 <;> simp [gradF, h0, sub_eq_add_neg]
      rw [hs, smul_eq_mul]
      have heq_step : (1 / 6 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 12 := by norm_num
      rw [heq_step]
      exact quartic_inner_mem_Icc hz (by norm_num) (by norm_num)
        (by split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl])
  have hpos0 : 0 < TauCeti.finiteSumObj f 1 - fStar (TauCeti.finiteSumObj f) := by
    rw [hF_eq 1, hfStar]; norm_num
  have hdesc := rr_perm_avg_descent_step (by omega) (by norm_num : (0 : ℝ) < 3) hf hvar
    (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num : (1 / 6 : ℝ) ≤ 1 / (2 * 3)) 1 hD_inner
  exact ⟨f, gradF, D, hf, hPL, hvar, hD_inner, hpos0, by simpa using hdesc⟩

end Papers.arxiv_2406_05637

end
