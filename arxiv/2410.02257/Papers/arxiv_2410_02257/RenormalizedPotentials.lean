module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, David Kalaj, "Conformal
   and holomorphic barycenters in hyperbolic balls", arXiv:2410.02257,
   https://arxiv.org/abs/2410.02257. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02257.GeodesicConvexity

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Renormalized Hyperbolic Potentials in Poincaré and Bergman Balls

This module develops renormalized Poincaré and Bergman potentials for an arbitrary
null-measurable subset `A ⊆ ball (0 : E) 1` of finite positive measure (`0 < μ A < ⊤`), without
requiring boundary logarithmic moment integrability `IntegrableOn (fun y ↦ log (1 - ‖y‖ ^ 2)) A μ`:

* `renormalizedPoincarePotential μ A x := ∫ y in A, Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2)) ∂μ`
* `renormalizedBergmanPotential μ A z := ∫ w in A, Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) ∂μ`

Pointwise, these integrands differ from `logCoshSq (poincareDist x y)` and
`logCoshSq (bergmanDist z w)` by the `x`-independent (resp. `z`-independent) term
`Real.log (1 - ‖y‖ ^ 2)` (resp. `Real.log (1 - ‖w‖ ^ 2)`). Consequently, they are uniformly
bounded for each fixed interior point, continuous on the unit ball, strictly geodesically convex,
coercive at the boundary `‖x‖ → 1⁻`, admit a unique global minimizer on finite-dimensional spaces,
and satisfy exact Möbius / holomorphic-automorphism difference identities.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_02257

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### Shared Measure-Splitting and Boundary-Coercivity Helpers -/

section SharedHelpers

private lemma exists_closedBall_measure_split {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {A : Set E}
    (hA_sub : A ⊆ ball (0 : E) 1) (hA_pos : 0 < μ A) (hA_fin : μ A < ⊤) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧
      0 < μ.real (A ∩ closedBall (0 : E) r₀) - μ.real (A \ closedBall (0 : E) r₀) := by
  have hA_eq : A = ⋃ n : ℕ, A ∩ closedBall (0 : E) (1 - 1 / ((n : ℝ) + 2)) := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
    refine ⟨fun hyA ↦ ?_, fun ⟨_, hyA, _⟩ ↦ hyA⟩
    have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp (hA_sub hyA)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖y‖))
    refine ⟨n, hyA, ?_⟩
    have h1y : 0 < 1 - ‖y‖ := sub_pos.mpr hy_lt
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ h1y] at hn
    have hinv : 1 / ((n : ℝ) + 2) ≤ 1 - ‖y‖ := by
      rw [div_le_iff₀ hn2]
      nlinarith
    linarith
  have hmono : Monotone (fun n : ℕ ↦ A ∩ closedBall (0 : E) (1 - 1 / ((n : ℝ) + 2))) := by
    intro m n hmn
    refine inter_subset_inter_right A (closedBall_subset_closedBall ?_)
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    linarith [one_div_le_one_div_of_le hm2 hle]
  have htend_meas :
      Tendsto (fun n : ℕ ↦ μ (A ∩ closedBall (0 : E) (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 (μ A)) := by
    have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [← hA_eq] at hlim
  have htend_real :
      Tendsto (fun n : ℕ ↦ μ.real (A ∩ closedBall (0 : E) (1 - 1 / ((n : ℝ) + 2))))
        atTop (𝓝 (μ.real A)) :=
    (ENNReal.tendsto_toReal hA_fin.ne).comp htend_meas
  have hA_real_pos : 0 < μ.real A := ENNReal.toReal_pos hA_pos.ne' hA_fin.ne
  have hlt : (2 / 3 : ℝ) * μ.real A < μ.real A := by linarith
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htend_real).1 ((2 / 3 : ℝ) * μ.real A) hlt).exists
  set r₀ : ℝ := 1 - 1 / ((N : ℝ) + 2)
  have hr₀_nonneg : 0 ≤ r₀ := by
    dsimp only [r₀]
    have hdiv : 1 / ((N : ℝ) + 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    linarith
  have hr₀_lt : r₀ < 1 := by
    dsimp only [r₀]
    have : 0 < 1 / ((N : ℝ) + 2) := by positivity
    linarith
  have hS_meas : MeasurableSet (closedBall (0 : E) r₀) := measurableSet_closedBall
  have hadd_enn : μ (A ∩ closedBall (0 : E) r₀) + μ (A \ closedBall (0 : E) r₀) = μ A :=
    measure_inter_add_sdiff A hS_meas
  have h0_fin : μ (A ∩ closedBall (0 : E) r₀) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hA_fin).ne
  have h1_fin : μ (A \ closedBall (0 : E) r₀) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt hA_fin).ne
  have hadd_real :
      μ.real (A ∩ closedBall (0 : E) r₀) + μ.real (A \ closedBall (0 : E) r₀) = μ.real A := by
    simp only [Measure.real_def]
    rw [← ENNReal.toReal_add h0_fin h1_fin, hadd_enn]
  exact ⟨r₀, hr₀_nonneg, hr₀_lt, by linarith⟩

private lemma tendsto_neg_log_one_sub_norm_atTop {E : Type*} [NormedAddCommGroup E]
    {c C : ℝ} (hc : 0 < c) :
    Tendsto (fun x : E ↦ c * (-Real.log (1 - ‖x‖)) + C)
      ((𝓝[<] (1 : ℝ)).comap norm) atTop := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      simpa only [sub_self] using hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  have hlog : Tendsto (fun t : ℝ ↦ -Real.log (1 - t)) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  have hlin : Tendsto (fun t : ℝ ↦ c * (-Real.log (1 - t)) + C) (𝓝[<] (1 : ℝ)) atTop :=
    (Tendsto.const_mul_atTop hc hlog).atTop_add tendsto_const_nhds
  exact hlin.comp tendsto_comap

private lemma integral_split_closedBall {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {A : Set E}
    {f : E → ℝ} (hf : IntegrableOn f A μ) (r : ℝ) :
    ∫ y in A, f y ∂μ =
      (∫ y in A ∩ closedBall (0 : E) r, f y ∂μ) +
        (∫ y in A \ closedBall (0 : E) r, f y ∂μ) := by
  have hS : MeasurableSet (closedBall (0 : E) r) := measurableSet_closedBall
  have hsplit := (integral_add_compl hS hf).symm
  rw [Measure.restrict_restrict hS, Measure.restrict_restrict hS.compl,
    inter_comm (closedBall (0 : E) r) A,
    show (closedBall (0 : E) r)ᶜ ∩ A = A \ closedBall (0 : E) r by rw [sdiff_eq, inter_comm]]
    at hsplit
  exact hsplit

end SharedHelpers

/-! ### Section 1: Renormalized Poincaré Potential -/

section RenormalizedPoincareDef

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The renormalized Poincaré potential functional
`x ↦ ∫ y in A, log (poincareDenom x y / (1 - ‖x‖ ^ 2)) ∂μ`, which is finite for every
null-measurable `A ⊆ ball (0 : E) 1` of finite measure without boundary log-integrability. -/
noncomputable def renormalizedPoincarePotential (μ : Measure E) (A : Set E) (x : E) : ℝ :=
  ∫ y in A, Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2)) ∂μ

lemma renormalizedPoincarePotential_def (μ : Measure E) (A : Set E) (x : E) :
    renormalizedPoincarePotential μ A x =
      ∫ y in A, Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2)) ∂μ := by rfl

@[simp]
theorem renormalizedPoincarePotential_zero (μ : Measure E) (A : Set E) :
    renormalizedPoincarePotential μ A 0 = 0 := by
  simp [renormalizedPoincarePotential_def]

end RenormalizedPoincareDef

section RenormalizedPoincareBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise identity linking the renormalized Poincaré integrand to `logCoshSq (poincareDist x y)`
shifted by the `x`-independent boundary term `Real.log (1 - ‖y‖ ^ 2)`. -/
theorem renormalizedPoincareIntegrand_eq_logCoshSq_add {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2)) =
      logCoshSq (poincareDist x y) + Real.log (1 - ‖y‖ ^ 2) := by
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hden : 0 < poincareDenom x y := poincareDenom_pos hx hy
  rw [logCoshSq_def, cosh_sq_poincareDist hx hy, ← div_div,
    Real.log_div (div_pos hden hx1).ne' hy1.ne']
  ring

private lemma poincareDenom_eq_inner (x y : E) :
    poincareDenom x y = 1 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [poincareDenom_def, norm_sub_sq_real]
  ring

private lemma one_sub_mul_norm_sq_le_poincareDenom (x y : E) :
    (1 - ‖x‖ * ‖y‖) ^ 2 ≤ poincareDenom x y := by
  rw [poincareDenom_eq_inner]
  have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  nlinarith

/-- Uniform lower bound `(1 - ‖x‖) ^ 2 ≤ poincareDenom x y` on the open unit ball. -/
theorem one_sub_norm_sq_le_poincareDenom {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    (1 - ‖x‖) ^ 2 ≤ poincareDenom x y := by
  have h1 : 1 - ‖x‖ ≤ 1 - ‖x‖ * ‖y‖ := by nlinarith [norm_nonneg x, norm_nonneg y]
  have h2 : (1 - ‖x‖) ^ 2 ≤ (1 - ‖x‖ * ‖y‖) ^ 2 := by nlinarith
  exact h2.trans (one_sub_mul_norm_sq_le_poincareDenom x y)

/-- Uniform upper bound `poincareDenom x y ≤ 4` on the open unit ball. -/
theorem poincareDenom_le_four {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    poincareDenom x y ≤ 4 := by
  rw [poincareDenom_eq_inner]
  have hcs : -(‖x‖ * ‖y‖) ≤ ⟪x, y⟫_ℝ := neg_le_of_abs_le (abs_real_inner_le_norm x y)
  have hxy : ‖x‖ * ‖y‖ ≤ 1 := by nlinarith [norm_nonneg x, norm_nonneg y]
  have hxy2 : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ 1 := by
    have hsq : (‖x‖ * ‖y‖) ^ 2 ≤ 1 := by nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]
    linarith
  linarith

/-- Compact-subset lower bound `(1 - r) ^ 2 ≤ poincareDenom x y` when `‖x‖ < 1` and
`‖y‖ ≤ r < 1`. -/
theorem one_sub_sq_le_poincareDenom_of_norm_le {x y : E} {r : ℝ}
    (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ r) (hr : r < 1) :
    (1 - r) ^ 2 ≤ poincareDenom x y := by
  have h1 : 1 - r ≤ 1 - ‖x‖ * ‖y‖ := by nlinarith [norm_nonneg x, norm_nonneg y]
  have h2 : (1 - r) ^ 2 ≤ (1 - ‖x‖ * ‖y‖) ^ 2 := by nlinarith
  exact h2.trans (one_sub_mul_norm_sq_le_poincareDenom x y)

/-- Uniform lower bound on the renormalized Poincaré integrand over `y ∈ ball (0 : E) 1`. -/
theorem log_le_renormalizedPoincareIntegrand {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Real.log ((1 - ‖x‖) / 2) ≤ Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2)) := by
  have hx1 : 0 < 1 - ‖x‖ := sub_pos.mpr hx
  have hx2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hden := one_sub_norm_sq_le_poincareDenom hx hy
  have hle : (1 - ‖x‖) / 2 ≤ poincareDenom x y / (1 - ‖x‖ ^ 2) := by
    rw [div_le_div_iff₀ zero_lt_two hx2]
    have hfac : (1 - ‖x‖) * (1 - ‖x‖ ^ 2) = (1 - ‖x‖) ^ 2 * (1 + ‖x‖) := by ring
    rw [hfac]
    nlinarith [sq_nonneg (1 - ‖x‖)]
  exact Real.log_le_log (by positivity) hle

/-- Uniform upper bound on the renormalized Poincaré integrand over `y ∈ ball (0 : E) 1`. -/
theorem renormalizedPoincareIntegrand_le_log {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2)) ≤ Real.log (4 / (1 - ‖x‖ ^ 2)) := by
  have hx2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hden_pos : 0 < poincareDenom x y := poincareDenom_pos hx hy
  exact Real.log_le_log (div_pos hden_pos hx2)
    (div_le_div_of_nonneg_right (poincareDenom_le_four hx hy) hx2.le)

private lemma log_compact_le_renormalizedPoincareIntegrand {x y : E} {r : ℝ}
    (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ r) (hr : r < 1) :
    Real.log ((1 - r) ^ 2 / 2) - Real.log (1 - ‖x‖) ≤
      Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2)) := by
  have hx1 : 0 < 1 - ‖x‖ := sub_pos.mpr hx
  have hx2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hr1 : 0 < 1 - r := sub_pos.mpr hr
  have hden := one_sub_sq_le_poincareDenom_of_norm_le hx hy hr
  have hden_nonneg : 0 ≤ poincareDenom x y := (sq_nonneg _).trans hden
  have hle : (1 - r) ^ 2 / 2 / (1 - ‖x‖) ≤ poincareDenom x y / (1 - ‖x‖ ^ 2) := by
    rw [div_div, div_le_div_iff₀ (by positivity) hx2]
    have hfac : 1 - ‖x‖ ^ 2 = (1 - ‖x‖) * (1 + ‖x‖) := by ring
    rw [hfac]
    calc (1 - r) ^ 2 * ((1 - ‖x‖) * (1 + ‖x‖))
        ≤ poincareDenom x y * ((1 - ‖x‖) * (1 + ‖x‖)) := by gcongr
      _ ≤ poincareDenom x y * (2 * (1 - ‖x‖)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hden_nonneg
  rw [← Real.log_div (by positivity) hx1.ne']
  exact Real.log_le_log (by positivity) hle

private lemma poincareReflection_zero_eq (a : E) : poincareReflection a 0 = a := by
  rw [poincareReflection_def, poincareDenom_zero_left]
  simp only [inv_one, one_smul, zero_sub, norm_neg, sub_zero]
  rw [← add_smul]
  simp

private lemma renormalizedPoincareIntegrand_poincareReflection_sub {a x y : E}
    (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Real.log (poincareDenom (poincareReflection a x) y /
        (1 - ‖poincareReflection a x‖ ^ 2)) -
      Real.log (poincareDenom a y / (1 - ‖a‖ ^ 2)) =
    Real.log (poincareDenom x (poincareReflection a y) / (1 - ‖x‖ ^ 2)) := by
  have hfx : ‖poincareReflection a x‖ < 1 := norm_poincareReflection_lt_one ha hx
  have hfy : ‖poincareReflection a y‖ < 1 := norm_poincareReflection_lt_one ha hy
  have hd1 : poincareDist (poincareReflection a x) y = poincareDist x (poincareReflection a y) := by
    have h := poincareDist_poincareReflection ha hx hfy
    rwa [poincareReflection_involutive ha hy] at h
  have hd2 : poincareDist a y = poincareDist 0 (poincareReflection a y) := by
    have h := poincareDist_poincareReflection ha (by simp : ‖(0 : E)‖ < 1) hfy
    rwa [poincareReflection_zero_eq, poincareReflection_involutive ha hy] at h
  have h0u := renormalizedPoincareIntegrand_eq_logCoshSq_add (by simp : ‖(0 : E)‖ < 1) hfy
  simp only [poincareDenom_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, div_one, Real.log_one] at h0u
  rw [renormalizedPoincareIntegrand_eq_logCoshSq_add hfx hy,
    renormalizedPoincareIntegrand_eq_logCoshSq_add ha hy,
    renormalizedPoincareIntegrand_eq_logCoshSq_add hx hfy, hd1, hd2]
  linarith

private lemma continuousOn_renormalizedPoincareIntegrand_right {x : E}
    (hx : x ∈ ball (0 : E) 1) :
    ContinuousOn (fun y ↦ Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2))) (ball (0 : E) 1) := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hx2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  refine ContinuousOn.log ?_ fun y hy ↦
    (div_pos (poincareDenom_pos hx' (mem_ball_zero_iff.mp hy)) hx2).ne'
  refine ContinuousOn.div ?_ continuousOn_const fun _ _ ↦ hx2.ne'
  have hcont : Continuous (fun y : E ↦ poincareDenom x y) := by
    have heq : (fun y : E ↦ poincareDenom x y) =
        fun y ↦ ‖x - y‖ ^ 2 + (1 - ‖y‖ ^ 2) * (1 - ‖x‖ ^ 2) := funext (poincareDenom_def x)
    rw [heq]
    fun_prop
  exact hcont.continuousOn

end RenormalizedPoincareBounds

section RenormalizedPoincareAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Integrability of the renormalized Poincaré integrand over any null-measurable subset
`A ⊆ ball (0 : E) 1` of finite measure, with no boundary logarithmic moment assumption. -/
theorem integrableOn_renormalizedPoincareIntegrand {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_fin : μ A < ⊤) {x : E} (hx : x ∈ ball (0 : E) 1) :
    IntegrableOn (fun y ↦ Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2))) A μ := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  let C : ℝ := max |Real.log ((1 - ‖x‖) / 2)| |Real.log (4 / (1 - ‖x‖ ^ 2))|
  have : Fact (μ A < ⊤) := ⟨hA_fin⟩
  refine (integrableOn_const (C := C) (μ := μ) (s := A)).mono' ?_ ?_
  · exact ((continuousOn_renormalizedPoincareIntegrand_right hx).aestronglyMeasurable
      isOpen_ball.measurableSet).mono_measure (Measure.restrict_mono hA_sub le_rfl)
  · filter_upwards [ae_restrict_mem₀ hA_meas] with y hyA
    have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp (hA_sub hyA)
    have hlo := log_le_renormalizedPoincareIntegrand hx' hy'
    have hhi := renormalizedPoincareIntegrand_le_log hx' hy'
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (Real.log ((1 - ‖x‖) / 2)),
        le_max_left |Real.log ((1 - ‖x‖) / 2)| |Real.log (4 / (1 - ‖x‖ ^ 2))|]
    · linarith [le_abs_self (Real.log (4 / (1 - ‖x‖ ^ 2))),
        le_max_right |Real.log ((1 - ‖x‖) / 2)| |Real.log (4 / (1 - ‖x‖ ^ 2))|]

/-- Continuity of `renormalizedPoincarePotential μ A` on `ball (0 : E) 1`. -/
theorem continuousOn_renormalizedPoincarePotential {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_fin : μ A < ⊤) :
    ContinuousOn (renormalizedPoincarePotential μ A) (ball (0 : E) 1) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro x₀
  set r : ℝ := (‖x₀.1‖ + 1) / 2
  have hx₀_lt : ‖x₀.1‖ < r := by
    have h0 : ‖x₀.1‖ < 1 := mem_ball_zero_iff.mp x₀.2
    dsimp only [r]
    linarith
  have hr_lt : r < 1 := by
    have h0 : ‖x₀.1‖ < 1 := mem_ball_zero_iff.mp x₀.2
    dsimp only [r]
    linarith
  have hr_nonneg : 0 ≤ r := by
    dsimp only [r]
    linarith [norm_nonneg x₀.1]
  have hr1 : 0 < 1 - r := sub_pos.mpr hr_lt
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  let C : ℝ := max |Real.log ((1 - r) / 2)| |Real.log (4 / (1 - r ^ 2))|
  have : Fact (μ A < ⊤) := ⟨hA_fin⟩
  have hbound_int : Integrable (fun _ : E ↦ C) (μ.restrict A) := integrableOn_const
  refine continuousAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ hbound_int ?_
  · filter_upwards with x
    exact ((continuousOn_renormalizedPoincareIntegrand_right x.2).aestronglyMeasurable
      isOpen_ball.measurableSet).mono_measure (Measure.restrict_mono hA_sub le_rfl)
  · have hnhds : ∀ᶠ x : ball (0 : E) 1 in 𝓝 x₀, ‖x.1‖ < r :=
      (continuous_norm.comp continuous_subtype_val).continuousAt.eventually
        (gt_mem_nhds hx₀_lt)
    filter_upwards [hnhds] with x hxr
    filter_upwards [ae_restrict_mem₀ hA_meas] with y hyA
    have hx' : ‖x.1‖ < 1 := mem_ball_zero_iff.mp x.2
    have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp (hA_sub hyA)
    have hx1 : 0 < 1 - ‖x.1‖ := sub_pos.mpr hx'
    have hx2 : 0 < 1 - ‖x.1‖ ^ 2 := by nlinarith [norm_nonneg x.1]
    have hlo_r : Real.log ((1 - r) / 2) ≤ Real.log ((1 - ‖x.1‖) / 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hhi_r : Real.log (4 / (1 - ‖x.1‖ ^ 2)) ≤ Real.log (4 / (1 - r ^ 2)) := by
      refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hr2 ?_)
      nlinarith [norm_nonneg x.1]
    have hlo := hlo_r.trans (log_le_renormalizedPoincareIntegrand hx' hy')
    have hhi := (renormalizedPoincareIntegrand_le_log hx' hy').trans hhi_r
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (Real.log ((1 - r) / 2)),
        le_max_left |Real.log ((1 - r) / 2)| |Real.log (4 / (1 - r ^ 2))|]
    · linarith [le_abs_self (Real.log (4 / (1 - r ^ 2))),
        le_max_right |Real.log ((1 - r) / 2)| |Real.log (4 / (1 - r ^ 2))|]
  · filter_upwards [ae_restrict_mem₀ hA_meas] with y hyA
    have hx₀' : ‖x₀.1‖ < 1 := mem_ball_zero_iff.mp x₀.2
    have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp (hA_sub hyA)
    have hx₀2 : 0 < 1 - ‖x₀.1‖ ^ 2 := by nlinarith [norm_nonneg x₀.1]
    have hden_cont : ContinuousAt (fun x : ball (0 : E) 1 ↦ poincareDenom x.1 y) x₀ := by
      have h1 : Continuous (fun x : E ↦ poincareDenom x y) := by
        have heq : (fun x : E ↦ poincareDenom x y) =
            fun x ↦ ‖x - y‖ ^ 2 + (1 - ‖y‖ ^ 2) * (1 - ‖x‖ ^ 2) :=
          funext fun x ↦ poincareDenom_def x y
        rw [heq]
        fun_prop
      exact (h1.comp continuous_subtype_val).continuousAt
    have hsub_cont : ContinuousAt (fun x : ball (0 : E) 1 ↦ 1 - ‖x.1‖ ^ 2) x₀ := by
      fun_prop
    exact (hden_cont.div hsub_cont hx₀2.ne').log (div_pos (poincareDenom_pos hx₀' hy') hx₀2).ne'

/-- Strict geodesic convexity of `renormalizedPoincarePotential μ A` on `Metric.PoincareBall E`. -/
theorem strictlyGeodesicallyConvexOn_renormalizedPoincarePotential {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_pos : 0 < μ A) (hA_fin : μ A < ⊤) :
    IsStrictlyGeodesicallyConvexOn (Set.univ : Set (Metric.PoincareBall E))
      (fun x ↦ renormalizedPoincarePotential μ A x.toBall.1) := by
  intro a b γ _ _ hab hγ t ht
  refine ⟨mem_univ _, ?_⟩
  have ha_ball : a.toBall.1 ∈ ball (0 : E) 1 := a.toBall.2
  have hb_ball : b.toBall.1 ∈ ball (0 : E) 1 := b.toBall.2
  have hgt_ball : (γ t).toBall.1 ∈ ball (0 : E) 1 := (γ t).toBall.2
  have hint_gt := integrableOn_renormalizedPoincareIntegrand hA_meas hA_sub hA_fin hgt_ball
  have hint_a := integrableOn_renormalizedPoincareIntegrand hA_meas hA_sub hA_fin ha_ball
  have hint_b := integrableOn_renormalizedPoincareIntegrand hA_meas hA_sub hA_fin hb_ball
  have hint_rhs := (hint_a.const_mul (1 - t)).add (hint_b.const_mul t)
  dsimp only
  rw [renormalizedPoincarePotential_def, renormalizedPoincarePotential_def,
    renormalizedPoincarePotential_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_a.const_mul _) (hint_b.const_mul _)]
  let diff : E → ℝ := fun y ↦
    ((1 - t) * Real.log (poincareDenom a.toBall.1 y / (1 - ‖a.toBall.1‖ ^ 2)) +
      t * Real.log (poincareDenom b.toBall.1 y / (1 - ‖b.toBall.1‖ ^ 2))) -
    Real.log (poincareDenom (γ t).toBall.1 y / (1 - ‖(γ t).toBall.1‖ ^ 2))
  have hdiff_pos_on : ∀ y ∈ A, 0 < diff y := by
    intro y hyA
    have hy_ball : y ∈ ball (0 : E) 1 := hA_sub hyA
    have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy_ball
    set py : Metric.PoincareBall E := Metric.PoincareBall.ofBall ⟨y, hy_ball⟩
    have h1 : poincareDist (γ t).toBall.1 y = dist (γ t) py := by
      rw [poincareDist_eq_dist_poincareBall hgt_ball hy_ball]; rfl
    have h2 : poincareDist a.toBall.1 y = dist a py := by
      rw [poincareDist_eq_dist_poincareBall ha_ball hy_ball]; rfl
    have h3 : poincareDist b.toBall.1 y = dist b py := by
      rw [poincareDist_eq_dist_poincareBall hb_ball hy_ball]; rfl
    have hsc := (isStrictlyGeodesicallyConvexOn_logCoshSq_dist_right py
      (mem_univ a) (mem_univ b) hab hγ ht).2
    dsimp only [diff]
    rw [renormalizedPoincareIntegrand_eq_logCoshSq_add (mem_ball_zero_iff.mp ha_ball) hy',
      renormalizedPoincareIntegrand_eq_logCoshSq_add (mem_ball_zero_iff.mp hb_ball) hy',
      renormalizedPoincareIntegrand_eq_logCoshSq_add (mem_ball_zero_iff.mp hgt_ball) hy',
      h1, h2, h3]
    linarith
  have hdiff_nonneg_ae : 0 ≤ᵐ[μ.restrict A] diff := by
    filter_upwards [ae_restrict_mem₀ hA_meas] with y hyA
    exact (hdiff_pos_on y hyA).le
  have hsupp_pos : 0 < (μ.restrict A) (Function.support diff) := by
    have hsub_supp : A ⊆ Function.support diff := fun y hyA ↦ (hdiff_pos_on y hyA).ne'
    calc (0 : ℝ≥0∞) < μ A := hA_pos
      _ = (μ.restrict A) A := (Measure.restrict_apply_self μ A).symm
      _ ≤ (μ.restrict A) (Function.support diff) := measure_mono hsub_supp
  have hint_diff_pos : 0 < ∫ y in A, diff y ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hdiff_nonneg_ae (hint_rhs.sub hint_gt)).mpr hsupp_pos
  have hint_sub : ∫ y in A, diff y ∂μ =
      (∫ y in A, ((1 - t) * Real.log (poincareDenom a.toBall.1 y / (1 - ‖a.toBall.1‖ ^ 2)) +
        t * Real.log (poincareDenom b.toBall.1 y / (1 - ‖b.toBall.1‖ ^ 2))) ∂μ) -
      ∫ y in A, Real.log (poincareDenom (γ t).toBall.1 y / (1 - ‖(γ t).toBall.1‖ ^ 2)) ∂μ :=
    integral_sub hint_rhs hint_gt
  linarith

/-- Boundary coercivity: `renormalizedPoincarePotential μ A x → +∞` as `‖x‖ → 1⁻`. -/
theorem tendsto_renormalizedPoincarePotential_atTop_of_norm_tendsto_one
    {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_pos : 0 < μ A) (hA_fin : μ A < ⊤) :
    Tendsto (renormalizedPoincarePotential μ A) (𝓝[<] (1 : ℝ) |>.comap norm) atTop := by
  obtain ⟨r₀, _, hr₀_lt, hc_pos⟩ := exists_closedBall_measure_split hA_sub hA_pos hA_fin
  set A₀ := A ∩ closedBall (0 : E) r₀
  set A₁ := A \ closedBall (0 : E) r₀
  have hS_meas : MeasurableSet (closedBall (0 : E) r₀) := measurableSet_closedBall
  have hA₀_meas : NullMeasurableSet A₀ μ := hA_meas.inter hS_meas.nullMeasurableSet
  have hA₁_meas : NullMeasurableSet A₁ μ := hA_meas.diff hS_meas.nullMeasurableSet
  have hA₀_fin : μ A₀ < ⊤ := (measure_mono inter_subset_left).trans_lt hA_fin
  have hA₁_fin : μ A₁ < ⊤ := (measure_mono sdiff_subset).trans_lt hA_fin
  have : Fact (μ A₀ < ⊤) := ⟨hA₀_fin⟩
  have : Fact (μ A₁ < ⊤) := ⟨hA₁_fin⟩
  let c : ℝ := μ.real A₀ - μ.real A₁
  let C : ℝ := μ.real A₀ * Real.log ((1 - r₀) ^ 2 / 2) - μ.real A₁ * Real.log 2
  refine tendsto_atTop_mono' _ ?_ (tendsto_neg_log_one_sub_norm_atTop (E := E) (C := C) hc_pos)
  filter_upwards [preimage_mem_comap (self_mem_nhdsWithin (s := Iio (1 : ℝ)))] with x hx_lt
  have hx_ball : x ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr hx_lt
  have hf_int := integrableOn_renormalizedPoincareIntegrand hA_meas hA_sub hA_fin hx_ball
  have hsplit := integral_split_closedBall hf_int r₀
  have hbound0 :
      μ.real A₀ * (Real.log ((1 - r₀) ^ 2 / 2) - Real.log (1 - ‖x‖)) ≤
        ∫ y in A₀, Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2)) ∂μ := by
    have hconst : IntegrableOn (fun _ : E ↦ Real.log ((1 - r₀) ^ 2 / 2) - Real.log (1 - ‖x‖))
        A₀ μ := integrableOn_const
    have hle : ∀ᵐ y ∂μ.restrict A₀,
        Real.log ((1 - r₀) ^ 2 / 2) - Real.log (1 - ‖x‖) ≤
          Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2)) := by
      filter_upwards [ae_restrict_mem₀ hA₀_meas] with y hyA₀
      have hy_r₀ : ‖y‖ ≤ r₀ := by simpa [A₀, mem_closedBall, dist_zero_right] using hyA₀.2
      exact log_compact_le_renormalizedPoincareIntegrand hx_lt hy_r₀ hr₀_lt
    calc μ.real A₀ * (Real.log ((1 - r₀) ^ 2 / 2) - Real.log (1 - ‖x‖))
        = ∫ _ in A₀, (Real.log ((1 - r₀) ^ 2 / 2) - Real.log (1 - ‖x‖)) ∂μ := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in A₀, Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2)) ∂μ :=
          setIntegral_mono_ae_restrict hconst (hf_int.mono_set inter_subset_left) hle
  have hbound1 :
      μ.real A₁ * (Real.log (1 - ‖x‖) - Real.log 2) ≤
        ∫ y in A₁, Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2)) ∂μ := by
    have hconst : IntegrableOn (fun _ : E ↦ Real.log (1 - ‖x‖) - Real.log 2) A₁ μ :=
      integrableOn_const
    have hle : ∀ᵐ y ∂μ.restrict A₁,
        Real.log (1 - ‖x‖) - Real.log 2 ≤ Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2)) := by
      filter_upwards [ae_restrict_mem₀ hA₁_meas] with y hyA₁
      have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp (hA_sub hyA₁.1)
      have h1x : 0 < 1 - ‖x‖ := sub_pos.mpr hx_lt
      rw [← Real.log_div h1x.ne' two_ne_zero]
      exact log_le_renormalizedPoincareIntegrand hx_lt hy'
    calc μ.real A₁ * (Real.log (1 - ‖x‖) - Real.log 2)
        = ∫ _ in A₁, (Real.log (1 - ‖x‖) - Real.log 2) ∂μ := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in A₁, Real.log (poincareDenom x y / (1 - ‖x‖ ^ 2)) ∂μ :=
          setIntegral_mono_ae_restrict hconst (hf_int.mono_set sdiff_subset) hle
  rw [renormalizedPoincarePotential_def, hsplit]
  dsimp only [c, C]
  linarith

/-- Existence and uniqueness of the global minimizer of `renormalizedPoincarePotential μ A` on
`ball (0 : E) 1` in finite dimension, with no boundary logarithmic moment assumption. -/
theorem existsUnique_isMinOn_renormalizedPoincarePotential [FiniteDimensional ℝ E]
    {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_pos : 0 < μ A) (hA_fin : μ A < ⊤) :
    ∃! x ∈ ball (0 : E) 1, IsMinOn (renormalizedPoincarePotential μ A) (ball (0 : E) 1) x := by
  have htend := tendsto_renormalizedPoincarePotential_atTop_of_norm_tendsto_one
    hA_meas hA_sub hA_pos hA_fin
  have hev_nhds := Filter.tendsto_atTop.mp htend 1
  rw [Filter.eventually_comap] at hev_nhds
  obtain ⟨r₀, hr₀_lt, hr₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev_nhds
  have hr₀_lt' : r₀ < 1 := hr₀_lt
  set r := max 0 ((r₀ + 1) / 2)
  have hr_nonneg : 0 ≤ r := le_max_left _ _
  have hr_lt : r < 1 := max_lt zero_lt_one (by linarith)
  have hcomp : IsCompact (closedBall (0 : E) r) := isCompact_closedBall 0 r
  have hsub_ball : closedBall (0 : E) r ⊆ ball (0 : E) 1 := closedBall_subset_ball hr_lt
  have hne : (closedBall (0 : E) r).Nonempty := ⟨0, mem_closedBall_self hr_nonneg⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne
    ((continuousOn_renormalizedPoincarePotential hA_meas hA_sub hA_fin).mono hsub_ball)
  have h0_le : renormalizedPoincarePotential μ A x₀ ≤ 0 := by
    simpa [renormalizedPoincarePotential_zero] using hx₀_min (mem_closedBall_self hr_nonneg)
  have hmin_ball : IsMinOn (renormalizedPoincarePotential μ A) (ball (0 : E) 1) x₀ := by
    intro y hy_ball
    by_cases hy_r : y ∈ closedBall (0 : E) r
    · exact hx₀_min hy_r
    · rw [mem_closedBall, dist_zero_right, not_le] at hy_r
      have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy_ball
      have hy_ioo : ‖y‖ ∈ Ioo r₀ 1 :=
        ⟨lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hy_r, hy_lt⟩
      have hge : 1 ≤ renormalizedPoincarePotential μ A y := by
        convert hr₀_sub hy_ioo y rfl
      exact h0_le.trans (by linarith)
  refine ⟨x₀, ⟨hsub_ball hx₀_mem, hmin_ball⟩, ?_⟩
  rintro x₁ ⟨hx₁_ball, hx₁_min⟩
  by_contra hne_x
  set u₀ : Metric.PoincareBall E := Metric.PoincareBall.ofBall ⟨x₀, hsub_ball hx₀_mem⟩
  set u₁ : Metric.PoincareBall E := Metric.PoincareBall.ofBall ⟨x₁, hx₁_ball⟩
  have hu_ne : u₁ ≠ u₀ := fun h ↦ hne_x (congrArg (fun u : Metric.PoincareBall E ↦ u.toBall.1) h)
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment u₁ u₀
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsc := (strictlyGeodesicallyConvexOn_renormalizedPoincarePotential
    hA_meas hA_sub hA_pos hA_fin (mem_univ u₁) (mem_univ u₀) hu_ne hγ hmid).2
  have hm_le : renormalizedPoincarePotential μ A x₀ ≤
      renormalizedPoincarePotential μ A (γ (1 / 2)).toBall.1 :=
    hmin_ball (γ (1 / 2)).toBall.2
  have hx₁_le : renormalizedPoincarePotential μ A x₁ ≤ renormalizedPoincarePotential μ A x₀ :=
    hx₁_min (hsub_ball hx₀_mem)
  change renormalizedPoincarePotential μ A (γ (1 / 2)).toBall.1 <
    (1 - 1 / 2) * renormalizedPoincarePotential μ A x₁ +
      1 / 2 * renormalizedPoincarePotential μ A x₀ at hsc
  linarith

/-- Möbius reflection difference identity for `renormalizedPoincarePotential μ A`. -/
theorem renormalizedPoincarePotential_poincareReflection_sub {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_fin : μ A < ⊤) {a x : E} (ha : a ∈ ball (0 : E) 1) (hx : x ∈ ball (0 : E) 1) :
    renormalizedPoincarePotential μ A (poincareReflection a x) -
      renormalizedPoincarePotential μ A a =
      ∫ y in A, Real.log (poincareDenom x (poincareReflection a y) / (1 - ‖x‖ ^ 2)) ∂μ := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hax_ball : poincareReflection a x ∈ ball (0 : E) 1 :=
    mapsTo_poincareReflection_ball ha hx
  have hint_ax := integrableOn_renormalizedPoincareIntegrand hA_meas hA_sub hA_fin hax_ball
  have hint_a := integrableOn_renormalizedPoincareIntegrand hA_meas hA_sub hA_fin ha
  rw [renormalizedPoincarePotential_def, renormalizedPoincarePotential_def,
    ← integral_sub hint_ax hint_a]
  refine setIntegral_congr_ae₀ hA_meas ?_
  filter_upwards with y hyA
  exact renormalizedPoincareIntegrand_poincareReflection_sub ha' hx'
    (mem_ball_zero_iff.mp (hA_sub hyA))

end RenormalizedPoincareAnalysis

/-! ### Section 2: Renormalized Bergman Potential -/

section RenormalizedBergmanDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]

/-- The renormalized Bergman potential functional
`z ↦ ∫ w in A, log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) ∂μ`, which is finite for every
null-measurable `A ⊆ ball (0 : E) 1` of finite measure without boundary log-integrability. -/
noncomputable def renormalizedBergmanPotential (μ : Measure E) (A : Set E) (z : E) : ℝ :=
  ∫ w in A, Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) ∂μ

lemma renormalizedBergmanPotential_def (μ : Measure E) (A : Set E) (z : E) :
    renormalizedBergmanPotential μ A z =
      ∫ w in A, Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) ∂μ := by rfl

@[simp]
theorem renormalizedBergmanPotential_zero (μ : Measure E) (A : Set E) :
    renormalizedBergmanPotential μ A 0 = 0 := by
  simp [renormalizedBergmanPotential_def]

end RenormalizedBergmanDef

section RenormalizedBergmanBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma norm_one_sub_inner_comm (z w : E) :
    ‖1 - ⟪w, z⟫_ℂ‖ = ‖1 - ⟪z, w⟫_ℂ‖ := by
  have hconj : starRingEnd ℂ (1 - ⟪w, z⟫_ℂ) = 1 - ⟪z, w⟫_ℂ := by
    have h : starRingEnd ℂ ⟪w, z⟫_ℂ = ⟪z, w⟫_ℂ := inner_conj_symm z w
    rw [map_sub, map_one, h]
  rw [← hconj, Complex.norm_conj]

private lemma one_sub_mul_norm_le_norm_one_sub_inner (z w : E) :
    1 - ‖z‖ * ‖w‖ ≤ ‖1 - ⟪z, w⟫_ℂ‖ := by
  have hrev : ‖(1 : ℂ)‖ - ‖⟪z, w⟫_ℂ‖ ≤ ‖1 - ⟪z, w⟫_ℂ‖ := norm_sub_norm_le 1 ⟪z, w⟫_ℂ
  rw [norm_one] at hrev
  linarith [norm_inner_le_norm (𝕜 := ℂ) z w]

private lemma norm_one_sub_inner_pos {z w : E} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    0 < ‖1 - ⟪z, w⟫_ℂ‖ := by
  have hmul : ‖z‖ * ‖w‖ < 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
  linarith [one_sub_mul_norm_le_norm_one_sub_inner z w]

/-- Pointwise identity linking the renormalized Bergman integrand to `logCoshSq (bergmanDist z w)`
shifted by the `z`-independent boundary term `Real.log (1 - ‖w‖ ^ 2)`. -/
theorem renormalizedBergmanIntegrand_eq_logCoshSq_add {z w : E} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) =
      logCoshSq (bergmanDist z w) + Real.log (1 - ‖w‖ ^ 2) := by
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hw1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hnum : 0 < ‖1 - ⟪z, w⟫_ℂ‖ ^ 2 := sq_pos_of_pos (norm_one_sub_inner_pos hz hw)
  rw [logCoshSq_def, cosh_sq_bergmanDist hz hw, norm_one_sub_inner_comm z w, ← div_div,
    Real.log_div (div_pos hnum hz1).ne' hw1.ne']
  ring

/-- Uniform lower bound `(1 - ‖z‖) ^ 2 ≤ ‖1 - ⟪z, w⟫_ℂ‖ ^ 2` on the open unit ball. -/
theorem one_sub_norm_sq_le_norm_one_sub_inner_sq {z w : E} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (1 - ‖z‖) ^ 2 ≤ ‖1 - ⟪z, w⟫_ℂ‖ ^ 2 := by
  have h1 : 1 - ‖z‖ ≤ ‖1 - ⟪z, w⟫_ℂ‖ := by
    have hmul : ‖z‖ * ‖w‖ ≤ ‖z‖ := by nlinarith [norm_nonneg z, norm_nonneg w]
    linarith [one_sub_mul_norm_le_norm_one_sub_inner z w]
  nlinarith [sub_pos.mpr hz]

/-- Uniform upper bound `‖1 - ⟪z, w⟫_ℂ‖ ^ 2 ≤ 4` on the open unit ball. -/
theorem norm_one_sub_inner_sq_le_four {z w : E} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖1 - ⟪z, w⟫_ℂ‖ ^ 2 ≤ 4 := by
  have hle : ‖1 - ⟪z, w⟫_ℂ‖ ≤ 2 := by
    calc ‖1 - ⟪z, w⟫_ℂ‖ ≤ ‖(1 : ℂ)‖ + ‖⟪z, w⟫_ℂ‖ := norm_sub_le 1 ⟪z, w⟫_ℂ
      _ ≤ 1 + ‖z‖ * ‖w‖ := by rw [norm_one]; gcongr; exact norm_inner_le_norm z w
      _ ≤ 2 := by nlinarith [norm_nonneg z, norm_nonneg w]
  nlinarith [norm_nonneg (1 - ⟪z, w⟫_ℂ)]

/-- Compact-subset lower bound `(1 - r) ^ 2 ≤ ‖1 - ⟪z, w⟫_ℂ‖ ^ 2` when `‖z‖ < 1`, `‖w‖ ≤ r < 1`. -/
theorem one_sub_sq_le_norm_one_sub_inner_sq_of_norm_le {z w : E} {r : ℝ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ r) (hr : r < 1) :
    (1 - r) ^ 2 ≤ ‖1 - ⟪z, w⟫_ℂ‖ ^ 2 := by
  have h1 : 1 - r ≤ ‖1 - ⟪z, w⟫_ℂ‖ := by
    have hmul : ‖z‖ * ‖w‖ ≤ r := by nlinarith [norm_nonneg z, norm_nonneg w]
    linarith [one_sub_mul_norm_le_norm_one_sub_inner z w]
  nlinarith [sub_pos.mpr hr]

/-- Uniform lower bound on the renormalized Bergman integrand over `w ∈ ball (0 : E) 1`. -/
theorem log_le_renormalizedBergmanIntegrand {z w : E} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.log ((1 - ‖z‖) / 2) ≤ Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  have hz1 : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hnum := one_sub_norm_sq_le_norm_one_sub_inner_sq hz hw
  have hle : (1 - ‖z‖) / 2 ≤ ‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
    rw [div_le_div_iff₀ zero_lt_two hz2]
    have hfac : (1 - ‖z‖) * (1 - ‖z‖ ^ 2) = (1 - ‖z‖) ^ 2 * (1 + ‖z‖) := by ring
    rw [hfac]
    nlinarith [sq_nonneg (1 - ‖z‖)]
  exact Real.log_le_log (by positivity) hle

/-- Uniform upper bound on the renormalized Bergman integrand over `w ∈ ball (0 : E) 1`. -/
theorem renormalizedBergmanIntegrand_le_log {z w : E} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) ≤ Real.log (4 / (1 - ‖z‖ ^ 2)) := by
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hnum_pos : 0 < ‖1 - ⟪z, w⟫_ℂ‖ ^ 2 := sq_pos_of_pos (norm_one_sub_inner_pos hz hw)
  exact Real.log_le_log (div_pos hnum_pos hz2)
    (div_le_div_of_nonneg_right (norm_one_sub_inner_sq_le_four hz hw) hz2.le)

private lemma log_compact_le_renormalizedBergmanIntegrand {z w : E} {r : ℝ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ r) (hr : r < 1) :
    Real.log ((1 - r) ^ 2 / 2) - Real.log (1 - ‖z‖) ≤
      Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  have hz1 : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr1 : 0 < 1 - r := sub_pos.mpr hr
  have hnum := one_sub_sq_le_norm_one_sub_inner_sq_of_norm_le hz hw hr
  have hnum_nonneg : 0 ≤ ‖1 - ⟪z, w⟫_ℂ‖ ^ 2 := sq_nonneg _
  have hle : (1 - r) ^ 2 / 2 / (1 - ‖z‖) ≤ ‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
    rw [div_div, div_le_div_iff₀ (by positivity) hz2]
    have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
    rw [hfac]
    calc (1 - r) ^ 2 * ((1 - ‖z‖) * (1 + ‖z‖))
        ≤ ‖1 - ⟪z, w⟫_ℂ‖ ^ 2 * ((1 - ‖z‖) * (1 + ‖z‖)) := by gcongr
      _ ≤ ‖1 - ⟪z, w⟫_ℂ‖ ^ 2 * (2 * (1 - ‖z‖)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hnum_nonneg
  rw [← Real.log_div (by positivity) hz1.ne']
  exact Real.log_le_log (by positivity) hle

private lemma renormalizedBergmanIntegrand_ballAutomorphism_sub {a z w : E}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.log (‖1 - ⟪Complex.ballAutomorphism a z, w⟫_ℂ‖ ^ 2 /
        (1 - ‖Complex.ballAutomorphism a z‖ ^ 2)) -
      Real.log (‖1 - ⟪a, w⟫_ℂ‖ ^ 2 / (1 - ‖a‖ ^ 2)) =
    Real.log (‖1 - ⟪Complex.ballAutomorphism a w, z⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  have ha_ball : a ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr ha
  have hfz : ‖Complex.ballAutomorphism a z‖ < 1 :=
    mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism ha_ball (mem_ball_zero_iff.mpr hz))
  have hfw : ‖Complex.ballAutomorphism a w‖ < 1 :=
    mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism ha_ball (mem_ball_zero_iff.mpr hw))
  have hd1 : bergmanDist (Complex.ballAutomorphism a z) w =
      bergmanDist z (Complex.ballAutomorphism a w) := by
    have h := bergmanDist_bergmanAut (LinearIsometryEquiv.refl ℂ E) ha hz hfw
    simpa only [bergmanAut_def, LinearIsometryEquiv.coe_refl, id_eq,
      ballAutomorphism_involutive ha hw] using h
  have hd2 : bergmanDist a w = bergmanDist 0 (Complex.ballAutomorphism a w) := by
    have h := bergmanDist_bergmanAut (LinearIsometryEquiv.refl ℂ E) ha (by simp : ‖(0 : E)‖ < 1) hfw
    simpa only [bergmanAut_def, LinearIsometryEquiv.coe_refl, id_eq,
      Complex.ballAutomorphism_zero, ballAutomorphism_involutive ha hw] using h
  have h0u := renormalizedBergmanIntegrand_eq_logCoshSq_add (by simp : ‖(0 : E)‖ < 1) hfw
  simp only [inner_zero_left, sub_zero, norm_one, one_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_one, Real.log_one] at h0u
  rw [renormalizedBergmanIntegrand_eq_logCoshSq_add hfz hw,
    renormalizedBergmanIntegrand_eq_logCoshSq_add ha hw,
    norm_one_sub_inner_comm z (Complex.ballAutomorphism a w),
    renormalizedBergmanIntegrand_eq_logCoshSq_add hz hfw, hd1, hd2]
  linarith

private lemma continuousOn_renormalizedBergmanIntegrand_right {z : E}
    (hz : z ∈ ball (0 : E) 1) :
    ContinuousOn (fun w ↦ Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2))) (ball (0 : E) 1) := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  refine ContinuousOn.log ?_ fun w hw ↦
    (div_pos (sq_pos_of_pos (norm_one_sub_inner_pos hz' (mem_ball_zero_iff.mp hw))) hz2).ne'
  refine ContinuousOn.div ?_ continuousOn_const fun _ _ ↦ hz2.ne'
  have hcont : Continuous (fun w : E ↦ ‖1 - ⟪z, w⟫_ℂ‖ ^ 2) := by
    have hinner : Continuous (fun w : E ↦ ⟪z, w⟫_ℂ) := continuous_const.inner continuous_id
    exact ((continuous_const.sub hinner).norm).pow 2
  exact hcont.continuousOn

end RenormalizedBergmanBounds

section RenormalizedBergmanAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Integrability of the renormalized Bergman integrand over any null-measurable subset
`A ⊆ ball (0 : E) 1` of finite measure, with no boundary logarithmic moment assumption. -/
theorem integrableOn_renormalizedBergmanIntegrand {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_fin : μ A < ⊤) {z : E} (hz : z ∈ ball (0 : E) 1) :
    IntegrableOn (fun w ↦ Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2))) A μ := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let C : ℝ := max |Real.log ((1 - ‖z‖) / 2)| |Real.log (4 / (1 - ‖z‖ ^ 2))|
  have : Fact (μ A < ⊤) := ⟨hA_fin⟩
  refine (integrableOn_const (C := C) (μ := μ) (s := A)).mono' ?_ ?_
  · exact ((continuousOn_renormalizedBergmanIntegrand_right hz).aestronglyMeasurable
      isOpen_ball.measurableSet).mono_measure (Measure.restrict_mono hA_sub le_rfl)
  · filter_upwards [ae_restrict_mem₀ hA_meas] with w hwA
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp (hA_sub hwA)
    have hlo := log_le_renormalizedBergmanIntegrand hz' hw'
    have hhi := renormalizedBergmanIntegrand_le_log hz' hw'
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (Real.log ((1 - ‖z‖) / 2)),
        le_max_left |Real.log ((1 - ‖z‖) / 2)| |Real.log (4 / (1 - ‖z‖ ^ 2))|]
    · linarith [le_abs_self (Real.log (4 / (1 - ‖z‖ ^ 2))),
        le_max_right |Real.log ((1 - ‖z‖) / 2)| |Real.log (4 / (1 - ‖z‖ ^ 2))|]

/-- Continuity of `renormalizedBergmanPotential μ A` on `ball (0 : E) 1`. -/
theorem continuousOn_renormalizedBergmanPotential {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_fin : μ A < ⊤) :
    ContinuousOn (renormalizedBergmanPotential μ A) (ball (0 : E) 1) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro z₀
  set r : ℝ := (‖z₀.1‖ + 1) / 2
  have hz₀_lt : ‖z₀.1‖ < r := by
    have h0 : ‖z₀.1‖ < 1 := mem_ball_zero_iff.mp z₀.2
    dsimp only [r]
    linarith
  have hr_lt : r < 1 := by
    have h0 : ‖z₀.1‖ < 1 := mem_ball_zero_iff.mp z₀.2
    dsimp only [r]
    linarith
  have hr_nonneg : 0 ≤ r := by
    dsimp only [r]
    linarith [norm_nonneg z₀.1]
  have hr1 : 0 < 1 - r := sub_pos.mpr hr_lt
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  let C : ℝ := max |Real.log ((1 - r) / 2)| |Real.log (4 / (1 - r ^ 2))|
  have : Fact (μ A < ⊤) := ⟨hA_fin⟩
  have hbound_int : Integrable (fun _ : E ↦ C) (μ.restrict A) := integrableOn_const
  refine continuousAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ hbound_int ?_
  · filter_upwards with z
    exact ((continuousOn_renormalizedBergmanIntegrand_right z.2).aestronglyMeasurable
      isOpen_ball.measurableSet).mono_measure (Measure.restrict_mono hA_sub le_rfl)
  · have hnhds : ∀ᶠ z : ball (0 : E) 1 in 𝓝 z₀, ‖z.1‖ < r :=
      (continuous_norm.comp continuous_subtype_val).continuousAt.eventually
        (gt_mem_nhds hz₀_lt)
    filter_upwards [hnhds] with z hzr
    filter_upwards [ae_restrict_mem₀ hA_meas] with w hwA
    have hz' : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp (hA_sub hwA)
    have hz1 : 0 < 1 - ‖z.1‖ := sub_pos.mpr hz'
    have hz2 : 0 < 1 - ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1]
    have hlo_r : Real.log ((1 - r) / 2) ≤ Real.log ((1 - ‖z.1‖) / 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hhi_r : Real.log (4 / (1 - ‖z.1‖ ^ 2)) ≤ Real.log (4 / (1 - r ^ 2)) := by
      refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hr2 ?_)
      nlinarith [norm_nonneg z.1]
    have hlo := hlo_r.trans (log_le_renormalizedBergmanIntegrand hz' hw')
    have hhi := (renormalizedBergmanIntegrand_le_log hz' hw').trans hhi_r
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (Real.log ((1 - r) / 2)),
        le_max_left |Real.log ((1 - r) / 2)| |Real.log (4 / (1 - r ^ 2))|]
    · linarith [le_abs_self (Real.log (4 / (1 - r ^ 2))),
        le_max_right |Real.log ((1 - r) / 2)| |Real.log (4 / (1 - r ^ 2))|]
  · filter_upwards [ae_restrict_mem₀ hA_meas] with w hwA
    have hz₀' : ‖z₀.1‖ < 1 := mem_ball_zero_iff.mp z₀.2
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp (hA_sub hwA)
    have hz₀2 : 0 < 1 - ‖z₀.1‖ ^ 2 := by nlinarith [norm_nonneg z₀.1]
    have hnum_cont : ContinuousAt (fun z : ball (0 : E) 1 ↦ ‖1 - ⟪z.1, w⟫_ℂ‖ ^ 2) z₀ := by
      have hinner : Continuous (fun z : ball (0 : E) 1 ↦ ⟪z.1, w⟫_ℂ) :=
        continuous_subtype_val.inner continuous_const
      exact (((continuous_const.sub hinner).norm).pow 2).continuousAt
    have hsub_cont : ContinuousAt (fun z : ball (0 : E) 1 ↦ 1 - ‖z.1‖ ^ 2) z₀ := by
      fun_prop
    exact (hnum_cont.div hsub_cont hz₀2.ne').log
      (div_pos (sq_pos_of_pos (norm_one_sub_inner_pos hz₀' hw')) hz₀2).ne'

/-- Strict geodesic convexity of `renormalizedBergmanPotential μ A` on `BergmanUnitBall E`. -/
theorem strictlyGeodesicallyConvexOn_renormalizedBergmanPotential {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_pos : 0 < μ A) (hA_fin : μ A < ⊤) :
    IsStrictlyGeodesicallyConvexOn (Set.univ : Set (BergmanUnitBall E))
      (fun z ↦ renormalizedBergmanPotential μ A z.val) := by
  intro a b γ _ _ hab hγ t ht
  refine ⟨mem_univ _, ?_⟩
  have ha_ball : a.val ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr a.norm_lt_one
  have hb_ball : b.val ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr b.norm_lt_one
  have hgt_ball : (γ t).val ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr (γ t).norm_lt_one
  have hint_gt := integrableOn_renormalizedBergmanIntegrand hA_meas hA_sub hA_fin hgt_ball
  have hint_a := integrableOn_renormalizedBergmanIntegrand hA_meas hA_sub hA_fin ha_ball
  have hint_b := integrableOn_renormalizedBergmanIntegrand hA_meas hA_sub hA_fin hb_ball
  have hint_rhs := (hint_a.const_mul (1 - t)).add (hint_b.const_mul t)
  dsimp only
  rw [renormalizedBergmanPotential_def, renormalizedBergmanPotential_def,
    renormalizedBergmanPotential_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_a.const_mul _) (hint_b.const_mul _)]
  let diff : E → ℝ := fun w ↦
    ((1 - t) * Real.log (‖1 - ⟪a.val, w⟫_ℂ‖ ^ 2 / (1 - ‖a.val‖ ^ 2)) +
      t * Real.log (‖1 - ⟪b.val, w⟫_ℂ‖ ^ 2 / (1 - ‖b.val‖ ^ 2))) -
    Real.log (‖1 - ⟪(γ t).val, w⟫_ℂ‖ ^ 2 / (1 - ‖(γ t).val‖ ^ 2))
  have hdiff_pos_on : ∀ w ∈ A, 0 < diff w := by
    intro w hwA
    have hw_ball : w ∈ ball (0 : E) 1 := hA_sub hwA
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
    set pw : BergmanUnitBall E := BergmanUnitBall.ofBall ⟨w, hw_ball⟩
    have hsc := (isStrictlyGeodesicallyConvexOn_logCoshSq_dist_right pw
      (mem_univ a) (mem_univ b) hab hγ ht).2
    change logCoshSq (bergmanDist (γ t).val w) <
      (1 - t) * logCoshSq (bergmanDist a.val w) +
        t * logCoshSq (bergmanDist b.val w) at hsc
    dsimp only [diff]
    rw [renormalizedBergmanIntegrand_eq_logCoshSq_add a.norm_lt_one hw',
      renormalizedBergmanIntegrand_eq_logCoshSq_add b.norm_lt_one hw',
      renormalizedBergmanIntegrand_eq_logCoshSq_add (γ t).norm_lt_one hw']
    linarith
  have hdiff_nonneg_ae : 0 ≤ᵐ[μ.restrict A] diff := by
    filter_upwards [ae_restrict_mem₀ hA_meas] with w hwA
    exact (hdiff_pos_on w hwA).le
  have hsupp_pos : 0 < (μ.restrict A) (Function.support diff) := by
    have hsub_supp : A ⊆ Function.support diff := fun w hwA ↦ (hdiff_pos_on w hwA).ne'
    calc (0 : ℝ≥0∞) < μ A := hA_pos
      _ = (μ.restrict A) A := (Measure.restrict_apply_self μ A).symm
      _ ≤ (μ.restrict A) (Function.support diff) := measure_mono hsub_supp
  have hint_diff_pos : 0 < ∫ w in A, diff w ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hdiff_nonneg_ae (hint_rhs.sub hint_gt)).mpr hsupp_pos
  have hint_sub : ∫ w in A, diff w ∂μ =
      (∫ w in A, ((1 - t) * Real.log (‖1 - ⟪a.val, w⟫_ℂ‖ ^ 2 / (1 - ‖a.val‖ ^ 2)) +
        t * Real.log (‖1 - ⟪b.val, w⟫_ℂ‖ ^ 2 / (1 - ‖b.val‖ ^ 2))) ∂μ) -
      ∫ w in A, Real.log (‖1 - ⟪(γ t).val, w⟫_ℂ‖ ^ 2 / (1 - ‖(γ t).val‖ ^ 2)) ∂μ :=
    integral_sub hint_rhs hint_gt
  linarith

/-- Boundary coercivity: `renormalizedBergmanPotential μ A z → +∞` as `‖z‖ → 1⁻`. -/
theorem tendsto_renormalizedBergmanPotential_atTop_of_norm_tendsto_one
    {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_pos : 0 < μ A) (hA_fin : μ A < ⊤) :
    Tendsto (renormalizedBergmanPotential μ A) (𝓝[<] (1 : ℝ) |>.comap norm) atTop := by
  obtain ⟨r₀, _, hr₀_lt, hc_pos⟩ := exists_closedBall_measure_split hA_sub hA_pos hA_fin
  set A₀ := A ∩ closedBall (0 : E) r₀
  set A₁ := A \ closedBall (0 : E) r₀
  have hS_meas : MeasurableSet (closedBall (0 : E) r₀) := measurableSet_closedBall
  have hA₀_meas : NullMeasurableSet A₀ μ := hA_meas.inter hS_meas.nullMeasurableSet
  have hA₁_meas : NullMeasurableSet A₁ μ := hA_meas.diff hS_meas.nullMeasurableSet
  have hA₀_fin : μ A₀ < ⊤ := (measure_mono inter_subset_left).trans_lt hA_fin
  have hA₁_fin : μ A₁ < ⊤ := (measure_mono sdiff_subset).trans_lt hA_fin
  have : Fact (μ A₀ < ⊤) := ⟨hA₀_fin⟩
  have : Fact (μ A₁ < ⊤) := ⟨hA₁_fin⟩
  let c : ℝ := μ.real A₀ - μ.real A₁
  let C : ℝ := μ.real A₀ * Real.log ((1 - r₀) ^ 2 / 2) - μ.real A₁ * Real.log 2
  refine tendsto_atTop_mono' _ ?_ (tendsto_neg_log_one_sub_norm_atTop (E := E) (C := C) hc_pos)
  filter_upwards [preimage_mem_comap (self_mem_nhdsWithin (s := Iio (1 : ℝ)))] with z hz_lt
  have hz_ball : z ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr hz_lt
  have hf_int := integrableOn_renormalizedBergmanIntegrand hA_meas hA_sub hA_fin hz_ball
  have hsplit := integral_split_closedBall hf_int r₀
  have hbound0 :
      μ.real A₀ * (Real.log ((1 - r₀) ^ 2 / 2) - Real.log (1 - ‖z‖)) ≤
        ∫ w in A₀, Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) ∂μ := by
    have hconst : IntegrableOn (fun _ : E ↦ Real.log ((1 - r₀) ^ 2 / 2) - Real.log (1 - ‖z‖))
        A₀ μ := integrableOn_const
    have hle : ∀ᵐ w ∂μ.restrict A₀,
        Real.log ((1 - r₀) ^ 2 / 2) - Real.log (1 - ‖z‖) ≤
          Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
      filter_upwards [ae_restrict_mem₀ hA₀_meas] with w hwA₀
      have hw_r₀ : ‖w‖ ≤ r₀ := by simpa [A₀, mem_closedBall, dist_zero_right] using hwA₀.2
      exact log_compact_le_renormalizedBergmanIntegrand hz_lt hw_r₀ hr₀_lt
    calc μ.real A₀ * (Real.log ((1 - r₀) ^ 2 / 2) - Real.log (1 - ‖z‖))
        = ∫ _ in A₀, (Real.log ((1 - r₀) ^ 2 / 2) - Real.log (1 - ‖z‖)) ∂μ := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ w in A₀, Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) ∂μ :=
          setIntegral_mono_ae_restrict hconst (hf_int.mono_set inter_subset_left) hle
  have hbound1 :
      μ.real A₁ * (Real.log (1 - ‖z‖) - Real.log 2) ≤
        ∫ w in A₁, Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) ∂μ := by
    have hconst : IntegrableOn (fun _ : E ↦ Real.log (1 - ‖z‖) - Real.log 2) A₁ μ :=
      integrableOn_const
    have hle : ∀ᵐ w ∂μ.restrict A₁,
        Real.log (1 - ‖z‖) - Real.log 2 ≤ Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
      filter_upwards [ae_restrict_mem₀ hA₁_meas] with w hwA₁
      have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp (hA_sub hwA₁.1)
      have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
      rw [← Real.log_div h1z.ne' two_ne_zero]
      exact log_le_renormalizedBergmanIntegrand hz_lt hw'
    calc μ.real A₁ * (Real.log (1 - ‖z‖) - Real.log 2)
        = ∫ _ in A₁, (Real.log (1 - ‖z‖) - Real.log 2) ∂μ := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ w in A₁, Real.log (‖1 - ⟪z, w⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) ∂μ :=
          setIntegral_mono_ae_restrict hconst (hf_int.mono_set sdiff_subset) hle
  rw [renormalizedBergmanPotential_def, hsplit]
  dsimp only [c, C]
  linarith

/-- Existence and uniqueness of the global minimizer of `renormalizedBergmanPotential μ A` on
`ball (0 : E) 1` in finite dimension, with no boundary logarithmic moment assumption. -/
theorem existsUnique_isMinOn_renormalizedBergmanPotential [FiniteDimensional ℝ E]
    {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_pos : 0 < μ A) (hA_fin : μ A < ⊤) :
    ∃! z ∈ ball (0 : E) 1, IsMinOn (renormalizedBergmanPotential μ A) (ball (0 : E) 1) z := by
  have htend := tendsto_renormalizedBergmanPotential_atTop_of_norm_tendsto_one
    hA_meas hA_sub hA_pos hA_fin
  have hev_nhds := Filter.tendsto_atTop.mp htend 1
  rw [Filter.eventually_comap] at hev_nhds
  obtain ⟨r₀, hr₀_lt, hr₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev_nhds
  have hr₀_lt' : r₀ < 1 := hr₀_lt
  set r := max 0 ((r₀ + 1) / 2)
  have hr_nonneg : 0 ≤ r := le_max_left _ _
  have hr_lt : r < 1 := max_lt zero_lt_one (by linarith)
  have hcomp : IsCompact (closedBall (0 : E) r) := isCompact_closedBall 0 r
  have hsub_ball : closedBall (0 : E) r ⊆ ball (0 : E) 1 := closedBall_subset_ball hr_lt
  have hne : (closedBall (0 : E) r).Nonempty := ⟨0, mem_closedBall_self hr_nonneg⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hcomp.exists_isMinOn hne
    ((continuousOn_renormalizedBergmanPotential hA_meas hA_sub hA_fin).mono hsub_ball)
  have h0_le : renormalizedBergmanPotential μ A z₀ ≤ 0 := by
    simpa [renormalizedBergmanPotential_zero] using hz₀_min (mem_closedBall_self hr_nonneg)
  have hmin_ball : IsMinOn (renormalizedBergmanPotential μ A) (ball (0 : E) 1) z₀ := by
    intro w hw_ball
    by_cases hw_r : w ∈ closedBall (0 : E) r
    · exact hz₀_min hw_r
    · rw [mem_closedBall, dist_zero_right, not_le] at hw_r
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
      have hw_ioo : ‖w‖ ∈ Ioo r₀ 1 :=
        ⟨lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hw_r, hw_lt⟩
      have hge : 1 ≤ renormalizedBergmanPotential μ A w := by
        convert hr₀_sub hw_ioo w rfl
      exact h0_le.trans (by linarith)
  refine ⟨z₀, ⟨hsub_ball hz₀_mem, hmin_ball⟩, ?_⟩
  rintro z₁ ⟨hz₁_ball, hz₁_min⟩
  by_contra hne_z
  set u₀ : BergmanUnitBall E := ⟨z₀, mem_ball_zero_iff.mp (hsub_ball hz₀_mem)⟩
  set u₁ : BergmanUnitBall E := ⟨z₁, mem_ball_zero_iff.mp hz₁_ball⟩
  have hu_ne : u₁ ≠ u₀ := fun h ↦ hne_z (congrArg BergmanUnitBall.val h)
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment u₁ u₀
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsc := (strictlyGeodesicallyConvexOn_renormalizedBergmanPotential
    hA_meas hA_sub hA_pos hA_fin (mem_univ u₁) (mem_univ u₀) hu_ne hγ hmid).2
  have hm_le : renormalizedBergmanPotential μ A z₀ ≤
      renormalizedBergmanPotential μ A (γ (1 / 2)).val :=
    hmin_ball (mem_ball_zero_iff.mpr (γ (1 / 2)).norm_lt_one)
  have hz₁_le : renormalizedBergmanPotential μ A z₁ ≤ renormalizedBergmanPotential μ A z₀ :=
    hz₁_min (hsub_ball hz₀_mem)
  change renormalizedBergmanPotential μ A (γ (1 / 2)).val <
    (1 - 1 / 2) * renormalizedBergmanPotential μ A z₁ +
      1 / 2 * renormalizedBergmanPotential μ A z₀ at hsc
  linarith

/-- Holomorphic ball-automorphism difference identity for `renormalizedBergmanPotential μ K`. -/
theorem renormalizedBergmanPotential_ballAutomorphism_sub {μ : Measure E} {K : Set E}
    (hK_meas : NullMeasurableSet K μ) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_fin : μ K < ⊤) {a z : E} (ha : a ∈ ball (0 : E) 1) (hz : z ∈ ball (0 : E) 1) :
    renormalizedBergmanPotential μ K (Complex.ballAutomorphism a z) -
      renormalizedBergmanPotential μ K a =
      ∫ w in K, Real.log (‖1 - ⟪Complex.ballAutomorphism a w, z⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) ∂μ := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have haz_ball : Complex.ballAutomorphism a z ∈ ball (0 : E) 1 :=
    Complex.mapsTo_ballAutomorphism ha hz
  have hint_az := integrableOn_renormalizedBergmanIntegrand hK_meas hK_sub hK_fin haz_ball
  have hint_a := integrableOn_renormalizedBergmanIntegrand hK_meas hK_sub hK_fin ha
  rw [renormalizedBergmanPotential_def, renormalizedBergmanPotential_def,
    ← integral_sub hint_az hint_a]
  refine setIntegral_congr_ae₀ hK_meas ?_
  filter_upwards with w hwK
  exact renormalizedBergmanIntegrand_ballAutomorphism_sub ha' hz'
    (mem_ball_zero_iff.mp (hK_sub hwK))

end RenormalizedBergmanAnalysis

end Papers.arxiv_2410_02257
