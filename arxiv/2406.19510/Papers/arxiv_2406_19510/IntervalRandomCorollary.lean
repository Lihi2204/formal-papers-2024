module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2406_19510.IntervalRandom

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Formalization Notes Counterexamples and Corollary `\label{cor:randomlaponinterval}`

Formalization of verified counterexamples for the boundary and undersmoothing conditions of
Theorem `\label{thm:randomlaponinterval}`, the algebraic comparison between
`randomGraphLaplacianEps` and `intervalApproxRandomLap` (L736–755), and Corollary
`\label{cor:randomlaponinterval}` (L760–770) from Section 4.5 of Akwei et al.,
*Convergence, optimization and stability of singular eigenmaps* (`arXiv:2406.19510v2`), isolated in
`namespace Papers.arxiv_2406_19510` and proved under standard Lean axioms.

## Main declarations

- **Verified source discrepancy counterexamples**:
  `intervalApproxRandomLap_leftEndpoint_counterexample`,
  `not_tendstoInDistribution_intervalApproxRandomLap_without_undersmoothing`.
- **Algebraic comparison between `randomGraphLaplacianEps` and `intervalApproxRandomLap`**:
  `ae_randomGraphLaplacianEps_sub_intervalApproxRandomLap_eq`,
  `ae_abs_randomGraphLaplacianEps_sub_intervalApproxRandomLap_le`,
  `integral_abs_inv_sq_mul_randomGraphLaplacianEps_sub_intervalApproxRandomLap_le`.
- **Corollary `\label{cor:randomlaponinterval}`**:
  `tendstoInDistribution_randomGraphLaplacianEps_sub_averaging`,
  `tendstoInDistribution_randomGraphLaplacianEps_sub_secondDeriv`,
  `exists_L1_rate_randomGraphLaplacianEps`.

## Formalization Notes

- **Boundary points `x = ±1` in `\label{thm:randomlaponinterval}` (L688–705)**:
  `intervalApproxRandomLap` divides by `ε n` whereas the truncated ball `B(-1, ε) ∩ [-1, 1]` has
  measure `ε` instead of `2 ε`, so `E[ε⁻² L_{ε,n} f(-1)] = (1 / 2) ε⁻² L_ε f(-1) → (1 / 12) f''(-1)`
  rather than `(1 / 6) f''(-1)`. For `f(y) = (1 - y²)²` (which satisfies `f'(-1) = f'(1) = 0` and
  has smooth `f''`), the `L¹` error at `x = -1` stays at least `2 / 3` for all `0 < ε ≤ 2` and
  `n ≥ 1` (`intervalApproxRandomLap_leftEndpoint_counterexample`).
- **Missing undersmoothing condition in `\label{thm:randomlaponinterval}` Part 2 (L694–697)**:
  replacing `ε(n)⁻² L_{ε(n)} f(x)` by `(1 / 6) f''(x)` inside the `√(n ε(n)³)` scaling requires
  `n ε(n)^(3 + 2α) → 0`. For `f(y) = (1 - y²)²` at `x = 0` with `ε(n) = (n + 1)^(-1/8)`, we have
  `ε(n) → 0⁺` and `n ε(n)³ → ∞`, yet `√(n ε(n)³)(ε(n)⁻² L_{ε(n)} f(0) - (1 / 6) f''(0)) → +∞` and
  convergence in distribution to `(1 / √3) |f'(0)| Z = 0` fails
  (`not_tendstoInDistribution_intervalApproxRandomLap_without_undersmoothing`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Verified Source Discrepancy Counterexamples for `\label{thm:randomlaponinterval}` -/

section RandomLaplacianErrata

/-- **Verified counterexample at the boundary endpoint `x = -1`**: for the smooth function
`f(y) = (1 - y²)²` (satisfying `f'(-1) = f'(1) = 0`), any sequence `X` of i.i.d. uniform samples
on `[-1, 1]`, any `n ≥ 1`, and any `0 < ε ≤ 2`, the expected rescaled operator
`E[ε⁻² L_{ε,n} f(-1)]` equals `(1 / 2) ε⁻² L_ε f(-1) = 2 / 3 - (1 / 2) ε + (1 / 10) ε²`, which
converges to `(1 / 12) f''(-1) = 2 / 3 ≠ 4 / 3 = (1 / 6) f''(-1)` as `ε → 0⁺`, and the `L¹` error
from `(1 / 6) f''(-1)` is bounded below by `2 / 3`. -/
theorem intervalApproxRandomLap_leftEndpoint_counterexample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) :
    let f : ℝ → ℝ := fun y ↦ (1 - y ^ 2) ^ 2
    let f' : ℝ → ℝ := fun y ↦ 4 * y ^ 3 - 4 * y
    let f'' : ℝ → ℝ := fun y ↦ 12 * y ^ 2 - 4
    (∀ t : ℝ, HasDerivAt f (f' t) t) ∧
    (∀ t : ℝ, HasDerivAt f' (f'' t) t) ∧
    f' (-1) = 0 ∧ f' 1 = 0 ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
      (∫ ω, (ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω ∂P =
        (1 / 2 : ℝ) * ((ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f (-1))) ∧
      (∫ ω, (ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω ∂P =
        2 / 3 - (1 / 2 : ℝ) * ε + (1 / 10 : ℝ) * ε ^ 2) ∧
      (2 / 3 : ℝ) ≤ ∫ ω, |(ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω -
        (1 / 6 : ℝ) * f'' (-1)| ∂P) ∧
    (∀ n : ℕ, 1 ≤ n →
      Tendsto (fun ε : ℝ ↦
        ∫ ω, (ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω ∂P)
        (𝓝[>] 0) (𝓝 ((1 / 12 : ℝ) * f'' (-1)))) ∧
    (1 / 12 : ℝ) * f'' (-1) ≠ (1 / 6 : ℝ) * f'' (-1) := by
  intro f f' f''
  have hf_cont : Continuous f := by fun_prop
  have hexact : ∀ (n : ℕ), 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
      (∫ ω, (ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω ∂P =
        (1 / 2 : ℝ) * ((ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f (-1))) ∧
      (∫ ω, (ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω ∂P =
        2 / 3 - (1 / 2 : ℝ) * ε + (1 / 10 : ℝ) * ε ^ 2) ∧
      (2 / 3 : ℝ) ≤ ∫ ω, |(ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω -
        (1 / 6 : ℝ) * f'' (-1)| ∂P := by
    intro n hn ε hε hε2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hball : intervalTruncBall (-1) ε = Ico (-1) (-1 + ε) := by
      rw [intervalTruncBall_eq_Ioo_inter_Icc]; ext y
      simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_Ico]
      exact ⟨fun ⟨⟨_, hy2⟩, hy3, _⟩ ↦ ⟨hy3, hy2⟩,
        fun ⟨hy1, hy2⟩ ↦ ⟨⟨by linarith, hy2⟩, hy1, by linarith⟩⟩
    have hinter : Metric.ball (-1 : ℝ) ε ∩ Icc (-1) 1 = Ico (-1) (-1 + ε) := by
      rw [← intervalTruncBall_def, hball]
    have hterm : ∀ j : Fin n,
        ∫ ω, (Metric.ball (-1 : ℝ) ε).indicator (fun y ↦ f y - f (-1)) (X j ω) ∂P =
          (2 : ℝ)⁻¹ * ∫ y in (-1 : ℝ)..(-1 + ε), (f y - f (-1)) := fun j ↦ by
      have haesm : AEStronglyMeasurable
          ((Metric.ball (-1 : ℝ) ε).indicator (fun y ↦ f y - f (-1))) uniformIccMeasure := by
        rw [uniformIccMeasure_def]
        exact (((hf_cont.continuousOn.sub continuousOn_const).aestronglyMeasurable
          measurableSet_Icc).indicator Metric.isOpen_ball.measurableSet).smul_measure _
      change ∫ ω, ((Metric.ball (-1 : ℝ) ε).indicator (fun y ↦ f y - f (-1)) ∘ X j) ω ∂P = _
      rw [(hX_law j).integral_comp haesm, integral_uniformIccMeasure,
        setIntegral_indicator Metric.isOpen_ball.measurableSet, Set.inter_comm, hinter,
        integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith)]
    have hint_j : ∀ j : Fin n,
        Integrable (fun ω ↦ (Metric.ball (-1 : ℝ) ε).indicator (fun y ↦ f y - f (-1)) (X j ω)) P :=
      fun j ↦ integrable_comp_uniform_of_continuousOn_indicator (hX_law j)
        Metric.isOpen_ball.measurableSet (hf_cont.continuousOn.sub continuousOn_const)
    have hL_exp : ∫ ω, (ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω ∂P =
        (2 * ε ^ 3)⁻¹ * ∫ y in (-1 : ℝ)..(-1 + ε), (f y - f (-1)) := by
      simp_rw [intervalApproxRandomLap_apply]
      rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_j j,
        Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hε.ne', hn_pos.ne']
    have hav : intervalAveragingLaplacian ε f (-1) =
        ε⁻¹ * ∫ y in (-1 : ℝ)..(-1 + ε), (f y - f (-1)) := by
      rw [intervalAveragingLaplacian_apply, hball, Measure.real, Real.volume_Ico,
        show -1 + ε - -1 = ε by ring, ENNReal.toReal_ofReal hε.le,
        integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith)]
    have hderiv : ∀ y : ℝ,
        HasDerivAt (fun t : ℝ ↦ t - (2 / 3 : ℝ) * t ^ 3 + (1 / 5 : ℝ) * t ^ 5)
          (f y - f (-1)) y := fun y ↦
      (((hasDerivAt_id y).fun_sub ((hasDerivAt_pow 3 y).const_mul (2 / 3 : ℝ))).fun_add
        ((hasDerivAt_pow 5 y).const_mul (1 / 5 : ℝ))).congr_deriv
        (by simp only [f]; norm_num; ring)
    have hint_val : ∫ y in (-1 : ℝ)..(-1 + ε), (f y - f (-1)) =
        (4 / 3 : ℝ) * ε ^ 3 - ε ^ 4 + (1 / 5 : ℝ) * ε ^ 5 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
        ((by fun_prop : Continuous fun y : ℝ ↦ f y - f (-1)).intervalIntegrable _ _)]
      ring
    have hpoly : ∫ ω, (ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω ∂P =
        2 / 3 - (1 / 2 : ℝ) * ε + (1 / 10 : ℝ) * ε ^ 2 := by
      rw [hL_exp, hint_val]; field_simp [hε.ne']; ring
    have hhalf : ∫ ω, (ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω ∂P =
        (1 / 2 : ℝ) * ((ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f (-1)) := by
      rw [hL_exp, hav]; field_simp [hε.ne']
    have hL1 : (2 / 3 : ℝ) ≤
        ∫ ω, |(ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω -
          (1 / 6 : ℝ) * f'' (-1)| ∂P := by
      have hint_L : Integrable (fun ω ↦
          (ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω) P :=
        ((integrable_finsetSum _ fun j _ ↦ hint_j j).const_mul _).const_mul _
      have habs : |∫ ω, ((ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω -
          (1 / 6 : ℝ) * f'' (-1)) ∂P| ≤
          ∫ ω, |(ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f (-1) ω -
            (1 / 6 : ℝ) * f'' (-1)| ∂P := abs_integral_le_integral_abs
      rw [integral_sub hint_L (integrable_const _), integral_const, probReal_univ, one_smul,
        hpoly] at habs
      have hf''_val : (1 / 6 : ℝ) * f'' (-1) = 4 / 3 := by norm_num [f'']
      rw [hf''_val] at habs
      have hneg : 2 / 3 - (1 / 2 : ℝ) * ε + (1 / 10 : ℝ) * ε ^ 2 - 4 / 3 ≤ -(2 / 3 : ℝ) := by
        nlinarith
      linarith [neg_le_abs (2 / 3 - (1 / 2 : ℝ) * ε + (1 / 10 : ℝ) * ε ^ 2 - 4 / 3)]
    exact ⟨hhalf, hpoly, hL1⟩
  refine ⟨fun t ↦ (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).pow 2).congr_deriv
      (by simp only [f']; norm_num; ring),
    fun t ↦ (((hasDerivAt_pow 3 t).const_mul (4 : ℝ)).fun_sub
      ((hasDerivAt_id t).const_mul (4 : ℝ))).congr_deriv (by simp only [f'']; norm_num; ring),
    by norm_num [f'], by norm_num [f'], hexact, fun n hn ↦ ?_, by norm_num [f'']⟩
  have hlim_poly : Tendsto (fun ε : ℝ ↦ 2 / 3 - (1 / 2 : ℝ) * ε + (1 / 10 : ℝ) * ε ^ 2)
      (𝓝[>] 0) (𝓝 ((1 / 12 : ℝ) * f'' (-1))) := by
    have hval : (1 / 12 : ℝ) * f'' (-1) = 2 / 3 := by norm_num [f'']
    rw [hval]
    simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
      2 / 3 - (1 / 2 : ℝ) * ε + (1 / 10 : ℝ) * ε ^ 2).continuousAt (x := 0)).tendsto
      |>.mono_left nhdsWithin_le_nhds
  refine hlim_poly.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2))] with ε hε hε2
  exact ((hexact n hn ε hε hε2.le).2.1).symm

/-- **Verified counterexample to Part 2 of `\label{thm:randomlaponinterval}` without
undersmoothing**: for `f(y) = (1 - y²)²` at `x = 0` (`f'(0) = 0`, `f''(0) = -4`) and bandwidth
`ε(n) = (n + 1)^(-1/8)`, we have `0 < ε(n)`, `ε(n) → 0`, and `n ε(n)³ → ∞`, yet the deterministic
bias `√(n ε(n)³) (ε(n)⁻² L_{ε(n)} f(0) - (1 / 6) f''(0)) = (1 / 5) √(n ε(n)^7) → +∞`, so
`√(n ε(n)³) (ε(n)⁻² L_{ε(n),n} f(0) - (1 / 6) f''(0))` does not converge in distribution to
`(1 / √3) |f'(0)| Z = 0`. -/
theorem not_tendstoInDistribution_intervalApproxRandomLap_without_undersmoothing {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) :
    let f : ℝ → ℝ := fun y ↦ (1 - y ^ 2) ^ 2
    let f' : ℝ → ℝ := fun y ↦ 4 * y ^ 3 - 4 * y
    let f'' : ℝ → ℝ := fun y ↦ 12 * y ^ 2 - 4
    let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 8 : ℝ))
    (∀ n : ℕ, 0 < ε n) ∧
    Tendsto ε atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 3) atTop atTop ∧
    (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 →
      (ε₀ ^ 2)⁻¹ * intervalAveragingLaplacian ε₀ f 0 - (1 / 6 : ℝ) * f'' 0 =
        (1 / 5 : ℝ) * ε₀ ^ 2) ∧
    Tendsto (fun n : ℕ ↦ √((n : ℝ) * ε n ^ 3) *
      ((ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f 0 - (1 / 6 : ℝ) * f'' 0))
      atTop atTop ∧
    ¬ TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f 0 ω -
          (1 / 6 : ℝ) * f'' 0))
      atTop (fun ω' ↦ (1 / √3) * |f' 0| * Z ω') (fun _ ↦ P) P' := by
  intro f f' f'' ε
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have hε_zero : Tendsto ε atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hε_le1 : ∀ n : ℕ, ε n ≤ 1 := fun n ↦ by
    dsimp only [ε]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by norm_num)
  have hn_pow_atTop : ∀ (k : ℕ), (k : ℝ) < 8 →
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ k) atTop atTop := fun k hk ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 - (k : ℝ) / 8)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_rpow_atTop (by linarith : 0 < 1 - (k : ℝ) / 8)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpow : ((n : ℝ) + 1) * ε n ^ k = ((n : ℝ) + 1) ^ (1 - (k : ℝ) / 8) := by
      dsimp only [ε]
      rw [← Real.rpow_natCast (((n : ℝ) + 1) ^ _) k, ← Real.rpow_mul hpos.le,
        ← Real.rpow_one_add' hpos.le (by linarith : (1 : ℝ) + -(1 / 8 : ℝ) * k ≠ 0)]
      congr 1; ring
    have hhalf : (1 / 2 : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) := by linarith
    calc (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 - (k : ℝ) / 8)
        = (1 / 2 : ℝ) * ((n : ℝ) + 1) * ε n ^ k := by rw [← hpow]; ring
      _ ≤ (n : ℝ) * ε n ^ k := mul_le_mul_of_nonneg_right hhalf (pow_nonneg (hε_pos n).le k)
  have hnε3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 3) atTop atTop := hn_pow_atTop 3 (by norm_num)
  have hnε7 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 7) atTop atTop := hn_pow_atTop 7 (by norm_num)
  have hbias_eq : ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 →
      (ε₀ ^ 2)⁻¹ * intervalAveragingLaplacian ε₀ f 0 - (1 / 6 : ℝ) * f'' 0 =
        (1 / 5 : ℝ) * ε₀ ^ 2 := fun ε₀ hε₀ hε₀1 ↦ by
    have h0 : (0 : ℝ) ∈ Icc (-1 + ε₀) (1 - ε₀) := ⟨by linarith, by linarith⟩
    have hderiv : ∀ y : ℝ,
        HasDerivAt (fun t : ℝ ↦ -(2 / 3 : ℝ) * t ^ 3 + (1 / 5 : ℝ) * t ^ 5) (f y - f 0) y :=
      fun y ↦ (((hasDerivAt_pow 3 y).const_mul (-(2 / 3 : ℝ))).fun_add
        ((hasDerivAt_pow 5 y).const_mul (1 / 5 : ℝ))).congr_deriv
        (by simp only [f]; norm_num; ring)
    rw [intervalAveragingLaplacian_apply, intervalTruncBall_eq_ball_of_mem_Icc h0,
      Real.ball_eq_Ioo, Measure.real, Real.volume_Ioo, show 0 + ε₀ - (0 - ε₀) = 2 * ε₀ by ring,
      ENNReal.toReal_ofReal (by linarith), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
        ((by fun_prop : Continuous fun y : ℝ ↦ f y - f 0).intervalIntegrable _ _)]
    simp only [f'']; field_simp [hε₀.ne']; ring
  have hbias_top : Tendsto (fun n : ℕ ↦ √((n : ℝ) * ε n ^ 3) *
      ((ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f 0 - (1 / 6 : ℝ) * f'' 0))
      atTop atTop := by
    have hsqrt7 : Tendsto (fun n : ℕ ↦ (1 / 5 : ℝ) * √((n : ℝ) * ε n ^ 7)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_sqrt_atTop.comp hnε7)
    refine hsqrt7.congr fun n ↦ ?_
    rw [hbias_eq (ε n) (hε_pos n) (hε_le1 n)]
    have hsq : √((n : ℝ) * ε n ^ 3) * ε n ^ 2 = √((n : ℝ) * ε n ^ 7) := by
      rw [← Real.sqrt_sq (sq_nonneg (ε n)),
        ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hε_pos n).le 3))]
      congr 1; ring
    linarith [hsq]
  refine ⟨hε_pos, hε_zero, hnε3, hbias_eq, hbias_top, fun hconv ↦ ?_⟩
  let A : ℕ → Ω → ℝ := fun n ω ↦ √((n : ℝ) * ε n ^ 3) *
    ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f 0 ω -
      (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f 0)
  let b : ℕ → ℝ := fun n ↦ √((n : ℝ) * ε n ^ 3) *
    ((ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f 0 - (1 / 6 : ℝ) * f'' 0)
  let B : ℕ → Ω → ℝ := fun n ω ↦ √((n : ℝ) * ε n ^ 3) *
    ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f 0 ω -
      (1 / 6 : ℝ) * f'' 0)
  have hA2_zero : Tendsto (fun n : ℕ ↦ ∫ ω, A n ω ^ 2 ∂P) atTop (𝓝 0) := by
    have hv_lim : Tendsto (fun n : ℕ ↦ (ε n)⁻¹ *
        Var[fun ω ↦ (ε n)⁻¹ * (Metric.ball 0 (ε n)).indicator (fun y ↦ f y - f 0) (X 0 ω); P])
        atTop (𝓝 0) := by
      have hf1 : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t := fun t _ ↦
        (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).pow 2).congr_deriv
          (by simp only [f']; norm_num; ring)
      have hf2 : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f' (f'' t) t := fun t _ ↦
        (((hasDerivAt_pow 3 t).const_mul (4 : ℝ)).fun_sub
          ((hasDerivAt_id t).const_mul (4 : ℝ))).congr_deriv (by simp only [f'']; norm_num; ring)
      simpa [f', Function.comp_def] using (tendsto_inv_mul_variance_intervalApproxSummand
        (by fun_prop : Continuous f).continuousOn hf1 (by fun_prop : Continuous f').continuousOn
        hf2 (by fun_prop : Continuous f'').continuousOn (hX_law 0)
        (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_zero
          (Eventually.of_forall hε_pos))
    refine hv_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hεn : 0 < ε n := hε_pos n
    have h0_in : (0 : ℝ) ∈ Icc (-1 + ε n) (1 - ε n) :=
      ⟨by linarith [hε_le1 n], by linarith [hε_le1 n]⟩
    have hrew : (fun ω ↦ A n ω ^ 2) = fun ω ↦ ((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f 0 ω -
          (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f 0) ^ 2 := funext fun ω ↦ by
      dsimp only [A]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le (pow_nonneg hεn.le 3))]
    rw [hrew, integral_const_mul,
      integral_sq_inv_sq_mul_intervalApproxRandomLap_sub_eq hn hεn h0_in
        (by fun_prop : Continuous f).continuousOn hindep hX_law]
    field_simp [hn_pos.ne', hεn.ne']
  let φ : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun t ↦ (1 + t ^ 2)⁻¹,
        (continuous_const.add (continuous_pow 2)).inv₀ fun t ↦
          ne_of_gt (by change (0 : ℝ) < 1 + t ^ 2; positivity)⟩
      1 fun t y ↦ by
        change |(1 + t ^ 2)⁻¹ - (1 + y ^ 2)⁻¹| ≤ 1
        have ht0 : 0 ≤ (1 + t ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
        have hy0 : 0 ≤ (1 + y ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
        have ht1 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])
        have hy1 : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg y])
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hφ_lim : Tendsto (fun n : ℕ ↦ ∫ ω, φ (B n ω) ∂P) atTop (𝓝 (1 : ℝ)) := by
    have hpm := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv.tendsto) φ
    have hlim_val : ∫ x, φ x ∂(P'.map (fun ω' ↦ (1 / √3) * |f' 0| * Z ω')) = 1 := by
      have hzero : (fun ω' ↦ (1 / √3) * |f' 0| * Z ω') = fun _ ↦ (0 : ℝ) := by
        ext ω'; simp [f']
      rw [hzero, Measure.map_const, measure_univ, one_smul, integral_dirac]
      change (1 + (0 : ℝ) ^ 2)⁻¹ = 1; norm_num
    change Tendsto (fun n : ℕ ↦ ∫ x, φ x ∂(P.map (B n))) atTop
      (𝓝 (∫ x, φ x ∂(P'.map (fun ω' ↦ (1 / √3) * |f' 0| * Z ω')))) at hpm
    rw [hlim_val] at hpm
    refine hpm.congr fun n ↦ ?_
    exact integral_map (hconv.forall_aemeasurable n) φ.continuous.aestronglyMeasurable
  have hφ_le : ∀ᶠ n : ℕ in atTop, ∫ ω, φ (B n ω) ∂P ≤ 1 / 5 + ∫ ω, A n ω ^ 2 ∂P := by
    filter_upwards [hbias_top.eventually (eventually_ge_atTop (3 : ℝ)), eventually_ge_atTop 1]
      with n hb3 hn
    have hφ_int : Integrable (fun ω ↦ φ (B n ω)) P :=
      Integrable.of_bound (φ.continuous.measurable.comp_aemeasurable
        (hconv.forall_aemeasurable n)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          change ‖(1 + B n ω ^ 2)⁻¹‖ ≤ 1
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
          exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (B n ω)]))
    have hA2_int : Integrable (fun ω ↦ A n ω ^ 2) P := by
      have hsum : MemLp (fun ω ↦ ∑ j : Fin n,
          (Metric.ball 0 (ε n)).indicator (fun z ↦ f z - f 0) (X j ω)) 2 P :=
        memLp_finsetSum _ fun j _ ↦ (hX_law j).memLp_comp
          (MemLp.indicator (Metric.isOpen_ball (x := 0) (ε := ε n)).measurableSet.nullMeasurableSet
            (memLp_two_of_continuousOn_uniform
              ((by fun_prop : Continuous f).continuousOn.sub continuousOn_const)))
      have hA_mem : MemLp (A n) 2 P :=
        (((hsum.const_mul _).const_mul _).sub (memLp_const _)).const_mul _
      exact hA_mem.integrable_sq
    calc ∫ ω, φ (B n ω) ∂P
        ≤ ∫ ω, (1 / 5 + A n ω ^ 2) ∂P := by
          refine integral_mono hφ_int ((integrable_const _).add hA2_int) fun ω ↦ ?_
          change (1 + B n ω ^ 2)⁻¹ ≤ 1 / 5 + A n ω ^ 2
          have hB_eq : B n ω = A n ω + b n := by dsimp only [A, b, B]; ring
          rw [hB_eq]
          by_cases ha : |A n ω| < 1
          · change 3 ≤ b n at hb3
            have hge2 : 2 ≤ A n ω + b n := by linarith [(abs_lt.mp ha).1]
            have hinv : (1 + (A n ω + b n) ^ 2)⁻¹ ≤ 1 / 5 := by
              rw [show (1 / 5 : ℝ) = (5 : ℝ)⁻¹ by norm_num]
              exact inv_anti₀ (by norm_num) (by nlinarith)
            linarith [sq_nonneg (A n ω)]
          · have ha1 : 1 ≤ |A n ω| := not_lt.mp ha
            have hsq1 : 1 ≤ A n ω ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (A n ω)]
            have hle1 : (1 + (A n ω + b n) ^ 2)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by linarith [sq_nonneg (A n ω + b n)])
            linarith
      _ = 1 / 5 + ∫ ω, A n ω ^ 2 ∂P := by
          rw [integral_add (integrable_const _) hA2_int, integral_const, probReal_univ, one_smul]
  have hle_lim : (1 : ℝ) ≤ 1 / 5 := by
    have hright : Tendsto (fun n : ℕ ↦ (1 / 5 : ℝ) + ∫ ω, A n ω ^ 2 ∂P) atTop (𝓝 (1 / 5)) := by
      simpa using tendsto_const_nhds.add hA2_zero
    exact le_of_tendsto_of_tendsto hφ_lim hright hφ_le
  norm_num at hle_lim

end RandomLaplacianErrata

/-! ### 2. Algebraic Comparison and Corollary `\label{cor:randomlaponinterval}` -/

section RandomLaplacianCorollary

private lemma sum_indicator_closedBall_eq_graphNeighborFinset {Ω : Type*} {n : ℕ}
    (X : Fin n → Ω → ℝ) (ε : ℝ) (g : ℝ → ℝ) (x : ℝ) (ω : Ω) :
    ∑ j : Fin n, (Metric.closedBall x ε).indicator g (X j ω) =
      ∑ j ∈ graphNeighborFinset (fun j ↦ X j ω) ε x, g (X j ω) := by
  rw [← Finset.sum_subset (Finset.subset_univ (graphNeighborFinset (fun j ↦ X j ω) ε x))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hmem : X j ω ∈ Metric.closedBall x ε := by
      rw [Metric.mem_closedBall, dist_comm]; exact mem_graphNeighborFinset_iff.mp hj
    simp [hmem]
  · intro j _ hj
    have hnot : X j ω ∉ Metric.closedBall x ε := by
      rw [Metric.mem_closedBall, dist_comm]; exact fun h ↦ hj (mem_graphNeighborFinset_iff.mpr h)
    simp [hnot]

private lemma card_graphNeighborFinset_eq_sum_indicator_closedBall {Ω : Type*} {n : ℕ}
    (X : Fin n → Ω → ℝ) (ε : ℝ) (x : ℝ) (ω : Ω) :
    ((graphNeighborFinset (fun j ↦ X j ω) ε x).card : ℝ) =
      ∑ j : Fin n, (Metric.closedBall x ε).indicator (fun _ ↦ (1 : ℝ)) (X j ω) := by
  rw [sum_indicator_closedBall_eq_graphNeighborFinset, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_indicator_ball_eq_graphNeighborFinset {Ω : Type*} {n : ℕ}
    (X : Fin n → Ω → ℝ) (ε : ℝ) (g : ℝ → ℝ) (x : ℝ) (ω : Ω)
    (hno_eq : ∀ j : Fin n, dist x (X j ω) ≠ ε) :
    ∑ j : Fin n, (Metric.ball x ε).indicator g (X j ω) =
      ∑ j ∈ graphNeighborFinset (fun j ↦ X j ω) ε x, g (X j ω) := by
  rw [← Finset.sum_subset (Finset.subset_univ (graphNeighborFinset (fun j ↦ X j ω) ε x))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hmem : X j ω ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_le_of_ne (mem_graphNeighborFinset_iff.mp hj) (hno_eq j)
    simp [hmem]
  · intro j _ hj
    have hnot : X j ω ∉ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_comm]
      exact fun h ↦ hj (mem_graphNeighborFinset_iff.mpr h.le)
    simp [hnot]

private lemma integrable_intervalApproxRandomLap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) (n : ℕ) (ε x : ℝ) :
    Integrable (intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x) P := by
  have heq : intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x =
      fun ω ↦ (ε * (n : ℝ))⁻¹ *
        ∑ j : Fin n, (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X j ω) :=
    funext fun ω ↦ intervalApproxRandomLap_apply (fun j : Fin n ↦ X j) ε f x ω
  rw [heq]
  have hsum : Integrable (fun ω ↦
      ∑ j : Fin n, (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X j ω)) P :=
    integrable_finsetSum (Finset.univ : Finset (Fin n)) fun j _ ↦
      integrable_comp_uniform_of_continuousOn_indicator (g := fun y ↦ f y - f x) (hX_law j)
        Metric.isOpen_ball.measurableSet (hf_cont.sub continuousOn_const)
  exact hsum.const_mul (ε * (n : ℝ))⁻¹

private lemma randomGraphLaplacianEps_eq_div_indicators {Ω : Type*} {n : ℕ}
    (X : Fin n → Ω → ℝ) (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) (ω : Ω) :
    randomGraphLaplacianEps X ε f x ω =
      (∑ j : Fin n, (Metric.closedBall x ε).indicator (fun _ ↦ (1 : ℝ)) (X j ω))⁻¹ *
        ∑ j : Fin n, (Metric.closedBall x ε).indicator (fun y ↦ f y - f x) (X j ω) := by
  rw [randomGraphLaplacianEps_apply,
    ← card_graphNeighborFinset_eq_sum_indicator_closedBall X ε x ω,
    sum_indicator_closedBall_eq_graphNeighborFinset X ε (fun y ↦ f y - f x) x ω]

private lemma aemeasurable_randomGraphLaplacianEps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) (n : ℕ) (ε x : ℝ) :
    AEMeasurable (randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x) P := by
  have heq : randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x =
      fun ω ↦ (∑ j : Fin n, (Metric.closedBall x ε).indicator (fun _ ↦ (1 : ℝ)) (X j ω))⁻¹ *
        ∑ j : Fin n, (Metric.closedBall x ε).indicator (fun y ↦ f y - f x) (X j ω) :=
    funext fun ω ↦ randomGraphLaplacianEps_eq_div_indicators (fun j : Fin n ↦ X j) ε f x ω
  rw [heq]
  have hden : AEMeasurable (fun ω ↦ ∑ j : Fin n,
      (Metric.closedBall x ε).indicator (fun _ ↦ (1 : ℝ)) (X j ω)) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦
      (integrable_comp_uniform_of_continuousOn_indicator (hX_law j)
        Metric.isClosed_closedBall.measurableSet continuousOn_const).aemeasurable
  have hnum : AEMeasurable (fun ω ↦ ∑ j : Fin n,
      (Metric.closedBall x ε).indicator (fun y ↦ f y - f x) (X j ω)) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦
      (integrable_comp_uniform_of_continuousOn_indicator (hX_law j)
        Metric.isClosed_closedBall.measurableSet (hf_cont.sub continuousOn_const)).aemeasurable
  exact hden.inv.mul hnum

private lemma integrable_randomGraphLaplacianEps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) (n : ℕ) (ε x : ℝ) :
    Integrable (randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x) P := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num))
    (hf_cont.sub continuousOn_const).abs
  let M₀ : ℝ := |f y₀ - f x|
  refine Integrable.of_bound
    (aemeasurable_randomGraphLaplacianEps hf_cont hX_law n ε x).aestronglyMeasurable M₀ ?_
  have hae : ∀ᵐ ω ∂P, ∀ j : Fin n, X j ω ∈ Icc (-1 : ℝ) 1 :=
    ae_all_iff.mpr fun j ↦ ae_mem_Icc_of_hasLaw_uniform (hX_law j)
  filter_upwards [hae] with ω hω
  rw [Real.norm_eq_abs, randomGraphLaplacianEps_apply]
  set E := graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x
  by_cases hE : E.Nonempty
  · have hc_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hc_pos.le)]
    calc (E.card : ℝ)⁻¹ * |∑ j ∈ E, (f (X j ω) - f x)|
        ≤ (E.card : ℝ)⁻¹ * ∑ j ∈ E, |f (X j ω) - f x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hc_pos.le)
      _ ≤ (E.card : ℝ)⁻¹ * ∑ _j ∈ E, M₀ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hy₀ (hω j))
            (inv_nonneg.mpr hc_pos.le)
      _ = M₀ := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc_pos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    simp [hE, M₀]

/-- **Exact algebraic comparison identity (L738–740)**: for `n ≥ 1`, `0 < ε`, and uniform samples
on `[-1, 1]`, almost surely (whenever no sample lands on the sphere `{y | dist x y = ε}`),
`L_{ε,n}(ω) f(x) - L^{approx}_{ε,n}(ω) f(x) = ε⁻¹ (ε - (#E_ε(x) / n)) L_{ε,n}(ω) f(x)`. -/
theorem ae_randomGraphLaplacianEps_sub_intervalApproxRandomLap_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) {x ε : ℝ} (hε : 0 < ε)
    (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) :
    ∀ᵐ ω ∂P,
      randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω -
          intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω =
        ε⁻¹ * (ε - ((graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x).card : ℝ) / (n : ℝ)) *
          randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hae : ∀ᵐ ω ∂P, ∀ j : Fin n, dist x (X j ω) ≠ ε :=
    ae_all_iff.mpr fun j ↦ ae_dist_ne_of_hasLaw_uniform (hX_law j) x ε
  filter_upwards [hae] with ω hω
  have hsum_eq := sum_indicator_ball_eq_graphNeighborFinset (fun j : Fin n ↦ X j) ε
    (fun y ↦ f y - f x) x ω hω
  rw [randomGraphLaplacianEps_apply, intervalApproxRandomLap_apply, hsum_eq]
  set E := graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x
  by_cases hE : E.Nonempty
  · have hc_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
    field_simp [hε.ne', hn_pos.ne', hc_pos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    simp [hE]

/-- **Almost-sure comparison bound (L746–751)**: if `|f(y) - f(x)| ≤ M |y - x|` on
`Metric.closedBall x ε`, then almost surely
`|L_{ε,n}(ω) f(x) - L^{approx}_{ε,n}(ω) f(x)| ≤ M |ε - #E_ε(x) / n|`. -/
theorem ae_abs_randomGraphLaplacianEps_sub_intervalApproxRandomLap_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {x ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hlip : ∀ y ∈ Metric.closedBall x ε, |f y - f x| ≤ M * |y - x|)
    (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) :
    ∀ᵐ ω ∂P,
      |randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω -
          intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω| ≤
        M * |ε - ((graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x).card : ℝ) / (n : ℝ)| := by
  filter_upwards [ae_randomGraphLaplacianEps_sub_intervalApproxRandomLap_eq hn hε hX_law] with ω hω
  rw [hω, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
  have hL_bd : |randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω| ≤ M * ε := by
    rw [randomGraphLaplacianEps_apply]
    set E := graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x
    by_cases hE : E.Nonempty
    · have hc_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      calc (E.card : ℝ)⁻¹ * |∑ j ∈ E, (f (X j ω) - f x)|
          ≤ (E.card : ℝ)⁻¹ * ∑ j ∈ E, |f (X j ω) - f x| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hc_pos.le)
        _ ≤ (E.card : ℝ)⁻¹ * ∑ _j ∈ E, (M * ε) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_)
              (inv_nonneg.mpr hc_pos.le)
            have hmem : X j ω ∈ Metric.closedBall x ε := by
              rw [Metric.mem_closedBall, dist_comm]
              exact (mem_graphNeighborFinset_iff.mp hj)
            have hle : |X j ω - x| ≤ ε := by
              simpa only [Metric.mem_closedBall, Real.dist_eq] using hmem
            exact (hlip _ hmem).trans (mul_le_mul_of_nonneg_left hle hM)
        _ = M * ε := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc_pos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      rw [hE]; simp [mul_nonneg hM hε.le]
  set E := graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x
  calc ε⁻¹ * |ε - (E.card : ℝ) / (n : ℝ)| *
        |randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω|
      ≤ ε⁻¹ * |ε - (E.card : ℝ) / (n : ℝ)| * (M * ε) :=
        mul_le_mul_of_nonneg_left hL_bd (by positivity)
    _ = M * |ε - (E.card : ℝ) / (n : ℝ)| := by field_simp [hε.ne']

private lemma integral_sq_empCount_sub_eps_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n) {x ε : ℝ} (hε : 0 < ε)
    (hx : x ∈ Icc (-1 + ε) (1 - ε))
    (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) :
    ∫ ω, (ε - ((graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x).card : ℝ) / (n : ℝ)) ^ 2 ∂P ≤
      ε / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let ind : ℝ → ℝ := (Metric.ball x ε).indicator (fun _ ↦ (1 : ℝ))
  let I : ℕ → Ω → ℝ := fun j ω ↦ ind (X j ω)
  have hind_mem : MemLp ind 2 uniformIccMeasure :=
    MemLp.indicator (Metric.isOpen_ball (x := x) (ε := ε)).measurableSet.nullMeasurableSet
      (memLp_const 1)
  have hI0_mem : MemLp (I 0) 2 P := (hX_law 0).memLp_comp hind_mem
  have hI_indep : iIndepFun I P :=
    hindep.comp₀ (fun _ ↦ ind) (fun j ↦ (hX_law j).aemeasurable)
      (fun j ↦ (hX_law j).map_eq ▸ hind_mem.aemeasurable)
  have hX_id : ∀ j, IdentDistrib (X j) (X 0) P P := fun j ↦
    ⟨(hX_law j).aemeasurable, (hX_law 0).aemeasurable,
      (hX_law j).map_eq.trans (hX_law 0).map_eq.symm⟩
  have hI_id : ∀ j, IdentDistrib (I j) (I 0) P P := fun j ↦
    (hX_id j).comp_of_aemeasurable (u := ind) ((hX_law j).map_eq ▸ hind_mem.aemeasurable)
  have hI0_mean : ∫ ω, I 0 ω ∂P = ε := by
    change ∫ ω, (Metric.ball x ε).indicator (fun _ ↦ (1 : ℝ)) (X 0 ω) ∂P = ε
    rw [integral_indicator_ball_comp_uniform (g := fun _ ↦ (1 : ℝ)) (hX_law 0) hε hx
      continuousOn_const, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hI0_var : Var[I 0; P] ≤ ε := by
    have hI0_sq : (fun ω ↦ I 0 ω ^ 2) = I 0 := funext fun ω ↦ by
      dsimp only [I, ind]; by_cases h : X 0 ω ∈ Metric.ball x ε <;> simp [h]
    have hI0_int : Integrable (I 0) P := hI0_mem.integrable one_le_two
    rw [variance_eq_integral hI0_mem.aemeasurable]
    have hsub : ∫ ω, (I 0 ω - ∫ ω', I 0 ω' ∂P) ^ 2 ∂P =
        (∫ ω, I 0 ω ^ 2 ∂P) - (∫ ω, I 0 ω ∂P) ^ 2 := by
      have h1 : (fun ω ↦ (I 0 ω - ε) ^ 2) = fun ω ↦ (I 0 ω ^ 2 - (2 * ε) * I 0 ω) + ε ^ 2 :=
        funext fun ω ↦ by ring
      rw [hI0_mean, h1, integral_add ((hI0_sq.symm ▸ hI0_int).sub (hI0_int.const_mul _))
        (integrable_const _), integral_sub (hI0_sq.symm ▸ hI0_int) (hI0_int.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul, hI0_mean]; ring
    rw [hsub, hI0_sq, hI0_mean]; nlinarith [sq_nonneg ε]
  have hae_eq : (fun ω ↦ (ε - ((graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x).card : ℝ) /
        (n : ℝ)) ^ 2) =ᵐ[P]
      fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * (∑ j : Fin n, (I j ω - ∫ ω', I 0 ω' ∂P)) ^ 2 := by
    have hae : ∀ᵐ ω ∂P, ∀ j : Fin n, dist x (X j ω) ≠ ε :=
      ae_all_iff.mpr fun j ↦ ae_dist_ne_of_hasLaw_uniform (hX_law j) x ε
    filter_upwards [hae] with ω hω
    have hcard : ((graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x).card : ℝ) =
        ∑ j : Fin n, I j ω := by
      have h1 := sum_indicator_ball_eq_graphNeighborFinset (fun j : Fin n ↦ X j) ε
        (fun _ ↦ (1 : ℝ)) x ω hω
      simpa only [I, ind, Finset.sum_const, nsmul_eq_mul, mul_one] using h1.symm
    rw [hcard, hI0_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  rw [integral_congr_ae hae_eq, integral_const_mul,
    integral_sq_sum_iid_centered hI_indep hI_id hI0_mem]
  calc ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * Var[I 0; P])
      ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI0_var hn_pos.le) (by positivity)
    _ = ε / (n : ℝ) := by field_simp [hn_pos.ne']

/-- **`L¹` comparison bound between `randomGraphLaplacianEps` and `intervalApproxRandomLap`**:
for `n ≥ 1`, `0 < ε`, interior `x ∈ [-1 + ε, 1 - ε]`, and `|f(y) - f(x)| ≤ M |y - x|` on
`Metric.closedBall x ε`,
`E[|ε⁻² (L_{ε,n}(ω) f(x) - L^{approx}_{ε,n}(ω) f(x))|] ≤ M (n ε³)^(-1/2)`. -/
theorem integral_abs_inv_sq_mul_randomGraphLaplacianEps_sub_intervalApproxRandomLap_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) {x ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hx : x ∈ Icc (-1 + ε) (1 - ε)) (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hlip : ∀ y ∈ Metric.closedBall x ε, |f y - f x| ≤ M * |y - x|)
    (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) :
    ∫ ω, |(ε ^ 2)⁻¹ * (randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω -
        intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω)| ∂P ≤
      M * (√((n : ℝ) * ε ^ 3))⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL1_int : Integrable (fun ω ↦
      |(ε ^ 2)⁻¹ * (randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω -
        intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω)|) P := by
    have ha := integrable_randomGraphLaplacianEps hf_cont hX_law n ε x
    have hb := integrable_intervalApproxRandomLap hf_cont hX_law n ε x
    exact ((ha.sub hb).const_mul _).abs
  let D : Ω → ℝ := fun ω ↦
    ε - ((graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x).card : ℝ) / (n : ℝ)
  have hD_int : Integrable D P := by
    have hcard_eq : (fun ω ↦ ((graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x).card : ℝ)) =
        fun ω ↦ ∑ j : Fin n, (Metric.closedBall x ε).indicator (fun _ ↦ (1 : ℝ)) (X j ω) :=
      funext fun ω ↦ card_graphNeighborFinset_eq_sum_indicator_closedBall
        (fun j : Fin n ↦ X j) ε x ω
    have hcard_int : Integrable
        (fun ω ↦ ((graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x).card : ℝ)) P := by
      rw [hcard_eq]
      exact integrable_finsetSum _ fun j _ ↦
        integrable_comp_uniform_of_continuousOn_indicator (hX_law j)
          Metric.isClosed_closedBall.measurableSet continuousOn_const
    exact (integrable_const ε).sub (hcard_int.div_const _)
  have hD2_int : Integrable (fun ω ↦ D ω ^ 2) P := by
    refine Integrable.of_bound (hD_int.aestronglyMeasurable.pow 2) ((ε + 1) ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hcard_le : ((graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x).card : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hcard_nn : 0 ≤ ((graphNeighborFinset (fun j : Fin n ↦ X j ω) ε x).card : ℝ) / (n : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hn_pos.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hstep1 : ∫ ω, |(ε ^ 2)⁻¹ * (randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω -
      intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω)| ∂P ≤
      ((ε ^ 2)⁻¹ * M) * ∫ ω, |D ω| ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_ae hL1_int (hD_int.abs.const_mul _) ?_
    filter_upwards [ae_abs_randomGraphLaplacianEps_sub_intervalApproxRandomLap_le hn hε hM hlip
      hX_law] with ω hω
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ε ^ 2)⁻¹), mul_assoc]
    exact mul_le_mul_of_nonneg_left hω (by positivity)
  have hstep2 : ∫ ω, |D ω| ∂P ≤ √(ε / (n : ℝ)) :=
    (integral_abs_le_sqrt_integral_sq hD_int hD2_int).trans
      (Real.sqrt_le_sqrt (integral_sq_empCount_sub_eps_le hn hε hx hindep hX_law))
  calc ∫ ω, |(ε ^ 2)⁻¹ * (randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω -
          intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω)| ∂P
      ≤ ((ε ^ 2)⁻¹ * M) * √(ε / (n : ℝ)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ = M * (√((n : ℝ) * ε ^ 3))⁻¹ := by
        rw [Real.sqrt_div hε.le, ← Real.sqrt_inv]
        have hrt : √((n : ℝ) * ε ^ 3) = √(n : ℝ) * (ε * √ε) := by
          rw [Real.sqrt_mul hn_pos.le, show ε ^ 3 = ε ^ 2 * ε by ring,
            Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
        rw [Real.sqrt_inv, hrt]
        have hsq : √ε ^ 2 = ε := Real.sq_sqrt hε.le
        have hsqrt_ne : √ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
        have hsrtn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hε.ne', hsqrt_ne, hsrtn_ne]
        rw [hsq]; ring

private lemma tendsto_measureReal_diff_randomGraphLaplacianEps_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {f f' f'' : ℝ → ℝ} {ε : ℕ → ℝ} {x : ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Icc (-1) 1))
    (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hnε3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 3) atTop atTop)
    (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) :
    ∀ η : ℝ, 0 < η →
      Tendsto (fun n : ℕ ↦ P.real {ω | η ≤ dist
        (√((n : ℝ) * ε n ^ 3) *
          ((ε n ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin n ↦ X j) (ε n) f x ω -
            (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x))
        (√((n : ℝ) * ε n ^ 3) *
          ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
            (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x))}) atTop (𝓝 0) := by
  intro η hη
  obtain ⟨y₁, _, hy₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hf'_cont.abs
  let M₁ : ℝ := |f' y₁|
  have hM₁ : ∀ t ∈ Icc (-1 : ℝ) 1, |f' t| ≤ M₁ := fun t ht ↦ hy₁ ht
  have hM₁_nn : 0 ≤ M₁ := abs_nonneg _
  obtain ⟨y₂, _, hy₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hf''_cont.abs
  let M₂ : ℝ := |f'' y₂|
  have hM₂ : ∀ t ∈ Icc (-1 : ℝ) 1, |f'' t| ≤ M₂ := fun t ht ↦ hy₂ ht
  have hM₂_nn : 0 ≤ M₂ := abs_nonneg _
  have hnε_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hnε3
    filter_upwards [hε_zero.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with n hlt
    have hpow : ε n ^ 3 ≤ ε n := by nlinarith [sq_nonneg (ε n), hε_pos n]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)
  have hdom : Tendsto (fun n : ℕ ↦
      4 * ((n : ℝ) * ε n)⁻¹ + (4 / η) * (M₁ / √3) * (√((n : ℝ) * ε n))⁻¹ +
        (4 / η) * (M₂ / 6) * ε n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) * ε n)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hnε_top).const_mul 4
    have h2 : Tendsto (fun n : ℕ ↦ (4 / η) * (M₁ / √3) * (√((n : ℝ) * ε n))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hnε_top)).const_mul _
    have h3 : Tendsto (fun n : ℕ ↦ (4 / η) * (M₂ / 6) * ε n) atTop (𝓝 0) := by
      simpa using hε_zero.const_mul ((4 / η) * (M₂ / 6))
    simpa using (h1.add h2).add h3
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdom
  have hε_lt : ∀ᶠ n : ℕ in atTop, ε n < min (x + 1) (1 - x) :=
    hε_zero.eventually (Iio_mem_nhds (lt_min (by linarith [hx.1]) (by linarith [hx.2])))
  filter_upwards [eventually_ge_atTop 1, hε_lt] with n hn hlt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hεn : 0 < ε n := hε_pos n
  have hx_in : x ∈ Icc (-1 + ε n) (1 - ε n) :=
    ⟨by linarith [hlt.trans_le (min_le_left _ _)],
     by linarith [hlt.trans_le (min_le_right _ _)]⟩
  let R : Ω → ℝ := fun ω ↦
    ((graphNeighborFinset (fun j : Fin n ↦ X j ω) (ε n) x).card : ℝ) / ((n : ℝ) * ε n)
  let A : Ω → ℝ := fun ω ↦ √((n : ℝ) * ε n ^ 3) *
    ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
      (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x)
  let S_diff : Set Ω := {ω | η ≤ dist
    (√((n : ℝ) * ε n ^ 3) *
      ((ε n ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin n ↦ X j) (ε n) f x ω -
        (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x))
    (√((n : ℝ) * ε n ^ 3) *
      ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
        (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x))}
  let S_null : Set Ω := {ω | ∃ j : Fin n, dist x (X j ω) = ε n}
  let S_small : Set Ω := {ω | (1 / 2 : ℝ) ≤ |R ω - 1|}
  let S_t1 : Set Ω := {ω | η / 2 ≤ 2 * |R ω - 1| * |A ω|}
  let S_t2 : Set Ω := {ω | η / 2 ≤ 2 * |R ω - 1| * (√((n : ℝ) * ε n) * ((M₂ / 6) * ε n))}
  have hsub : S_diff ⊆ S_null ∪ (S_small ∪ (S_t1 ∪ S_t2)) := fun ω hω ↦ by
    by_cases hnull : ω ∈ S_null
    · exact Or.inl hnull
    · refine Or.inr ?_
      by_cases hsm : ω ∈ S_small
      · exact Or.inl hsm
      · refine Or.inr ?_
        have hno_eq : ∀ j : Fin n, dist x (X j ω) ≠ ε n := fun j h ↦ hnull ⟨j, h⟩
        have hR_gt : 1 / 2 < R ω := by
          have hlt' : |R ω - 1| < 1 / 2 := not_le.mp hsm
          linarith [(abs_lt.mp hlt').1]
        have hR_pos : 0 < R ω := by linarith
        set E := graphNeighborFinset (fun j : Fin n ↦ X j ω) (ε n) x
        have hc_pos : (0 : ℝ) < E.card := by
          by_contra hle; push Not at hle
          have hc0 : (E.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
          have hR0 : R ω = 0 := by simp [R, E, hc0]
          linarith
        have hsum_eq : ∑ j : Fin n, (Metric.ball x (ε n)).indicator (fun y ↦ f y - f x) (X j ω) =
            ∑ j ∈ E, (f (X j ω) - f x) :=
          sum_indicator_ball_eq_graphNeighborFinset (fun j : Fin n ↦ X j) (ε n)
            (fun y ↦ f y - f x) x ω hno_eq
        have hdiff_id : randomGraphLaplacianEps (fun j : Fin n ↦ X j) (ε n) f x ω -
            intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω =
            ((R ω)⁻¹ - 1) * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω := by
          rw [randomGraphLaplacianEps_apply, intervalApproxRandomLap_apply, hsum_eq]
          dsimp only [R, E]; field_simp [hεn.ne', hn_pos.ne', hc_pos.ne']
        have hdist_eq : dist
            (√((n : ℝ) * ε n ^ 3) *
              ((ε n ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin n ↦ X j) (ε n) f x ω -
                (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x))
            (√((n : ℝ) * ε n ^ 3) *
              ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
                (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x)) =
            |(R ω)⁻¹ - 1| * |A ω + √((n : ℝ) * ε n ^ 3) *
              ((ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x)| := by
          rw [Real.dist_eq, show √((n : ℝ) * ε n ^ 3) *
              ((ε n ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin n ↦ X j) (ε n) f x ω -
                (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x) -
              √((n : ℝ) * ε n ^ 3) *
              ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
                (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x) =
              √((n : ℝ) * ε n ^ 3) * ((ε n ^ 2)⁻¹ *
                (randomGraphLaplacianEps (fun j : Fin n ↦ X j) (ε n) f x ω -
                  intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω)) by ring,
            hdiff_id, show √((n : ℝ) * ε n ^ 3) * ((ε n ^ 2)⁻¹ *
              (((R ω)⁻¹ - 1) * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω)) =
              ((R ω)⁻¹ - 1) * (A ω + √((n : ℝ) * ε n ^ 3) *
                ((ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x)) by dsimp only [A]; ring,
            abs_mul]
        have hRinv_le : |(R ω)⁻¹ - 1| ≤ 2 * |R ω - 1| := by
          rw [show (R ω)⁻¹ - 1 = -(R ω - 1) / R ω by field_simp [hR_pos.ne']; ring,
            abs_div, abs_neg, abs_of_pos hR_pos, div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [inv_le_comm₀ hR_pos (by norm_num)]; linarith
        have hav_bd : |√((n : ℝ) * ε n ^ 3) *
            ((ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x)| ≤
            √((n : ℝ) * ε n) * ((M₂ / 6) * ε n) := by
          have hav := abs_intervalAveragingLaplacian_le_interior hf_cont hf_deriv hf'_cont
            hf'_deriv hf''_cont hM₂ hεn hx_in
          have hrt : √((n : ℝ) * ε n ^ 3) = √((n : ℝ) * ε n) * ε n := by
            rw [show (n : ℝ) * ε n ^ 3 = ((n : ℝ) * ε n) * ε n ^ 2 by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq hεn.le]
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ε n ^ 2)⁻¹), hrt]
          calc √((n : ℝ) * ε n) * ε n * ((ε n ^ 2)⁻¹ * |intervalAveragingLaplacian (ε n) f x|)
              ≤ √((n : ℝ) * ε n) * ε n * ((ε n ^ 2)⁻¹ * ((1 / 6 : ℝ) * M₂ * ε n ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hav (by positivity))
                  (by positivity)
            _ = √((n : ℝ) * ε n) * ((M₂ / 6) * ε n) := by field_simp [hεn.ne']
        have hbound : η ≤ 2 * |R ω - 1| * |A ω| +
            2 * |R ω - 1| * (√((n : ℝ) * ε n) * ((M₂ / 6) * ε n)) := by
          have hω' : η ≤ |(R ω)⁻¹ - 1| * |A ω + √((n : ℝ) * ε n ^ 3) *
              ((ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x)| := by
            rwa [← hdist_eq]
          calc η ≤ (2 * |R ω - 1|) * (|A ω| + √((n : ℝ) * ε n) * ((M₂ / 6) * ε n)) :=
                hω'.trans (mul_le_mul hRinv_le
                  ((abs_add_le _ _).trans (add_le_add le_rfl hav_bd))
                  (abs_nonneg _) (by positivity))
            _ = _ := by ring
        by_contra hnot
        simp only [Set.mem_union, not_or, S_t1, S_t2, mem_ofPred_eq, not_le] at hnot
        linarith [hnot.1, hnot.2]
  have hnull_zero : P.real S_null = 0 := by
    have hae : ∀ᵐ ω ∂P, ω ∉ S_null := by
      filter_upwards [ae_all_iff.mpr fun j : Fin n ↦
        ae_dist_ne_of_hasLaw_uniform (hX_law j) x (ε n)] with ω hω ⟨j, hj⟩ using hω j hj
    have hnull_eq : P S_null = 0 := by simpa [ae_iff] using hae
    rw [Measure.real, hnull_eq, ENNReal.toReal_zero]
  have hR_sq_le : ∫ ω, (R ω - 1) ^ 2 ∂P ≤ ((n : ℝ) * ε n)⁻¹ := by
    have hrew : (fun ω ↦ (R ω - 1) ^ 2) = fun ω ↦ (ε n ^ 2)⁻¹ *
        (ε n - ((graphNeighborFinset (fun j : Fin n ↦ X j ω) (ε n) x).card : ℝ) / (n : ℝ)) ^ 2 := by
      ext ω; dsimp only [R]; field_simp [hεn.ne', hn_pos.ne']; ring
    rw [hrew, integral_const_mul]
    calc (ε n ^ 2)⁻¹ * ∫ ω,
          (ε n - ((graphNeighborFinset (fun j : Fin n ↦ X j ω) (ε n) x).card : ℝ) / (n : ℝ)) ^ 2 ∂P
        ≤ (ε n ^ 2)⁻¹ * (ε n / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_sq_empCount_sub_eps_le hn hεn hx_in hindep hX_law)
            (by positivity)
      _ = ((n : ℝ) * ε n)⁻¹ := by field_simp [hεn.ne', hn_pos.ne']
  have hR_mem2 : MemLp (fun ω ↦ R ω - 1) 2 P := by
    have hcard_mem : MemLp (fun ω ↦
        ((graphNeighborFinset (fun j : Fin n ↦ X j ω) (ε n) x).card : ℝ)) 2 P := by
      have hcard_eq : (fun ω ↦ ((graphNeighborFinset (fun j : Fin n ↦ X j ω) (ε n) x).card : ℝ)) =
          fun ω ↦ ∑ j : Fin n, (Metric.closedBall x (ε n)).indicator (fun _ ↦ (1 : ℝ)) (X j ω) :=
        funext fun ω ↦ card_graphNeighborFinset_eq_sum_indicator_closedBall
          (fun j : Fin n ↦ X j) (ε n) x ω
      rw [hcard_eq]
      exact memLp_finsetSum _ fun j _ ↦ (hX_law j).memLp_comp
        (MemLp.indicator
          (Metric.isClosed_closedBall (x := x) (ε := ε n)).measurableSet.nullMeasurableSet
          (memLp_const 1))
    have hR_eq : R = fun ω ↦ ((n : ℝ) * ε n)⁻¹ *
        ((graphNeighborFinset (fun j : Fin n ↦ X j ω) (ε n) x).card : ℝ) :=
      funext fun ω ↦ by dsimp only [R]; rw [div_eq_inv_mul]
    rw [hR_eq]
    exact (hcard_mem.const_mul _).sub (memLp_const 1)
  have hA_mem2 : MemLp A 2 P := by
    have hsum : MemLp (fun ω ↦ ∑ j : Fin n,
        (Metric.ball x (ε n)).indicator (fun z ↦ f z - f x) (X j ω)) 2 P :=
      memLp_finsetSum _ fun j _ ↦ (hX_law j).memLp_comp
        (MemLp.indicator (Metric.isOpen_ball (x := x) (ε := ε n)).measurableSet.nullMeasurableSet
          (memLp_two_of_continuousOn_uniform (hf_cont.sub continuousOn_const)))
    exact (((hsum.const_mul _).const_mul _).sub (memLp_const _)).const_mul _
  have hA2_le : ∫ ω, A ω ^ 2 ∂P ≤ (1 / 3 : ℝ) * M₁ ^ 2 := by
    have hrew : (fun ω ↦ A ω ^ 2) = fun ω ↦ ((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
          (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x) ^ 2 := funext fun ω ↦ by
      dsimp only [A]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le (pow_nonneg hεn.le 3))]
    rw [hrew, integral_const_mul,
      integral_sq_inv_sq_mul_intervalApproxRandomLap_sub_eq hn hεn hx_in hf_cont hindep hX_law]
    have hv := variance_intervalApproxSummand_le hf_cont hf_deriv hf'_cont hM₁ (hX_law 0) hεn hx_in
    calc ((n : ℝ) * ε n ^ 3) * (((n : ℝ) * ε n ^ 4)⁻¹ *
          Var[fun ω ↦ (ε n)⁻¹ * (Metric.ball x (ε n)).indicator (fun y ↦ f y - f x) (X 0 ω); P])
        ≤ ((n : ℝ) * ε n ^ 3) * (((n : ℝ) * ε n ^ 4)⁻¹ * ((1 / 3 : ℝ) * M₁ ^ 2 * ε n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)
      _ = (1 / 3 : ℝ) * M₁ ^ 2 := by field_simp [hn_pos.ne', hεn.ne']
  have hmarkov : ∀ {g : Ω → ℝ} {c : ℝ}, 0 < c → (∀ ω, 0 ≤ g ω) → Integrable g P →
      P.real {ω | c ≤ g ω} ≤ c⁻¹ * ∫ ω, g ω ∂P := fun {g c} hc hgnn hg ↦ by
    have hle : c * P.real {ω | c ≤ g ω} ≤ ∫ ω, g ω ∂P :=
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hgnn) hg c
    exact (le_inv_mul_iff₀ hc).mpr hle
  have hsmall_bd : P.real S_small ≤ 4 * ((n : ℝ) * ε n)⁻¹ := by
    have hsub1 : S_small ⊆ {ω | (1 / 4 : ℝ) ≤ (R ω - 1) ^ 2} := fun ω hω ↦ by
      rw [mem_ofPred_eq] at hω ⊢
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hω 2
      rw [sq_abs] at hsq; linarith
    calc P.real S_small ≤ P.real {ω | (1 / 4 : ℝ) ≤ (R ω - 1) ^ 2} := measureReal_mono hsub1
      _ ≤ (1 / 4 : ℝ)⁻¹ * ∫ ω, (R ω - 1) ^ 2 ∂P :=
          hmarkov (by norm_num) (fun _ ↦ sq_nonneg _) hR_mem2.integrable_sq
      _ ≤ 4 * ((n : ℝ) * ε n)⁻¹ := by linarith
  have ht1_bd : P.real S_t1 ≤ (4 / η) * (M₁ / √3) * (√((n : ℝ) * ε n))⁻¹ := by
    have hprod_int : Integrable (fun ω ↦ 2 * |R ω - 1| * |A ω|) P := by
      have h1 : Integrable (fun ω ↦ |R ω - 1| * |A ω|) P :=
        hR_mem2.abs.integrable_mul hA_mem2.abs
      simpa only [mul_assoc] using h1.const_mul 2
    have hcs : ∫ ω, |R ω - 1| * |A ω| ∂P ≤ (M₁ / √3) * (√((n : ℝ) * ε n))⁻¹ := by
      have hsq_R := hR_mem2.integrable_sq
      have hsq_A := hA_mem2.integrable_sq
      let a : ℝ := √(((n : ℝ) * ε n)⁻¹)
      let b : ℝ := M₁ / √3
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
      have hb_nn : 0 ≤ b := by positivity
      by_cases hb0 : b = 0
      · have hM1_0 : M₁ = 0 := by
          have : M₁ / √3 = 0 := hb0
          exact (div_eq_zero_iff.mp this).resolve_right (Real.sqrt_ne_zero'.mpr (by norm_num))
        have hA0 : ∫ ω, A ω ^ 2 ∂P = 0 :=
          le_antisymm (hA2_le.trans (by simp [hM1_0])) (integral_nonneg fun _ ↦ sq_nonneg _)
        have hA_ae : ∀ᵐ ω ∂P, A ω = 0 := by
          have h := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_A).mp hA0
          filter_upwards [h] with ω hω using sq_eq_zero_iff.mp hω
        have hzero : ∫ ω, |R ω - 1| * |A ω| ∂P = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hA_ae] with ω hω; simp [hω]
        rw [hzero, hM1_0]; simp
      · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
        have hpt : ∀ ω, |R ω - 1| * |A ω| ≤
            (b / (2 * a)) * (R ω - 1) ^ 2 + (a / (2 * b)) * A ω ^ 2 := fun ω ↦ by
          have hnn : 0 ≤ (√(b / a) * |R ω - 1| - √(a / b) * |A ω|) ^ 2 := sq_nonneg _
          have h1 : √(b / a) ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb_pos.le ha_pos.le)
          have h2 : √(a / b) ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha_pos.le hb_pos.le)
          have h3 : √(b / a) * √(a / b) = 1 := by
            rw [← Real.sqrt_mul (div_nonneg hb_pos.le ha_pos.le),
              show (b / a) * (a / b) = 1 by field_simp [ha_pos.ne', hb_pos.ne'], Real.sqrt_one]
          have hexp : (√(b / a) * |R ω - 1| - √(a / b) * |A ω|) ^ 2 =
              2 * ((b / (2 * a)) * (R ω - 1) ^ 2 + (a / (2 * b)) * A ω ^ 2 -
                |R ω - 1| * |A ω|) := by
            calc (√(b / a) * |R ω - 1| - √(a / b) * |A ω|) ^ 2
                = √(b / a) ^ 2 * |R ω - 1| ^ 2 + √(a / b) ^ 2 * |A ω| ^ 2 -
                    2 * (√(b / a) * √(a / b)) * (|R ω - 1| * |A ω|) := by ring
              _ = (b / a) * (R ω - 1) ^ 2 + (a / b) * A ω ^ 2 - 2 * (|R ω - 1| * |A ω|) := by
                  rw [h1, h2, h3, sq_abs, sq_abs, mul_one]
              _ = 2 * ((b / (2 * a)) * (R ω - 1) ^ 2 + (a / (2 * b)) * A ω ^ 2 -
                    |R ω - 1| * |A ω|) := by ring
          linarith
        calc ∫ ω, |R ω - 1| * |A ω| ∂P
            ≤ ∫ ω, ((b / (2 * a)) * (R ω - 1) ^ 2 + (a / (2 * b)) * A ω ^ 2) ∂P :=
              integral_mono (hR_mem2.abs.integrable_mul hA_mem2.abs)
                ((hsq_R.const_mul _).add (hsq_A.const_mul _)) hpt
          _ = (b / (2 * a)) * (∫ ω, (R ω - 1) ^ 2 ∂P) + (a / (2 * b)) * (∫ ω, A ω ^ 2 ∂P) := by
              rw [integral_add (hsq_R.const_mul _) (hsq_A.const_mul _), integral_const_mul,
                integral_const_mul]
          _ ≤ (b / (2 * a)) * a ^ 2 + (a / (2 * b)) * b ^ 2 := by
              have ha2 : a ^ 2 = ((n : ℝ) * ε n)⁻¹ := Real.sq_sqrt (by positivity)
              have hb2 : b ^ 2 = (1 / 3 : ℝ) * M₁ ^ 2 := by
                dsimp only [b]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
              exact add_le_add
                (mul_le_mul_of_nonneg_left (ha2 ▸ hR_sq_le) (by positivity))
                (mul_le_mul_of_nonneg_left (hb2 ▸ hA2_le) (by positivity))
          _ = b * a := by field_simp [ha_pos.ne', hb_pos.ne']; ring
          _ = (M₁ / √3) * (√((n : ℝ) * ε n))⁻¹ := by dsimp only [a, b]; rw [Real.sqrt_inv]
    calc P.real S_t1 ≤ (η / 2)⁻¹ * ∫ ω, 2 * |R ω - 1| * |A ω| ∂P :=
          hmarkov (half_pos hη) (fun _ ↦ by positivity) hprod_int
      _ = (4 / η) * ∫ ω, |R ω - 1| * |A ω| ∂P := by
          simp_rw [mul_assoc, integral_const_mul]; field_simp [hη.ne']; ring
      _ ≤ (4 / η) * ((M₁ / √3) * (√((n : ℝ) * ε n))⁻¹) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (4 / η) * (M₁ / √3) * (√((n : ℝ) * ε n))⁻¹ := by ring
  have ht2_bd : P.real S_t2 ≤ (4 / η) * (M₂ / 6) * ε n := by
    let c₂ : ℝ := √((n : ℝ) * ε n) * ((M₂ / 6) * ε n)
    have hc₂_nn : 0 ≤ c₂ := by positivity
    have hint_t2 : Integrable (fun ω ↦ 2 * |R ω - 1| * c₂) P := by
      have h1 := (hR_mem2.integrable one_le_two).abs.const_mul (2 * c₂)
      simpa only [show ∀ ω, 2 * |R ω - 1| * c₂ = 2 * c₂ * |R ω - 1| from fun _ ↦ by ring] using h1
    have hR1_le : ∫ ω, |R ω - 1| ∂P ≤ (√((n : ℝ) * ε n))⁻¹ := by
      refine (integral_abs_le_sqrt_integral_sq (hR_mem2.integrable one_le_two)
        hR_mem2.integrable_sq).trans ?_
      rw [← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt hR_sq_le
    calc P.real S_t2 ≤ (η / 2)⁻¹ * ∫ ω, 2 * |R ω - 1| * c₂ ∂P :=
          hmarkov (half_pos hη) (fun _ ↦ by positivity) hint_t2
      _ = (4 / η) * c₂ * ∫ ω, |R ω - 1| ∂P := by
          rw [show (fun ω ↦ 2 * |R ω - 1| * c₂) = fun ω ↦ (2 * c₂) * |R ω - 1| by ext ω; ring,
            integral_const_mul]; field_simp [hη.ne']; ring
      _ ≤ (4 / η) * c₂ * (√((n : ℝ) * ε n))⁻¹ :=
          mul_le_mul_of_nonneg_left hR1_le (by positivity)
      _ = (4 / η) * (M₂ / 6) * ε n := by
          dsimp only [c₂]
          have hrt_ne : √((n : ℝ) * ε n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hη.ne', hrt_ne]
  calc P.real S_diff ≤ P.real (S_null ∪ (S_small ∪ (S_t1 ∪ S_t2))) := measureReal_mono hsub
    _ ≤ P.real S_null + P.real (S_small ∪ (S_t1 ∪ S_t2)) := measureReal_union_le _ _
    _ ≤ P.real S_null + (P.real S_small + P.real (S_t1 ∪ S_t2)) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ ≤ P.real S_null + (P.real S_small + (P.real S_t1 + P.real S_t2)) :=
        add_le_add le_rfl (add_le_add le_rfl (measureReal_union_le _ _))
    _ ≤ 0 + (4 * ((n : ℝ) * ε n)⁻¹ + ((4 / η) * (M₁ / √3) * (√((n : ℝ) * ε n))⁻¹ +
          (4 / η) * (M₂ / 6) * ε n)) := by linarith [hnull_zero, hsmall_bd, ht1_bd, ht2_bd]
    _ = 4 * ((n : ℝ) * ε n)⁻¹ + (4 / η) * (M₁ / √3) * (√((n : ℝ) * ε n))⁻¹ +
          (4 / η) * (M₂ / 6) * ε n := by ring

/-- **Corollary `\label{cor:randomlaponinterval}` (CLT centered at `ε(n)⁻² L_{ε(n)} f(x)`)**:
for every interior `x ∈ (-1, 1)` and `C²` function `f` on `[-1, 1]`, if `ε(n) → 0⁺` and
`n ε(n)³ → ∞`, then
`√(n ε(n)³) (ε(n)⁻² L_{ε(n),n}(ω) f(x) - ε(n)⁻² L_{ε(n)} f(x)) → (1 / √3) |f'(x)| Z` in
distribution, where `L_{ε(n),n}` is the normalized random graph Laplacian `randomGraphLaplacianEps`.
-/
theorem tendstoInDistribution_randomGraphLaplacianEps_sub_averaging {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {f f' f'' : ℝ → ℝ} {ε : ℕ → ℝ} {x : ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Icc (-1) 1))
    (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hnε3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 3) atTop atTop)
    (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin n ↦ X j) (ε n) f x ω -
          (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x))
      atTop
      (fun ω' ↦ (1 / √3) * |f' x| * Z ω')
      (fun _ ↦ P) P' := by
  have hbase := tendstoInDistribution_intervalApproxRandomLap_sub_averaging hf_cont hf_deriv
    hf'_cont hf'_deriv hf''_cont hx hε_pos hε_zero hnε3 hindep hX_law hZ
  have hY_aem : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ √((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin n ↦ X j) (ε n) f x ω -
          (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x)) P := fun n ↦
    (((aemeasurable_randomGraphLaplacianEps hf_cont hX_law n (ε n) x).const_mul _).sub
      aemeasurable_const).const_mul _
  exact tendstoInDistribution_of_tendsto_measure_dist_ge hbase hY_aem
    (tendsto_measureReal_diff_randomGraphLaplacianEps_zero hf_cont hf_deriv hf'_cont hf'_deriv
      hf''_cont hx hε_pos hε_zero hnε3 hindep hX_law)

/-- **Corollary `\label{cor:randomlaponinterval}` (CLT centered at `(1 / 6) f''(x)` under
undersmoothing)**: if `f''` is `α`-Hölder on `[-1, 1]` (`α > 0`), `x ∈ (-1, 1)`, `ε(n) → 0⁺`,
`n ε(n)³ → ∞`, and `n ε(n)^(3 + 2α) → 0`, then
`√(n ε(n)³) (ε(n)⁻² L_{ε(n),n}(ω) f(x) - (1 / 6) f''(x)) → (1 / √3) |f'(x)| Z` in distribution. -/
theorem tendstoInDistribution_randomGraphLaplacianEps_sub_secondDeriv {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {f f' f'' : ℝ → ℝ} {C α : ℝ} {ε : ℕ → ℝ} {x : ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hC : 0 ≤ C) (hα : 0 < α)
    (hhold : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |f'' y - f'' z| ≤ C * |y - z| ^ α)
    (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hnε3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 3) atTop atTop)
    (hunder : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ (3 + 2 * α)) atTop (𝓝 0))
    (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin n ↦ X j) (ε n) f x ω -
          (1 / 6 : ℝ) * f'' x))
      atTop
      (fun ω' ↦ (1 / √3) * |f' x| * Z ω')
      (fun _ ↦ P) P' := by
  have hf''_cont : ContinuousOn f'' (Icc (-1) 1) := by
    intro y hy; rw [Metric.continuousWithinAt_iff]; intro η hη
    let δ : ℝ := (η / (C + 1)) ^ α⁻¹
    refine ⟨δ, Real.rpow_pos_of_pos (div_pos hη (by linarith)) _, fun z hz hzd ↦ ?_⟩
    rw [Real.dist_eq] at hzd ⊢
    have hδ_pow : δ ^ α = η / (C + 1) := by
      rw [← Real.rpow_mul (div_nonneg hη.le (by linarith)), inv_mul_cancel₀ hα.ne', Real.rpow_one]
    calc |f'' z - f'' y| ≤ C * |z - y| ^ α := hhold z hz y hy
      _ ≤ (C + 1) * |z - y| ^ α := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < (C + 1) * δ ^ α :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg _) hzd hα) (by linarith)
      _ = η := by rw [hδ_pow]; field_simp [show C + 1 ≠ 0 by linarith]
  have hbase := tendstoInDistribution_intervalApproxRandomLap_sub_secondDeriv hf_cont hf_deriv
    hf'_cont hf'_deriv hC hα hhold hx hε_pos hε_zero hnε3 hunder hindep hX_law hZ
  have hY_aem : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ √((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin n ↦ X j) (ε n) f x ω -
          (1 / 6 : ℝ) * f'' x)) P := fun n ↦
    (((aemeasurable_randomGraphLaplacianEps hf_cont hX_law n (ε n) x).const_mul _).sub
      aemeasurable_const).const_mul _
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hbase hY_aem fun η hη ↦ ?_
  have hdiff := tendsto_measureReal_diff_randomGraphLaplacianEps_zero hf_cont hf_deriv hf'_cont
    hf'_deriv hf''_cont hx hε_pos hε_zero hnε3 hindep hX_law η hη
  refine hdiff.congr fun n ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq, Real.dist_eq]
  have heq : √((n : ℝ) * ε n ^ 3) *
      ((ε n ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin n ↦ X j) (ε n) f x ω -
        (1 / 6 : ℝ) * f'' x) -
      √((n : ℝ) * ε n ^ 3) *
      ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
        (1 / 6 : ℝ) * f'' x) =
      √((n : ℝ) * ε n ^ 3) *
      ((ε n ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin n ↦ X j) (ε n) f x ω -
        (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x) -
      √((n : ℝ) * ε n ^ 3) *
      ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
        (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x) := by ring
  rw [heq]

/-- **Corollary `\label{cor:randomlaponinterval}` (optimal `L¹` rate, L765–769)**: for every
interior `x ∈ (-1, 1)` and `α`-Hölder `f''` (`α > 0`), taking `ε(n) = n^(-1/(3 + 2α))` yields a
constant `C > 0` such that for all `n ≥ 1`,
`E[|ε(n)⁻² L_{ε(n),n}(ω) f(x) - (1 / 6) f''(x)|] ≤ C n^(-α / (3 + 2α))`, where `L_{ε,n}` is
`randomGraphLaplacianEps`. -/
theorem exists_L1_rate_randomGraphLaplacianEps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {f f' f'' : ℝ → ℝ} {C_h α : ℝ} {x : ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hC_h : 0 ≤ C_h) (hα : 0 < α)
    (hhold : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |f'' y - f'' z| ≤ C_h * |y - z| ^ α)
    (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      let ε : ℝ := (n : ℝ) ^ (-(1 / (3 + 2 * α)))
      ∫ ω, |(ε ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω -
          (1 / 6 : ℝ) * f'' x| ∂P ≤ C * (n : ℝ) ^ (-(α / (3 + 2 * α))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_L1_rate_intervalApproxRandomLap hf_cont hf_deriv hf'_cont
    hf'_deriv hC_h hα hhold hx hindep hX_law
  obtain ⟨y₁, _, hy₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hf'_cont.abs
  let M₁ : ℝ := |f' y₁|
  have hM₁ : ∀ t ∈ Icc (-1 : ℝ) 1, |f' t| ≤ M₁ := fun t ht ↦ hy₁ ht
  have hM₁_nn : 0 ≤ M₁ := abs_nonneg _
  have hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / (3 + 2 * α)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (3 + 2 * α))).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hε_lim.eventually
    (Iio_mem_nhds (lt_min (show (0 : ℝ) < x + 1 by linarith [hx.1])
      (show (0 : ℝ) < 1 - x by linarith [hx.2]))))
  let a : ℕ → ℝ := fun k ↦
    let εk : ℝ := (k : ℝ) ^ (-(1 / (3 + 2 * α)))
    (∫ ω, |(εk ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin k ↦ X j) εk f x ω -
      (1 / 6 : ℝ) * f'' x| ∂P) / (k : ℝ) ^ (-(α / (3 + 2 * α)))
  let C : ℝ := max (C₁ + M₁) (∑ k ∈ Finset.Ico 1 N₀, a k)
  refine ⟨C, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun n hn ↦ ?_⟩
  intro ε
  obtain ⟨hε_pos, _, hε_rt⟩ := rpow_optimal_eps_identities hα hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : 0 < (n : ℝ) ^ (-(α / (3 + 2 * α))) := Real.rpow_pos_of_pos hn_pos _
  by_cases hn_ge : N₀ ≤ n
  · have hlt := hN₀ n hn_ge
    have hx_in : x ∈ Icc (-1 + ε) (1 - ε) :=
      ⟨by linarith [hlt.trans_le (min_le_left _ _)],
       by linarith [hlt.trans_le (min_le_right _ _)]⟩
    have hlip : ∀ y ∈ Metric.closedBall x ε, |f y - f x| ≤ M₁ * |y - x| := fun y hy ↦ by
      rw [Real.closedBall_eq_Icc] at hy
      have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1, hx_in.1], by linarith [hy.2, hx_in.2]⟩
      exact abs_sub_le_mul_of_hasDerivAt hf_cont hf_deriv hf'_cont hM₁
        (Ioo_subset_Icc_self hx) hy_cc
    have hdiff_bd := integral_abs_inv_sq_mul_randomGraphLaplacianEps_sub_intervalApproxRandomLap_le
      hn hε_pos hM₁_nn hx_in hf_cont hlip hindep hX_law
    have happrox_bd := hC₁ n hn
    have hL_int : Integrable (randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x) P :=
      integrable_randomGraphLaplacianEps hf_cont hX_law n ε x
    have hA_int : Integrable (intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x) P :=
      integrable_intervalApproxRandomLap hf_cont hX_law n ε x
    have htri : ∫ ω, |(ε ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω -
        (1 / 6 : ℝ) * f'' x| ∂P ≤
        (∫ ω, |(ε ^ 2)⁻¹ * (randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω -
          intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω)| ∂P) +
        ∫ ω, |(ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
          (1 / 6 : ℝ) * f'' x| ∂P := by
      have hi1 : Integrable (fun ω ↦ |(ε ^ 2)⁻¹ *
          (randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω -
            intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω)|) P :=
        ((hL_int.sub hA_int).const_mul _).abs
      have hi2 : Integrable (fun ω ↦ |(ε ^ 2)⁻¹ *
          intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω - (1 / 6 : ℝ) * f'' x|) P :=
        ((hA_int.const_mul _).sub (integrable_const _)).abs
      have hi0 : Integrable (fun ω ↦ |(ε ^ 2)⁻¹ *
          randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω - (1 / 6 : ℝ) * f'' x|) P :=
        ((hL_int.const_mul _).sub (integrable_const _)).abs
      rw [← integral_add hi1 hi2]
      refine integral_mono hi0 (hi1.add hi2) fun ω ↦ ?_
      rw [mul_sub]
      exact abs_sub_le _ _ _
    calc ∫ ω, |(ε ^ 2)⁻¹ * randomGraphLaplacianEps (fun j : Fin n ↦ X j) ε f x ω -
            (1 / 6 : ℝ) * f'' x| ∂P
        ≤ M₁ * (√((n : ℝ) * ε ^ 3))⁻¹ + C₁ * (n : ℝ) ^ (-(α / (3 + 2 * α))) :=
          htri.trans (add_le_add hdiff_bd happrox_bd)
      _ = (C₁ + M₁) * (n : ℝ) ^ (-(α / (3 + 2 * α))) := by rw [hε_rt]; ring
      _ ≤ C * (n : ℝ) ^ (-(α / (3 + 2 * α))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pos.le
  · have hn_mem : n ∈ Finset.Ico 1 N₀ := Finset.mem_Ico.mpr ⟨hn, not_le.mp hn_ge⟩
    have ha_nn : ∀ k ∈ Finset.Ico 1 N₀, 0 ≤ a k := fun k _ ↦
      div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    exact (div_le_iff₀ hr_pos).mp ((Finset.single_le_sum ha_nn hn_mem).trans (le_max_right _ _))

end RandomLaplacianCorollary

end Papers.arxiv_2406_19510

end
