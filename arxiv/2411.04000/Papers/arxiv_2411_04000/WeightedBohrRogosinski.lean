module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "The
   Bohr radius for operator valued functions on simply connected domain", arXiv:2411.04000 (v1),
   https://arxiv.org/abs/2411.04000v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachHolomorphic.Analyticity
public import PaperLib.Analysis.BanachHolomorphic.Schwarz
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2411_04000.WeightSequences

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Operator-Valued Weighted Bohr--Rogosinski Inequalities for Weight Sequences

This module formalizes under standard Lean axioms the Schwarz mappings of order $m$ and the
operator-valued weighted Bohr--Rogosinski inequality with minimal-root optimality and sharpness
from Subsection 2.2 of Ahammed and Ahamed, *The Bohr radius for operator valued functions on
simply connected domain* (`arXiv:2411.04000v1`). Concrete specializations and errata witnesses are
formalized in `Papers.arxiv_2411_04000.WeightedBohrCorollaries`.

## Main declarations

- `Papers.arxiv_2411_04000.IsSchwarzMapOfOrder`,
  `Papers.arxiv_2411_04000.norm_maclaurin_le_one_sub_sq_of_scalar_zero`,
  `Papers.arxiv_2411_04000.bohr_rogosinski_weighted_le`,
  `Papers.arxiv_2411_04000.bohr_rogosinski_weighted_le_of_root`,
  `Papers.arxiv_2411_04000.exists_bohr_rogosinski_weighted_gt`: Schwarz mappings of order $m$ on
  the open unit disk, the operator Wiener coefficient bound for scalar-initial contractions, and
  the sharp operator-valued weighted Bohr--Rogosinski inequality on complex Hilbert spaces.
- `Papers.arxiv_2411_04000.differentiableOn_moebiusOp`,
  `Papers.arxiv_2411_04000.norm_moebiusOp_le_one`,
  `Papers.arxiv_2411_04000.norm_maclaurin_moebiusOp`,
  `Papers.arxiv_2411_04000.norm_maclaurin_le_one_of_bounded`: Möbius contraction bounds and
  Maclaurin coefficient estimates.

## Source correspondence

- `\label{Eq-2.7}` and `\label{BS-thm-5.1}` (`main.tex` lines 514--541, 798--863):
  `IsSchwarzMapOfOrder`, `IsSchwarzMapOfOrder.norm_le_pow`,
  `norm_maclaurin_le_one_sub_sq_of_scalar_zero`, `bohr_rogosinski_weighted_le`,
  `bohr_rogosinski_weighted_le_of_root`, `exists_bohr_rogosinski_weighted_gt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Metric Set
open scoped BigOperators InnerProductSpace NNReal Ring Topology

namespace Papers.arxiv_2411_04000

/-! ### Part 1: Schwarz mappings of order $m$ and operator Wiener bound -/

section SchwarzAndBohrRogosinski

/-- A map `ω : ℂ → ℂ` is a Schwarz mapping of order `m` on the open unit disk if it is complex
differentiable on `Metric.ball 0 1`, maps `Metric.ball 0 1` into `Metric.ball 0 1`, fixes `0`, and
satisfies `iteratedDeriv j ω 0 = 0` for all `j < m`. -/
def IsSchwarzMapOfOrder (m : ℕ) (ω : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ω (Metric.ball 0 1) ∧
    Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) ∧
    ω 0 = 0 ∧
    ∀ j < m, iteratedDeriv j ω 0 = 0

/-- Definitional unfolding of `IsSchwarzMapOfOrder`. -/
theorem isSchwarzMapOfOrder_def (m : ℕ) (ω : ℂ → ℂ) :
    IsSchwarzMapOfOrder m ω =
      (DifferentiableOn ℂ ω (Metric.ball 0 1) ∧
        Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) ∧
        ω 0 = 0 ∧
        ∀ j < m, iteratedDeriv j ω 0 = 0) :=
  rfl

@[simp, grind =]
theorem isSchwarzMapOfOrder_iff (m : ℕ) (ω : ℂ → ℂ) :
    IsSchwarzMapOfOrder m ω ↔
      DifferentiableOn ℂ ω (Metric.ball 0 1) ∧
        Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) ∧
        ω 0 = 0 ∧
        ∀ j < m, iteratedDeriv j ω 0 = 0 :=
  Iff.rfl

/-- Every `IsSchwarzMapOfOrder m ω` is a `Complex.IsBanachSchwarzMap`. -/
theorem IsSchwarzMapOfOrder.isBanachSchwarzMap {m : ℕ} {ω : ℂ → ℂ}
    (hω : IsSchwarzMapOfOrder m ω) : Complex.IsBanachSchwarzMap ω :=
  ⟨hω.1, hω.2.1, hω.2.2.1⟩

/-- Every `Complex.IsBanachSchwarzMap` on `ℂ` with `Complex.HasZeroOrderAt ω m` satisfies
`IsSchwarzMapOfOrder m ω`. -/
theorem IsSchwarzMapOfOrder.of_isBanachSchwarzMap_hasZeroOrderAt {m : ℕ} {ω : ℂ → ℂ}
    (hω : Complex.IsBanachSchwarzMap ω) (hord : Complex.HasZeroOrderAt ω m) :
    IsSchwarzMapOfOrder m ω := by
  refine ⟨hω.differentiableOn, hω.mapsTo, hω.map_zero, fun j hj ↦ ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, ((Complex.hasZeroOrderAt_iff ω m).mp hord).1 j hj]
  rfl

/-- For `1 ≤ m`, the monomial `z ↦ z ^ m` is a Schwarz mapping of order `m`. -/
theorem isSchwarzMapOfOrder_pow {m : ℕ} (hm : 1 ≤ m) :
    IsSchwarzMapOfOrder m (fun z : ℂ ↦ z ^ m) := by
  refine ⟨(differentiable_pow m).differentiableOn, fun z hz ↦ ?_, zero_pow (by omega),
    fun j hj ↦ ?_⟩
  · rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  · rw [iteratedDeriv_fun_pow_zero, ite_eq_right hj.ne, Nat.cast_zero]

/-- Higher-order Schwarz estimate: if `IsSchwarzMapOfOrder m ω`, then `‖ω z‖ ≤ ‖z‖ ^ m` for every
`z ∈ Metric.ball 0 1`. -/
theorem IsSchwarzMapOfOrder.norm_le_pow {m : ℕ} {ω : ℂ → ℂ} (hω : IsSchwarzMapOfOrder m ω)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖ω z‖ ≤ ‖z‖ ^ m := by
  refine Complex.norm_le_norm_pow_of_iteratedFDeriv_eq_zero hω.1
    (hω.2.1.mono_right Metric.ball_subset_closedBall) m (fun j hj ↦ ?_) hz
  ext
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hω.2.2.2 j hj, smul_zero, zero_apply]

private lemma scalar_moebius_op_norm_le_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a₀ : ℂ} (ha₀ : ‖a₀‖ < 1) {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    IsUnit ((1 : H →L[ℂ] H) - starRingEnd ℂ a₀ • T) ∧
      ‖(T - a₀ • (1 : H →L[ℂ] H)) * ((1 : H →L[ℂ] H) - starRingEnd ℂ a₀ • T)⁻¹ʳ‖ ≤ 1 := by
  have hlt : ‖starRingEnd ℂ a₀ • T‖ < 1 := by
    rw [norm_smul, Complex.norm_conj]
    calc ‖a₀‖ * ‖T‖ ≤ ‖a₀‖ * 1 := mul_le_mul_of_nonneg_left hT (norm_nonneg _)
      _ = ‖a₀‖ := mul_one _
      _ < 1 := ha₀
  have hu : IsUnit ((1 : H →L[ℂ] H) - starRingEnd ℂ a₀ • T) := isUnit_one_sub_of_norm_lt_one hlt
  refine ⟨hu, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_⟩
  let y : H := (((1 : H →L[ℂ] H) - starRingEnd ℂ a₀ • T)⁻¹ʳ) x
  have hy : ((1 : H →L[ℂ] H) - starRingEnd ℂ a₀ • T) y = x := by
    change (((1 : H →L[ℂ] H) - starRingEnd ℂ a₀ • T) *
      ((1 : H →L[ℂ] H) - starRingEnd ℂ a₀ • T)⁻¹ʳ) x = x
    rw [Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  have happ : ((T - a₀ • (1 : H →L[ℂ] H)) * ((1 : H →L[ℂ] H) - starRingEnd ℂ a₀ • T)⁻¹ʳ) x =
      (T - a₀ • (1 : H →L[ℂ] H)) y := rfl
  rw [happ, one_mul]
  have hTy : ‖T y‖ ≤ ‖y‖ := by
    calc ‖T y‖ ≤ ‖T‖ * ‖y‖ := T.le_opNorm y
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg y)
      _ = ‖y‖ := one_mul _
  have hsq : ‖(T - a₀ • (1 : H →L[ℂ] H)) y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← hy]
    change ‖T y - a₀ • y‖ ^ 2 ≤ ‖y - starRingEnd ℂ a₀ • T y‖ ^ 2
    rw [@norm_sub_sq ℂ, @norm_sub_sq ℂ]
    simp only [norm_smul, Complex.norm_conj]
    have hinner : ⟪y, starRingEnd ℂ a₀ • T y⟫_ℂ = starRingEnd ℂ ⟪T y, a₀ • y⟫_ℂ := by
      rw [inner_smul_right, inner_smul_right, ← inner_conj_symm (T y) y, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    have hre : (⟪y, starRingEnd ℂ a₀ • T y⟫_ℂ).re = (⟪T y, a₀ • y⟫_ℂ).re := by
      rw [hinner, Complex.conj_re]
    have h1a : 0 ≤ 1 - ‖a₀‖ ^ 2 := by nlinarith [norm_nonneg a₀]
    have h1y : 0 ≤ ‖y‖ ^ 2 - ‖T y‖ ^ 2 := by nlinarith [norm_nonneg (T y)]
    have hmul_nn : 0 ≤ (1 - ‖a₀‖ ^ 2) * (‖y‖ ^ 2 - ‖T y‖ ^ 2) := mul_nonneg h1a h1y
    change ‖T y‖ ^ 2 - 2 * (⟪T y, a₀ • y⟫_ℂ).re + (‖a₀‖ * ‖y‖) ^ 2 ≤
      ‖y‖ ^ 2 - 2 * (⟪y, starRingEnd ℂ a₀ • T y⟫_ℂ).re + (‖a₀‖ * ‖T y‖) ^ 2
    rw [hre]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma cauchy_norm_iteratedDeriv_div_factorial_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {g : ℂ → F} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1) (n : ℕ) :
    ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n g 0‖ ≤ 1 := by
  have htend : Tendsto (fun r : ℝ ↦ (r ^ n)⁻¹) (𝓝[<] 1) (𝓝 1) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ (r ^ n)⁻¹) 1 :=
      (continuousAt_id.pow n).inv₀ (by norm_num)
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa using ht
  have hr_ev : ∀ᶠ r : ℝ in 𝓝[<] 1,
      ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n g 0‖ ≤ (r ^ n)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
    let r₀ : ℝ≥0 := ⟨r, hr0.le⟩
    have hr₀_pos : 0 < r₀ := hr0
    have hg_cl : DifferentiableOn ℂ g (Metric.closedBall 0 (r₀ : ℝ)) :=
      hg.mono (Metric.closedBall_subset_ball hr1)
    have hfps := hg_cl.hasFPowerSeriesOnBall hr₀_pos
    have hfac := hfps.factorial_smul 1 n
    have hterm_eq : (n.factorial : ℂ)⁻¹ • iteratedDeriv n g 0 =
        cauchyPowerSeries g 0 (r₀ : ℝ≥0) n (fun _ ↦ 1) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, ← hfac, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)), one_smul]
    rw [hterm_eq]
    have hcauchy := norm_cauchyPowerSeries_le g 0 r₀ n
    have hint : (∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap 0 r₀ θ)‖) ≤
        ∫ _ : ℝ in 0..2 * Real.pi, (1 : ℝ) :=
      intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((hg_cl.continuousOn.comp_continuous (continuous_circleMap 0 r₀) fun θ ↦
          Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 r₀.2 θ)).norm.intervalIntegrable
          _ _) intervalIntegrable_const fun θ _ ↦
        hbound _ (Metric.closedBall_subset_ball hr1
          (Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 r₀.2 θ)))
    have hconst_int : (2 * Real.pi)⁻¹ * ∫ _ : ℝ in 0..2 * Real.pi, (1 : ℝ) = 1 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        inv_mul_cancel₀ Real.two_pi_pos.ne']
    have hρ_abs : |(r₀ : ℝ)|⁻¹ ^ n = (r ^ n)⁻¹ := by
      change |r|⁻¹ ^ n = (r ^ n)⁻¹
      rw [abs_of_pos hr0, inv_pow]
    calc ‖cauchyPowerSeries g 0 (r₀ : ℝ≥0) n (fun _ ↦ 1)‖
        ≤ ‖cauchyPowerSeries g 0 (r₀ : ℝ≥0) n‖ * ∏ _ : Fin n, ‖(1 : ℂ)‖ :=
          (cauchyPowerSeries g 0 (r₀ : ℝ≥0) n).le_opNorm _
      _ = ‖cauchyPowerSeries g 0 (r₀ : ℝ≥0) n‖ := by simp
      _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap 0 r₀ θ)‖) *
            |(r₀ : ℝ)|⁻¹ ^ n := hcauchy
      _ ≤ ((2 * Real.pi)⁻¹ * ∫ _ : ℝ in 0..2 * Real.pi, (1 : ℝ)) * |(r₀ : ℝ)|⁻¹ ^ n := by
          gcongr
      _ = (r ^ n)⁻¹ := by rw [hconst_int, one_mul, hρ_abs]
  exact ge_of_tendsto htend hr_ev

private lemma iteratedDeriv_comp_const_mul_banach
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} (c : ℂ) (n : ℕ) (hcd : ContDiff ℂ n f) :
    iteratedDeriv n (fun w : ℂ ↦ f (c * w)) 0 = c ^ n • iteratedDeriv n f 0 := by
  have h := congrFun (iteratedDeriv_comp_const_smul hcd c) 0
  simpa only [mul_zero] using h

/-- Operator Wiener coefficient inequality for scalar-at-origin contractions on a complex Hilbert
space: if `f : ℂ → H →L[ℂ] H` is holomorphic on `Metric.ball 0 1` with `‖f z‖ ≤ 1` on
`Metric.ball 0 1` and `f 0 = a₀ • 1` with `‖a₀‖ ≤ 1`, then for every `1 ≤ n`,
`‖(n!)⁻¹ • iteratedDeriv n f 0‖ ≤ 1 - ‖a₀‖ ^ 2`. -/
theorem norm_maclaurin_le_one_sub_sq_of_scalar_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_le : ‖a₀‖ ≤ 1) (hf0 : f 0 = a₀ • (1 : H →L[ℂ] H)) {n : ℕ} (hn : 1 ≤ n) :
    ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0‖ ≤ 1 - ‖a₀‖ ^ 2 := by
  have hn_ne : n ≠ 0 := by omega
  rcases subsingleton_or_nontrivial H with _ | _
  · have hzero : (n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0 = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    nlinarith [norm_nonneg a₀]
  rcases ha₀_le.eq_or_lt with ha₀_eq | ha₀
  · have hfa : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = a₀ • (1 : H →L[ℂ] H) := by
      intro z hz
      ext u
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · let φ : ℂ → ℂ := fun w ↦ ⟪u, f w u⟫_ℂ
        have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) := by
          intro w hw
          have hfw := (hf w hw).clm_apply (differentiableWithinAt_const u)
          change DifferentiableWithinAt ℂ ((innerSL ℂ u) ∘ fun w ↦ f w u) (Metric.ball 0 1) w
          exact (innerSL ℂ u).differentiableAt.comp_differentiableWithinAt w hfw
        have hφ_bound : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖φ w‖ ≤ ‖u‖ ^ 2 := fun w hw ↦ by
          calc ‖⟪u, f w u⟫_ℂ‖ ≤ ‖u‖ * ‖f w u‖ := norm_inner_le_norm u _
            _ ≤ ‖u‖ * (‖f w‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left ((f w).le_opNorm u) (norm_nonneg _)
            _ ≤ ‖u‖ * (1 * ‖u‖) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hbound w hw) (norm_nonneg _)) (norm_nonneg _)
            _ = ‖u‖ ^ 2 := by ring
        have hφ0 : ‖φ 0‖ = ‖u‖ ^ 2 := by
          dsimp [φ]
          rw [hf0, smul_apply, one_apply_eq_self, inner_smul_right,
            inner_self_eq_norm_sq_to_K, norm_mul, ha₀_eq, one_mul]
          simp
        let ψ : ℂ → ℂ := fun w ↦ φ w / ((‖u‖ ^ 2 : ℝ) : ℂ)
        have hu2_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
        have hu2_ne : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu2_pos.ne'
        have hψ_const := Complex.eq_const_of_norm_eq_one_on_ball (hφ_diff.div_const _)
          (fun w hw ↦ by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu2_pos.le]
            exact (div_le_one hu2_pos).mpr (hφ_bound w hw))
          (by
            rw [norm_div, hφ0, Complex.norm_real, Real.norm_of_nonneg hu2_pos.le,
              div_self hu2_pos.ne'])
        have heq_φ := congrArg (fun c : ℂ ↦ c * ((‖u‖ ^ 2 : ℝ) : ℂ)) (hψ_const hz)
        dsimp [ψ] at heq_φ
        rw [div_mul_cancel₀ _ hu2_ne, div_mul_cancel₀ _ hu2_ne] at heq_φ
        have hφ0_val : φ 0 = a₀ * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
          dsimp [φ]
          rw [hf0, smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K]
          push_cast; rfl
        have hinner : ⟪u, f z u⟫_ℂ = a₀ * ((‖u‖ ^ 2 : ℝ) : ℂ) := heq_φ.trans hφ0_val
        have hdiff_sq : ‖f z u - a₀ • u‖ ^ 2 ≤ 0 := by
          rw [@norm_sub_sq ℂ]
          have hre1 : (⟪f z u, a₀ • u⟫_ℂ).re = ‖u‖ ^ 2 := by
            rw [inner_smul_right, ← inner_conj_symm (f z u) u]
            have hconj_eq : ⟪u, f z u⟫_ℂ = a₀ * ((‖u‖ ^ 2 : ℝ) : ℂ) := hinner
            have heq_re : (a₀ * starRingEnd ℂ ⟪u, f z u⟫_ℂ).re =
                (a₀ * starRingEnd ℂ (a₀ * ((‖u‖ ^ 2 : ℝ) : ℂ))).re := by
              rw [hconj_eq]
            rw [heq_re]
            have hconj : starRingEnd ℂ a₀ * a₀ = ((‖a₀‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.conj_mul', Complex.ofReal_pow]
            calc (a₀ * starRingEnd ℂ (a₀ * ((‖u‖ ^ 2 : ℝ) : ℂ))).re
                = ((a₀ * starRingEnd ℂ a₀) * ((‖u‖ ^ 2 : ℝ) : ℂ)).re := by
                  simp [map_mul]; ring_nf
              _ = (((‖a₀‖ ^ 2 : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ)).re := by
                  rw [mul_comm a₀ (starRingEnd ℂ a₀), hconj]
              _ = ‖a₀‖ ^ 2 * ‖u‖ ^ 2 := by norm_cast
              _ = ‖u‖ ^ 2 := by rw [ha₀_eq, one_pow, one_mul]
          have hfzu : ‖f z u‖ ≤ ‖u‖ := by
            calc ‖f z u‖ ≤ ‖f z‖ * ‖u‖ := (f z).le_opNorm u
              _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (hbound z hz) (norm_nonneg u)
              _ = ‖u‖ := one_mul _
          have ha0u : ‖a₀ • u‖ = ‖u‖ := by rw [norm_smul, ha₀_eq, one_mul]
          change ‖f z u‖ ^ 2 - 2 * (⟪f z u, a₀ • u⟫_ℂ).re + ‖a₀ • u‖ ^ 2 ≤ 0
          rw [hre1, ha0u]
          nlinarith [norm_nonneg (f z u)]
        have h0_eq : f z u - a₀ • u = 0 := norm_le_zero_iff.mp <| by
          by_contra hpos
          push Not at hpos
          linarith [sq_pos_of_pos hpos]
        simpa [sub_eq_zero] using h0_eq
    have hev : f =ᶠ[𝓝 0] fun _ ↦ a₀ • (1 : H →L[ℂ] H) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) hfa
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_const, ite_eq_right hn_ne, smul_zero, norm_zero,
      ha₀_eq, one_pow, sub_self]
  · have hzeta_prim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
      Complex.isPrimitiveRoot_exp n hn_ne
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hζ_norm (k : ℕ) : ‖ζ ^ k‖ = 1 := by
      rw [norm_pow]
      have hnorm1 : ‖ζ‖ = 1 := by
        dsimp [ζ]
        rw [show (2 * Real.pi * Complex.I / n : ℂ) = (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hnorm1, one_pow]
    let g : ℂ → H →L[ℂ] H := fun z ↦ (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, f (ζ ^ k * z)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
      intro z hz
      have hsum : DifferentiableWithinAt ℂ (fun w ↦ ∑ k ∈ Finset.range n, f (ζ ^ k * w))
          (Metric.ball 0 1) z := by
        refine DifferentiableWithinAt.fun_sum fun k _ ↦ ?_
        refine (hf (ζ ^ k * z) (by simpa [mem_ball_zero_iff, norm_mul, hζ_norm k] using hz)).comp
          z ((differentiableAt_const _).mul differentiableAt_id).differentiableWithinAt
          (fun w hw ↦ by simpa [mem_ball_zero_iff, norm_mul, hζ_norm k] using hw)
      exact hsum.const_smul (n : ℂ)⁻¹
    have hg_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
      dsimp [g]
      have hinv : ‖(n : ℂ)⁻¹‖ = (n : ℝ)⁻¹ := by simp
      rw [norm_smul, hinv]
      calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, f (ζ ^ k * z)‖
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖f (ζ ^ k * z)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hbound _ ?_)
              (by positivity)
            simpa [mem_ball_zero_iff, norm_mul, hζ_norm k] using hz
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn_ne)]
    have hg0 : g 0 = a₀ • (1 : H →L[ℂ] H) := by
      dsimp [g]
      simp_rw [mul_zero, hf0]
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn_ne), one_smul]
    have hcd_f_ball : ContDiffOn ℂ ⊤ f (Metric.ball 0 1) :=
      (hf.contDiffOn_of_completeSpace Metric.isOpen_ball).of_le le_top
    have hcd_f0 : ∀ j : ℕ, ContDiffAt ℂ j f 0 := fun j ↦
      (hcd_f_ball.contDiffAt (Metric.ball_mem_nhds 0 one_pos)).of_le le_top
    have hderiv_g : ∀ j : ℕ, j ≤ n →
        iteratedDeriv j g 0 = if j = 0 then g 0 else if j = n then iteratedDeriv n f 0 else 0 := by
      intro j _
      have hcd_term : ∀ k ∈ Finset.range n, ContDiffAt ℂ j (fun w : ℂ ↦ f (ζ ^ k * w)) 0 := by
        intro k _
        have hmul_cd : ContDiffAt ℂ j (fun w : ℂ ↦ ζ ^ k * w) 0 :=
          contDiffAt_const.mul contDiffAt_id
        have hcd_f_at : ContDiffAt ℂ j f (ζ ^ k * 0) := by simpa only [mul_zero] using hcd_f0 j
        exact hcd_f_at.comp 0 hmul_cd
      have hiter_sum : iteratedDeriv j g 0 =
          (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, iteratedDeriv j (fun w : ℂ ↦ f (ζ ^ k * w)) 0 := by
        change iteratedDeriv j ((n : ℂ)⁻¹ • fun w ↦ ∑ k ∈ Finset.range n, f (ζ ^ k * w)) 0 = _
        have hsum_cd : ContDiffAt ℂ j (fun w ↦ ∑ k ∈ Finset.range n, f (ζ ^ k * w)) 0 :=
          ContDiffAt.sum hcd_term
        rw [iteratedDeriv_const_smul hsum_cd, iteratedDeriv_fun_sum (fun k hk ↦ hcd_term k hk)]
      have hiter_k : ∀ k : ℕ,
          iteratedDeriv j (fun w : ℂ ↦ f (ζ ^ k * w)) 0 = (ζ ^ k) ^ j • iteratedDeriv j f 0 := by
        intro k
        have hmaps : Set.MapsTo (ζ ^ k * ·) (Metric.ball 0 1) (Metric.ball 0 1) :=
          fun w hw ↦ by simpa [mem_ball_zero_iff, norm_mul, hζ_norm k] using hw
        have hcd_ball_j : ContDiffOn ℂ j f (Metric.ball 0 1) := hcd_f_ball.of_le le_top
        have hw := iteratedDerivWithin_comp_const_smul (Metric.mem_ball_self zero_lt_one)
          Metric.isOpen_ball.uniqueDiffOn hcd_ball_j (ζ ^ k) hmaps
        have hmul_cd : ContDiffAt ℂ j (fun w : ℂ ↦ ζ ^ k * w) 0 :=
          contDiffAt_const.mul contDiffAt_id
        have hcd_f_at : ContDiffAt ℂ j f (ζ ^ k * 0) := by simpa only [mul_zero] using hcd_f0 j
        have hcd_comp : ContDiffAt ℂ j (fun w : ℂ ↦ f (ζ ^ k * w)) 0 :=
          hcd_f_at.comp 0 hmul_cd
        have h0_mem : ζ ^ k * 0 ∈ Metric.ball (0 : ℂ) 1 := by
          simp [mul_zero]
        rw [iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
            ((hcd_f_ball.contDiffAt (Metric.isOpen_ball.mem_nhds h0_mem)).of_le le_top) h0_mem,
          iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn hcd_comp
            (Metric.mem_ball_self zero_lt_one), mul_zero] at hw
        exact hw
      rw [hiter_sum]
      simp_rw [hiter_k, ← Finset.sum_smul]
      have hpow_comm : ∀ k : ℕ, (ζ ^ k) ^ j = (ζ ^ j) ^ k := fun k ↦ by
        rw [← pow_mul, ← pow_mul, mul_comm]
      simp_rw [hpow_comm]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [ite_true, hg0, pow_zero, iteratedDeriv_zero, hf0, smul_smul]
        have hsum_one : ∑ _ ∈ Finset.range n, (1 : ℂ) = (n : ℂ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        simp_rw [one_pow]
        rw [hsum_one, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn_ne), one_mul]
      · rcases eq_or_ne j n with rfl | hjn
        · rw [ite_eq_right hj0, ite_eq_left rfl]
          have hζj : ζ ^ j = 1 := hzeta_prim.pow_eq_one
          simp only [hζj, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
            smul_smul]
          rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hj0), one_smul]
        · rw [ite_eq_right hj0, ite_eq_right hjn]
          have hζj_ne : ζ ^ j ≠ 1 := by
            intro heq
            have hdvd : n ∣ j := hzeta_prim.dvd_of_pow_eq_one j heq
            have hle : n ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hdvd
            omega
          have hgeom_sum : ∑ k ∈ Finset.range n, (ζ ^ j) ^ k = 0 := by
            rw [geom_sum_eq hζj_ne]
            have hpow : (ζ ^ j) ^ n = 1 := by
              rw [← pow_mul, mul_comm, pow_mul, hzeta_prim.pow_eq_one, one_pow]
            rw [hpow, sub_self, zero_div]
          rw [hgeom_sum, zero_smul, smul_zero]
    let D : ℂ → H →L[ℂ] H := fun z ↦ (1 : H →L[ℂ] H) - starRingEnd ℂ a₀ • g z
    let Ψ : ℂ → H →L[ℂ] H := fun z ↦ (g z - a₀ • (1 : H →L[ℂ] H)) * (D z)⁻¹ʳ
    have hD_unit : ∀ z ∈ Metric.ball (0 : ℂ) 1, IsUnit (D z) := fun z hz ↦
      (scalar_moebius_op_norm_le_one ha₀ (hg_bound z hz)).1
    have hΨ_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Ψ z‖ ≤ 1 := fun z hz ↦
      (scalar_moebius_op_norm_le_one ha₀ (hg_bound z hz)).2
    have hD_diff : DifferentiableOn ℂ D (Metric.ball 0 1) :=
      (differentiableOn_const _).sub ((differentiableOn_const (starRingEnd ℂ a₀)).smul hg_diff)
    have hΨ_diff : DifferentiableOn ℂ Ψ (Metric.ball 0 1) := by
      refine (hg_diff.sub (differentiableOn_const _)).mul ?_
      intro z hz
      exact (differentiableAt_inverse (hD_unit z hz)).comp_differentiableWithinAt z
        (hD_diff z hz)
    have hcauchy := cauchy_norm_iteratedDeriv_div_factorial_le hΨ_diff hΨ_bound n
    have hΨ_mul : ∀ z ∈ Metric.ball (0 : ℂ) 1, Ψ z * D z = g z - a₀ • (1 : H →L[ℂ] H) := by
      intro z hz
      dsimp [Ψ]
      rw [mul_assoc, Ring.inverse_mul_cancel _ (hD_unit z hz), mul_one]
    have hcd_Ψ : ContDiffAt ℂ n Ψ 0 :=
      ((hΨ_diff.contDiffOn_of_completeSpace Metric.isOpen_ball).contDiffAt
        (Metric.ball_mem_nhds 0 one_pos)).of_le le_top
    have hcd_D : ContDiffAt ℂ n D 0 :=
      ((hD_diff.contDiffOn_of_completeSpace Metric.isOpen_ball).contDiffAt
        (Metric.ball_mem_nhds 0 one_pos)).of_le le_top
    have hev_eq : (fun z ↦ Ψ z * D z) =ᶠ[𝓝 0] (fun z ↦ g z - a₀ • (1 : H →L[ℂ] H)) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) hΨ_mul
    have hderiv_mul : iteratedDeriv n (Ψ * D) 0 =
        iteratedDeriv n (fun z ↦ g z - a₀ • (1 : H →L[ℂ] H)) 0 :=
      hev_eq.iteratedDeriv_eq n
    have hderiv_rhs : iteratedDeriv n (fun z ↦ g z - a₀ • (1 : H →L[ℂ] H)) 0 =
        iteratedDeriv n f 0 := by
      have hcd_g : ContDiffAt ℂ n g 0 :=
        ((hg_diff.contDiffOn_of_completeSpace Metric.isOpen_ball).contDiffAt
          (Metric.ball_mem_nhds 0 one_pos)).of_le le_top
      rw [show (fun z ↦ g z - a₀ • (1 : H →L[ℂ] H)) = g - fun _ ↦ a₀ • (1 : H →L[ℂ] H) from rfl,
        iteratedDeriv_sub hcd_g contDiffAt_const, iteratedDeriv_const, ite_eq_right hn_ne,
        sub_zero, hderiv_g n le_rfl, ite_eq_right hn_ne, ite_eq_left rfl]
    have hΨ_van : ∀ j < n, iteratedDeriv j Ψ 0 = 0 := by
      intro j hj
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        have hjn : (j : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hj.le
        have hcd_Ψj : ContDiffAt ℂ j Ψ 0 := hcd_Ψ.of_le hjn
        have hcd_Dj : ContDiffAt ℂ j D 0 := hcd_D.of_le hjn
        have hcd_gj : ContDiffAt ℂ j g 0 :=
          (((hg_diff.contDiffOn_of_completeSpace Metric.isOpen_ball).contDiffAt
            (Metric.ball_mem_nhds 0 one_pos)).of_le hjn)
        have hleib := iteratedDeriv_mul hcd_Ψj hcd_Dj
        have hev_j : iteratedDeriv j (Ψ * D) 0 =
            iteratedDeriv j (fun z ↦ g z - a₀ • (1 : H →L[ℂ] H)) 0 :=
          hev_eq.iteratedDeriv_eq j
        have hsum_j : iteratedDeriv j (Ψ * D) 0 = iteratedDeriv j Ψ 0 * D 0 := by
          rw [hleib, Finset.sum_eq_single j]
          · simp [Nat.choose_self]
          · intro i hi hne
            have hij : i < j := by
              have := Finset.mem_range.mp hi
              omega
            rw [ih i hij (hij.trans hj), mul_zero, zero_mul]
          · intro hnot
            exact absurd (Finset.self_mem_range_succ j) hnot
        have hrhs_j : iteratedDeriv j (fun z ↦ g z - a₀ • (1 : H →L[ℂ] H)) 0 = 0 := by
          rw [show (fun z ↦ g z - a₀ • (1 : H →L[ℂ] H)) = g - fun _ ↦ a₀ • (1 : H →L[ℂ] H) from
            rfl, iteratedDeriv_sub hcd_gj contDiffAt_const, hderiv_g j hj.le, iteratedDeriv_const]
          rcases eq_or_ne j 0 with rfl | hj0
          · simp [hg0]
          · simp [hj0, hj.ne]
        have heq_mul : iteratedDeriv j Ψ 0 * D 0 = 0 := by
          rw [← hsum_j, hev_j, hrhs_j]
        exact (hD_unit 0 (Metric.mem_ball_self zero_lt_one)).mul_left_eq_zero.mp heq_mul
    have hleib_n := iteratedDeriv_mul hcd_Ψ hcd_D
    have hsum_n : iteratedDeriv n (Ψ * D) 0 = iteratedDeriv n Ψ 0 * D 0 := by
      rw [hleib_n, Finset.sum_eq_single n]
      · simp [Nat.choose_self]
      · intro i hi hne
        have hin : i < n := by
          have := Finset.mem_range.mp hi
          omega
        rw [hΨ_van i hin, mul_zero, zero_mul]
      · intro hnot
        exact absurd (Finset.self_mem_range_succ n) hnot
    have hD0 : D 0 = ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
      ext u
      simp only [D, hg0, sub_apply, smul_apply, one_apply_eq_self, smul_smul]
      have hconj : starRingEnd ℂ a₀ * a₀ = ((‖a₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [hconj, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    have hrel : ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) • iteratedDeriv n Ψ 0 = iteratedDeriv n f 0 := by
      have heq_n : iteratedDeriv n Ψ 0 * D 0 = iteratedDeriv n f 0 := by
        rw [← hsum_n, hderiv_mul, hderiv_rhs]
      rw [hD0, mul_smul_comm, mul_one] at heq_n
      exact heq_n
    have h1a_pos : 0 < 1 - ‖a₀‖ ^ 2 := by nlinarith [norm_nonneg a₀]
    have hnorm_eq : ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0‖ =
        (1 - ‖a₀‖ ^ 2) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n Ψ 0‖ := by
      rw [← hrel, smul_comm, norm_smul, Complex.norm_real, Real.norm_of_nonneg h1a_pos.le]
    rw [hnorm_eq]
    calc (1 - ‖a₀‖ ^ 2) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n Ψ 0‖
        ≤ (1 - ‖a₀‖ ^ 2) * 1 := mul_le_mul_of_nonneg_left hcauchy h1a_pos.le
      _ = 1 - ‖a₀‖ ^ 2 := mul_one _

end SchwarzAndBohrRogosinski

/-! ### Part 2: Operator-valued weighted Bohr--Rogosinski inequality and sharpness -/

section WeightedBohrRogosinski

private lemma rpow_add_div_one_add_mul_sub_one_add_le
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {C Φ : ℝ} (hC0 : 0 ≤ C) (hΦ0 : 0 ≤ Φ)
    (hcond : 2 * Φ ≤ p * ((1 - s) / (1 + s)) * C) :
    ((a + s) / (1 + a * s)) ^ p * C + (1 - a ^ 2) * Φ ≤ C := by
  have h1s_pos : 0 < 1 + s := by positivity
  have h1as_pos : 0 < 1 + a * s := by positivity
  rcases eq_or_lt_of_le ha1 with rfl | _
  · have hq : (1 + s) / (1 + 1 * s) = 1 := by field_simp [h1s_pos.ne']
    rw [hq, Real.one_rpow, one_pow, sub_self, zero_mul, add_zero, one_mul]
  let g : ℝ → ℝ := fun x ↦ ((x + s) / (1 + x * s)) ^ p
  have hg1 : g 1 = 1 := by
    dsimp [g]
    rw [one_mul, div_self h1s_pos.ne', Real.one_rpow]
  let T : ℝ → ℝ := fun x ↦ (g x - 1) * C + (1 - x ^ 2) * Φ
  suffices hT : T a ≤ 0 by
    dsimp [T, g] at hT
    linarith
  have hT1 : T 1 = 0 := by dsimp [T]; rw [hg1]; ring
  have hderiv_g : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g
      (p * (1 - s ^ 2) * (x + s) ^ (p - 1) / (1 + x * s) ^ (p + 1)) x := by
    intro x hx
    have hxs_pos : 0 < x + s := by linarith [hx.1]
    have h1xs_pos : 0 < 1 + x * s := by nlinarith [hx.1, hs0]
    have hrat_pos : 0 < (x + s) / (1 + x * s) := div_pos hxs_pos h1xs_pos
    have hnum : HasDerivAt (fun y : ℝ ↦ y + s) 1 x := (hasDerivAt_id x).add_const s
    have hden : HasDerivAt (fun y : ℝ ↦ 1 + y * s) s x := by
      simpa using ((hasDerivAt_id x).mul_const s).const_add 1
    have hq : HasDerivAt (fun y : ℝ ↦ (y + s) / (1 + y * s))
        ((1 - s ^ 2) / (1 + x * s) ^ 2) x := by
      refine (hnum.div hden h1xs_pos.ne').congr_deriv ?_
      ring
    have hrp := (Real.hasDerivAt_rpow_const (p := p) (x := (x + s) / (1 + x * s))
      (Or.inl hrat_pos.ne')).comp x hq
    refine hrp.congr_deriv ?_
    have hrp_split : ((x + s) / (1 + x * s)) ^ (p - 1) =
        (x + s) ^ (p - 1) / (1 + x * s) ^ (p - 1) :=
      Real.div_rpow hxs_pos.le h1xs_pos.le _
    rw [hrp_split]
    have hpow_add : (1 + x * s) ^ (p - 1) * (1 + x * s) ^ 2 = (1 + x * s) ^ (p + 1) := by
      rw [show ((1 + x * s) ^ 2 : ℝ) = (1 + x * s) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_add h1xs_pos]
      congr 1; ring
    rw [← hpow_add]
    have hne1 : (1 + x * s) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos h1xs_pos _).ne'
    have hne2 : (1 + x * s) ^ 2 ≠ 0 := pow_ne_zero 2 h1xs_pos.ne'
    field_simp [hne1, hne2]
  have hderiv_T : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt T
      (p * (1 - s ^ 2) * (x + s) ^ (p - 1) / (1 + x * s) ^ (p + 1) * C - 2 * x * Φ) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ (g y - 1) * C)
        ((p * (1 - s ^ 2) * (x + s) ^ (p - 1) / (1 + x * s) ^ (p + 1)) * C) x :=
      ((hderiv_g x hx).sub_const 1).mul_const C
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) * Φ) (-(2 * x) * Φ) x := by
      simpa using (((hasDerivAt_id x).pow 2).const_sub 1).mul_const Φ
    exact (h1.add h2).congr_deriv (by ring)
  have hT_cont : ContinuousOn T (Set.Icc 0 1) := by
    have hnum_cont : ContinuousOn (fun y : ℝ ↦ (y + s) / (1 + y * s)) (Set.Icc 0 1) := by
      refine ContinuousOn.div (continuous_id.add continuous_const).continuousOn
        (continuous_const.add (continuous_id.mul continuous_const)).continuousOn fun y hy ↦ ?_
      have : 0 < 1 + y * s := by nlinarith [hy.1]
      exact this.ne'
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      ContinuousOn.rpow_const (fun z hz ↦ hnum_cont z hz) (fun _ _ ↦ Or.inr hp.1.le)
    exact ((hg_cont.sub continuousOn_const).mul continuousOn_const).add
      ((continuousOn_const.sub (continuous_pow 2).continuousOn).mul continuousOn_const)
  have hT_mono : MonotoneOn T (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hT_cont
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hderiv_T x hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hderiv_T x hx).deriv]
    have hx_pos : 0 < x := hx.1
    have hx_lt : x < 1 := hx.2
    have hxs_pos : 0 < x + s := by linarith
    have h1xs_pos : 0 < 1 + x * s := by nlinarith [hx_pos, hs0]
    rcases le_or_gt p 1 with hp1 | hp1
    · have hpow_num : (1 + s) ^ (p - 1) ≤ (x + s) ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos hxs_pos (by linarith) (by linarith)
      have hpow_den : (1 + x * s) ^ (p + 1) ≤ (1 + s) ^ (p + 1) :=
        Real.rpow_le_rpow h1xs_pos.le (by nlinarith) (by nlinarith [hp.1])
      have hratio_ge : (1 + s) ^ (p - 1) / (1 + s) ^ (p + 1) ≤
          (x + s) ^ (p - 1) / (1 + x * s) ^ (p + 1) := by
        calc (1 + s) ^ (p - 1) / (1 + s) ^ (p + 1)
            ≤ (x + s) ^ (p - 1) / (1 + s) ^ (p + 1) :=
              div_le_div_of_nonneg_right hpow_num (Real.rpow_nonneg h1s_pos.le _)
          _ ≤ (x + s) ^ (p - 1) / (1 + x * s) ^ (p + 1) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hxs_pos.le _)
                (Real.rpow_pos_of_pos h1xs_pos _) hpow_den
      have h1s_sq : (1 + s) ^ (p + 1) = (1 + s) ^ (p - 1) * (1 + s) ^ 2 := by
        rw [show ((1 + s) ^ 2 : ℝ) = (1 + s) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add h1s_pos]
        congr 1; ring
      have h1s_id : (1 - s ^ 2) * ((1 + s) ^ (p - 1) / (1 + s) ^ (p + 1)) = (1 - s) / (1 + s) := by
        rw [h1s_sq, div_mul_eq_div_div, div_self (Real.rpow_pos_of_pos h1s_pos _).ne', one_div]
        have h1s_ne : 1 + s ≠ 0 := h1s_pos.ne'
        field_simp [h1s_ne]; ring
      have hge1 : p * ((1 - s) / (1 + s)) * C ≤
          p * (1 - s ^ 2) * (x + s) ^ (p - 1) / (1 + x * s) ^ (p + 1) * C := by
        have hp_nn : 0 ≤ p := hp.1.le
        have h1s2_nn : 0 ≤ 1 - s ^ 2 := by nlinarith
        calc p * ((1 - s) / (1 + s)) * C
            = p * ((1 - s ^ 2) * ((1 + s) ^ (p - 1) / (1 + s) ^ (p + 1))) * C := by
              rw [h1s_id]
          _ ≤ p * ((1 - s ^ 2) * ((x + s) ^ (p - 1) / (1 + x * s) ^ (p + 1))) * C := by
              gcongr
          _ = p * (1 - s ^ 2) * (x + s) ^ (p - 1) / (1 + x * s) ^ (p + 1) * C := by ring
      have hxΦ : 2 * x * Φ ≤ 2 * Φ := by nlinarith
      linarith
    · have hrat_ge_x : x ≤ (x + s) / (1 + x * s) := by
        rw [le_div_iff₀ h1xs_pos]
        nlinarith [mul_nonneg (by nlinarith [hx_lt] : 0 ≤ 1 - x ^ 2) hs0]
      have hsec_ge_one : 1 ≤ (1 + s) / (1 + x * s) := by
        rw [one_le_div h1xs_pos]
        nlinarith
      have hfac1 : x ^ (p - 1) ≤ ((x + s) / (1 + x * s)) ^ (p - 1) :=
        Real.rpow_le_rpow hx_pos.le hrat_ge_x (by linarith)
      have hfac2 : (1 : ℝ) ≤ ((1 + s) / (1 + x * s)) ^ 2 := by nlinarith
      have hprod : x ^ (p - 1) ≤
          ((x + s) / (1 + x * s)) ^ (p - 1) * ((1 + s) / (1 + x * s)) ^ 2 := by
        calc x ^ (p - 1) = x ^ (p - 1) * 1 := (mul_one _).symm
          _ ≤ ((x + s) / (1 + x * s)) ^ (p - 1) * ((1 + s) / (1 + x * s)) ^ 2 :=
              mul_le_mul hfac1 hfac2 zero_le_one (Real.rpow_nonneg (by positivity) _)
      have hprod_eq : ((x + s) / (1 + x * s)) ^ (p - 1) * ((1 + s) / (1 + x * s)) ^ 2 =
          (1 + s) ^ 2 * (x + s) ^ (p - 1) / (1 + x * s) ^ (p + 1) := by
        rw [Real.div_rpow hxs_pos.le h1xs_pos.le, div_pow, div_mul_div_comm]
        congr 1
        · ring
        · rw [show ((1 + x * s) ^ 2 : ℝ) = (1 + x * s) ^ (2 : ℝ) by norm_cast,
            ← Real.rpow_add h1xs_pos]
          congr 1; ring
      have hpsi : x ^ (p - 1) * (p * ((1 - s) / (1 + s)) * C) ≤
          p * (1 - s ^ 2) * (x + s) ^ (p - 1) / (1 + x * s) ^ (p + 1) * C := by
        have hid : p * (1 - s ^ 2) * (x + s) ^ (p - 1) / (1 + x * s) ^ (p + 1) * C =
            (p * ((1 - s) / (1 + s)) * C) *
              ((1 + s) ^ 2 * (x + s) ^ (p - 1) / (1 + x * s) ^ (p + 1)) := by
          have h1s_ne : 1 + s ≠ 0 := h1s_pos.ne'
          field_simp [h1s_ne]; ring
        rw [hid, mul_comm (x ^ (p - 1))]
        exact mul_le_mul_of_nonneg_left (hprod.trans_eq hprod_eq) (by positivity)
      have h2x_ge : 2 * x * Φ ≤ x ^ (p - 1) * (2 * Φ) := by
        have hxp : x ≤ x ^ (p - 1) := by
          have hle := Real.rpow_le_rpow_of_exponent_ge hx_pos hx_lt.le
            (by linarith [hp.2] : p - 1 ≤ 1)
          simpa [Real.rpow_one] using hle
        calc 2 * x * Φ = x * (2 * Φ) := by ring
          _ ≤ x ^ (p - 1) * (2 * Φ) := mul_le_mul_of_nonneg_right hxp (by positivity)
      have hxp_nn : 0 ≤ x ^ (p - 1) := Real.rpow_nonneg hx_pos.le _
      have h1' : x ^ (p - 1) * (2 * Φ) ≤ x ^ (p - 1) * (p * ((1 - s) / (1 + s)) * C) :=
        mul_le_mul_of_nonneg_left hcond hxp_nn
      linarith
  exact (hT_mono ⟨ha0, ha1⟩ ⟨zero_le_one, le_rfl⟩ ha1).trans_eq hT1

/-- **Operator-valued weighted Bohr--Rogosinski inequality (pointwise radius form)**:
for `p ∈ (0, 2]`, `m : ℕ`, `1 ≤ N`, non-negative `μ` on `[0, 1)`, Schwarz map `w` of order `m`,
holomorphic contraction `f : ℂ → H →L[ℂ] H` on `Metric.ball 0 1` with `f 0 = a₀ • 1`
(`‖a₀‖ ≤ 1`), and weight sequence `φ ∈ ℱ`, at any `r ∈ [0, 1)` satisfying
`2 * μ r * weightTailSum φ N r ≤ p * ((1 - r ^ m) / (1 + r ^ m)) * φ 0 r`, we have for every `z`
with `‖z‖ = r`:
`‖f (w z)‖ ^ p * φ 0 r + μ r * ∑' k, ‖((N + k)!)⁻¹ • f^{(N+k)}(0)‖ * φ (N + k) r ≤ φ 0 r`. -/
theorem bohr_rogosinski_weighted_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) (m : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {μ : ℝ → ℝ} (hμ_nn : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ r)
    {w : ℂ → ℂ} (hw : IsSchwarzMapOfOrder m w)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_le : ‖a₀‖ ≤ 1) (hf0 : f 0 = a₀ • (1 : H →L[ℂ] H))
    {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hcond : 2 * μ r * weightTailSum φ N r ≤ p * ((1 - r ^ m) / (1 + r ^ m)) * φ 0 r)
    {z : ℂ} (hz : ‖z‖ = r) :
    ‖f (w z)‖ ^ p * φ 0 r +
      μ r * ∑' k : ℕ,
        ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * φ (N + k) r ≤ φ 0 r := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz]; exact hr.2
  have hwz_ball : w z ∈ Metric.ball (0 : ℂ) 1 := hw.2.1 hz_ball
  have hφ0_nn : 0 ≤ φ 0 r := hφ.nonneg 0 hr
  have hμ_r : 0 ≤ μ r := hμ_nn r hr
  have hcoeff : ∀ k : ℕ,
      ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * φ (N + k) r ≤
        (1 - ‖a₀‖ ^ 2) * φ (N + k) r := fun k ↦
    mul_le_mul_of_nonneg_right
      (norm_maclaurin_le_one_sub_sq_of_scalar_zero hf hbound ha₀_le hf0 (by omega))
      (hφ.nonneg (N + k) hr)
  have htail_sum : Summable (fun k : ℕ ↦ φ (N + k) r) :=
    (hφ.shift N).summable hr
  have hseries_sum : Summable (fun k : ℕ ↦
      ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * φ (N + k) r) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (norm_nonneg _) (hφ.nonneg (N + k) hr))
      hcoeff (htail_sum.mul_left _)
  have hseries_le :
      (∑' k : ℕ, ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * φ (N + k) r) ≤
        (1 - ‖a₀‖ ^ 2) * weightTailSum φ N r := by
    rw [weightTailSum_def, ← tsum_mul_left]
    exact hseries_sum.tsum_le_tsum hcoeff (htail_sum.mul_left _)
  have hstep1 : ‖f (w z)‖ ^ p * φ 0 r +
      μ r * ∑' k : ℕ, ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * φ (N + k) r ≤
      ‖f (w z)‖ ^ p * φ 0 r + (1 - ‖a₀‖ ^ 2) * (μ r * weightTailSum φ N r) := by
    have hmul := mul_le_mul_of_nonneg_left hseries_le hμ_r
    linarith
  cases m with
  | zero =>
    simp only [pow_zero, sub_self, zero_div, mul_zero, zero_mul] at hcond
    have hterm_zero : (1 - ‖a₀‖ ^ 2) * (μ r * weightTailSum φ N r) = 0 := by
      have hprod_le : μ r * weightTailSum φ N r ≤ 0 := by linarith
      have hprod_nn : 0 ≤ μ r * weightTailSum φ N r :=
        mul_nonneg hμ_r (hφ.weightTailSum_nonneg N hr)
      rw [le_antisymm hprod_le hprod_nn, mul_zero]
    have hfz_pow : ‖f (w z)‖ ^ p ≤ 1 := Real.rpow_le_one (norm_nonneg _)
      (hbound _ hwz_ball) hp.1.le
    calc ‖f (w z)‖ ^ p * φ 0 r +
          μ r * ∑' k : ℕ, ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * φ (N + k) r
        ≤ ‖f (w z)‖ ^ p * φ 0 r + (1 - ‖a₀‖ ^ 2) * (μ r * weightTailSum φ N r) := hstep1
      _ = ‖f (w z)‖ ^ p * φ 0 r := by rw [hterm_zero, add_zero]
      _ ≤ 1 * φ 0 r := mul_le_mul_of_nonneg_right hfz_pow hφ0_nn
      _ = φ 0 r := one_mul _
  | succ m' =>
    have hsp := Complex.norm_le_add_norm_zero_div_one_add_mul hf
      (fun w' hw' ↦ mem_closedBall_zero_iff.mpr (hbound w' hw')) hwz_ball
    have hf0_norm_le : ‖f 0‖ ≤ ‖a₀‖ := by
      rw [hf0, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg a₀) ContinuousLinearMap.norm_id_le
    have hsp1 : ‖f (w z)‖ ≤ (‖a₀‖ + ‖w z‖) / (1 + ‖a₀‖ * ‖w z‖) :=
      hsp.trans (Complex.add_div_one_add_mul_le_of_le_left (norm_nonneg _) hf0_norm_le
        (norm_nonneg _) (mem_ball_zero_iff.mp hwz_ball).le)
    have hw_le : ‖w z‖ ≤ r ^ (m' + 1) := by simpa [hz] using hw.norm_le_pow hz_ball
    have hsp2 : ‖f (w z)‖ ≤ (‖a₀‖ + r ^ (m' + 1)) / (1 + ‖a₀‖ * r ^ (m' + 1)) :=
      hsp1.trans (Complex.add_div_one_add_mul_le_of_le_right (norm_nonneg a₀) ha₀_le
        (norm_nonneg _) hw_le)
    have hpow_le : ‖f (w z)‖ ^ p ≤ ((‖a₀‖ + r ^ (m' + 1)) / (1 + ‖a₀‖ * r ^ (m' + 1))) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hsp2 hp.1.le
    have hr_pow_lt : r ^ (m' + 1) < 1 := pow_lt_one₀ hr.1 hr.2 (Nat.succ_ne_zero m')
    have hcond' : 2 * (μ r * weightTailSum φ N r) ≤
        p * ((1 - r ^ (m' + 1)) / (1 + r ^ (m' + 1))) * φ 0 r := by
      linarith
    have hcalc := rpow_add_div_one_add_mul_sub_one_add_le hp (pow_nonneg hr.1 (m' + 1)) hr_pow_lt
      (norm_nonneg a₀) ha₀_le hφ0_nn (mul_nonneg hμ_r (hφ.weightTailSum_nonneg N hr)) hcond'
    calc ‖f (w z)‖ ^ p * φ 0 r +
          μ r * ∑' k : ℕ, ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * φ (N + k) r
        ≤ ‖f (w z)‖ ^ p * φ 0 r + (1 - ‖a₀‖ ^ 2) * (μ r * weightTailSum φ N r) := hstep1
      _ ≤ ((‖a₀‖ + r ^ (m' + 1)) / (1 + ‖a₀‖ * r ^ (m' + 1))) ^ p * φ 0 r +
            (1 - ‖a₀‖ ^ 2) * (μ r * weightTailSum φ N r) :=
          add_le_add_left (mul_le_mul_of_nonneg_right hpow_le hφ0_nn) _
      _ ≤ φ 0 r := hcalc

/-- **Operator-valued weighted Bohr--Rogosinski inequality (minimal-root form)**: if `R ∈ (0, 1)`
is a root of `p * ((1 - r ^ m) / (1 + r ^ m)) * φ 0 r - 2 * μ r * weightTailSum φ N r = 0` such
that the difference is `≥ 0` on `[0, R)`, then the weighted Bohr--Rogosinski inequality holds for
all `|z| ≤ R`. -/
theorem bohr_rogosinski_weighted_le_of_root
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) (m : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {μ : ℝ → ℝ} (hμ_nn : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ r)
    {w : ℂ → ℂ} (hw : IsSchwarzMapOfOrder m w)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_le : ‖a₀‖ ≤ 1) (hf0 : f 0 = a₀ • (1 : H →L[ℂ] H))
    {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ r ∈ Set.Ico (0 : ℝ) R,
      2 * μ r * weightTailSum φ N r ≤ p * ((1 - r ^ m) / (1 + r ^ m)) * φ 0 r)
    (hroot : p * ((1 - R ^ m) / (1 + R ^ m)) * φ 0 R - 2 * μ R * weightTailSum φ N R = 0)
    {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖f (w z)‖ ^ p * φ 0 ‖z‖ +
      μ ‖z‖ * ∑' k : ℕ,
        ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * φ (N + k) ‖z‖ ≤ φ 0 ‖z‖ := by
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  rcases eq_or_lt_of_le hzR with hz_eq | hz_lt
  · have hcondR : 2 * μ R * weightTailSum φ N R ≤ p * ((1 - R ^ m) / (1 + R ^ m)) * φ 0 R := by
      linarith
    simpa [hz_eq] using bohr_rogosinski_weighted_le hp m hN hμ_nn hw hf hbound ha₀_le hf0 hφ
      ⟨hR.1.le, hR.2⟩ hcondR hz_eq
  · exact bohr_rogosinski_weighted_le hp m hN hμ_nn hw hf hbound ha₀_le hf0 hφ
      ⟨hz0, hz_lt.trans hR.2⟩ (hpos ‖z‖ ⟨hz0, hz_lt⟩) rfl

private lemma moebius_operator_hasFPowerSeriesOnBall
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    HasFPowerSeriesOnBall
      (fun z : ℂ ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) • (1 : H →L[ℂ] H))
      (fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n)
        (if n = 0 then (a : ℂ) • (1 : H →L[ℂ] H)
        else (((1 - (a : ℂ) ^ 2) * (-(a : ℂ)) ^ (n - 1))) • (1 : H →L[ℂ] H)))
      0 (1 : ℝ≥0) := by
  let f : ℂ → H →L[ℂ] H := fun z ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) • (1 : H →L[ℂ] H)
  let c : ℕ → H →L[ℂ] H := fun n ↦
    if n = 0 then (a : ℂ) • (1 : H →L[ℂ] H)
    else (((1 - (a : ℂ) ^ 2) * (-(a : ℂ)) ^ (n - 1))) • (1 : H →L[ℂ] H)
  let P : FormalMultilinearSeries ℂ ℂ (H →L[ℂ] H) :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (c n)
  change HasFPowerSeriesOnBall f P 0 (1 : ℝ≥0)
  have hc_norm : ∀ n : ℕ, ‖c n‖ ≤ 1 := fun n ↦ by
    cases n with
    | zero =>
      simp only [c, ite_true, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha0]
      exact (mul_le_of_le_one_right ha0 ContinuousLinearMap.norm_id_le).trans ha1.le
    | succ k =>
      simp only [c, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, norm_smul, norm_mul,
        norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0]
      have h1a : ‖1 - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
        rw [show (1 - (a : ℂ) ^ 2) = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
      rw [h1a]
      have hmul : (1 - a ^ 2) * a ^ k ≤ 1 := by
        calc (1 - a ^ 2) * a ^ k ≤ 1 * 1 :=
            mul_le_mul (by nlinarith [sq_nonneg a]) (pow_le_one₀ ha0 ha1.le)
              (pow_nonneg ha0 k) zero_le_one
          _ = 1 := one_mul 1
      exact (mul_le_of_le_one_right (mul_nonneg (by nlinarith) (pow_nonneg ha0 k))
        ContinuousLinearMap.norm_id_le).trans hmul
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_,
    ENNReal.coe_pos.mpr zero_lt_one, fun {y} hy ↦ ?_⟩
  · have hr'_lt : (r' : ℝ) < 1 := by exact_mod_cast hr'
    refine P.le_radius_of_summable_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one r'.2 hr'_lt)
    rw [show ‖P n‖ = ‖c n‖ from ContinuousMultilinearMap.norm_mkPiRing (c n)]
    exact mul_le_of_le_one_left (pow_nonneg r'.2 n) (hc_norm n)
  · rw [Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
    have hay_lt : ‖-(a : ℂ) * y‖ < 1 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0]
      nlinarith [norm_nonneg y]
    have hden_ne : 1 + (a : ℂ) * y ≠ 0 := by
      rw [show 1 + (a : ℂ) * y = 1 - (-(a : ℂ) * y) by ring]
      intro heq
      have : ‖-(a : ℂ) * y‖ = 1 := by
        rw [← sub_eq_zero.mp heq, norm_one]
      linarith
    have hgeom := ((hasSum_geometric_of_norm_lt_one hay_lt).mul_left
      ((1 - (a : ℂ) ^ 2) * y)).smul_const (1 : H →L[ℂ] H)
    have hsum_val : ((1 - (a : ℂ) ^ 2) * y * (1 - (-(a : ℂ) * y))⁻¹) • (1 : H →L[ℂ] H) =
        f (0 + y) - (a : ℂ) • (1 : H →L[ℂ] H) := by
      dsimp only [f]
      rw [zero_add, show 1 - (-(a : ℂ) * y) = 1 + (a : ℂ) * y by ring, ← sub_smul]
      congr 1
      field_simp [hden_ne]
      ring
    rw [hsum_val] at hgeom
    refine (hasSum_nat_add_iff' 1).mp ?_
    have hfirst : ∑ i ∈ Finset.range 1, P i (fun _ ↦ y) = (a : ℂ) • (1 : H →L[ℂ] H) := by
      simp [P, c]
    rw [hfirst]
    refine hgeom.congr_fun fun k ↦ ?_
    simp only [P, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin,
      c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, smul_smul]
    congr 1
    rw [mul_pow, pow_succ]
    ring

/-- Holomorphicity on `Metric.ball 0 1` of the scalar Möbius contraction
`z ↦ ((a + z) / (1 + a * z)) • 1` for `0 ≤ a < 1`. -/
theorem differentiableOn_moebiusOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) • (1 : H →L[ℂ] H))
      (Metric.ball 0 1) := by
  have hfps := moebius_operator_hasFPowerSeriesOnBall (H := H) ha0 ha1
  intro z hz
  have hball : z ∈ Metric.eball (0 : ℂ) ((1 : ℝ≥0) : ENNReal) := by
    rw [Metric.eball_coe, NNReal.coe_one]
    exact hz
  exact (hfps.analyticAt_of_mem hball).differentiableAt.differentiableWithinAt

/-- Contraction bound `‖((a + z) / (1 + a * z)) • 1‖ ≤ 1` on `Metric.ball 0 1` for `0 ≤ a < 1`. -/
theorem norm_moebiusOp_le_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(((a : ℂ) + z) / (1 + (a : ℂ) * z)) • (1 : H →L[ℂ] H)‖ ≤ 1 := by
  rw [norm_smul]
  have hlt1 : ‖(z - (-(a : ℂ))) / (1 - starRingEnd ℂ (-(a : ℂ)) * z)‖ < 1 := by
    have hp := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one (z := z) (w := -(a : ℂ))
      (mem_ball_zero_iff.mp hz) (by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0]
        exact ha1)
    rwa [TauCeti.pseudoHyperbolicExpr_def] at hp
  have hmod : ‖((a : ℂ) + z) / (1 + (a : ℂ) * z)‖ < 1 := by
    simpa [map_neg, Complex.conj_ofReal, sub_neg_eq_add, add_comm] using hlt1
  exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans hmod.le

/-- Exact Maclaurin coefficient norm of `z ↦ ((a + z) / (1 + a * z)) • 1` at index `n ≥ 1` on
a nontrivial complex Hilbert space. -/
theorem norm_maclaurin_moebiusOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖(n.factorial : ℂ)⁻¹ •
        iteratedDeriv n (fun z : ℂ ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) • (1 : H →L[ℂ] H)) 0‖ =
      (1 - a ^ 2) * a ^ (n - 1) := by
  have hfps := moebius_operator_hasFPowerSeriesOnBall (H := H) ha0 ha1
  have hfac := hfps.factorial_smul (1 : ℂ) n
  rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin, one_pow,
    one_smul, ← Nat.cast_smul_eq_nsmul ℂ, ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hne_fac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have heq : (n.factorial : ℂ)⁻¹ •
      iteratedDeriv n (fun z : ℂ ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) • (1 : H →L[ℂ] H)) 0 =
      if n = 0 then (a : ℂ) • (1 : H →L[ℂ] H)
      else (((1 - (a : ℂ) ^ 2) * (-(a : ℂ)) ^ (n - 1))) • (1 : H →L[ℂ] H) := by
    rw [← hfac, smul_smul, inv_mul_cancel₀ hne_fac, one_smul]
  have hn_ne : n ≠ 0 := by omega
  have h1norm : ‖(1 : H →L[ℂ] H)‖ = 1 := ContinuousLinearMap.norm_id (𝕜 := ℂ) (E := H)
  rw [heq, ite_eq_right hn_ne, norm_smul, h1norm, mul_one,
    norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0]
  have h1a : ‖1 - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
    rw [show (1 - (a : ℂ) ^ 2) = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  rw [h1a]

/-- Cauchy estimate for Maclaurin coefficients of holomorphic functions `ℂ → F` on `Metric.ball 0 1`
bounded by `1`. -/
theorem norm_maclaurin_le_one_of_bounded
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {g : ℂ → F} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1) (n : ℕ) :
    ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n g 0‖ ≤ 1 :=
  cauchy_norm_iteratedDeriv_div_factorial_le hg hbound n

/-- **Sharpness of the operator-valued weighted Bohr--Rogosinski inequality**: on any nontrivial
complex Hilbert space `H`, for any `p : ℝ`, `1 ≤ m`, `1 ≤ N`, `φ ∈ ℱ`, and `r ∈ (0, 1)` where
`p * ((1 - r ^ m) / (1 + r ^ m)) * φ 0 r < 2 * μ r * weightTailSum φ N r`,
there exists `a ∈ (0, 1)` such that the scalar Möbius map
`f_a(z) = ((a + z) / (1 + a * z)) • 1` (with `ω(z) = z ^ m` and `z = r`) is a holomorphic
contraction on `Metric.ball 0 1` strictly violating the Bohr--Rogosinski inequality at `r`. -/
theorem exists_bohr_rogosinski_weighted_gt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {p : ℝ} {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {μ : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hstrict : p * ((1 - r ^ m) / (1 + r ^ m)) * φ 0 r < 2 * μ r * weightTailSum φ N r) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      let f : ℂ → H →L[ℂ] H := fun z ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) • (1 : H →L[ℂ] H)
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
      φ 0 r < ‖f (((r : ℂ)) ^ m)‖ ^ p * φ 0 r +
        μ r * ∑' k : ℕ, ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ *
          φ (N + k) r := by
  have hm_ne : m ≠ 0 := by omega
  let s : ℝ := r ^ m
  have hs0 : 0 ≤ s := pow_nonneg hr.1.le m
  have hs1 : s < 1 := pow_lt_one₀ hr.1.le hr.2 hm_ne
  have h1s_pos : 0 < 1 + s := by positivity
  have hψ_tend : Tendsto (fun a : ℝ ↦ (((a + s) / (1 + a * s)) ^ p - 1) / (1 - a))
      (𝓝[<] 1) (𝓝 (-p * ((1 - s) / (1 + s)))) := by
    let q : ℝ → ℝ := fun a ↦ ((a + s) / (1 + a * s)) ^ p
    have hq_deriv : HasDerivAt q (p * ((1 - s) / (1 + s))) 1 := by
      have hnum : HasDerivAt (fun a : ℝ ↦ a + s) 1 1 := (hasDerivAt_id 1).add_const s
      have hden : HasDerivAt (fun a : ℝ ↦ 1 + a * s) s 1 := by
        simpa using ((hasDerivAt_id 1).mul_const s).const_add 1
      have h1s1_ne : 1 + 1 * s ≠ 0 := by linarith
      have hquot : HasDerivAt (fun a : ℝ ↦ (a + s) / (1 + a * s)) ((1 - s) / (1 + s)) 1 := by
        refine (hnum.div hden h1s1_ne).congr_deriv ?_
        have h1s_ne : 1 + s ≠ 0 := h1s_pos.ne'
        field_simp [h1s_ne]
      have h1val : (1 + s) / (1 + 1 * s) = 1 := by
        rw [one_mul, div_self h1s_pos.ne']
      have hrp := (Real.hasDerivAt_rpow_const (p := p) (x := (1 + s) / (1 + 1 * s))
        (Or.inl (by rw [h1val]; norm_num))).comp 1 hquot
      refine hrp.congr_deriv ?_
      rw [h1val, Real.one_rpow, mul_one]
    have hslope : Tendsto (fun a : ℝ ↦ (q a - q 1) / (a - 1)) (𝓝[<] 1)
        (𝓝 (p * ((1 - s) / (1 + s)))) := by
      have hbase := hasDerivAt_iff_tendsto_slope.mp hq_deriv
      have hmono := hbase.mono_left
        (nhdsWithin_mono 1 (s := Set.Iio 1) fun x hx ↦ hx.ne)
      refine hmono.congr fun a ↦ by simp [slope_def_field]
    have h1val : q 1 = 1 := by
      dsimp [q]; rw [one_mul, div_self h1s_pos.ne', Real.one_rpow]
    have hneg : Tendsto (fun a : ℝ ↦ -((q a - q 1) / (a - 1))) (𝓝[<] 1)
        (𝓝 (-p * ((1 - s) / (1 + s)))) := by
      simpa [neg_mul] using hslope.neg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : a < 1)
    have hsub_ne : a - 1 ≠ 0 := sub_ne_zero.mpr ha.ne
    rw [h1val]
    dsimp [q]
    field_simp [hsub_ne]
    ring
  let tailRatio : ℝ → ℝ := fun a ↦ ∑' k : ℕ, a ^ (N + k - 1) * φ (N + k) r
  have htail_tend : Tendsto tailRatio (𝓝[<] 1) (𝓝 (weightTailSum φ N r)) := by
    have hdom_sum : Summable (fun k : ℕ ↦ φ (N + k) r) := (hφ.shift N).summable ⟨hr.1.le, hr.2⟩
    refine tendsto_tsum_of_dominated_convergence hdom_sum (fun k ↦ ?_) ?_
    · have hcont : Continuous fun a : ℝ ↦ a ^ (N + k - 1) * φ (N + k) r :=
        (continuous_pow _).mul continuous_const
      have hca : ContinuousAt (fun a : ℝ ↦ a ^ (N + k - 1) * φ (N + k) r) 1 := hcont.continuousAt
      have ht := hca.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using ht
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with a ⟨ha0, ha1⟩ k
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ha0.le _)
        (hφ.nonneg (N + k) ⟨hr.1.le, hr.2⟩))]
      exact mul_le_of_le_one_left (hφ.nonneg (N + k) ⟨hr.1.le, hr.2⟩)
        (pow_le_one₀ ha0.le ha1.le)
  let G : ℝ → ℝ := fun a ↦
    ((((a + s) / (1 + a * s)) ^ p - 1) / (1 - a)) * φ 0 r +
      μ r * (1 + a) * tailRatio a
  have hG_tend : Tendsto G (𝓝[<] 1)
      (𝓝 (2 * μ r * weightTailSum φ N r - p * ((1 - s) / (1 + s)) * φ 0 r)) := by
    have h1 := hψ_tend.mul_const (φ 0 r)
    have h2 : Tendsto (fun a : ℝ ↦ μ r * (1 + a) * tailRatio a) (𝓝[<] 1)
        (𝓝 (μ r * (1 + 1) * weightTailSum φ N r)) := by
      have h1a : Tendsto (fun a : ℝ ↦ μ r * (1 + a)) (𝓝[<] 1) (𝓝 (μ r * (1 + 1))) :=
        ((continuous_const.mul (continuous_const.add continuous_id)).continuousAt.tendsto).mono_left
          (nhdsWithin_le_nhds (s := Set.Iio 1))
      exact h1a.mul htail_tend
    have hsum := h1.add h2
    have hlim_eq : -p * ((1 - s) / (1 + s)) * φ 0 r + μ r * (1 + 1) * weightTailSum φ N r =
        2 * μ r * weightTailSum φ N r - p * ((1 - s) / (1 + s)) * φ 0 r := by ring
    rwa [hlim_eq] at hsum
  have hlim_pos : 0 < 2 * μ r * weightTailSum φ N r - p * ((1 - s) / (1 + s)) * φ 0 r := by
    dsimp [s]
    linarith
  have hev_pos : ∀ᶠ a in 𝓝[<] 1, 0 < G a := hG_tend.eventually (lt_mem_nhds hlim_pos)
  have hev_all : ∀ᶠ a in 𝓝[<] 1, a ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < G a :=
    Filter.Eventually.and (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)) hev_pos
  obtain ⟨a, ⟨ha_pos, ha_lt⟩, ha_G⟩ := hev_all.exists
  refine ⟨a, ⟨ha_pos, ha_lt⟩, ?_⟩
  intro f
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_moebiusOp ha_pos.le ha_lt
  have hf_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz ↦
    norm_moebiusOp_le_one ha_pos.le ha_lt hz
  have hcoeff_norm : ∀ k : ℕ,
      ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ =
        (1 - a ^ 2) * a ^ (N + k - 1) := fun k ↦
    norm_maclaurin_moebiusOp ha_pos.le ha_lt (by omega)
  have hsum_val :
      (∑' k : ℕ, ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * φ (N + k) r) =
        (1 - a ^ 2) * tailRatio a := by
    have hfun : (fun k : ℕ ↦
          ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * φ (N + k) r) =
        fun k : ℕ ↦ (1 - a ^ 2) * (a ^ (N + k - 1) * φ (N + k) r) := by
      ext k; rw [hcoeff_norm k, mul_assoc]
    rw [hfun, tsum_mul_left]
  have hf_val : ‖f ((r : ℂ) ^ m)‖ = (a + s) / (1 + a * s) := by
    dsimp [f]
    have h1norm : ‖(1 : H →L[ℂ] H)‖ = 1 := ContinuousLinearMap.norm_id (𝕜 := ℂ) (E := H)
    rw [norm_smul, h1norm, mul_one]
    have hr_real : ((r : ℂ) ^ m) = (s : ℂ) := by dsimp [s]; push_cast; rfl
    rw [hr_real]
    have hquot : ((a : ℂ) + (s : ℂ)) / (1 + (a : ℂ) * (s : ℂ)) =
        (((a + s) / (1 + a * s) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hquot, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨hf_diff, hf_bound, ?_⟩
  rw [hf_val, hsum_val]
  have h1a_pos : 0 < 1 - a := by linarith
  have hid : ((a + s) / (1 + a * s)) ^ p * φ 0 r + μ r * ((1 - a ^ 2) * tailRatio a) =
      φ 0 r + (1 - a) * G a := by
    dsimp [G]
    have h1a_ne : 1 - a ≠ 0 := h1a_pos.ne'
    field_simp [h1a_ne]
    ring
  rw [hid]
  nlinarith [mul_pos h1a_pos ha_G]

end WeightedBohrRogosinski

end Papers.arxiv_2411_04000

end
