module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans G Feichtinger, "Upcoming Terminology
   in the World of Function Spaces", arXiv:2410.04437, https://arxiv.org/abs/2410.04437v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hans G. Feichtinger,
"Upcoming Terminology in the World of Function Spaces", arXiv:2410.04437 (v1),
https://arxiv.org/abs/2410.04437v1.
Original paper copyright (c) 2024 Hans G. Feichtinger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2410_04437/README.md.
-/

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.Basic
public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.FatouKoethe
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2410_04437.BKSpaces
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Banach Function Spaces and Harmonic-Analysis BF-Spaces

This module formalizes Sections 5 and 6 ("Banach Function Spaces" and "BF-spaces in Harmonic
Analysis") of Hans G. Feichtinger,
*"Upcoming Terminology in the World of Function Spaces"*, `arXiv:2410.04437v1`.

We compare Luxemburg–Zaanen Banach function spaces, Feichtinger's topological and solid BF-spaces
on locally compact groups, Köthe (`α`-)duals, and discrete BK-spaces:

1. **Point evaluations on `C₀(ℝᵈ)` versus `Lᵖ(ℝᵈ)`**: point evaluation at `x₀ ∈ ℝᵈ` is a continuous
   linear functional of norm `1` on `C₀(ℝᵈ, ℂ)`, whereas for `d ≥ 1` and `1 ≤ p < ∞` no continuous
   linear functional on `Lᵖ(ℝᵈ, ℂ)` agrees with evaluation at `x₀` on compactly supported
   continuous functions.
2. **Banach function spaces versus polynomial-weight solid BF-spaces**: on `ℝᵈ`, unweighted
   `Lᵖ(ℝᵈ)` (`1 ≤ p ≤ ∞`) satisfies `IsLuxemburgZaanenBFSpace`, `IsSolidBFSpace`, and
   `IsBallBanachFunctionSpace`, while `L¹_{1 + ‖x‖²}(ℝᵈ)` is a solid BF-space and a ball Banach
   function space with `HasSequentialFatouProperty` that fails `IsLuxemburgZaanenBFSpace` for
   `d ≥ 1`.
3. **Köthe `α`-duals, Lorentz–Luxemburg, and non-Fatou witnesses**: a solid BF-space with compact
   indicators satisfies `HasSequentialFatouProperty` if and only if it is linearly isometric to a
   Köthe `α`-dual space; `c₀(ℕ) ⊆ ℓ^∞(ℕ)` over `(ℕ, Measure.count)` is a Luxemburg–Zaanen Banach
   function space failing `HasSequentialFatouProperty` whose Köthe bidual evaluation is isometric
   yet non-surjective, and `VanishingEssSup d` (`L^∞_0(ℝᵈ)`, `d ≥ 1`) is a solid BF-space with
   compact indicators failing `HasSequentialFatouProperty`.
4. **BF-spaces on locally compact groups and discrete BK-space equivalence**: over any discrete
   additive group equipped with counting Haar measure `Measure.count`, `IsBFSpace` and
   `IsSolidBFSpace` are equivalent to `IsIndexedBKSpace` and `IsSolidIndexedBKSpace`; on locally
   compact Hausdorff abelian groups, we introduce `IsTranslationInvariantSolidBFSpace` and
   instantiate it on `Lᵖ(G, μ)` (`1 ≤ p ≤ ∞`) and `L¹_{1 + ‖x‖²}(ℝᵈ)`.

## Main declarations

* **Point evaluations**: `Papers.arxiv_2410_04437.norm_evalCLM_c0_euclideanSpace`,
  `Papers.arxiv_2410_04437.not_exists_continuous_pointEval_lp`.
* **Euclidean hierarchy and quadratic weight separation**:
  `Papers.arxiv_2410_04437.lp_euclideanSpace_hierarchy`,
  `Papers.arxiv_2410_04437.banachFunctionSpace_euclideanSpace_to_solidBF`,
  `Papers.arxiv_2410_04437.banachFunctionSpace_euclideanSpace_to_ballBFS`,
  `Papers.arxiv_2410_04437.quadWeight`,
  `Papers.arxiv_2410_04437.quadWeightedLpOneToAEEqFunLM`,
  `Papers.arxiv_2410_04437.isSolidBFSpace_weightedLpOne_quadWeight`,
  `Papers.arxiv_2410_04437.hasCompactIndicators_weightedLpOne_quadWeight`,
  `Papers.arxiv_2410_04437.hasSequentialFatouProperty_weightedLpOne_quadWeight`,
  `Papers.arxiv_2410_04437.isBallBanachFunctionSpace_weightedLpOne_quadWeight`,
  `Papers.arxiv_2410_04437.not_isLuxemburgZaanenBFSpace_weightedLpOne_quadWeight`.
* **Köthe `α`-duals and non-Fatou witnesses `c₀(ℕ)` and `L^∞_0(ℝᵈ)`**:
  `Papers.arxiv_2410_04437.hasSequentialFatouProperty_iff_exists_koetheDual_equiv`,
  `Papers.arxiv_2410_04437.c0NatToEllInftyLI`,
  `Papers.arxiv_2410_04437.isClosed_range_c0NatToEllInftyLI`,
  `Papers.arxiv_2410_04437.const_one_not_mem_range_c0NatToEllInftyLI`,
  `Papers.arxiv_2410_04437.c0CountToAEEqFunLM`,
  `Papers.arxiv_2410_04437.isLuxemburgZaanenBFSpace_c0_count`,
  `Papers.arxiv_2410_04437.not_hasSequentialFatouProperty_c0_count`,
  `Papers.arxiv_2410_04437.isometry_evalKoetheBidualCLM_c0_count`,
  `Papers.arxiv_2410_04437.not_surjective_evalKoetheBidualCLM_c0_count`,
  `Papers.arxiv_2410_04437.VanishingEssSup`,
  `Papers.arxiv_2410_04437.isClosed_vanishingEssSup`,
  `Papers.arxiv_2410_04437.vanishingEssSupToAEEqFunLM`,
  `Papers.arxiv_2410_04437.instIsSolidBFSpaceVanishingEssSup`,
  `Papers.arxiv_2410_04437.instHasCompactIndicatorsVanishingEssSup`,
  `Papers.arxiv_2410_04437.not_hasSequentialFatouProperty_vanishingEssSup`,
  `Papers.arxiv_2410_04437.not_surjective_evalKoetheBidualCLM_vanishingEssSup`.
* **Discrete BK-space equivalence and translation-invariant solid BF-spaces**:
  `Papers.arxiv_2410_04437.isAddHaarMeasure_count`,
  `Papers.arxiv_2410_04437.countAEEqFunLinearEquiv`,
  `Papers.arxiv_2410_04437.isBFSpace_count_iff_isIndexedBKSpace`,
  `Papers.arxiv_2410_04437.isSolidBFSpace_count_iff_isSolidIndexedBKSpace`,
  `Papers.arxiv_2410_04437.IsTranslationInvariantSolidBFSpace`,
  `Papers.arxiv_2410_04437.isTranslationInvariantSolidBFSpace_iff`,
  `Papers.arxiv_2410_04437.translateCLM`,
  `Papers.arxiv_2410_04437.instIsTranslationInvariantSolidBFSpaceLp`,
  `Papers.arxiv_2410_04437.isTranslationInvariantSolidBFSpace_weightedLpOne_quadWeight`.

## Source correspondence

* Section 5 (lines 462–518): `Papers.arxiv_2410_04437.norm_evalCLM_c0_euclideanSpace`,
  `Papers.arxiv_2410_04437.not_exists_continuous_pointEval_lp`,
  `Papers.arxiv_2410_04437.lp_euclideanSpace_hierarchy`,
  `Papers.arxiv_2410_04437.banachFunctionSpace_euclideanSpace_to_solidBF`,
  `Papers.arxiv_2410_04437.banachFunctionSpace_euclideanSpace_to_ballBFS`,
  `Papers.arxiv_2410_04437.quadWeight`,
  `Papers.arxiv_2410_04437.not_isLuxemburgZaanenBFSpace_weightedLpOne_quadWeight`,
  `Papers.arxiv_2410_04437.hasSequentialFatouProperty_iff_exists_koetheDual_equiv`,
  `Papers.arxiv_2410_04437.c0NatToEllInftyLI`,
  `Papers.arxiv_2410_04437.isLuxemburgZaanenBFSpace_c0_count`,
  `Papers.arxiv_2410_04437.not_hasSequentialFatouProperty_c0_count`,
  `Papers.arxiv_2410_04437.VanishingEssSup`,
  `Papers.arxiv_2410_04437.not_hasSequentialFatouProperty_vanishingEssSup`.
* Section 6 (lines 536–560): `Papers.arxiv_2410_04437.isAddHaarMeasure_count`,
  `Papers.arxiv_2410_04437.countAEEqFunLinearEquiv`,
  `Papers.arxiv_2410_04437.isBFSpace_count_iff_isIndexedBKSpace`,
  `Papers.arxiv_2410_04437.isSolidBFSpace_count_iff_isSolidIndexedBKSpace`,
  `Papers.arxiv_2410_04437.IsTranslationInvariantSolidBFSpace`,
  `Papers.arxiv_2410_04437.translateCLM`,
  `Papers.arxiv_2410_04437.instIsTranslationInvariantSolidBFSpaceLp`,
  `Papers.arxiv_2410_04437.isTranslationInvariantSolidBFSpace_weightedLpOne_quadWeight`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.MeasureTheory Measure Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2410_04437

private lemma nontrivial_euclidean_of_neZero (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ ?_⟩
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
  simp at h0

/-! ### 1. Point Evaluations on `C₀(ℝᵈ)` versus `Lᵖ(ℝᵈ)` -/

/-- Point evaluation `ZeroAtInftyContinuousMap.evalCLM ℂ x₀` on `C₀(EuclideanSpace ℝ (Fin d), ℂ)`
is a continuous `ℂ`-linear functional of operator norm `1`. -/
@[simp, grind =]
theorem norm_evalCLM_c0_euclideanSpace (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖(ZeroAtInftyContinuousMap.evalCLM ℂ x₀ :
        C₀(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ)‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    simpa only [ZeroAtInftyContinuousMap.evalCLM_apply, one_mul] using
      ZeroAtInftyContinuousMap.norm_coe_le_norm f x₀
  · let b : ContDiffBump x₀ := ⟨1, 2, zero_lt_one, one_lt_two⟩
    have hb_supp : HasCompactSupport (fun x ↦ (b x : ℂ)) :=
      b.hasCompactSupport.comp_left Complex.ofReal_zero
    let φ : C₀(EuclideanSpace ℝ (Fin d), ℂ) :=
      { toFun := fun x ↦ (b x : ℂ)
        continuous_toFun := Complex.continuous_ofReal.comp b.continuous
        zero_at_infty' := by
          rw [tendsto_def]; intro U hU; rw [mem_cocompact]
          refine ⟨tsupport (fun x ↦ (b x : ℂ)), hb_supp, fun x hx ↦ ?_⟩
          simpa only [mem_preimage, image_eq_zero_of_notMem_tsupport hx] using mem_of_mem_nhds hU }
    have hφ_norm : ‖φ‖ ≤ 1 :=
      (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun x ↦ by
        rw [ZeroAtInftyContinuousMap.coe_mk, Complex.norm_real, Real.norm_of_nonneg b.nonneg]
        exact b.le_one
    have hφ_eval : ZeroAtInftyContinuousMap.evalCLM ℂ x₀ φ = 1 := by
      rw [ZeroAtInftyContinuousMap.evalCLM_apply, ZeroAtInftyContinuousMap.coe_mk,
        b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), Complex.ofReal_one]
    have hle := (ZeroAtInftyContinuousMap.evalCLM ℂ x₀ :
      C₀(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ).le_opNorm φ
    rw [hφ_eval, norm_one] at hle
    exact hle.trans (mul_le_of_le_one_right (norm_nonneg _) hφ_norm)

/-- On `EuclideanSpace ℝ (Fin d)` with `d ≥ 1` (`[NeZero d]`) and `1 ≤ p < ∞`, there is no
continuous `ℂ`-linear functional on `Lp ℂ p volume` that agrees with point evaluation at `x₀` on all
compactly supported continuous functions. -/
theorem not_exists_continuous_pointEval_lp (d : ℕ) [NeZero d] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ¬ ∃ Λ : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ] ℂ,
        ∀ (f : C(EuclideanSpace ℝ (Fin d), ℂ)) (hf : HasCompactSupport f),
          Λ ((f.continuous.memLp_of_hasCompactSupport hf).toLp f) = f x₀ := by
  rintro ⟨Λ, hΛ⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_neZero d
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hr_pos (n : ℕ) : 0 < r n := by positivity
  let b (n : ℕ) : ContDiffBump x₀ := ⟨r n / 2, r n, half_pos (hr_pos n), half_lt_self (hr_pos n)⟩
  let f (n : ℕ) : C(EuclideanSpace ℝ (Fin d), ℂ) :=
    ⟨fun x ↦ (b n x : ℂ), Complex.continuous_ofReal.comp (b n).continuous⟩
  have hf_supp (n : ℕ) : HasCompactSupport (f n) :=
    (b n).hasCompactSupport.comp_left Complex.ofReal_zero
  let u (n : ℕ) : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((f n).continuous.memLp_of_hasCompactSupport (hf_supp n)).toLp (f n)
  have h1_le (n : ℕ) : (1 : ℝ) ≤ ‖Λ‖ * ‖u n‖ := by
    have heval : Λ (u n) = 1 := by
      rw [hΛ (f n) (hf_supp n)]
      change (b n x₀ : ℂ) = 1
      rw [(b n).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos (hr_pos n)).le),
        Complex.ofReal_one]
    have hbound := Λ.le_opNorm (u n)
    rwa [heval, norm_one] at hbound
  let V₁ : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hu_le (n : ℕ) : ‖u n‖ ≤ ((r n) ^ d * V₁.toReal) ^ (1 / p.toReal) := by
    rw [Lp.norm_toLp]
    have hdom : eLpNorm (f n) p volume ≤
        eLpNorm ((Metric.ball x₀ (r n)).indicator fun _ ↦ (1 : ℂ)) p volume := by
      refine eLpNorm_mono (f n).continuous.aestronglyMeasurable fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball x₀ (r n)
      · rw [Set.indicator_of_mem hx, norm_one]
        change ‖(b n x : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_of_nonneg (b n).nonneg]; exact (b n).le_one
      · have hb0 : b n x = 0 := by
          by_contra hne
          exact hx ((b n).support_eq ▸ (hne : x ∈ Function.support (b n)))
        change ‖(b n x : ℂ)‖ ≤ _; simp [hb0, Set.indicator_of_notMem hx]
    have hind : eLpNorm ((Metric.ball x₀ (r n)).indicator fun _ ↦ (1 : ℂ)) p volume =
        (volume (Metric.ball x₀ (r n))) ^ (1 / p.toReal) := by
      rw [eLpNorm_indicator_const Metric.isOpen_ball.measurableSet.nullMeasurableSet hp0 hp,
        eNorm_one, one_mul]
    have hvol : volume (Metric.ball x₀ (r n)) = ENNReal.ofReal ((r n) ^ d) * V₁ := by
      have hhaar := addHaar_ball (volume : Measure (EuclideanSpace ℝ (Fin d))) x₀ (hr_pos n).le
      rwa [finrank_euclideanSpace_fin] at hhaar
    have hprod_ne : (ENNReal.ofReal ((r n) ^ d) * V₁) ^ (1 / p.toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top)
    calc (eLpNorm (f n) p volume).toReal
        ≤ ((ENNReal.ofReal ((r n) ^ d) * V₁) ^ (1 / p.toReal)).toReal :=
          ENNReal.toReal_mono hprod_ne (hdom.trans_eq (hind.trans (by rw [hvol])))
      _ = ((r n) ^ d * V₁.toReal) ^ (1 / p.toReal) := by
          rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (pow_nonneg (hr_pos n).le d)]
  have hpow_tend : Tendsto (fun n ↦ ((r n) ^ d * V₁.toReal) ^ (1 / p.toReal)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (r n) ^ d * V₁.toReal) atTop (𝓝 0) := by
      simpa only [zero_pow hd_pos.ne', zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.pow d).mul_const V₁.toReal
    have h2 := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p.toReal)).tendsto 0
    rw [Real.zero_rpow (by positivity)] at h2
    exact h2.comp h1
  have hu_tend : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ norm_nonneg (u n)) hu_le hpow_tend
  have hmul_tend : Tendsto (fun n ↦ ‖Λ‖ * ‖u n‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hu_tend.const_mul ‖Λ‖
  linarith [ge_of_tendsto' hmul_tend h1_le]

/-! ### 2. Banach Function Spaces vs Solid BF-Spaces and Quadratic-Weight `L¹` on `ℝᵈ` -/

/-- On `EuclideanSpace ℝ (Fin d)` with Lebesgue measure `volume`, `Lp ℂ p volume` (`1 ≤ p ≤ ∞`)
simultaneously satisfies `IsLuxemburgZaanenBFSpace`, `IsSolidBFSpace`, `HasCompactIndicators`,
`HasSequentialFatouProperty`, and `IsBallBanachFunctionSpace`. -/
theorem lp_euclideanSpace_hierarchy (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsLuxemburgZaanenBFSpace ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (lpToAEEqFunLM ℂ volume p) ∧
      IsSolidBFSpace ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (lpToAEEqFunLM ℂ volume p) ∧
      HasCompactIndicators ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (lpToAEEqFunLM ℂ volume p) ∧
      HasSequentialFatouProperty (lpToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) p) ∧
      IsBallBanachFunctionSpace ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (lpToAEEqFunLM ℂ volume p) :=
  ⟨inferInstance, inferInstance, inferInstance,
    hasSequentialFatouProperty_lp ℂ volume p, inferInstance⟩

/-- Every Luxemburg–Zaanen Banach function space on `EuclideanSpace ℝ (Fin d)` (`volume`) is a
solid BF-space containing all compact indicators. -/
theorem banachFunctionSpace_euclideanSpace_to_solidBF (d : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (ι : E →ₗ[ℂ] (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))
    [IsLuxemburgZaanenBFSpace ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) ι] :
    IsSolidBFSpace ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) ι ∧
      HasCompactIndicators ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) ι :=
  ⟨IsLuxemburgZaanenBFSpace.toIsSolidBFSpace ι, inferInstance⟩

/-- Every Luxemburg–Zaanen Banach function space on `EuclideanSpace ℝ (Fin d)` (`volume`) satisfying
`HasSequentialFatouProperty` is a ball Banach function space. -/
theorem banachFunctionSpace_euclideanSpace_to_ballBFS (d : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (ι : E →ₗ[ℂ] (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))
    [IsLuxemburgZaanenBFSpace ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) ι]
    (hFatou : HasSequentialFatouProperty ι) :
    IsBallBanachFunctionSpace ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) ι := by
  let _ : IsSolidBFSpace ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) ι :=
    IsLuxemburgZaanenBFSpace.toIsSolidBFSpace ι
  exact IsSolidBFSpace.isBallBanachFunctionSpace_of_properSpace ι hFatou

/-- Quadratic polynomial weight `w(x) = 1 + ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin d)`. -/
def quadWeight (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := 1 + ‖x‖ ^ 2

theorem quadWeight_def (d : ℕ) : quadWeight d = fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem quadWeight_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : quadWeight d x = 1 + ‖x‖ ^ 2 := by
  rfl

/-- Continuity of `quadWeight d` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_quadWeight (d : ℕ) : Continuous (quadWeight d) :=
  continuous_const.add (continuous_norm.pow 2)

/-- Uniform lower bound `1 ≤ quadWeight d x`. -/
theorem one_le_quadWeight (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 1 ≤ quadWeight d x := by
  rw [quadWeight_apply]; linarith [sq_nonneg ‖x‖]

/-- Strict positivity `0 < quadWeight d x`. -/
theorem quadWeight_pos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 < quadWeight d x :=
  zero_lt_one.trans_le (one_le_quadWeight d x)

/-- Canonical `ℂ`-linear inclusion of `WeightedLpOne ℂ volume (quadWeight d)` into
`EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ`. -/
def quadWeightedLpOneToAEEqFunLM (d : ℕ) :
    WeightedLpOne ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) (quadWeight d) →ₗ[ℂ]
      (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) :=
  weightedLpOneToAEEqFunLM ℂ volume (continuous_quadWeight d).measurable (quadWeight_pos d)

theorem quadWeightedLpOneToAEEqFunLM_def (d : ℕ) :
    quadWeightedLpOneToAEEqFunLM d =
      weightedLpOneToAEEqFunLM ℂ volume (continuous_quadWeight d).measurable (quadWeight_pos d) :=
  by rfl

@[simp, grind =]
theorem quadWeightedLpOneToAEEqFunLM_apply (d : ℕ)
    (f : WeightedLpOne ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) (quadWeight d)) :
    quadWeightedLpOneToAEEqFunLM d f =
      weightedLpOneToAEEqFunLM ℂ volume (continuous_quadWeight d).measurable (quadWeight_pos d) f :=
  by rfl

/-- `WeightedLpOne ℂ volume (quadWeight d)` is a solid BF-space on `EuclideanSpace ℝ (Fin d)`. -/
instance isSolidBFSpace_weightedLpOne_quadWeight (d : ℕ) :
    IsSolidBFSpace ℂ volume (quadWeightedLpOneToAEEqFunLM d) :=
  instIsSolidBFSpaceWeightedLpOne (continuous_quadWeight d) (quadWeight_pos d)

/-- `WeightedLpOne ℂ volume (quadWeight d)` contains all compact indicators on `ℝᵈ`. -/
instance hasCompactIndicators_weightedLpOne_quadWeight (d : ℕ) :
    HasCompactIndicators ℂ volume (quadWeightedLpOneToAEEqFunLM d) :=
  WeightedLpOne.instHasCompactIndicators (continuous_quadWeight d) (quadWeight_pos d)

/-- `WeightedLpOne ℂ volume (quadWeight d)` satisfies `HasSequentialFatouProperty`. -/
theorem hasSequentialFatouProperty_weightedLpOne_quadWeight (d : ℕ) :
    HasSequentialFatouProperty (quadWeightedLpOneToAEEqFunLM d) :=
  hasSequentialFatouProperty_weightedLpOne ℂ volume
    (continuous_quadWeight d).measurable (quadWeight_pos d)

/-- `WeightedLpOne ℂ volume (quadWeight d)` is a ball Banach function space on `ℝᵈ`. -/
instance isBallBanachFunctionSpace_weightedLpOne_quadWeight (d : ℕ) :
    IsBallBanachFunctionSpace ℂ volume (quadWeightedLpOneToAEEqFunLM d) :=
  instIsBallBanachFunctionSpaceWeightedLpOne ℂ volume (continuous_quadWeight d) (quadWeight_pos d)

/-- For `d ≥ 1` (`[NeZero d]`), `WeightedLpOne ℂ volume (quadWeight d)` is **not** a
Luxemburg–Zaanen Banach function space: a spread-out countable union of shrinking balls has finite
Lebesgue measure while its indicator fails to lie in `L¹_{1 + ‖x‖²}(ℝᵈ)`. -/
theorem not_isLuxemburgZaanenBFSpace_weightedLpOne_quadWeight (d : ℕ) [NeZero d] :
    ¬ IsLuxemburgZaanenBFSpace ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (quadWeightedLpOneToAEEqFunLM d) := by
  intro hBFS
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_neZero d
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
  have hu_norm : ‖u‖ = 1 := by simp [u]
  let c : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ ((2 : ℝ) ^ (n + 2)) • u
  let r : ℕ → ℝ := fun n ↦ ((1 / 2 : ℝ) ^ n) ^ ((1 : ℝ) / (d : ℝ))
  have hr_pos (n : ℕ) : 0 < r n := Real.rpow_pos_of_pos (by positivity) _
  have hr_le_one (n : ℕ) : r n ≤ 1 :=
    Real.rpow_le_one (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) (by positivity)
  have hr_pow (n : ℕ) : (r n) ^ d = (1 / 2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hd_ne,
      Real.rpow_one]
  let V₁ : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁_pos : 0 < V₁ := Metric.measure_ball_pos volume 0 zero_lt_one
  have hV₁_lt_top : V₁ < ∞ := measure_ball_lt_top
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.ball (c n) (r n)
  have hB_vol (n : ℕ) : volume (B n) = ((2 : ℝ≥0∞)⁻¹ ^ n) * V₁ := by
    have hhaar := addHaar_ball (volume : Measure (EuclideanSpace ℝ (Fin d))) (c n) (hr_pos n).le
    rw [finrank_euclideanSpace_fin, hr_pow n] at hhaar
    have hcast : ENNReal.ofReal ((1 / 2 : ℝ) ^ n) = (2 : ℝ≥0∞)⁻¹ ^ n := by
      rw [one_div, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    rwa [hcast] at hhaar
  let E : Set (EuclideanSpace ℝ (Fin d)) := ⋃ n : ℕ, B n
  have hEm : MeasurableSet E := MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet
  have hE_vol : volume E < ∞ := by
    calc volume E ≤ ∑' n : ℕ, volume (B n) := measure_iUnion_le B
      _ = (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n) * V₁ := by simp_rw [hB_vol, ENNReal.tsum_mul_right]
      _ = 2 * V₁ := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      _ < ∞ := ENNReal.mul_lt_top (by simp) hV₁_lt_top
  obtain ⟨e, he⟩ := hBFS.indicator_mem_of_measure_lt_top hEm hE_vol
  have hint := WeightedLpOne.integrable_norm_mul (continuous_quadWeight d).measurable
    (quadWeight_pos d) e
  let L : ℝ≥0∞ := ∫⁻ x, ‖‖(quadWeightedLpOneToAEEqFunLM d e) x‖ * quadWeight d x‖ₑ ∂volume
  have hL_lt_top : L < ∞ := hint.2
  have hbound (n : ℕ) : (2 : ℝ≥0∞) ^ n * V₁ ≤ L := by
    have h_on_Bn (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ B n) : (4 : ℝ) ^ n ≤ quadWeight d x := by
      have hcx : ‖c n - x‖ < 1 := by
        rw [norm_sub_rev]; exact (Metric.mem_ball.mp hx).trans_le (hr_le_one n)
      have hcn_norm : ‖c n‖ = (2 : ℝ) ^ (n + 2) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
      have hrev : ‖c n‖ - ‖c n - x‖ ≤ ‖x‖ := by
        simpa only [sub_sub_cancel] using norm_sub_norm_le (c n) (c n - x)
      have h2n : (2 : ℝ) ^ n ≤ ‖x‖ := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have hpow : (2 : ℝ) ^ n + 1 ≤ (2 : ℝ) ^ (n + 2) := by
          calc (2 : ℝ) ^ n + 1 ≤ 4 * (2 : ℝ) ^ n := by linarith
            _ = (2 : ℝ) ^ (n + 2) := by ring
        linarith
      have hsq : ((2 : ℝ) ^ n) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2n 2
      have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [quadWeight_apply, h4]; linarith
    have hae_Bn : ∀ᵐ x ∂volume.restrict (B n),
        (4 : ℝ≥0∞) ^ n ≤ ‖‖(quadWeightedLpOneToAEEqFunLM d e) x‖ * quadWeight d x‖ₑ := by
      filter_upwards [ae_restrict_of_ae he, ae_restrict_mem Metric.isOpen_ball.measurableSet]
        with x hex hxB
      rw [quadWeightedLpOneToAEEqFunLM_apply] at hex ⊢
      rw [hex, Set.indicator_of_mem (Set.subset_iUnion B n hxB), norm_one, one_mul,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (quadWeight_pos d x).le]
      have hcast : (4 : ℝ≥0∞) ^ n = ENNReal.ofReal ((4 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
      rw [hcast]; exact ENNReal.ofReal_le_ofReal (h_on_Bn x hxB)
    have h42 : (4 : ℝ≥0∞) * 2⁻¹ = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
    calc (2 : ℝ≥0∞) ^ n * V₁
        = ((4 : ℝ≥0∞) * 2⁻¹) ^ n * V₁ := by rw [h42]
      _ = (4 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞)⁻¹ ^ n * V₁) := by rw [mul_pow, mul_assoc]
      _ = ∫⁻ _ in B n, (4 : ℝ≥0∞) ^ n ∂volume := by rw [setLIntegral_const, hB_vol n]
      _ ≤ ∫⁻ x in B n, ‖‖(quadWeightedLpOneToAEEqFunLM d e) x‖ * quadWeight d x‖ₑ ∂volume :=
          lintegral_mono_ae hae_Bn
      _ ≤ L := setLIntegral_le_lintegral _ _
  have hV₁_real_pos : 0 < V₁.toReal := ENNReal.toReal_pos hV₁_pos.ne' hV₁_lt_top.ne
  obtain ⟨N, hN⟩ := exists_nat_gt (L.toReal / V₁.toReal)
  have hN_pow : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast N.lt_two_pow_self.le
  have hle_real : (2 : ℝ) ^ N * V₁.toReal ≤ L.toReal := by
    have hN_le := ENNReal.toReal_mono hL_lt_top.ne (hbound N)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hN_le
  linarith [(le_div_iff₀ hV₁_real_pos).mpr hle_real]

/-! ### 3. Köthe `α`-Duality, Lorentz–Luxemburg, and Non-Fatou Witnesses `c₀(ℕ)` & `L^∞_0(ℝᵈ)` -/

section KoetheFatouCharacterization

universe u v

/-- A solid BF-space `(E, ι)` containing all compact indicators on a second-countable locally
compact Hausdorff Borel space `(α, μ)` with `[IsFiniteMeasureOnCompacts μ]` satisfies
`HasSequentialFatouProperty ι` if and only if `(E, ι)` is `ℂ`-linearly isometric to the Köthe
`α`-dual of some solid BF-space `(F, κ)` with compact indicators over `(α, μ)` via an equivalence
preserving almost-everywhere classes. -/
theorem hasSequentialFatouProperty_iff_exists_koetheDual_equiv {α : Type u} {E : Type v}
    [TopologicalSpace α] [LocallyCompactSpace α] [T2Space α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (ι : E →ₗ[ℂ] (α →ₘ[μ] ℂ)) [IsSolidBFSpace ℂ μ ι] [HasCompactIndicators ℂ μ ι] :
    HasSequentialFatouProperty ι ↔
      ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : CompleteSpace F)
        (κ : F →ₗ[ℂ] (α →ₘ[μ] ℂ)) (_ : IsSolidBFSpace ℂ μ κ) (_ : HasCompactIndicators ℂ μ κ)
        (Φ : E ≃ₗᵢ[ℂ] KoetheDual κ),
        ∀ e : E, koetheDualToAEEqFunLM κ (Φ e) = ι e := by
  refine ⟨fun hFatou ↦ ?_, ?_⟩
  · exact ⟨KoetheDual ι, inferInstance, inferInstance, inferInstance,
      koetheDualToAEEqFunLM ι, inferInstance, inferInstance,
      koetheBidualEquiv ι hFatou, fun e ↦ by
        rw [koetheBidualEquiv_apply, koetheDualToAEEqFunLM_apply, val_evalKoetheBidualCLM]⟩
  · rintro ⟨F, _, _, _, κ, _, _, Φ, hΦ⟩
    rw [hasSequentialFatouProperty_iff]
    intro f r r_lim hr_meas hr_eq hr_lim hbdd
    have hΦ_eq : ∀ n, (koetheDualToAEEqFunLM κ (Φ (f n)) : α → ℂ) =ᵐ[μ] fun x ↦ (r n x : ℂ) :=
      fun n ↦ by rw [hΦ (f n)]; exact hr_eq n
    have hbdd_Φ : BddAbove (Set.range fun n ↦ ‖Φ (f n)‖) := by
      simpa only [Φ.norm_map] using hbdd
    obtain ⟨u_lim, hu_ae, hu_tend⟩ :=
      (hasSequentialFatouProperty_iff _).mp
        (hasSequentialFatouProperty_koetheDual κ) hr_meas hΦ_eq hr_lim hbdd_Φ
    refine ⟨Φ.symm u_lim, ?_, ?_⟩
    · have hval : ι (Φ.symm u_lim) = koetheDualToAEEqFunLM κ u_lim := by
        rw [← hΦ (Φ.symm u_lim), Φ.apply_symm_apply]
      rw [hval]; exact hu_ae
    · rw [Φ.symm.norm_map]; simpa only [Φ.norm_map] using hu_tend

end KoetheFatouCharacterization

/-- Counting measure on any discrete space with measurable singletons gives finite measure to all
compact sets (which are finite). -/
instance instIsFiniteMeasureOnCompactsCount {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsFiniteMeasureOnCompacts (Measure.count : Measure α) :=
  ⟨fun _ hK ↦ count_apply_lt_top.mpr hK.finite_of_discrete⟩

/-- Canonical `ℂ`-linear isometric embedding of `c₀(ℕ) = C₀(ℕ, ℂ)` into `ℓ^∞(ℕ) = lp (fun _ ↦ ℂ) ∞`.
-/
def c0NatToEllInftyLI : C₀(ℕ, ℂ) →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞ where
  toFun f := ⟨⇑f, memℓp_infty_iff.mpr ⟨‖f‖, by
    rintro _ ⟨n, rfl⟩; exact ZeroAtInftyContinuousMap.norm_coe_le_norm f n⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let v : lp (fun _ : ℕ ↦ ℂ) ∞ := ⟨⇑f, memℓp_infty_iff.mpr ⟨‖f‖, by
      rintro _ ⟨n, rfl⟩; exact ZeroAtInftyContinuousMap.norm_coe_le_norm f n⟩⟩
    exact le_antisymm
      (lp.norm_le_of_forall_le (norm_nonneg f) (ZeroAtInftyContinuousMap.norm_coe_le_norm f))
      ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg v)).mpr fun n ↦
        lp.norm_apply_le_norm (by simp) v n)

theorem c0NatToEllInftyLI_def (f : C₀(ℕ, ℂ)) (n : ℕ) :
    c0NatToEllInftyLI f n = f n := by rfl

@[simp, grind =]
theorem c0NatToEllInftyLI_apply (f : C₀(ℕ, ℂ)) (n : ℕ) :
    c0NatToEllInftyLI f n = f n := by rfl

/-- The image of `c₀(ℕ)` under `c0NatToEllInftyLI` is a closed subspace of `ℓ^∞(ℕ)`. -/
theorem isClosed_range_c0NatToEllInftyLI :
    IsClosed (Set.range c0NatToEllInftyLI) :=
  c0NatToEllInftyLI.isometry.isUniformInducing.isComplete_range.isClosed

/-- The constant sequence `1` in `ℓ^∞(ℕ)` does not belong to the image of `c₀(ℕ)`. -/
theorem const_one_not_mem_range_c0NatToEllInftyLI :
    (⟨fun _ : ℕ ↦ (1 : ℂ), memℓp_infty_iff.mpr ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩ :
      lp (fun _ : ℕ ↦ ℂ) ∞) ∉ Set.range c0NatToEllInftyLI := by
  rintro ⟨f, hf⟩
  have hfn (n : ℕ) : f n = 1 := congr_arg (fun v : lp (fun _ : ℕ ↦ ℂ) ∞ ↦ v n) hf
  have htend : Tendsto (⇑f) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Nat.cofinite_eq_atTop] using f.tendsto_cofinite
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (htend.congr hfn))

/-- Canonical `ℂ`-linear inclusion of `C₀(ℕ, ℂ)` into `(ℕ →ₘ[Measure.count] ℂ)`. -/
def c0CountToAEEqFunLM : C₀(ℕ, ℂ) →ₗ[ℂ] (ℕ →ₘ[Measure.count] ℂ) where
  toFun f := AEEqFun.mk (⇑f) AEStronglyMeasurable.of_discrete
  map_add' f g := AEEqFun.ext <| ae_count_iff.mpr fun n ↦ by
    have hfg := ae_count_iff.mp (AEEqFun.coeFn_mk (⇑(f + g)) AEStronglyMeasurable.of_discrete) n
    have hadd := ae_count_iff.mp (AEEqFun.coeFn_add
      (AEEqFun.mk (⇑f) AEStronglyMeasurable.of_discrete)
      (AEEqFun.mk (⇑g) AEStronglyMeasurable.of_discrete)) n
    have hf := ae_count_iff.mp (AEEqFun.coeFn_mk (⇑f) AEStronglyMeasurable.of_discrete) n
    have hg := ae_count_iff.mp (AEEqFun.coeFn_mk (⇑g) AEStronglyMeasurable.of_discrete) n
    rw [hfg, hadd, Pi.add_apply, hf, hg, add_apply]
  map_smul' c f := AEEqFun.ext <| ae_count_iff.mpr fun n ↦ by
    have hcf := ae_count_iff.mp (AEEqFun.coeFn_mk (⇑(c • f)) AEStronglyMeasurable.of_discrete) n
    have hsmul := ae_count_iff.mp (AEEqFun.coeFn_smul c
      (AEEqFun.mk (⇑f) AEStronglyMeasurable.of_discrete)) n
    have hf := ae_count_iff.mp (AEEqFun.coeFn_mk (⇑f) AEStronglyMeasurable.of_discrete) n
    rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, smul_apply]

theorem c0CountToAEEqFunLM_def (f : C₀(ℕ, ℂ)) :
    c0CountToAEEqFunLM f = AEEqFun.mk (⇑f) AEStronglyMeasurable.of_discrete := by rfl

@[simp, grind =]
theorem coeFn_c0CountToAEEqFunLM (f : C₀(ℕ, ℂ)) :
    (c0CountToAEEqFunLM f : ℕ → ℂ) = ⇑f :=
  funext fun n ↦ ae_count_iff.mp (AEEqFun.coeFn_mk (⇑f) AEStronglyMeasurable.of_discrete) n

/-- Over `(ℕ, Measure.count)`, `C₀(ℕ, ℂ)` is a Luxemburg–Zaanen Banach function space (since every
finite-measure subset of `(ℕ, Measure.count)` is finite, hence its indicator vanishes at infinity).
-/
instance isLuxemburgZaanenBFSpace_c0_count :
    IsLuxemburgZaanenBFSpace ℂ Measure.count c0CountToAEEqFunLM where
  injective f g h := ZeroAtInftyContinuousMap.ext fun n ↦ by
    simpa only [coeFn_c0CountToAEEqFunLM] using
      congr_arg (fun u : ℕ →ₘ[Measure.count] ℂ ↦ (u : ℕ → ℂ) n) h
  solid g f hdom := by
    have hle : ∀ n : ℕ, ‖(f : ℕ → ℂ) n‖ ≤ ‖g n‖ := fun n ↦ by
      simpa only [coeFn_c0CountToAEEqFunLM] using ae_count_iff.mp hdom n
    have htend : Tendsto (f : ℕ → ℂ) cofinite (𝓝 0) :=
      squeeze_zero_norm hle (by simpa only [norm_zero] using g.tendsto_cofinite.norm)
    let f' : C₀(ℕ, ℂ) := ZeroAtInftyContinuousMap.mkOfDiscrete (f : ℕ → ℂ) htend
    refine ⟨f', AEEqFun.ext (ae_count_iff.mpr fun n ↦ by simp [f']), ?_⟩
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg g)).mpr fun n ↦ ?_
    rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
    exact (hle n).trans (ZeroAtInftyContinuousMap.norm_coe_le_norm g n)
  indicator_mem_of_measure_lt_top {s} _ hμs := by
    have hs_fin : s.Finite := count_apply_lt_top.mp hμs
    have htend : Tendsto (s.indicator fun _ : ℕ ↦ (1 : ℂ)) cofinite (𝓝 0) :=
      tendsto_const_nhds.congr' <| eventually_cofinite.mpr <| hs_fin.subset fun n hn ↦ by
        by_contra hns; exact hn (Set.indicator_of_notMem hns _).symm
    exact ⟨ZeroAtInftyContinuousMap.mkOfDiscrete _ htend, ae_count_iff.mpr fun n ↦ by simp⟩
  finite_measure_l1_bound {s} _ hμs := by
    have : IsFiniteMeasure (Measure.count.restrict s) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hμs⟩
    refine ⟨(Measure.count s).toReal + 1, by positivity, fun f ↦ ?_⟩
    have hint_const : Integrable (fun _ : ℕ ↦ ‖f‖) (Measure.count.restrict s) :=
      integrable_const ‖f‖
    have hdom : ∀ n : ℕ, ‖(c0CountToAEEqFunLM f) n‖ ≤ ‖f‖ := fun n ↦ by
      rw [coeFn_c0CountToAEEqFunLM]; exact ZeroAtInftyContinuousMap.norm_coe_le_norm f n
    have hint_f : Integrable (fun n : ℕ ↦ ‖(c0CountToAEEqFunLM f) n‖) (Measure.count.restrict s) :=
      hint_const.mono' AEStronglyMeasurable.of_discrete
        (Eventually.of_forall fun n ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdom n)
    calc ∫ n in s, ‖(c0CountToAEEqFunLM f) n‖ ∂Measure.count
        ≤ ∫ _ in s, ‖f‖ ∂Measure.count := integral_mono hint_f hint_const hdom
      _ = (Measure.count s).toReal * ‖f‖ := by
          rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]
      _ ≤ ((Measure.count s).toReal + 1) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f)

/-- Over `(ℕ, Measure.count)`, `C₀(ℕ, ℂ)` is a solid BF-space. -/
instance instIsSolidBFSpaceC0Count :
    IsSolidBFSpace ℂ Measure.count c0CountToAEEqFunLM :=
  IsLuxemburgZaanenBFSpace.toIsSolidBFSpace c0CountToAEEqFunLM

private def c0NatPrefixOne (n : ℕ) : C₀(ℕ, ℂ) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete ({k : ℕ | k ≤ n}.indicator fun _ ↦ (1 : ℂ)) <| by
    rw [Nat.cofinite_eq_atTop]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n + 1, fun k hk ↦ ?_⟩)
    have hnot : k ∉ {m : ℕ | m ≤ n} := by simp; omega
    exact (Set.indicator_of_notMem hnot _).symm

@[simp]
private lemma c0NatPrefixOne_apply (n k : ℕ) :
    c0NatPrefixOne n k = ({m : ℕ | m ≤ n}.indicator (fun _ ↦ (1 : ℂ)) k) :=
  congr_fun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) k

private lemma norm_c0NatPrefixOne_le_one (n : ℕ) : ‖c0NatPrefixOne n‖ ≤ 1 :=
  (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun k ↦ by
    rw [c0NatPrefixOne_apply]; by_cases hk : k ≤ n <;> simp [hk]

/-- `C₀(ℕ, ℂ)` over `(ℕ, Measure.count)` does **not** satisfy `HasSequentialFatouProperty`: the
finite prefix indicators `1_{≤ n} ∈ C₀(ℕ, ℂ)` have norm `≤ 1` and increase pointwise everywhere to
`1 ∉ C₀(ℕ, ℂ)`. -/
theorem not_hasSequentialFatouProperty_c0_count :
    ¬ HasSequentialFatouProperty c0CountToAEEqFunLM := by
  intro hFatou
  let r : ℕ → ℕ → ℝ := fun n ↦ {k : ℕ | k ≤ n}.indicator fun _ ↦ (1 : ℝ)
  have hr_eq (n : ℕ) : (c0CountToAEEqFunLM (c0NatPrefixOne n) : ℕ → ℂ) =ᵐ[Measure.count]
      fun k ↦ (r n k : ℂ) :=
    ae_count_iff.mpr fun k ↦ by
      rw [coeFn_c0CountToAEEqFunLM, c0NatPrefixOne_apply]; by_cases hk : k ≤ n <;> simp [r, hk]
  have hr_lim : ∀ᵐ k ∂Measure.count, (∀ n, 0 ≤ r n k) ∧ Monotone (fun n ↦ r n k) ∧
      Tendsto (fun n ↦ r n k) atTop (𝓝 (1 : ℝ)) :=
    ae_count_iff.mpr fun k ↦ ⟨fun n ↦ by by_cases hk : k ≤ n <;> simp [r, hk],
      fun i j hij ↦ by
        by_cases hki : k ≤ i
        · simp [r, hki, hki.trans hij]
        · by_cases hkj : k ≤ j <;> simp [r, hki, hkj],
      tendsto_const_nhds.congr' <| eventually_atTop.mpr ⟨k, fun n hn ↦ by simp [r, hn]⟩⟩
  have hbdd : BddAbove (Set.range fun n ↦ ‖c0NatPrefixOne n‖) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact norm_c0NatPrefixOne_le_one n⟩
  obtain ⟨f_lim, hf_ae, _⟩ :=
    (hasSequentialFatouProperty_iff _).mp hFatou aestronglyMeasurable_const hr_eq hr_lim hbdd
  have hf_one (k : ℕ) : f_lim k = 1 := by
    have hk : (c0CountToAEEqFunLM f_lim : ℕ → ℂ) k = ((1 : ℝ) : ℂ) := ae_count_iff.mp hf_ae k
    rwa [coeFn_c0CountToAEEqFunLM, Complex.ofReal_one] at hk
  have htend : Tendsto (⇑f_lim) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Nat.cofinite_eq_atTop] using f_lim.tendsto_cofinite
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (htend.congr hf_one))

/-- Canonical evaluation `evalKoetheBidualCLM c0CountToAEEqFunLM` from `C₀(ℕ, ℂ)` into its Köthe
bidual is an isometry. -/
theorem isometry_evalKoetheBidualCLM_c0_count :
    Isometry (evalKoetheBidualCLM c0CountToAEEqFunLM) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun f ↦
    le_antisymm (norm_evalKoetheBidualCLM_apply_le c0CountToAEEqFunLM f) ?_
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun k ↦ ?_
  obtain ⟨e_k, he_k⟩ := HasCompactIndicators.compact_indicator_mem
    (ι := koetheDualToAEEqFunLM c0CountToAEEqFunLM) (isCompact_singleton (x := k))
  have he_k_pt : ∀ n : ℕ, (e_k : ℕ → ℂ) n = ({k} : Set ℕ).indicator (fun _ ↦ (1 : ℂ)) n :=
    ae_count_iff.mp he_k
  have he_k_norm : ‖e_k‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
    rw [one_mul, norm_koetheMulCLM_apply]
    have hfun : (fun n : ℕ ↦ ‖(e_k : ℕ → ℂ) n * (c0CountToAEEqFunLM g) n‖) =
        ({k} : Set ℕ).indicator (fun n ↦ ‖g n‖) := by
      ext n; rw [he_k_pt n, coeFn_c0CountToAEEqFunLM]; by_cases hnk : n = k <;> simp [hnk]
    rw [hfun, integral_indicator (measurableSet_singleton k), integral_singleton]
    simpa using ZeroAtInftyContinuousMap.norm_coe_le_norm g k
  have hpair := norm_koetheMulCLM_apply_le (koetheDualToAEEqFunLM c0CountToAEEqFunLM)
    (evalKoetheBidualCLM c0CountToAEEqFunLM f).property e_k
  have hint_eq : (∫ n, ‖(evalKoetheBidualCLM c0CountToAEEqFunLM f) n *
      (koetheDualToAEEqFunLM c0CountToAEEqFunLM e_k) n‖ ∂Measure.count) = ‖f k‖ := by
    have hfun : (fun n : ℕ ↦ ‖(evalKoetheBidualCLM c0CountToAEEqFunLM f) n *
        (koetheDualToAEEqFunLM c0CountToAEEqFunLM e_k) n‖) =
        ({k} : Set ℕ).indicator (fun n ↦ ‖f n‖) := by
      ext n
      have hfn : ((evalKoetheBidualCLM c0CountToAEEqFunLM f) : ℕ → ℂ) n = f n := by
        rw [show ((evalKoetheBidualCLM c0CountToAEEqFunLM f) : ℕ → ℂ) =
          ((evalKoetheBidualCLM c0CountToAEEqFunLM f).val : ℕ → ℂ) from rfl,
          val_evalKoetheBidualCLM, coeFn_c0CountToAEEqFunLM]
      rw [hfn, koetheDualToAEEqFunLM_apply, he_k_pt n]
      by_cases hnk : n = k <;> simp [hnk]
    rw [hfun, integral_indicator (measurableSet_singleton k), integral_singleton]; simp
  rw [hint_eq, ← KoetheDual.norm_def] at hpair
  exact hpair.trans (mul_le_of_le_one_right (norm_nonneg _) he_k_norm)

/-- By the Lorentz–Luxemburg theorem, `evalKoetheBidualCLM c0CountToAEEqFunLM` on `C₀(ℕ, ℂ)` is
**not** surjective onto its Köthe bidual. -/
theorem not_surjective_evalKoetheBidualCLM_c0_count :
    ¬ Function.Surjective (evalKoetheBidualCLM c0CountToAEEqFunLM) := fun hsurj ↦
  not_hasSequentialFatouProperty_c0_count
    ((hasSequentialFatouProperty_iff_bijective_isometry_evalKoetheBidualCLM c0CountToAEEqFunLM).mpr
      ⟨hsurj, isometry_evalKoetheBidualCLM_c0_count⟩)

/-- Continuous Euclidean counterpart `L^∞_0(ℝᵈ)` of `c₀(ℕ)`: the `ℂ`-submodule of
`Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))` consisting of classes whose essential
supremum outside `Metric.ball 0 R` tends to `0` as `R → ∞`. -/
def VanishingEssSup (d : ℕ) :
    Submodule ℂ (Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) where
  carrier := {f | Tendsto (fun R : ℝ ↦
      eLpNorm f ∞ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ))
      atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds.congr fun R ↦ by
    have hae : ((0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict (Metric.ball 0 R)ᶜ] 0 :=
      ae_restrict_of_ae (Lp.coeFn_zero ℂ ∞ volume)
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
  add_mem' {f g} hf hg := by
    have hsum : Tendsto (fun R : ℝ ↦
        eLpNorm f ∞ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ) +
        eLpNorm g ∞ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ))
        atTop (𝓝 0) := by simpa only [add_zero] using hf.add hg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ bot_le) fun R ↦ ?_
    rw [eLpNorm_congr_ae
      (ae_restrict_of_ae (s := (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ)
        (Lp.coeFn_add f g))]
    exact eLpNorm_add_le le_top
  smul_mem' c {f} hf := by
    have hsmul : Tendsto (fun R : ℝ ↦
        ‖c‖ₑ * eLpNorm f ∞ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf (Or.inr eNorm_ne_top)
    refine hsmul.congr fun R ↦ ?_
    rw [eLpNorm_congr_ae
      (ae_restrict_of_ae (s := (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ)
        (Lp.coeFn_smul c f)), eLpNorm_const_smul]

theorem mem_vanishingEssSup_def (d : ℕ)
    (f : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (f ∈ VanishingEssSup d) =
      Tendsto (fun R : ℝ ↦
        eLpNorm f ∞ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ))
        atTop (𝓝 0) := by rfl

@[simp, grind =]
theorem mem_vanishingEssSup_iff (d : ℕ)
    (f : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    f ∈ VanishingEssSup d ↔
      Tendsto (fun R : ℝ ↦
        eLpNorm f ∞ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ))
        atTop (𝓝 0) := by rfl

/-- `VanishingEssSup d` is a closed subspace of `Lp ℂ ∞ volume`. -/
theorem isClosed_vanishingEssSup (d : ℕ) :
    IsClosed (VanishingEssSup d :
      Set (Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  refine IsSeqClosed.isClosed fun u f hu hf_tend ↦ ?_
  rw [SetLike.mem_coe, mem_vanishingEssSup_iff, ENNReal.tendsto_nhds_zero]
  intro ε hε
  let δ : ℝ≥0∞ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (ENNReal.half_pos hε.ne') zero_lt_one
  have hδ_ne_top : δ ≠ ∞ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf_tend δ.toReal
    (ENNReal.toReal_pos hδ_pos.ne' hδ_ne_top)
  have hdist : ‖f - u N‖ < δ.toReal := by simpa only [dist_comm, dist_eq_norm] using hN N le_rfl
  have henorm_sub : eLpNorm (f - u N : Lp ℂ ∞ volume) ∞ volume ≤ ε / 2 := by
    rw [← Lp.eNorm_def, ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hdist.le).trans
      ((ENNReal.ofReal_toReal hδ_ne_top).le.trans (min_le_left _ _))
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hu N)) (ε / 2) (ENNReal.half_pos hε.ne')]
    with R hR
  have hdecomp : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict (Metric.ball 0 R)ᶜ]
      fun x ↦ ((f - u N : Lp ℂ ∞ volume) : EuclideanSpace ℝ (Fin d) → ℂ) x +
        (u N : EuclideanSpace ℝ (Fin d) → ℂ) x := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub f (u N))] with x hx
    rw [hx, Pi.sub_apply, sub_add_cancel]
  calc eLpNorm f ∞ (volume.restrict (Metric.ball 0 R)ᶜ)
      ≤ eLpNorm (f - u N : Lp ℂ ∞ volume) ∞ (volume.restrict (Metric.ball 0 R)ᶜ) +
          eLpNorm (u N) ∞ (volume.restrict (Metric.ball 0 R)ᶜ) := by
        rw [eLpNorm_congr_ae hdecomp]; exact eLpNorm_add_le le_top
    _ ≤ eLpNorm (f - u N : Lp ℂ ∞ volume) ∞ volume +
          eLpNorm (u N) ∞ (volume.restrict (Metric.ball 0 R)ᶜ) :=
        add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl
    _ ≤ ε / 2 + ε / 2 := add_le_add henorm_sub hR
    _ = ε := ENNReal.add_halves ε

/-- `VanishingEssSup d` is a Banach space (`CompleteSpace`). -/
instance instCompleteSpaceVanishingEssSup (d : ℕ) : CompleteSpace (VanishingEssSup d) :=
  (isClosed_vanishingEssSup d).completeSpace_coe

/-- Canonical `ℂ`-linear inclusion of `VanishingEssSup d` into
`EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ`. -/
def vanishingEssSupToAEEqFunLM (d : ℕ) :
    VanishingEssSup d →ₗ[ℂ] (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) :=
  (lpToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) ∞).comp
    (VanishingEssSup d).subtype

theorem vanishingEssSupToAEEqFunLM_def (d : ℕ) (f : VanishingEssSup d) :
    vanishingEssSupToAEEqFunLM d f = f.1.1 := by rfl

@[simp, grind =]
theorem vanishingEssSupToAEEqFunLM_apply (d : ℕ) (f : VanishingEssSup d) :
    vanishingEssSupToAEEqFunLM d f = f.1.1 := by rfl

/-- `VanishingEssSup d` is a solid BF-space on `EuclideanSpace ℝ (Fin d)`. -/
instance instIsSolidBFSpaceVanishingEssSup (d : ℕ) :
    IsSolidBFSpace ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (vanishingEssSupToAEEqFunLM d) where
  injective _ _ h := Subtype.ext (Subtype.ext h)
  locallyIntegrable f :=
    IsBFSpace.locallyIntegrable (𝕜 := ℂ)
      (ι := lpToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) ∞) f.1
  compact_l1_bound hK := by
    obtain ⟨C, hC, hbound⟩ := IsBFSpace.compact_l1_bound (𝕜 := ℂ)
      (ι := lpToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) ∞) hK
    exact ⟨C, hC, fun f ↦ hbound f.1⟩
  solid g f hdom := by
    let f_lp : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) := ⟨f, Lp.mem_Lp_of_ae_le hdom⟩
    have hf_van : f_lp ∈ VanishingEssSup d := by
      rw [mem_vanishingEssSup_iff]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g.2
        (fun _ ↦ bot_le) fun _ ↦
          eLpNorm_mono_ae f.aestronglyMeasurable.restrict (ae_restrict_of_ae hdom)
    exact ⟨⟨f_lp, hf_van⟩, rfl, Lp.norm_le_norm_of_ae_le hdom⟩

/-- `VanishingEssSup d` contains the indicator of every compact subset of `ℝᵈ`. -/
instance instHasCompactIndicatorsVanishingEssSup (d : ℕ) :
    HasCompactIndicators ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (vanishingEssSupToAEEqFunLM d) where
  compact_indicator_mem {K} hKc := by
    have hKm : MeasurableSet K := hKc.isClosed.measurableSet
    let e_lp : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      indicatorConstLp ∞ hKm hKc.measure_lt_top.ne (1 : ℂ)
    obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    have he_van : e_lp ∈ VanishingEssSup d := by
      rw [mem_vanishingEssSup_iff]
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨R₀, fun R hR ↦ ?_⟩)
      dsimp only
      have hsub : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
        hR₀.trans (Metric.ball_subset_ball hR)
      have hae0 : (e_lp : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[
          volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ] 0 := by
        filter_upwards [ae_restrict_of_ae (indicatorConstLp_coeFn (p := ∞) (hs := hKm)
            (hμs := hKc.measure_lt_top.ne) (c := (1 : ℂ))),
          ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hex hxc
        rw [hex, Set.indicator_of_notMem (fun hxK ↦ hxc (hsub hxK)), Pi.zero_apply]
      rw [eLpNorm_congr_ae hae0, eLpNorm_zero]
    exact ⟨⟨e_lp, he_van⟩,
      indicatorConstLp_coeFn (p := ∞) (hs := hKm) (hμs := hKc.measure_lt_top.ne) (c := (1 : ℂ))⟩

private lemma not_exists_vanishingEssSup_ae_one (d : ℕ) [NeZero d] :
    ¬ ∃ f : VanishingEssSup d,
        (vanishingEssSupToAEEqFunLM d f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
          fun _ ↦ (1 : ℂ) := by
  rintro ⟨f, hf_one⟩; rw [vanishingEssSupToAEEqFunLM_apply] at hf_one
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have hconst (R : ℝ) :
      eLpNorm f.1 ∞ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ) = 1 := by
    have hmeas_ne :
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ≠ 0 := fun h0 ↦ by
      let y : EuclideanSpace ℝ (Fin d) := (max R 0 + 2) • u
      have hsub : Metric.ball y 1 ⊆ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := by
        intro z hz hzR; rw [Metric.mem_ball, dist_zero_right] at hzR
        have hyz : ‖y - z‖ < 1 := by
          simpa only [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hz
        have hy_norm : ‖y‖ = max R 0 + 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
        have htri := norm_sub_norm_le y (y - z)
        rw [sub_sub_cancel, hy_norm] at htri; linarith [le_max_left R 0]
      have hpos : 0 < volume (Metric.ball y 1) := Metric.measure_ball_pos volume y zero_lt_one
      have hle : volume (Metric.ball y 1) ≤
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ) Set.univ := by
        rw [Measure.restrict_apply_univ]; exact measure_mono hsub
      rw [h0, FunLike.coe_zero, Pi.zero_apply] at hle; exact lt_irrefl 0 (hpos.trans_le hle)
    have hf_coe : (f.1 : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := hf_one
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hf_coe), eLpNorm_const (1 : ℂ) (by simp) hmeas_ne]; simp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (f.2.congr hconst))

/-- For `d ≥ 1` (`[NeZero d]`), the canonical evaluation
`evalKoetheBidualCLM (vanishingEssSupToAEEqFunLM d)` into the Köthe bidual of `VanishingEssSup d`
is **not** surjective: the indicators `1_{closedBall 0 (n + 1)} ∈ VanishingEssSup d` have norm at
most `1` and increase everywhere to `1`, which lies in the Köthe bidual by Fatou saturation yet not
in `VanishingEssSup d`. -/
theorem not_surjective_evalKoetheBidualCLM_vanishingEssSup (d : ℕ) [NeZero d] :
    ¬ Function.Surjective (evalKoetheBidualCLM (vanishingEssSupToAEEqFunLM d)) := by
  intro hsurj
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.closedBall 0 ((n : ℝ) + 1)
  have hf_ex (n : ℕ) : ∃ fn : VanishingEssSup d,
      (vanishingEssSupToAEEqFunLM d fn : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        (K n).indicator (fun _ ↦ (1 : ℂ)) ∧ ‖fn‖ ≤ 1 := by
    obtain ⟨e, he⟩ := HasCompactIndicators.compact_indicator_mem
      (ι := vanishingEssSupToAEEqFunLM d) (isCompact_closedBall 0 ((n : ℝ) + 1))
    refine ⟨e, he, ?_⟩
    change ‖e.1‖ ≤ 1; rw [Lp.norm_def]
    have he' : (e.1 : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        (K n).indicator (fun _ ↦ (1 : ℂ)) := by rwa [vanishingEssSupToAEEqFunLM_apply] at he
    have hle : eLpNorm e.1 ∞ volume ≤ 1 := by
      rw [eLpNorm_congr_ae he', eLpNorm_exponent_top
        (aestronglyMeasurable_const.indicator Metric.isClosed_closedBall.measurableSet)]
      exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ K n
        · rw [Set.indicator_of_mem hx, eNorm_one]
        · rw [Set.indicator_of_notMem hx, eNorm_zero]; exact zero_le_one)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  choose f hf using hf_ex
  let r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ (K n).indicator fun _ ↦ (1 : ℝ)
  let J := evalKoetheBidualCLM (vanishingEssSupToAEEqFunLM d)
  have hJ_eq (n : ℕ) :
      (koetheDualToAEEqFunLM (koetheDualToAEEqFunLM (vanishingEssSupToAEEqFunLM d)) (J (f n)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ (r n x : ℂ) := by
    rw [koetheDualToAEEqFunLM_apply, val_evalKoetheBidualCLM]
    exact (hf n).1.trans (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ K n <;> simp [r, hx])
  have hr_lim (x : EuclideanSpace ℝ (Fin d)) :
      (∀ n, 0 ≤ r n x) ∧ Monotone (fun n ↦ r n x) ∧ Tendsto (fun n ↦ r n x) atTop (𝓝 (1 : ℝ)) :=
    ⟨fun n ↦ by by_cases hx : x ∈ K n <;> simp [r, hx],
      fun i j hij ↦ by
        have hsub : K i ⊆ K j :=
          Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hij 1)
        by_cases hxi : x ∈ K i
        · simp [r, hxi, hsub hxi]
        · by_cases hxj : x ∈ K j <;> simp [r, hxi, hxj],
      tendsto_const_nhds.congr' <| eventually_atTop.mpr <| by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
        refine ⟨N, fun n hn ↦ ?_⟩
        have hxK : x ∈ K n := by
          rw [Metric.mem_closedBall, dist_zero_right]
          linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
        simp [r, hxK]⟩
  have hJ_bdd : BddAbove (Set.range fun n ↦ ‖J (f n)‖) :=
    ⟨1, by
      rintro _ ⟨n, rfl⟩
      exact (norm_evalKoetheBidualCLM_apply_le (vanishingEssSupToAEEqFunLM d) (f n)).trans
        (hf n).2⟩
  obtain ⟨u_lim, hu_ae, _⟩ :=
    (hasSequentialFatouProperty_iff _).mp
      (hasSequentialFatouProperty_koetheDual (koetheDualToAEEqFunLM (vanishingEssSupToAEEqFunLM d)))
      aestronglyMeasurable_const hJ_eq (Eventually.of_forall hr_lim) hJ_bdd
  obtain ⟨f_lim, hf_lim⟩ := hsurj u_lim
  have hf_one : (vanishingEssSupToAEEqFunLM d f_lim : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun _ ↦ (1 : ℂ) := by
    have hval : vanishingEssSupToAEEqFunLM d f_lim = u_lim.val := by
      rw [← val_evalKoetheBidualCLM (vanishingEssSupToAEEqFunLM d) f_lim, hf_lim]
    rw [hval]
    rw [koetheDualToAEEqFunLM_apply] at hu_ae
    exact hu_ae.trans (Eventually.of_forall fun _ ↦ Complex.ofReal_one)
  exact not_exists_vanishingEssSup_ae_one d ⟨f_lim, hf_one⟩

/-- For `d ≥ 1` (`[NeZero d]`), `VanishingEssSup d` (`L^∞_0(ℝᵈ)`) does **not** satisfy
`HasSequentialFatouProperty`. -/
theorem not_hasSequentialFatouProperty_vanishingEssSup (d : ℕ) [NeZero d] :
    ¬ HasSequentialFatouProperty (vanishingEssSupToAEEqFunLM d) := fun hFatou ↦
  not_surjective_evalKoetheBidualCLM_vanishingEssSup d
    ((hasSequentialFatouProperty_iff_bijective_isometry_evalKoetheBidualCLM
      (vanishingEssSupToAEEqFunLM d)).mp hFatou).1

/-! ### 4. BF-Spaces on Locally Compact Groups & Discrete Group Equivalence with BK-Spaces -/

/-- On any discrete additive group `G` equipped with its Borel `σ`-algebra, counting measure
`Measure.count` is an additive Haar measure. -/
theorem isAddHaarMeasure_count (G : Type*) [AddGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    (Measure.count : Measure G).IsAddHaarMeasure := by
  have : DiscreteMeasurableSpace G := ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩
  exact
    { lt_top_of_isCompact := fun _ hK ↦ count_apply_lt_top.mpr hK.finite_of_discrete
      toIsOpenPosMeasure := ⟨fun U _ ⟨x, hx⟩ ↦ by
        have h1 : (1 : ℝ≥0∞) ≤ Measure.count U := by
          rw [← count_singleton x]; exact measure_mono (Set.singleton_subset_iff.mpr hx)
        exact (zero_lt_one.trans_le h1).ne'⟩ }

section DiscreteBKBFSpaceEquivalence

variable (G : Type*) [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G]
  [OpensMeasurableSpace G]

private lemma aestronglyMeasurable_of_discrete_opens (g : G → ℂ) :
    AEStronglyMeasurable g (Measure.count : Measure G) :=
  continuous_of_discreteTopology.measurable.aestronglyMeasurable

private lemma measurableSingleton_of_discrete_opens : MeasurableSingletonClass G :=
  ⟨fun x ↦ (isOpen_discrete {x}).measurableSet⟩

/-- Canonical `ℂ`-linear equivalence `(G →ₘ[Measure.count] ℂ) ≃ₗ[ℂ] (G → ℂ)` on any discrete space
`G` with `[OpensMeasurableSpace G]`, reflecting that `f =ᵐ[Measure.count] g ↔ f = g`. -/
def countAEEqFunLinearEquiv : (G →ₘ[Measure.count] ℂ) ≃ₗ[ℂ] (G → ℂ) :=
  have := measurableSingleton_of_discrete_opens G
  { toFun := fun f ↦ ⇑f
    invFun := fun g ↦ AEEqFun.mk g (aestronglyMeasurable_of_discrete_opens G g)
    left_inv := fun f ↦ AEEqFun.ext (ae_count_iff.mpr fun x ↦
      ae_count_iff.mp (AEEqFun.coeFn_mk (⇑f) (aestronglyMeasurable_of_discrete_opens G ⇑f)) x)
    right_inv := fun g ↦ funext fun x ↦
      ae_count_iff.mp (AEEqFun.coeFn_mk g (aestronglyMeasurable_of_discrete_opens G g)) x
    map_add' := fun f₁ f₂ ↦ funext fun x ↦ ae_count_iff.mp (AEEqFun.coeFn_add f₁ f₂) x
    map_smul' := fun c f ↦ funext fun x ↦ ae_count_iff.mp (AEEqFun.coeFn_smul c f) x }

variable {G}

theorem countAEEqFunLinearEquiv_def (f : G →ₘ[Measure.count] ℂ) :
    countAEEqFunLinearEquiv G f = ⇑f := by rfl

@[simp, grind =]
theorem countAEEqFunLinearEquiv_apply (f : G →ₘ[Measure.count] ℂ) (x : G) :
    countAEEqFunLinearEquiv G f x = f x := by rfl

@[simp, grind =]
theorem countAEEqFunLinearEquiv_symm_apply (g : G → ℂ) (x : G) :
    ((countAEEqFunLinearEquiv G).symm g : G → ℂ) x = g x :=
  congr_fun ((countAEEqFunLinearEquiv G).right_inv g) x

/-- On any discrete space `G` equipped with counting measure `Measure.count` (in particular, any
discrete additive group with counting Haar measure), `(B, ι)` is a topological BF-space if and only
if `(B, (countAEEqFunLinearEquiv G).toLinearMap.comp ι)` is an indexed BK-space: compact subsets of
a discrete space are finite unions of singletons, reducing compact `L¹` bounds to pointwise
coordinate bounds. -/
@[simp, grind =]
theorem isBFSpace_count_iff_isIndexedBKSpace {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (ι : B →ₗ[ℂ] (G →ₘ[Measure.count] ℂ)) :
    IsBFSpace ℂ (Measure.count : Measure G) ι ↔
      IsIndexedBKSpace ℂ ((countAEEqFunLinearEquiv G).toLinearMap.comp ι) := by
  have : DiscreteMeasurableSpace G := ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩
  refine ⟨fun hBF ↦ ⟨(countAEEqFunLinearEquiv G).injective.comp hBF.injective, fun g₀ ↦ ?_⟩,
    fun hBK ↦ ⟨?_, fun f x₀ ↦ ?_, fun {K} hKc ↦ ?_⟩⟩
  · obtain ⟨C, hC, hbound⟩ := hBF.compact_l1_bound (isCompact_singleton (x := g₀))
    refine ⟨C, hC, fun b ↦ ?_⟩
    have hsing : ∫ x in ({g₀} : Set G), ‖(ι b) x‖ ∂Measure.count = ‖(ι b) g₀‖ := by
      rw [integral_singleton, Measure.real_def, count_singleton, ENNReal.toReal_one, one_smul]
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, countAEEqFunLinearEquiv_apply,
      hsing] using hbound b
  · intro b₁ b₂ hb; apply hBK.injective; simp only [LinearMap.comp_apply, hb]
  · refine ⟨{x₀}, (isOpen_discrete {x₀}).mem_nhds rfl, ?_⟩
    have : IsFiniteMeasure ((Measure.count : Measure G).restrict {x₀}) :=
      ⟨by rw [Measure.restrict_apply_univ, count_singleton]; exact ENNReal.one_lt_top⟩
    refine (integrable_const ‖(ι f) x₀‖).mono'
      (aestronglyMeasurable_of_discrete_opens G (ι f)).restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_singleton x₀)] with x hx
    rw [Set.mem_singleton_iff.mp hx]
  · classical
    let s : Finset G := hKc.finite_of_discrete.toFinset
    have hsK : (s : Set G) = K := hKc.finite_of_discrete.coe_toFinset
    choose Cfun hC_pos hC_bound using hBK.exists_coord_bound
    refine ⟨(∑ x ∈ s, Cfun x) + 1,
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun x _ ↦ (hC_pos x).le) zero_lt_one,
      fun b ↦ ?_⟩
    have hint : IntegrableOn (fun x : G ↦ ‖(ι b) x‖) K Measure.count := by
      have : IsFiniteMeasure ((Measure.count : Measure G).restrict K) := ⟨by
        rw [Measure.restrict_apply_univ]; exact count_apply_lt_top.mpr hKc.finite_of_discrete⟩
      refine (integrable_const (∑ x ∈ s, ‖(ι b) x‖)).mono'
        (continuous_of_discreteTopology.measurable.aestronglyMeasurable).restrict ?_
      filter_upwards [ae_restrict_mem (isOpen_discrete K).measurableSet] with x hxK
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact Finset.single_le_sum (fun y _ ↦ norm_nonneg ((ι b) y))
        (by rwa [← Finset.mem_coe, hsK])
    have h_eq_sum : ∫ x in K, ‖(ι b) x‖ ∂Measure.count = ∑ x ∈ s, ‖(ι b) x‖ := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hint.aestronglyMeasurable, ← hsK, lintegral_finset]
      simp only [count_singleton, mul_one]
      rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
      exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_ofReal (norm_nonneg _)
    rw [h_eq_sum]
    calc ∑ x ∈ s, ‖(ι b) x‖
        ≤ ∑ x ∈ s, Cfun x * ‖b‖ := Finset.sum_le_sum fun x _ ↦ hC_bound x b
      _ = (∑ x ∈ s, Cfun x) * ‖b‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ ((∑ x ∈ s, Cfun x) + 1) * ‖b‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg b)

/-- Over `(G, Measure.count)`, `(B, ι)` is a solid BF-space if and only if
`(B, (countAEEqFunLinearEquiv G).toLinearMap.comp ι)` is a solid indexed BK-space. -/
@[simp, grind =]
theorem isSolidBFSpace_count_iff_isSolidIndexedBKSpace {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (ι : B →ₗ[ℂ] (G →ₘ[Measure.count] ℂ)) :
    IsSolidBFSpace ℂ (Measure.count : Measure G) ι ↔
      IsSolidIndexedBKSpace ℂ ((countAEEqFunLinearEquiv G).toLinearMap.comp ι) := by
  have : MeasurableSingletonClass G := ⟨fun x ↦ (isOpen_discrete {x}).measurableSet⟩
  rw [isSolidBFSpace_iff, isSolidIndexedBKSpace_iff, isBFSpace_count_iff_isIndexedBKSpace]
  refine and_congr_right fun _ ↦ ⟨fun hsol b y hy ↦ ?_, fun hsol b f hf ↦ ?_⟩
  · obtain ⟨b', hb'_eq, hb'_norm⟩ := hsol b ((countAEEqFunLinearEquiv G).symm y)
      (ae_count_iff.mpr fun x ↦ by simpa using hy x)
    exact ⟨b', by ext x; simp [hb'_eq], hb'_norm⟩
  · obtain ⟨b', hb'_eq, hb'_norm⟩ := hsol b (countAEEqFunLinearEquiv G f)
      (fun x ↦ ae_count_iff.mp hf x)
    exact ⟨b', (countAEEqFunLinearEquiv G).injective hb'_eq, hb'_norm⟩

end DiscreteBKBFSpaceEquivalence

/-! #### Translation-Invariant Solid BF-Spaces on Locally Compact Abelian Groups -/

/-- A *translation-invariant solid BF-space* over a locally compact Hausdorff abelian group `G`
equipped with an additive Haar measure `μ`: a solid BF-space `(E, ι)` over `𝕜` closed under all
group translations `x ↦ (ι f) (x - y)` with bounded translation operator norm for each `y : G`. -/
class IsTranslationInvariantSolidBFSpace (𝕜 : Type*) [RCLike 𝕜] {G E : Type*}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (ι : E →ₗ[𝕜] (G →ₘ[μ] 𝕜)) : Prop extends IsSolidBFSpace 𝕜 μ ι where
  /-- Every group shift `y : G` acts boundedly on `E` via almost-everywhere translation `x ↦ x - y`.
  -/
  exists_translate_bound (y : G) :
    ∃ C > 0, ∀ f : E, ∃ g : E,
      (∀ᵐ x ∂μ, (ι g) x = (ι f) (x - y)) ∧ ‖g‖ ≤ C * ‖f‖

section TranslationInvariantSolidBFAPI

variable {𝕜 G E : Type*} [RCLike 𝕜]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Explicit characterization of `IsTranslationInvariantSolidBFSpace`. -/
@[grind =]
theorem isTranslationInvariantSolidBFSpace_iff (ι : E →ₗ[𝕜] (G →ₘ[μ] 𝕜)) :
    IsTranslationInvariantSolidBFSpace 𝕜 μ ι ↔
      IsSolidBFSpace 𝕜 μ ι ∧
      ∀ y : G, ∃ C > 0, ∀ f : E, ∃ g : E,
        (∀ᵐ x ∂μ, (ι g) x = (ι f) (x - y)) ∧ ‖g‖ ≤ C * ‖f‖ :=
  ⟨fun h ↦ ⟨h.toIsSolidBFSpace, h.exists_translate_bound⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsSolidBFSpace := h₁, exists_translate_bound := h₂ }⟩

private def translateVec (ι : E →ₗ[𝕜] (G →ₘ[μ] 𝕜))
    [IsTranslationInvariantSolidBFSpace 𝕜 μ ι] (y : G) (f : E) : E :=
  ((IsTranslationInvariantSolidBFSpace.exists_translate_bound (ι := ι) y).choose_spec.2 f).choose

private lemma coeFn_translateVec (ι : E →ₗ[𝕜] (G →ₘ[μ] 𝕜))
    [IsTranslationInvariantSolidBFSpace 𝕜 μ ι] (y : G) (f : E) :
    ∀ᵐ x ∂μ, (ι (translateVec ι y f)) x = (ι f) (x - y) :=
  (((IsTranslationInvariantSolidBFSpace.exists_translate_bound (ι := ι) y).choose_spec.2
    f).choose_spec).1

omit [LocallyCompactSpace G] [T2Space G] in
private lemma measurePreserving_sub_right_haar (μ : Measure G) [μ.IsAddHaarMeasure] (y : G) :
    MeasurePreserving (fun x : G ↦ x - y) μ μ := by
  have heq : (fun x : G ↦ x - y) = fun x : G ↦ -y + x := funext fun _ ↦ by
    rw [sub_eq_add_neg, add_comm]
  rw [heq]; exact measurePreserving_add_left μ (-y)

/-- Bundled continuous `𝕜`-linear translation operator `L_y : E →L[𝕜] E` sending `f` to its shift
`x ↦ (ι f) (x - y)` on any translation-invariant solid BF-space `(E, ι)`. -/
def translateCLM (ι : E →ₗ[𝕜] (G →ₘ[μ] 𝕜)) [IsTranslationInvariantSolidBFSpace 𝕜 μ ι]
    (y : G) : E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := translateVec ι y
      map_add' := fun f₁ f₂ ↦ IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) <| AEEqFun.ext <| by
        have hmp := (measurePreserving_sub_right_haar μ y).quasiMeasurePreserving
        filter_upwards [coeFn_translateVec ι y (f₁ + f₂),
          AEEqFun.coeFn_add (ι (translateVec ι y f₁)) (ι (translateVec ι y f₂)),
          coeFn_translateVec ι y f₁, coeFn_translateVec ι y f₂,
          hmp.ae (AEEqFun.coeFn_add (ι f₁) (ι f₂))] with x h₁₂ hadd h₁ h₂ htr
        rw [map_add] at h₁₂ ⊢; rw [hadd, Pi.add_apply, h₁, h₂, h₁₂]; exact htr
      map_smul' := fun c f ↦ IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) <| AEEqFun.ext <| by
        have hmp := (measurePreserving_sub_right_haar μ y).quasiMeasurePreserving
        filter_upwards [coeFn_translateVec ι y (c • f),
          AEEqFun.coeFn_smul c (ι (translateVec ι y f)), coeFn_translateVec ι y f,
          hmp.ae (AEEqFun.coeFn_smul c (ι f))] with x hcf hsmul hf htr
        rw [RingHom.id_apply, map_smul]; rw [map_smul] at hcf
        rw [hsmul, Pi.smul_apply, hf, hcf]; exact htr }
    (IsTranslationInvariantSolidBFSpace.exists_translate_bound (ι := ι) y).choose
    fun f ↦ (((IsTranslationInvariantSolidBFSpace.exists_translate_bound (ι := ι) y).choose_spec.2
      f).choose_spec).2

/-- Almost-everywhere evaluation of `translateCLM ι y`. -/
theorem coeFn_translateCLM (ι : E →ₗ[𝕜] (G →ₘ[μ] 𝕜)) [IsTranslationInvariantSolidBFSpace 𝕜 μ ι]
    (y : G) (f : E) : ∀ᵐ x ∂μ, (ι (translateCLM ι y f)) x = (ι f) (x - y) :=
  coeFn_translateVec ι y f

@[simp, grind =]
theorem translateCLM_zero (ι : E →ₗ[𝕜] (G →ₘ[μ] 𝕜)) [IsTranslationInvariantSolidBFSpace 𝕜 μ ι] :
    translateCLM ι 0 = ContinuousLinearMap.id 𝕜 E := by
  ext f; refine IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) (AEEqFun.ext ?_)
  filter_upwards [coeFn_translateCLM ι 0 f] with x hx
  simpa only [sub_zero, ContinuousLinearMap.id_apply] using hx

/-- Group-action law `translateCLM ι (y₁ + y₂) = (translateCLM ι y₁).comp (translateCLM ι y₂)`. -/
theorem translateCLM_add (ι : E →ₗ[𝕜] (G →ₘ[μ] 𝕜)) [IsTranslationInvariantSolidBFSpace 𝕜 μ ι]
    (y₁ y₂ : G) : translateCLM ι (y₁ + y₂) = (translateCLM ι y₁).comp (translateCLM ι y₂) := by
  ext f; refine IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) (AEEqFun.ext ?_)
  have hmp := (measurePreserving_sub_right_haar μ y₁).quasiMeasurePreserving
  filter_upwards [coeFn_translateCLM ι (y₁ + y₂) f, coeFn_translateCLM ι y₁ (translateCLM ι y₂ f),
    hmp.ae (coeFn_translateCLM ι y₂ f)] with x h₁₂ h₁ h₂
  rw [ContinuousLinearMap.comp_apply, h₁₂, h₁, h₂, sub_sub]

/-- On any locally compact Hausdorff abelian group `G` with additive Haar measure `μ`, `Lp 𝕜 p μ`
(`1 ≤ p ≤ ∞`) is an `IsTranslationInvariantSolidBFSpace` (with isometric translations). -/
instance instIsTranslationInvariantSolidBFSpaceLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsTranslationInvariantSolidBFSpace 𝕜 μ (lpToAEEqFunLM 𝕜 μ p) where
  exists_translate_bound y := ⟨1, zero_lt_one, fun f ↦ by
    have hmp := measurePreserving_sub_right_haar μ y
    refine ⟨Lp.compMeasurePreserving (fun x : G ↦ x - y) hmp f,
      Lp.coeFn_compMeasurePreserving f hmp, ?_⟩
    rw [one_mul, Lp.norm_compMeasurePreserving]⟩

end TranslationInvariantSolidBFAPI

/-- The quadratically weighted space `WeightedLpOne ℂ volume (quadWeight d)` on `ℝᵈ` is also a
translation-invariant solid BF-space (with polynomial operator-norm growth `2 * quadWeight d y`).
-/
instance isTranslationInvariantSolidBFSpace_weightedLpOne_quadWeight (d : ℕ) :
    IsTranslationInvariantSolidBFSpace ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (quadWeightedLpOneToAEEqFunLM d) where
  exists_translate_bound y := by
    have hmod (z : EuclideanSpace ℝ (Fin d)) :
        quadWeight d (z + y) ≤ (2 * quadWeight d y) * quadWeight d z := by
      rw [quadWeight_apply, quadWeight_apply, quadWeight_apply]
      have hsq : ‖z + y‖ ^ 2 ≤ (‖z‖ + ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z y) 2
      nlinarith [sq_nonneg (‖z‖ - ‖y‖), sq_nonneg (‖z‖ * ‖y‖)]
    refine ⟨2 * quadWeight d y, mul_pos zero_lt_two (quadWeight_pos d y), fun f ↦ ?_⟩
    let hmp := measurePreserving_sub_right_haar (volume : Measure (EuclideanSpace ℝ (Fin d))) y
    let ι₀ := weightedLpOneToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (continuous_quadWeight d).measurable (quadWeight_pos d)
    let g_fun : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (ι₀ f) (x - y)
    have hg_meas : AEStronglyMeasurable g_fun volume :=
      (AEEqFun.aestronglyMeasurable (ι₀ f)).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    have hf_int : Integrable (fun z ↦ ‖(ι₀ f) z‖ * quadWeight d z) volume :=
      WeightedLpOne.integrable_norm_mul (continuous_quadWeight d).measurable (quadWeight_pos d) f
    have hshift_int : Integrable
        (fun x ↦ ‖g_fun x‖ * ((2 * quadWeight d y) * quadWeight d (x - y))) volume :=
      (hmp.integrable_comp_of_integrable (hf_int.const_mul (2 * quadWeight d y))).congr
        (Eventually.of_forall fun x ↦ by dsimp only [Function.comp_apply, g_fun]; ring)
    have hg_int : Integrable (fun x ↦ ‖g_fun x‖ * quadWeight d x) volume :=
      hshift_int.mono' (hg_meas.norm.mul (continuous_quadWeight d).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (quadWeight_pos d x).le)]
          exact mul_le_mul_of_nonneg_left (by simpa only [sub_add_cancel] using hmod (x - y))
            (norm_nonneg _))
    let g := WeightedLpOne.ofIntegrable (continuous_quadWeight d).measurable
      (quadWeight_pos d) g_fun hg_meas hg_int
    have hg_ae : (ι₀ g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] g_fun :=
      WeightedLpOne.coeFn_ofIntegrable (continuous_quadWeight d).measurable
        (quadWeight_pos d) g_fun hg_meas hg_int
    refine ⟨g, by rwa [quadWeightedLpOneToAEEqFunLM_apply], ?_⟩
    rw [WeightedLpOne.norm_eq_integral (continuous_quadWeight d).measurable (quadWeight_pos d) g,
      integral_congr_ae (hg_ae.mono fun x hx ↦ congr_arg (fun c : ℂ ↦ ‖c‖ * quadWeight d x) hx)]
    have hcomp_eq : (∫ x, (fun z ↦ ‖(ι₀ f) z‖ * quadWeight d z) (x - y) ∂volume) =
        ∫ z, ‖(ι₀ f) z‖ * quadWeight d z ∂volume :=
      hmp.integral_comp (measurableEmbedding_subRight y)
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖(ι₀ f) z‖ * quadWeight d z)
    calc ∫ x, ‖g_fun x‖ * quadWeight d x ∂volume
        ≤ ∫ x, ‖g_fun x‖ * ((2 * quadWeight d y) * quadWeight d (x - y)) ∂volume :=
          integral_mono hg_int hshift_int fun x ↦
            mul_le_mul_of_nonneg_left (by simpa only [sub_add_cancel] using hmod (x - y))
              (norm_nonneg _)
      _ = (2 * quadWeight d y) * ∫ x, (fun z ↦ ‖(ι₀ f) z‖ * quadWeight d z) (x - y) ∂volume := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [g_fun]; ring)
      _ = (2 * quadWeight d y) * ‖f‖ := by
          rw [hcomp_eq, ← WeightedLpOne.norm_eq_integral (continuous_quadWeight d).measurable
            (quadWeight_pos d) f]

end Papers.arxiv_2410_04437
