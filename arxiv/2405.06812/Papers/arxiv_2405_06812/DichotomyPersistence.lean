module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan-Quang Bui, Nguyen Duc Huy, Vu Trong
   Luong, Nguyen Van Minh, "A generation theorem for the perturbation of strongly continuous
   semigroups by unbounded operators", arXiv:2405.06812, https://arxiv.org/abs/2405.06812, DOI:
   https://doi.org/10.1016/j.jde.2024.12.042. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.ExponentialDichotomy
public import Papers.arxiv_2405_06812.PerturbationSpace

import TauCeti.Analysis.Semigroups.Generator.ExponentialShift

/-!
# Yosida Distance Bounds, Erratum 2 Counterexamples, and Persistence of Exponential Dichotomy

This module formalizes the second half of Section 3 (lines 349–490) of Xuan-Quang Bui,
Nguyen Duc Huy, Vu Trong Luong, and Nguyen Van Minh, *A generation theorem for the perturbation of
strongly continuous semigroups by unbounded operators*
(`main.tex`):

1. **Perturbed semigroup generation and the sharp repaired Yosida-distance bound**:
   Every `C : resolventBoundedSubmodule hS hb` defines `perturbedGenerator hS hb C` (`A + C` on
   `D(A)`), generating a unique complex-linear `C₀`-semigroup `perturbedSemigroup hS hb C` with
   growth bound `(ω + M ^ 2 * ‖C‖, M)`. Pairs `C₁, C₂` satisfy the sharp repaired Yosida-distance
   estimate `d_Y(A + C₁, A + C₂) ≤ M ^ 2 * ‖C₁ - C₂‖` (`yosidaDistance_perturbedGenerator_le`),
   which specializes to the unprefactored inequality `≤ ‖C₁ - C₂‖` when `M = 1`
   (`yosidaDistance_perturbedGenerator_le_of_one`).
2. **Erratum 2 counterexamples (`M = 2`)**:
   Both on `ℂ` (`erratum2_yosidaDistance_counterexample_complex`) and on `ℂ × ℂ` for
   `tightTwoSemigroup` at its optimal uniform growth constant `M = 2`
   (`erratum2_yosidaDistance_counterexample_tightTwo`), `‖C₁ - C₂‖ = 1 / 2` whereas
   `d_Y(A + C₁, A + C₂) = 1`, refuting `d_Y(A + C₁, A + C₂) ≤ ‖C₁ - C₂‖`.
3. **Spectral characterizations and openness of hyperbolicity and exponential stability**:
   Projection `P = 1` equivalence for uniform exponential stability
   (`isUniformlyExponentiallyStable_iff_hasExponentialDichotomy_one`), unit-circle set-intersection
   form of Engel–Nagel (`hasExponentialDichotomy_iff_spectrum_inter_unitCircle_eq_empty`),
   quantitative `M ^ 4` semigroup comparison (`norm_perturbedSemigroup_sub_le`), openness of
   `HasExponentialDichotomy` and `IsUniformlyExponentiallyStable` in `resolventBoundedSubmodule`
   (`exists_delta_hasExponentialDichotomy_perturbedSemigroup`,
   `exists_delta_isUniformlyExponentiallyStable_perturbedSemigroup`), and active witnesses on
   `ℂ × ℂ` and `ℂ`.

## Main declarations

* `Papers.arxiv_2405_06812.perturbedGenerator`,
  `Papers.arxiv_2405_06812.existsUnique_perturbedSemigroup`,
  `Papers.arxiv_2405_06812.perturbedSemigroup`,
  `Papers.arxiv_2405_06812.perturbedSemigroup_isComplexLinear`,
  `Papers.arxiv_2405_06812.perturbedSemigroup_complexGenerator`,
  `Papers.arxiv_2405_06812.perturbedSemigroup_hasGrowthBound`,
  `Papers.arxiv_2405_06812.eq_perturbedSemigroup_of_complexGenerator_eq`,
  `Papers.arxiv_2405_06812.perturbedSemigroup_zero`
* `Papers.arxiv_2405_06812.yosidaDistance_perturbedGenerator_le`,
  `Papers.arxiv_2405_06812.yosidaDistance_perturbedGenerator_le_of_one`,
  `Papers.arxiv_2405_06812.erratum2_yosidaDistance_counterexample_complex`,
  `Papers.arxiv_2405_06812.erratum2_yosidaDistance_counterexample_tightTwo`,
  `Papers.arxiv_2405_06812.erratum3_semigroup_sub_exp_four_counterexample`
* `Papers.arxiv_2405_06812.isUniformlyExponentiallyStable_iff_hasExponentialDichotomy_one`,
  `Papers.arxiv_2405_06812.hasExponentialDichotomy_iff_spectrum_inter_unitCircle_eq_empty`,
  `Papers.arxiv_2405_06812.norm_perturbedSemigroup_sub_le`,
  `Papers.arxiv_2405_06812.norm_perturbedSemigroup_sub_le_of_norm_sub_le`,
  `Papers.arxiv_2405_06812.norm_perturbedSemigroup_sub_le_exp_four_of_nonneg`,
  `Papers.arxiv_2405_06812.exists_delta_hasExponentialDichotomy_perturbedSemigroup`,
  `Papers.arxiv_2405_06812.exists_delta_isUniformlyExponentiallyStable_perturbedSemigroup`
* `Papers.arxiv_2405_06812.exists_delta_hasExponentialDichotomy_saddleSemigroup`,
  `Papers.arxiv_2405_06812.exists_delta_isUniformlyExponentiallyStable_expShift_id`

## Source correspondence

* `main.tex`, Section 3, Yosida distance recall and
  `\label{the yosida}` (lines 352–415) — `LinearPMap.yosidaDistance`, `perturbedGenerator`,
  `perturbedSemigroup`, `yosidaDistance_perturbedGenerator_le`,
  `yosidaDistance_perturbedGenerator_le_of_one`, `erratum2_yosidaDistance_counterexample_complex`,
  `erratum2_yosidaDistance_counterexample_tightTwo`.
* `main.tex`, Section 3, `\label{TM-Definition1.2}` (lines 419–441)
  — `StronglyContinuousSemigroup.HasExponentialDichotomy`,
  `isUniformlyExponentiallyStable_iff_hasExponentialDichotomy_one`.
* `main.tex`, Section 3, `\label{lem engnag}` (lines 442–452) —
  `hasExponentialDichotomy_iff_spectrum_inter_unitCircle_eq_empty`,
  `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_spectralRadius_lt_one`.
* `main.tex`, Section 3, Corollary 3.7 & `\label{be}` (lines
  456–489) — `norm_perturbedSemigroup_sub_le`, `norm_perturbedSemigroup_sub_le_of_norm_sub_le`,
  `norm_perturbedSemigroup_sub_le_exp_four_of_nonneg`,
  `erratum3_semigroup_sub_exp_four_counterexample`,
  `exists_delta_hasExponentialDichotomy_perturbedSemigroup`,
  `exists_delta_isUniformlyExponentiallyStable_perturbedSemigroup`,
  `exists_delta_hasExponentialDichotomy_saddleSemigroup`,
  `exists_delta_isUniformlyExponentiallyStable_expShift_id`.
-/

public section

noncomputable section

open Filter Metric Set TauCeti.Semigroups
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_06812

/-! ### Section 1: Perturbed semigroup API and the repaired Yosida-distance bound -/

section PerturbedYosida

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : StronglyContinuousSemigroup X} {ω M : ℝ}
  (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M)

/-- Perturbed unbounded `ℂ`-linear operator `A + C : X →ₗ.[ℂ] X` on `D(A)`. -/
def perturbedGenerator (C : resolventBoundedSubmodule hS hb) : X →ₗ.[ℂ] X :=
  S.complexGenerator hS + LinearPMap.mk (S.complexGenerator hS).domain C.1

/-- Unfolding equation for `perturbedGenerator`. -/
theorem perturbedGenerator_def (C : resolventBoundedSubmodule hS hb) :
    perturbedGenerator hS hb C =
      S.complexGenerator hS + LinearPMap.mk (S.complexGenerator hS).domain C.1 := by rfl

@[simp]
theorem perturbedGenerator_domain (C : resolventBoundedSubmodule hS hb) :
    (perturbedGenerator hS hb C).domain = (S.complexGenerator hS).domain :=
  LinearPMap.add_domain_eq_left le_rfl

@[simp]
theorem perturbedGenerator_zero : perturbedGenerator hS hb 0 = S.complexGenerator hS := by
  rw [perturbedGenerator_def]
  refine LinearPMap.ext (LinearPMap.add_domain_eq_left le_rfl) fun x _ hy ↦ ?_
  rw [LinearPMap.add_apply]; exact add_zero (S.complexGenerator hS ⟨x, hy⟩)

@[simp]
theorem perturbedGenerator_ofCLM (B : X →L[ℂ] X) : perturbedGenerator hS hb (ofCLM hS hb B) =
    S.complexGenerator hS + B.toLinearMap.toPMap (S.complexGenerator hS).domain := by
  rw [perturbedGenerator_def]
  exact congrArg (S.complexGenerator hS + ·)
    (LinearPMap.ext rfl fun x hx _ ↦ ofCLM_apply hS hb B ⟨x, hx⟩)

/-- Unique complex-linear `C₀`-semigroup generation for `perturbedGenerator hS hb C`. -/
theorem existsUnique_perturbedSemigroup (C : resolventBoundedSubmodule hS hb) :
    ∃! T : StronglyContinuousSemigroup X,
      (∃ hT : T.IsComplexLinear, T.complexGenerator hT = perturbedGenerator hS hb C) ∧
        T.HasGrowthBound (ω + M ^ 2 * ‖C‖) M := by
  have hK : 0 ≤ M * ‖C‖ := mul_nonneg (zero_le_one.trans hb.one_le) (norm_nonneg C)
  simpa only [perturbedGenerator_def, ← mul_assoc, ← sq] using
    existsUnique_complexGenerator_eq_add_paper
      (C := LinearPMap.mk (S.complexGenerator hS).domain C.1) hS hb le_rfl hK fun μ hμ _ ↦
      ⟨(isResolventBoundedPerturbation_coe C).continuous_compResolventMap μ hμ,
        by simpa only [IsResolventBoundedPerturbation.compResolvent_def] using
          norm_compResolvent_le_mul_norm_div C hμ⟩

/-- The unique complex-linear `C₀`-semigroup on `X` generated by `perturbedGenerator hS hb C`. -/
def perturbedSemigroup (C : resolventBoundedSubmodule hS hb) : StronglyContinuousSemigroup X :=
  (existsUnique_perturbedSemigroup hS hb C).choose

/-- Unfolding equation for `perturbedSemigroup`. -/
theorem perturbedSemigroup_def (C : resolventBoundedSubmodule hS hb) :
    perturbedSemigroup hS hb C = (existsUnique_perturbedSemigroup hS hb C).choose := by rfl

/-- `perturbedSemigroup hS hb C` commutes with complex scalar multiplication. -/
theorem perturbedSemigroup_isComplexLinear (C : resolventBoundedSubmodule hS hb) :
    (perturbedSemigroup hS hb C).IsComplexLinear :=
  (existsUnique_perturbedSemigroup hS hb C).choose_spec.1.1.choose

@[simp]
theorem perturbedSemigroup_complexGenerator (C : resolventBoundedSubmodule hS hb) :
    (perturbedSemigroup hS hb C).complexGenerator (perturbedSemigroup_isComplexLinear hS hb C) =
      perturbedGenerator hS hb C :=
  (existsUnique_perturbedSemigroup hS hb C).choose_spec.1.1.choose_spec

/-- `perturbedSemigroup hS hb C` satisfies `HasGrowthBound (ω + M ^ 2 * ‖C‖) M`. -/
theorem perturbedSemigroup_hasGrowthBound (C : resolventBoundedSubmodule hS hb) :
    (perturbedSemigroup hS hb C).HasGrowthBound (ω + M ^ 2 * ‖C‖) M :=
  (existsUnique_perturbedSemigroup hS hb C).choose_spec.1.2

/-- Generator uniqueness for `perturbedSemigroup hS hb C`. -/
theorem eq_perturbedSemigroup_of_complexGenerator_eq {T : StronglyContinuousSemigroup X}
    {hS : S.IsComplexLinear} {hb : S.HasGrowthBound ω M} {C : resolventBoundedSubmodule hS hb}
    (hT : T.IsComplexLinear) (hgen : T.complexGenerator hT = perturbedGenerator hS hb C) :
    T = perturbedSemigroup hS hb C := by
  apply StronglyContinuousSemigroup.eq_of_generator_eq
  rw [← T.complexGenerator_restrictScalars hT, hgen,
    ← perturbedSemigroup_complexGenerator hS hb C,
    (perturbedSemigroup hS hb C).complexGenerator_restrictScalars]

@[simp]
theorem perturbedSemigroup_zero : perturbedSemigroup hS hb 0 = S :=
  (eq_perturbedSemigroup_of_complexGenerator_eq (C := 0) hS
    (perturbedGenerator_zero hS hb).symm).symm

private lemma one_sub_mul_inv_ne_zero {a μ : ℝ} (hμ : 0 < μ) (ha : a < μ) : 1 - a * μ⁻¹ ≠ 0 :=
  fun h0 ↦ (sub_pos.mpr ha).ne' <| by
    have := congrArg (· * μ) h0
    rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hμ.ne', mul_one, zero_mul] at this
    exact this

/-- **Sharp Yosida-distance bound on `𝒢ℒ_A(X)`.** For `C₁, C₂ : resolventBoundedSubmodule hS hb`,
`LinearPMap.yosidaDistance (perturbedGenerator hS hb C₁) (perturbedGenerator hS hb C₂) ≤
  ((M ^ 2 * ‖C₁ - C₂‖ : ℝ) : EReal)`. -/
theorem yosidaDistance_perturbedGenerator_le (C₁ C₂ : resolventBoundedSubmodule hS hb) :
    LinearPMap.yosidaDistance (perturbedGenerator hS hb C₁) (perturbedGenerator hS hb C₂) ≤
      ((M ^ 2 * ‖C₁ - C₂‖ : ℝ) : EReal) := by
  let A := S.complexGenerator hS
  set a₁ : ℝ := ω + M ^ 2 * ‖C₁‖; set a₂ : ℝ := ω + M * ‖C₂‖; set D : ℝ := M ^ 2 * ‖C₁ - C₂‖
  have hM1 : 1 ≤ M := hb.one_le; have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hrat_tendsto :
      Tendsto (fun μ : ℝ ↦ D / ((1 - a₁ * μ⁻¹) * (1 - a₂ * μ⁻¹)))
        atTop (𝓝 (D / ((1 - a₁ * 0) * (1 - a₂ * 0)))) :=
    tendsto_const_nhds.div
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero))) (by norm_num)
  simp only [mul_zero, sub_zero, mul_one, div_one] at hrat_tendsto
  set Λ₀ : ℝ := max 1 (|ω| + M ^ 2 * (‖C₁‖ + ‖C₂‖) + 1)
  have hpointwise (μ : ℝ) (hμ_big : Λ₀ < μ) :
      μ ^ 2 * ‖(perturbedGenerator hS hb C₁).resolvent (algebraMap ℝ ℂ μ) -
        (perturbedGenerator hS hb C₂).resolvent (algebraMap ℝ ℂ μ)‖ ≤
          D / ((1 - a₁ * μ⁻¹) * (1 - a₂ * μ⁻¹)) := by
    have hμ_pos : 0 < μ := zero_lt_one.trans ((le_max_left _ _).trans_lt hμ_big)
    have hmid : |ω| + M ^ 2 * (‖C₁‖ + ‖C₂‖) + 1 < μ := (le_max_right _ _).trans_lt hμ_big
    have hMC1 : M * ‖C₁‖ ≤ M ^ 2 * ‖C₁‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM_pos.le hM1)
        (norm_nonneg C₁)
    have hMC2 : M * ‖C₂‖ ≤ M ^ 2 * ‖C₂‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM_pos.le hM1)
        (norm_nonneg C₂)
    have hnn1 := mul_nonneg (sq_nonneg M) (norm_nonneg C₁)
    have hnn2 := mul_nonneg (sq_nonneg M) (norm_nonneg C₂)
    have hμω : ω < μ := by linarith [le_abs_self ω]
    have ha₁_lt : a₁ < μ := by dsimp only [a₁]; linarith [le_abs_self ω]
    have ha₂_lt : a₂ < μ := by dsimp only [a₂]; linarith [le_abs_self ω]
    have hMC1_lt : M * ‖C₁‖ < μ - ω := by linarith [le_abs_self ω]
    have hMC2_lt : M * ‖C₂‖ < μ - ω := by dsimp only [a₂] at ha₂_lt; linarith
    have hmem := S.mem_resolventSet_complexGenerator hS hb (Complex.ofReal_re μ ▸ hμω)
    have hr₁_lt := (norm_compResolvent_le_mul_norm_div C₁ hμω).trans_lt
      ((div_lt_one (sub_pos.mpr hμω)).mpr hMC1_lt)
    have hr₂_lt := (norm_compResolvent_le_mul_norm_div C₂ hμω).trans_lt
      ((div_lt_one (sub_pos.mpr hμω)).mpr hMC2_lt)
    rw [IsResolventBoundedPerturbation.compResolvent_def] at hr₁_lt hr₂_lt
    rw [Complex.coe_algebraMap]
    let dR := (perturbedGenerator hS hb C₁).resolvent (μ : ℂ) -
      (perturbedGenerator hS hb C₂).resolvent (μ : ℂ)
    let B₁₂ := (isResolventBoundedPerturbation_coe (C₁ - C₂)).compResolvent μ hμω
    let B₂ := (isResolventBoundedPerturbation_coe C₂).compResolvent μ hμω
    have hdR_id : dR = (perturbedGenerator hS hb C₁).resolvent (μ : ℂ) * B₁₂ + dR * B₂ := by
      have h2 := LinearPMap.resolvent_add_sub_resolvent_add
        (C₁ := LinearPMap.mk A.domain C₁.1) (C₂ := LinearPMap.mk A.domain C₂.1) hmem le_rfl le_rfl
        ((isResolventBoundedPerturbation_coe C₁).continuous_compResolventMap μ hμω)
        ((isResolventBoundedPerturbation_coe C₂).continuous_compResolventMap μ hμω) hr₁_lt hr₂_lt
      rw [← (isResolventBoundedPerturbation_coe C₁).compResolvent_def μ hμω,
        ← (isResolventBoundedPerturbation_coe C₂).compResolvent_def μ hμω,
        ← perturbedGenerator_def hS hb C₁, ← perturbedGenerator_def hS hb C₂] at h2
      have hsub_comp : (isResolventBoundedPerturbation_coe C₁).compResolvent μ hμω - B₂ = B₁₂ := by
        ext x; simp [B₂, B₁₂]
      calc dR = (perturbedGenerator hS hb C₁).resolvent (μ : ℂ) *
            (isResolventBoundedPerturbation_coe C₁).compResolvent μ hμω -
            (perturbedGenerator hS hb C₂).resolvent (μ : ℂ) * B₂ := h2
        _ = (perturbedGenerator hS hb C₁).resolvent (μ : ℂ) * B₁₂ + dR * B₂ := by
          rw [← hsub_comp, mul_sub]; dsimp only [dR, B₂]; rw [sub_mul]; abel
    have hR1_bound : ‖(perturbedGenerator hS hb C₁).resolvent (μ : ℂ)‖ ≤ M / (μ - a₁) := by
      rw [← perturbedSemigroup_complexGenerator hS hb C₁]
      have h0 := (perturbedSemigroup hS hb C₁).norm_resolvent_complexGenerator_le
        (perturbedSemigroup_isComplexLinear hS hb C₁)
        (perturbedSemigroup_hasGrowthBound hS hb C₁) (lambda := (μ : ℂ))
        (Complex.ofReal_re μ ▸ ha₁_lt)
      rwa [Complex.ofReal_re] at h0
    have hstep : ‖dR‖ ≤ (M / (μ - a₁)) * (M * ‖C₁ - C₂‖ / (μ - ω)) +
        ‖dR‖ * (M * ‖C₂‖ / (μ - ω)) :=
      (congrArg norm hdR_id).trans_le <| (norm_add_le _ _).trans <|
        (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans <| add_le_add
          (mul_le_mul hR1_bound (norm_compResolvent_le_mul_norm_div (C₁ - C₂) hμω)
            (norm_nonneg _) (div_nonneg hM_pos.le (sub_pos.mpr ha₁_lt).le))
          (mul_le_mul_of_nonneg_left (norm_compResolvent_le_mul_norm_div C₂ hμω) (norm_nonneg dR))
    have hdR_le : ‖dR‖ ≤
        ((M / (μ - a₁)) * (M * ‖C₁ - C₂‖ / (μ - ω))) / (1 - M * ‖C₂‖ / (μ - ω)) :=
      (le_div_iff₀ (sub_pos.mpr ((div_lt_one (sub_pos.mpr hμω)).mpr hMC2_lt))).mpr (by linarith)
    refine (mul_le_mul_of_nonneg_left hdR_le (sq_nonneg μ)).trans_eq ?_
    have hsubω : μ - ω ≠ 0 := (sub_pos.mpr hμω).ne'
    rw [show 1 - M * ‖C₂‖ / (μ - ω) = (μ - a₂) / (μ - ω) by
      dsimp only [a₂]; field_simp [hsubω]; ring]
    dsimp only [D]; have := hμ_pos.ne'
    field_simp [hsubω, (sub_pos.mpr ha₁_lt).ne', (sub_pos.mpr ha₂_lt).ne',
      one_sub_mul_inv_ne_zero hμ_pos ha₁_lt, one_sub_mul_inv_ne_zero hμ_pos ha₂_lt]
  rw [LinearPMap.yosidaDistance_def]
  refine (Filter.limsup_le_limsup ?_).trans_eq
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hrat_tendsto).limsup_eq
  filter_upwards [eventually_gt_atTop Λ₀] with μ hμ
  exact EReal.coe_le_coe_iff.mpr (hpointwise μ hμ)

/-- Quasi-contractive (`M = 1`) Yosida-distance specialization (`≤ ‖C₁ - C₂‖`). -/
theorem yosidaDistance_perturbedGenerator_le_of_one (hS : S.IsComplexLinear)
    (hb : S.HasGrowthBound ω 1) (C₁ C₂ : resolventBoundedSubmodule hS hb) :
    LinearPMap.yosidaDistance (perturbedGenerator hS hb C₁) (perturbedGenerator hS hb C₂) ≤
      ((‖C₁ - C₂‖ : ℝ) : EReal) := by
  simpa only [one_pow, one_mul] using yosidaDistance_perturbedGenerator_le hS hb C₁ C₂

end PerturbedYosida

/-! ### Section 2: Erratum 2 counterexamples on `ℂ` and `ℂ × ℂ` -/

section Erratum2Counterexamples

private lemma isResolventAt_smul_one_complex (a : ℂ) {μ : ℂ} (hμ : μ ≠ a) :
    LinearPMap.IsResolventAt (((a • (1 : ℂ →L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤) μ
      ((μ - a)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) := by
  have hsub : μ - a ≠ 0 := sub_ne_zero.mpr hμ
  refine ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
  · change μ * ((μ - a)⁻¹ * y) - a * ((μ - a)⁻¹ * y) = y
    exact (by ring : _ = ((μ - a) * (μ - a)⁻¹) * y).trans (by rw [mul_inv_cancel₀ hsub, one_mul])
  · change (μ - a)⁻¹ * (μ * (x : ℂ) - a * (x : ℂ)) = (x : ℂ)
    exact (by ring : _ = ((μ - a)⁻¹ * (μ - a)) * (x : ℂ)).trans
      (by rw [inv_mul_cancel₀ hsub, one_mul])

/-- **One-dimensional counterexample on `ℂ` to unprefactored Yosida-distance domination (`M = 2`).**
For `S = id ℂ` with `HasGrowthBound 0 2`, `C₁ = ofCLM hS hb 1`, and `C₂ = 0`, we have
`‖C₁ - C₂‖ = 1 / 2` whereas `LinearPMap.yosidaDistance (A + C₁) (A + C₂) = 1`. -/
theorem erratum2_yosidaDistance_counterexample_complex :
    let S := StronglyContinuousSemigroup.id ℂ
    let hS : S.IsComplexLinear :=
      StronglyContinuousSemigroup.isComplexLinear_iff S |>.mpr fun t z x ↦ by simp [S]
    let hb : S.HasGrowthBound 0 2 :=
      StronglyContinuousSemigroup.id_hasGrowthBound.mono_const (by norm_num)
    let C₁ := ofCLM hS hb (1 : ℂ →L[ℂ] ℂ)
    let C₂ : resolventBoundedSubmodule hS hb := 0
    ‖C₁ - C₂‖ = 1 / 2 ∧
      LinearPMap.yosidaDistance (perturbedGenerator hS hb C₁) (perturbedGenerator hS hb C₂) = 1 ∧
      ¬ LinearPMap.yosidaDistance (perturbedGenerator hS hb C₁) (perturbedGenerator hS hb C₂) ≤
          ((‖C₁ - C₂‖ : ℝ) : EReal) := by
  intro S hS hb C₁ C₂
  have hgen0 : S.complexGenerator hS =
      (((0 : ℂ) • (1 : ℂ →L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤ := by
    refine S.complexGenerator_eq_of_generator_eq_restrictScalars hS ?_
    rw [StronglyContinuousSemigroup.id_generator_eq_zero, zero_smul]
    exact LinearPMap.ext (by ext; simp) fun _ _ _ ↦ by rw [LinearPMap.restrictScalars_apply]; rfl
  have hnorm_C : ‖C₁ - C₂‖ = 1 / 2 := by
    have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
    rw [sub_zero, resolventBoundedSubmodule_norm_def]
    have hconst : (fun μ : Set.Ioi (0 : ℝ) ↦ ‖(((μ : ℝ) - (0 : ℝ) : ℂ) •
        (isResolventBoundedPerturbation_coe C₁).compResolvent (μ : ℝ)
          (Set.mem_Ioi.mp μ.2))‖) = fun _ ↦ 1 := funext fun μ ↦ by
      have hμ_pos : 0 < (μ : ℝ) := Set.mem_Ioi.mp μ.2
      have hcomp : (isResolventBoundedPerturbation_coe C₁).compResolvent (μ : ℝ) hμ_pos =
          ((μ : ℝ) : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ) := ContinuousLinearMap.ext fun x ↦ by
        rw [IsResolventBoundedPerturbation.compResolvent_apply]
        dsimp only [C₁]; rw [ofCLM_apply]; dsimp only
        rw [hgen0, LinearPMap.resolvent_eq_of_isResolventAt
          (isResolventAt_smul_one_complex 0 (Complex.ofReal_ne_zero.mpr hμ_pos.ne')), sub_zero,
          one_apply_eq_self]
      rw [hcomp, Complex.ofReal_zero, sub_zero, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hμ_pos.ne'), one_smul,
        ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id]
    rw [hconst, ciSup_const]; norm_num
  have hpert1 : perturbedGenerator hS hb C₁ =
      (((1 : ℂ) • (1 : ℂ →L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤ := by
    rw [perturbedGenerator_ofCLM, hgen0, zero_smul, one_smul]
    exact LinearPMap.ext (by ext; simp [LinearPMap.add_domain]) fun _ _ _ ↦ by
      rw [LinearPMap.add_apply]; simp
  have hdY : LinearPMap.yosidaDistance (perturbedGenerator hS hb C₁)
      (perturbedGenerator hS hb C₂) = 1 := by
    have h1_ev : ∀ᶠ μ : ℝ in atTop, (μ : ℂ) ∈ (perturbedGenerator hS hb C₁).resolventSet := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with μ hμ; rw [hpert1]
      exact (isResolventAt_smul_one_complex 1 fun h ↦ by
        have := Complex.ofReal_injective (by simpa using h); linarith).mem_resolventSet
    have h0_ev : ∀ᶠ μ : ℝ in atTop, (μ : ℂ) ∈ (perturbedGenerator hS hb C₂).resolventSet := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with μ hμ; rw [perturbedGenerator_zero, hgen0]
      exact (isResolventAt_smul_one_complex 0
        (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hμ).ne')).mem_resolventSet
    rw [← LinearPMap.yosidaDistance_restrictScalars h1_ev h0_ev,
      show (perturbedGenerator hS hb C₁).restrictScalars ℝ =
        (((1 : ℝ) • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).toPMap ⊤ by
        rw [hpert1]; exact LinearPMap.ext (by ext; simp) fun _ _ _ ↦ by
          rw [LinearPMap.restrictScalars_apply]; simp,
      show (perturbedGenerator hS hb C₂).restrictScalars ℝ =
        (((0 : ℝ) • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).toPMap ⊤ by
        rw [perturbedGenerator_zero, hgen0]; exact LinearPMap.ext (by ext; simp) fun _ _ _ ↦ by
          rw [LinearPMap.restrictScalars_apply]; simp,
      yosidaDistance_smul_one_toPMap 1 0]
    norm_num
  refine ⟨hnorm_C, hdY, ?_⟩
  rw [hdY, hnorm_C]; change ¬ (((1 : ℝ) : EReal) ≤ ((1 / 2 : ℝ) : EReal))
  rw [EReal.coe_le_coe_iff]; norm_num

private lemma pmap_apply_congr {𝕜 E F : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] {A B : E →ₗ.[𝕜] F} (h : A = B) (x : E) (hx : x ∈ A.domain) :
    A ⟨x, hx⟩ = B ⟨x, h ▸ hx⟩ := by subst h; rfl

private def upperTriR (a : ℂ) (μ : ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  ((μ⁻¹ • ContinuousLinearMap.fst ℂ ℂ ℂ) +
    ((μ * (μ - a))⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
    ((μ - a)⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ)

private lemma isResolventAt_upperTri {A : (ℂ × ℂ) →ₗ.[ℂ] (ℂ × ℂ)} {a μ : ℂ}
    (hdom : A.domain = ⊤) (hA : ∀ (p : ℂ × ℂ) (hp : p ∈ A.domain), A ⟨p, hp⟩ = (p.2, a * p.2))
    (hμ : μ ≠ 0) (hμa : μ - a ≠ 0) : LinearPMap.IsResolventAt A μ (upperTriR a μ) := by
  refine ⟨fun _ ↦ by rw [hdom]; exact Submodule.mem_top, fun ⟨u, v⟩ ↦ ?_, fun ⟨⟨x, y⟩, hp⟩ ↦ ?_⟩
  · rw [hA]; exact Prod.ext
      (by change μ * (μ⁻¹ * u + (μ * (μ - a))⁻¹ * v) - (μ - a)⁻¹ * v = u
          field_simp [hμ, hμa]; ring)
      (by change μ * ((μ - a)⁻¹ * v) - a * ((μ - a)⁻¹ * v) = v; field_simp [hμa])
  · rw [hA (x, y) hp]; exact Prod.ext
      (by change μ⁻¹ * (μ * x - y) + (μ * (μ - a))⁻¹ * (μ * y - a * y) = x
          field_simp [hμ, hμa]; ring)
      (by change (μ - a)⁻¹ * (μ * y - a * y) = y; field_simp [hμa])

private lemma opNorm_eq_of_snd {T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hT : ∀ p : ℂ × ℂ, T p = ((a : ℂ) * p.2, (b : ℂ) * p.2)) : ‖T‖ = b := by
  have hb : 0 ≤ b := ha.trans hab
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hb fun p ↦ ?_) ?_
  · rw [hT p, Prod.norm_def, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact max_le ((mul_le_mul_of_nonneg_right hab (norm_nonneg p.2)).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le p) hb)) (mul_le_mul_of_nonneg_left (norm_snd_le p) hb)
  · have hle := T.le_opNorm (0, 1)
    rwa [show ‖((0 : ℂ), (1 : ℂ))‖ = 1 by simp [Prod.norm_def], mul_one, hT (0, 1), mul_one,
      mul_one, Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, max_eq_right hab] at hle

/-- **Sharp-`M` counterexample on `ℂ × ℂ` (`tightTwoSemigroup`) to unprefactored Yosida-distance
domination**: at optimal uniform growth constant `M = 2` (`ω = 0`), `‖C₁ - C₂‖ = 1 / 2` whereas
`LinearPMap.yosidaDistance (A + C₁) (A + C₂) = 1`. -/
theorem erratum2_yosidaDistance_counterexample_tightTwo :
    let B : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (0 : (ℂ × ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
    let C₁ := ofCLM tightTwoSemigroup_isComplexLinear tightTwoSemigroup_hasGrowthBound B
    let C₂ : resolventBoundedSubmodule tightTwoSemigroup_isComplexLinear
      tightTwoSemigroup_hasGrowthBound := 0
    ‖C₁ - C₂‖ = 1 / 2 ∧
      LinearPMap.yosidaDistance
        (perturbedGenerator tightTwoSemigroup_isComplexLinear tightTwoSemigroup_hasGrowthBound C₁)
        (perturbedGenerator tightTwoSemigroup_isComplexLinear tightTwoSemigroup_hasGrowthBound C₂) =
          1 ∧
      ¬ LinearPMap.yosidaDistance
          (perturbedGenerator tightTwoSemigroup_isComplexLinear
            tightTwoSemigroup_hasGrowthBound C₁)
          (perturbedGenerator tightTwoSemigroup_isComplexLinear
            tightTwoSemigroup_hasGrowthBound C₂) ≤ ((‖C₁ - C₂‖ : ℝ) : EReal) := by
  intro B C₁ C₂
  let hS := tightTwoSemigroup_isComplexLinear; let hb := tightTwoSemigroup_hasGrowthBound
  have hR0_at {μ : ℝ} (hμ : 0 < μ) : LinearPMap.IsResolventAt
      (tightTwoSemigroup.complexGenerator hS) (μ : ℂ) (upperTriR (-1) (μ : ℂ)) := by
    refine isResolventAt_upperTri (by rw [tightTwoSemigroup_complexGenerator]; rfl) (fun p hp ↦ ?_)
      (Complex.ofReal_ne_zero.mpr hμ.ne') ?_
    · rw [pmap_apply_congr tightTwoSemigroup_complexGenerator p hp]; simp
    · rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hR1_at {μ : ℝ} (hμ : 0 < μ) :
      LinearPMap.IsResolventAt (perturbedGenerator hS hb C₁) (μ : ℂ) (upperTriR 0 (μ : ℂ)) := by
    have hμc := Complex.ofReal_ne_zero.mpr hμ.ne'
    refine isResolventAt_upperTri
      (by rw [perturbedGenerator_domain, tightTwoSemigroup_complexGenerator]; rfl)
      (fun p hp ↦ ?_) hμc (by simpa using hμc)
    have hpA : p ∈ (tightTwoSemigroup.complexGenerator hS).domain := by
      rwa [perturbedGenerator_domain] at hp
    change (tightTwoSemigroup.complexGenerator hS + LinearPMap.mk _ C₁.1) ⟨p, hp⟩ = (p.2, 0 * p.2)
    rw [LinearPMap.add_apply]
    have hA : tightTwoSemigroup.complexGenerator hS ⟨p, hpA⟩ = (p.2, -p.2) := by
      rw [pmap_apply_congr tightTwoSemigroup_complexGenerator p hpA]; exact tightTwoGenOp_apply p
    have hB : C₁.1 ⟨p, hpA⟩ = (0, p.2) := ofCLM_apply hS hb B ⟨p, hpA⟩
    change tightTwoSemigroup.complexGenerator hS ⟨p, hpA⟩ + C₁.1 ⟨p, hpA⟩ = _
    rw [hA, hB]; ext <;> simp
  have hcomp_norm (μ : ℝ) (hμ : 0 < μ) :
      ‖(isResolventBoundedPerturbation_coe C₁).compResolvent μ hμ‖ = (μ + 1)⁻¹ :=
    opNorm_eq_of_snd le_rfl (by positivity) fun p ↦ by
      rw [IsResolventBoundedPerturbation.compResolvent_apply]
      dsimp only [C₁]; rw [ofCLM_apply]; dsimp only
      rw [LinearPMap.resolvent_eq_of_isResolventAt (hR0_at hμ)]
      dsimp only [B, upperTriR]; push_cast; simp [sub_neg_eq_add]
  have hlim1 : Tendsto (fun μ : ℝ ↦ (1 + μ⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero, inv_one] using
      (tendsto_const_nhds.add tendsto_inv_atTop_zero).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hsup_one : (⨆ μ : Set.Ioi (0 : ℝ), ((μ : ℝ) - 0) *
      ‖(isResolventBoundedPerturbation_coe C₁).compResolvent (μ : ℝ)
        (Set.mem_Ioi.mp μ.2)‖) = 1 := by
    have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
    have hbdd := (isResolventBoundedPerturbation_coe C₁).bddAbove_mul_norm_compResolvent
    refine le_antisymm (ciSup_le fun (μ : Set.Ioi (0 : ℝ)) ↦ ?_) (le_of_tendsto hlim1 ?_)
    · have hμ : 0 < (μ : ℝ) := Set.mem_Ioi.mp μ.2
      rw [sub_zero, hcomp_norm μ.1 hμ, ← div_eq_mul_inv]
      exact (div_le_one (by linarith)).mpr (by linarith)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
      have hval := le_ciSup hbdd ⟨μ, hμ⟩; rw [sub_zero, hcomp_norm μ hμ] at hval
      rwa [show (1 + μ⁻¹)⁻¹ = μ * (μ + 1)⁻¹ by
        field_simp [hμ.ne', (by positivity : μ + 1 ≠ 0), (by positivity : 1 + μ⁻¹ ≠ 0)]]
  have hnorm_C : ‖C₁ - C₂‖ = 1 / 2 := by
    rw [sub_zero, resolventBoundedSubmodule_norm_eq_inv_mul_iSup, hsup_one]; norm_num
  have hdY : LinearPMap.yosidaDistance (perturbedGenerator hS hb C₁)
      (perturbedGenerator hS hb C₂) = 1 := by
    have htend : Tendsto (fun μ : ℝ ↦ μ ^ 2 *
        ‖(perturbedGenerator hS hb C₁).resolvent (algebraMap ℝ ℂ μ) -
          (perturbedGenerator hS hb C₂).resolvent (algebraMap ℝ ℂ μ)‖) atTop (𝓝 1) := by
      refine hlim1.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with μ hμ1
      have hμ_pos : 0 < μ := zero_lt_one.trans hμ1
      have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
      have hμ1_ne : (μ : ℂ) + 1 ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      rw [Complex.coe_algebraMap, perturbedGenerator_zero,
        LinearPMap.resolvent_eq_of_isResolventAt (hR1_at hμ_pos),
        LinearPMap.resolvent_eq_of_isResolventAt (hR0_at hμ_pos)]
      have hle_inv : (μ ^ 2 * (μ + 1))⁻¹ ≤ (μ * (μ + 1))⁻¹ := inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by rw [sq]; exact le_mul_of_one_le_left hμ_pos.le hμ1.le)
          (by positivity))
      rw [opNorm_eq_of_snd (by positivity) hle_inv fun ⟨u, v⟩ ↦ Prod.ext
        (by change ((μ : ℂ)⁻¹ * u + ((μ : ℂ) * ((μ : ℂ) - 0))⁻¹ * v) -
              ((μ : ℂ)⁻¹ * u + ((μ : ℂ) * ((μ : ℂ) - (-1)))⁻¹ * v) = _
            rw [sub_zero, sub_neg_eq_add]; push_cast; field_simp [hμ_ne, hμ1_ne]; ring)
        (by change ((μ : ℂ) - 0)⁻¹ * v - ((μ : ℂ) - (-1))⁻¹ * v = _
            rw [sub_zero, sub_neg_eq_add]; push_cast; field_simp [hμ_ne, hμ1_ne]; ring)]
      field_simp [hμ_pos.ne', (by positivity : μ + 1 ≠ 0), (by positivity : 1 + μ⁻¹ ≠ 0)]
    rw [LinearPMap.yosidaDistance_def]
    exact (continuous_coe_real_ereal.continuousAt.tendsto.comp htend).limsup_eq
  refine ⟨hnorm_C, hdY, ?_⟩
  rw [hdY, hnorm_C]; change ¬ (((1 : ℝ) : EReal) ≤ ((1 / 2 : ℝ) : EReal))
  rw [EReal.coe_le_coe_iff]; norm_num

/-- **Negative-exponent counterexample on `ℂ` to `e ^ (4 * ω₀ * t)` semigroup comparison.** For the
exponentially stable semigroup `S = (id ℂ).expShift 10` (`M = 1`, `ω = -10`), `C₁ = 0`,
`C₂ = ofCLM hS hb ((1 / 2 : ℂ) • 1)`, and `ε₀ = 1`, we have `‖C₁ - C₂‖ < ε₀` and
`ω₀ := ω + M ^ 2 * (‖C₁‖ + ε₀) = -9 < 0`, yet at `t = 1` the `e ^ (4 * ω₀ * t)` bound fails
(`e ^ (-36)` decays four times too fast compared to the true `e ^ (ω₀ * t)` rate). -/
theorem erratum3_semigroup_sub_exp_four_counterexample :
    let S := (StronglyContinuousSemigroup.id ℂ).expShift 10
    ∃ (hS : S.IsComplexLinear) (hb : S.HasGrowthBound (-10) 1),
      let C₁ : resolventBoundedSubmodule hS hb := 0
      let C₂ : resolventBoundedSubmodule hS hb := ofCLM hS hb ((1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ))
      let ε₀ : ℝ := 1
      let ω₀ : ℝ := (-10 : ℝ) + 1 ^ 2 * (‖C₁‖ + ε₀)
      ‖C₁ - C₂‖ < ε₀ ∧
        ¬ ‖perturbedSemigroup hS hb C₁ 1 - perturbedSemigroup hS hb C₂ 1‖ ≤
            (1 : ℝ) * 1 ^ 4 * Real.exp (4 * ω₀ * 1) * ‖C₁ - C₂‖ ∧
        ¬ ‖perturbedSemigroup hS hb C₁ 1 - perturbedSemigroup hS hb C₂ 1‖ ≤
            (1 : ℝ) * 1 ^ 2 * Real.exp (4 * ω₀ * 1) * ‖C₁ - C₂‖ := by
  intro S
  have hS : S.IsComplexLinear :=
    StronglyContinuousSemigroup.isComplexLinear_iff S |>.mpr fun t z x ↦ by simp [S]; ring
  have hb : S.HasGrowthBound (-10) 1 := by
    simpa [S] using (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift (lambda := 10)
  refine ⟨hS, hb, ?_⟩
  intro C₁ C₂ ε₀ ω₀
  have hω₀ : ω₀ = -9 := by dsimp only [ω₀, C₁, ε₀]; rw [norm_zero]; norm_num
  have hC₂_le : ‖C₁ - C₂‖ ≤ 1 / 2 := by
    dsimp only [C₁, C₂]; rw [zero_sub, norm_neg]
    refine (norm_ofCLM_apply_le hS hb _).trans ?_
    rw [norm_smul, ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id]; norm_num
  have hlt_ε : ‖C₁ - C₂‖ < ε₀ := hC₂_le.trans_lt (by dsimp only [ε₀]; norm_num)
  let S' := (StronglyContinuousSemigroup.id ℂ).expShift (19 / 2)
  have hdomS : S.domain = ⊤ := by
    ext x
    simp [← S.generator_domain, S, StronglyContinuousSemigroup.generator_expShift,
      LinearPMap.subScalar_domain, StronglyContinuousSemigroup.id_generator_eq_zero]
  have hpert2 : perturbedSemigroup hS hb C₂ = S' := by
    apply StronglyContinuousSemigroup.eq_of_generator_eq
    rw [← (perturbedSemigroup hS hb C₂).complexGenerator_restrictScalars
      (perturbedSemigroup_isComplexLinear hS hb C₂), perturbedSemigroup_complexGenerator]
    dsimp only [C₂, S']
    rw [perturbedGenerator_ofCLM, StronglyContinuousSemigroup.generator_expShift,
      StronglyContinuousSemigroup.id_generator_eq_zero]
    refine LinearPMap.ext
      (by ext x; simp [LinearPMap.add_domain, S.mem_complexDomain_iff hS, hdomS,
        LinearPMap.subScalar_domain])
      fun x hx _ ↦ ?_
    have hxS : x ∈ S.domain := by rw [hdomS]; trivial
    have hxA : x ∈ (S.complexGenerator hS).domain := by
      rwa [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]
    have hSx : S.complexGenerator hS ⟨x, hxA⟩ = (-10 : ℝ) • x := by
      rw [S.complexGenerator_apply hS ⟨x, hxA⟩]
      have hgenS : S.generator =
          LinearPMap.subScalar (StronglyContinuousSemigroup.id ℂ).generator 10 :=
        (StronglyContinuousSemigroup.id ℂ).generator_expShift 10
      rw [StronglyContinuousSemigroup.id_generator_eq_zero] at hgenS
      have happ := pmap_apply_congr hgenS x (by rwa [S.generator_domain])
      simpa [LinearPMap.subScalar_apply, sub_eq_add_neg] using happ
    rw [LinearPMap.restrictScalars_apply]
    change S.complexGenerator hS ⟨x, hxA⟩ + (1 / 2 : ℂ) * x = _
    rw [hSx, LinearPMap.subScalar_apply]
    simp only [LinearPMap.zero_apply, zero_sub, Complex.real_smul]
    push_cast; ring
  have hdiff_norm : (1 / 2 : ℝ) * Real.exp (-10) ≤
      ‖perturbedSemigroup hS hb C₁ 1 - perturbedSemigroup hS hb C₂ 1‖ := by
    have heval : (perturbedSemigroup hS hb C₁ 1 - perturbedSemigroup hS hb C₂ 1) (1 : ℂ) =
        (((Real.exp (-10) - Real.exp (-(19 / 2))) : ℝ) : ℂ) := by
      dsimp only [C₁]
      rw [sub_apply, perturbedSemigroup_zero, hpert2]
      simp only [S, S', StronglyContinuousSemigroup.expShift_apply_apply, NNReal.coe_one, mul_one,
        StronglyContinuousSemigroup.id_apply, ContinuousLinearMap.id_apply, Complex.real_smul,
        mul_one]
      push_cast; ring
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (1 / 2) - 1 := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hident : Real.exp (-(19 / 2 : ℝ)) - Real.exp (-10) =
        Real.exp (-10) * (Real.exp (1 / 2) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; norm_num
    have hpos : 0 ≤ Real.exp (-(19 / 2 : ℝ)) - Real.exp (-10) := by
      rw [hident]; exact mul_nonneg (Real.exp_nonneg _) (by linarith)
    calc (1 / 2 : ℝ) * Real.exp (-10)
        ≤ (Real.exp (1 / 2) - 1) * Real.exp (-10) :=
          mul_le_mul_of_nonneg_right hexp_half (Real.exp_nonneg _)
      _ = Real.exp (-(19 / 2 : ℝ)) - Real.exp (-10) := by rw [hident]; ring
      _ = ‖(((Real.exp (-10) - Real.exp (-(19 / 2))) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, ← abs_neg, neg_sub, abs_of_nonneg hpos]
      _ = ‖(perturbedSemigroup hS hb C₁ 1 - perturbedSemigroup hS hb C₂ 1) (1 : ℂ)‖ := by
          rw [heval]
      _ ≤ ‖perturbedSemigroup hS hb C₁ 1 - perturbedSemigroup hS hb C₂ 1‖ * ‖(1 : ℂ)‖ :=
          (perturbedSemigroup hS hb C₁ 1 - perturbedSemigroup hS hb C₂ 1).le_opNorm 1
      _ = ‖perturbedSemigroup hS hb C₁ 1 - perturbedSemigroup hS hb C₂ 1‖ := by
          rw [norm_one, mul_one]
  have hrhs_lt : Real.exp (-36) * ‖C₁ - C₂‖ < (1 / 2 : ℝ) * Real.exp (-10) := by
    calc Real.exp (-36) * ‖C₁ - C₂‖
        ≤ Real.exp (-36) * (1 / 2) := mul_le_mul_of_nonneg_left hC₂_le (Real.exp_nonneg _)
      _ = (1 / 2) * Real.exp (-36) := by ring
      _ < (1 / 2) * Real.exp (-10) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) (by norm_num)
  have hnot : ¬ ‖perturbedSemigroup hS hb C₁ 1 - perturbedSemigroup hS hb C₂ 1‖ ≤
      Real.exp (-36) * ‖C₁ - C₂‖ := not_le.mpr (hrhs_lt.trans_le hdiff_norm)
  refine ⟨hlt_ε, ?_, ?_⟩ <;>
    simpa only [hω₀, one_pow, one_mul, mul_one, show (4 : ℝ) * -9 = -36 by norm_num] using hnot

end Erratum2Counterexamples

/-! ### Section 3: Spectral characterizations and persistence under `𝒢ℒ_A(X)` perturbations -/

section DichotomyBridges

/-- **Projection `P = 1` characterization of uniform exponential stability.** -/
theorem isUniformlyExponentiallyStable_iff_hasExponentialDichotomy_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.IsUniformlyExponentiallyStable ↔
      ∃ N : ℝ, 0 < N ∧ ∃ α : ℝ, 0 < α ∧
        (∀ t : ℝ≥0, S.complexLinearOperator hS t * (1 : X →L[ℂ] X) =
          (1 : X →L[ℂ] X) * S.complexLinearOperator hS t) ∧
        (∀ (t : ℝ≥0) (x : LinearMap.range (1 : X →L[ℂ] X).toLinearMap),
          ‖S t (x : X)‖ ≤ N * Real.exp (-α * (t : ℝ)) * ‖x‖) ∧
        (∀ t : ℝ≥0, ∃ e : LinearMap.ker (1 : X →L[ℂ] X).toLinearMap ≃L[ℂ]
            LinearMap.ker (1 : X →L[ℂ] X).toLinearMap,
          (∀ x : LinearMap.ker (1 : X →L[ℂ] X).toLinearMap, (e x : X) = S t (x : X)) ∧
          ∀ x : LinearMap.ker (1 : X →L[ℂ] X).toLinearMap,
            ‖e.symm x‖ ≤ N * Real.exp (-α * (t : ℝ)) * ‖x‖) := by
  constructor
  · intro h; obtain ⟨α, hα, M, hb⟩ := S.isUniformlyExponentiallyStable_iff.mp h
    refine ⟨M, zero_lt_one.trans_le hb.one_le, α, hα, fun _ ↦ by rw [mul_one, one_mul],
      fun t x ↦ ((S t).le_opNorm (x : X)).trans ?_,
      fun t ↦ ⟨ContinuousLinearEquiv.refl ℂ _, fun x ↦ ?_, fun x ↦ ?_⟩⟩
    · rw [Submodule.norm_coe]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [S.realOperator_coe] using hb.bound (t : ℝ) t.coe_nonneg) (norm_nonneg x)
    · change (x : X) = S t (x : X); rw [show (x : X) = 0 from x.2, ContinuousLinearMap.map_zero]
    · rw [show x = 0 from Subtype.ext x.2, ContinuousLinearEquiv.map_zero, norm_zero, mul_zero]
  · rintro ⟨N, hN, α, hα, -, hstab, -⟩
    refine S.isUniformlyExponentiallyStable_iff.mpr ⟨α, hα, max 1 N, ?_⟩
    refine StronglyContinuousSemigroup.hasGrowthBound_of_bound (le_max_left 1 N) fun t ht ↦ ?_
    rw [S.realOperator_def]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    let y : LinearMap.range (1 : X →L[ℂ] X).toLinearMap := ⟨x, ⟨x, rfl⟩⟩
    have hy : ‖y‖ = ‖x‖ := Submodule.norm_coe y
    calc ‖S t.toNNReal x‖ ≤ N * Real.exp (-α * (t.toNNReal : ℝ)) * ‖y‖ := hstab t.toNNReal y
      _ = N * Real.exp (-α * t) * ‖x‖ := by rw [Real.coe_toNNReal t ht, hy]
      _ ≤ max 1 N * Real.exp (-α * t) * ‖x‖ := by gcongr; exact le_max_right 1 N

/-- **Unit-circle set-intersection spectral characterization of exponential dichotomy.** -/
theorem hasExponentialDichotomy_iff_spectrum_inter_unitCircle_eq_empty
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.HasExponentialDichotomy hS ↔
      spectrum ℂ (S.complexLinearOperator hS 1) ∩ {z : ℂ | ‖z‖ = 1} = ∅ := by
  rw [S.hasExponentialDichotomy_iff_disjoint_spectrum_unitCircle hS,
    show Metric.sphere (0 : ℂ) 1 = {z : ℂ | ‖z‖ = 1} by ext z; exact mem_sphere_zero_iff_norm,
    Set.disjoint_iff_inter_eq_empty]

end DichotomyBridges

section Persistence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : StronglyContinuousSemigroup X} {ω M : ℝ}
  (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M)

/-- **Quantitative semigroup comparison bound on `𝒢ℒ_A(X)`.** -/
theorem norm_perturbedSemigroup_sub_le (C₁ C₂ : resolventBoundedSubmodule hS hb) (t : ℝ≥0) :
    ‖perturbedSemigroup hS hb C₁ t - perturbedSemigroup hS hb C₂ t‖ ≤
      (t : ℝ) * M ^ 4 * Real.exp ((ω + M ^ 2 * max ‖C₁‖ ‖C₂‖) * (t : ℝ)) * ‖C₁ - C₂‖ := by
  set ω₀ : ℝ := ω + M ^ 2 * max ‖C₁‖ ‖C₂‖
  have hb₁ : (perturbedSemigroup hS hb C₁).HasGrowthBound ω₀ M :=
    (perturbedSemigroup_hasGrowthBound hS hb C₁).mono_omega
      (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg M)) ω)
  have hb₂ : (perturbedSemigroup hS hb C₂).HasGrowthBound ω₀ M :=
    (perturbedSemigroup_hasGrowthBound hS hb C₂).mono_omega
      (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg M)) ω)
  have hdY := yosidaDistance_perturbedGenerator_le hS hb C₁ C₂
  rw [← perturbedSemigroup_complexGenerator hS hb C₁,
    ← perturbedSemigroup_complexGenerator hS hb C₂] at hdY
  exact (norm_sub_le_of_yosidaDistance_complexGenerator_le
    (perturbedSemigroup_isComplexLinear hS hb C₁) (perturbedSemigroup_isComplexLinear hS hb C₂)
    hb₁ hb₂ hdY t).trans_eq (by ring)

/-- Ball-radius form of `norm_perturbedSemigroup_sub_le` when `‖C₁ - C₂‖ ≤ ε₀`. -/
theorem norm_perturbedSemigroup_sub_le_of_norm_sub_le {ε₀ : ℝ}
    {C₁ C₂ : resolventBoundedSubmodule hS hb} (hε : ‖C₁ - C₂‖ ≤ ε₀) (t : ℝ≥0) :
    ‖perturbedSemigroup hS hb C₁ t - perturbedSemigroup hS hb C₂ t‖ ≤
      (t : ℝ) * M ^ 4 * Real.exp ((ω + M ^ 2 * (‖C₁‖ + ε₀)) * (t : ℝ)) * ‖C₁ - C₂‖ := by
  have hmax : max ‖C₁‖ ‖C₂‖ ≤ ‖C₁‖ + ε₀ := max_le
    (le_add_of_nonneg_right ((norm_nonneg (C₁ - C₂)).trans hε))
    ((by abel_nf : ‖C₂‖ = ‖C₁ - (C₁ - C₂)‖).trans_le
      ((norm_sub_le _ _).trans (add_le_add_right hε ‖C₁‖)))
  refine (norm_perturbedSemigroup_sub_le hS hb C₁ C₂ t).trans ?_
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hmax (sq_nonneg M)) ω) t.coe_nonneg)
  gcongr

/-- When `0 ≤ ω + M ^ 2 * (‖C₁‖ + ε₀)`, the sharp `e ^ (ω₀ * t)` estimate in
`norm_perturbedSemigroup_sub_le_of_norm_sub_le` implies the weaker `e ^ (4 * ω₀ * t)` bound with
the `M ^ 4` prefactor. -/
theorem norm_perturbedSemigroup_sub_le_exp_four_of_nonneg {ε₀ : ℝ}
    {C₁ C₂ : resolventBoundedSubmodule hS hb} (hε : ‖C₁ - C₂‖ ≤ ε₀)
    (hω₀ : 0 ≤ ω + M ^ 2 * (‖C₁‖ + ε₀)) (t : ℝ≥0) :
    ‖perturbedSemigroup hS hb C₁ t - perturbedSemigroup hS hb C₂ t‖ ≤
      (t : ℝ) * M ^ 4 * Real.exp (4 * (ω + M ^ 2 * (‖C₁‖ + ε₀)) * (t : ℝ)) * ‖C₁ - C₂‖ := by
  refine (norm_perturbedSemigroup_sub_le_of_norm_sub_le hS hb hε t).trans ?_
  have hexp : Real.exp ((ω + M ^ 2 * (‖C₁‖ + ε₀)) * (t : ℝ)) ≤
      Real.exp (4 * (ω + M ^ 2 * (‖C₁‖ + ε₀)) * (t : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [t.coe_nonneg])
  gcongr

/-- **Persistence of exponential dichotomy in `𝒢ℒ_A(X)`.** -/
theorem exists_delta_hasExponentialDichotomy_perturbedSemigroup
    {C₁ : resolventBoundedSubmodule hS hb}
    (hd : (perturbedSemigroup hS hb C₁).HasExponentialDichotomy
      (perturbedSemigroup_isComplexLinear hS hb C₁)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C₂ : resolventBoundedSubmodule hS hb,
      ‖C₁ - C₂‖ < δ → (perturbedSemigroup hS hb C₂).HasExponentialDichotomy
        (perturbedSemigroup_isComplexLinear hS hb C₂) := by
  obtain ⟨η, hη, hpersist⟩ := hd.exists_delta_hasExponentialDichotomy
  have hM : 0 < M := zero_lt_one.trans_le hb.one_le
  set K : ℝ := M ^ 4 * Real.exp ((ω + M ^ 2 * (‖C₁‖ + 1)) * 1)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨min 1 (η / K), lt_min zero_lt_one (div_pos hη hK_pos), fun C₂ hlt ↦
    hpersist _ (perturbedSemigroup_isComplexLinear hS hb C₂) ?_⟩
  rw [StronglyContinuousSemigroup.norm_complexLinearOperator_sub]
  exact (norm_perturbedSemigroup_sub_le_of_norm_sub_le hS hb
    (hlt.trans_le (min_le_left _ _)).le 1).trans_lt <|
    (by dsimp only [K]; simp : _ = K * ‖C₁ - C₂‖).trans_lt <|
      (mul_lt_mul_of_pos_left (hlt.trans_le (min_le_right _ _)) hK_pos).trans_eq
        (mul_div_cancel₀ η hK_pos.ne')

/-- **Persistence of uniform exponential stability in `𝒢ℒ_A(X)`.** -/
theorem exists_delta_isUniformlyExponentiallyStable_perturbedSemigroup
    {C₁ : resolventBoundedSubmodule hS hb}
    (hst : (perturbedSemigroup hS hb C₁).IsUniformlyExponentiallyStable) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C₂ : resolventBoundedSubmodule hS hb,
      ‖C₁ - C₂‖ < δ → (perturbedSemigroup hS hb C₂).IsUniformlyExponentiallyStable := by
  obtain ⟨n₀, η, hn₀, hη, hpersist⟩ := hst.exists_time_delta_isUniformlyExponentiallyStable
  have hM : 0 < M := zero_lt_one.trans_le hb.one_le
  have hn₀_pos : 0 < (n₀ : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hn₀
  set K : ℝ := (n₀ : ℝ) * M ^ 4 * Real.exp ((ω + M ^ 2 * (‖C₁‖ + 1)) * (n₀ : ℝ))
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨min 1 (η / K), lt_min zero_lt_one (div_pos hη hK_pos), fun C₂ hlt ↦ hpersist _ ?_⟩
  exact (norm_perturbedSemigroup_sub_le_of_norm_sub_le hS hb
    (hlt.trans_le (min_le_left _ _)).le n₀).trans_lt <|
    (by dsimp only [K]; simp : _ = K * ‖C₁ - C₂‖).trans_lt <|
      (mul_lt_mul_of_pos_left (hlt.trans_le (min_le_right _ _)) hK_pos).trans_eq
        (mul_div_cancel₀ η hK_pos.ne')

end Persistence

section PersistenceWitnesses

/-- Active non-vacuity witness on `ℂ × ℂ`: `saddleSemigroup` is not uniformly exponentially stable,
yet admits an exponential dichotomy that persists on an open ball in `resolventBoundedSubmodule`. -/
theorem exists_delta_hasExponentialDichotomy_saddleSemigroup :
    ∃ (hb : saddleSemigroup.HasGrowthBound 1 1),
      ¬ saddleSemigroup.IsUniformlyExponentiallyStable ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ C₂ : resolventBoundedSubmodule saddleSemigroup_isComplexLinear hb,
        ‖C₂‖ < δ →
        (perturbedSemigroup saddleSemigroup_isComplexLinear hb C₂).HasExponentialDichotomy
          (perturbedSemigroup_isComplexLinear saddleSemigroup_isComplexLinear hb C₂) := by
  have hb₁ : ((StronglyContinuousSemigroup.id ℂ).expShift 1).HasGrowthBound (-1) 1 := by
    simpa using (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift (lambda := 1)
  have hb₂ : ((StronglyContinuousSemigroup.id ℂ).expShift (-1)).HasGrowthBound 1 1 := by
    simpa using (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift (lambda := -1)
  have hb : saddleSemigroup.HasGrowthBound 1 1 := by
    rw [saddleSemigroup_def]
    simpa only [max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), max_self] using hb₁.prod hb₂
  have htrans : ∀ (S' : StronglyContinuousSemigroup (ℂ × ℂ)) (hS'eq : S' = saddleSemigroup)
      (hS' : S'.IsComplexLinear), S'.HasExponentialDichotomy hS' := by
    rintro _ rfl _; exact saddleSemigroup_hasExponentialDichotomy
  obtain ⟨δ, hδ, hball⟩ := exists_delta_hasExponentialDichotomy_perturbedSemigroup
    saddleSemigroup_isComplexLinear hb
    (htrans _ (perturbedSemigroup_zero saddleSemigroup_isComplexLinear hb) _)
  exact ⟨hb, not_saddleSemigroup_isUniformlyExponentiallyStable, δ, hδ, fun C₂ hC₂ ↦
    hball C₂ (by rwa [zero_sub, norm_neg])⟩

/-- Active non-vacuity witness on `ℂ`: `(StronglyContinuousSemigroup.id ℂ).expShift 1` is
uniformly exponentially stable, and stability persists on an open ball in `𝒢ℒ_A`. -/
theorem exists_delta_isUniformlyExponentiallyStable_expShift_id :
    let S := (StronglyContinuousSemigroup.id ℂ).expShift 1
    ∃ (hS : S.IsComplexLinear) (hb : S.HasGrowthBound (-1) 1) (δ : ℝ),
      0 < δ ∧ ∀ C₂ : resolventBoundedSubmodule hS hb,
        ‖C₂‖ < δ → (perturbedSemigroup hS hb C₂).IsUniformlyExponentiallyStable := by
  intro S
  have hS : S.IsComplexLinear :=
    StronglyContinuousSemigroup.isComplexLinear_iff S |>.mpr fun t z x ↦ by simp [S]; ring
  have hb : S.HasGrowthBound (-1) 1 := by
    simpa [S] using (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift (lambda := 1)
  have hst0 : (perturbedSemigroup hS hb 0).IsUniformlyExponentiallyStable := by
    rw [perturbedSemigroup_zero]; exact expShift_one_id_complex_isUniformlyExponentiallyStable
  obtain ⟨δ, hδ, hball⟩ :=
    exists_delta_isUniformlyExponentiallyStable_perturbedSemigroup hS hb hst0
  exact ⟨hS, hb, δ, hδ, fun C₂ hC₂ ↦ hball C₂ (by rwa [zero_sub, norm_neg])⟩

end PersistenceWitnesses

end Papers.arxiv_2405_06812

end

end
