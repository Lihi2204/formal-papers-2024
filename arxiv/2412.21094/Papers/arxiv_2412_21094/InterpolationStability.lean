module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.InterpolationSufficiency
public import Papers.arxiv_2412_21094.WeakLimits

import Mathlib.Analysis.Complex.Schwarz

/-!
# Separation, Weak Lower Semicontinuity, and Extremal Distance for Cylinder Fock Interpolation

Formalization of Lemmas 6–7 and the extremal distance `\varrho_2(z, Z)` (`L1423`–`L1448`) from
Section 4 of `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
1. **Lemma 6 (`L1423`–`L1430`)**: uniform periodic separation `Metric.IsUniformlyDiscreteWith` of
   `cylinderLift Z` for interpolating sets of `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`
   (`IsCylinderFockInterpolatingSet.isCylinderSeparated`,
   `exists_isUniformlyDiscreteWith_of_isInterpolatingSet_cylinderFock`).
2. **Lemma 7 (`L1432`–`L1439`, `\label{weak-cv}`)**: stability of `M`-interpolation and lower
   semicontinuity `N_2(Z) ≤ liminf N_2(Z_n)` under cylindrical weak limits
   (`RKHS.IsInterpolatingSet.of_isCylinderWeakLimit`,
   `IsCylinderInterpolatingWith.of_isCylinderWeakLimit`,
   `cylinderInterpolatingConst_le_liminf_of_isCylinderWeakLimit`).
3. **Extremal Distance (`L1441`–`L1448`)**: normalized evaluation distance `cylinderInterpDist`
   (`\varrho_2(z, Z)`), Riesz projection representation
   (`cylinderInterpDist_eq_norm_starProjection`),
   attainment (`exists_attain_cylinderInterpDist`), continuity (`continuous_cylinderInterpDist`),
   and Weyl shift covariance (`cylinderInterpDist_reduceStripShift`).

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Lemma 6 (`L1423`–`L1430`): `IsCylinderFockInterpolatingSet.isCylinderSeparated`.
- Lemma 7 (`L1432`–`L1439`, `\label{weak-cv}`):
  `RKHS.IsInterpolatingSet.of_isCylinderWeakLimit`,
  `IsCylinderInterpolatingWith.of_isCylinderWeakLimit`,
  `cylinderInterpolatingConst_le_liminf_of_isCylinderWeakLimit`.
- Extremal distance (`L1441`–`L1448`): `cylinderInterpDist`,
  `cylinderInterpDist_eq_norm_starProjection`, `continuous_cylinderInterpDist`.

## Formalization notes

None.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal NNReal ComplexConjugate Pointwise lp

namespace Papers.arxiv_2412_21094

private lemma isCompact_complex_rect (a b c d : ℝ) :
    IsCompact {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d} := by
  have heq : {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d} =
      Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c d) := by
    ext z; simp only [mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨z.re, z.im, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, Complex.ext rfl rfl⟩, ?_⟩
    rintro ⟨x, y, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    simp [Complex.equivRealProdCLM_symm_apply, h1, h2, h3, h4]
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

/-- Any uniformly discrete subset of `ℂ` has finite intersection with every compact set. -/
theorem isFinite_inter_of_isCompact_of_isUniformlyDiscreteWith {δ : ℝ} {L K : Set ℂ}
    (hL : Metric.IsUniformlyDiscreteWith δ L) (hK : IsCompact K) :
    (L ∩ K).Finite := by
  have hδ : 0 < δ := (Metric.isUniformlyDiscreteWith_iff.mp hL).1
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun c : ℂ ↦ Metric.ball c (δ / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by positivity)⟩)
  refine (s.finite_toSet.biUnion (t := fun c : ℂ ↦ L ∩ Metric.ball c (δ / 2))
    fun c _ ↦ Set.Subsingleton.finite fun x hx y hy ↦ ?_).subset fun z ⟨hzL, hzK⟩ ↦ ?_
  · by_contra hne
    have hsep := (Metric.isUniformlyDiscreteWith_iff.mp hL).2 x hx.1 y hy.1 hne
    have hx2 := Metric.mem_ball.mp hx.2; have hy2 := Metric.mem_ball.mp hy.2
    have htri := dist_triangle x c y; rw [dist_comm c y] at htri; linarith
  · obtain ⟨c, hcs, hzc⟩ := mem_iUnion₂.mp (hs hzK)
    exact mem_iUnion₂.mpr ⟨c, hcs, hzL, hzc⟩

/-! ### 1. Lemma 6 (`L1423`–`L1430`): Periodic Separation of Interpolating Sets -/

/-- Explicit uniform periodic separation radius `δ₀(α, ℓ₀) > 0` for `M`-interpolating sets
(`M ≤ ℓ₀`) in `CylinderFockSpace α ν`. -/
@[expose] def cylinderInterpSepConst (α ℓ₀ : ℝ) : ℝ :=
  min (1 / 4) (cylinderKernelLowerBound α /
    (2 * (cylinderFockPointwiseConst α * ℓ₀ * Real.exp (α / 2) + 1)))

/-- Definitional equation for `cylinderInterpSepConst`. -/
theorem cylinderInterpSepConst_def (α ℓ₀ : ℝ) :
    cylinderInterpSepConst α ℓ₀ =
      min (1 / 4) (cylinderKernelLowerBound α /
        (2 * (cylinderFockPointwiseConst α * ℓ₀ * Real.exp (α / 2) + 1))) := rfl

/-- Strict positivity of `cylinderInterpSepConst α ℓ₀` for `0 < α` and `0 ≤ ℓ₀`. -/
theorem cylinderInterpSepConst_pos {α ℓ₀ : ℝ} (hα : 0 < α) (hℓ₀ : 0 ≤ ℓ₀) :
    0 < cylinderInterpSepConst α ℓ₀ := by
  rw [cylinderInterpSepConst_def]
  have hc₁ := cylinderKernelLowerBound_pos hα
  have hc₂ := cylinderFockPointwiseConst_pos α
  exact lt_min (by norm_num) (div_pos hc₁ (by positivity))

private lemma periodic_sep_of_isInterpolatingSet_aux {α ν M ℓ₀ : ℝ} [hα : Fact (0 < α)]
    {Λ : Set ℂ} (hi : RKHS.IsInterpolatingSet (CylinderFockSpace α ν) Λ M) (hM : M ≤ ℓ₀) :
    ∀ ⦃x : ℂ⦄, x ∈ Λ → ∀ ⦃y : ℂ⦄, y ∈ Λ → x ≠ y → ∀ m : ℤ,
      cylinderInterpSepConst α ℓ₀ ≤ ‖x - (y + (m : ℂ))‖ := by
  classical
  have hM_pos : 0 < M := (RKHS.isInterpolatingSet_iff.mp hi).1
  have hℓ₀_pos : 0 < ℓ₀ := hM_pos.trans_le hM
  let K : ℝ := cylinderFockPointwiseConst α * ℓ₀ * Real.exp (α / 2) + 1
  have hK : 0 < K := by have := cylinderFockPointwiseConst_pos α; positivity
  intro x hx y hy hxy m
  let η₀ : ℂ := (y + (m : ℂ)) - x
  rw [show x - (y + (m : ℂ)) = -η₀ by dsimp only [η₀]; ring, norm_neg]
  by_cases hη_lt : ‖η₀‖ < 1
  · let c : lp (fun _ : Λ ↦ ℂ) 2 := lp.single 2 ⟨x, hx⟩ 1
    have hc_norm : ‖c‖ = 1 := by simp [c, lp.norm_single]
    obtain ⟨F, hFeq, hFnorm⟩ := (RKHS.isInterpolatingSet_iff.mp hi).2.2 c
    have hF_le : ‖F‖ ≤ ℓ₀ := (by simpa [hc_norm] using hFnorm : ‖F‖ ≤ M).trans hM
    have hFx : ‖F x‖ = ‖cylinderFockKernel α ν x‖ := by
      have hx1 := hFeq ⟨x, hx⟩
      have hc1 : (c : Λ → ℂ) ⟨x, hx⟩ = 1 := by simp [c]
      rw [hc1, show ((⟨x, hx⟩ : Λ) : ℂ) = x from rfl, ← cylinderFockKernel_def] at hx1
      have hnx := congrArg norm hx1
      rwa [norm_div, norm_one, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        div_eq_one_iff_eq (norm_cylinderFockKernel_pos x).ne'] at hnx
    have hFy : F y = 0 := by
      have hyx : (⟨y, hy⟩ : Λ) ≠ ⟨x, hx⟩ := fun h ↦ hxy (congrArg Subtype.val h).symm
      have hy0 := hFeq ⟨y, hy⟩
      have hcy : (c : Λ → ℂ) ⟨y, hy⟩ = 0 := by simp [c, lp.single_apply, Pi.single_eq_of_ne hyx]
      rw [hcy, show ((⟨y, hy⟩ : Λ) : ℂ) = y from rfl, ← cylinderFockKernel_def] at hy0
      exact (div_eq_zero_iff.mp hy0).resolve_right
        (Complex.ofReal_ne_zero.mpr (norm_cylinderFockKernel_pos y).ne')
    have hFym : F (y + (m : ℂ)) = 0 := by rw [F.isCylinderQuasiPeriodic y m, hFy, mul_zero]
    let h : ℂ → ℂ := cylinderWeylRaw α (-x) F
    have hh_diff : Differentiable ℂ h := by
      have := F.differentiable; change Differentiable ℂ fun η ↦ cylinderWeylRaw α (-x) F η
      simp_rw [cylinderWeylRaw_apply]; fun_prop
    have hh0_low : cylinderKernelLowerBound α ≤ ‖h 0‖ := by
      have h0 := norm_cylinderWeylRaw_mul_exp α (-x) F 0
      simp only [norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one,
        zero_sub, neg_neg] at h0
      change cylinderKernelLowerBound α ≤ ‖cylinderWeylRaw α (-x) F 0‖
      rw [h0, hFx]; exact cylinderKernelLowerBound_le_norm_cylinderFockKernel_mul_exp x
    have hh_η₀ : h η₀ = 0 := by
      change cylinderWeylRaw α (-x) F η₀ = 0
      rw [cylinderWeylRaw_apply, show η₀ - -x = y + (m : ℂ) by dsimp only [η₀]; ring, hFym,
        mul_zero]
    have hbd : ∀ η ∈ ball (0 : ℂ) 1, ‖h η‖ ≤ K := fun η hη ↦ by
      have hη1 : ‖η‖ < 1 := by simpa [mem_ball_zero_iff] using hη
      have hη_sq : ‖η‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg η]
      have hw := norm_cylinderWeylRaw_mul_exp α (-x) F η
      have h1 : ‖h η‖ =
          (‖F (η - -x)‖ * Real.exp (-(α / 2) * ‖η - -x‖ ^ 2)) * Real.exp ((α / 2) * ‖η‖ ^ 2) := by
        change ‖cylinderWeylRaw α (-x) F η‖ = _
        rw [← hw, mul_assoc, ← Real.exp_add,
          show -(α / 2) * ‖η‖ ^ 2 + α / 2 * ‖η‖ ^ 2 = 0 by ring, Real.exp_zero, mul_one]
      have h2 : ‖F (η - -x)‖ * Real.exp (-(α / 2) * ‖η - -x‖ ^ 2) ≤
          cylinderFockPointwiseConst α * ℓ₀ := by
        calc ‖F (η - -x)‖ * Real.exp (-(α / 2) * ‖η - -x‖ ^ 2)
            ≤ (cylinderFockPointwiseConst α * Real.exp (α / 2 * ‖η - -x‖ ^ 2) * ‖F‖) *
                Real.exp (-(α / 2) * ‖η - -x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (F.norm_apply_le _) (Real.exp_pos _).le
          _ = cylinderFockPointwiseConst α * ‖F‖ := by
              rw [mul_right_comm _ ‖F‖, mul_assoc (cylinderFockPointwiseConst α), ← Real.exp_add,
                show α / 2 * ‖η - -x‖ ^ 2 + -(α / 2) * ‖η - -x‖ ^ 2 = 0 by ring,
                Real.exp_zero, mul_one]
          _ ≤ cylinderFockPointwiseConst α * ℓ₀ :=
              mul_le_mul_of_nonneg_left hF_le (cylinderFockPointwiseConst_pos α).le
      have hexp_le : Real.exp ((α / 2) * ‖η‖ ^ 2) ≤ Real.exp (α / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hα.out])
      have hprod : ‖h η‖ ≤ cylinderFockPointwiseConst α * ℓ₀ * Real.exp (α / 2) := by
        rw [h1]; exact mul_le_mul h2 hexp_le (Real.exp_pos _).le
          (by have := cylinderFockPointwiseConst_pos α; positivity)
      dsimp only [K]; linarith
    have hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (h 0) (2 * K)) := fun η hη ↦ by
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hbd η hη) (hbd 0 (mem_ball_self zero_lt_one))).trans_eq (two_mul K).symm)
    have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hh_diff.differentiableOn hmaps
      (by simpa [mem_ball_zero_iff] using hη_lt : η₀ ∈ ball (0 : ℂ) 1)
    rw [hh_η₀, dist_zero_left, div_one, dist_zero_right] at hsch
    rw [cylinderInterpSepConst_def]
    exact (min_le_right _ _).trans ((div_le_iff₀' (by positivity)).mpr (hh0_low.trans hsch))
  · rw [cylinderInterpSepConst_def]; exact (min_le_left _ _).trans (by linarith)

/-- Uniform `cylinderInterpSepConst α ℓ₀`-discreteness of `cylinderLift Z` for any
`M`-interpolating set `Z` (`M ≤ ℓ₀`). -/
theorem isUniformlyDiscreteWith_cylinderInterpSepConst {α ν M ℓ₀ : ℝ} [hα : Fact (0 < α)]
    {Z : Set ℂ} (hi : RKHS.IsInterpolatingSet (CylinderFockSpace α ν) Z M) (hM : M ≤ ℓ₀) :
    Metric.IsUniformlyDiscreteWith (cylinderInterpSepConst α ℓ₀) (cylinderLift Z) := by
  have hM_pos : 0 < M := (RKHS.isInterpolatingSet_iff.mp hi).1
  refine Metric.isUniformlyDiscreteWith_iff.mpr
    ⟨cylinderInterpSepConst_pos hα.out (hM_pos.le.trans hM), fun u₁ hu₁ u₂ hu₂ hne ↦ ?_⟩
  obtain ⟨z₁, hz₁, k₁, rfl⟩ := mem_cylinderLift_iff.mp hu₁
  obtain ⟨z₂, hz₂, k₂, rfl⟩ := mem_cylinderLift_iff.mp hu₂
  by_cases hz : z₁ = z₂
  · subst hz
    have h1 : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hne (by rw [h]))
    calc cylinderInterpSepConst α ℓ₀ ≤ 1 / 4 := min_le_left _ _
      _ ≤ 1 := by norm_num
      _ ≤ |((k₁ - k₂ : ℤ) : ℝ)| := h1
      _ = |((z₁ + (k₁ : ℂ)) - (z₁ + (k₂ : ℂ))).re| := by congr 1; simp
      _ ≤ dist (z₁ + (k₁ : ℂ)) (z₁ + (k₂ : ℂ)) := by
            rw [dist_eq_norm]; exact Complex.abs_re_le_norm _
  · exact (periodic_sep_of_isInterpolatingSet_aux hi hM hz₁ hz₂ hz (k₂ - k₁)).trans_eq
      (by rw [dist_eq_norm]; congr 1; push_cast; ring)

/-- **Lemma 6 (`L1423`–`L1430`) — Uniform periodic separation**: if `Z` is `M`-interpolating for
`CylinderFockSpace α ν` with `M ≤ ℓ₀`, then `cylinderLift Z` is uniformly `δ₀`-discrete for a
constant `δ₀ > 0` depending only on `α` and `ℓ₀`. -/
theorem exists_isUniformlyDiscreteWith_of_isInterpolatingSet_cylinderFock {α ν M ℓ₀ : ℝ}
    [hα : Fact (0 < α)] {Z : Set ℂ}
    (hi : RKHS.IsInterpolatingSet (CylinderFockSpace α ν) Z M) (hM : M ≤ ℓ₀) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ Metric.IsUniformlyDiscreteWith δ₀ (cylinderLift Z) :=
  have hM_pos : 0 < M := (RKHS.isInterpolatingSet_iff.mp hi).1
  ⟨cylinderInterpSepConst α ℓ₀, cylinderInterpSepConst_pos hα.out (hM_pos.le.trans hM),
    isUniformlyDiscreteWith_cylinderInterpSepConst hi hM⟩

/-- **Lemma 6 (`L1423`–`L1430`)**: every interpolating set for
`\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` is cylindrically separated. -/
theorem IsCylinderFockInterpolatingSet.isCylinderSeparated {α ν : ℝ} [Fact (0 < α)]
    {Z : Set ℂ} (hi : IsCylinderFockInterpolatingSet α ν Z) :
    IsCylinderSeparated Z := by
  obtain ⟨hZ_sub, M, hM⟩ := (isCylinderFockInterpolatingSet_def α ν Z).mp hi
  obtain ⟨δ₀, hδ₀, hud⟩ :=
    exists_isUniformlyDiscreteWith_of_isInterpolatingSet_cylinderFock hM le_rfl
  exact (isCylinderSeparated_def Z).mpr
    ⟨hZ_sub, δ₀, hδ₀, (Metric.isUniformlyDiscreteWith_iff.mp hud).2⟩

/-- Nonnegativity of `cylinderInterpolatingConst α ν Z`. -/
theorem cylinderInterpolatingConst_nonneg (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    0 ≤ cylinderInterpolatingConst α ν Z := by
  rw [cylinderInterpolatingConst_def]
  exact Real.sInf_nonneg fun C hC ↦ by
    rw [Set.mem_ofPred_eq, isCylinderInterpolatingWith_def] at hC; exact hC.1.le

/-- `cylinderInterpolatingConst α ν Z ≤ C` whenever `IsCylinderInterpolatingWith α ν Z C`. -/
theorem cylinderInterpolatingConst_le_of_with {α ν C : ℝ} [Fact (0 < α)]
    {Z : Set ℂ} (hC : IsCylinderInterpolatingWith α ν Z C) :
    cylinderInterpolatingConst α ν Z ≤ C := by
  rw [cylinderInterpolatingConst_def]
  exact csInf_le ⟨0, fun C' h ↦ by
    rw [Set.mem_ofPred_eq, isCylinderInterpolatingWith_def] at h; exact h.1.le⟩ hC

/-- Any `C > cylinderInterpolatingConst α ν Z` realizes `IsCylinderInterpolatingWith` when `Z`
is interpolating. -/
theorem exists_isCylinderInterpolatingWith_of_lt {α ν C : ℝ} [Fact (0 < α)]
    {Z : Set ℂ} (hi : IsCylinderFockInterpolatingSet α ν Z)
    (hlt : cylinderInterpolatingConst α ν Z < C) :
    IsCylinderInterpolatingWith α ν Z C := by
  rw [cylinderInterpolatingConst_def] at hlt
  obtain ⟨_, C₀, hC₀⟩ := (isCylinderFockInterpolatingSet_iff_exists_with α ν Z).mp hi
  obtain ⟨C₁, hC₁, hC₁_lt⟩ := (csInf_lt_iff
    ⟨0, fun C' h ↦ by rw [Set.mem_ofPred_eq, isCylinderInterpolatingWith_def] at h; exact h.1.le⟩
    ⟨C₀, hC₀⟩).mp hlt
  exact hC₁.mono hC₁_lt.le

private lemma rkhs_of_isCylinderInterpolatingWith {α ν C : ℝ} [Fact (0 < α)]
    {Z : Set ℂ} (hC : IsCylinderInterpolatingWith α ν Z C) :
    RKHS.IsInterpolatingSet (CylinderFockSpace α ν) Z (C * cylinderFockPointwiseConst α) := by
  have hC' := isCylinderInterpolatingWith_def α ν Z C ▸ hC
  have hC_pos : 0 < C := hC'.1
  have hc₂ : 0 < cylinderFockPointwiseConst α := cylinderFockPointwiseConst_pos α
  have h2real : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [RKHS.isInterpolatingSet_iff]
  refine ⟨by positivity, fun z _ ↦ by
    rw [← cylinderFockKernel_def]; exact cylinderFockKernel_ne_zero z, fun c ↦ ?_⟩
  let a : Z → ℂ := fun z ↦ c z * (‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ : ℂ)
  have hker_ne : ∀ z : Z, (‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ : ℂ) ≠ 0 := fun z ↦ by
    rw [← cylinderFockKernel_def]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (cylinderFockKernel_ne_zero z.1))
  have ha_div : ∀ z : Z, a z / (‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ : ℂ) = c z :=
    fun z ↦ mul_div_cancel_right₀ (c z) (hker_ne z)
  have hc_sum : Summable (fun z : Z ↦ ‖c z‖ ^ 2) := by
    simpa [h2real] using (lp.memℓp c).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have ha_le : ∀ z : Z, ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤
      (cylinderFockPointwiseConst α) ^ 2 * ‖c z‖ ^ 2 := fun z ↦ by
    have hhi := norm_cylinderFockKernel_mul_exp_le (ν := ν) (α := α) z.1
    have hexp : Real.exp (-α * ‖(z : ℂ)‖ ^ 2) =
        (Real.exp (-(α / 2) * ‖(z : ℂ)‖ ^ 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat]; congr 1; ring
    rw [hexp, show a z = c z * (‖cylinderFockKernel α ν z.1‖ : ℂ) by
      simp [a, cylinderFockKernel_def], norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), mul_pow, mul_assoc, ← mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhi 2)
      (sq_nonneg ‖c z‖)).trans_eq (mul_comm _ _)
  have ha_sum : Summable (fun z : Z ↦ ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) :=
    (hc_sum.mul_left ((cylinderFockPointwiseConst α) ^ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) ha_le
  obtain ⟨F, hFa, hF_sq⟩ := hC'.2 a ha_sum
  refine ⟨F, fun z ↦ by rw [hFa z]; exact ha_div z, ?_⟩
  have hc_sq : ‖c‖ ^ 2 = ∑' z : Z, ‖c z‖ ^ 2 := by
    simpa [h2real] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
  have hts := Summable.tsum_le_tsum ha_le ha_sum
    (hc_sum.mul_left ((cylinderFockPointwiseConst α) ^ 2))
  rw [tsum_mul_left, ← hc_sq] at hts
  exact (sq_le_sq₀ (norm_nonneg F) (by positivity)).mp (hF_sq.trans
    ((mul_le_mul_of_nonneg_left hts (sq_nonneg C)).trans_eq (by ring)))

/-! ### 2. Lemma 7 (`L1432`–`L1439`, `\label{weak-cv}`): Weak Lower Semicontinuity of `N_2` -/

private lemma cylinderFockKernel_add_int_norm_ratio {α ν : ℝ} [Fact (0 < α)] (w : ℂ) (k : ℤ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ F : CylinderFockSpace α ν,
      F (w + (k : ℂ)) / (‖cylinderFockKernel α ν (w + (k : ℂ))‖ : ℂ) =
        u * (F w / (‖cylinderFockKernel α ν w‖ : ℂ)) := by
  let c : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) +
    (α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * w * (k : ℂ))
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  have hnorm_ker : ‖cylinderFockKernel α ν (w + (k : ℂ))‖ = ‖c‖ * ‖cylinderFockKernel α ν w‖ := by
    have h1 := norm_cylinderFockKernel_mul_exp_eq (α := α) (ν := ν) (w + (k : ℂ))
    have h2 := norm_cylinderFockKernel_mul_exp_eq (α := α) (ν := ν) w
    have him : (w + (k : ℂ)).im = w.im := by simp
    have h12 : ‖cylinderFockKernel α ν (w + (k : ℂ))‖ * Real.exp (-(α / 2) * ‖w + (k : ℂ)‖ ^ 2) =
        ‖cylinderFockKernel α ν w‖ * Real.exp (-(α / 2) * ‖w‖ ^ 2) := by
      rw [h1, him, h2]
    have hexp_ratio : Real.exp (-(α / 2) * ‖w‖ ^ 2) =
        ‖c‖ * Real.exp (-(α / 2) * ‖w + (k : ℂ)‖ ^ 2) := by
      dsimp only [c]; rw [Complex.norm_exp, ← Real.exp_add]; congr 1
      have hre : (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) +
          (α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * w * (k : ℂ)).re =
          (α / 2) * (k : ℝ) ^ 2 + α * w.re * (k : ℝ) := by
        rw [show (k : ℂ) ^ 2 = ((k : ℝ) ^ 2 : ℝ) by push_cast; rfl]
        simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
      rw [hre, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im, add_zero]
      ring
    rw [hexp_ratio, ← mul_assoc, mul_comm ‖cylinderFockKernel α ν w‖ ‖c‖] at h12
    exact mul_right_cancel₀ (Real.exp_pos _).ne' h12
  refine ⟨c / (‖c‖ : ℂ), ?_, fun F ↦ ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hc_ne)]
  · rw [F.isCylinderQuasiPeriodic w k, hnorm_ker, Complex.ofReal_mul]
    change (c * F w) / ((‖c‖ : ℂ) * (‖cylinderFockKernel α ν w‖ : ℂ)) = _; ring

private lemma continuous_cylinderFockKernel_eval {α ν : ℝ} [hα : Fact (0 < α)] :
    Continuous (fun p : ℂ × ℂ ↦ cylinderFockKernel α ν p.1 p.2) := by
  have hpos : 0 < α := hα.out
  have hτ : 0 < (2 * Real.pi * Complex.I / (α : ℂ)).im := by
    rw [div_eq_mul_inv, Complex.mul_im, ← Complex.ofReal_inv]; simp [Real.pi_pos, hpos]
  let g : ℂ × ℂ → ℂ := fun q ↦
    q.2 - conj q.1 + (ν : ℂ) * (2 * Real.pi * Complex.I / (α : ℂ))
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hfun : (fun p : ℂ × ℂ ↦ cylinderFockKernel α ν p.1 p.2) = fun p : ℂ × ℂ ↦
      ((Real.sqrt (2 * α / Real.pi) : ℝ) : ℂ) *
        Complex.exp ((α / 2 : ℂ) * (p.2 ^ 2 + conj p.1 ^ 2) +
          2 * Real.pi * Complex.I * (ν : ℂ) * (p.2 - conj p.1) -
          ((2 * Real.pi ^ 2 * ν ^ 2 / α : ℝ) : ℂ)) *
        jacobiTheta₂ (g p) (2 * Real.pi * Complex.I / (α : ℂ)) :=
    funext fun p ↦ cylinderFockKernel_apply p.1 p.2
  rw [hfun]; refine Continuous.mul (by fun_prop) ?_; rw [continuous_iff_continuousAt]; intro p
  exact (continuousAt_jacobiTheta₂ (g p) hτ).comp
    (f := fun q : ℂ × ℂ ↦ (g q, (2 * Real.pi * Complex.I / (α : ℂ))))
    ((hg_cont.continuousAt (x := p)).prodMk
      (continuousAt_const (x := p) (y := (2 * Real.pi * Complex.I / (α : ℂ)))))

/-- Norm-continuity of `z ↦ cylinderFockKernel α ν z` in `CylinderFockSpace α ν`. -/
theorem continuous_cylinderFockKernel (α ν : ℝ) [Fact (0 < α)] :
    Continuous (cylinderFockKernel α ν) := by
  rw [continuous_iff_continuousAt]; intro w; rw [Metric.continuousAt_iff]; intro ε hε
  have hev_eval : Continuous (fun p : ℂ × ℂ ↦ cylinderFockKernel α ν p.1 p.2) :=
    continuous_cylinderFockKernel_eval (α := α) (ν := ν)
  have hsq_cont : Continuous (fun z : ℂ ↦
      (cylinderFockKernel α ν z z).re - (cylinderFockKernel α ν z w).re -
        (cylinderFockKernel α ν w z).re + (cylinderFockKernel α ν w w).re) := by
    have h1 := Complex.continuous_re.comp (hev_eval.comp (continuous_id.prodMk continuous_id))
    have h2 := Complex.continuous_re.comp
      (hev_eval.comp (continuous_id.prodMk (continuous_const (y := w))))
    have h3 := Complex.continuous_re.comp
      (hev_eval.comp ((continuous_const (y := w)).prodMk continuous_id))
    fun_prop
  have hlim0 := hsq_cont.continuousAt.tendsto (x := w)
  simp only [sub_self, zero_sub, neg_add_cancel] at hlim0
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hlim0 (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun {z} hz ↦ ?_⟩
  have hz := hball hz
  have hnorm_sq : ‖cylinderFockKernel α ν z - cylinderFockKernel α ν w‖ ^ 2 =
      (cylinderFockKernel α ν z z).re - (cylinderFockKernel α ν z w).re -
        (cylinderFockKernel α ν w z).re + (cylinderFockKernel α ν w w).re := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    have hzz : ‖cylinderFockKernel α ν z‖ ^ 2 = (cylinderFockKernel α ν z z).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_cylinderFockKernel_left]
    have hww : ‖cylinderFockKernel α ν w‖ ^ 2 = (cylinderFockKernel α ν w w).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_cylinderFockKernel_left]
    have hzw_gen : ∀ a b : ℂ,
        RCLike.re ⟪cylinderFockKernel α ν a, cylinderFockKernel α ν b⟫_ℂ =
          (cylinderFockKernel α ν b a).re := fun a b ↦ by
      rw [RCLike.re_to_complex, inner_cylinderFockKernel_left]
    have hzw := hzw_gen z w
    have hwz : (cylinderFockKernel α ν w z).re = (cylinderFockKernel α ν z w).re := by
      rw [← hzw_gen z w, ← hzw_gen w z, ← inner_conj_symm, RCLike.conj_re]
    rw [hzz, hww, hzw, hwz]; ring
  rw [dist_eq_norm]; rw [Real.dist_eq, sub_zero, ← hnorm_sq, abs_of_nonneg (sq_nonneg _)] at hz
  exact ((Real.sqrt_lt_sqrt (sq_nonneg _) hz).trans_eq (Real.sqrt_sq hε.le)).trans_eq'
    (Real.sqrt_sq (norm_nonneg _))

private lemma exists_cylinderFock_of_locallyUniform_tendsto_bound {α ν : ℝ} [hα : Fact (0 < α)]
    {B : ℕ → ℝ} {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (hB_lim : Tendsto B atTop (𝓝 B₀))
    {F : ℕ → CylinderFockSpace α ν} (hF_norm : ∀ n, ‖F n‖ ≤ B n) :
    ∃ (ψ : ℕ → ℕ) (G : CylinderFockSpace α ν), StrictMono ψ ∧ ‖G‖ ≤ B₀ ∧
      TendstoLocallyUniformlyOn (fun n u ↦ (F (ψ n) : ℂ → ℂ) u) (G : ℂ → ℂ) atTop Set.univ := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hB_lim 1 zero_lt_one
  let S₀ : Finset ℕ := Finset.range (N₀ + 1)
  have hS₀_ne : S₀.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
  let M : ℝ := max (B₀ + 1) (S₀.sup' hS₀_ne B)
  have hM_nn : 0 ≤ M := le_trans (by linarith) (le_max_left _ _)
  have hF_M : ∀ n, ‖F n‖ ≤ M := fun n ↦ (hF_norm n).trans <| by
    by_cases hn : N₀ ≤ n
    · have hd := hN₀ n hn; rw [Real.dist_eq, abs_lt] at hd
      exact le_trans (by linarith) (le_max_left _ _)
    · have hmem : n ∈ S₀ := Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.lt_of_not_ge hn))
      exact (Finset.le_sup' B hmem).trans (le_max_right _ _)
  have hF_inf : ∀ n, MemCylinderFockInf α ν (F n : ℂ → ℂ) :=
    fun n ↦ MemCylinderFockInf.of_cylinderFockSpace (F n)
  have hF_inf_le : ∀ n, cylinderFockInfNorm α (F n : ℂ → ℂ) ≤ cylinderFockPointwiseConst α * M := by
    intro n; rw [cylinderFockInfNorm_def]
    refine Real.sSup_le (fun _ ⟨u, _, heq⟩ ↦ ?_)
      (mul_nonneg (cylinderFockPointwiseConst_pos α).le hM_nn)
    rw [← heq]
    calc ‖F n u‖ * Real.exp (-(α / 2) * ‖u‖ ^ 2)
        ≤ (cylinderFockPointwiseConst α * Real.exp (α / 2 * ‖u‖ ^ 2) * ‖F n‖) *
            Real.exp (-(α / 2) * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_right ((F n).norm_apply_le u) (Real.exp_pos _).le
      _ = cylinderFockPointwiseConst α * ‖F n‖ := by
          rw [mul_right_comm _ ‖F n‖, mul_assoc (cylinderFockPointwiseConst α), ← Real.exp_add,
            show α / 2 * ‖u‖ ^ 2 + -(α / 2) * ‖u‖ ^ 2 = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ cylinderFockPointwiseConst α * M :=
          mul_le_mul_of_nonneg_left (hF_M n) (cylinderFockPointwiseConst_pos α).le
  obtain ⟨ψ, G₀, hψ, hG₀_mem, _, hconv⟩ := montel_cylinderFockInf hF_inf hF_inf_le
  let g_seq : ℕ → ℂ → ℝ≥0∞ := fun n u ↦
    ENNReal.ofReal (Real.exp (-α * ‖u‖ ^ 2) * ‖F (ψ n) u‖ ^ 2)
  let g_lim : ℂ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp (-α * ‖u‖ ^ 2) * ‖G₀ u‖ ^ 2)
  have hg_meas : ∀ n, Measurable (g_seq n) := fun n ↦ by
    have := (F (ψ n)).continuous; unfold g_seq; fun_prop
  have hlim_pt : ∀ u : ℂ, Tendsto (fun n ↦ g_seq n u) atTop (𝓝 (g_lim u)) := fun u ↦
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul ((hconv.tendsto_at (mem_univ u)).norm.pow 2))
  have hfatou_eps : ∀ ε > 0, ∫⁻ u in cylinderStrip, g_lim u ≤ ENNReal.ofReal ((B₀ + ε) ^ 2) := by
    intro ε hε
    obtain ⟨Nε, hNε⟩ := Metric.tendsto_atTop.mp hB_lim ε hε
    have hle_ev : ∀ᶠ j in atTop,
        ∫⁻ u in cylinderStrip, g_seq j u ≤ ENNReal.ofReal ((B₀ + ε) ^ 2) := by
      refine Filter.eventually_atTop.mpr ⟨Nε, fun j hj ↦ ?_⟩
      have hd := hNε (ψ j) (hj.trans (hψ.id_le j))
      rw [Real.dist_eq, abs_lt] at hd
      have hFn_le : ‖F (ψ j)‖ ≤ B₀ + ε := (hF_norm (ψ j)).trans (by linarith)
      have hint_n : IntegrableOn (fun u : ℂ ↦ Real.exp (-α * ‖u‖ ^ 2) * ‖F (ψ j) u‖ ^ 2)
          cylinderStrip volume := by
        simpa only [smul_eq_mul] using
          (integrable_cylinderGaussianMeasure_iff α).mp (F (ψ j)).integrable_norm_sq
      have hval_n : (∫ u in cylinderStrip, Real.exp (-α * ‖u‖ ^ 2) * ‖F (ψ j) u‖ ^ 2) =
          ‖F (ψ j)‖ ^ 2 := by
        simpa only [smul_eq_mul] using
          ((F (ψ j)).norm_sq_eq_integral.trans (integral_cylinderGaussianMeasure α _)).symm
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), hval_n]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hFn_le 2)
    have heq_lim : (∫⁻ u in cylinderStrip, g_lim u) =
        ∫⁻ u in cylinderStrip, liminf (fun n ↦ g_seq n u) atTop :=
      setLIntegral_congr_fun measurableSet_cylinderStrip fun u _ ↦ (hlim_pt u).liminf_eq.symm
    rw [heq_lim]
    exact (lintegral_liminf_le hg_meas).trans (liminf_le_of_frequently_le hle_ev.frequently)
  have hfatou1 := hfatou_eps 1 zero_lt_one
  have hG₀_memLp : MemLp G₀ 2 (cylinderGaussianMeasure α) := by
    rw [memLp_two_iff_integrable_sq_norm hG₀_mem.1.continuous.aestronglyMeasurable,
      integrable_cylinderGaussianMeasure_iff]
    refine ⟨(by have := hG₀_mem.1.continuous; fun_prop :
      Continuous (fun u : ℂ ↦ Real.exp (-α * ‖u‖ ^ 2) • ‖G₀ u‖ ^ 2)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_cylinderStrip fun u _ ↦ by
      rw [Real.eNorm_of_nonneg (by positivity), smul_eq_mul]]
    exact hfatou1.trans_lt ENNReal.ofReal_lt_top
  let G : CylinderFockSpace α ν := CylinderFockSpace.ofEntire hG₀_mem.1 hG₀_mem.2.1 hG₀_memLp
  have hG_coe : (G : ℂ → ℂ) = G₀ := funext fun u ↦ CylinderFockSpace.ofEntire_apply _ _ _ u
  have hG_norm : ‖G‖ ≤ B₀ := by
    have hint_G : IntegrableOn (fun u : ℂ ↦ Real.exp (-α * ‖u‖ ^ 2) * ‖G u‖ ^ 2)
        cylinderStrip volume := by
      simpa only [smul_eq_mul] using
        (integrable_cylinderGaussianMeasure_iff α).mp G.integrable_norm_sq
    have hval_G : (∫ u in cylinderStrip, Real.exp (-α * ‖u‖ ^ 2) * ‖G u‖ ^ 2) = ‖G‖ ^ 2 := by
      simpa only [smul_eq_mul] using
        (G.norm_sq_eq_integral.trans (integral_cylinderGaussianMeasure α _)).symm
    have hlint_G : ∫⁻ u in cylinderStrip, g_lim u = ENNReal.ofReal (‖G‖ ^ 2) := by
      have heq_f : g_lim = fun u ↦ ENNReal.ofReal (Real.exp (-α * ‖u‖ ^ 2) * ‖G u‖ ^ 2) := by
        ext u; simp [g_lim, hG_coe]
      rw [heq_f, ← ofReal_integral_eq_lintegral_ofReal hint_G
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), hval_G]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle_eps := hfatou_eps ε hε
    rw [hlint_G] at hle_eps
    exact (sq_le_sq₀ (norm_nonneg G) (by linarith)).mp
      ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg (B₀ + ε))).mp hle_eps)
  exact ⟨ψ, G, hψ, hG_norm, hG_coe ▸ hconv⟩

private lemma exists_cylinderFock_of_locallyUniform_norm_bound {α ν B : ℝ} [Fact (0 < α)]
    (hB : 0 ≤ B) {F : ℕ → CylinderFockSpace α ν} (hF_norm : ∀ n, ‖F n‖ ≤ B) :
    ∃ (ψ : ℕ → ℕ) (G : CylinderFockSpace α ν), StrictMono ψ ∧ ‖G‖ ≤ B ∧
      TendstoLocallyUniformlyOn (fun n u ↦ (F (ψ n) : ℂ → ℂ) u) (G : ℂ → ℂ) atTop Set.univ :=
  exists_cylinderFock_of_locallyUniform_tendsto_bound hB tendsto_const_nhds hF_norm

private lemma exists_norm_le_finset_of_isCylinderWeakLimit {α ν ℓ₀ : ℝ} [hα : Fact (0 < α)]
    {ZSeq : ℕ → Set ℂ} {Z : Set ℂ} (hlim : IsCylinderWeakLimit ZSeq Z)
    (hint : ∀ n, RKHS.IsInterpolatingSet (CylinderFockSpace α ν) (ZSeq n) ℓ₀)
    (S : Finset Z) (c : lp (fun _ : Z ↦ ℂ) 2) :
    ∃ F : CylinderFockSpace α ν,
      (∀ ζ ∈ S, F ζ.1 / (‖cylinderFockKernel α ν ζ.1‖ : ℂ) = c ζ) ∧ ‖F‖ ≤ ℓ₀ * ‖c‖ := by
  classical
  have hℓ₀ : 0 < ℓ₀ := (RKHS.isInterpolatingSet_iff.mp (hint 0)).1
  by_cases hSne : S.Nonempty
  · have hsep_all : ∀ n, Metric.IsUniformlyDiscreteWith (cylinderInterpSepConst α ℓ₀)
        (cylinderLift (ZSeq n)) := fun n ↦
      isUniformlyDiscreteWith_cylinderInterpSepConst (hint n) le_rfl
    have hδc : 0 < cylinderInterpSepConst α ℓ₀ := cylinderInterpSepConst_pos hα.out hℓ₀.le
    have hsep_Z : Metric.IsUniformlyDiscreteWith (cylinderInterpSepConst α ℓ₀) (cylinderLift Z) :=
      hlim.isUniformlyDiscreteWith hsep_all
    let R : ℝ := ((S.sup' hSne fun ζ ↦ ⌈|ζ.1.im|⌉₊ : ℕ) : ℝ) + 2
    have hR : 0 < R := by dsimp [R]; positivity
    have hR_mem : ∀ ζ ∈ S, |ζ.1.im| ≤ R := fun ζ hζ ↦ by
      have h1 : |ζ.1.im| ≤ (⌈|ζ.1.im|⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈|ζ.1.im|⌉₊ : ℝ) ≤ (S.sup' hSne fun ξ ↦ ⌈|ξ.1.im|⌉₊ : ℕ) :=
        Nat.cast_le.mpr (Finset.le_sup' (fun ξ : Z ↦ ⌈|ξ.1.im|⌉₊) hζ)
      dsimp [R]; linarith
    let ε_seq : ℕ → ℝ := fun m ↦ min (cylinderInterpSepConst α ℓ₀ / 3) (1 / ((m : ℝ) + 2))
    have hε_pos : ∀ m, 0 < ε_seq m := fun m ↦ by dsimp [ε_seq]; positivity
    have hex_N' : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        ∀ ζ ∈ S, ∃ w ∈ ZSeq n, ∃ k : ℤ, dist ζ.1 (w + (k : ℂ)) < ε_seq m := fun m ↦ by
      obtain ⟨N, hN⟩ := (isCylinderWeakLimit_def ZSeq Z ▸ hlim).2.2 R hR (ε_seq m) (hε_pos m)
      exact ⟨N, fun n hn ζ hζ ↦ (hN n hn).2 ζ.1 ζ.2 (hR_mem ζ hζ)⟩
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex_N' 0))
      (fun m prev ↦ max (prev + 1) (Classical.choose (hex_N' (m + 1))))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦ by
      dsimp [ψ]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hψ_approx : ∀ (m : ℕ) (ζ : Z), ζ ∈ S →
        ∃ w ∈ ZSeq (ψ m), ∃ k : ℤ, dist ζ.1 (w + (k : ℂ)) < ε_seq m := fun m ζ hζ ↦ by
      cases m with
      | zero => exact Classical.choose_spec (hex_N' 0) (ψ 0) le_rfl ζ hζ
      | succ m => exact Classical.choose_spec (hex_N' (m + 1)) (ψ (m + 1)) (le_max_right _ _) ζ hζ
    let w_pt : ∀ (m : ℕ) (ζ : S), ZSeq (ψ m) := fun m ζ ↦
      ⟨Classical.choose (hψ_approx m ζ.1 ζ.2), (Classical.choose_spec (hψ_approx m ζ.1 ζ.2)).1⟩
    let k_int : ℕ → S → ℤ := fun m ζ ↦
      Classical.choose (Classical.choose_spec (hψ_approx m ζ.1 ζ.2)).2
    have hdist_wk : ∀ (m : ℕ) (ζ : S),
        dist ζ.1.1 ((w_pt m ζ : ℂ) + (k_int m ζ : ℂ)) < ε_seq m := fun m ζ ↦
      Classical.choose_spec (Classical.choose_spec (hψ_approx m ζ.1 ζ.2)).2
    have hw_inj : ∀ m : ℕ, Function.Injective (w_pt m) := by
      intro m ζ₁ ζ₂ heq
      have hw_eq : (w_pt m ζ₁ : ℂ) = (w_pt m ζ₂ : ℂ) := congrArg Subtype.val heq
      let u₁ : ℂ := ζ₁.1.1 - (k_int m ζ₁ : ℂ); let u₂ : ℂ := ζ₂.1.1 - (k_int m ζ₂ : ℂ)
      have hu₁ : u₁ ∈ cylinderLift Z := mem_cylinderLift_iff.mpr ⟨ζ₁.1.1, ζ₁.1.2, -k_int m ζ₁, by
        simp [u₁, sub_eq_add_neg]⟩
      have hu₂ : u₂ ∈ cylinderLift Z := mem_cylinderLift_iff.mpr ⟨ζ₂.1.1, ζ₂.1.2, -k_int m ζ₂, by
        simp [u₂, sub_eq_add_neg]⟩
      have hdu₁ : dist u₁ (w_pt m ζ₂ : ℂ) < cylinderInterpSepConst α ℓ₀ / 3 := by
        rw [← hw_eq, show dist u₁ (w_pt m ζ₁ : ℂ) =
          dist ζ₁.1.1 ((w_pt m ζ₁ : ℂ) + (k_int m ζ₁ : ℂ)) by
            simp only [u₁, dist_eq_norm]; congr 1; ring]
        exact (hdist_wk m ζ₁).trans_le (min_le_left _ _)
      have hdu₂ : dist (w_pt m ζ₂ : ℂ) u₂ < cylinderInterpSepConst α ℓ₀ / 3 := by
        rw [dist_comm, show dist u₂ (w_pt m ζ₂ : ℂ) =
          dist ζ₂.1.1 ((w_pt m ζ₂ : ℂ) + (k_int m ζ₂ : ℂ)) by
            simp only [u₂, dist_eq_norm]; congr 1; ring]
        exact (hdist_wk m ζ₂).trans_le (min_le_left _ _)
      have hu_eq : u₁ = u₂ := by
        by_contra hne
        have hsep := (Metric.isUniformlyDiscreteWith_iff.mp hsep_Z).2 u₁ hu₁ u₂ hu₂ hne
        have htri := dist_triangle u₁ (w_pt m ζ₂ : ℂ) u₂; linarith
      have hre_eq : ζ₁.1.1.re - ζ₂.1.1.re = ((k_int m ζ₁ - k_int m ζ₂ : ℤ) : ℝ) := by
        have h1 := congrArg Complex.re hu_eq; simp only [u₁, u₂, sub_re, intCast_re] at h1
        push_cast; linarith
      have hk_eq : k_int m ζ₁ = k_int m ζ₂ := by
        have hz₁ := (isCylinderWeakLimit_def ZSeq Z ▸ hlim).1 ζ₁.1.2
        have hz₂ := (isCylinderWeakLimit_def ZSeq Z ▸ hlim).1 ζ₂.1.2
        have hlt1 : (k_int m ζ₁ - k_int m ζ₂ : ℤ) < 1 := by
          exact_mod_cast (by linarith [hz₁.2, hz₂.1] : ((k_int m ζ₁ - k_int m ζ₂ : ℤ) : ℝ) < 1)
        have hgt1 : (-1 : ℤ) < k_int m ζ₁ - k_int m ζ₂ := by
          exact_mod_cast
            (by linarith [hz₁.1, hz₂.2] : (-1 : ℝ) < ((k_int m ζ₁ - k_int m ζ₂ : ℤ) : ℝ))
        omega
      have hval_eq : ζ₁.1.1 = ζ₂.1.1 := by
        dsimp [u₁, u₂] at hu_eq; rw [hk_eq] at hu_eq; exact sub_left_inj.mp hu_eq
      exact Subtype.ext (Subtype.ext hval_eq)
    have hex_seq : ∀ m : ℕ, ∃ F : CylinderFockSpace α ν, ‖F‖ ≤ ℓ₀ * ‖c‖ ∧
        ∀ ζ : S, F ((w_pt m ζ : ℂ) + (k_int m ζ : ℂ)) /
          (‖cylinderFockKernel α ν ((w_pt m ζ : ℂ) + (k_int m ζ : ℂ))‖ : ℂ) = c ζ.1 := by
      intro m
      let phase : S → ℂ := fun ζ ↦
        Classical.choose (cylinderFockKernel_add_int_norm_ratio (α := α) (ν := ν)
          (w_pt m ζ : ℂ) (k_int m ζ))
      have hphase_norm : ∀ ζ : S, ‖phase ζ‖ = 1 := fun ζ ↦
        (Classical.choose_spec (cylinderFockKernel_add_int_norm_ratio (α := α) (ν := ν)
          (w_pt m ζ : ℂ) (k_int m ζ))).1
      have hphase_eq : ∀ (ζ : S) (F : CylinderFockSpace α ν),
          F ((w_pt m ζ : ℂ) + (k_int m ζ : ℂ)) /
            (‖cylinderFockKernel α ν ((w_pt m ζ : ℂ) + (k_int m ζ : ℂ))‖ : ℂ) =
            phase ζ * (F (w_pt m ζ : ℂ) / (‖cylinderFockKernel α ν (w_pt m ζ : ℂ)‖ : ℂ)) :=
        fun ζ F ↦ (Classical.choose_spec (cylinderFockKernel_add_int_norm_ratio (α := α) (ν := ν)
          (w_pt m ζ : ℂ) (k_int m ζ))).2 F
      let cm : lp (fun _ : ZSeq (ψ m) ↦ ℂ) 2 :=
        ∑ ζ : S, lp.single 2 (w_pt m ζ) ((phase ζ)⁻¹ * c ζ.1)
      have hcm_eval : ∀ ζ : S, (cm : ZSeq (ψ m) → ℂ) (w_pt m ζ) = (phase ζ)⁻¹ * c ζ.1 := fun ζ ↦ by
        simp only [cm, lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
        rw [Finset.sum_eq_single ζ]
        · simp
        · intro ξ _ hne; simp [(hw_inj m).ne hne]
        · intro hnot; exact absurd (Finset.mem_univ ζ) hnot
      have h2real : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hcm_norm : ‖cm‖ ≤ ‖c‖ := by
        refine (sq_le_sq₀ (norm_nonneg cm) (norm_nonneg c)).mp ?_
        have hcm_sq : ‖cm‖ ^ 2 = ∑' z : ZSeq (ψ m), ‖(cm : ZSeq (ψ m) → ℂ) z‖ ^ 2 := by
          simpa [h2real] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) cm
        have hc_sq : ‖c‖ ^ 2 = ∑' ζ : Z, ‖(c : Z → ℂ) ζ‖ ^ 2 := by
          simpa [h2real] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
        have hsupp : Function.support (fun z : ZSeq (ψ m) ↦ ‖(cm : ZSeq (ψ m) → ℂ) z‖ ^ 2) ⊆
            (Finset.univ.image (w_pt m) : Set (ZSeq (ψ m))) := by
          intro z hz; by_contra hnot
          have h0 : (cm : ZSeq (ψ m) → ℂ) z = 0 := by
            simp only [cm, lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
            exact Finset.sum_eq_zero fun ζ _ ↦ by
              have hne : w_pt m ζ ≠ z := fun h ↦
                hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ζ, Finset.mem_univ _, h⟩))
              simp [hne]
          simp [h0] at hz
        rw [hcm_sq, tsum_eq_sum (fun z hz ↦ by
          by_contra hne; exact hz (hsupp (Function.mem_support.mpr hne))),
          Finset.sum_image (fun a _ b _ h ↦ hw_inj m h)]
        have hterm_eq : ∀ ζ ∈ (Finset.univ : Finset S),
            ‖(cm : ZSeq (ψ m) → ℂ) (w_pt m ζ)‖ ^ 2 = ‖(c : Z → ℂ) ζ.1‖ ^ 2 := fun ζ _ ↦ by
          rw [hcm_eval ζ, norm_mul, norm_inv, hphase_norm ζ, inv_one, one_mul]
        have hc_sum := (lp.memℓp c).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        simp only [h2real, Real.rpow_two] at hc_sum
        calc ∑ ζ : S, ‖(cm : ZSeq (ψ m) → ℂ) (w_pt m ζ)‖ ^ 2
            = ∑ ζ : S, ‖(c : Z → ℂ) ζ.1‖ ^ 2 := Finset.sum_congr rfl hterm_eq
          _ = ∑ ζ ∈ S, ‖(c : Z → ℂ) ζ‖ ^ 2 :=
              Finset.sum_attach S (fun ζ : Z ↦ ‖(c : Z → ℂ) ζ‖ ^ 2)
          _ ≤ ∑' ζ : Z, ‖(c : Z → ℂ) ζ‖ ^ 2 := hc_sum.sum_le_tsum S fun _ _ ↦ sq_nonneg _
          _ = ‖c‖ ^ 2 := hc_sq.symm
      obtain ⟨F, hFeq, hFnorm⟩ := (RKHS.isInterpolatingSet_iff.mp (hint (ψ m))).2.2 cm
      refine ⟨F, hFnorm.trans (mul_le_mul_of_nonneg_left hcm_norm hℓ₀.le), fun ζ ↦ ?_⟩
      have hFeq' : F (w_pt m ζ : ℂ) / (‖cylinderFockKernel α ν (w_pt m ζ : ℂ)‖ : ℂ) =
          (cm : ZSeq (ψ m) → ℂ) (w_pt m ζ) := by
        simpa [← cylinderFockKernel_def] using hFeq (w_pt m ζ)
      rw [hphase_eq ζ F, hFeq', hcm_eval ζ, ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hphase_norm]; exact one_ne_zero)), one_mul]
    choose F_seq hF_norm hF_interp using hex_seq
    obtain ⟨θ, G, hθ_mono, hG_norm, hG_conv⟩ :=
      exists_cylinderFock_of_locallyUniform_norm_bound (by positivity) hF_norm
    refine ⟨G, fun ζ hζ ↦ ?_, hG_norm⟩
    let u_seq : ℕ → ℂ := fun j ↦ (w_pt (θ j) ⟨ζ, hζ⟩ : ℂ) + (k_int (θ j) ⟨ζ, hζ⟩ : ℂ)
    have hu_lim : Tendsto u_seq atTop (𝓝 ζ.1) := by
      rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨J, hJ⟩ := exists_nat_gt (1 / η)
      refine ⟨J, fun j hj ↦ ?_⟩; rw [dist_comm]
      have h3 : (J : ℝ) ≤ (θ j : ℝ) := Nat.cast_le.mpr (hj.trans (hθ_mono.id_le j))
      have h4 : 1 / ((θ j : ℝ) + 2) < η := by
        rw [div_lt_iff₀ (by positivity)]
        have : 1 < (J : ℝ) * η := (div_lt_iff₀ hη).mp hJ; nlinarith
      exact (hdist_wk (θ j) ⟨ζ, hζ⟩).trans ((min_le_right _ _).trans_lt h4)
    have hF_eval_lim : Tendsto (fun j ↦ (F_seq (θ j) : ℂ → ℂ) (u_seq j)) atTop (𝓝 (G ζ.1)) := by
      rw [Metric.tendsto_atTop]; intro η hη
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
        ((G.continuous.continuousAt (x := ζ.1)).tendsto.comp hu_lim) (η / 2) (half_pos hη)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hu_lim 1 zero_lt_one
      obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
        ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hG_conv
          (Metric.closedBall ζ.1 1) (subset_univ _) (isCompact_closedBall ζ.1 1))
        (η / 2) (half_pos hη))
      refine ⟨max N₁ (max N₂ N₃), fun j hj ↦ ?_⟩
      have hu_ball : u_seq j ∈ Metric.closedBall ζ.1 1 :=
        Metric.mem_closedBall.mpr (hN₂ j (le_of_max_le_left (le_of_max_le_right hj))).le
      have hd1 : dist (G (u_seq j)) (G ζ.1) < η / 2 := hN₁ j (le_of_max_le_left hj)
      have hd2 := hN₃ j (le_of_max_le_right (le_of_max_le_right hj)) (u_seq j) hu_ball
      have htri := dist_triangle ((F_seq (θ j) : ℂ → ℂ) (u_seq j)) (G (u_seq j)) (G ζ.1)
      rw [dist_comm _ (G (u_seq j))] at htri; linarith
    have hker_lim : Tendsto (fun j ↦ (‖cylinderFockKernel α ν (u_seq j)‖ : ℂ)) atTop
        (𝓝 (‖cylinderFockKernel α ν ζ.1‖ : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_norm.comp
          (continuous_cylinderFockKernel α ν)).continuousAt.tendsto.comp hu_lim)
    have hquot_lim := hF_eval_lim.div hker_lim
      (Complex.ofReal_ne_zero.mpr (norm_cylinderFockKernel_pos ζ.1).ne')
    change Tendsto (fun j ↦ (F_seq (θ j) : ℂ → ℂ) (u_seq j) /
        (‖cylinderFockKernel α ν (u_seq j)‖ : ℂ)) atTop
      (𝓝 (G ζ.1 / (‖cylinderFockKernel α ν ζ.1‖ : ℂ))) at hquot_lim
    rw [show (fun j ↦ (F_seq (θ j) : ℂ → ℂ) (u_seq j) /
        (‖cylinderFockKernel α ν (u_seq j)‖ : ℂ)) = fun _ ↦ c ζ from
      funext fun j ↦ hF_interp (θ j) ⟨ζ, hζ⟩] at hquot_lim
    exact tendsto_nhds_unique hquot_lim tendsto_const_nhds
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    refine ⟨0, fun _ hζ ↦ by simp [hSne] at hζ, by simp only [norm_zero]; positivity⟩

/-- **Lemma 7 (`L1432`–`L1439`, `\label{weak-cv}`)**: if `IsCylinderWeakLimit ZSeq Z` and every
`ZSeq n` is `ℓ₀`-interpolating for `CylinderFockSpace α ν`, then `Z` is also `ℓ₀`-interpolating. -/
theorem RKHS.IsInterpolatingSet.of_isCylinderWeakLimit {α ν ℓ₀ : ℝ} [hα : Fact (0 < α)]
    {ZSeq : ℕ → Set ℂ} {Z : Set ℂ} (hlim : IsCylinderWeakLimit ZSeq Z)
    (hint : ∀ n, RKHS.IsInterpolatingSet (CylinderFockSpace α ν) (ZSeq n) ℓ₀) :
    RKHS.IsInterpolatingSet (CylinderFockSpace α ν) Z ℓ₀ := by
  classical
  have hℓ₀ : 0 < ℓ₀ := (RKHS.isInterpolatingSet_iff.mp (hint 0)).1
  have hsep_all : ∀ n, Metric.IsUniformlyDiscreteWith (cylinderInterpSepConst α ℓ₀)
      (cylinderLift (ZSeq n)) := fun n ↦
    isUniformlyDiscreteWith_cylinderInterpSepConst (hint n) le_rfl
  have hsep_Z : Metric.IsUniformlyDiscreteWith (cylinderInterpSepConst α ℓ₀) (cylinderLift Z) :=
    hlim.isUniformlyDiscreteWith hsep_all
  refine RKHS.isInterpolatingSet_iff.mpr ⟨hℓ₀, fun z _ ↦ by
    rw [← cylinderFockKernel_def]; exact cylinderFockKernel_ne_zero z, fun c ↦ ?_⟩
  let boxSet : ℕ → Set ℂ := fun m ↦
    Z ∩ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ -((m + 1 : ℕ) : ℝ) ≤ z.im ∧ z.im ≤ ((m + 1 : ℕ) : ℝ)}
  have hsep_sub : Metric.IsUniformlyDiscreteWith (cylinderInterpSepConst α ℓ₀) Z :=
    hsep_Z.subset (subset_cylinderLift Z)
  have hbox_fin : ∀ m : ℕ, (boxSet m).Finite := fun m ↦
    isFinite_inter_of_isCompact_of_isUniformlyDiscreteWith hsep_sub
      (isCompact_complex_rect 0 1 (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ))
  let S : ℕ → Finset Z := fun m ↦
    (hbox_fin m).toFinset.attach.image fun x ↦ ⟨x.1, ((hbox_fin m).mem_toFinset.mp x.2).1⟩
  have hS_mono : Monotone S := by
    intro m₁ m₂ hm ζ hζ; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hζ
    have hx_mem := (hbox_fin m₁).mem_toFinset.mp x.2
    have hm_le : ((m₁ + 1 : ℕ) : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.add_le_add_right hm 1)
    exact Finset.mem_image.mpr ⟨⟨x.1, (hbox_fin m₂).mem_toFinset.mpr
      ⟨hx_mem.1, hx_mem.2.1, hx_mem.2.2.1, by linarith [hx_mem.2.2.2.1],
        by linarith [hx_mem.2.2.2.2]⟩⟩, Finset.mem_attach _ _, rfl⟩
  have hS_exhaust : ∀ ζ : Z, ∃ m : ℕ, ζ ∈ S m := by
    intro ζ; obtain ⟨m, hm⟩ := exists_nat_gt |ζ.1.im|
    have hz_strip := (isCylinderWeakLimit_def ZSeq Z ▸ hlim).1 ζ.2; rw [abs_lt] at hm
    exact ⟨m, Finset.mem_image.mpr ⟨⟨ζ.1, (hbox_fin m).mem_toFinset.mpr
      ⟨ζ.2, hz_strip.1, hz_strip.2.le, by push_cast; linarith, by push_cast; linarith⟩⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩⟩
  choose F_m hF_m_eq hF_m_norm using
    fun m : ℕ ↦ exists_norm_le_finset_of_isCylinderWeakLimit hlim hint (S m) c
  obtain ⟨θ, G, hθ_mono, hG_norm, hG_conv⟩ :=
    exists_cylinderFock_of_locallyUniform_norm_bound (by positivity) hF_m_norm
  refine ⟨G, fun ζ ↦ ?_, hG_norm⟩
  obtain ⟨m₀, hm₀⟩ := hS_exhaust ζ
  have hlim_G : Tendsto (fun j ↦ (F_m (θ j) : ℂ → ℂ) ζ.1 /
      (‖cylinderFockKernel α ν ζ.1‖ : ℂ)) atTop
      (𝓝 (G ζ.1 / (‖cylinderFockKernel α ν ζ.1‖ : ℂ))) :=
    (hG_conv.tendsto_at (mem_univ ζ.1)).div_const _
  have hev : ∀ᶠ j in atTop, (F_m (θ j) : ℂ → ℂ) ζ.1 /
      (‖cylinderFockKernel α ν ζ.1‖ : ℂ) = c ζ := by
    filter_upwards [eventually_ge_atTop m₀] with j hj
    exact hF_m_eq (θ j) ζ (hS_mono (hj.trans (hθ_mono.id_le j)) hm₀)
  rw [← cylinderFockKernel_def]
  exact tendsto_nhds_unique (hlim_G.congr' hev) tendsto_const_nhds

private lemma exists_norm_le_finset_of_isCylinderWeakLimit_with {α ν C₀ : ℝ} [hα : Fact (0 < α)]
    {ZSeq : ℕ → Set ℂ} {Z : Set ℂ} (hlim : IsCylinderWeakLimit ZSeq Z)
    (hint : ∀ n, IsCylinderInterpolatingWith α ν (ZSeq n) C₀) (S : Finset Z) (a : Z → ℂ)
    (ha : Summable (fun ζ : Z ↦ ‖a ζ‖ ^ 2 * Real.exp (-α * ‖(ζ : ℂ)‖ ^ 2))) :
    ∃ F : CylinderFockSpace α ν, (∀ ζ ∈ S, F ζ.1 = a ζ) ∧
      ‖F‖ ^ 2 ≤ C₀ ^ 2 * ∑' ζ : Z, ‖a ζ‖ ^ 2 * Real.exp (-α * ‖(ζ : ℂ)‖ ^ 2) := by
  classical
  have hC₀ : 0 < C₀ := (isCylinderInterpolatingWith_def α ν (ZSeq 0) C₀ ▸ hint 0).1
  by_cases hSne : S.Nonempty
  · let ℓ₀ : ℝ := C₀ * cylinderFockPointwiseConst α
    have hℓ₀ : 0 < ℓ₀ := mul_pos hC₀ (cylinderFockPointwiseConst_pos α)
    have hsep_all : ∀ n, Metric.IsUniformlyDiscreteWith (cylinderInterpSepConst α ℓ₀)
        (cylinderLift (ZSeq n)) := fun n ↦
      isUniformlyDiscreteWith_cylinderInterpSepConst (rkhs_of_isCylinderInterpolatingWith (hint n))
        le_rfl
    have hδc : 0 < cylinderInterpSepConst α ℓ₀ := cylinderInterpSepConst_pos hα.out hℓ₀.le
    have hsep_Z : Metric.IsUniformlyDiscreteWith (cylinderInterpSepConst α ℓ₀) (cylinderLift Z) :=
      hlim.isUniformlyDiscreteWith hsep_all
    let R : ℝ := ((S.sup' hSne fun ζ ↦ ⌈|ζ.1.im|⌉₊ : ℕ) : ℝ) + 2
    have hR : 0 < R := by dsimp [R]; positivity
    have hR_mem : ∀ ζ ∈ S, |ζ.1.im| ≤ R := fun ζ hζ ↦ by
      have h1 : |ζ.1.im| ≤ (⌈|ζ.1.im|⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈|ζ.1.im|⌉₊ : ℝ) ≤ (S.sup' hSne fun ξ ↦ ⌈|ξ.1.im|⌉₊ : ℕ) :=
        Nat.cast_le.mpr (Finset.le_sup' (fun ξ : Z ↦ ⌈|ξ.1.im|⌉₊) hζ)
      dsimp [R]; linarith
    let ε_seq : ℕ → ℝ := fun m ↦ min (cylinderInterpSepConst α ℓ₀ / 3) (1 / ((m : ℝ) + 2))
    have hε_pos : ∀ m, 0 < ε_seq m := fun m ↦ by dsimp [ε_seq]; positivity
    have hex_N' : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        ∀ ζ ∈ S, ∃ w ∈ ZSeq n, ∃ k : ℤ, dist ζ.1 (w + (k : ℂ)) < ε_seq m := fun m ↦ by
      obtain ⟨N, hN⟩ := (isCylinderWeakLimit_def ZSeq Z ▸ hlim).2.2 R hR (ε_seq m) (hε_pos m)
      exact ⟨N, fun n hn ζ hζ ↦ (hN n hn).2 ζ.1 ζ.2 (hR_mem ζ hζ)⟩
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex_N' 0))
      (fun m prev ↦ max (prev + 1) (Classical.choose (hex_N' (m + 1))))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦ by
      dsimp [ψ]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hψ_approx : ∀ (m : ℕ) (ζ : Z), ζ ∈ S →
        ∃ w ∈ ZSeq (ψ m), ∃ k : ℤ, dist ζ.1 (w + (k : ℂ)) < ε_seq m := fun m ζ hζ ↦ by
      cases m with
      | zero => exact Classical.choose_spec (hex_N' 0) (ψ 0) le_rfl ζ hζ
      | succ m => exact Classical.choose_spec (hex_N' (m + 1)) (ψ (m + 1)) (le_max_right _ _) ζ hζ
    let w_pt : ∀ (m : ℕ) (ζ : S), ZSeq (ψ m) := fun m ζ ↦
      ⟨Classical.choose (hψ_approx m ζ.1 ζ.2), (Classical.choose_spec (hψ_approx m ζ.1 ζ.2)).1⟩
    let k_int : ℕ → S → ℤ := fun m ζ ↦
      Classical.choose (Classical.choose_spec (hψ_approx m ζ.1 ζ.2)).2
    have hdist_wk : ∀ (m : ℕ) (ζ : S),
        dist ζ.1.1 ((w_pt m ζ : ℂ) + (k_int m ζ : ℂ)) < ε_seq m := fun m ζ ↦
      Classical.choose_spec (Classical.choose_spec (hψ_approx m ζ.1 ζ.2)).2
    have hw_inj : ∀ m : ℕ, Function.Injective (w_pt m) := by
      intro m ζ₁ ζ₂ heq
      have hw_eq : (w_pt m ζ₁ : ℂ) = (w_pt m ζ₂ : ℂ) := congrArg Subtype.val heq
      let u₁ : ℂ := ζ₁.1.1 - (k_int m ζ₁ : ℂ); let u₂ : ℂ := ζ₂.1.1 - (k_int m ζ₂ : ℂ)
      have hu₁ : u₁ ∈ cylinderLift Z := mem_cylinderLift_iff.mpr ⟨ζ₁.1.1, ζ₁.1.2, -k_int m ζ₁, by
        simp [u₁, sub_eq_add_neg]⟩
      have hu₂ : u₂ ∈ cylinderLift Z := mem_cylinderLift_iff.mpr ⟨ζ₂.1.1, ζ₂.1.2, -k_int m ζ₂, by
        simp [u₂, sub_eq_add_neg]⟩
      have hdu₁ : dist u₁ (w_pt m ζ₂ : ℂ) < cylinderInterpSepConst α ℓ₀ / 3 := by
        rw [← hw_eq, show dist u₁ (w_pt m ζ₁ : ℂ) =
          dist ζ₁.1.1 ((w_pt m ζ₁ : ℂ) + (k_int m ζ₁ : ℂ)) by
            simp only [u₁, dist_eq_norm]; congr 1; ring]
        exact (hdist_wk m ζ₁).trans_le (min_le_left _ _)
      have hdu₂ : dist (w_pt m ζ₂ : ℂ) u₂ < cylinderInterpSepConst α ℓ₀ / 3 := by
        rw [dist_comm, show dist u₂ (w_pt m ζ₂ : ℂ) =
          dist ζ₂.1.1 ((w_pt m ζ₂ : ℂ) + (k_int m ζ₂ : ℂ)) by
            simp only [u₂, dist_eq_norm]; congr 1; ring]
        exact (hdist_wk m ζ₂).trans_le (min_le_left _ _)
      have hu_eq : u₁ = u₂ := by
        by_contra hne
        have hsep := (Metric.isUniformlyDiscreteWith_iff.mp hsep_Z).2 u₁ hu₁ u₂ hu₂ hne
        have htri := dist_triangle u₁ (w_pt m ζ₂ : ℂ) u₂; linarith
      have hre_eq : ζ₁.1.1.re - ζ₂.1.1.re = ((k_int m ζ₁ - k_int m ζ₂ : ℤ) : ℝ) := by
        have h1 := congrArg Complex.re hu_eq; simp only [u₁, u₂, sub_re, intCast_re] at h1
        push_cast; linarith
      have hk_eq : k_int m ζ₁ = k_int m ζ₂ := by
        have hz₁ := (isCylinderWeakLimit_def ZSeq Z ▸ hlim).1 ζ₁.1.2
        have hz₂ := (isCylinderWeakLimit_def ZSeq Z ▸ hlim).1 ζ₂.1.2
        have hlt1 : (k_int m ζ₁ - k_int m ζ₂ : ℤ) < 1 := by
          exact_mod_cast (by linarith [hz₁.2, hz₂.1] : ((k_int m ζ₁ - k_int m ζ₂ : ℤ) : ℝ) < 1)
        have hgt1 : (-1 : ℤ) < k_int m ζ₁ - k_int m ζ₂ := by
          exact_mod_cast
            (by linarith [hz₁.1, hz₂.2] : (-1 : ℝ) < ((k_int m ζ₁ - k_int m ζ₂ : ℤ) : ℝ))
        omega
      have hval_eq : ζ₁.1.1 = ζ₂.1.1 := by
        dsimp [u₁, u₂] at hu_eq; rw [hk_eq] at hu_eq; exact sub_left_inj.mp hu_eq
      exact Subtype.ext (Subtype.ext hval_eq)
    let u_m : ℕ → S → ℂ := fun m ζ ↦ (w_pt m ζ : ℂ) + (k_int m ζ : ℂ)
    let q : ℕ → S → ℂ := fun m ζ ↦ Complex.exp
      (2 * Real.pi * Complex.I * (k_int m ζ : ℂ) * (ν : ℂ) +
        (α / 2 : ℂ) * (k_int m ζ : ℂ) ^ 2 + (α : ℂ) * (w_pt m ζ : ℂ) * (k_int m ζ : ℂ))
    have hq_norm : ∀ (m : ℕ) (ζ : S),
        ‖q m ζ‖ * Real.exp (-(α / 2) * ‖u_m m ζ‖ ^ 2) =
          Real.exp (-(α / 2) * ‖(w_pt m ζ : ℂ)‖ ^ 2) := fun m ζ ↦ by
      have h0_ne : (cylinderFockMode α ν 0 : ℂ → ℂ) (w_pt m ζ : ℂ) ≠ 0 := by
        rw [cylinderFockMode_apply]; exact Complex.exp_ne_zero _
      have hm := norm_mul_exp_add_int_of_isCylinderQuasiPeriodic
        (cylinderFockMode α ν 0).isCylinderQuasiPeriodic (w_pt m ζ : ℂ) (k_int m ζ)
      rw [(cylinderFockMode α ν 0).isCylinderQuasiPeriodic, norm_mul, mul_assoc] at hm
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr h0_ne)
        (by dsimp only [u_m, q]; rw [mul_left_comm]; exact hm)
    let T : ℕ → ℝ := fun m ↦ ∑ ζ : S, ‖a ζ.1‖ ^ 2 * Real.exp (-α * ‖u_m m ζ‖ ^ 2)
    have hT_nn : ∀ m, 0 ≤ T m := fun m ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    let T₀ : ℝ := ∑ ζ ∈ S, ‖a ζ‖ ^ 2 * Real.exp (-α * ‖(ζ : ℂ)‖ ^ 2)
    have hT₀_nn : 0 ≤ T₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hT_lim : Tendsto T atTop (𝓝 T₀) := by
      have hT₀_eq : T₀ = ∑ ζ : S, ‖a ζ.1‖ ^ 2 * Real.exp (-α * ‖(ζ.1 : ℂ)‖ ^ 2) :=
        (Finset.sum_attach S (fun ζ : Z ↦ ‖a ζ‖ ^ 2 * Real.exp (-α * ‖(ζ : ℂ)‖ ^ 2))).symm
      rw [hT₀_eq]
      refine tendsto_finsetSum Finset.univ fun ζ _ ↦ ?_
      have hu_lim : Tendsto (fun m ↦ u_m m ζ) atTop (𝓝 ζ.1.1) := by
        rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨J, hJ⟩ := exists_nat_gt (1 / η)
        refine ⟨J, fun m hm ↦ ?_⟩; rw [dist_comm]
        have h3 : (J : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have h4 : 1 / ((m : ℝ) + 2) < η := by
          rw [div_lt_iff₀ (by positivity)]
          have : 1 < (J : ℝ) * η := (div_lt_iff₀ hη).mp hJ; nlinarith
        exact (hdist_wk m ζ).trans ((min_le_right _ _).trans_lt h4)
      have hcont : Continuous (fun u : ℂ ↦ ‖a ζ.1‖ ^ 2 * Real.exp (-α * ‖u‖ ^ 2)) := by fun_prop
      exact (hcont.continuousAt.tendsto).comp hu_lim
    have hex_seq : ∀ m : ℕ, ∃ F : CylinderFockSpace α ν,
        ‖F‖ ≤ C₀ * Real.sqrt (T m) ∧ ∀ ζ : S, F (u_m m ζ) = a ζ.1 := by
      intro m
      let bm : ZSeq (ψ m) → ℂ := fun w ↦
        if h : ∃ ζ : S, w_pt m ζ = w then (q m h.choose)⁻¹ * a h.choose.1 else 0
      have hbm_at : ∀ ζ : S, bm (w_pt m ζ) = (q m ζ)⁻¹ * a ζ.1 := fun ζ ↦ by
        have hex : ∃ ξ : S, w_pt m ξ = w_pt m ζ := ⟨ζ, rfl⟩
        dsimp only [bm]; rw [dite_eq_left hex, hw_inj m hex.choose_spec]
      have hbm_supp : Function.support
          (fun w : ZSeq (ψ m) ↦ ‖bm w‖ ^ 2 * Real.exp (-α * ‖(w : ℂ)‖ ^ 2)) ⊆
          (Finset.univ.image (w_pt m) : Set (ZSeq (ψ m))) := by
        intro w hw; by_contra hnot; apply hw
        have h0 : bm w = 0 := by
          dsimp only [bm]
          exact dite_eq_right fun ⟨ζ, hζ⟩ ↦
            hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ζ, Finset.mem_univ _, hζ⟩))
        simp [h0]
      have hbm_out : ∀ w ∉ Finset.univ.image (w_pt m),
          ‖bm w‖ ^ 2 * Real.exp (-α * ‖(w : ℂ)‖ ^ 2) = 0 := fun w hw ↦ by
        by_contra hne; exact hw (hbm_supp (Function.mem_support.mpr hne))
      have hbm_sum : Summable
          (fun w : ZSeq (ψ m) ↦ ‖bm w‖ ^ 2 * Real.exp (-α * ‖(w : ℂ)‖ ^ 2)) :=
        summable_of_ne_finset_zero hbm_out
      have hbm_tsum : ∑' w : ZSeq (ψ m), ‖bm w‖ ^ 2 * Real.exp (-α * ‖(w : ℂ)‖ ^ 2) = T m := by
        rw [tsum_eq_sum hbm_out, Finset.sum_image (fun x _ y _ h ↦ hw_inj m h)]
        refine Finset.sum_congr rfl fun ζ _ ↦ ?_
        have hsq : ∀ (r t : ℝ), (r * Real.exp (-(α / 2) * t)) ^ 2 = r ^ 2 * Real.exp (-α * t) :=
          fun r t ↦ by rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring
        rw [← hsq, ← hsq]; congr 1
        rw [hbm_at ζ, norm_mul, norm_inv, mul_assoc, ← hq_norm m ζ]
        have hq_ne : ‖q m ζ‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)
        rw [mul_left_comm ‖q m ζ‖⁻¹, ← mul_assoc ‖q m ζ‖⁻¹, inv_mul_cancel₀ hq_ne, one_mul]
      obtain ⟨F, hFa, hF_sq⟩ := (isCylinderInterpolatingWith_def α ν (ZSeq (ψ m)) C₀ ▸
        hint (ψ m)).2 bm hbm_sum
      rw [hbm_tsum] at hF_sq
      refine ⟨F, (sq_le_sq₀ (norm_nonneg F) (by positivity)).mp
        (hF_sq.trans_eq (by rw [mul_pow, Real.sq_sqrt (hT_nn m)])), fun ζ ↦ ?_⟩
      change F ((w_pt m ζ : ℂ) + (k_int m ζ : ℂ)) = a ζ.1
      rw [F.isCylinderQuasiPeriodic]
      change q m ζ * F (w_pt m ζ : ℂ) = a ζ.1
      rw [hFa (w_pt m ζ), hbm_at ζ, ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
    choose F_seq hF_norm hF_interp using hex_seq
    have hB_lim : Tendsto (fun m ↦ C₀ * Real.sqrt (T m)) atTop (𝓝 (C₀ * Real.sqrt T₀)) :=
      tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hT_lim)
    obtain ⟨θ, G, hθ_mono, hG_norm, hG_conv⟩ :=
      exists_cylinderFock_of_locallyUniform_tendsto_bound (by positivity) hB_lim hF_norm
    refine ⟨G, fun ζ hζ ↦ ?_, ?_⟩
    · have hu_lim : Tendsto (fun j ↦ u_m (θ j) ⟨ζ, hζ⟩) atTop (𝓝 ζ.1) := by
        rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨J, hJ⟩ := exists_nat_gt (1 / η)
        refine ⟨J, fun j hj ↦ ?_⟩; rw [dist_comm]
        have h3 : (J : ℝ) ≤ (θ j : ℝ) := Nat.cast_le.mpr (hj.trans (hθ_mono.id_le j))
        have h4 : 1 / ((θ j : ℝ) + 2) < η := by
          rw [div_lt_iff₀ (by positivity)]
          have : 1 < (J : ℝ) * η := (div_lt_iff₀ hη).mp hJ; nlinarith
        exact (hdist_wk (θ j) ⟨ζ, hζ⟩).trans ((min_le_right _ _).trans_lt h4)
      have hF_eval_lim : Tendsto (fun j ↦ (F_seq (θ j) : ℂ → ℂ) (u_m (θ j) ⟨ζ, hζ⟩))
          atTop (𝓝 (G ζ.1)) := by
        rw [Metric.tendsto_atTop]; intro η hη
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
          ((G.continuous.continuousAt (x := ζ.1)).tendsto.comp hu_lim) (η / 2) (half_pos hη)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hu_lim 1 zero_lt_one
        obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
          ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hG_conv
            (Metric.closedBall ζ.1 1) (subset_univ _) (isCompact_closedBall ζ.1 1))
          (η / 2) (half_pos hη))
        refine ⟨max N₁ (max N₂ N₃), fun j hj ↦ ?_⟩
        have hu_ball : u_m (θ j) ⟨ζ, hζ⟩ ∈ Metric.closedBall ζ.1 1 :=
          Metric.mem_closedBall.mpr (hN₂ j (le_of_max_le_left (le_of_max_le_right hj))).le
        have hd1 : dist (G (u_m (θ j) ⟨ζ, hζ⟩)) (G ζ.1) < η / 2 := hN₁ j (le_of_max_le_left hj)
        have hd2 := hN₃ j (le_of_max_le_right (le_of_max_le_right hj)) _ hu_ball
        have htri := dist_triangle ((F_seq (θ j) : ℂ → ℂ) (u_m (θ j) ⟨ζ, hζ⟩))
          (G (u_m (θ j) ⟨ζ, hζ⟩)) (G ζ.1)
        rw [dist_comm _ (G (u_m (θ j) ⟨ζ, hζ⟩))] at htri; linarith
      rw [show (fun j ↦ (F_seq (θ j) : ℂ → ℂ) (u_m (θ j) ⟨ζ, hζ⟩)) = fun _ ↦ a ζ from
        funext fun j ↦ hF_interp (θ j) ⟨ζ, hζ⟩] at hF_eval_lim
      exact tendsto_nhds_unique hF_eval_lim tendsto_const_nhds
    · have hG_sq : ‖G‖ ^ 2 ≤ C₀ ^ 2 * T₀ := by
        calc ‖G‖ ^ 2 ≤ (C₀ * Real.sqrt T₀) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg G) hG_norm 2
          _ = C₀ ^ 2 * T₀ := by rw [mul_pow, Real.sq_sqrt hT₀_nn]
      exact hG_sq.trans (mul_le_mul_of_nonneg_left
        (ha.sum_le_tsum S fun _ _ ↦ by positivity) (sq_nonneg C₀))
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    refine ⟨0, fun _ hζ ↦ by simp [hSne] at hζ, ?_⟩
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (sq_nonneg C₀) (tsum_nonneg fun _ ↦ by positivity)

/-- **Lemma 7 (`L1432`–`L1439`, `\label{weak-cv}`, Definition 2 constant)**: if
`IsCylinderWeakLimit ZSeq Z` and every `ZSeq n` satisfies
`IsCylinderInterpolatingWith α ν (ZSeq n) C₀`, then `IsCylinderInterpolatingWith α ν Z C₀`. -/
theorem IsCylinderInterpolatingWith.of_isCylinderWeakLimit {α ν C₀ : ℝ} [hα : Fact (0 < α)]
    {ZSeq : ℕ → Set ℂ} {Z : Set ℂ} (hlim : IsCylinderWeakLimit ZSeq Z)
    (hint : ∀ n, IsCylinderInterpolatingWith α ν (ZSeq n) C₀) :
    IsCylinderInterpolatingWith α ν Z C₀ := by
  classical
  have hC₀ : 0 < C₀ := (isCylinderInterpolatingWith_def α ν (ZSeq 0) C₀ ▸ hint 0).1
  let ℓ₀ : ℝ := C₀ * cylinderFockPointwiseConst α
  have hsep_all : ∀ n, Metric.IsUniformlyDiscreteWith (cylinderInterpSepConst α ℓ₀)
      (cylinderLift (ZSeq n)) := fun n ↦
    isUniformlyDiscreteWith_cylinderInterpSepConst (rkhs_of_isCylinderInterpolatingWith (hint n))
      le_rfl
  have hsep_Z : Metric.IsUniformlyDiscreteWith (cylinderInterpSepConst α ℓ₀) (cylinderLift Z) :=
    hlim.isUniformlyDiscreteWith hsep_all
  rw [isCylinderInterpolatingWith_def]
  refine ⟨hC₀, fun a ha ↦ ?_⟩
  let boxSet : ℕ → Set ℂ := fun m ↦
    Z ∩ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ -((m + 1 : ℕ) : ℝ) ≤ z.im ∧ z.im ≤ ((m + 1 : ℕ) : ℝ)}
  have hsep_sub : Metric.IsUniformlyDiscreteWith (cylinderInterpSepConst α ℓ₀) Z :=
    hsep_Z.subset (subset_cylinderLift Z)
  have hbox_fin : ∀ m : ℕ, (boxSet m).Finite := fun m ↦
    isFinite_inter_of_isCompact_of_isUniformlyDiscreteWith hsep_sub
      (isCompact_complex_rect 0 1 (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ))
  let S : ℕ → Finset Z := fun m ↦
    (hbox_fin m).toFinset.attach.image fun x ↦ ⟨x.1, ((hbox_fin m).mem_toFinset.mp x.2).1⟩
  have hS_mono : Monotone S := by
    intro m₁ m₂ hm ζ hζ; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hζ
    have hx_mem := (hbox_fin m₁).mem_toFinset.mp x.2
    have hm_le : ((m₁ + 1 : ℕ) : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.add_le_add_right hm 1)
    exact Finset.mem_image.mpr ⟨⟨x.1, (hbox_fin m₂).mem_toFinset.mpr
      ⟨hx_mem.1, hx_mem.2.1, hx_mem.2.2.1, by linarith [hx_mem.2.2.2.1],
        by linarith [hx_mem.2.2.2.2]⟩⟩, Finset.mem_attach _ _, rfl⟩
  have hS_exhaust : ∀ ζ : Z, ∃ m : ℕ, ζ ∈ S m := by
    intro ζ; obtain ⟨m, hm⟩ := exists_nat_gt |ζ.1.im|
    have hz_strip := (isCylinderWeakLimit_def ZSeq Z ▸ hlim).1 ζ.2; rw [abs_lt] at hm
    exact ⟨m, Finset.mem_image.mpr ⟨⟨ζ.1, (hbox_fin m).mem_toFinset.mpr
      ⟨ζ.2, hz_strip.1, hz_strip.2.le, by push_cast; linarith, by push_cast; linarith⟩⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩⟩
  let T_tot : ℝ := ∑' ζ : Z, ‖a ζ‖ ^ 2 * Real.exp (-α * ‖(ζ : ℂ)‖ ^ 2)
  have hT_tot_nn : 0 ≤ T_tot := tsum_nonneg fun _ ↦ by positivity
  choose F_m hF_m_eq hF_m_sq using
    fun m : ℕ ↦ exists_norm_le_finset_of_isCylinderWeakLimit_with hlim hint (S m) a ha
  have hF_m_norm : ∀ m : ℕ, ‖F_m m‖ ≤ C₀ * Real.sqrt T_tot := fun m ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      ((hF_m_sq m).trans_eq (by rw [mul_pow, Real.sq_sqrt hT_tot_nn]))
  obtain ⟨θ, G, hθ_mono, hG_norm, hG_conv⟩ :=
    exists_cylinderFock_of_locallyUniform_norm_bound (by positivity) hF_m_norm
  refine ⟨G, fun ζ ↦ ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := hS_exhaust ζ
    have hlim_G : Tendsto (fun j ↦ (F_m (θ j) : ℂ → ℂ) ζ.1) atTop (𝓝 (G ζ.1)) :=
      hG_conv.tendsto_at (mem_univ ζ.1)
    have hev : ∀ᶠ j in atTop, (F_m (θ j) : ℂ → ℂ) ζ.1 = a ζ := by
      filter_upwards [eventually_ge_atTop m₀] with j hj
      exact hF_m_eq (θ j) ζ (hS_mono (hj.trans (hθ_mono.id_le j)) hm₀)
    exact tendsto_nhds_unique (hlim_G.congr' hev) tendsto_const_nhds
  · calc ‖G‖ ^ 2 ≤ (C₀ * Real.sqrt T_tot) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg G) hG_norm 2
      _ = C₀ ^ 2 * T_tot := by rw [mul_pow, Real.sq_sqrt hT_tot_nn]

/-- **Lemma 7 (`L1432`–`L1439`, `\label{weak-cv}`)**: lower semicontinuity
`N_2(Z) ≤ liminf_{n → ∞} N_2(Z_n)` under cylindrical weak convergence `ZSeq → Z` when the
`liminf` is finite (`IsCoboundedUnder (· ≥ ·)`). -/
theorem cylinderInterpolatingConst_le_liminf_of_isCylinderWeakLimit {α ν : ℝ} [hα : Fact (0 < α)]
    {ZSeq : ℕ → Set ℂ} {Z : Set ℂ} (hlim : IsCylinderWeakLimit ZSeq Z)
    (hint : ∀ n, IsCylinderFockInterpolatingSet α ν (ZSeq n))
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun n ↦ cylinderInterpolatingConst α ν (ZSeq n))) :
    cylinderInterpolatingConst α ν Z ≤
      liminf (fun n ↦ cylinderInterpolatingConst α ν (ZSeq n)) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun ℓ₀ hℓ₀ ↦ ?_
  obtain ⟨φ, hφ_mono, hφ_lt⟩ :=
    extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (hu := hcobdd) hℓ₀)
  have hlim_sub : IsCylinderWeakLimit (ZSeq ∘ φ) Z := by
    have hlim' := isCylinderWeakLimit_def ZSeq Z ▸ hlim
    refine (isCylinderWeakLimit_def _ Z).mpr ⟨hlim'.1, fun k ↦ hlim'.2.1 (φ k), fun R hR ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hlim'.2.2 R hR ε hε
    exact ⟨N, fun k hk ↦ hN (φ k) (hk.trans (hφ_mono.id_le k))⟩
  exact cylinderInterpolatingConst_le_of_with
    (IsCylinderInterpolatingWith.of_isCylinderWeakLimit hlim_sub fun k ↦
      exists_isCylinderInterpolatingWith_of_lt (hint (φ k)) (hφ_lt k))

/-! ### 3. Extremal Normalized Evaluation Distance `ϱ_2(z, Z)` (`L1441`–`L1448`) -/

/-- Extremal Gaussian-weighted evaluation distance
`\varrho_2(z, Z) = \sup \{ e^{-\frac{\alpha}{2}|z|^2}|F(z)| : F|_Z = 0, \|F\| \le 1 \}`
(`L1441`–`L1447` of `arXiv:2412.21094v2`). -/
@[expose] def cylinderInterpDist (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (z : ℂ) : ℝ :=
  sSup {r : ℝ | ∃ F : CylinderFockSpace α ν, (∀ ζ ∈ Z, F ζ = 0) ∧ ‖F‖ ≤ 1 ∧
    r = ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)}

/-- Definitional equation for `cylinderInterpDist`. -/
theorem cylinderInterpDist_def (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (z : ℂ) :
    cylinderInterpDist α ν Z z =
      sSup {r : ℝ | ∃ F : CylinderFockSpace α ν, (∀ ζ ∈ Z, F ζ = 0) ∧ ‖F‖ ≤ 1 ∧
        r = ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)} := rfl

/-- Closed vanishing submodule `{F ∈ CylinderFockSpace α ν | ∀ ζ ∈ Z, F ζ = 0}`. -/
@[expose] def cylinderVanishingSubmodule (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    Submodule ℂ (CylinderFockSpace α ν) where
  carrier := {F : CylinderFockSpace α ν | ∀ ζ ∈ Z, F ζ = 0}
  zero_mem' _ _ := by rw [RKHS.coe_zero, Pi.zero_apply]
  add_mem' hF hG ζ hζ := by simp [hF ζ hζ, hG ζ hζ]
  smul_mem' c _ hF ζ hζ := by simp [hF ζ hζ]

/-- Closedness of `cylinderVanishingSubmodule α ν Z` in `CylinderFockSpace α ν`. -/
theorem isClosed_cylinderVanishingSubmodule (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    IsClosed (cylinderVanishingSubmodule α ν Z : Set (CylinderFockSpace α ν)) := by
  have heq : (cylinderVanishingSubmodule α ν Z : Set (CylinderFockSpace α ν)) =
      ⋂ ζ : Z, (RKHS.eval (CylinderFockSpace α ν) ζ.1) ⁻¹' {0} := by
    ext F; simp [cylinderVanishingSubmodule]
  rw [heq]; exact isClosed_iInter fun ζ ↦
    isClosed_singleton.preimage (RKHS.eval (CylinderFockSpace α ν) ζ.1).continuous

/-- Completeness of the closed vanishing submodule `cylinderVanishingSubmodule α ν Z`. -/
instance instCompleteSpaceCylinderVanishingSubmodule (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    CompleteSpace (cylinderVanishingSubmodule α ν Z) :=
  (isClosed_cylinderVanishingSubmodule α ν Z).completeSpace_coe

/-- Riesz projection representation:
`cylinderInterpDist α ν Z z = ‖P_{V_Z} K_z‖ * exp (-(α / 2) ‖z‖²)`. -/
theorem cylinderInterpDist_eq_norm_starProjection (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (z : ℂ) :
    cylinderInterpDist α ν Z z =
      ‖(cylinderVanishingSubmodule α ν Z).starProjection (cylinderFockKernel α ν z)‖ *
        Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
  let V := cylinderVanishingSubmodule α ν Z
  let p : CylinderFockSpace α ν := V.starProjection (cylinderFockKernel α ν z)
  have hp_mem : p ∈ V := Submodule.starProjection_apply_mem V (cylinderFockKernel α ν z)
  have hinner_p : ∀ F ∈ V, F z = ⟪p, F⟫_ℂ := fun F hF ↦ by
    have h0 : ⟪F, cylinderFockKernel α ν z - p⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal V _).mp
        (Submodule.sub_starProjection_mem_orthogonal (cylinderFockKernel α ν z)) F hF
    have h0' : ⟪cylinderFockKernel α ν z - p, F⟫_ℂ = 0 := by
      rw [← inner_conj_symm, h0, map_zero]
    rw [inner_sub_left, inner_cylinderFockKernel_left, sub_eq_zero] at h0'; exact h0'
  have hub : ∀ r ∈ {r : ℝ | ∃ F : CylinderFockSpace α ν, (∀ ζ ∈ Z, F ζ = 0) ∧ ‖F‖ ≤ 1 ∧
      r = ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)}, r ≤ ‖p‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
    rintro _ ⟨F, hFZ, hF1, rfl⟩
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [hinner_p F hFZ]
    exact (norm_inner_le_norm p F).trans (mul_le_of_le_one_right (norm_nonneg p) hF1)
  have h0_mem : (0 : ℝ) ∈ {r : ℝ | ∃ F : CylinderFockSpace α ν, (∀ ζ ∈ Z, F ζ = 0) ∧ ‖F‖ ≤ 1 ∧
      r = ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)} :=
    ⟨0, fun _ _ ↦ by rw [RKHS.coe_zero, Pi.zero_apply], by simp, by simp⟩
  rw [cylinderInterpDist_def]
  apply le_antisymm (csSup_le ⟨0, h0_mem⟩ hub)
  by_cases hp0 : p = 0
  · rw [hp0, norm_zero, zero_mul]
    exact le_csSup ⟨‖p‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2), hub⟩ h0_mem
  · let F₀ : CylinderFockSpace α ν := ((‖p‖ : ℝ)⁻¹ : ℂ) • p
    have hF₀_norm : ‖F₀‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg (norm_nonneg p),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0)]
    have hF₀_val : ‖F₀ z‖ = ‖p‖ := by
      rw [hinner_p F₀ (V.smul_mem _ hp_mem)]
      dsimp only [F₀]
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, norm_inv, norm_pow]
      simp [norm_real, sq, ← mul_assoc]
    exact le_csSup ⟨‖p‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2), hub⟩
      ⟨F₀, V.smul_mem _ hp_mem, hF₀_norm, by rw [hF₀_val]⟩

/-- Existence of an extremal function `F ∈ CylinderFockSpace α ν` attaining
`cylinderInterpDist α ν Z z`. -/
theorem exists_attain_cylinderInterpDist (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (z : ℂ) :
    ∃ F : CylinderFockSpace α ν, (∀ ζ ∈ Z, F ζ = 0) ∧ ‖F‖ ≤ 1 ∧
      ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) = cylinderInterpDist α ν Z z := by
  rw [cylinderInterpDist_eq_norm_starProjection]
  let V := cylinderVanishingSubmodule α ν Z
  let p : CylinderFockSpace α ν := V.starProjection (cylinderFockKernel α ν z)
  have hp_mem : p ∈ V := Submodule.starProjection_apply_mem V (cylinderFockKernel α ν z)
  have hinner_p : ∀ F ∈ V, F z = ⟪p, F⟫_ℂ := fun F hF ↦ by
    have h0 : ⟪F, cylinderFockKernel α ν z - p⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal V _).mp
        (Submodule.sub_starProjection_mem_orthogonal (cylinderFockKernel α ν z)) F hF
    have h0' : ⟪cylinderFockKernel α ν z - p, F⟫_ℂ = 0 := by
      rw [← inner_conj_symm, h0, map_zero]
    rw [inner_sub_left, inner_cylinderFockKernel_left, sub_eq_zero] at h0'; exact h0'
  by_cases hp0 : p = 0
  · refine ⟨0, fun _ _ ↦ by rw [RKHS.coe_zero, Pi.zero_apply], by simp, ?_⟩
    dsimp only [p, V] at hp0; simp [hp0]
  · let F₀ : CylinderFockSpace α ν := ((‖p‖ : ℝ)⁻¹ : ℂ) • p
    have hF₀_norm : ‖F₀‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg (norm_nonneg p),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0)]
    have hF₀_val : ‖F₀ z‖ = ‖p‖ := by
      rw [hinner_p F₀ (V.smul_mem _ hp_mem)]; dsimp only [F₀]
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, norm_inv, norm_pow]
      simp [norm_real, sq, ← mul_assoc]
    exact ⟨F₀, V.smul_mem _ hp_mem, hF₀_norm, by rw [hF₀_val]⟩

/-- Nonnegativity of `cylinderInterpDist α ν Z z`. -/
theorem cylinderInterpDist_nonneg (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (z : ℂ) :
    0 ≤ cylinderInterpDist α ν Z z := by
  rw [cylinderInterpDist_eq_norm_starProjection]; positivity

/-- Pointwise upper bound `cylinderInterpDist α ν Z z ≤ cylinderFockPointwiseConst α`. -/
theorem cylinderInterpDist_le_cylinderFockPointwiseConst (α ν : ℝ) [Fact (0 < α)]
    (Z : Set ℂ) (z : ℂ) :
    cylinderInterpDist α ν Z z ≤ cylinderFockPointwiseConst α := by
  rw [cylinderInterpDist_eq_norm_starProjection]
  let V := cylinderVanishingSubmodule α ν Z
  let p := V.starProjection (cylinderFockKernel α ν z)
  have hp_le : ‖p‖ ≤ ‖cylinderFockKernel α ν z‖ := by
    have horth : ⟪p, cylinderFockKernel α ν z - p⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal V _).mp
        (Submodule.sub_starProjection_mem_orthogonal (cylinderFockKernel α ν z))
        p (Submodule.starProjection_apply_mem V _)
    have hpyth : ‖cylinderFockKernel α ν z‖ ^ 2 = ‖p‖ ^ 2 + ‖cylinderFockKernel α ν z - p‖ ^ 2 := by
      rw [show cylinderFockKernel α ν z = p + (cylinderFockKernel α ν z - p) by abel,
        norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero, add_sub_cancel_left]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by nlinarith [sq_nonneg ‖cylinderFockKernel α ν z - p‖])
  exact (mul_le_mul_of_nonneg_right hp_le (Real.exp_pos _).le).trans
    (norm_cylinderFockKernel_mul_exp_le z)

/-- Continuity of `z ↦ cylinderInterpDist α ν Z z` on `ℂ`. -/
theorem continuous_cylinderInterpDist (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    Continuous (cylinderInterpDist α ν Z) := by
  let V := cylinderVanishingSubmodule α ν Z
  have heq : cylinderInterpDist α ν Z = fun z : ℂ ↦
      ‖V.starProjection (cylinderFockKernel α ν z)‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) :=
    funext fun z ↦ cylinderInterpDist_eq_norm_starProjection α ν Z z
  rw [heq]
  have h1 : Continuous (fun z : ℂ ↦ ‖V.starProjection (cylinderFockKernel α ν z)‖) :=
    continuous_norm.comp
      ((Submodule.starProjection V).continuous.comp (continuous_cylinderFockKernel α ν))
  fun_prop

/-- Integer horizontal periodicity of `cylinderInterpDist α ν Z`. -/
theorem cylinderInterpDist_add_int (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (z : ℂ) (k : ℤ) :
    cylinderInterpDist α ν Z (z + (k : ℂ)) = cylinderInterpDist α ν Z z := by
  rw [cylinderInterpDist_def, cylinderInterpDist_def]; congr 1; ext r; simp only [mem_ofPred_eq]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [norm_mul_exp_add_int_of_isCylinderQuasiPeriodic F.isCylinderQuasiPeriodic z k]

/-- Modulo-`1` strip reduction invariance of `cylinderInterpDist α ν Z`. -/
theorem cylinderInterpDist_reduceStrip (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (z : ℂ) :
    cylinderInterpDist α ν Z (reduceStrip z) = cylinderInterpDist α ν Z z := by
  rw [reduceStrip_def, sub_eq_add_neg, ← Int.cast_neg]
  exact cylinderInterpDist_add_int α ν Z z (-⌊z.re⌋)

/-- Weyl translation covariance of `cylinderInterpDist`:
`cylinderInterpDist α (ν - (α / π) w.im) (reduceStripShift w Z) (reduceStrip (z + w))` equals
`cylinderInterpDist α ν Z z`. -/
theorem cylinderInterpDist_reduceStripShift (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (w z : ℂ) :
    cylinderInterpDist α (ν - (α / Real.pi) * w.im) (reduceStripShift w Z) (reduceStrip (z + w)) =
      cylinderInterpDist α ν Z z := by
  rw [cylinderInterpDist_reduceStrip, cylinderInterpDist_def, cylinderInterpDist_def,
    reduceStripShift_def]
  let U := cylinderWeylShift α ν w
  congr 1; ext r; simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨G, hGZ, hG1, rfl⟩
    refine ⟨U.symm G, fun ζ hζ ↦ ?_, by rwa [U.symm.norm_map], ?_⟩
    · have h1 := hGZ (reduceStrip (ζ + w)) (mem_image_of_mem _ hζ)
      have hqp := G.isCylinderQuasiPeriodic (reduceStrip (ζ + w)) ⌊(ζ + w).re⌋
      have hadd : reduceStrip (ζ + w) + (⌊(ζ + w).re⌋ : ℂ) = ζ + w := by simp
      rw [h1, mul_zero, hadd] at hqp
      rw [cylinderWeylShift_symm_apply, cylinderWeylRaw_apply, sub_neg_eq_add, hqp, mul_zero]
    · rw [cylinderWeylShift_symm_apply, norm_cylinderWeylRaw_mul_exp α (-w) G z, sub_neg_eq_add]
  · rintro ⟨F, hFZ, hF1, rfl⟩
    refine ⟨U F, fun u hu ↦ ?_, by rwa [U.norm_map], ?_⟩
    · obtain ⟨ζ, hζ, hu_eq⟩ := hu
      rw [← hu_eq]
      have hqp := (U F).isCylinderQuasiPeriodic (reduceStrip (ζ + w)) ⌊(ζ + w).re⌋
      have hadd : reduceStrip (ζ + w) + (⌊(ζ + w).re⌋ : ℂ) = ζ + w := by simp
      rw [hadd] at hqp
      have hFw : (U F : ℂ → ℂ) (ζ + w) = 0 := by
        rw [cylinderWeylShift_apply, cylinderWeylRaw_apply, add_sub_cancel_right, hFZ ζ hζ,
          mul_zero]
      rw [hFw] at hqp; exact (mul_eq_zero.mp hqp.symm).resolve_left (Complex.exp_ne_zero _)
    · rw [cylinderWeylShift_apply, norm_cylinderWeylRaw_mul_exp, add_sub_cancel_right]

end Papers.arxiv_2412_21094
