module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Salzmann, "Quantitative Quantum Zeno
   and Strong Damping Limits in Strong Topology", arXiv:2409.06469 (v1),
   https://arxiv.org/abs/2409.06469v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06469.Defs

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2409_06469.BinomialProduct
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Strongly Mixing Contraction Semigroups, Rescaling, and Duhamel Estimates

This module establishes the contraction, stationarity, generator-kernel, mixing-speed,
time-rescaling, power-factorization, and Duhamel variation-of-parameters estimates for bounded
perturbations of strongly mixing complex-linear contraction `C₀`-semigroups.

## Main declarations

- `Papers.arxiv_2409_06469.complexLinearOperator_pow_eq` and
  `Papers.arxiv_2409_06469.isContraction_complexLinearOperator`: semigroup power identity and
  contraction property.
- `Papers.arxiv_2409_06469.isContraction_of_isStronglyMixingTo`,
  `Papers.arxiv_2409_06469.comp_eq_of_isStronglyMixingTo`, and
  `Papers.arxiv_2409_06469.ker_complexGenerator_eq_range_of_isStronglyMixingTo`: limit projection
  and generator-kernel properties.
- `Papers.arxiv_2409_06469.norm_realOperator_sub_le_mixingSpeed`,
  `Papers.arxiv_2409_06469.mixingSpeed_nonneg`,
  `Papers.arxiv_2409_06469.mixingSpeed_le_two_mul_norm`,
  `Papers.arxiv_2409_06469.mixingSpeed_antitone`,
  `Papers.arxiv_2409_06469.tendsto_mixingSpeed_zero`,
  `Papers.arxiv_2409_06469.abs_mixingSpeed_sub_le`, and
  `Papers.arxiv_2409_06469.continuous_mixingSpeed`: basic API for `mixingSpeed`.
- `Papers.arxiv_2409_06469.dampedEvolution_eq_rescale`,
  `Papers.arxiv_2409_06469.dampedEvolution_natMul_one`, `Papers.arxiv_2409_06469.duhamelLimOp`,
  `Papers.arxiv_2409_06469.dampedEvolution_sub_eq_integral`, and
  `Papers.arxiv_2409_06469.norm_discreteDeriv_dampedEvolution_sub_duhamelLimOp_le`: rescaling and
  Duhamel variation-of-parameters error estimates.

## Source correspondence

- `Preliminaries.tex` (, `\eqref{eq:StronglyMixing}`):
  `isContraction_of_isStronglyMixingTo`, `comp_eq_of_isStronglyMixingTo`,
  `ker_complexGenerator_eq_range_of_isStronglyMixingTo`.
- `General_Bino_Formel_and_Application.tex` (`\eqref{eq:Kspeed}`, `\eqref{eq:Diff}`,
  `\eqref{eq:LSpeedDamp}`, `\eqref{eq:Expansion}`): `mixingSpeed_*`, `dampedEvolution_eq_rescale`,
  `dampedEvolution_natMul_one`, `duhamelLimOp`, `dampedEvolution_sub_eq_integral`,
  `norm_discreteDeriv_dampedEvolution_sub_duhamelLimOp_le`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter TauCeti.Semigroups Topology
open scoped NNReal

namespace Papers.arxiv_2409_06469

section MixingAndDuhamel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Power identity `S(t)^n = S(n * t)` for complex-linear strongly continuous semigroups. -/
theorem complexLinearOperator_pow_eq (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (t : ℝ≥0) :
    ∀ n : ℕ, (S.complexLinearOperator hS t) ^ n = S.complexLinearOperator hS ((n : ℝ≥0) * t)
  | 0 => by simp [StronglyContinuousSemigroup.complexLinearOperator_zero]; rfl
  | n + 1 => by
      rw [pow_succ', complexLinearOperator_pow_eq S hS t n, Nat.cast_succ, add_mul, one_mul,
        add_comm, S.complexLinearOperator_add hS]
      rfl

/-- Every time step of a complex-linear contraction semigroup is a contraction. -/
theorem isContraction_complexLinearOperator (S : ContractionSemigroup X)
    (hS : S.IsComplexLinear) (t : ℝ≥0) : IsContraction (S.complexLinearOperator hS t) := by
  rw [isContraction_iff, ← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ),
    StronglyContinuousSemigroup.complexLinearOperator_restrictScalars]
  exact S.contracting t

/-- A strongly mixing complex-linear contraction semigroup is strongly power-convergent at `t = 1`.
-/
theorem isStronglyPowerConvergentTo_of_isStronglyMixingTo {S : ContractionSemigroup X}
    (hS : S.IsComplexLinear) {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) :
    IsStronglyPowerConvergentTo (S.complexLinearOperator hS 1) P := by
  rw [isStronglyPowerConvergentTo_iff]; intro x
  refine ((isStronglyMixingTo_iff.mp hP x).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  rw [Function.comp_apply, complexLinearOperator_pow_eq, mul_one,
    StronglyContinuousSemigroup.complexLinearOperator_apply,
    StronglyContinuousSemigroup.realOperator_def]
  congr 1; ext; simp

/-- The strong-mixing limit `P` of a complex-linear contraction `C₀`-semigroup is a contraction. -/
theorem isContraction_of_isStronglyMixingTo {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) : IsContraction P :=
  isContraction_of_isStronglyPowerConvergentTo (isContraction_complexLinearOperator S hS 1)
    (isStronglyPowerConvergentTo_of_isStronglyMixingTo hS hP)

/-- Stationarity and idempotence identities `S(t) P = P`, `P S(t) = P`, and `P^2 = P` for a
strongly mixing complex-linear contraction `C₀`-semigroup. -/
theorem comp_eq_of_isStronglyMixingTo {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) (t : ℝ≥0) :
    (S.complexLinearOperator hS t).comp P = P ∧ P.comp (S.complexLinearOperator hS t) = P ∧
      P.comp P = P := by
  have hPP : P.comp P = P :=
    (comp_eq_of_isStronglyPowerConvergentTo
      (isStronglyPowerConvergentTo_of_isStronglyMixingTo hS hP)).2.2
  have hSP : (S.complexLinearOperator hS t).comp P = P := by
    ext x
    have hleft : Tendsto (fun γ : ℝ ↦ S.realOperator (t : ℝ) (S.realOperator γ x)) atTop
        (𝓝 (S.realOperator (t : ℝ) (P x))) :=
      (S.realOperator (t : ℝ)).continuous.tendsto (P x) |>.comp (isStronglyMixingTo_iff.mp hP x)
    have hshift : Tendsto (fun γ : ℝ ↦ S.realOperator ((t : ℝ) + γ) x) atTop (𝓝 (P x)) :=
      (isStronglyMixingTo_iff.mp hP x).comp (tendsto_atTop_add_const_left atTop (t : ℝ) tendsto_id)
    have heq : (fun γ : ℝ ↦ S.realOperator (t : ℝ) (S.realOperator γ x)) =ᶠ[atTop]
        (fun γ : ℝ ↦ S.realOperator ((t : ℝ) + γ) x) :=
      eventually_atTop.mpr ⟨0, fun γ hγ ↦ (S.realOperator_add_apply (t : ℝ) γ t.2 hγ x).symm⟩
    simpa [StronglyContinuousSemigroup.complexLinearOperator_apply,
      StronglyContinuousSemigroup.realOperator_coe] using
      tendsto_nhds_unique hleft (hshift.congr' heq.symm)
  have hPS : P.comp (S.complexLinearOperator hS t) = P := by
    ext x
    have hright : Tendsto (fun γ : ℝ ↦ S.realOperator γ (S.realOperator (t : ℝ) x)) atTop
        (𝓝 (P (S.complexLinearOperator hS t x))) := by
      simpa [StronglyContinuousSemigroup.complexLinearOperator_apply,
        StronglyContinuousSemigroup.realOperator_coe] using
        isStronglyMixingTo_iff.mp hP (S.realOperator (t : ℝ) x)
    have hshift : Tendsto (fun γ : ℝ ↦ S.realOperator (γ + (t : ℝ)) x) atTop (𝓝 (P x)) :=
      (isStronglyMixingTo_iff.mp hP x).comp
        (tendsto_atTop_add_const_right atTop (t : ℝ) tendsto_id)
    have heq : (fun γ : ℝ ↦ S.realOperator γ (S.realOperator (t : ℝ) x)) =ᶠ[atTop]
        (fun γ : ℝ ↦ S.realOperator (γ + (t : ℝ)) x) :=
      eventually_atTop.mpr ⟨0, fun γ hγ ↦ (S.realOperator_add_apply γ (t : ℝ) hγ t.2 x).symm⟩
    exact tendsto_nhds_unique hright (hshift.congr' heq.symm)
  exact ⟨hSP, hPS, hPP⟩

/-- Stationarity `S(t) (P x) = P x` in `realOperator` form. -/
theorem realOperator_apply_proj_eq {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) (t : ℝ) (x : X) :
    S.realOperator t (P x) = P x := by
  have hSP := (comp_eq_of_isStronglyMixingTo hS hP t.toNNReal).1
  simpa [StronglyContinuousSemigroup.complexLinearOperator_apply,
    StronglyContinuousSemigroup.realOperator_def] using DFunLike.congr_fun hSP x

/-- Stationarity `P (S(t) x) = P x` in `realOperator` form. -/
theorem proj_apply_realOperator_eq {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) (t : ℝ) (x : X) :
    P (S.realOperator t x) = P x := by
  have hPS := (comp_eq_of_isStronglyMixingTo hS hP t.toNNReal).2.1
  simpa [StronglyContinuousSemigroup.complexLinearOperator_apply,
    StronglyContinuousSemigroup.realOperator_def] using DFunLike.congr_fun hPS x

/-- Upper boundedness of the supremum set defining `mixingSpeed S P γ x`. -/
theorem bddAbove_mixingSpeed_range {S : ContractionSemigroup X} {P : X →L[ℂ] X}
    (γ : ℝ) (x : X) :
    BddAbove (Set.range fun γ' : {τ : ℝ // γ ≤ τ} ↦ ‖S.realOperator γ'.1 x - P x‖) := by
  refine ⟨(1 + ‖P‖) * ‖x‖, ?_⟩; rintro _ ⟨γ', rfl⟩
  calc ‖S.realOperator γ'.1 x - P x‖ ≤ ‖S.realOperator γ'.1 x‖ + ‖P x‖ := norm_sub_le _ _
    _ ≤ ‖S.realOperator γ'.1‖ * ‖x‖ + ‖P‖ * ‖x‖ :=
        add_le_add ((S.realOperator γ'.1).le_opNorm x) (P.le_opNorm x)
    _ ≤ 1 * ‖x‖ + ‖P‖ * ‖x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (S.contracting_real γ'.1) (norm_nonneg x)) le_rfl
    _ = (1 + ‖P‖) * ‖x‖ := by ring

/-- Pointwise bound `‖S(γ) x - P x‖ ≤ mixingSpeed S P γ x`. -/
theorem norm_realOperator_sub_le_mixingSpeed (S : ContractionSemigroup X) (P : X →L[ℂ] X)
    (γ : ℝ) (x : X) : ‖S.realOperator γ x - P x‖ ≤ mixingSpeed S P γ x := by
  rw [mixingSpeed_def]; exact le_csSup (bddAbove_mixingSpeed_range γ x) ⟨⟨γ, le_rfl⟩, rfl⟩

/-- Nonnegativity of `mixingSpeed S P γ x`. -/
theorem mixingSpeed_nonneg (S : ContractionSemigroup X) (P : X →L[ℂ] X) (γ : ℝ) (x : X) :
    0 ≤ mixingSpeed S P γ x :=
  le_trans (norm_nonneg _) (norm_realOperator_sub_le_mixingSpeed S P γ x)

/-- Upper bound `mixingSpeed S P γ x ≤ 2 * ‖x‖` when `S` is strongly mixing towards `P`. -/
theorem mixingSpeed_le_two_mul_norm {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) (γ : ℝ) (x : X) :
    mixingSpeed S P γ x ≤ 2 * ‖x‖ := by
  have hP_contr : ‖P‖ ≤ 1 := isContraction_iff.mp (isContraction_of_isStronglyMixingTo hS hP)
  rw [mixingSpeed_def]; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨γ', rfl⟩
  calc ‖S.realOperator γ'.1 x - P x‖
      ≤ ‖S.realOperator γ'.1‖ * ‖x‖ + ‖P‖ * ‖x‖ :=
        le_trans (norm_sub_le _ _) (add_le_add ((S.realOperator γ'.1).le_opNorm x) (P.le_opNorm x))
    _ ≤ 1 * ‖x‖ + 1 * ‖x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (S.contracting_real γ'.1) (norm_nonneg x))
          (mul_le_mul_of_nonneg_right hP_contr (norm_nonneg x))
    _ = 2 * ‖x‖ := by ring

/-- Monotone decrease of `γ ↦ mixingSpeed S P γ x`. -/
theorem mixingSpeed_antitone (S : ContractionSemigroup X) (P : X →L[ℂ] X) (x : X) :
    Antitone (fun γ : ℝ ↦ mixingSpeed S P γ x) := by
  intro γ₁ γ₂ hle; dsimp only; rw [mixingSpeed_def, mixingSpeed_def]
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨τ, hτ⟩, rfl⟩
  exact le_csSup (bddAbove_mixingSpeed_range γ₁ x) ⟨⟨τ, le_trans hle hτ⟩, rfl⟩

/-- Convergence `lim_{γ → ∞} mixingSpeed S P γ x = 0` for strongly mixing `S`. -/
theorem tendsto_mixingSpeed_zero {S : ContractionSemigroup X} {P : X →L[ℂ] X}
    (hP : IsStronglyMixingTo S P) (x : X) :
    Tendsto (fun γ : ℝ ↦ mixingSpeed S P γ x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨Γ, hΓ⟩ := Metric.tendsto_atTop.mp (isStronglyMixingTo_iff.mp hP x) (ε / 2) (half_pos hε)
  refine ⟨Γ, fun γ hγ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mixingSpeed_nonneg S P γ x)]
  have hle : mixingSpeed S P γ x ≤ ε / 2 := by
    rw [mixingSpeed_def]; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨τ, hτ⟩, rfl⟩
    exact le_of_lt (by simpa [dist_eq_norm] using hΓ τ (le_trans hγ hτ))
  linarith

/-- `2`-Lipschitz continuity `|mixingSpeed S P γ x - mixingSpeed S P γ y| ≤ 2 * ‖x - y‖`. -/
theorem abs_mixingSpeed_sub_le {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) (γ : ℝ) (x y : X) :
    |mixingSpeed S P γ x - mixingSpeed S P γ y| ≤ 2 * ‖x - y‖ := by
  have hP_contr : ‖P‖ ≤ 1 := isContraction_iff.mp (isContraction_of_isStronglyMixingTo hS hP)
  have hhalf : ∀ u v : X, mixingSpeed S P γ u - mixingSpeed S P γ v ≤ 2 * ‖u - v‖ := by
    intro u v; rw [sub_le_iff_le_add, mixingSpeed_def]
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨γ', rfl⟩
    have h1 : ‖S.realOperator γ'.1 u - P u‖ ≤
        ‖S.realOperator γ'.1 v - P v‖ + ‖S.realOperator γ'.1 (u - v) - P (u - v)‖ := by
      have heq : S.realOperator γ'.1 u - P u =
          (S.realOperator γ'.1 v - P v) + (S.realOperator γ'.1 (u - v) - P (u - v)) := by
        rw [map_sub, map_sub]; abel
      rw [heq]; exact norm_add_le _ _
    have h2 : ‖S.realOperator γ'.1 (u - v) - P (u - v)‖ ≤ 2 * ‖u - v‖ := by
      calc ‖S.realOperator γ'.1 (u - v) - P (u - v)‖
          ≤ 1 * ‖u - v‖ + 1 * ‖u - v‖ :=
            le_trans (norm_sub_le _ _) (add_le_add
              (le_trans ((S.realOperator γ'.1).le_opNorm _)
                (mul_le_mul_of_nonneg_right (S.contracting_real γ'.1) (norm_nonneg _)))
              (le_trans (P.le_opNorm _)
                (mul_le_mul_of_nonneg_right hP_contr (norm_nonneg _))))
        _ = 2 * ‖u - v‖ := by ring
    have h3 : ‖S.realOperator γ'.1 v - P v‖ ≤ mixingSpeed S P γ v := by
      rw [mixingSpeed_def]; exact le_csSup (bddAbove_mixingSpeed_range γ v) ⟨γ', rfl⟩
    linarith
  rw [abs_sub_le_iff]; exact ⟨hhalf x y, by rw [norm_sub_rev]; exact hhalf y x⟩

/-- Continuity of `x ↦ mixingSpeed S P γ x`. -/
theorem continuous_mixingSpeed {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) (γ : ℝ) :
    Continuous (fun x : X ↦ mixingSpeed S P γ x) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_mixingSpeed_sub_le hS hP γ x y).continuous

section Complete

variable [CompleteSpace X]

/-- The kernel of the complex generator `K` of a strongly mixing complex-linear contraction
`C₀`-semigroup on a complex Banach space equals the range of its limit projection `P`. -/
theorem ker_complexGenerator_eq_range_of_isStronglyMixingTo {S : ContractionSemigroup X}
    (hS : S.IsComplexLinear) {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) :
    (S.complexGenerator hS).ker = LinearMap.range (P : X →ₗ[ℂ] X) := by
  ext x; constructor
  · intro hx
    rcases (Submodule.mem_map.mp hx) with ⟨⟨z, hz_dom⟩, hz_ker, rfl⟩
    have hz_zero : S.complexGenerator hS ⟨z, hz_dom⟩ = 0 := LinearMap.mem_ker.mp hz_ker
    have hz_rdom : z ∈ S.generator.domain := by
      rw [S.generator_domain, ← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
      exact hz_dom
    have hz_rzero : S.generator ⟨z, hz_rdom⟩ = 0 := by
      simpa [S.complexGenerator_apply hS ⟨z, hz_dom⟩] using hz_zero
    have hsol : IsClassicalSolution S.generator z (fun _ : ℝ ↦ z) := by
      rw [isClassicalSolution_iff]
      refine ⟨rfl, fun _ ↦ 0, continuousOn_const, fun t _ ↦ ⟨hz_rdom, ?_, hz_rzero.symm⟩⟩
      exact hasDerivWithinAt_const t (Set.Ici 0) z
    have hconst : (fun γ : ℝ ↦ S.realOperator γ z) =ᶠ[atTop] (fun _ : ℝ ↦ z) :=
      eventually_atTop.mpr ⟨0, fun γ hγ ↦ (hsol.eq_realOperator hγ).symm⟩
    exact ⟨z, tendsto_nhds_unique (isStronglyMixingTo_iff.mp hP z)
      (tendsto_const_nhds.congr' hconst.symm)⟩
  · rintro ⟨y, rfl⟩
    have hquot : (fun t : ℝ ↦ (1 / t) • (S.realOperator t (P y) - P y)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun _ : ℝ ↦ (0 : X)) := by
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [realOperator_apply_proj_eq hS hP t y, sub_self, smul_zero]
    have htend : Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t (P y) - P y))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' hquot.symm
    have hdom : P y ∈ S.domain := (S.mem_domain_iff_tendsto (P y)).mpr ⟨0, htend⟩
    have hcdom : P y ∈ (S.complexGenerator hS).domain := by
      rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]; exact hdom
    refine Submodule.mem_map.mpr ⟨⟨P y, hcdom⟩, ?_, rfl⟩
    rw [LinearMap.mem_ker]
    change S.complexGenerator hS ⟨P y, hcdom⟩ = 0
    rw [S.complexGenerator_apply hS ⟨P y, hcdom⟩]
    exact S.generator_eq_of_tendsto hdom htend

private theorem continuous_realOperator_uncurry_of_norm_le {T : StronglyContinuousSemigroup X}
    {a b M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t ∈ Set.Icc a b, ‖T.realOperator t‖ ≤ M) :
    ContinuousOn (fun p : ℝ × X ↦ T.realOperator p.1 p.2) (Set.Icc a b ×ˢ Set.univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, ht⟩ := Metric.continuousAt_iff.mp
    ((T.continuous_realOperator_apply x₀).continuousAt (x := t₀)) (ε / 2) (half_pos hε)
  let δ₂ : ℝ := (ε / 2) / (M + 1)
  have hδ₂ : 0 < δ₂ := by positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨t, x⟩ ⟨ht_mem, _⟩ hdist
  rw [Prod.dist_eq] at hdist
  have ht_lt : dist t t₀ < δ₁ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hx_lt : dist x x₀ < δ₂ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  have h1 : ‖T.realOperator t x₀ - T.realOperator t₀ x₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using ht ht_lt
  rw [dist_eq_norm] at hx_lt ⊢
  have h2 : ‖T.realOperator t (x - x₀)‖ < ε / 2 := by
    calc ‖T.realOperator t (x - x₀)‖
        ≤ M * ‖x - x₀‖ := le_trans ((T.realOperator t).le_opNorm _)
            (mul_le_mul_of_nonneg_right (hbound t ht_mem) (norm_nonneg _))
      _ ≤ (M + 1) * ‖x - x₀‖ := by nlinarith [norm_nonneg (x - x₀)]
      _ < (M + 1) * δ₂ := by gcongr
      _ = ε / 2 := by dsimp [δ₂]; field_simp
  calc ‖T.realOperator t x - T.realOperator t₀ x₀‖
      = ‖T.realOperator t (x - x₀) + (T.realOperator t x₀ - T.realOperator t₀ x₀)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖T.realOperator t (x - x₀)‖ + ‖T.realOperator t x₀ - T.realOperator t₀ x₀‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

/-- Joint continuity `(t, x) ↦ S.realOperator t x` for a contraction semigroup. -/
theorem continuous_contraction_realOperator_uncurry (S : ContractionSemigroup X) :
    Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
  have hcont := continuous_realOperator_uncurry_of_norm_le (T := S.toStronglyContinuousSemigroup)
    (a := t₀ - 1) (b := t₀ + 1) (M := 1) zero_le_one (fun t _ ↦ S.contracting_real t)
  refine (hcont (t₀, x₀) ⟨⟨by linarith, by linarith⟩, trivial⟩).continuousAt ?_
  exact prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) Filter.univ_mem

omit [CompleteSpace X] in
private theorem linearPMap_congr_apply {G₁ G₂ : X →ₗ.[ℝ] X} (h : G₁ = G₂) (x : X)
    (h₁ : x ∈ G₁.domain) (h₂ : x ∈ G₂.domain) : G₁ ⟨x, h₁⟩ = G₂ ⟨x, h₂⟩ := by
  subst h; rfl

omit [CompleteSpace X] in
private theorem smul_contractionRescale_generator (S : ContractionSemigroup X) {c : ℝ≥0}
    (hc : 0 < c) (γ : ℝ≥0) :
    (c : ℝ) • (S.rescale γ).toStronglyContinuousSemigroup.generator =
      (S.rescale (c * γ)).toStronglyContinuousSemigroup.generator := by
  rw [S.rescale_toStronglyContinuousSemigroup, S.rescale_toStronglyContinuousSemigroup]
  by_cases hγ : γ = 0
  · subst hγ; rw [mul_zero, StronglyContinuousSemigroup.rescale_zero_generator]
    apply LinearPMap.ext <;> simp
  · have hγ_pos : 0 < γ := pos_iff_ne_zero.mpr hγ
    rw [S.toStronglyContinuousSemigroup.rescale_generator_of_pos hγ_pos,
      S.toStronglyContinuousSemigroup.rescale_generator_of_pos (mul_pos hc hγ_pos),
      NNReal.coe_mul, smul_smul]

private theorem dampedSemigroup_rescale (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) {c : ℝ≥0} (hc : 0 < c) (γ : ℝ≥0) :
    (dampedSemigroup S hS L γ).rescale c = dampedSemigroup S hS ((c : ℝ) • L) (c * γ) := by
  apply StronglyContinuousSemigroup.eq_of_generator_eq
  rw [(dampedSemigroup S hS L γ).rescale_generator_of_pos hc, dampedSemigroup_def,
    dampedSemigroup_def, perturbedSemigroup_generator_eq_vadd, perturbedSemigroup_generator_eq_vadd]
  have hgen_eq := smul_contractionRescale_generator S hc γ
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · change ((c : ℝ) • (S.rescale γ).toStronglyContinuousSemigroup.generator).domain =
      ((S.rescale (c * γ)).toStronglyContinuousSemigroup.generator).domain
    rw [hgen_eq]
  · simp only [LinearPMap.smul_apply, LinearPMap.vadd_apply, smul_add]
    congr 1
    exact linearPMap_congr_apply hgen_eq x _ _

/-- Time-rescaling identity `exp(t (γ K + L)) = exp(1 ((t * γ) K + t • L))` for `0 < t` and
`0 ≤ γ`. -/
theorem dampedEvolution_eq_rescale (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) {γ t : ℝ} (ht : 0 < t) (_hγ : 0 ≤ γ) :
    dampedEvolution S hS L γ t = dampedEvolution S hS (t • L) (t * γ) 1 := by
  have htc : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hsem := dampedSemigroup_rescale S hS L htc γ.toNNReal
  have hmul : t.toNNReal * γ.toNNReal = (t * γ).toNNReal := (Real.toNNReal_mul ht.le).symm
  have hsmul : (t.toNNReal : ℝ) • L = t • L := by rw [Real.coe_toNNReal t ht.le]
  ext x
  rw [dampedEvolution_apply_eq_realOperator, dampedEvolution_apply_eq_realOperator, ← hmul, ← hsmul,
    ← hsem, StronglyContinuousSemigroup.rescale_realOperator, Real.coe_toNNReal t ht.le, mul_one]

/-- Power factorization `exp((n * r) K + A) = (exp(r K + n⁻¹ • A))^n` at unit time for `1 ≤ n`
and `0 ≤ r`. -/
theorem dampedEvolution_natMul_one (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (A : X →L[ℂ] X) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (_hr : 0 ≤ r) :
    dampedEvolution S hS A ((n : ℝ) * r) 1 =
      (dampedEvolution S hS ((n : ℝ)⁻¹ • A) r 1) ^ n := by
  have hnc : 0 < (n : ℝ≥0) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsem := dampedSemigroup_rescale S hS ((n : ℝ)⁻¹ • A) hnc r.toNNReal
  have hsmul : ((n : ℝ≥0) : ℝ) • ((n : ℝ)⁻¹ • A) = A := by
    rw [NNReal.coe_natCast, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  have hmul : (n : ℝ≥0) * r.toNNReal = ((n : ℝ) * r).toNNReal := by
    rw [Real.toNNReal_mul (Nat.cast_nonneg n), Real.toNNReal_natCast]
  rw [hsmul, hmul] at hsem
  ext x
  have hpow := complexLinearOperator_pow_eq (dampedSemigroup S hS ((n : ℝ)⁻¹ • A) r.toNNReal)
    (dampedSemigroup_isComplexLinear S hS ((n : ℝ)⁻¹ • A) r.toNNReal) 1 n
  have hdamp_eq : dampedEvolution S hS ((n : ℝ)⁻¹ • A) r 1 =
      (dampedSemigroup S hS ((n : ℝ)⁻¹ • A) r.toNNReal).complexLinearOperator
        (dampedSemigroup_isComplexLinear S hS ((n : ℝ)⁻¹ • A) r.toNNReal) 1 := by
    rw [dampedEvolution_def, Real.toNNReal_one]
  rw [hdamp_eq, hpow, mul_one, StronglyContinuousSemigroup.complexLinearOperator_apply,
    dampedEvolution_apply_eq_realOperator, ← hsem,
    StronglyContinuousSemigroup.rescale_realOperator, NNReal.coe_natCast, mul_one,
    StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_natCast]

private theorem continuous_duhamelIntegrand (S : ContractionSemigroup X) (A : X →L[ℂ] X) (x : X) :
    Continuous (fun p : ℝ × ℝ ↦
      S.realOperator (p.2 * p.1) (A (S.realOperator ((1 - p.2) * p.1) x))) := by
  have hS_cont := continuous_contraction_realOperator_uncurry S
  have hinner : Continuous (fun p : ℝ × ℝ ↦ A (S.realOperator ((1 - p.2) * p.1) x)) :=
    A.continuous.comp (hS_cont.comp (((continuous_const.sub continuous_snd).mul
      continuous_fst).prodMk continuous_const))
  exact hS_cont.comp ((continuous_snd.mul continuous_fst).prodMk hinner)

private theorem intervalIntegrable_duhamelIntegrand (S : ContractionSemigroup X) (A : X →L[ℂ] X)
    (r : ℝ) (x : X) :
    IntervalIntegrable (fun s : ℝ ↦
      S.realOperator (s * r) (A (S.realOperator ((1 - s) * r) x))) MeasureTheory.volume 0 1 :=
  ((continuous_duhamelIntegrand S A x).comp
    (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1

/-- Limiting Duhamel operator `L_r x = ∫ s in 0..1, S(s r) A S((1 - s) r) x` on a complex Banach
space `X`. -/
def duhamelLimOp (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (A : X →L[ℂ] X) (r : ℝ) : X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ∫ s in (0 : ℝ)..1, S.realOperator (s * r) (A (S.realOperator ((1 - s) * r) x))
      map_add' := fun x y ↦ by
        have hcongr : (fun s : ℝ ↦
            S.realOperator (s * r) (A (S.realOperator ((1 - s) * r) (x + y)))) =
            (fun s : ℝ ↦ S.realOperator (s * r) (A (S.realOperator ((1 - s) * r) x)) +
              S.realOperator (s * r) (A (S.realOperator ((1 - s) * r) y))) := by
          ext s; simp only [map_add]
        rw [hcongr, intervalIntegral.integral_add (intervalIntegrable_duhamelIntegrand S A r x)
          (intervalIntegrable_duhamelIntegrand S A r y)]
      map_smul' := fun c x ↦ by
        have hcongr : (fun s : ℝ ↦
            S.realOperator (s * r) (A (S.realOperator ((1 - s) * r) (c • x)))) =
            (fun s : ℝ ↦ c • S.realOperator (s * r) (A (S.realOperator ((1 - s) * r) x))) := by
          ext s; rw [hS.realOperator_map_smul, A.map_smul, hS.realOperator_map_smul]
        simp only [RingHom.id_apply, hcongr, intervalIntegral.integral_smul] }
    ‖A‖ fun x ↦ by
      have hnorm : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          ‖S.realOperator (s * r) (A (S.realOperator ((1 - s) * r) x))‖ ≤ ‖A‖ * ‖x‖ := by
        intro s _
        calc ‖S.realOperator (s * r) (A (S.realOperator ((1 - s) * r) x))‖
            ≤ 1 * ‖A (S.realOperator ((1 - s) * r) x)‖ :=
              le_trans ((S.realOperator _).le_opNorm _)
                (mul_le_mul_of_nonneg_right (S.contracting_real _) (norm_nonneg _))
          _ ≤ ‖A‖ * (1 * ‖x‖) := by
              rw [one_mul]
              exact le_trans (A.le_opNorm _) (mul_le_mul_of_nonneg_left
                (le_trans ((S.realOperator _).le_opNorm _)
                  (mul_le_mul_of_nonneg_right (S.contracting_real _) (norm_nonneg x)))
                (norm_nonneg A))
          _ = ‖A‖ * ‖x‖ := by ring
      exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
        hnorm s (by rwa [Set.uIoc_of_le zero_le_one] at hs)).trans_eq (by norm_num)

theorem duhamelLimOp_def (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (A : X →L[ℂ] X) (r : ℝ) :
    (duhamelLimOp S hS A r : X → X) = fun x ↦
      ∫ s in (0 : ℝ)..1, S.realOperator (s * r) (A (S.realOperator ((1 - s) * r) x)) := by rfl

@[simp]
theorem duhamelLimOp_apply (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (A : X →L[ℂ] X) (r : ℝ) (x : X) :
    duhamelLimOp S hS A r x =
      ∫ s in (0 : ℝ)..1, S.realOperator (s * r) (A (S.realOperator ((1 - s) * r) x)) := by rfl

/-- Operator-norm bound `‖duhamelLimOp S hS A r‖ ≤ ‖A‖`. -/
theorem norm_duhamelLimOp_le (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (A : X →L[ℂ] X) (r : ℝ) : ‖duhamelLimOp S hS A r‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

/-- Strong continuity of `r ↦ duhamelLimOp S hS A r` on `[0, 2]`. -/
theorem continuousOn_duhamelLimOp (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (A : X →L[ℂ] X) (x : X) :
    ContinuousOn (fun r : ℝ ↦ duhamelLimOp S hS A r x) (Set.Icc 0 2) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun r s ↦ S.realOperator (s * r) (A (S.realOperator ((1 - s) * r) x)))
    (continuous_duhamelIntegrand S A x) 0 1).continuousOn

/-- Compression identity `P ∘ duhamelLimOp S hS A r ∘ P = P ∘ A ∘ P` for strongly mixing `S`. -/
theorem comp_duhamelLimOp_comp_eq {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) (A : X →L[ℂ] X) (r : ℝ) :
    P.comp ((duhamelLimOp S hS A r).comp P) = P.comp (A.comp P) := by
  ext x; simp only [ContinuousLinearMap.comp_apply, duhamelLimOp_apply]
  rw [← P.intervalIntegral_comp_comm (intervalIntegrable_duhamelIntegrand S A r (P x))]
  have hconst : ∀ s : ℝ, P (S.realOperator (s * r) (A (S.realOperator ((1 - s) * r) (P x)))) =
      P (A (P x)) := fun s ↦ by
    rw [realOperator_apply_proj_eq hS hP ((1 - s) * r) x, proj_apply_realOperator_eq hS hP (s * r)]
  simp [hconst]

/-- Duhamel integral identity
`n • (exp(r K + n⁻¹ • A) - S(r)) x = ∫ s in 0..1, exp(s (r K + n⁻¹ • A)) (A (S((1 - s) r) x))`
for `0 ≤ r` and `1 ≤ n`. -/
theorem dampedEvolution_sub_eq_integral (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (A : X →L[ℂ] X) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) (x : X) :
    (n : ℝ) • (dampedEvolution S hS ((n : ℝ)⁻¹ • A) r 1 x -
        S.complexLinearOperator hS r.toNNReal x) =
      ∫ s in (0 : ℝ)..1, (dampedSemigroup S hS ((n : ℝ)⁻¹ • A) r.toNNReal).realOperator s
        (A (S.realOperator ((1 - s) * r) x)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S₀ : StronglyContinuousSemigroup X := (S.rescale r.toNNReal).toStronglyContinuousSemigroup
  let T : StronglyContinuousSemigroup X := dampedSemigroup S hS ((n : ℝ)⁻¹ • A) r.toNNReal
  let B : X →L[ℝ] X := (((n : ℝ)⁻¹ • A).restrictScalars ℝ : X →L[ℝ] X)
  have hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S₀.generator := by
    dsimp [T, S₀, B]; rw [dampedSemigroup_def]; exact perturbedSemigroup_generator_eq_vadd _ _ _
  have hvadd := StronglyContinuousSemigroup.realOperator_eq_add_integral_vadd hgen x
    (zero_le_one : (0 : ℝ) ≤ 1)
  have hdiff : T.realOperator 1 x - S₀.realOperator 1 x =
      ∫ u in (0 : ℝ)..1, T.realOperator (1 - u) (B (S₀.realOperator u x)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]; exact sub_eq_of_eq_add' hvadd
  have hflip : (∫ u in (0 : ℝ)..1, T.realOperator (1 - u) (B (S₀.realOperator u x))) =
      ∫ s in (0 : ℝ)..1, T.realOperator s (B (S₀.realOperator (1 - s) x)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ T.realOperator s (B (S₀.realOperator (1 - s) x))) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hcomp; exact hcomp
  have hS₀_one : S₀.realOperator 1 x = S.complexLinearOperator hS r.toNNReal x := by
    dsimp [S₀]
    rw [S.rescale_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.rescale_realOperator, mul_one,
      StronglyContinuousSemigroup.complexLinearOperator_apply, ← S.realOperator_coe]
  have hT_one : T.realOperator 1 x = dampedEvolution S hS ((n : ℝ)⁻¹ • A) r 1 x :=
    (dampedEvolution_apply_eq_realOperator S hS ((n : ℝ)⁻¹ • A) r 1 x).symm
  rw [← hT_one, ← hS₀_one, hdiff, hflip, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hS₀_s : S₀.realOperator (1 - s) x = S.realOperator ((1 - s) * r) x := by
    dsimp [S₀]
    rw [S.rescale_toStronglyContinuousSemigroup, StronglyContinuousSemigroup.rescale_realOperator,
      Real.coe_toNNReal r hr, mul_comm]
  have hB_apply : B (S₀.realOperator (1 - s) x) =
      (n : ℝ)⁻¹ • A (S.realOperator ((1 - s) * r) x) := by
    rw [hS₀_s]; rfl
  rw [hB_apply, map_smul, smul_smul, mul_inv_cancel₀ hn0, one_smul]

/-- Quantitative Duhamel speed bound
`‖n • (exp(r K + n⁻¹ • A) - S(r)) - duhamelLimOp S hS A r‖ ≤ (1 / n) * exp(‖A‖ / n) * ‖A‖^2`
for all `0 ≤ r` and `1 ≤ n`. -/
theorem norm_discreteDeriv_dampedEvolution_sub_duhamelLimOp_le (S : ContractionSemigroup X)
    (hS : S.IsComplexLinear) (A : X →L[ℂ] X) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    ‖(n : ℝ) • (dampedEvolution S hS ((n : ℝ)⁻¹ • A) r 1 -
        S.complexLinearOperator hS r.toNNReal) - duhamelLimOp S hS A r‖ ≤
      (1 / (n : ℝ)) * Real.exp (‖A‖ / (n : ℝ)) * ‖A‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let S₀ : StronglyContinuousSemigroup X := (S.rescale r.toNNReal).toStronglyContinuousSemigroup
  let T : StronglyContinuousSemigroup X := dampedSemigroup S hS ((n : ℝ)⁻¹ • A) r.toNNReal
  let B : X →L[ℝ] X := (((n : ℝ)⁻¹ • A).restrictScalars ℝ : X →L[ℝ] X)
  let g : ℝ → X := fun s ↦ A (S.realOperator ((1 - s) * r) x)
  have hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S₀.generator := by
    dsimp [T, S₀, B]; rw [dampedSemigroup_def]; exact perturbedSemigroup_generator_eq_vadd _ _ _
  have hbS₀ : S₀.HasGrowthBound 0 1 := (S.rescale r.toNNReal).hasGrowthBound
  have hbT : T.HasGrowthBound ‖(n : ℝ)⁻¹ • A‖ 1 := by
    dsimp [T]; rw [dampedSemigroup_def]
    exact perturbedSemigroup_hasGrowthBound _ _ _
  have hAn_norm : ‖(n : ℝ)⁻¹ • A‖ = ‖A‖ / (n : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), div_eq_inv_mul]
  have hB_norm : ‖B‖ = (1 / (n : ℝ)) * ‖A‖ := by
    change ‖((n : ℝ)⁻¹ • A).restrictScalars ℝ‖ = _
    rw [ContinuousLinearMap.norm_restrictScalars, hAn_norm, div_eq_inv_mul, one_div]
  have hg_cont : Continuous g := A.continuous.comp
    ((continuous_contraction_realOperator_uncurry S).comp
      (((continuous_const.sub continuous_id).mul continuous_const).prodMk continuous_const))
  have hT_cont : ContinuousOn (fun s : ℝ ↦ T.realOperator s (g s)) (Set.Icc 0 1) := by
    have hT_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖T.realOperator s‖ ≤ Real.exp (‖A‖ / (n : ℝ)) := by
      intro s hs
      calc ‖T.realOperator s‖
          ≤ 1 * Real.exp (‖(n : ℝ)⁻¹ • A‖ * s) := hbT.bound s hs.1
        _ ≤ Real.exp (‖A‖ / (n : ℝ)) := by
            rw [one_mul, hAn_norm]; apply Real.exp_le_exp.mpr
            exact mul_le_of_le_one_right (div_nonneg (norm_nonneg A) hn_pos.le) hs.2
    exact (continuous_realOperator_uncurry_of_norm_le (Real.exp_nonneg _) hT_norm).comp
      (continuousOn_id.prodMk hg_cont.continuousOn) fun s hs ↦ ⟨hs, trivial⟩
  have hT_int : IntervalIntegrable (fun s ↦ T.realOperator s (g s)) MeasureTheory.volume 0 1 :=
    (hT_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hS_int : IntervalIntegrable (fun s ↦ S.realOperator (s * r) (g s))
      MeasureTheory.volume 0 1 := intervalIntegrable_duhamelIntegrand S A r x
  have hdiff_x : ((n : ℝ) • (dampedEvolution S hS ((n : ℝ)⁻¹ • A) r 1 -
        S.complexLinearOperator hS r.toNNReal) - duhamelLimOp S hS A r) x =
      ∫ s in (0 : ℝ)..1, (T.realOperator s (g s) - S.realOperator (s * r) (g s)) := by
    simp only [_root_.sub_apply, _root_.smul_apply,
      dampedEvolution_sub_eq_integral S hS A hn hr x, duhamelLimOp_apply]
    exact (intervalIntegral.integral_sub hT_int hS_int).symm
  rw [hdiff_x]
  have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖T.realOperator s (g s) - S.realOperator (s * r) (g s)‖ ≤
        (1 / (n : ℝ)) * Real.exp (‖A‖ / (n : ℝ)) * ‖A‖ ^ 2 * ‖x‖ := by
    intro s hs
    have hS₀_s : S.realOperator (s * r) (g s) = S₀.realOperator s (g s) := by
      dsimp [S₀]
      rw [S.rescale_toStronglyContinuousSemigroup, StronglyContinuousSemigroup.rescale_realOperator,
        Real.coe_toNNReal r hr, mul_comm]
    have hdiff_op := StronglyContinuousSemigroup.norm_realOperator_sub_le_of_generator_eq_vadd
      hgen hbS₀ hbT hs.1.le
    have hmax_le : max 0 ‖(n : ℝ)⁻¹ • A‖ * s ≤ ‖A‖ / (n : ℝ) := by
      rw [max_eq_right (norm_nonneg _), hAn_norm]
      exact mul_le_of_le_one_right (div_nonneg (norm_nonneg A) hn_pos.le) hs.2
    have hop_le : ‖T.realOperator s - S₀.realOperator s‖ ≤
        (1 / (n : ℝ)) * ‖A‖ * Real.exp (‖A‖ / (n : ℝ)) := by
      calc ‖T.realOperator s - S₀.realOperator s‖
          ≤ 1 * 1 * ‖B‖ * s * Real.exp (max 0 ‖(n : ℝ)⁻¹ • A‖ * s) := hdiff_op
        _ ≤ ((1 / (n : ℝ)) * ‖A‖) * 1 * Real.exp (‖A‖ / (n : ℝ)) := by
            rw [one_mul, one_mul, hB_norm]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hs.2 (by positivity))
              (Real.exp_le_exp.mpr hmax_le) (Real.exp_nonneg _) (by positivity)
        _ = (1 / (n : ℝ)) * ‖A‖ * Real.exp (‖A‖ / (n : ℝ)) := by ring
    have hg_le : ‖g s‖ ≤ ‖A‖ * ‖x‖ := by
      dsimp [g]
      exact le_trans (A.le_opNorm _) (mul_le_mul_of_nonneg_left
        (le_trans ((S.realOperator _).le_opNorm x)
          (le_trans (mul_le_mul_of_nonneg_right (S.contracting_real _) (norm_nonneg x))
            (le_of_eq (one_mul ‖x‖)))) (norm_nonneg A))
    rw [hS₀_s, ← _root_.sub_apply]
    calc ‖(T.realOperator s - S₀.realOperator s) (g s)‖
        ≤ ‖T.realOperator s - S₀.realOperator s‖ * ‖g s‖ :=
          (T.realOperator s - S₀.realOperator s).le_opNorm _
      _ ≤ ((1 / (n : ℝ)) * ‖A‖ * Real.exp (‖A‖ / (n : ℝ))) * (‖A‖ * ‖x‖) :=
          mul_le_mul hop_le hg_le (norm_nonneg _) (by positivity)
      _ = (1 / (n : ℝ)) * Real.exp (‖A‖ / (n : ℝ)) * ‖A‖ ^ 2 * ‖x‖ := by ring
  exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
    hpt s (by rwa [Set.uIoc_of_le zero_le_one] at hs)).trans_eq (by norm_num)

end Complete

end MixingAndDuhamel

end Papers.arxiv_2409_06469
