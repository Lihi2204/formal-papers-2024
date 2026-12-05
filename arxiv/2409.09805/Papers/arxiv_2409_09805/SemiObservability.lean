module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "On equilibrium
   in control problems with applications to evolution systems", arXiv:2409.09805 (v1),
   https://arxiv.org/abs/2409.09805v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09805.SemiObservabilityCore
public import TauCeti.Analysis.Semigroups.Identity

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Tactic.Module
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Semi-Observability via Schauder and Avramescu Fixed-Point Theorems

This module formalizes Sections 4.3--4.4 (*Schauder existence, localization, and Avramescu
existence*) of Radu Precup and Andrei Stan, *On equilibrium in control problems with applications
to evolution systems* (`arXiv:2409.09805v1`), under standard Lean axioms:

1. **Section 4.3 errata counterexamples and Schauder existence/localization**:
   `counterexample_theorem43_literal_perov_cond_ii` showing the necessity of the semi-observability
   matrix condition (ii) of Theorem 4.2 in place of condition (ii) of Theorem 3.2;
   `counterexample_remark44_literal_C1` showing the missing `T` factor in literal `C₁`; a priori
   solution localization bound (`norm_le_of_isMutualControlMildSolution_semiObservability`);
   repaired Remark 4.4 localization
   (`exists_localized_mutualControlMildSolution_semiObservability_schauder`);
   and repaired Theorem 4.3 (`exists_mutualControlMildSolution_semiObservability_schauder`).
2. **Section 4.4 Avramescu existence, localization, and second-component uniqueness**: Theorem 4.5
   (`exists_mutualControlMildSolution_semiObservability_avramescu`) under linear growth on `F` and
   Lipschitz continuity on `G`, second-component uniqueness (`existsUnique_snd_fixedPt_semiObsOp₂`),
   and combined localization and uniqueness
   (`exists_localized_and_unique_snd_semiObservability_avramescu`).

## Main declarations

* `Papers.arxiv_2409_09805.counterexample_theorem43_literal_perov_cond_ii`,
  `Papers.arxiv_2409_09805.counterexample_remark44_literal_C1`,
  `Papers.arxiv_2409_09805.norm_le_of_isMutualControlMildSolution_semiObservability`,
  `Papers.arxiv_2409_09805.exists_localized_mutualControlMildSolution_semiObservability_schauder`,
  `Papers.arxiv_2409_09805.exists_mutualControlMildSolution_semiObservability_schauder`.
* `Papers.arxiv_2409_09805.existsUnique_snd_fixedPt_semiObsOp₂`,
  `Papers.arxiv_2409_09805.exists_localized_and_unique_snd_semiObservability_avramescu`,
  `Papers.arxiv_2409_09805.exists_mutualControlMildSolution_semiObservability_avramescu`.

## Source correspondence

From `main.tex` (`arXiv:2409.09805v1`, Section 4.3--4.4, lines
929--1182):

* Section 4.3 (lines 929--1101, Theorem 4.3 `\label{teorema cu Schauder}` and Remark 4.4):
  `counterexample_theorem43_literal_perov_cond_ii`, `counterexample_remark44_literal_C1`,
  `norm_le_of_isMutualControlMildSolution_semiObservability`,
  `exists_localized_mutualControlMildSolution_semiObservability_schauder`,
  `exists_mutualControlMildSolution_semiObservability_schauder`.
* Section 4.4 (lines 1103--1181, Theorem 4.5 `\label{t33}` and preceding remarks):
  `existsUnique_snd_fixedPt_semiObsOp₂`,
  `exists_localized_and_unique_snd_semiObservability_avramescu`,
  `exists_mutualControlMildSolution_semiObservability_avramescu`.

## Formalization Notes

* **Section 4.3, Theorem 4.3** (`arXiv:2409.09805v1`, lines 942--944): The statement writes
  "condition (ii) in Theorem 3.2 holds" (i.e. boundedness of `F - k G` on `X × X`), whereas the
  proof (lines 1065--1082) requires condition (ii) of Theorem 4.2 (existence of `θ ≥ 0` such that
  `M(θ)` converges to zero). Under the literal statement with `F - k G` bounded and no spectral
  matrix hypothesis, `a = b = k = T = 1`, `X = ℝ`, `S(t) = id`, `F = 1`, `G = 0`, `β = 0` yields
  no mild solution (`counterexample_theorem43_literal_perov_cond_ii`).
* **Section 4.3, proof of Theorem 4.3 and Remark 4.4** (`arXiv:2409.09805v1`, lines 976--992):
  In the expression for `C₁` (line 991), the factor `T` is omitted on the term
  `C_A (1 + 1 / a) a_{13}`, whereas integrating `a_{13}` over `[0, T]` gives
  `C_A (1 + 1 / a) T a_{13}` (`semiObsConst₁`). With the missing `T`, Remark 4.4's localization
  bound fails on `X = ℝ`, `S(t) = id`, `T = 2`, `a = 2`, `b = 1`, `k = 1`, `β = 0`, `θ = 0`,
  `F = 1`, `G = 0`, `R₁ = 3`, `R₂ = 1` (`counterexample_remark44_literal_C1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_09805

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

/-! ### 1. Section 4.3 errata counterexamples -/

private lemma idSemigroup_realOperator_apply (t v : ℝ) :
    (TauCeti.Semigroups.ContractionSemigroup.id ℝ).toStronglyContinuousSemigroup.realOperator t v =
      v := by
  rw [TauCeti.Semigroups.ContractionSemigroup.id_toStronglyContinuousSemigroup,
    TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply_apply]

private lemma isCompactSemigroup_idReal :
    IsCompactSemigroup
      (TauCeti.Semigroups.ContractionSemigroup.id ℝ).toStronglyContinuousSemigroup := by
  rw [isCompactSemigroup_iff]
  intro t _
  rw [TauCeti.Semigroups.ContractionSemigroup.id_toStronglyContinuousSemigroup,
    TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply]
  exact isCompactOperator_id

section SchauderCounterexamples

private lemma no_mild_solution_const_one_idReal {T a : ℝ} (hT : 0 < T) (ha : a = 1)
    (b k : ℝ) :
    ¬ ∃ x y : C(Set.Icc (0 : ℝ) T, ℝ),
      IsMutualControlMildSolution
        (TauCeti.Semigroups.ContractionSemigroup.id ℝ).toStronglyContinuousSemigroup
        hT.le a b k (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ)) x y ∧
      y (iccZero hT.le) = 0 := by
  rintro ⟨x, y, hsol, hy0⟩
  rw [isMutualControlMildSolution_iff] at hsol
  obtain ⟨hx_mild, hy_mild, hctrl⟩ := hsol
  have hxT : x (iccEnd hT.le) = x (iccZero hT.le) + T := by
    have h := hx_mild (iccEnd hT.le)
    simp only [coe_iccEnd, idSemigroup_realOperator_apply, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_one] at h
    exact h
  have hyT : y (iccEnd hT.le) = 0 := by
    have h := hy_mild (iccEnd hT.le)
    simp only [coe_iccEnd, idSemigroup_realOperator_apply, hy0, intervalIntegral.integral_zero,
      add_zero] at h
    exact h
  rw [hxT, hyT, hy0, ha] at hctrl
  simp only [smul_eq_mul, mul_zero, sub_self] at hctrl
  linarith

/-- Counterexample showing that replacing convergence to zero of `semiObsMatrix` with uniform
boundedness of `F - k • G` on `X × X` fails to ensure existence in the semi-observability problem:
on `X = ℝ` with `S(t) = id`, `T = a = b = k = C_A = 1`, `F = 1`, `G = 0`, and `β = 0`, all other
hypotheses hold yet no mild solution exists because `x(1) - x(0) = 1 ≠ 0 = y(1) - y(0)`. -/
theorem counterexample_theorem43_literal_perov_cond_ii :
    ∃ (S : TauCeti.Semigroups.ContractionSemigroup ℝ) (F G : ℝ → ℝ → ℝ),
      (0 : ℝ) < 1 ∧
      Continuous (Function.uncurry F) ∧ Continuous (Function.uncurry G) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (2 * 1),
        ‖S.toStronglyContinuousSemigroup.realOperator t‖ ≤ 1) ∧
      (∀ x y : ℝ, ‖F x y‖ ≤ (0 : ℝ) * ‖x‖ + 0 * ‖y‖ + 1) ∧
      (∀ x y : ℝ, ‖G x y‖ ≤ (0 : ℝ) * ‖x‖ + 0 * ‖y‖ + 0) ∧
      IsCompactSemigroup S.toStronglyContinuousSemigroup ∧
      Bornology.IsBounded (Set.range (fun p : ℝ × ℝ ↦ F p.1 p.2 - (1 : ℝ) • G p.1 p.2)) ∧
      ¬ ∃ x y : C(Set.Icc (0 : ℝ) 1, ℝ),
        IsMutualControlMildSolution S.toStronglyContinuousSemigroup zero_le_one 1 1 1 F G x y ∧
        y (iccZero zero_le_one) = 0 := by
  refine ⟨TauCeti.Semigroups.ContractionSemigroup.id ℝ, fun _ _ ↦ 1, fun _ _ ↦ 0, one_pos,
    continuous_const, continuous_const, fun t _ ↦ norm_realOperator_contraction_le_one _ t,
    fun x y ↦ by norm_num, fun x y ↦ by norm_num, isCompactSemigroup_idReal, ?_, ?_⟩
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨u, v⟩, rfl⟩
    norm_num
  · exact no_mild_solution_const_one_idReal one_pos rfl 1 1

end SchauderCounterexamples

section Remark44Counterexample

/-- Counterexample showing that omitting the factor `T` in `semiObsConst₁Literal` invalidates the
componentwise localization bound: on `X = ℝ` with `S(t) = id` (`C_A = 1`), `T = 2`, `a = 2`,
`b = 1`, `k = 1`, `β = 0`, `θ = 0`, `F = 1`, `G = 0`, `a₁₃ = 1`, `R₁ = 3`, and `R₂ = 1`,
`semiObsMatrix` converges to zero and `(1 - M)⁻¹ *ᵥ ![C₁Literal, C₂] = ![3, 0] ≤ ![3, 1]`
coordinatewise, yet every mild solution with `y(0) = 0` satisfies `x(t) = 2 + t`, so
`‖x(2)‖ = 4 > 3`. -/
theorem counterexample_remark44_literal_C1 :
    let S := TauCeti.Semigroups.ContractionSemigroup.id ℝ
    let F : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let G : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let M := semiObsMatrix 2 1 2 1 0 0 0 0 0
    let C_lit : Fin 2 → ℝ := ![semiObsConst₁Literal 2 1 2 1 1 1 0 ‖(0 : ℝ)‖,
      semiObsConst₂ 2 1 0 ‖(0 : ℝ)‖]
    IsConvergentToZero M ∧
    (∀ i, ((1 - M)⁻¹.mulVec C_lit) i ≤ (![3, 1] : Fin 2 → ℝ) i) ∧
    (∃ x y : C(Set.Icc (0 : ℝ) 2, ℝ),
      IsMutualControlMildSolution S.toStronglyContinuousSemigroup (by norm_num) 2 1 1 F G x y ∧
      y (iccZero (by norm_num)) = 0) ∧
    (∀ x y : C(Set.Icc (0 : ℝ) 2, ℝ),
      IsMutualControlMildSolution S.toStronglyContinuousSemigroup (by norm_num) 2 1 1 F G x y →
      y (iccZero (by norm_num)) = 0 →
      ¬ ∀ t : Set.Icc (0 : ℝ) 2, ‖x t‖ ≤ 3) := by
  intro S F G M C_lit
  have hM_nn : ∀ i j, 0 ≤ M i j :=
    semiObsMatrix_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM_conv : IsConvergentToZero M := by
    rw [isConvergentToZero_fin_two_entry_iff hM_nn]
    norm_num [M]
  have hC_lit_eq : C_lit = ![3 / 2, 0] := by
    ext i; fin_cases i
    · simp only [C_lit, semiObsConst₁Literal_def, norm_zero]
      norm_num
    · simp only [C_lit, semiObsConst₂_def, norm_zero]
      norm_num
  have hinv_le : ∀ i, ((1 - M)⁻¹.mulVec C_lit) i ≤ (![3, 1] : Fin 2 → ℝ) i := by
    have hdiag : ∀ i j, 0 ≤ (1 - M) i j := by
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> norm_num [M]
    rw [← mulVec_add_le_iff_inv_one_sub_mulVec_le_of_diag_le_one hM_nn hM_conv hdiag]
    rw [Fin.forall_fin_two, hC_lit_eq]
    constructor <;> norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hM_conv, hinv_le, ?_, ?_⟩
  · let x : C(Set.Icc (0 : ℝ) 2, ℝ) :=
      ⟨fun t ↦ 2 + (t : ℝ), continuous_const.add continuous_subtype_val⟩
    let y : C(Set.Icc (0 : ℝ) 2, ℝ) := ContinuousMap.const _ 0
    refine ⟨x, y, ?_, rfl⟩
    rw [isMutualControlMildSolution_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_⟩
    · simp only [S, F, x, ContinuousMap.coe_mk, coe_iccZero, idSemigroup_realOperator_apply,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
      ring
    · simp only [S, G, y, ContinuousMap.const_apply, idSemigroup_realOperator_apply,
        intervalIntegral.integral_zero, add_zero]
    · simp only [x, y, ContinuousMap.coe_mk, ContinuousMap.const_apply, coe_iccEnd, coe_iccZero,
        smul_eq_mul]
      norm_num
  · intro x y hsol hy0 hbound
    rw [isMutualControlMildSolution_iff] at hsol
    obtain ⟨hx_mild, hy_mild, hctrl⟩ := hsol
    have hx_eq : ∀ t : Set.Icc (0 : ℝ) 2, x t = x (iccZero (by norm_num)) + (t : ℝ) := fun t ↦ by
      have h := hx_mild t
      simp only [S, F, idSemigroup_realOperator_apply, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero, mul_one] at h
      exact h
    have hyT : y (iccEnd (by norm_num)) = 0 := by
      have h := hy_mild (iccEnd (by norm_num))
      simp only [S, G, idSemigroup_realOperator_apply, hy0, intervalIntegral.integral_zero,
        add_zero] at h
      exact h
    have hxT := hx_eq (iccEnd (by norm_num))
    rw [coe_iccEnd] at hxT
    rw [hxT, hyT, hy0] at hctrl
    simp only [smul_eq_mul, mul_zero, sub_self] at hctrl
    have hx0 : x (iccZero (by norm_num)) = 2 := by linarith
    have hx2 : x (iccEnd (by norm_num)) = 4 := by linarith
    have hle := hbound (iccEnd (by norm_num))
    rw [hx2, Real.norm_of_nonneg (by norm_num)] at hle
    norm_num at hle

end Remark44Counterexample

/-! ### 2. Schauder existence and localization (Section 4.3) -/

section SchauderExistence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A priori componentwise localization estimate for every mild solution `(x, y)` of the
semi-observability problem under affine linear growth bounds on `F` and `G`, valid whenever
`(1 - M(θ))⁻¹ *ᵥ ![C₁, C₂] ≤ ![R₁, R₂]`. -/
theorem norm_le_of_isMutualControlMildSolution_semiObservability
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a b k C_A a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ θ R₁ R₂ : ℝ}
    (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hθ : 0 ≤ θ)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A)
    {F G : X → X → X}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₁₃ : 0 ≤ a₁₃)
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) (ha₂₃ : 0 ≤ a₂₃)
    (hF_growth : ∀ x y : X, ‖F x y‖ ≤ a₁₁ * ‖x‖ + a₁₂ * ‖y‖ + a₁₃)
    (hG_growth : ∀ x y : X, ‖G x y‖ ≤ a₂₁ * ‖x‖ + a₂₂ * ‖y‖ + a₂₃)
    (hM_conv : IsConvergentToZero (semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ))
    {β : X}
    (hR : ∀ i : Fin 2,
      ((1 - semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ)⁻¹.mulVec
        ![semiObsConst₁ T C_A a b k a₁₃ a₂₃ ‖β‖, semiObsConst₂ T C_A a₂₃ ‖β‖]) i ≤
        (![R₁, R₂] : Fin 2 → ℝ) i)
    {x y : C(Set.Icc (0 : ℝ) T, X)}
    (hsol : IsMutualControlMildSolution S hT a b k F G x y) (hy0 : y (iccZero hT) = β) :
    ∀ t : Set.Icc (0 : ℝ) T, ‖x t‖ ≤ R₁ ∧ ‖y t‖ ≤ Real.exp (θ * (t : ℝ)) * R₂ := by
  have hfp := (isFixedPt_semiObsOp_iff_isMutualControlMildSolution_of_pos S hT ha b k hF hG
    β x y).mpr ⟨hsol, hy0⟩
  have hCA_nn : 0 ≤ C_A := norm_CA_nonneg_of_bound_two_mul S hT hCA
  let M := semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ
  have hM_nn : ∀ i j, 0 ≤ M i j :=
    semiObsMatrix_nonneg hT hCA_nn ha.le hk.le ha₁₁ ha₁₂ ha₂₁ ha₂₂
  let u : Fin 2 → ℝ := ![‖x‖, bieleckiNorm θ y]
  let c : Fin 2 → ℝ := ![semiObsConst₁ T C_A a b k a₁₃ a₂₃ ‖β‖, semiObsConst₂ T C_A a₂₃ ‖β‖]
  have hle : ∀ i, u i ≤ (M.mulVec u) i + c i := by
    have hx_b := norm_semiObsOp₁_le S hT ha hb hk hCA hF hG ha₁₁ ha₁₂ ha₁₃ ha₂₁ ha₂₂ ha₂₃
      hF_growth hG_growth β x y (θ := θ)
    have hy_b := bieleckiNorm_semiObsOp₂_le S hT hθ hCA hG (a := a) (k := k)
      (a₁₁ := a₁₁) (a₁₂ := a₁₂) ha₂₁ ha₂₂ ha₂₃ hG_growth β x y
    rw [← hfp.1] at hx_b
    rw [← hfp.2] at hy_b
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [u, c, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact hx_b
    · simp only [u, c, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact hy_b
  have hinv := vec_le_inv_one_sub_mulVec hM_nn hM_conv hle
  have hx_norm : ‖x‖ ≤ R₁ := (hinv 0).trans (hR 0)
  have hy_norm : bieleckiNorm θ y ≤ R₂ := (hinv 1).trans (hR 1)
  intro t
  refine ⟨(x.norm_coe_le_norm t).trans hx_norm, ?_⟩
  exact (norm_apply_le_exp_mul_bieleckiNorm θ y t).trans
    (mul_le_mul_of_nonneg_left hy_norm (Real.exp_nonneg _))

/-- Localized existence of a mild solution `(x, y)` via Schauder's fixed-point theorem: under
continuous `F, G` with linear growth, a compact `C₀`-semigroup `S`, and `θ ≥ 0` such that
`semiObsMatrix` converges to zero, for every `β : X` there exists a mild solution `(x, y)` of the
semi-observability problem satisfying `‖x t‖ ≤ R₁` and `‖y t‖ ≤ Real.exp (θ * t) * R₂` for every
choice of `R₁, R₂` satisfying `(1 - M(θ))⁻¹ *ᵥ ![C₁, C₂] ≤ ![R₁, R₂]`. -/
theorem exists_localized_mutualControlMildSolution_semiObservability_schauder
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a b k C_A a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ θ : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hθ : 0 ≤ θ)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A)
    {F G : X → X → X}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₁₃ : 0 ≤ a₁₃)
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) (ha₂₃ : 0 ≤ a₂₃)
    (hF_growth : ∀ x y : X, ‖F x y‖ ≤ a₁₁ * ‖x‖ + a₁₂ * ‖y‖ + a₁₃)
    (hG_growth : ∀ x y : X, ‖G x y‖ ≤ a₂₁ * ‖x‖ + a₂₂ * ‖y‖ + a₂₃)
    (hS_compact : IsCompactSemigroup S)
    (hM_conv : IsConvergentToZero (semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ))
    (β : X) :
    ∃ x y : C(Set.Icc (0 : ℝ) T, X),
      IsMutualControlMildSolution S hT.le a b k F G x y ∧ y (iccZero hT.le) = β ∧
      ∀ R₁ R₂ : ℝ,
        (∀ i : Fin 2,
          ((1 - semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ)⁻¹.mulVec
            ![semiObsConst₁ T C_A a b k a₁₃ a₂₃ ‖β‖, semiObsConst₂ T C_A a₂₃ ‖β‖]) i ≤
            (![R₁, R₂] : Fin 2 → ℝ) i) →
        ∀ t : Set.Icc (0 : ℝ) T, ‖x t‖ ≤ R₁ ∧ ‖y t‖ ≤ Real.exp (θ * (t : ℝ)) * R₂ := by
  have hCA_nn : 0 ≤ C_A := norm_CA_nonneg_of_bound_two_mul S hT.le hCA
  let M := semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ
  have hM_nn : ∀ i j, 0 ≤ M i j :=
    semiObsMatrix_nonneg hT.le hCA_nn ha.le hk.le ha₁₁ ha₁₂ ha₂₁ ha₂₂
  let C : Fin 2 → ℝ := ![semiObsConst₁ T C_A a b k a₁₃ a₂₃ ‖β‖, semiObsConst₂ T C_A a₂₃ ‖β‖]
  have hC_nn : ∀ i, 0 ≤ C i := fun i ↦ by
    fin_cases i
    · exact semiObsConst₁_nonneg hT.le hCA_nn ha.le hb.le hk.le ha₁₃ ha₂₃ (norm_nonneg β)
    · exact semiObsConst₂_nonneg hT.le hCA_nn ha₂₃ (norm_nonneg β)
  let Rstar : Fin 2 → ℝ := (1 - M)⁻¹.mulVec C
  have hRstar_eq : M.mulVec Rstar + C = Rstar := mulVec_inv_one_sub_mulVec_add_eq hM_nn hM_conv C
  have hC_le_Rstar : ∀ i, C i ≤ Rstar i := self_le_inv_one_sub_mulVec_of_nonneg hM_nn hM_conv hC_nn
  have hRstar₀_nn : 0 ≤ Rstar 0 := (hC_nn 0).trans (hC_le_Rstar 0)
  have hRstar₁_nn : 0 ≤ Rstar 1 := (hC_nn 1).trans (hC_le_Rstar 1)
  have hβ_le_Rstar₁ : ‖β‖ ≤ Rstar 1 := by
    have h1 : ‖β‖ ≤ C_A * ‖β‖ := norm_le_CA_mul_norm_of_bound_two_mul S hT.le hCA β
    have h2 : C_A * ‖β‖ ≤ C 1 := by
      simp only [C, Matrix.cons_val_one, Matrix.cons_val_fin_one, semiObsConst₂_def]
      linarith [show 0 ≤ C_A * T * a₂₃ by positivity]
    exact h1.trans (h2.trans (hC_le_Rstar 1))
  let D : Set (C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X) :=
    Metric.closedBall (0 : C(Set.Icc (0 : ℝ) T, X)) (Rstar 0) ×ˢ
      {y : WithBielecki θ T X | y.toContinuousMap (iccZero hT.le) = β ∧ ‖y‖ ≤ Rstar 1}
  have hD_closed : IsClosed D :=
    isClosed_closedBall.prod (isClosed_boundedInitialSlice hT.le β)
  have hD_conv : Convex ℝ D :=
    (convex_closedBall (0 : C(Set.Icc (0 : ℝ) T, X)) (Rstar 0)).prod
      (convex_boundedInitialSlice hT.le β)
  have hD_ne : D.Nonempty :=
    (Metric.nonempty_closedBall.mpr hRstar₀_nn).prod
      (nonempty_boundedInitialSlice hT.le hθ hβ_le_Rstar₁)
  let Φ : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X →
      C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X :=
    fun p ↦ (semiObsOp₁ S hT.le a b k F G hF hG β p.1 p.2.toContinuousMap,
      WithBielecki.ofContinuousMap (semiObsOp₂ S hT.le G hG β p.1 p.2.toContinuousMap))
  have hΦ_cont : Continuous Φ :=
    (continuous_semiObsOp₁_prod S hT.le a b k F G hF hG β θ).prodMk
      (continuous_semiObsOp₂_prod S hT.le G hG β θ)
  have hΦ_maps : Set.MapsTo Φ D D := by
    rintro ⟨x, y⟩ ⟨hx_ball, hy_init, hy_norm⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
    have hD_le₁ : ‖semiObsOp₁ S hT.le a b k F G hF hG β x y.toContinuousMap‖ ≤ Rstar 0 := by
      have hb1 := norm_semiObsOp₁_le S hT.le ha hb hk hCA hF hG ha₁₁ ha₁₂ ha₁₃ ha₂₁ ha₂₂ ha₂₃
        hF_growth hG_growth β x y.toContinuousMap (θ := θ)
      have h0 := congr_fun hRstar_eq 0
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, C,
        Matrix.cons_val_zero] at h0
      have hhy : bieleckiNorm θ y.toContinuousMap ≤ Rstar 1 := by
        simpa only [norm_withBielecki] using hy_norm
      have hm1 : M 0 0 * ‖x‖ ≤ M 0 0 * Rstar 0 :=
        mul_le_mul_of_nonneg_left hx_ball (hM_nn 0 0)
      have hm2 : M 0 1 * bieleckiNorm θ y.toContinuousMap ≤ M 0 1 * Rstar 1 :=
        mul_le_mul_of_nonneg_left hhy (hM_nn 0 1)
      dsimp only [M] at h0 hm1 hm2
      linarith
    have hD_le₂ : ‖WithBielecki.ofContinuousMap (θ := θ)
        (semiObsOp₂ S hT.le G hG β x y.toContinuousMap)‖ ≤ Rstar 1 := by
      rw [norm_withBielecki, toContinuousMap_ofContinuousMap]
      have hb2 := bieleckiNorm_semiObsOp₂_le S hT.le hθ hCA hG (a := a) (k := k)
        (a₁₁ := a₁₁) (a₁₂ := a₁₂) ha₂₁ ha₂₂ ha₂₃ hG_growth β x y.toContinuousMap
      have h1 := congr_fun hRstar_eq 1
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, C,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      have hhy : bieleckiNorm θ y.toContinuousMap ≤ Rstar 1 := by
        simpa only [norm_withBielecki] using hy_norm
      have hm1 : M 1 0 * ‖x‖ ≤ M 1 0 * Rstar 0 :=
        mul_le_mul_of_nonneg_left hx_ball (hM_nn 1 0)
      have hm2 : M 1 1 * bieleckiNorm θ y.toContinuousMap ≤ M 1 1 * Rstar 1 :=
        mul_le_mul_of_nonneg_left hhy (hM_nn 1 1)
      dsimp only [M] at h1 hm1 hm2
      linarith
    refine ⟨?_, ?_, hD_le₂⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact hD_le₁
    · exact semiObsOp₂_iccZero S hT.le G hG β x y.toContinuousMap
  have hD_bound : ∀ p ∈ D, ‖p.1‖ ≤ Rstar 0 ∧ ‖p.2‖ ≤ Rstar 1 := fun p hp ↦
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1, hp.2.2⟩
  have hK₁ : IsCompact (closure ((fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      semiObsOp₁ S hT.le a b k F G hF hG β p.1 p.2.toContinuousMap) '' D)) :=
    isCompact_closure_image_semiObsOp₁ S hT a b k a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ hF hG
      ha₁₁ ha₁₂ ha₁₃ ha₂₁ ha₂₂ ha₂₃ hF_growth hG_growth hS_compact β hθ hRstar₀_nn hRstar₁_nn
      hD_bound
  have hK₂ : IsCompact (closure ((fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      WithBielecki.ofContinuousMap (θ := θ)
        (semiObsOp₂ S hT.le G hG β p.1 p.2.toContinuousMap)) '' D)) :=
    isCompact_closure_image_semiObsOp₂ S hT.le a₂₁ a₂₂ a₂₃ hG ha₂₁ ha₂₂ ha₂₃ hG_growth
      hS_compact β hθ hRstar₀_nn hRstar₁_nn hD_bound
  have hK : IsCompact (closure (Φ '' D)) := by
    refine (hK₁.prod hK₂).of_isClosed_subset isClosed_closure (closure_minimal ?_
      (hK₁.prod hK₂).isClosed)
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨subset_closure ⟨p, hp, rfl⟩, subset_closure ⟨p, hp, rfl⟩⟩
  obtain ⟨⟨x, y⟩, -, hfp⟩ :=
    TauCeti.schauderFixedPoint_closedConvex_continuousOn hD_closed hD_conv hD_ne
      hΦ_cont.continuousOn hΦ_maps hK
  have hx_fp : x = semiObsOp₁ S hT.le a b k F G hF hG β x y.toContinuousMap :=
    (congr_arg Prod.fst hfp).symm
  have hy_fp : y.toContinuousMap = semiObsOp₂ S hT.le G hG β x y.toContinuousMap := by
    have h := congr_arg (fun q : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      q.2.toContinuousMap) hfp
    exact h.symm
  have hsol : IsMutualControlMildSolution S hT.le a b k F G x y.toContinuousMap ∧
      y.toContinuousMap (iccZero hT.le) = β :=
    (isFixedPt_semiObsOp_iff_isMutualControlMildSolution_of_pos S hT.le ha b k hF hG
      β x y.toContinuousMap).mp ⟨hx_fp, hy_fp⟩
  refine ⟨x, y.toContinuousMap, hsol.1, hsol.2, fun R₁ R₂ hR ↦ ?_⟩
  exact norm_le_of_isMutualControlMildSolution_semiObservability S hT.le ha hb hk hθ hCA hF hG
    ha₁₁ ha₁₂ ha₁₃ ha₂₁ ha₂₂ ha₂₃ hF_growth hG_growth hM_conv hR hsol.1 hsol.2

/-- Existence of a mild solution `(x, y)` to the semi-observability mutual control problem with
`y(0) = β` via Schauder's fixed-point theorem for continuous nonlinearities `F, G` of linear
growth, a compact `C₀`-semigroup `S`, and some `θ ≥ 0` making `semiObsMatrix` convergent to
zero. -/
theorem exists_mutualControlMildSolution_semiObservability_schauder
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a b k C_A a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A)
    {F G : X → X → X}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₁₃ : 0 ≤ a₁₃)
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) (ha₂₃ : 0 ≤ a₂₃)
    (hF_growth : ∀ x y : X, ‖F x y‖ ≤ a₁₁ * ‖x‖ + a₁₂ * ‖y‖ + a₁₃)
    (hG_growth : ∀ x y : X, ‖G x y‖ ≤ a₂₁ * ‖x‖ + a₂₂ * ‖y‖ + a₂₃)
    (hS_compact : IsCompactSemigroup S)
    (hM_conv : ∃ θ ≥ 0, IsConvergentToZero (semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ))
    (β : X) :
    ∃ x y : C(Set.Icc (0 : ℝ) T, X),
      IsMutualControlMildSolution S hT.le a b k F G x y ∧ y (iccZero hT.le) = β := by
  obtain ⟨θ, hθ, hconv⟩ := hM_conv
  obtain ⟨x, y, hsol, hy0, -⟩ :=
    exists_localized_mutualControlMildSolution_semiObservability_schauder S hT ha hb hk hθ hCA
      hF hG ha₁₁ ha₁₂ ha₁₃ ha₂₁ ha₂₂ ha₂₃ hF_growth hG_growth hS_compact hconv β
  exact ⟨x, y, hsol, hy0⟩

end SchauderExistence

/-! ### 3. Avramescu existence, localization, and second-component uniqueness (Section 4.4) -/

section AvramescuExistence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Under Lipschitz continuity of `G` and `semiObsMatrix ... θ 1 1 < 1` (in particular whenever
`IsConvergentToZero (semiObsMatrix ... θ)`), for every `x : C(Set.Icc (0 : ℝ) T, X)` and `β : X`,
the second semi-observability operator `semiObsOp₂` admits a unique fixed point `y` (i.e. a unique
mild evolution solution for the `G`-equation with `y(0) = β`). -/
theorem existsUnique_snd_fixedPt_semiObsOp₂
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a k C_A a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ}
    (hT : 0 ≤ T) (hθ : 0 ≤ θ)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A)
    {G : X → X → X} (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hG_lip : ∀ x x' y y' : X, ‖G x y - G x' y'‖ ≤ a₂₁ * ‖x - x'‖ + a₂₂ * ‖y - y'‖)
    (h11_lt : semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 1 < 1)
    (β : X) (x : C(Set.Icc (0 : ℝ) T, X)) :
    ∃! y : C(Set.Icc (0 : ℝ) T, X),
      y = semiObsOp₂ S hT G (continuous_uncurry_of_lipschitz ha₂₁ ha₂₂ hG_lip) β x y := by
  have hG : Continuous (Function.uncurry G) := continuous_uncurry_of_lipschitz ha₂₁ ha₂₂ hG_lip
  have hCA_nn : 0 ≤ C_A := norm_CA_nonneg_of_bound_two_mul S hT hCA
  let L : ℝ := semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 1
  have hL₀ : 0 ≤ L := by
    simp only [L, semiObsMatrix_one_one]
    exact mul_nonneg hCA_nn (mul_nonneg ha₂₂ (expNegFactor_nonneg hT θ))
  let D₂ := {y : WithBielecki θ T X // y.toContinuousMap (iccZero hT) = β}
  have : Nonempty D₂ := ⟨⟨WithBielecki.ofContinuousMap (ContinuousMap.const _ β), rfl⟩⟩
  let N₂ : C(Set.Icc (0 : ℝ) T, X) × D₂ → D₂ := fun p ↦
    ⟨WithBielecki.ofContinuousMap (semiObsOp₂ S hT G hG β p.1 p.2.1.toContinuousMap),
      semiObsOp₂_iccZero S hT G hG β p.1 p.2.1.toContinuousMap⟩
  have hcontr : ∀ (u : C(Set.Icc (0 : ℝ) T, X)) (y y' : D₂),
      dist (N₂ (u, y)) (N₂ (u, y')) ≤ L * dist y y' := by
    intro u y y'
    change dist (N₂ (u, y)).1 (N₂ (u, y')).1 ≤ L * dist y.1 y'.1
    rw [dist_withBielecki, bieleckiDist_def, dist_withBielecki, bieleckiDist_def]
    simpa only [N₂, toContinuousMap_ofContinuousMap, sub_self, norm_zero, mul_zero, zero_add, L]
      using bieleckiNorm_semiObsOp₂_sub_le S hT hθ hCA hG (a := a) (k := k)
        (a₁₁ := a₁₁) (a₁₂ := a₁₂) ha₂₁ ha₂₂ hG_lip β u u
        y.1.toContinuousMap y'.1.toContinuousMap
  obtain ⟨⟨y, hy_init⟩, hy_fp, hy_uniq⟩ :=
    existsUnique_snd_fixedPt_of_contraction hL₀ h11_lt hcontr x
  refine ⟨y.toContinuousMap, ?_, ?_⟩
  · have h := congr_arg (fun z : D₂ ↦ z.1.toContinuousMap) hy_fp
    exact h.symm
  · intro y' hy'
    have hy'_init : (WithBielecki.ofContinuousMap (θ := θ) (T := T) y').toContinuousMap
        (iccZero hT) = β := by
      have h0 := DFunLike.congr_fun hy' (iccZero hT)
      rwa [semiObsOp₂_iccZero] at h0
    have hz : N₂ (x, ⟨WithBielecki.ofContinuousMap y', hy'_init⟩) =
        ⟨WithBielecki.ofContinuousMap y', hy'_init⟩ := by
      refine Subtype.ext (WithBielecki.ext ?_)
      rw [toContinuousMap_ofContinuousMap, toContinuousMap_ofContinuousMap]
      exact hy'.symm
    have heq := hy_uniq ⟨WithBielecki.ofContinuousMap y', hy'_init⟩ hz
    have h := congr_arg (fun z : D₂ ↦ z.1.toContinuousMap) heq
    simpa only [toContinuousMap_ofContinuousMap] using h

/-- Existence, componentwise localization, and second-component uniqueness via Avramescu's
fixed-point theorem: given `θ ≥ 0` with `IsConvergentToZero (semiObsMatrix ...)`, there exists a
mild solution `(x, y)` satisfying the localization bounds `‖x t‖ ≤ R₁` and
`‖y t‖ ≤ Real.exp (θ * t) * R₂` whenever `(1 - M(θ))⁻¹ *ᵥ ![C₁, C₂] ≤ ![R₁, R₂]` (with
`a₂₃ = ‖G 0 0‖`), and `y` is uniquely determined by `x` as the unique fixed point of
`semiObsOp₂`. -/
theorem exists_localized_and_unique_snd_semiObservability_avramescu
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a b k C_A a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ θ : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hθ : 0 ≤ θ)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A)
    {F G : X → X → X}
    (hF : Continuous (Function.uncurry F))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₁₃ : 0 ≤ a₁₃)
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hF_growth : ∀ x y : X, ‖F x y‖ ≤ a₁₁ * ‖x‖ + a₁₂ * ‖y‖ + a₁₃)
    (hG_lip : ∀ x x' y y' : X, ‖G x y - G x' y'‖ ≤ a₂₁ * ‖x - x'‖ + a₂₂ * ‖y - y'‖)
    (hS_compact : IsCompactSemigroup S)
    (hM_conv : IsConvergentToZero (semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ))
    (β : X) :
    ∃ x y : C(Set.Icc (0 : ℝ) T, X),
      IsMutualControlMildSolution S hT.le a b k F G x y ∧ y (iccZero hT.le) = β ∧
      (∀ y' : C(Set.Icc (0 : ℝ) T, X),
        y' = semiObsOp₂ S hT.le G (continuous_uncurry_of_lipschitz ha₂₁ ha₂₂ hG_lip) β x y' →
        y' = y) ∧
      ∀ R₁ R₂ : ℝ,
        (∀ i : Fin 2,
          ((1 - semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ)⁻¹.mulVec
            ![semiObsConst₁ T C_A a b k a₁₃ ‖G 0 0‖ ‖β‖,
              semiObsConst₂ T C_A ‖G 0 0‖ ‖β‖]) i ≤ (![R₁, R₂] : Fin 2 → ℝ) i) →
        ∀ t : Set.Icc (0 : ℝ) T, ‖x t‖ ≤ R₁ ∧ ‖y t‖ ≤ Real.exp (θ * (t : ℝ)) * R₂ := by
  have hG : Continuous (Function.uncurry G) := continuous_uncurry_of_lipschitz ha₂₁ ha₂₂ hG_lip
  have hG_growth : ∀ x y : X, ‖G x y‖ ≤ a₂₁ * ‖x‖ + a₂₂ * ‖y‖ + ‖G 0 0‖ := fun x y ↦ by
    have hdiff : ‖G x y - G 0 0‖ ≤ a₂₁ * ‖x‖ + a₂₂ * ‖y‖ := by
      simpa only [sub_zero] using hG_lip x 0 y 0
    have htri : ‖G x y‖ ≤ ‖G x y - G 0 0‖ + ‖G 0 0‖ := by
      calc ‖G x y‖ = ‖(G x y - G 0 0) + G 0 0‖ := by congr 1; abel
        _ ≤ ‖G x y - G 0 0‖ + ‖G 0 0‖ := norm_add_le _ _
    linarith
  have hCA_nn : 0 ≤ C_A := norm_CA_nonneg_of_bound_two_mul S hT.le hCA
  let M := semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ
  have hM_nn : ∀ i j, 0 ≤ M i j :=
    semiObsMatrix_nonneg hT.le hCA_nn ha.le hk.le ha₁₁ ha₁₂ ha₂₁ ha₂₂
  have h11_lt : M 1 1 < 1 := ((isConvergentToZero_fin_two_iff hM_nn).mp hM_conv).2.1
  let a₂₃ := ‖G 0 0‖
  have ha₂₃ : 0 ≤ a₂₃ := norm_nonneg _
  let C : Fin 2 → ℝ := ![semiObsConst₁ T C_A a b k a₁₃ a₂₃ ‖β‖, semiObsConst₂ T C_A a₂₃ ‖β‖]
  have hC_nn : ∀ i, 0 ≤ C i := fun i ↦ by
    fin_cases i
    · exact semiObsConst₁_nonneg hT.le hCA_nn ha.le hb.le hk.le ha₁₃ ha₂₃ (norm_nonneg β)
    · exact semiObsConst₂_nonneg hT.le hCA_nn ha₂₃ (norm_nonneg β)
  let Rstar : Fin 2 → ℝ := (1 - M)⁻¹.mulVec C
  have hRstar_eq : M.mulVec Rstar + C = Rstar := mulVec_inv_one_sub_mulVec_add_eq hM_nn hM_conv C
  have hC_le_Rstar : ∀ i, C i ≤ Rstar i := self_le_inv_one_sub_mulVec_of_nonneg hM_nn hM_conv hC_nn
  have hRstar₀_nn : 0 ≤ Rstar 0 := (hC_nn 0).trans (hC_le_Rstar 0)
  have hRstar₁_nn : 0 ≤ Rstar 1 := (hC_nn 1).trans (hC_le_Rstar 1)
  have hβ_le_Rstar₁ : ‖β‖ ≤ Rstar 1 := by
    have h1 : ‖β‖ ≤ C_A * ‖β‖ := norm_le_CA_mul_norm_of_bound_two_mul S hT.le hCA β
    have h2 : C_A * ‖β‖ ≤ C 1 := by
      simp only [C, Matrix.cons_val_one, Matrix.cons_val_fin_one, semiObsConst₂_def]
      linarith [show 0 ≤ C_A * T * a₂₃ by positivity]
    exact h1.trans (h2.trans (hC_le_Rstar 1))
  let D₁ : Set C(Set.Icc (0 : ℝ) T, X) := Metric.closedBall 0 (Rstar 0)
  let D₂_set : Set (WithBielecki θ T X) :=
    {y : WithBielecki θ T X | y.toContinuousMap (iccZero hT.le) = β ∧ ‖y‖ ≤ Rstar 1}
  let D₂ := D₂_set
  have : CompleteSpace D₂ := instCompleteSpaceBoundedInitialSlice hT.le β
  have hD₂_ne : D₂_set.Nonempty := nonempty_boundedInitialSlice hT.le hθ hβ_le_Rstar₁
  have : Nonempty D₂ := ⟨⟨hD₂_ne.some, hD₂_ne.some_mem⟩⟩
  have hinv_maps : ∀ (x : D₁) (y : D₂),
      ‖semiObsOp₁ S hT.le a b k F G hF hG β x.1 y.1.toContinuousMap‖ ≤ Rstar 0 ∧
      ‖WithBielecki.ofContinuousMap (θ := θ)
        (semiObsOp₂ S hT.le G hG β x.1 y.1.toContinuousMap)‖ ≤ Rstar 1 := fun x y ↦ by
    have hx_ball : ‖x.1‖ ≤ Rstar 0 := by
      have hx_mem : x.1 ∈ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) T, X)) (Rstar 0) := x.2
      rwa [Metric.mem_closedBall, dist_zero_right] at hx_mem
    have hy_norm : bieleckiNorm θ y.1.toContinuousMap ≤ Rstar 1 := by
      simpa only [norm_withBielecki] using y.2.2
    refine ⟨?_, ?_⟩
    · have hb1 := norm_semiObsOp₁_le S hT.le ha hb hk hCA hF hG ha₁₁ ha₁₂ ha₁₃ ha₂₁ ha₂₂ ha₂₃
        hF_growth hG_growth β x.1 y.1.toContinuousMap (θ := θ)
      have h0 := congr_fun hRstar_eq 0
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, C,
        Matrix.cons_val_zero] at h0
      have hm1 : M 0 0 * ‖x.1‖ ≤ M 0 0 * Rstar 0 :=
        mul_le_mul_of_nonneg_left hx_ball (hM_nn 0 0)
      have hm2 : M 0 1 * bieleckiNorm θ y.1.toContinuousMap ≤ M 0 1 * Rstar 1 :=
        mul_le_mul_of_nonneg_left hy_norm (hM_nn 0 1)
      dsimp only [M] at h0 hm1 hm2
      linarith
    · rw [norm_withBielecki, toContinuousMap_ofContinuousMap]
      have hb2 := bieleckiNorm_semiObsOp₂_le S hT.le hθ hCA hG (a := a) (k := k)
        (a₁₁ := a₁₁) (a₁₂ := a₁₂) ha₂₁ ha₂₂ ha₂₃ hG_growth β x.1 y.1.toContinuousMap
      have h1 := congr_fun hRstar_eq 1
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, C,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      have hm1 : M 1 0 * ‖x.1‖ ≤ M 1 0 * Rstar 0 :=
        mul_le_mul_of_nonneg_left hx_ball (hM_nn 1 0)
      have hm2 : M 1 1 * bieleckiNorm θ y.1.toContinuousMap ≤ M 1 1 * Rstar 1 :=
        mul_le_mul_of_nonneg_left hy_norm (hM_nn 1 1)
      dsimp only [M] at h1 hm1 hm2
      linarith
  let N₁ : D₁ × D₂ → D₁ := fun p ↦
    ⟨semiObsOp₁ S hT.le a b k F G hF hG β p.1.1 p.2.1.toContinuousMap, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hinv_maps p.1 p.2).1⟩
  let N₂ : D₁ × D₂ → D₂ := fun p ↦
    ⟨WithBielecki.ofContinuousMap
        (semiObsOp₂ S hT.le G hG β p.1.1 p.2.1.toContinuousMap),
      ⟨semiObsOp₂_iccZero S hT.le G hG β p.1.1 p.2.1.toContinuousMap,
        (hinv_maps p.1 p.2).2⟩⟩
  have hN₁_cont : Continuous N₁ :=
    ((continuous_semiObsOp₁_prod S hT.le a b k F G hF hG β θ).comp
      (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _
  have hN₂_cont : Continuous N₂ :=
    ((continuous_semiObsOp₂_prod S hT.le G hG β θ).comp
      (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _
  let Dprod : Set (C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X) := D₁ ×ˢ D₂_set
  have hDprod_bound : ∀ p ∈ Dprod, ‖p.1‖ ≤ Rstar 0 ∧ ‖p.2‖ ≤ Rstar 1 := fun p hp ↦
    ⟨by simpa [D₁, Metric.mem_closedBall, dist_zero_right] using hp.1, hp.2.2⟩
  have hK₁_base : IsCompact (closure ((fun p : C(Set.Icc (0 : ℝ) T, X) × WithBielecki θ T X ↦
      semiObsOp₁ S hT.le a b k F G hF hG β p.1 p.2.toContinuousMap) '' Dprod)) :=
    isCompact_closure_image_semiObsOp₁ S hT a b k a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ hF hG
      ha₁₁ ha₁₂ ha₁₃ ha₂₁ ha₂₂ ha₂₃ hF_growth hG_growth hS_compact β hθ hRstar₀_nn hRstar₁_nn
      hDprod_bound
  have hN₁_compact : IsCompact
      (closure (Set.range (fun p : D₁ × D₂ ↦ (N₁ p : C(Set.Icc (0 : ℝ) T, X))))) := by
    refine hK₁_base.of_isClosed_subset isClosed_closure (closure_mono ?_)
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨(x.1, y.1), ⟨x.2, y.2⟩, rfl⟩
  have hL₀ : 0 ≤ M 1 1 := hM_nn 1 1
  have hcontr : ∀ (x : D₁) (y y' : D₂), dist (N₂ (x, y)) (N₂ (x, y')) ≤ M 1 1 * dist y y' := by
    intro x y y'
    change dist (N₂ (x, y)).1 (N₂ (x, y')).1 ≤ M 1 1 * dist y.1 y'.1
    rw [dist_withBielecki, bieleckiDist_def, dist_withBielecki, bieleckiDist_def]
    simpa only [N₂, toContinuousMap_ofContinuousMap, sub_self, norm_zero, mul_zero, zero_add, M]
      using bieleckiNorm_semiObsOp₂_sub_le S hT.le hθ hCA hG (a := a) (k := k)
        (a₁₁ := a₁₁) (a₁₂ := a₁₂) ha₂₁ ha₂₂ hG_lip β x.1 x.1
        y.1.toContinuousMap y'.1.toContinuousMap
  obtain ⟨⟨x, y⟩, hfp₁, hfp₂⟩ := exists_fixedPt_avramescu
    (Metric.nonempty_closedBall.mpr hRstar₀_nn) isClosed_closedBall
    (convex_closedBall (0 : C(Set.Icc (0 : ℝ) T, X)) (Rstar 0))
    hN₁_cont hN₂_cont hN₁_compact hL₀ h11_lt hcontr
  have hx_fp : x.1 = semiObsOp₁ S hT.le a b k F G hF hG β x.1 y.1.toContinuousMap :=
    (congr_arg Subtype.val hfp₁).symm
  have hy_fp : y.1.toContinuousMap = semiObsOp₂ S hT.le G hG β x.1 y.1.toContinuousMap := by
    have h := congr_arg (fun z : D₂ ↦ z.1.toContinuousMap) hfp₂
    exact h.symm
  have hsol : IsMutualControlMildSolution S hT.le a b k F G x.1 y.1.toContinuousMap ∧
      y.1.toContinuousMap (iccZero hT.le) = β :=
    (isFixedPt_semiObsOp_iff_isMutualControlMildSolution_of_pos S hT.le ha b k hF hG
      β x.1 y.1.toContinuousMap).mp ⟨hx_fp, hy_fp⟩
  have hy_uniq_wrap : ∀ y' : C(Set.Icc (0 : ℝ) T, X),
      y' = semiObsOp₂ S hT.le G hG β x.1 y' → y' = y.1.toContinuousMap := by
    obtain ⟨_, _, hy₀_uniq⟩ :=
      existsUnique_snd_fixedPt_semiObsOp₂ S hT.le hθ hCA ha₂₁ ha₂₂ hG_lip h11_lt β x.1
    intro y' hy'
    exact (hy₀_uniq y' hy').trans (hy₀_uniq y.1.toContinuousMap hy_fp).symm
  refine ⟨x.1, y.1.toContinuousMap, hsol.1, hsol.2, hy_uniq_wrap, fun R₁ R₂ hR ↦ ?_⟩
  exact norm_le_of_isMutualControlMildSolution_semiObservability S hT.le ha hb hk hθ hCA hF hG
    ha₁₁ ha₁₂ ha₁₃ ha₂₁ ha₂₂ ha₂₃ hF_growth hG_growth hM_conv hR hsol.1 hsol.2

/-- Existence of a mild solution `(x, y)` with `y(0) = β` via Avramescu's fixed-point theorem when
`F` is continuous with linear growth, `G` is globally Lipschitz, `S` is a compact `C₀`-semigroup,
and `semiObsMatrix` converges to zero for some `θ ≥ 0`. -/
theorem exists_mutualControlMildSolution_semiObservability_avramescu
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a b k C_A a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A)
    {F G : X → X → X}
    (hF : Continuous (Function.uncurry F))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₁₃ : 0 ≤ a₁₃)
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hF_growth : ∀ x y : X, ‖F x y‖ ≤ a₁₁ * ‖x‖ + a₁₂ * ‖y‖ + a₁₃)
    (hG_lip : ∀ x x' y y' : X, ‖G x y - G x' y'‖ ≤ a₂₁ * ‖x - x'‖ + a₂₂ * ‖y - y'‖)
    (hS_compact : IsCompactSemigroup S)
    (hM_conv : ∃ θ ≥ 0, IsConvergentToZero (semiObsMatrix T C_A a k a₁₁ a₁₂ a₂₁ a₂₂ θ))
    (β : X) :
    ∃ x y : C(Set.Icc (0 : ℝ) T, X),
      IsMutualControlMildSolution S hT.le a b k F G x y ∧ y (iccZero hT.le) = β := by
  obtain ⟨θ, hθ, hconv⟩ := hM_conv
  obtain ⟨x, y, hsol, hy0, -⟩ :=
    exists_localized_and_unique_snd_semiObservability_avramescu S hT ha hb hk hθ hCA hF
      ha₁₁ ha₁₂ ha₁₃ ha₂₁ ha₂₂ hF_growth hG_lip hS_compact hconv β
  exact ⟨x, y, hsol, hy0⟩

end AvramescuExistence

end Papers.arxiv_2409_09805

end

end
