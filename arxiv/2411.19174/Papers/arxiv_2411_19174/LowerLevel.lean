module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerstin Schneider, Helene Krieg,
   Dimitri Nowak, and Karl-Heinz Küfer, "An Adaptive Three-Stage Algorithm For Solving
   Adjustable Min-Max-Regret Problems", arXiv:2411.19174 (v1),
   https://arxiv.org/abs/2411.19174.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19174.Defs
public import PaperLib.Dynamics.HybridSystem.BasicCondition

import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.ConstraintStability
import Mathlib.Analysis.Convex.Combination

/-!
# Continuity of the Lower-Level Optimal Value Mapping and Subproblem Equivalences

Formalization of the Section 2–3 lower-level parametric optimization properties, subproblem
equivalences, affinely adjustable worst-case cost baseline, Stage-2 vertex properties, and adaptive
three-stage execution trace existence for Kerstin Schneider, Helene Krieg, Dimitri Nowak, and
Karl-Heinz Küfer, *An Adaptive Three-Stage Algorithm For Solving Adjustable Min-Max-Regret
Problems* (`arXiv:2411.19174v1`).

## Mathematical content

- **Lower-level equivalence in `π`, joint max-regret, and worst-case cost baseline**:
  Equivalence between the lower-level problem in `π ∈ canonicalXPi N` and `optimalValue u`
  (`optimalValue_eq_sInf_canonicalXPi`); equivalence between the single-level joint maximization
  formulation of `P_{Max-Regret}` (`IsMaxRegretJointSol`) and simultaneous maximization of
  `regret π` and minimization of `f` (`isMaxRegretJointSol_iff_isMaxOn_and_isMinOn`,
  `isMaxRegretJointSol_U_iff`); and the affinely adjustable worst-case cost problem
  (`worstCaseCost`, `adjustableOptimalCost`, `IsAdjustableRobustOptimal`,
  `continuousOn_worstCaseCost`, `exists_isAdjustableRobustOptimal`,
  `worstCaseCost_le_and_maxRegret_le`).
- **Convex and polyhedral continuity of the lower-level feasible set**:
  For **any** compact convex set `X ⊆ ℝ^{n_x}` and interval box `U = [uMin, uMax]` with
  `F(u) ≠ ∅` on `U`, `lowerLevelFeasible` is continuous (`Dynamics.IsContinuousSetValuedOn`) on
  `U` (`isContinuousSetValuedOn_lowerLevelFeasible_of_convex`); when `X` is a polyhedron, it is
  also continuous via the Hoffman bound (`isContinuousSetValuedOn_lowerLevelFeasible_polyhedral`).
- **Continuity of the lower-level optimal value mapping (Lemma 3.3 / `\label{lem:f*_cont}`)**:
  Berge's maximum theorem (`continuousOn_sInf_of_isContinuousSetValuedOn`) yields
  `continuousOn_optimalValue_of_convex` (Lemma 3.3 for arbitrary compact convex `X`) and
  `continuousOn_optimalValue_polyhedral`.
- **Subproblem solvability, trace existence, and finite Stage-2 bound (Lemma 3.4 /
  `\label{lem:feasibility_interval}` & Section 3.2)**:
  Existence of Stage 1–3 subproblem solutions, extremal Stage-2 solutions in `UExtr`
  (`exists_isMaxInfeasibilitySol_extremal`), infinite adaptive three-stage traces from any compact
  or finite initial set (`exists_isThreeStageTrace`, `exists_isThreeStageTrace_of_finite`),
  Stage-3 entry within `≤ 3 ^ n_u` steps (`exists_stage3_within_three_pow`, and `≤ 2 ^ n_u` for
  extremal Stage-2 selections `exists_stage3_within_two_pow`), and semi-infinite
  equivalence on `UExtr` (`feasibleSet_eq_discretizedFeasibleSet_UExtr`).

## Main declarations

- `Papers.arxiv_2411_19174.continuousOn_sInf_of_isContinuousSetValuedOn`
- `AdjustableMinMaxRegretProblem.isContinuousSetValuedOn_lowerLevelFeasible_of_convex`
- `AdjustableMinMaxRegretProblem.continuousOn_optimalValue_of_convex`
- `AdjustableMinMaxRegretProblem.continuousOn_optimalValue`
- `AdjustableMinMaxRegretProblem.continuousOn_optimalValue_polyhedral`
- `AdjustableMinMaxRegretProblem.exists_isMaxInfeasibilitySol_extremal`
- `AdjustableMinMaxRegretProblem.exists_isMaxRegretSol`
- `AdjustableMinMaxRegretProblem.exists_isMaxRegretSol_of_convex`
- `AdjustableMinMaxRegretProblem.exists_isDiscretizedOptimal`
- `AdjustableMinMaxRegretProblem.exists_isDiscretizedOptimal_of_convex`
- `AdjustableMinMaxRegretProblem.exists_isGlobalOptimal`
- `AdjustableMinMaxRegretProblem.exists_isGlobalOptimal_of_convex`
- `AdjustableMinMaxRegretProblem.exists_stage3_within_three_pow`
- `AdjustableMinMaxRegretProblem.exists_stage3_within_two_pow`
- `AdjustableMinMaxRegretProblem.frequently_stage3`
- `AdjustableMinMaxRegretProblem.feasibleSet_eq_discretizedFeasibleSet_UExtr`
- `AdjustableMinMaxRegretProblem.optimalValue_eq_sInf_canonicalXPi`
- `AdjustableMinMaxRegretProblem.IsMaxRegretJointSol`
- `AdjustableMinMaxRegretProblem.isMaxRegretJointSol_iff_isMaxOn_and_isMinOn`
- `AdjustableMinMaxRegretProblem.isMaxRegretJointSol_U_iff`
- `AdjustableMinMaxRegretProblem.worstCaseCost`
- `AdjustableMinMaxRegretProblem.adjustableOptimalCost`
- `AdjustableMinMaxRegretProblem.IsAdjustableRobustOptimal`
- `AdjustableMinMaxRegretProblem.continuousOn_worstCaseCost`
- `AdjustableMinMaxRegretProblem.exists_isAdjustableRobustOptimal`
- `AdjustableMinMaxRegretProblem.worstCaseCost_le_and_maxRegret_le`
- `AdjustableMinMaxRegretProblem.exists_isThreeStageTrace`
- `AdjustableMinMaxRegretProblem.exists_isThreeStageTrace_of_finite`

## Source correspondence

- `main.tex`:
  - Section 2.1 (`\label{opt_problem:affine_adjustable}`, equation (7)) & Section 4.2:
    `worstCaseCost`,
    `adjustableOptimalCost`, `IsAdjustableRobustOptimal`, `continuousOn_worstCaseCost`,
    `exists_isAdjustableRobustOptimal`, `worstCaseCost_eq_adjustableOptimalCost`,
    `worstCaseCost_le_and_maxRegret_le`.
  - Section 2.2 (`\label{opt_problem:lower_level_in_pi}`, equation (8)):
    `optimalValue_eq_sInf_canonicalXPi`.
  - Section 3:
    `IsMaxRegretJointSol`, `isMaxRegretJointSol_iff_isMaxOn_and_isMinOn`,
    `isMaxRegretJointSol_U_iff`, `exists_isGlobalOptimal_of_convex`,
    `exists_isDiscretizedOptimal_of_convex`, `exists_isMaxRegretSol_of_convex`,
    `exists_isThreeStageTrace`, `exists_isThreeStageTrace_of_finite`.
  - Lemma 3.3: `continuousOn_optimalValue_of_convex`,
    `continuousOn_optimalValue`, `continuousOn_optimalValue_polyhedral`.
  - Lemma 3.4: `exists_isMaxInfeasibilitySol_extremal`,
    `card_infeasible_steps_le_three_pow`, `exists_stage3_within_three_pow`,
    `ncard_infeasible_steps_le`, `exists_stage3_within_two_pow`, `frequently_stage3`.
  - Section 3.2:
    `forall_isFeasibleAt_U_iff_UExtr`, `feasibleSet_eq_discretizedFeasibleSet_UExtr`.

## Formalization Notes

None (note: Lemma 3.3 states `X ⊂ ℝ^{n_x}` without repeating the standing assumption from
Section 2 that `X` is compact and convex; under compactness and convexity of `X`,
`continuousOn_optimalValue_of_convex` holds unconditionally without polyhedrality of `X`).
-/

@[expose] public section

namespace Papers.arxiv_2411_19174

open Set Metric Filter
open scoped Matrix Topology BigOperators

/-! ### 1. General Berge Maximum Theorem for Continuous Multifunctions -/

section BergeContinuity

/-- Parametric infimum continuity for set-valued maps: if `F : ι → Set α` is continuous on `U`,
nonempty-valued and contained in a compact set `X` on `U`, and `f : α → ℝ` is continuous on `X`,
then the optimal value function `u ↦ sInf (f '' F u)` is continuous on `U`. -/
theorem continuousOn_sInf_of_isContinuousSetValuedOn
    {ι α : Type*} [PseudoMetricSpace ι] [PseudoMetricSpace α]
    {F : ι → Set α} {U : Set ι} {X : Set α} {f : α → ℝ}
    (hX_comp : IsCompact X) (hf_cont : ContinuousOn f X)
    (hF_sub : ∀ u ∈ U, F u ⊆ X) (hF_ne : ∀ u ∈ U, (F u).Nonempty)
    (hF_cont : Dynamics.IsContinuousSetValuedOn F U) :
    ContinuousOn (fun u ↦ sInf (f '' F u)) U := by
  have hunif : UniformContinuousOn f X := hX_comp.uniformContinuousOn_of_continuous hf_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.continuousOn_iff]
  intro u₀ hu₀ ε hε
  obtain ⟨ν, hν_pos, hν⟩ := hunif (ε / 2) (half_pos hε)
  have husc := (hF_cont u₀ hu₀).1 ν hν_pos
  have hlsc :=
    (Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.mp (hF_cont u₀ hu₀).2)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := husc
  have hbdd_f : BddBelow (f '' X) := (hX_comp.image_of_continuousOn hf_cont).bddBelow
  have hbdd_u₀ : BddBelow (f '' F u₀) :=
    hbdd_f.mono (Set.image_mono (hF_sub u₀ hu₀))
  have hlsc_eps : ∃ δ₂ > 0, ∀ u ∈ U, dist u u₀ < δ₂ →
      sInf (f '' F u) < sInf (f '' F u₀) + ε := by
    obtain ⟨y₀, hy₀_mem, hy₀_lt⟩ :
        ∃ y₀ ∈ F u₀, f y₀ < sInf (f '' F u₀) + ε / 2 := by
      have hlt : sInf (f '' F u₀) < sInf (f '' F u₀) + ε / 2 := by linarith
      obtain ⟨_, ⟨y₀, hy₀_mem, rfl⟩, hy₀_lt⟩ :=
        (csInf_lt_iff hbdd_u₀ ((hF_ne u₀ hu₀).image f)).mp hlt
      exact ⟨y₀, hy₀_mem, hy₀_lt⟩
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hlsc y₀ hy₀_mem ν hν_pos
    refine ⟨δ₂, hδ₂_pos, fun u hu hdist ↦ ?_⟩
    obtain ⟨y, hy_mem, hy_dist⟩ := hδ₂ u hu hdist
    have hfy_sub : |f y - f y₀| < ε / 2 := by
      rw [← Real.dist_eq]
      exact hν y (hF_sub u hu hy_mem) y₀ (hF_sub u₀ hu₀ hy₀_mem) hy_dist
    have hinf_le : sInf (f '' F u) ≤ f y :=
      csInf_le (hbdd_f.mono (Set.image_mono (hF_sub u hu))) ⟨y, hy_mem, rfl⟩
    linarith [(abs_sub_lt_iff.mp hfy_sub).1]
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hlsc_eps
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun u hu hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  have h1 : dist u u₀ < δ₁ := hdist.trans_le (min_le_left δ₁ δ₂)
  have h2 : dist u u₀ < δ₂ := hdist.trans_le (min_le_right δ₁ δ₂)
  constructor
  · exact sub_lt_iff_lt_add'.mpr (hδ₂ u hu h2)
  · have hsub_thick : F u ⊆ Metric.thickening ν (F u₀) := hδ₁ u hu h1
    have hle_plus : sInf (f '' F u₀) - ε / 2 ≤ sInf (f '' F u) := by
      refine le_csInf ((hF_ne u hu).image f) ?_
      rintro _ ⟨y, hy_mem, rfl⟩
      obtain ⟨y₀, hy₀_mem, hy_dist⟩ := Metric.mem_thickening_iff.mp (hsub_thick hy_mem)
      have hfy_sub : |f y - f y₀| < ε / 2 := by
        rw [← Real.dist_eq]
        exact hν y (hF_sub u hu hy_mem) y₀ (hF_sub u₀ hu₀ hy₀_mem) hy_dist
      have hinf_le : sInf (f '' F u₀) ≤ f y₀ :=
        csInf_le hbdd_u₀ ⟨y₀, hy₀_mem, rfl⟩
      linarith [(abs_sub_lt_iff.mp hfy_sub).2]
    linarith

end BergeContinuity

/-! ### 2. Convex and Polyhedral Feasibility Continuity -/

namespace AdjustableMinMaxRegretProblem

variable {n_x n_u m : ℕ} (P : AdjustableMinMaxRegretProblem n_x n_u m)

/-- Continuity of the lower-level optimal value mapping `φ(u) = inf_{x ∈ F(u)} f(x)`
under compactness of `X`, continuity of `f`, nonemptiness of `F(u)`, and continuity of the
feasible-set mapping `u ↦ F(u)` on `U`. -/
theorem continuousOn_optimalValue
    (hX_comp : IsCompact P.X) (hf_cont : ContinuousOn P.f P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty)
    (hF_cont : Dynamics.IsContinuousSetValuedOn P.lowerLevelFeasible P.U) :
    ContinuousOn P.optimalValue P.U :=
  continuousOn_sInf_of_isContinuousSetValuedOn hX_comp hf_cont
    (fun _ _ _ hx ↦ hx.1) hF_ne hF_cont

private lemma isOuterSemicontinuousOn_lowerLevelFeasible
    (hX_comp : IsCompact P.X) :
    Dynamics.IsOuterSemicontinuousOn P.lowerLevelFeasible P.U := by
  intro u₀ _ xs ys y _ hxs hmem hys
  have hyX : y ∈ P.X :=
    hX_comp.isClosed.mem_of_tendsto hys (Eventually.of_forall fun n ↦ (hmem n).1)
  refine ⟨hyX, fun j ↦ ?_⟩
  have hlhs : Tendsto (fun n ↦ (P.A *ᵥ (ys n).ofLp) j) atTop (𝓝 ((P.A *ᵥ y.ofLp) j)) := by
    have hcont_Aj : Continuous (fun z : EuclideanSpace ℝ (Fin n_x) ↦
        ∑ i : Fin n_x, P.A j i * z i) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (PiLp.continuous_apply 2 _ i)
    exact hcont_Aj.continuousAt.tendsto.comp hys
  have hrhs : Tendsto (fun n ↦ P.rhs (xs n) j) atTop (𝓝 (P.rhs u₀ j)) :=
    (P.continuous_rhs_apply j).continuousAt.tendsto.comp hxs
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n ↦ (hmem n).2 j)

private noncomputable def boxFaceGap (uMin uMax : Fin n_u → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n_u)) (i : Fin n_u) : ℝ :=
  if u₀ i < uMax i then
    if uMin i < u₀ i then min (uMax i - u₀ i) (u₀ i - uMin i) else uMax i - u₀ i
  else if uMin i < u₀ i then u₀ i - uMin i else 1

private lemma boxFaceGap_pos (uMin uMax : Fin n_u → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n_u)) (i : Fin n_u) : 0 < boxFaceGap uMin uMax u₀ i := by
  dsimp only [boxFaceGap]; split_ifs with h1 h2 h3
  · exact lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
  · exact sub_pos.mpr h1
  · exact sub_pos.mpr h3
  · exact zero_lt_one

private lemma boxFaceGap_le_bounds {uMin uMax : Fin n_u → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n_u)} {i : Fin n_u} :
    (u₀ i < uMax i → boxFaceGap uMin uMax u₀ i ≤ uMax i - u₀ i) ∧
      (uMin i < u₀ i → boxFaceGap uMin uMax u₀ i ≤ u₀ i - uMin i) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩ <;> dsimp only [boxFaceGap]
  · by_cases h2 : uMin i < u₀ i <;> simp [h1, h2]
  · by_cases h1 : u₀ i < uMax i <;> simp [h1, h2]

private noncomputable def boxFaceMinGap (uMin uMax : Fin n_u → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin (n_u + 1) ↦ if h : k.1 < n_u then boxFaceGap uMin uMax u₀ ⟨k.1, h⟩ else 1)

private lemma boxFaceMinGap_pos (uMin uMax : Fin n_u → ℝ) (u₀ : EuclideanSpace ℝ (Fin n_u)) :
    0 < boxFaceMinGap uMin uMax u₀ := by
  dsimp only [boxFaceMinGap]; rw [Finset.lt_inf'_iff]; intro k _
  split_ifs with hk <;> [exact boxFaceGap_pos uMin uMax u₀ ⟨k.1, hk⟩; exact zero_lt_one]

private lemma boxFaceMinGap_le (uMin uMax : Fin n_u → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n_u)) (i : Fin n_u) :
    boxFaceMinGap uMin uMax u₀ ≤ boxFaceGap uMin uMax u₀ i := by
  dsimp only [boxFaceMinGap]
  calc Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin (n_u + 1) ↦ if h : k.1 < n_u then boxFaceGap uMin uMax u₀ ⟨k.1, h⟩ else 1)
      ≤ if h : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n_u + 1)).1 < n_u then
          boxFaceGap uMin uMax u₀ ⟨_, h⟩ else 1 := Finset.inf'_le _ (Finset.mem_univ _)
    _ = boxFaceGap uMin uMax u₀ i := by split_ifs with h <;> [rfl; exact absurd i.2 h]

private lemma box_face_combo_rhs {n_u m : ℕ} (P : AdjustableMinMaxRegretProblem n_x n_u m)
    {u₀ u : EuclideanSpace ℝ (Fin n_u)} {αPlus αMinus : Fin n_u → ℝ}
    {wPlus wMinus : Fin n_u → EuclideanSpace ℝ (Fin n_u)}
    (hu_decomp : (1 - ∑ i : Fin n_u, (αPlus i + αMinus i)) • u₀ +
      ∑ i : Fin n_u, (αPlus i • wPlus i + αMinus i • wMinus i) = u) (j : Fin m) :
    P.rhs u j = (1 - ∑ i : Fin n_u, (αPlus i + αMinus i)) * P.rhs u₀ j +
      ∑ i : Fin n_u, (αPlus i * P.rhs (wPlus i) j + αMinus i * P.rhs (wMinus i) j) := by
  let S : ℝ := ∑ i : Fin n_u, (αPlus i + αMinus i)
  have hsum_eval_u : ∀ k : Fin n_u,
      (∑ i : Fin n_u, (αPlus i • wPlus i + αMinus i • wMinus i)) k =
        ∑ i : Fin n_u, (αPlus i * wPlus i k + αMinus i * wMinus i k) := fun k ↦ by
    simp [Finset.sum_apply, smul_eq_mul]
  have hconst : P.bConst j = (1 - S) * P.bConst j +
      ∑ i : Fin n_u, (αPlus i * P.bConst j + αMinus i * P.bConst j) := by
    have hsum_c : ∑ i : Fin n_u, (αPlus i * P.bConst j + αMinus i * P.bConst j) =
        S * P.bConst j := by
      dsimp only [S]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_c]; ring
  have hk : ∀ k : Fin n_u, P.bLinear j k * u k = (1 - S) * (P.bLinear j k * u₀ k) +
      ∑ i : Fin n_u, (αPlus i * (P.bLinear j k * wPlus i k) +
        αMinus i * (P.bLinear j k * wMinus i k)) := fun k ↦ by
    have huk : u k = (1 - S) * u₀ k +
        ∑ i : Fin n_u, (αPlus i * wPlus i k + αMinus i * wMinus i k) := by
      rw [← hu_decomp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsum_eval_u k]
    rw [huk, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin : ∑ k : Fin n_u, P.bLinear j k * u k =
      (1 - S) * (∑ k : Fin n_u, P.bLinear j k * u₀ k) +
        ∑ i : Fin n_u, (αPlus i * (∑ k : Fin n_u, P.bLinear j k * wPlus i k) +
          αMinus i * (∑ k : Fin n_u, P.bLinear j k * wMinus i k)) := by
    simp_rw [hk]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_eq : ∑ i : Fin n_u, (αPlus i * P.bConst j + αMinus i * P.bConst j) +
      ∑ i : Fin n_u, (αPlus i * ∑ k : Fin n_u, P.bLinear j k * wPlus i k +
        αMinus i * ∑ k : Fin n_u, P.bLinear j k * wMinus i k) =
      ∑ i : Fin n_u, (αPlus i * P.rhs (wPlus i) j + αMinus i * P.rhs (wMinus i) j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [rhs_apply]; ring
  simp only [rhs_apply] at hsum_eq ⊢
  linarith

private lemma box_face_combo_feasible {n_x n_u m : ℕ}
    (P : AdjustableMinMaxRegretProblem n_x n_u m)
    (hX_conv : Convex ℝ P.X) {u₀ u : EuclideanSpace ℝ (Fin n_u)}
    {αPlus αMinus : Fin n_u → ℝ} {wPlus wMinus : Fin n_u → EuclideanSpace ℝ (Fin n_u)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {qPlus qMinus : Fin n_u → EuclideanSpace ℝ (Fin n_x)}
    (hx₀ : x₀ ∈ P.lowerLevelFeasible u₀)
    (hqPlus : ∀ i, qPlus i ∈ P.lowerLevelFeasible (wPlus i))
    (hqMinus : ∀ i, qMinus i ∈ P.lowerLevelFeasible (wMinus i))
    (hαPlus : ∀ i, 0 ≤ αPlus i) (hαMinus : ∀ i, 0 ≤ αMinus i)
    (h1S : 0 ≤ 1 - ∑ i : Fin n_u, (αPlus i + αMinus i))
    (hu_decomp : (1 - ∑ i : Fin n_u, (αPlus i + αMinus i)) • u₀ +
      ∑ i : Fin n_u, (αPlus i • wPlus i + αMinus i • wMinus i) = u) :
    ((1 - ∑ i : Fin n_u, (αPlus i + αMinus i)) • x₀ +
      ∑ i : Fin n_u, (αPlus i • qPlus i + αMinus i • qMinus i)) ∈ P.lowerLevelFeasible u := by
  let S : ℝ := ∑ i : Fin n_u, (αPlus i + αMinus i)
  let x : EuclideanSpace ℝ (Fin n_x) :=
    (1 - S) • x₀ + ∑ i : Fin n_u, (αPlus i • qPlus i + αMinus i • qMinus i)
  have hsum_eval_x : ∀ r : Fin n_x,
      (∑ i : Fin n_u, (αPlus i • qPlus i + αMinus i • qMinus i)) r =
        ∑ i : Fin n_u, (αPlus i * qPlus i r + αMinus i * qMinus i r) := fun r ↦ by
    simp [Finset.sum_apply, smul_eq_mul]
  have hx_X : x ∈ P.X := by
    let idxType := Unit ⊕ (Fin n_u ⊕ Fin n_u)
    let w : idxType → ℝ := fun idx ↦ match idx with
      | Sum.inl () => 1 - S
      | Sum.inr (Sum.inl i) => αPlus i
      | Sum.inr (Sum.inr i) => αMinus i
    let z : idxType → EuclideanSpace ℝ (Fin n_x) := fun idx ↦ match idx with
      | Sum.inl () => x₀
      | Sum.inr (Sum.inl i) => qPlus i
      | Sum.inr (Sum.inr i) => qMinus i
    have hw_nn : ∀ idx ∈ (Finset.univ : Finset idxType), 0 ≤ w idx := fun idx _ ↦ by
      rcases idx with ⟨⟩ | i | i
      · exact h1S
      · exact hαPlus i
      · exact hαMinus i
    have hw_sum : ∑ idx : idxType, w idx = 1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      dsimp only [w, S]; rw [← Finset.sum_add_distrib]; ring
    have hz_mem : ∀ idx ∈ (Finset.univ : Finset idxType), z idx ∈ P.X := by
      rintro (⟨⟩ | i | i) _
      · exact hx₀.1
      · exact (hqPlus i).1
      · exact (hqMinus i).1
    have hcomb := hX_conv.sum_mem hw_nn hw_sum hz_mem
    have heq : ∑ idx : idxType, w idx • z idx = x := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      dsimp only [w, z, x]; rw [← Finset.sum_add_distrib]
    rwa [heq] at hcomb
  refine ⟨hx_X, fun j ↦ ?_⟩
  have hAx : (P.A *ᵥ x.ofLp) j = (1 - S) * (P.A *ᵥ x₀.ofLp) j +
      ∑ i : Fin n_u, (αPlus i * (P.A *ᵥ (qPlus i).ofLp) j +
        αMinus i * (P.A *ᵥ (qMinus i).ofLp) j) := by
    change ∑ r : Fin n_x, P.A j r * x r = (1 - S) * (∑ r : Fin n_x, P.A j r * x₀ r) +
      ∑ i : Fin n_u, (αPlus i * (∑ r : Fin n_x, P.A j r * qPlus i r) +
        αMinus i * (∑ r : Fin n_x, P.A j r * qMinus i r))
    have h1 : ∀ r : Fin n_x, P.A j r * x r = (1 - S) * (P.A j r * x₀ r) +
        ∑ i : Fin n_u, (αPlus i * (P.A j r * qPlus i r) +
          αMinus i * (P.A j r * qMinus i r)) := fun r ↦ by
      have hxr : x r = (1 - S) * x₀ r +
          ∑ i : Fin n_u, (αPlus i * qPlus i r + αMinus i * qMinus i r) := by
        dsimp only [x]; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsum_eval_x r]
      rw [hxr, mul_add, Finset.mul_sum]; congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [h1]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hAx, box_face_combo_rhs P hu_decomp j]
  refine add_le_add (mul_le_mul_of_nonneg_left (hx₀.2 j) h1S) (Finset.sum_le_sum fun i _ ↦ ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left ((hqPlus i).2 j) (hαPlus i))
    (mul_le_mul_of_nonneg_left ((hqMinus i).2 j) (hαMinus i))

private lemma dist_box_face_combo_le {n_x n_u : ℕ}
    {αPlus αMinus : Fin n_u → ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {qPlus qMinus : Fin n_u → EuclideanSpace ℝ (Fin n_x)} {D θ ε : ℝ}
    (hαPlus : ∀ i, 0 ≤ αPlus i) (hαMinus : ∀ i, 0 ≤ αMinus i)
    (hα_sum : ∀ i, αPlus i + αMinus i ≤ θ)
    (hqPlus_dist : ∀ i, ‖qPlus i - x₀‖ ≤ D) (hqMinus_dist : ∀ i, ‖qMinus i - x₀‖ ≤ D)
    (hD_pos : 0 < D) (hθ : θ ≤ ε / (2 * ((n_u : ℝ) + 1) * D)) (hε : 0 < ε) :
    dist ((1 - ∑ i : Fin n_u, (αPlus i + αMinus i)) • x₀ +
      ∑ i : Fin n_u, (αPlus i • qPlus i + αMinus i • qMinus i)) x₀ < ε := by
  let S : ℝ := ∑ i : Fin n_u, (αPlus i + αMinus i)
  let x : EuclideanSpace ℝ (Fin n_x) :=
    (1 - S) • x₀ + ∑ i : Fin n_u, (αPlus i • qPlus i + αMinus i • qMinus i)
  have hS_le : S ≤ (n_u : ℝ) * θ :=
    (Finset.sum_le_sum fun i _ ↦ hα_sum i).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hdiff : x - x₀ = ∑ i : Fin n_u, (αPlus i • (qPlus i - x₀) + αMinus i • (qMinus i - x₀)) := by
    have hS_x₀ : S • x₀ = ∑ i : Fin n_u, (αPlus i • x₀ + αMinus i • x₀) := by
      dsimp only [S]; rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ ↦ add_smul (αPlus i) (αMinus i) x₀
    calc x - x₀ = (1 - S) • x₀ - x₀ +
          ∑ i : Fin n_u, (αPlus i • qPlus i + αMinus i • qMinus i) := by dsimp only [x]; abel
      _ = -∑ i : Fin n_u, (αPlus i • x₀ + αMinus i • x₀) +
          ∑ i : Fin n_u, (αPlus i • qPlus i + αMinus i • qMinus i) := by
          rw [sub_smul, one_smul, ← hS_x₀]; abel
      _ = ∑ i : Fin n_u, (αPlus i • (qPlus i - x₀) + αMinus i • (qMinus i - x₀)) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_sub, smul_sub]; abel
  rw [dist_eq_norm]
  calc ‖x - x₀‖ = ‖∑ i : Fin n_u, (αPlus i • (qPlus i - x₀) + αMinus i • (qMinus i - x₀))‖ := by
        rw [hdiff]
    _ ≤ ∑ i : Fin n_u, ‖αPlus i • (qPlus i - x₀) + αMinus i • (qMinus i - x₀)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n_u, (αPlus i * D + αMinus i * D) := Finset.sum_le_sum fun i _ ↦
        (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hαPlus i), Real.norm_of_nonneg (hαMinus i)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hqPlus_dist i) (hαPlus i))
            (mul_le_mul_of_nonneg_left (hqMinus_dist i) (hαMinus i)))
    _ = S * D := by
        dsimp only [S]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (add_mul _ _ _).symm
    _ ≤ ((n_u : ℝ) * θ) * D := mul_le_mul_of_nonneg_right hS_le hD_pos.le
    _ ≤ ((n_u : ℝ) * (ε / (2 * ((n_u : ℝ) + 1) * D))) * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg _)) hD_pos.le
    _ = ε * ((n_u : ℝ) / (2 * ((n_u : ℝ) + 1))) := by
        have hD_ne : D ≠ 0 := hD_pos.ne'
        field_simp
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
    _ = ε := mul_one ε

private lemma box_face_decomp {uMin uMax : Fin n_u → ℝ} {u₀ u : EuclideanSpace ℝ (Fin n_u)}
    (hu₀ : u₀ ∈ intervalUncertaintySet uMin uMax) (hu : u ∈ intervalUncertaintySet uMin uMax)
    {θ : ℝ} (hθ_pos : 0 < θ) (hdist : dist u u₀ < θ * boxFaceMinGap uMin uMax u₀) :
    let wPlus (i : Fin n_u) : EuclideanSpace ℝ (Fin n_u) :=
      (WithLp.equiv 2 (Fin n_u → ℝ)).symm (Function.update u₀.ofLp i (uMax i))
    let wMinus (i : Fin n_u) : EuclideanSpace ℝ (Fin n_u) :=
      (WithLp.equiv 2 (Fin n_u → ℝ)).symm (Function.update u₀.ofLp i (uMin i))
    let αPlus (i : Fin n_u) : ℝ :=
      if u₀ i < uMax i then max 0 (u i - u₀ i) / (uMax i - u₀ i) else 0
    let αMinus (i : Fin n_u) : ℝ :=
      if uMin i < u₀ i then max 0 (u₀ i - u i) / (u₀ i - uMin i) else 0
    (∀ i, wPlus i ∈ intervalUncertaintySet uMin uMax) ∧
      (∀ i, wMinus i ∈ intervalUncertaintySet uMin uMax) ∧
      (∀ i, 0 ≤ αPlus i) ∧ (∀ i, 0 ≤ αMinus i) ∧
      (∀ i, αPlus i + αMinus i ≤ θ) ∧
      (1 - ∑ i : Fin n_u, (αPlus i + αMinus i)) • u₀ +
        ∑ i : Fin n_u, (αPlus i • wPlus i + αMinus i • wMinus i) = u := by
  intro wPlus wMinus αPlus αMinus
  have hwP : ∀ i, wPlus i ∈ intervalUncertaintySet uMin uMax := fun i k ↦ by
    by_cases hk : k = i
    · subst hk; simp [wPlus, (hu₀ k).1.trans (hu₀ k).2]
    · simp [wPlus, hk, hu₀ k]
  have hwM : ∀ i, wMinus i ∈ intervalUncertaintySet uMin uMax := fun i k ↦ by
    by_cases hk : k = i
    · subst hk; simp [wMinus, (hu₀ k).1.trans (hu₀ k).2]
    · simp [wMinus, hk, hu₀ k]
  have hαP : ∀ i, 0 ≤ αPlus i := fun i ↦ by dsimp only [αPlus]; split_ifs <;> positivity
  have hαM : ∀ i, 0 ≤ αMinus i := fun i ↦ by dsimp only [αMinus]; split_ifs <;> positivity
  have hcoord : ∀ i, |u i - u₀ i| < θ * boxFaceMinGap uMin uMax u₀ := fun i ↦
    ((PiLp.norm_apply_le (u - u₀) i).trans_eq' (by simp [Real.norm_eq_abs])).trans_lt
      (by rwa [← dist_eq_norm])
  have hsum_le : ∀ i, αPlus i + αMinus i ≤ θ := fun i ↦ by
    have hci := (hcoord i).le
    have hgm := boxFaceMinGap_le uMin uMax u₀ i
    by_cases hge : u₀ i ≤ u i
    · have hm0 : αMinus i = 0 := by
        dsimp only [αMinus]; split_ifs <;> [rw [max_eq_left (by linarith), zero_div]; rfl]
      rw [hm0, add_zero]; dsimp only [αPlus]; split_ifs with hp
      · rw [max_eq_right (sub_nonneg.mpr hge), div_le_iff₀ (sub_pos.mpr hp)]
        have habs : u i - u₀ i = |u i - u₀ i| := (abs_of_nonneg (sub_nonneg.mpr hge)).symm
        calc u i - u₀ i = |u i - u₀ i| := habs
          _ ≤ θ * boxFaceMinGap uMin uMax u₀ := hci
          _ ≤ θ * boxFaceGap uMin uMax u₀ i := mul_le_mul_of_nonneg_left hgm hθ_pos.le
          _ ≤ θ * (uMax i - u₀ i) :=
              mul_le_mul_of_nonneg_left (boxFaceGap_le_bounds.1 hp) hθ_pos.le
      · exact hθ_pos.le
    · push Not at hge
      have hp0 : αPlus i = 0 := by
        dsimp only [αPlus]; split_ifs <;> [rw [max_eq_left (by linarith), zero_div]; rfl]
      rw [hp0, zero_add]; dsimp only [αMinus]; split_ifs with hm
      · rw [max_eq_right (sub_nonneg.mpr hge.le), div_le_iff₀ (sub_pos.mpr hm)]
        have habs : u₀ i - u i = |u i - u₀ i| := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge.le)]
        calc u₀ i - u i = |u i - u₀ i| := habs
          _ ≤ θ * boxFaceMinGap uMin uMax u₀ := hci
          _ ≤ θ * boxFaceGap uMin uMax u₀ i := mul_le_mul_of_nonneg_left hgm hθ_pos.le
          _ ≤ θ * (u₀ i - uMin i) :=
              mul_le_mul_of_nonneg_left (boxFaceGap_le_bounds.2 hm) hθ_pos.le
      · exact hθ_pos.le
  refine ⟨hwP, hwM, hαP, hαM, hsum_le, ?_⟩
  ext k
  have hsum_eval : (∑ i : Fin n_u, (αPlus i • wPlus i + αMinus i • wMinus i)) k =
      ∑ i : Fin n_u, (αPlus i * wPlus i k + αMinus i * wMinus i k) := by
    simp [Finset.sum_apply, smul_eq_mul]
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsum_eval]
  have hterm : ∀ i : Fin n_u, αPlus i * wPlus i k + αMinus i * wMinus i k =
      (αPlus i + αMinus i) * u₀ k +
        (if k = i then αPlus i * (uMax i - u₀ i) - αMinus i * (u₀ i - uMin i) else 0) := by
    intro i; by_cases hik : k = i
    · subst hik; simp [wPlus, wMinus]; ring
    · simp [wPlus, wMinus, hik]; ring
  simp_rw [hterm]
  have hsum_split : ∑ x : Fin n_u, ((αPlus x + αMinus x) * u₀ k +
      (if k = x then αPlus x * (uMax x - u₀ x) - αMinus x * (u₀ x - uMin x) else 0)) =
      (∑ x : Fin n_u, (αPlus x + αMinus x)) * u₀ k +
        (αPlus k * (uMax k - u₀ k) - αMinus k * (u₀ k - uMin k)) := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]; simp
  rw [hsum_split]
  have hdelta : αPlus k * (uMax k - u₀ k) - αMinus k * (u₀ k - uMin k) = u k - u₀ k := by
    by_cases hge : u₀ k ≤ u k
    · have hm0 : αMinus k = 0 := by
        dsimp only [αMinus]; split_ifs <;> [rw [max_eq_left (by linarith), zero_div]; rfl]
      rw [hm0, zero_mul, sub_zero]; dsimp only [αPlus]; split_ifs with hlt
      · rw [max_eq_right (sub_nonneg.mpr hge), div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      · have huk : u k = u₀ k := le_antisymm ((hu k).2.trans (not_lt.mp hlt)) hge
        rw [zero_mul, huk, sub_self]
    · push Not at hge
      have hp0 : αPlus k = 0 := by
        dsimp only [αPlus]; split_ifs <;> [rw [max_eq_left (by linarith), zero_div]; rfl]
      rw [hp0, zero_mul, zero_sub]; have hm : uMin k < u₀ k := (hu k).1.trans_lt hge
      have hite : αMinus k = max 0 (u₀ k - u k) / (u₀ k - uMin k) := by
        dsimp only [αMinus]; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h
      rw [hite, max_eq_right (sub_nonneg.mpr hge.le), div_mul_cancel₀ _ (sub_pos.mpr hm).ne']; ring
  rw [hdelta]; ring

/-- Unconditional convex continuity of `P.lowerLevelFeasible` on the box `P.U`:
for any compact convex set `P.X ⊆ ℝ^{n_x}` (not necessarily polyhedral) such that
`P.lowerLevelFeasible u` is nonempty for all `u ∈ P.U = [uMin, uMax]`, the multifunction
`P.lowerLevelFeasible` is continuous (`Dynamics.IsContinuousSetValuedOn`) on `P.U`. -/
theorem isContinuousSetValuedOn_lowerLevelFeasible_of_convex
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty) :
    Dynamics.IsContinuousSetValuedOn P.lowerLevelFeasible P.U := by
  have hosc := P.isOuterSemicontinuousOn_lowerLevelFeasible hX_comp
  have hbdd : ∀ u₀, Dynamics.IsLocallyBoundedSetValuedWithinAt P.lowerLevelFeasible P.U u₀ :=
    fun _ ↦ ⟨Set.univ, Filter.univ_mem,
      hX_comp.isBounded.subset (Set.iUnion₂_subset fun _ _ _ hx ↦ hx.1)⟩
  obtain ⟨R, hR⟩ := hX_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n_x))
  let D : ℝ := 2 * max 1 R
  have hD_pos : 0 < D := by positivity
  have hdist_X : ∀ x ∈ P.X, ∀ y ∈ P.X, ‖x - y‖ ≤ D := fun x hx y hy ↦ by
    have hx0 : ‖x‖ ≤ max 1 R :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx : ‖x‖ ≤ R).trans
        (le_max_right 1 R)
    have hy0 : ‖y‖ ≤ max 1 R :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy : ‖y‖ ≤ R).trans
        (le_max_right 1 R)
    exact (norm_sub_le x y).trans (by dsimp [D]; linarith)
  intro u₀ hu₀
  refine ⟨(hosc u₀ hu₀).isUpperSemicontinuousSetValuedWithinAt (hbdd u₀), ?_⟩
  rw [Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric]
  intro x₀ hx₀ ε hε
  let wPlus (i : Fin n_u) : EuclideanSpace ℝ (Fin n_u) :=
    (WithLp.equiv 2 (Fin n_u → ℝ)).symm (Function.update u₀.ofLp i (P.uMax i))
  let wMinus (i : Fin n_u) : EuclideanSpace ℝ (Fin n_u) :=
    (WithLp.equiv 2 (Fin n_u → ℝ)).symm (Function.update u₀.ofLp i (P.uMin i))
  have hw_mem : ∀ i, wPlus i ∈ P.U ∧ wMinus i ∈ P.U := fun i ↦ by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> by_cases hk : k = i
    · subst hk; simp [wPlus, (hu₀ k).1.trans (hu₀ k).2]
    · simp [wPlus, hk, hu₀ k]
    · subst hk; simp [wMinus, (hu₀ k).1.trans (hu₀ k).2]
    · simp [wMinus, hk, hu₀ k]
  choose qPlus hqPlus using fun i ↦ hF_ne (wPlus i) (hw_mem i).1
  choose qMinus hqMinus using fun i ↦ hF_ne (wMinus i) (hw_mem i).2
  let θ : ℝ := min (1 / (2 * ((n_u : ℝ) + 1))) (ε / (2 * ((n_u : ℝ) + 1) * D))
  have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
  refine ⟨θ * boxFaceMinGap P.uMin P.uMax u₀,
    mul_pos hθ_pos (boxFaceMinGap_pos P.uMin P.uMax u₀), fun u hu hdist ↦ ?_⟩
  obtain ⟨_, _, hαP, hαM, hsum_le, hu_decomp⟩ := box_face_decomp hu₀ hu hθ_pos hdist
  have hS_le : ∑ i : Fin n_u, ((if u₀ i < P.uMax i then max 0 (u i - u₀ i) / (P.uMax i - u₀ i)
      else 0) + (if P.uMin i < u₀ i then max 0 (u₀ i - u i) / (u₀ i - P.uMin i) else 0)) ≤ 1 := by
    have hS_θ : ∑ i : Fin n_u, ((if u₀ i < P.uMax i then max 0 (u i - u₀ i) / (P.uMax i - u₀ i)
        else 0) + (if P.uMin i < u₀ i then max 0 (u₀ i - u i) / (u₀ i - P.uMin i) else 0)) ≤
        (n_u : ℝ) * θ :=
      (Finset.sum_le_sum fun i _ ↦ hsum_le i).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    have hn1 : 0 < 2 * ((n_u : ℝ) + 1) := by positivity
    calc _ ≤ (n_u : ℝ) * (1 / (2 * ((n_u : ℝ) + 1))) :=
          hS_θ.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
      _ ≤ ((n_u : ℝ) + 1) / (2 * ((n_u : ℝ) + 1)) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hn1.le
      _ ≤ 1 := by rw [div_le_one hn1]; linarith
  exact ⟨_, box_face_combo_feasible P hX_conv hx₀ hqPlus hqMinus hαP hαM
    (sub_nonneg.mpr hS_le) hu_decomp,
    dist_box_face_combo_le hαP hαM hsum_le (fun i ↦ hdist_X _ (hqPlus i).1 _ hx₀.1)
      (fun i ↦ hdist_X _ (hqMinus i).1 _ hx₀.1) hD_pos (min_le_right _ _) hε⟩

/-- Continuity of the lower-level optimal value mapping `P.optimalValue` on `P.U` whenever
`P.X` is compact and convex, `P.f` is continuous on `P.X`, and `P.lowerLevelFeasible u` is
nonempty for all `u ∈ P.U`. -/
theorem continuousOn_optimalValue_of_convex
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X) (hf_cont : ContinuousOn P.f P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty) :
    ContinuousOn P.optimalValue P.U :=
  P.continuousOn_optimalValue hX_comp hf_cont hF_ne
    (P.isContinuousSetValuedOn_lowerLevelFeasible_of_convex hX_comp hX_conv hF_ne)

/-- Unconditional polyhedral continuity of `u ↦ P.lowerLevelFeasible u` on `P.U`:
whenever `P.X` is a polyhedron `{x | ∀ k : Fin mX, (AX *ᵥ x.ofLp) k ≤ bX k}`, `P.lowerLevelFeasible`
is a continuous set-valued map (`Dynamics.IsContinuousSetValuedOn`) on `P.U` whenever
`∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty`. -/
theorem isContinuousSetValuedOn_lowerLevelFeasible_polyhedral
    {mX : ℕ} (AX : Matrix (Fin mX) (Fin n_x) ℝ) (bX : Fin mX → ℝ)
    (hX_poly : P.X = {x | ∀ k : Fin mX, (AX *ᵥ x.ofLp) k ≤ bX k})
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty) :
    Dynamics.IsContinuousSetValuedOn P.lowerLevelFeasible P.U := by
  let A_full : Matrix (Fin mX ⊕ Fin m) (Fin n_x) ℝ :=
    Matrix.of fun idx i ↦ match idx with
      | Sum.inl k => AX k i
      | Sum.inr j => P.A j i
  let rhs_full : EuclideanSpace ℝ (Fin n_u) → (Fin mX ⊕ Fin m → ℝ) := fun u idx ↦
    match idx with
    | Sum.inl k => bX k
    | Sum.inr j => P.rhs u j
  have hpoly_eq : ∀ u, (WithLp.equiv 2 (Fin n_x → ℝ)) '' P.lowerLevelFeasible u =
      A_full.halfspacePolyhedron (rhs_full u) := by
    intro u; ext y; simp only [Set.mem_image, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    constructor
    · rintro ⟨x, hx, rfl⟩ idx
      have hx_mem := P.mem_lowerLevelFeasible_iff.mp hx
      have hxX : ∀ k, (AX *ᵥ x.ofLp) k ≤ bX k := by simpa [hX_poly] using hx_mem.1
      cases idx with
      | inl k => simpa [A_full, rhs_full, Matrix.mulVec, dotProduct] using hxX k
      | inr j => simpa [A_full, rhs_full, Matrix.mulVec, dotProduct] using hx_mem.2 j
    · intro hy; refine ⟨(WithLp.equiv 2 (Fin n_x → ℝ)).symm y, ?_, rfl⟩
      rw [P.mem_lowerLevelFeasible_iff, hX_poly]; refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
      · simpa [A_full, rhs_full, Matrix.mulVec, dotProduct] using hy (Sum.inl k)
      · simpa [A_full, rhs_full, Matrix.mulVec, dotProduct] using hy (Sum.inr j)
  have hrhs_cont : Continuous rhs_full := continuous_pi fun idx ↦ match idx with
    | Sum.inl _ => continuous_const | Sum.inr j => P.continuous_rhs_apply j
  have hdom : ∀ u ∈ P.U, rhs_full u ∈ {η | (A_full.halfspacePolyhedron η).Nonempty} := by
    intro u hu; obtain ⟨x, hx⟩ := hF_ne u hu
    refine ⟨x.ofLp, ?_⟩; rw [← hpoly_eq u]; exact ⟨x, hx, rfl⟩
  have hcomp := fun u hu ↦
    (PaperLib.Optimization.isContinuousSetValuedOn_halfspacePolyhedron A_full (rhs_full u)
      (hdom u hu)).comp_continuousWithinAt hrhs_cont.continuousWithinAt (fun v hv ↦ hdom v hv)
  let eL := WithLp.linearEquiv 2 ℝ (Fin n_x → ℝ)
  let C₂ : ℝ := max 1 ‖eL.symm.toContinuousLinearMap‖
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hC₂ : ∀ x y : Fin n_x → ℝ, dist (eL.symm x) (eL.symm y) ≤ C₂ * dist x y := fun x y ↦
    (eL.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) dist_nonneg)
  intro u₀ hu₀; have hcont_u₀ := hcomp u₀ hu₀
  have hdist_lt : ∀ {ν : ℝ}, 0 < ν → ∀ {x y : EuclideanSpace ℝ (Fin n_x)},
      dist (eL x) (eL y) < ν / C₂ → dist x y < ν := fun {ν} hν {x y} hxy ↦
    calc dist x y = dist (eL.symm (eL x)) (eL.symm (eL y)) := by simp [eL]
      _ ≤ C₂ * dist (eL x) (eL y) := hC₂ (eL x) (eL y)
      _ < C₂ * (ν / C₂) := mul_lt_mul_of_pos_left hxy hC₂_pos
      _ = ν := mul_div_cancel₀ _ hC₂_pos.ne'
  constructor
  · intro ν hν; obtain ⟨δ, hδ, hδ_prop⟩ := hcont_u₀.1 (ν / C₂) (div_pos hν hC₂_pos)
    refine ⟨δ, hδ, fun u hu hdist x hx ↦ ?_⟩
    have hmem : eL x ∈ A_full.halfspacePolyhedron (rhs_full u) := by
      rw [← hpoly_eq u]; exact ⟨x, hx, rfl⟩
    obtain ⟨y₀, hy₀, hdy⟩ := Metric.mem_thickening_iff.mp (hδ_prop u hu hdist hmem)
    dsimp only at hy₀; rw [← hpoly_eq u₀] at hy₀; rcases hy₀ with ⟨x₀, hx₀, rfl⟩
    exact Metric.mem_thickening_iff.mpr ⟨x₀, hx₀, hdist_lt hν hdy⟩
  · rw [Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric]; intro x₀ hx₀ ν hν
    have hx₀_img : eL x₀ ∈ A_full.halfspacePolyhedron (rhs_full u₀) := by
      rw [← hpoly_eq u₀]; exact ⟨x₀, hx₀, rfl⟩
    obtain ⟨δ, hδ, hδ_prop⟩ := (Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.mp
      hcont_u₀.2) (eL x₀) hx₀_img (ν / C₂) (div_pos hν hC₂_pos)
    refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩; obtain ⟨y, hy, hdy⟩ := hδ_prop u hu hdist
    rw [← hpoly_eq u] at hy; rcases hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, hdist_lt hν hdy⟩

/-- When `X` is a compact polyhedron `{x | ∀ k, (AX *ᵥ x.ofLp) k ≤ bX k}`, `f` is continuous on `X`,
and `F(u) ≠ ∅` for all `u ∈ U`, the lower-level optimal value function `φ(u) = min_{x ∈ F(u)} f(x)`
is continuous on `U`. -/
theorem continuousOn_optimalValue_polyhedral
    {mX : ℕ} (AX : Matrix (Fin mX) (Fin n_x) ℝ) (bX : Fin mX → ℝ)
    (hX_poly : P.X = {x | ∀ k : Fin mX, (AX *ᵥ x.ofLp) k ≤ bX k})
    (hX_comp : IsCompact P.X) (hf_cont : ContinuousOn P.f P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty) :
    ContinuousOn P.optimalValue P.U :=
  P.continuousOn_optimalValue hX_comp hf_cont hF_ne
    (P.isContinuousSetValuedOn_lowerLevelFeasible_polyhedral AX bX hX_poly hF_ne)

/-- Continuity of the regret function `(π, u) ↦ P.regret π u` on `P.XPi ×ˢ P.U`. -/
theorem continuousOn_regret
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U) :
    ContinuousOn (Function.uncurry P.regret) (P.XPi ×ˢ P.U) := by
  have h1 : ContinuousOn (Function.uncurry P.objectiveInPi) (P.XPi ×ˢ P.U) :=
    P.continuousOn_objectiveInPi hf_cont hmap
  have h2 : ContinuousOn (fun p : AffineDecisionRule n_x n_u × EuclideanSpace ℝ (Fin n_u) ↦
      P.optimalValue p.2) (P.XPi ×ˢ P.U) :=
    hphi_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  exact h1.sub h2

/-- Continuity of `u ↦ P.regret π u` on `P.U` for any fixed `π ∈ P.XPi`. -/
theorem continuousOn_regret_right {π : AffineDecisionRule n_x n_u} (hπ : π ∈ P.XPi)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U) :
    ContinuousOn (P.regret π) P.U :=
  (P.continuousOn_regret hf_cont hmap hphi_cont).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hu ↦ ⟨hπ, hu⟩)

end AdjustableMinMaxRegretProblem

/-! ### 3. Extremal Scenarios, Subproblem Solvability, and Finite Stage-2 Bound -/

namespace AdjustableMinMaxRegretProblem

variable {n_x n_u m : ℕ} (P : AdjustableMinMaxRegretProblem n_x n_u m)

private lemma constraintResidual_coeff (π : AffineDecisionRule n_x n_u) (j : Fin m) :
    ∃ (c : ℝ) (a : Fin n_u → ℝ), ∀ u : EuclideanSpace ℝ (Fin n_u),
      P.constraintResidual π u j = c + ∑ i : Fin n_u, a i * u i := by
  refine ⟨(∑ r : Fin n_x, P.A j r * π.constPart r) - P.bConst j,
    fun i ↦ (∑ r : Fin n_x, P.A j r * π.linearPart r i) - P.bLinear j i, fun w ↦ ?_⟩
  simp only [constraintResidual_apply, Matrix.mulVec, dotProduct, AffineDecisionRule.eval_apply,
    rhs_apply]
  have hsum1 : ∑ r : Fin n_x,
        P.A j r * (π.constPart r + ∑ i : Fin n_u, π.linearPart r i * w i) =
      ∑ r : Fin n_x, P.A j r * π.constPart r +
        ∑ r : Fin n_x, ∑ i : Fin n_u, P.A j r * π.linearPart r i * w i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hsum2 : ∑ r : Fin n_x, ∑ i : Fin n_u, P.A j r * π.linearPart r i * w i =
      ∑ i : Fin n_u, (∑ r : Fin n_x, P.A j r * π.linearPart r i) * w i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul]
  have hsum3 : ∑ i : Fin n_u,
        ((∑ r : Fin n_x, P.A j r * π.linearPart r i) - P.bLinear j i) * w i =
      ∑ i : Fin n_u, (∑ r : Fin n_x, P.A j r * π.linearPart r i) * w i -
        ∑ i : Fin n_u, P.bLinear j i * w i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _
  rw [hsum1, hsum2, hsum3]
  ring

private lemma constraintResidual_le_of_forall_UExtr (π : AffineDecisionRule n_x n_u)
    (j : Fin m) (t : ℝ) (hext : ∀ w ∈ P.UExtr, P.constraintResidual π w j ≤ t)
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ P.U) :
    P.constraintResidual π u j ≤ t := by
  obtain ⟨c, a, hval⟩ := P.constraintResidual_coeff π j
  rw [hval u]
  exact affine_le_of_forall_extremalScenarios a c t
    (fun w hw ↦ by rw [← hval w]; exact hext w hw) hu

/-- Semi-infinite equivalence on `UExtr`: a decision rule `π` satisfies `A^π(u) π ≤ b(u)` for all
`u ∈ U` if and only if it satisfies the finitely many constraints `A^π(u) π ≤ b(u)` for all
`u ∈ U^{extr}`. -/
theorem forall_isFeasibleAt_U_iff_UExtr (π : AffineDecisionRule n_x n_u) :
    (∀ u ∈ P.U, P.IsFeasibleAt π u) ↔ (∀ v ∈ P.UExtr, P.IsFeasibleAt π v) :=
  ⟨fun h v hv ↦ h v hv.1, fun hext _ hu ↦ P.isFeasibleAt_iff_residual.mpr fun j ↦
    P.constraintResidual_le_of_forall_UExtr π j 0
      (fun v hv ↦ (P.isFeasibleAt_iff_residual.mp (hext v hv)) j) hu⟩

/-- Exact identity `P.feasibleSet = P.discretizedFeasibleSet P.UExtr`. -/
theorem feasibleSet_eq_discretizedFeasibleSet_UExtr :
    P.feasibleSet = P.discretizedFeasibleSet P.UExtr := by
  ext π
  simp only [mem_feasibleSet_iff, mem_discretizedFeasibleSet_iff]
  exact and_congr_right fun _ ↦ P.forall_isFeasibleAt_U_iff_UExtr π

/-- Vertex attainment for max-infeasibility: when `uMin ≤ uMax`, the Stage 2 max-infeasibility
problem `P_{Max-Infeasibility}(π, U)` always admits an optimal solution `u* ∈ U^{extr}` in the
finite set of extremal scenarios. -/
theorem exists_isMaxInfeasibilitySol_extremal (hle : P.uMin ≤ P.uMax)
    (π : AffineDecisionRule n_x n_u) :
    ∃ u ∈ P.UExtr, P.IsMaxInfeasibilitySol π u := by
  by_cases hm : 0 < m
  · have hne : (extremalScenariosFinset P.uMin P.uMax).Nonempty := by
      obtain ⟨v, hv⟩ := extremalScenarios_nonempty hle
      exact ⟨v, mem_extremalScenariosFinset_iff.mpr hv⟩
    obtain ⟨u, hu_fin, hu_max⟩ :=
      Finset.exists_max_image (extremalScenariosFinset P.uMin P.uMax)
        (P.maxConstraintViolation π) hne
    have hu_ext : u ∈ P.UExtr := mem_extremalScenariosFinset_iff.mp hu_fin
    refine ⟨u, hu_ext, hu_ext.1, fun v hv ↦ ?_⟩
    change P.maxConstraintViolation π v ≤ P.maxConstraintViolation π u
    by_cases hv_le : P.maxConstraintViolation π v ≤ P.maxConstraintViolation π u
    · exact hv_le
    · exfalso
      let t := P.maxConstraintViolation π u
      have hnot : ¬ (∀ j : Fin m, P.constraintResidual π v j ≤ t) :=
        fun hall ↦ hv_le ((P.maxConstraintViolation_le_iff hm).mpr hall)
      push Not at hnot
      obtain ⟨j, hj⟩ := hnot
      have hext_j : ∀ w ∈ P.UExtr, P.constraintResidual π w j ≤ t := fun w hw ↦
        (P.constraintResidual_le_maxConstraintViolation π w j).trans
          (hu_max w (mem_extremalScenariosFinset_iff.mpr hw))
      exact hj.not_ge (P.constraintResidual_le_of_forall_UExtr π j t hext_j hv)
  · obtain ⟨u, hu⟩ := extremalScenarios_nonempty hle
    refine ⟨u, hu, hu.1, fun v _ ↦ ?_⟩
    change P.maxConstraintViolation π v ≤ P.maxConstraintViolation π u
    rw [P.maxConstraintViolation_of_not_pos hm, P.maxConstraintViolation_of_not_pos hm]

/-- Existence of a Stage 3 max-regret solution `u ∈ P.U` when `P.uMin ≤ P.uMax` and
`P.regret π` is continuous on `P.U`. -/
theorem exists_isMaxRegretSol (hle : P.uMin ≤ P.uMax) {π : AffineDecisionRule n_x n_u}
    (hreg : ContinuousOn (P.regret π) P.U) :
    ∃ u, P.IsMaxRegretSol π u :=
  (isCompact_intervalUncertaintySet P.uMin P.uMax).exists_isMaxOn
    (intervalUncertaintySet_nonempty hle) hreg

/-- Existence of a Stage 3 max-regret solution `u ∈ P.U` for `π ∈ P.XPi` whenever `P.uMin ≤ P.uMax`,
`P.X` is compact and convex, `P.f` is continuous on `P.X`, `P.XPi` maps `P.U` into `P.X`, and
`P.lowerLevelFeasible` is nonempty on `P.U`. -/
theorem exists_isMaxRegretSol_of_convex (hle : P.uMin ≤ P.uMax)
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π' ∈ P.XPi, ∀ u ∈ P.U, π'.eval u ∈ P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty)
    {π : AffineDecisionRule n_x n_u} (hπ : π ∈ P.XPi) :
    ∃ u, P.IsMaxRegretSol π u :=
  P.exists_isMaxRegretSol hle
    (P.continuousOn_regret_right hπ hf_cont hmap
      (P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne))

private lemma continuousOn_sSup_of_continuousOn_prod
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} (hU_ne : Udot.Nonempty) (hU_comp : IsCompact Udot)
    (hXPi_comp : IsCompact P.XPi)
    {g : AffineDecisionRule n_x n_u → EuclideanSpace ℝ (Fin n_u) → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (P.XPi ×ˢ Udot)) :
    ContinuousOn (fun π ↦ sSup (g π '' Udot)) P.XPi := by
  have hunif : UniformContinuousOn (Function.uncurry g) (P.XPi ×ˢ Udot) :=
    (hXPi_comp.prod hU_comp).uniformContinuousOn_of_continuous hg_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.continuousOn_iff]
  intro π₀ hπ₀ ε hε
  obtain ⟨δ, hδ, hball⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun π hπ hdist ↦ ?_⟩
  have hbdd : ∀ π' ∈ P.XPi, BddAbove (g π' '' Udot) := fun π' hπ' ↦
    (hU_comp.image_of_continuousOn
      (hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hu ↦ ⟨hπ', hu⟩)).bddAbove
  have hstep : ∀ {π₁ π₂ : AffineDecisionRule n_x n_u},
      π₁ ∈ P.XPi → π₂ ∈ P.XPi → dist π₁ π₂ < δ →
      sSup (g π₁ '' Udot) - sSup (g π₂ '' Udot) ≤ ε / 2 := by
    intro π₁ π₂ hπ₁ hπ₂ hd
    rw [sub_le_iff_le_add]
    refine csSup_le (hU_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hprod : dist (π₁, u) (π₂, u) < δ := by
      simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hd
    have hdiff : g π₁ u - g π₂ u < ε / 2 := (abs_sub_lt_iff.mp (by
      rw [← Real.dist_eq]
      exact hball (π₁, u) ⟨hπ₁, hu⟩ (π₂, u) ⟨hπ₂, hu⟩ hprod)).1
    have hsup : g π₂ u ≤ sSup (g π₂ '' Udot) := le_csSup (hbdd π₂ hπ₂) ⟨u, hu, rfl⟩
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith [hstep hπ hπ₀ hdist],
    by linarith [hstep hπ₀ hπ (dist_comm π π₀ ▸ hdist)]⟩

/-- Continuity of `π ↦ P.discretizedMaxRegret Udot π` on `P.XPi` when `Udot ⊆ P.U` is nonempty
and compact (e.g. closed or finite) and `P.regret` is jointly continuous on `P.XPi ×ˢ P.U`. -/
theorem continuousOn_discretizedMaxRegret
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} (hU_ne : Udot.Nonempty) (hU_comp : IsCompact Udot)
    (hU_sub : Udot ⊆ P.U) (hXPi_comp : IsCompact P.XPi)
    (hreg_cont : ContinuousOn (Function.uncurry P.regret) (P.XPi ×ˢ P.U)) :
    ContinuousOn (P.discretizedMaxRegret Udot) P.XPi := by
  have heq : P.discretizedMaxRegret Udot = fun π ↦ sSup (P.regret π '' Udot) :=
    funext fun π ↦ P.discretizedMaxRegret_def Udot π
  rw [heq]
  exact P.continuousOn_sSup_of_continuousOn_prod hU_ne hU_comp hXPi_comp
    (hreg_cont.mono (Set.prod_mono Subset.rfl hU_sub))

/-- Continuity of `π ↦ P.maxRegret π` on `P.XPi`. -/
theorem continuousOn_maxRegret (hle : P.uMin ≤ P.uMax) (hXPi_comp : IsCompact P.XPi)
    (hreg_cont : ContinuousOn (Function.uncurry P.regret) (P.XPi ×ˢ P.U)) :
    ContinuousOn P.maxRegret P.XPi :=
  P.continuousOn_discretizedMaxRegret (intervalUncertaintySet_nonempty hle)
    (isCompact_intervalUncertaintySet P.uMin P.uMax) Subset.rfl hXPi_comp hreg_cont

/-- Compactness of `P.discretizedFeasibleSet Udot` when `P.XPi` is compact. -/
theorem isCompact_discretizedFeasibleSet (hXPi_comp : IsCompact P.XPi)
    (Udot : Set (EuclideanSpace ℝ (Fin n_u))) :
    IsCompact (P.discretizedFeasibleSet Udot) := by
  have heq : P.discretizedFeasibleSet Udot =
      P.XPi ∩ ⋂ u ∈ Udot, ⋂ j : Fin m, {π | P.constraintResidual π u j ≤ 0} := by
    ext π
    simp [mem_discretizedFeasibleSet_iff]
  rw [heq]
  refine hXPi_comp.inter_right ?_
  refine isClosed_biInter fun u _ ↦ isClosed_iInter fun j ↦ ?_
  exact isClosed_le ((P.continuous_constraintResidual j).comp
    (continuous_id.prodMk continuous_const)) continuous_const

/-- Compactness of the full semi-infinite feasible set `P.feasibleSet` when `P.XPi` is compact. -/
theorem isCompact_feasibleSet (hXPi_comp : IsCompact P.XPi) :
    IsCompact P.feasibleSet :=
  P.isCompact_discretizedFeasibleSet hXPi_comp P.U

/-- Existence of a Stage 1 discretized optimal solution `π* ∈ F(Udot)` whenever `P.XPi` and
`Udot` are compact (`Udot` nonempty and `⊆ P.U`), `P.discretizedFeasibleSet Udot` is nonempty,
and `P.regret` is jointly continuous on `P.XPi ×ˢ P.U`. -/
theorem exists_isDiscretizedOptimal
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} (hU_ne : Udot.Nonempty) (hU_comp : IsCompact Udot)
    (hU_sub : Udot ⊆ P.U) (hXPi_comp : IsCompact P.XPi)
    (hne : (P.discretizedFeasibleSet Udot).Nonempty)
    (hreg_cont : ContinuousOn (Function.uncurry P.regret) (P.XPi ×ˢ P.U)) :
    ∃ π, P.IsDiscretizedOptimal Udot π := by
  have hcomp := P.isCompact_discretizedFeasibleSet hXPi_comp Udot
  have hcont := (P.continuousOn_discretizedMaxRegret hU_ne hU_comp hU_sub hXPi_comp hreg_cont).mono
    (fun π (hπ : π ∈ P.discretizedFeasibleSet Udot) ↦ hπ.1)
  obtain ⟨π, hπ_mem, hπ_min⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨π, hπ_mem, hπ_min⟩

/-- Existence of a Stage 1 discretized optimal solution `π* ∈ F(Udot)` when `Udot ⊆ P.U` is
nonempty and compact, `P.X` is compact and convex, `P.XPi` is compact and maps `P.U` into `P.X`,
`P.f` is continuous on `P.X`, `P.lowerLevelFeasible` is nonempty on `P.U`, and
`P.discretizedFeasibleSet Udot` is nonempty. -/
theorem exists_isDiscretizedOptimal_of_convex
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} (hU_ne : Udot.Nonempty) (hU_comp : IsCompact Udot)
    (hU_sub : Udot ⊆ P.U) (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hXPi_comp : IsCompact P.XPi) (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty)
    (hne : (P.discretizedFeasibleSet Udot).Nonempty) :
    ∃ π, P.IsDiscretizedOptimal Udot π :=
  P.exists_isDiscretizedOptimal hU_ne hU_comp hU_sub hXPi_comp hne
    (P.continuousOn_regret hf_cont hmap
      (P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne))

/-- Existence of a global optimal solution `π* ∈ F^*` of `P_{Min-Max-Regret}` when
`P.uMin ≤ P.uMax`, `P.XPi` is compact, `P.feasibleSet` is nonempty, and `P.regret` is jointly
continuous on `P.XPi ×ˢ P.U`. -/
theorem exists_isGlobalOptimal (hle : P.uMin ≤ P.uMax) (hXPi_comp : IsCompact P.XPi)
    (hne : P.feasibleSet.Nonempty)
    (hreg_cont : ContinuousOn (Function.uncurry P.regret) (P.XPi ×ˢ P.U)) :
    ∃ π, P.IsGlobalOptimal π :=
  P.exists_isDiscretizedOptimal (intervalUncertaintySet_nonempty hle)
    (isCompact_intervalUncertaintySet P.uMin P.uMax) Subset.rfl hXPi_comp hne hreg_cont

/-- Existence of a global optimal solution `π* ∈ F^*` of `P_{Min-Max-Regret}` when
`P.uMin ≤ P.uMax`, `P.X` is compact and convex, `P.XPi` is compact and maps `P.U` into `P.X`,
`P.f` is continuous on `P.X`, and `P.feasibleSet` is nonempty (discharging continuity of
`P.optimalValue` and `P.regret` automatically). -/
theorem exists_isGlobalOptimal_of_convex
    (hle : P.uMin ≤ P.uMax) (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hXPi_comp : IsCompact P.XPi) (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X) (hne : P.feasibleSet.Nonempty) :
    ∃ π, P.IsGlobalOptimal π := by
  have hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty := by
    obtain ⟨π₀, hπ₀⟩ := hne
    rcases P.mem_feasibleSet_iff.mp hπ₀ with ⟨hπ₀_XPi, hπ₀_feas⟩
    exact fun u hu ↦ ⟨π₀.eval u, P.eval_mem_lowerLevelFeasible (hmap π₀ hπ₀_XPi u hu)
      (hπ₀_feas u hu)⟩
  exact P.exists_isGlobalOptimal hle hXPi_comp hne
    (P.continuousOn_regret hf_cont hmap
      (P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne))

private noncomputable def faceSign (a : ℝ) : Fin 3 :=
  if 0 < a then 0 else if a < 0 then 1 else 2

private lemma faceSign_eq_zero_iff (a : ℝ) : faceSign a = 0 ↔ 0 < a := by
  dsimp only [faceSign]
  split_ifs with h1 h2
  · simp [h1]
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩

private lemma faceSign_eq_one_iff (a : ℝ) : faceSign a = 1 ↔ a < 0 := by
  dsimp only [faceSign]
  split_ifs with h1 h2
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (lt_trans h1 h) (lt_irrefl 0)⟩
  · simp [h2]
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h2⟩

private lemma affine_box_coord_eq_of_faceSign {a : Fin n_u → ℝ} {c : ℝ}
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ P.U)
    (hu_max : ∀ w ∈ P.U, c + ∑ i : Fin n_u, a i * w i ≤ c + ∑ i : Fin n_u, a i * u i)
    (i : Fin n_u) :
    (0 < a i → u i = P.uMax i) ∧ (a i < 0 → u i = P.uMin i) := by
  have step : ∀ {val : ℝ}, P.uMin i ≤ val → val ≤ P.uMax i →
      0 < a i * (val - u i) → False := by
    intro val hmin hmax hgt
    let w : EuclideanSpace ℝ (Fin n_u) :=
      (WithLp.equiv 2 (Fin n_u → ℝ)).symm (Function.update u.ofLp i val)
    have hwU : w ∈ P.U := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp [w, hmin, hmax]
      · simp [w, hk, hu k]
    have hw_le := hu_max w hwU
    have hdiff : (c + ∑ k : Fin n_u, a k * w k) - (c + ∑ k : Fin n_u, a k * u k) =
        a i * (val - u i) := by
      have hterm : ∀ k : Fin n_u, a k * w k - a k * u k =
          if k = i then a i * (val - u i) else 0 := fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp [w]; ring
        · simp [w, hk]
      calc (c + ∑ k : Fin n_u, a k * w k) - (c + ∑ k : Fin n_u, a k * u k)
          = ∑ k : Fin n_u, a k * w k - ∑ k : Fin n_u, a k * u k := by ring
        _ = ∑ k : Fin n_u, (a k * w k - a k * u k) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ k : Fin n_u, if k = i then a i * (val - u i) else 0 :=
            Finset.sum_congr rfl fun k _ ↦ hterm k
        _ = a i * (val - u i) := by simp
    rw [sub_eq_iff_eq_add.mp hdiff] at hw_le; linarith
  refine ⟨fun hpos ↦ le_antisymm (hu i).2 (not_lt.mp fun hlt ↦ step ((hu i).1.trans (hu i).2)
    le_rfl (mul_pos hpos (sub_pos.mpr hlt))), fun hneg ↦ le_antisymm (not_lt.mp fun hlt ↦
      step le_rfl ((hu i).1.trans (hu i).2) (mul_pos_of_neg_of_neg hneg (sub_neg.mpr hlt)))
    (hu i).1⟩

private lemma isMaxOn_affine_box_same_face {a₁ a₂ : Fin n_u → ℝ} {c₁ c₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ P.U) (hv : v ∈ P.U)
    (hu_max1 : ∀ w ∈ P.U, c₁ + ∑ i : Fin n_u, a₁ i * w i ≤ c₁ + ∑ i : Fin n_u, a₁ i * u i)
    (hv_max2 : ∀ w ∈ P.U, c₂ + ∑ i : Fin n_u, a₂ i * w i ≤ c₂ + ∑ i : Fin n_u, a₂ i * v i)
    (hsame_sign : ∀ i : Fin n_u, faceSign (a₂ i) = faceSign (a₁ i)) :
    c₂ + ∑ i : Fin n_u, a₂ i * u i = c₂ + ∑ i : Fin n_u, a₂ i * v i := by
  have hle : ∀ i : Fin n_u, a₂ i * v i ≤ a₂ i * u i := fun i ↦ by
    have hcoord := P.affine_box_coord_eq_of_faceSign hu hu_max1 i
    by_cases hpos : 0 < a₂ i
    · have hpos1 : 0 < a₁ i :=
        (faceSign_eq_zero_iff _).mp ((hsame_sign i).symm.trans ((faceSign_eq_zero_iff _).mpr hpos))
      rw [hcoord.1 hpos1]
      exact mul_le_mul_of_nonneg_left (hv i).2 hpos.le
    · by_cases hneg : a₂ i < 0
      · have hneg1 : a₁ i < 0 :=
          (faceSign_eq_one_iff _).mp ((hsame_sign i).symm.trans ((faceSign_eq_one_iff _).mpr hneg))
        rw [hcoord.2 hneg1]
        exact mul_le_mul_of_nonpos_left (hv i).1 hneg.le
      · have ha0 : a₂ i = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
        simp [ha0]
  have hge := hv_max2 u hu
  have hsum_le : ∑ i : Fin n_u, a₂ i * v i ≤ ∑ i : Fin n_u, a₂ i * u i :=
    Finset.sum_le_sum fun i _ ↦ hle i
  linarith

private lemma activeRow_of_not_satisfiesFeasibilityCriterion
    {π : AffineDecisionRule n_x n_u} {u : EuclideanSpace ℝ (Fin n_u)}
    (hfail : ¬ P.SatisfiesFeasibilityCriterion π u) :
    ∃ j : Fin m, P.constraintResidual π u j = P.maxConstraintViolation π u ∧
      0 < P.maxConstraintViolation π u := by
  have hm : 0 < m := by
    by_contra hm0; apply hfail
    rw [P.satisfiesFeasibilityCriterion_iff, P.maxConstraintViolation_of_not_pos hm0]
  rw [P.satisfiesFeasibilityCriterion_iff, not_le] at hfail
  obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hm⟩, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin m)).Nonempty) (fun j : Fin m ↦ P.constraintResidual π u j)
  exact ⟨j, by rw [P.maxConstraintViolation_eq_sup' hm, hj_eq], hfail⟩

private lemma contradict_same_face
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    (hfail₁ : ¬ P.SatisfiesFeasibilityCriterion (πSeq k₁) (uFeas k₁))
    (hfail₂ : ¬ P.SatisfiesFeasibilityCriterion (πSeq k₂) (uFeas k₂))
    {c₁ c₂ : ℝ} {a₁ a₂ : Fin n_u → ℝ} {j₂ : Fin m}
    (hmax₁ : ∀ w ∈ P.U, c₁ + ∑ i : Fin n_u, a₁ i * w i ≤ c₁ + ∑ i : Fin n_u, a₁ i * (uFeas k₁) i)
    (hval₂ : ∀ w, P.constraintResidual (πSeq k₂) w j₂ = c₂ + ∑ i : Fin n_u, a₂ i * w i)
    (hj₂_eq : P.constraintResidual (πSeq k₂) (uFeas k₂) j₂ =
      P.maxConstraintViolation (πSeq k₂) (uFeas k₂))
    (hmax₂ : ∀ w ∈ P.U, c₂ + ∑ i : Fin n_u, a₂ i * w i ≤ c₂ + ∑ i : Fin n_u, a₂ i * (uFeas k₂) i)
    (hsame : ∀ i : Fin n_u, faceSign (a₂ i) = faceSign (a₁ i)) : False := by
  have hmem₂ : uFeas k₁ ∈ Udot k₂ :=
    h.stage2_infeasible_branch k₁ hfail₁ ▸ h.uSeq_mem_Udot_of_lt hlt
  have hfeas₂ : P.constraintResidual (πSeq k₂) (uFeas k₁) j₂ ≤ 0 :=
    (P.isFeasibleAt_iff_residual.mp ((h.stage1_opt k₂).1.2 (uFeas k₁) hmem₂)) j₂
  have heq_val : c₂ + ∑ i : Fin n_u, a₂ i * (uFeas k₁) i =
      c₂ + ∑ i : Fin n_u, a₂ i * (uFeas k₂) i :=
    P.isMaxOn_affine_box_same_face (h.stage2_maxInfeas k₁).1 (h.stage2_maxInfeas k₂).1
      hmax₁ hmax₂ hsame
  have hval_pos : 0 < P.maxConstraintViolation (πSeq k₂) (uFeas k₂) :=
    lt_of_not_ge (P.satisfiesFeasibilityCriterion_iff.not.mp hfail₂)
  have hres_eq : P.constraintResidual (πSeq k₂) (uFeas k₁) j₂ =
      P.maxConstraintViolation (πSeq k₂) (uFeas k₂) := by
    rw [hval₂, heq_val, ← hval₂, hj₂_eq]
  linarith

/-- Finite Stage-2 bound for any three-stage execution trace on an interval-shaped uncertainty set
`U` without any vertex assumption on `uFeas`: every infeasible iteration has a positive constraint
violation achieved at some linear constraint row `j_k` with coordinate slope-sign signature in
`Fin n_u → Fin 3`, and no two infeasible iterations can share the same slope-sign signature
unless `uFeas k₁` is already feasible at step `k₂` — yielding at most `3 ^ n_u` infeasible steps. -/
theorem card_infeasible_steps_le_three_pow
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) :
    ∀ S : Finset ℕ,
      (∀ k ∈ S, ¬ P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k)) →
      S.card ≤ 3 ^ n_u := by
  classical
  intro S hS
  have hsig : ∀ k : ℕ, ∃ sig : Fin n_u → Fin 3,
      ¬ P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) →
        ∃ (j : Fin m) (c : ℝ) (a : Fin n_u → ℝ),
          (∀ w, P.constraintResidual (πSeq k) w j = c + ∑ i : Fin n_u, a i * w i) ∧
          P.constraintResidual (πSeq k) (uFeas k) j =
            P.maxConstraintViolation (πSeq k) (uFeas k) ∧
          (∀ w ∈ P.U, c + ∑ i : Fin n_u, a i * w i ≤ c + ∑ i : Fin n_u, a i * (uFeas k) i) ∧
          (∀ i : Fin n_u, sig i = faceSign (a i)) := by
    intro k; by_cases hfail : ¬ P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k)
    · obtain ⟨j, hj_eq, _⟩ := P.activeRow_of_not_satisfiesFeasibilityCriterion hfail
      obtain ⟨c, a, hval⟩ := P.constraintResidual_coeff (πSeq k) j
      refine ⟨fun i ↦ faceSign (a i), fun _ ↦ ⟨j, c, a, hval, hj_eq, fun w hw ↦ ?_, fun _ ↦ rfl⟩⟩
      rw [← hval w, ← hval (uFeas k), hj_eq]
      exact (P.constraintResidual_le_maxConstraintViolation (πSeq k) w j).trans
        ((h.stage2_maxInfeas k).2 hw)
    · exact ⟨fun _ ↦ 0, fun hf ↦ absurd hf hfail⟩
  choose sig hsig using hsig
  have hinj : Set.InjOn sig (S : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq; by_contra hne
    obtain ⟨j₁, c₁, a₁, hval₁, hj₁_eq, hmax₁, hsig₁⟩ := hsig k₁ (hS k₁ hk₁)
    obtain ⟨j₂, c₂, a₂, hval₂, hj₂_eq, hmax₂, hsig₂⟩ := hsig k₂ (hS k₂ hk₂)
    have hsame : ∀ i : Fin n_u, faceSign (a₁ i) = faceSign (a₂ i) := fun i ↦ by
      have hi := congrFun heq i; rw [← hsig₁ i, ← hsig₂ i, hi]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact P.contradict_same_face h hlt (hS k₁ hk₁) (hS k₂ hk₂) hmax₁ hval₂ hj₂_eq hmax₂
        (fun i ↦ (hsame i).symm)
    · exact P.contradict_same_face h hgt (hS k₂ hk₂) (hS k₁ hk₁) hmax₂ hval₁ hj₁_eq hmax₁
        hsame
  calc S.card = (S.image sig).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin n_u → Fin 3)).card := Finset.card_le_univ _
    _ = 3 ^ n_u := by simp

/-- Starting from any iteration `k₀`, any three-stage execution trace fulfills the feasibility
criterion (entering Stage 3) within at most `3 ^ n_u` iterations, without any vertex selection
hypothesis on Stage 2. -/
theorem exists_stage3_within_three_pow
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) (k₀ : ℕ) :
    ∃ k, k₀ ≤ k ∧ k ≤ k₀ + 3 ^ n_u ∧ P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) := by
  by_contra hnone; push Not at hnone
  let S : Finset ℕ := Finset.Icc k₀ (k₀ + 3 ^ n_u)
  have hS : ∀ k ∈ S, ¬ P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) := fun k hk ↦
    hnone k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have hle := P.card_infeasible_steps_le_three_pow h S hS
  have hcard_S : S.card = 3 ^ n_u + 1 := by
    change (Finset.Icc k₀ (k₀ + 3 ^ n_u)).card = 3 ^ n_u + 1
    rw [Nat.card_Icc, add_assoc, Nat.add_sub_cancel_left]
  omega

/-- Strict vertex addition when the feasibility criterion fails: if `πSeq k` is feasible on
`Udot k` and `uFeas k` fails `P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k)`,
then `uFeas k ∉ Udot k`. -/
lemma notMem_Udot_of_not_satisfiesFeasibilityCriterion
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) (k : ℕ)
    (hfail : ¬ P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k)) :
    uFeas k ∉ Udot k := by
  intro hmem; by_cases hm : 0 < m
  · apply hfail; rw [P.satisfiesFeasibilityCriterion_iff, P.maxConstraintViolation_le_iff hm]
    intro j; exact (P.isFeasibleAt_iff_residual.mp ((h.stage1_opt k).1.2 (uFeas k) hmem)) j
  · apply hfail; rw [P.satisfiesFeasibilityCriterion_iff, P.maxConstraintViolation_of_not_pos hm]

/-- Exact extremal finite Stage-2 bound: when Stage 2 selects vertices `uFeas k ∈ P.UExtr`, across
the entire infinite run there are at most `(extremalScenariosFinset P.uMin P.uMax).card ≤ 2 ^ n_u`
iterations at which the feasibility criterion fails. -/
theorem ncard_infeasible_steps_le
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq)
    (hext : ∀ k, uFeas k ∈ P.UExtr) :
    ∀ S : Finset ℕ,
      (∀ k ∈ S, ¬ P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k)) →
      S.card ≤ (extremalScenariosFinset P.uMin P.uMax).card := by
  intro S hS
  have hinj : Set.InjOn uFeas (S : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq; by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : uFeas k₂ ∈ Udot k₂ :=
        heq ▸ (h.stage2_infeasible_branch k₁ (hS k₁ hk₁) ▸ h.uSeq_mem_Udot_of_lt hlt)
      exact P.notMem_Udot_of_not_satisfiesFeasibilityCriterion h k₂ (hS k₂ hk₂) hmem
    · have hmem : uFeas k₁ ∈ Udot k₁ :=
        heq.symm ▸ (h.stage2_infeasible_branch k₂ (hS k₂ hk₂) ▸ h.uSeq_mem_Udot_of_lt hgt)
      exact P.notMem_Udot_of_not_satisfiesFeasibilityCriterion h k₁ (hS k₁ hk₁) hmem
  have himg : S.image uFeas ⊆ extremalScenariosFinset P.uMin P.uMax := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
    exact mem_extremalScenariosFinset_iff.mpr (hext k)
  calc S.card = (S.image uFeas).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (extremalScenariosFinset P.uMin P.uMax).card := Finset.card_le_card himg

/-- Starting from any iteration `k₀` (including `k₀ = 0`), a three-stage execution trace selecting
extremal Stage-2 vertices `uFeas k ∈ P.UExtr` fulfills the feasibility criterion (entering Stage 3)
within at most `2 ^ n_u` iterations. -/
theorem exists_stage3_within_two_pow
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq)
    (hext : ∀ k, uFeas k ∈ P.UExtr) (k₀ : ℕ) :
    ∃ k, k₀ ≤ k ∧ k ≤ k₀ + 2 ^ n_u ∧ P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) := by
  by_contra hnone; push Not at hnone
  let S : Finset ℕ := Finset.Icc k₀ (k₀ + 2 ^ n_u)
  have hS : ∀ k ∈ S, ¬ P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) := fun k hk ↦
    hnone k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have hle := P.ncard_infeasible_steps_le h hext S hS
  have hcard_S : S.card = 2 ^ n_u + 1 := by
    change (Finset.Icc k₀ (k₀ + 2 ^ n_u)).card = 2 ^ n_u + 1
    rw [Nat.card_Icc, add_assoc, Nat.add_sub_cancel_left]
  have hcard_ext := card_extremalScenariosFinset_le P.uMin P.uMax
  linarith

/-- Infinitely many iterations `k` along any three-stage execution trace fulfill the feasibility
criterion (entering Stage 3, so `πSeq k` is globally feasible on `P.U` and `uSeq k` solves
`P_{Max-Regret}(πSeq k, U)`). -/
theorem frequently_stage3
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) :
    ∃ᶠ k in atTop, P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) := by
  rw [Filter.frequently_atTop]
  intro k₀
  obtain ⟨k, hk₀, _, hcrit⟩ := P.exists_stage3_within_three_pow h k₀
  exact ⟨k, hk₀, hcrit⟩

/-! ### 4. Lower-Level Rule Equivalence, Joint Max-Regret, and Worst-Case Cost -/

/-- Compactness of the lower-level feasible set `P.lowerLevelFeasible u` when `P.X` is compact. -/
theorem isCompact_lowerLevelFeasible (hX_comp : IsCompact P.X)
    (u : EuclideanSpace ℝ (Fin n_u)) :
    IsCompact (P.lowerLevelFeasible u) := by
  have heq : P.lowerLevelFeasible u =
      P.X ∩ ⋂ j : Fin m, {x | (P.A *ᵥ x.ofLp) j ≤ P.rhs u j} := by
    ext x; simp [mem_lowerLevelFeasible_iff]
  rw [heq]
  refine hX_comp.inter_right (isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const)
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul (PiLp.continuous_apply 2 _ i)

/-- For a fixed scenario `u ∈ P.U` and bound `N ≥ 0`, minimizing `π ↦ P.objectiveInPi π u` over
`{π ∈ P.canonicalXPi N | P.IsFeasibleAt π u}` equals `P.optimalValue u`. -/
theorem optimalValue_eq_sInf_canonicalXPi {N : ℝ} (hN : 0 ≤ N)
    (hX_comp : IsCompact P.X) (hf_cont : ContinuousOn P.f P.X)
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ P.U)
    (hF_ne : (P.lowerLevelFeasible u).Nonempty) :
    sInf ((fun π ↦ P.objectiveInPi π u) '' {π ∈ P.canonicalXPi N | P.IsFeasibleAt π u}) =
      P.optimalValue u := by
  let S_pi : Set (AffineDecisionRule n_x n_u) := {π ∈ P.canonicalXPi N | P.IsFeasibleAt π u}
  have hconst : ∀ {x : EuclideanSpace ℝ (Fin n_x)}, x ∈ P.lowerLevelFeasible u →
      ∃ π ∈ S_pi, P.objectiveInPi π u = P.f x := fun {x} hx ↦ by
    let π_x : AffineDecisionRule n_x n_u := { constPart := x, linearPart := 0 }
    have heval : ∀ w : EuclideanSpace ℝ (Fin n_u), π_x.eval w = x := fun w ↦ by ext i; simp [π_x]
    refine ⟨π_x, ⟨P.mem_canonicalXPi_iff.mpr ⟨fun i j ↦ by simpa [π_x] using hN, fun w _ ↦ ?_⟩,
      P.isFeasibleAt_iff.mpr fun j ↦ ?_⟩, ?_⟩
    · rw [heval w]; exact (P.mem_lowerLevelFeasible_iff.mp hx).1
    · rw [heval u]; exact (P.mem_lowerLevelFeasible_iff.mp hx).2 j
    · rw [P.objectiveInPi_def, heval u]
  have hbdd_X : BddBelow (P.f '' P.X) := (hX_comp.image_of_continuousOn hf_cont).bddBelow
  have hsub_F : P.f '' P.lowerLevelFeasible u ⊆ P.f '' P.X :=
    Set.image_mono fun _ hx ↦ (P.mem_lowerLevelFeasible_iff.mp hx).1
  have hsub_pi : (fun π ↦ P.objectiveInPi π u) '' S_pi ⊆ P.f '' P.lowerLevelFeasible u := by
    rintro _ ⟨π, ⟨hπ_can, hπ_feas⟩, rfl⟩
    exact ⟨π.eval u,
      P.eval_mem_lowerLevelFeasible ((P.mem_canonicalXPi_iff.mp hπ_can).2 u hu) hπ_feas,
      (P.objectiveInPi_def π u).symm⟩
  obtain ⟨x₀, hx₀⟩ := hF_ne
  obtain ⟨π₀, hπ₀_mem, hπ₀_obj⟩ := hconst hx₀
  rw [P.optimalValue_def]
  refine le_antisymm (le_csInf ⟨P.f x₀, x₀, hx₀, rfl⟩ ?_)
    (le_csInf ⟨P.f x₀, π₀, hπ₀_mem, hπ₀_obj⟩ fun _ hy ↦
      csInf_le (hbdd_X.mono hsub_F) (hsub_pi hy))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨π_x, hmem, hobj⟩ := hconst hx
  exact csInf_le (hbdd_X.mono (hsub_pi.trans hsub_F)) ⟨π_x, hmem, hobj⟩

/-- Single-level joint maximization solution predicate for the max-regret subproblem over `Udot`:
`ux = (u, x*)` satisfies `u ∈ Udot`, `x* ∈ P.lowerLevelFeasible u`, and maximizes
`P.objectiveInPi π u' - P.f x'` over all `u' ∈ Udot` and `x' ∈ P.lowerLevelFeasible u'`. -/
def IsMaxRegretJointSol (Udot : Set (EuclideanSpace ℝ (Fin n_u)))
    (π : AffineDecisionRule n_x n_u)
    (ux : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ux.1 ∈ Udot ∧ ux.2 ∈ P.lowerLevelFeasible ux.1 ∧
    ∀ u' ∈ Udot, ∀ x' ∈ P.lowerLevelFeasible u',
      P.objectiveInPi π u' - P.f x' ≤ P.objectiveInPi π ux.1 - P.f ux.2

@[simp, grind =]
lemma isMaxRegretJointSol_iff {Udot : Set (EuclideanSpace ℝ (Fin n_u))}
    {π : AffineDecisionRule n_x n_u}
    {ux : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_x)} :
    P.IsMaxRegretJointSol Udot π ux ↔
      ux.1 ∈ Udot ∧ ux.2 ∈ P.lowerLevelFeasible ux.1 ∧
        ∀ u' ∈ Udot, ∀ x' ∈ P.lowerLevelFeasible u',
          P.objectiveInPi π u' - P.f x' ≤ P.objectiveInPi π ux.1 - P.f ux.2 :=
  Iff.rfl

/-- Under compactness of `P.X`, continuity of `P.f` on `P.X`, and nonemptiness of
`P.lowerLevelFeasible u'` on `Udot`, `(u, xStar)` solves the joint max-regret problem on `Udot`
if and only if `u` maximizes `P.regret π` on `Udot` and `xStar` minimizes `P.f` on
`P.lowerLevelFeasible u`. -/
theorem isMaxRegretJointSol_iff_isMaxOn_and_isMinOn
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} {π : AffineDecisionRule n_x n_u}
    {u : EuclideanSpace ℝ (Fin n_u)} {xStar : EuclideanSpace ℝ (Fin n_x)}
    (hX_comp : IsCompact P.X) (hf_cont : ContinuousOn P.f P.X)
    (hF_ne : ∀ u' ∈ Udot, (P.lowerLevelFeasible u').Nonempty) :
    P.IsMaxRegretJointSol Udot π (u, xStar) ↔
      (u ∈ Udot ∧ IsMaxOn (P.regret π) Udot u) ∧
        (xStar ∈ P.lowerLevelFeasible u ∧ IsMinOn P.f (P.lowerLevelFeasible u) xStar) := by
  have hbdd_F : ∀ u', BddBelow (P.f '' P.lowerLevelFeasible u') := fun u' ↦
    ((P.isCompact_lowerLevelFeasible hX_comp u').image_of_continuousOn
      (hf_cont.mono fun _ hx ↦ (P.mem_lowerLevelFeasible_iff.mp hx).1)).bddBelow
  have hmin_eq : ∀ {u'}, u' ∈ Udot → ∀ {x}, x ∈ P.lowerLevelFeasible u' →
      IsMinOn P.f (P.lowerLevelFeasible u') x → P.f x = P.optimalValue u' :=
    fun {u'} hu' {x} hx hmin ↦ by
      rw [P.optimalValue_def]
      refine le_antisymm (le_csInf (Set.Nonempty.image P.f (hF_ne u' hu')) ?_)
        (csInf_le (hbdd_F u') ⟨x, hx, rfl⟩)
      rintro _ ⟨x', hx', rfl⟩; exact hmin hx'
  rw [P.isMaxRegretJointSol_iff]; dsimp only
  constructor
  · rintro ⟨hu, hxStar, hjoint⟩
    have hmin : IsMinOn P.f (P.lowerLevelFeasible u) xStar := fun x' hx' ↦ by
      change P.f xStar ≤ P.f x'; linarith [hjoint u hu x' hx']
    have hfx : P.f xStar = P.optimalValue u := hmin_eq hu hxStar hmin
    refine ⟨⟨hu, fun u' hu' ↦ ?_⟩, ⟨hxStar, hmin⟩⟩
    obtain ⟨x', hx'_mem, hx'_min⟩ :=
      (P.isCompact_lowerLevelFeasible hX_comp u').exists_isMinOn (hF_ne u' hu')
        (hf_cont.mono fun _ hx ↦ (P.mem_lowerLevelFeasible_iff.mp hx).1)
    have hfx' : P.f x' = P.optimalValue u' := hmin_eq hu' hx'_mem hx'_min
    change P.regret π u' ≤ P.regret π u
    rw [P.regret_def, P.regret_def, ← hfx', ← hfx]
    exact hjoint u' hu' x' hx'_mem
  · rintro ⟨⟨hu, hmax⟩, ⟨hxStar, hmin⟩⟩
    have hfx : P.f xStar = P.optimalValue u := hmin_eq hu hxStar hmin
    refine ⟨hu, hxStar, fun u' hu' x' hx' ↦ ?_⟩
    have hopt_le : P.optimalValue u' ≤ P.f x' := by
      rw [P.optimalValue_def]; exact csInf_le (hbdd_F u') ⟨x', hx', rfl⟩
    have hreg_le : P.regret π u' ≤ P.regret π u := hmax hu'
    rw [P.regret_def, P.regret_def, ← hfx] at hreg_le
    linarith

/-- On `P.U`, `(u, xStar)` is a joint max-regret solution if and only if `u` solves
`P.IsMaxRegretSol π u` and `xStar` minimizes `P.f` over `P.lowerLevelFeasible u`. -/
theorem isMaxRegretJointSol_U_iff {π : AffineDecisionRule n_x n_u}
    {u : EuclideanSpace ℝ (Fin n_u)} {xStar : EuclideanSpace ℝ (Fin n_x)}
    (hX_comp : IsCompact P.X) (hf_cont : ContinuousOn P.f P.X)
    (hF_ne : ∀ u' ∈ P.U, (P.lowerLevelFeasible u').Nonempty) :
    P.IsMaxRegretJointSol P.U π (u, xStar) ↔
      P.IsMaxRegretSol π u ∧
        xStar ∈ P.lowerLevelFeasible u ∧ IsMinOn P.f (P.lowerLevelFeasible u) xStar :=
  P.isMaxRegretJointSol_iff_isMaxOn_and_isMinOn hX_comp hf_cont hF_ne

/-- Worst-case objective cost `sup_{u ∈ U} f^π(π, u)` of an affine decision rule `π` over `P.U`. -/
noncomputable def worstCaseCost (π : AffineDecisionRule n_x n_u) : ℝ :=
  sSup (P.objectiveInPi π '' P.U)

lemma worstCaseCost_def (π : AffineDecisionRule n_x n_u) :
    P.worstCaseCost π = sSup (P.objectiveInPi π '' P.U) := rfl

/-- Optimal worst-case cost `inf_{π ∈ F^*} sup_{u ∈ U} f^π(π, u)` of the affinely adjustable
robust optimization problem. -/
noncomputable def adjustableOptimalCost : ℝ :=
  sInf (P.worstCaseCost '' P.feasibleSet)

lemma adjustableOptimalCost_def :
    P.adjustableOptimalCost = sInf (P.worstCaseCost '' P.feasibleSet) := rfl

/-- Optimality predicate for the affinely adjustable worst-case robust problem: `π ∈ P.feasibleSet`
and `π` minimizes `P.worstCaseCost` over `P.feasibleSet`. -/
def IsAdjustableRobustOptimal (π : AffineDecisionRule n_x n_u) : Prop :=
  π ∈ P.feasibleSet ∧ IsMinOn P.worstCaseCost P.feasibleSet π

@[simp, grind =]
lemma isAdjustableRobustOptimal_iff {π : AffineDecisionRule n_x n_u} :
    P.IsAdjustableRobustOptimal π ↔
      π ∈ P.feasibleSet ∧ IsMinOn P.worstCaseCost P.feasibleSet π :=
  Iff.rfl

/-- Continuity of `π ↦ P.worstCaseCost π` on `P.XPi`. -/
theorem continuousOn_worstCaseCost
    (hle : P.uMin ≤ P.uMax) (hXPi_comp : IsCompact P.XPi) (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X) :
    ContinuousOn P.worstCaseCost P.XPi := by
  rw [show P.worstCaseCost = fun π ↦ sSup (P.objectiveInPi π '' P.U) from
    funext P.worstCaseCost_def]
  exact P.continuousOn_sSup_of_continuousOn_prod (intervalUncertaintySet_nonempty hle)
    (isCompact_intervalUncertaintySet P.uMin P.uMax) hXPi_comp
    (P.continuousOn_objectiveInPi hf_cont hmap)

/-- Existence of an optimal solution `π* ∈ P.feasibleSet` of the affinely adjustable worst-case
cost problem. -/
theorem exists_isAdjustableRobustOptimal
    (hle : P.uMin ≤ P.uMax) (hXPi_comp : IsCompact P.XPi) (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X) (hne : P.feasibleSet.Nonempty) :
    ∃ π, P.IsAdjustableRobustOptimal π := by
  obtain ⟨π, hπ_mem, hπ_min⟩ := (P.isCompact_feasibleSet hXPi_comp).exists_isMinOn hne
    ((P.continuousOn_worstCaseCost hle hXPi_comp hf_cont hmap).mono
      fun _ hπ ↦ (P.mem_feasibleSet_iff.mp hπ).1)
  exact ⟨π, P.isAdjustableRobustOptimal_iff.mpr ⟨hπ_mem, hπ_min⟩⟩

/-- Every adjustable robust optimal decision rule attains `P.adjustableOptimalCost`. -/
theorem worstCaseCost_eq_adjustableOptimalCost
    (hle : P.uMin ≤ P.uMax) (hXPi_comp : IsCompact P.XPi) (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    {π : AffineDecisionRule n_x n_u} (hπ : P.IsAdjustableRobustOptimal π) :
    P.worstCaseCost π = P.adjustableOptimalCost := by
  rcases P.isAdjustableRobustOptimal_iff.mp hπ with ⟨hmem, hmin⟩
  have hbdd : BddBelow (P.worstCaseCost '' P.feasibleSet) :=
    ((P.isCompact_feasibleSet hXPi_comp).image_of_continuousOn
      ((P.continuousOn_worstCaseCost hle hXPi_comp hf_cont hmap).mono
        fun _ h ↦ (P.mem_feasibleSet_iff.mp h).1)).bddBelow
  rw [P.adjustableOptimalCost_def]
  refine le_antisymm (le_csInf ⟨P.worstCaseCost π, π, hmem, rfl⟩ ?_)
    (csInf_le hbdd ⟨π, hmem, rfl⟩)
  rintro _ ⟨π', hπ', rfl⟩; exact hmin hπ'

/-- Ex-post trade-off between affinely adjustable worst-case robustness and min-max-regret
robustness: an adjustable robust optimal rule `πAR` achieves lower or equal worst-case cost,
whereas a min-max-regret optimal rule `πMMR` achieves lower or equal worst-case regret. -/
theorem worstCaseCost_le_and_maxRegret_le {πAR πMMR : AffineDecisionRule n_x n_u}
    (hAR : P.IsAdjustableRobustOptimal πAR) (hMMR : P.IsGlobalOptimal πMMR) :
    P.worstCaseCost πAR ≤ P.worstCaseCost πMMR ∧ P.maxRegret πMMR ≤ P.maxRegret πAR :=
  ⟨(P.isAdjustableRobustOptimal_iff.mp hAR).2 hMMR.1,
    hMMR.2 (P.isAdjustableRobustOptimal_iff.mp hAR).1⟩

/-! ### 5. Existence of Adaptive Three-Stage Execution Traces -/

/-- Existence of an infinite adaptive three-stage execution trace starting from any nonempty
compact initial discretization `Udot₀ ⊆ P.U`, maintaining compactness of `Udot k` for all `k` and
selecting extremal Stage-2 scenarios `uFeas k ∈ P.UExtr`. -/
theorem exists_isThreeStageTrace
    (hle : P.uMin ≤ P.uMax) (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hXPi_comp : IsCompact P.XPi) (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X) (hfeas_ne : P.feasibleSet.Nonempty)
    {Udot₀ : Set (EuclideanSpace ℝ (Fin n_u))}
    (hU₀_ne : Udot₀.Nonempty) (hU₀_comp : IsCompact Udot₀) (hU₀_sub : Udot₀ ⊆ P.U) :
    ∃ Udot πSeq uFeas uSeq,
      Udot 0 = Udot₀ ∧ (∀ k, IsCompact (Udot k)) ∧ (∀ k, uFeas k ∈ P.UExtr) ∧
        P.IsThreeStageTrace Udot πSeq uFeas uSeq := by
  classical
  obtain ⟨π₀, hπ₀⟩ := hfeas_ne
  rcases P.mem_feasibleSet_iff.mp hπ₀ with ⟨hπ₀_XPi, hπ₀_feas⟩
  have hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty := fun u hu ↦
    ⟨π₀.eval u, P.eval_mem_lowerLevelFeasible (hmap π₀ hπ₀_XPi u hu) (hπ₀_feas u hu)⟩
  have hphi_cont : ContinuousOn P.optimalValue P.U :=
    P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne
  have hreg_cont : ContinuousOn (Function.uncurry P.regret) (P.XPi ×ˢ P.U) :=
    P.continuousOn_regret hf_cont hmap hphi_cont
  let CompDisc := {S : Set (EuclideanSpace ℝ (Fin n_u)) //
    S.Nonempty ∧ IsCompact S ∧ S ⊆ P.U}
  choose πOf hπOf using fun d : CompDisc ↦
    P.exists_isDiscretizedOptimal d.2.1 d.2.2.1 d.2.2.2 hXPi_comp
      ⟨π₀, P.discretizedFeasibleSet_anti d.2.2.2 hπ₀⟩ hreg_cont
  choose uFeasOf huFeasOf_extr huFeasOf_sol using
    fun d : CompDisc ↦ P.exists_isMaxInfeasibilitySol_extremal hle (πOf d)
  choose uRegOf huRegOf using fun d : CompDisc ↦
    P.exists_isMaxRegretSol hle (P.continuousOn_regret_right
      (P.mem_discretizedFeasibleSet_iff.mp (hπOf d).1).1 hf_cont hmap hphi_cont)
  let uNextOf (d : CompDisc) : EuclideanSpace ℝ (Fin n_u) :=
    if P.SatisfiesFeasibilityCriterion (πOf d) (uFeasOf d) then uRegOf d else uFeasOf d
  have huNext_mem : ∀ d : CompDisc, uNextOf d ∈ P.U := fun d ↦ by
    dsimp only [uNextOf]; split_ifs
    · exact (huRegOf d).1
    · exact (huFeasOf_extr d).1
  let step (d : CompDisc) : CompDisc :=
    ⟨d.1 ∪ {uNextOf d}, d.2.1.mono Set.subset_union_left, d.2.2.1.union isCompact_singleton,
      Set.union_subset d.2.2.2 (Set.singleton_subset_iff.mpr (huNext_mem d))⟩
  let dSeq : ℕ → CompDisc :=
    fun k ↦ Nat.rec ⟨Udot₀, hU₀_ne, hU₀_comp, hU₀_sub⟩ (fun _ d ↦ step d) k
  refine ⟨fun k ↦ (dSeq k).1, fun k ↦ πOf (dSeq k), fun k ↦ uFeasOf (dSeq k),
    fun k ↦ uNextOf (dSeq k), rfl, fun k ↦ (dSeq k).2.2.1, fun k ↦ huFeasOf_extr (dSeq k),
    { init_nonempty := hU₀_ne
      init_subset := hU₀_sub
      step_discretization := fun _ ↦ rfl
      stage1_opt := fun k ↦ hπOf (dSeq k)
      stage2_maxInfeas := fun k ↦ huFeasOf_sol (dSeq k)
      stage2_infeasible_branch := fun _ hfail ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hfail
      stage3_feasible_branch := fun k hpass ↦ by
        dsimp only [uNextOf]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hpass h]
        exact huRegOf (dSeq k) }⟩

/-- Existence of an infinite adaptive three-stage execution trace starting from any nonempty finite
initial discretization `Udot₀ ⊆ P.U`, maintaining finiteness of `Udot k` for all `k` and
selecting extremal Stage-2 scenarios `uFeas k ∈ P.UExtr`. -/
theorem exists_isThreeStageTrace_of_finite
    (hle : P.uMin ≤ P.uMax) (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hXPi_comp : IsCompact P.XPi) (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X) (hfeas_ne : P.feasibleSet.Nonempty)
    {Udot₀ : Set (EuclideanSpace ℝ (Fin n_u))}
    (hU₀_ne : Udot₀.Nonempty) (hU₀_fin : Udot₀.Finite) (hU₀_sub : Udot₀ ⊆ P.U) :
    ∃ Udot πSeq uFeas uSeq,
      Udot 0 = Udot₀ ∧ (∀ k, (Udot k).Finite) ∧ (∀ k, uFeas k ∈ P.UExtr) ∧
        P.IsThreeStageTrace Udot πSeq uFeas uSeq := by
  obtain ⟨Udot, πSeq, uFeas, uSeq, h0, _, hext, htrace⟩ :=
    P.exists_isThreeStageTrace hle hX_comp hX_conv hXPi_comp hf_cont hmap hfeas_ne
      hU₀_ne hU₀_fin.isCompact hU₀_sub
  refine ⟨Udot, πSeq, uFeas, uSeq, h0, fun k ↦ ?_, hext, htrace⟩
  induction k with
  | zero => rw [h0]; exact hU₀_fin
  | succ k ih => rw [htrace.step_discretization k]; exact ih.union (Set.finite_singleton _)

end AdjustableMinMaxRegretProblem

end Papers.arxiv_2411_19174
