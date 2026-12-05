module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Charles, Deep Ray, "Learning WENO
   for Entropy Stable Schemes to Solve Conservation Laws", arXiv:2403.14848,
   https://arxiv.org/abs/2403.14848, DOI: https://doi.org/10.1137/24m1697566. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Combination
public import Papers.arxiv_2403_14848.SpWeno

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stencil Scaling, Feature Maps, and Convex Vertex Selection

This module formalizes in Lean under standard Lean axioms the input scaling, feature maps
$\mathcal{S}$ and $\mathcal{F}$, adaptive $\mathcal{O}(h)$ consistency box $\mathcal{H}$,
convex vertex selection map $\mathcal{V}$, simplex convex combinations, feasibility,
$\mathcal{O}(h)$ vertex bounds, and centroid identities for DSP-WENO.

## Main declarations

* `Papers.«arxiv-2403.14848».stencilScaleDenom`, `Papers.«arxiv-2403.14848».scaledStencil`,
  `Papers.«arxiv-2403.14848».featureMapS`, `Papers.«arxiv-2403.14848».featureMapF`:
  stencil input normalization, jump-ratio scaling invariance, negation/mirror equivariance,
  and raw/hyperbolic-tangent-bounded five-component feature maps.
* `Papers.«arxiv-2403.14848».maxAbsJump`, `Papers.«arxiv-2403.14848».vertexGamma1`,
  `Papers.«arxiv-2403.14848».vertexGamma2`, `Papers.«arxiv-2403.14848».boxH_subset_consistent`:
  adaptive box parameters $\gamma_1, \gamma_2$ and inclusion
  $\mathcal{H} \subseteq [-3/8, 1/8]^2$.
* `Papers.«arxiv-2403.14848».spWenoProjPoint`, `Papers.«arxiv-2403.14848».vertexSelectionAlg`,
  `Papers.«arxiv-2403.14848».vertexMapV`, `Papers.«arxiv-2403.14848».vertexConvexComb`:
  boundary projection point $(\hat{x}, \hat{y})$, twelve-branch vertex selection map $\mathcal{V}$,
  and five-vertex simplex combinations.
* `Papers.«arxiv-2403.14848».vertexSelectionAlg_isSignFeasible`,
  `Papers.«arxiv-2403.14848».vertexConvexComb_vertexSelectionAlg_isSignFeasible`,
  `Papers.«arxiv-2403.14848».vertexConvexComb_vertexMapV_isSignFeasible`,
  `Papers.«arxiv-2403.14848».vertexSelectionAlg_case2_pentagon_bound`,
  `Papers.«arxiv-2403.14848».vertexSelectionAlg_case3_pentagon_bound`,
  `Papers.«arxiv-2403.14848».vertexSelectionAlg_case2_triangle_bound`,
  `Papers.«arxiv-2403.14848».vertexSelectionAlg_case3_triangle_bound`,
  `Papers.«arxiv-2403.14848».case4a_prose_swapped_not_isSignFeasible`:
  universal feasibility, convex-hull closure, non-asymptotic $\mathcal{O}(h)$ bounds, exact
  centroid/midpoint identities, and verification of the Case 4a prose coordinate swap.

## Source correspondence

Formalizes `arXiv:2403.14848`: `manuscript.tex` Section 4 (`\label{sec:SP-WENO-DL}`,
`\eqref{eqn:scaling}`, `\eqref{eqn:S}`, `\eqref{eqn:vertex_map}`,
`\eqref{eqn:C1_C2_calculation}`, `\label{sec:vertex_alg}`) and `supplement.tex` Section SM2
(`\label{sec:SM_vertex}`, `\eqref{eqn:gammas}`, Algorithm SM1 `\label{alg:vertex_selection}`).

## Formalization notes

In `supplement.tex` (`arXiv:2403.14848`, Section SM2, line 48), the prose summary of Case 4a
($\theta_{i+1}^- = 1, \theta_i^+ > 1$, constraint $C_1 = 1/8, -3/8 \le C_2 \le 1/8$) writes the
swapped coordinates $(-3/8, 1/8)$ and $(-1/8, 1/8)$, which violate the sign-property constraint
(`case4a_prose_swapped_not_isSignFeasible`), whereas Algorithm SM1 (line 136) uses the feasible
coordinates $(1/8, -3/8)$ and $(1/8, -1/8)$ formalized in `vertexSelectionAlg`.
-/

public section
namespace Papers.arxiv_2403_14848

private lemma forall_fin4_iff {p : Fin 4 → Prop} :
    (∀ j : Fin 4, p j) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ j ↦ by
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · omega⟩

private lemma forall_fin5_iff {p : Fin 5 → Prop} :
    (∀ k : Fin 5, p k) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ k ↦ by
    rcases k with ⟨_ | _ | _ | _ | _ | k, hk⟩
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · omega⟩

private lemma ite_true_eq {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private lemma ite_false_eq {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

/-! ### Stencil Scaling and Feature Maps -/

/-- Normalization denominator $\max(1, \max_{0 \le j \le 3} |X_j|)$ for four-cell stencils. -/
def stencilScaleDenom (X : Fin 4 → ℝ) : ℝ :=
  max 1 (max (max |X 0| |X 1|) (max |X 2| |X 3|))
theorem stencilScaleDenom_def (X : Fin 4 → ℝ) :
    stencilScaleDenom X = max 1 (max (max |X 0| |X 1|) (max |X 2| |X 3|)) := by rfl
@[simp, grind =] theorem stencilScaleDenom_apply (X : Fin 4 → ℝ) :
    stencilScaleDenom X = max 1 (max (max |X 0| |X 1|) (max |X 2| |X 3|)) := by rfl

theorem one_le_stencilScaleDenom (X : Fin 4 → ℝ) : 1 ≤ stencilScaleDenom X := by
  rw [stencilScaleDenom_def]; exact le_max_left _ _
theorem stencilScaleDenom_pos (X : Fin 4 → ℝ) : 0 < stencilScaleDenom X :=
  lt_of_lt_of_le zero_lt_one (one_le_stencilScaleDenom X)
theorem stencilScaleDenom_ne_zero (X : Fin 4 → ℝ) : stencilScaleDenom X ≠ 0 :=
  ne_of_gt (stencilScaleDenom_pos X)

/-- Every stencil component magnitude is bounded by `stencilScaleDenom X`. -/
theorem abs_le_stencilScaleDenom (X : Fin 4 → ℝ) (j : Fin 4) : |X j| ≤ stencilScaleDenom X := by
  revert j; rw [forall_fin4_iff, stencilScaleDenom_def]
  exact ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩

theorem stencilScaleDenom_neg (X : Fin 4 → ℝ) : stencilScaleDenom (-X) = stencilScaleDenom X := by
  simp only [stencilScaleDenom_apply, Pi.neg_apply, abs_neg]

theorem stencilScaleDenom_mirrorStencil (X : Fin 4 → ℝ) :
    stencilScaleDenom (mirrorStencil X) = stencilScaleDenom X := by
  simp only [stencilScaleDenom_apply, mirrorStencil_zero, mirrorStencil_one,
    mirrorStencil_two, mirrorStencil_three]
  rw [max_comm |X 3| |X 2|, max_comm |X 1| |X 0|, max_comm (max |X 2| |X 3|) (max |X 0| |X 1|)]

/-- Normalized four-cell stencil $X_j^* = X_j / \max(1, \max_r |X_r|)$. -/
noncomputable def scaledStencil (X : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun j ↦ X j / stencilScaleDenom X
theorem scaledStencil_def (X : Fin 4 → ℝ) :
    scaledStencil X = fun j ↦ X j / stencilScaleDenom X := by rfl
@[simp, grind =] theorem scaledStencil_apply (X : Fin 4 → ℝ) (j : Fin 4) :
    scaledStencil X j = X j / stencilScaleDenom X := by rfl

theorem scaledStencil_neg (X : Fin 4 → ℝ) : scaledStencil (-X) = -scaledStencil X := by
  ext j
  rw [scaledStencil_apply, Pi.neg_apply, Pi.neg_apply, scaledStencil_apply,
    stencilScaleDenom_neg, neg_div]

theorem scaledStencil_mirrorStencil (X : Fin 4 → ℝ) :
    scaledStencil (mirrorStencil X) = mirrorStencil (scaledStencil X) := by
  ext j; revert j; rw [forall_fin4_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [scaledStencil_apply, mirrorStencil_zero, stencilScaleDenom_mirrorStencil]
  · simp only [scaledStencil_apply, mirrorStencil_one, stencilScaleDenom_mirrorStencil]
  · simp only [scaledStencil_apply, mirrorStencil_two, stencilScaleDenom_mirrorStencil]
  · simp only [scaledStencil_apply, mirrorStencil_three, stencilScaleDenom_mirrorStencil]

/-- Uniform unit bound on every component of `scaledStencil X`. -/
theorem abs_scaledStencil_le_one (X : Fin 4 → ℝ) (j : Fin 4) : |scaledStencil X j| ≤ 1 := by
  rw [scaledStencil_apply, abs_div, abs_of_pos (stencilScaleDenom_pos X)]
  exact (div_le_one (stencilScaleDenom_pos X)).mpr (abs_le_stencilScaleDenom X j)

theorem stencilJumpLeft_scaledStencil (X : Fin 4 → ℝ) :
    stencilJumpLeft (scaledStencil X) = stencilJumpLeft X / stencilScaleDenom X := by
  rw [stencilJumpLeft_def, stencilJumpLeft_def, scaledStencil_apply, scaledStencil_apply, sub_div]
theorem stencilJumpMid_scaledStencil (X : Fin 4 → ℝ) :
    stencilJumpMid (scaledStencil X) = stencilJumpMid X / stencilScaleDenom X := by
  rw [stencilJumpMid_def, stencilJumpMid_def, scaledStencil_apply, scaledStencil_apply, sub_div]
theorem stencilJumpRight_scaledStencil (X : Fin 4 → ℝ) :
    stencilJumpRight (scaledStencil X) = stencilJumpRight X / stencilScaleDenom X := by
  rw [stencilJumpRight_def, stencilJumpRight_def, scaledStencil_apply, scaledStencil_apply,
    sub_div]

/-- Uniform bound $|\Delta z_{i-1/2}^*| \le 2$ on the left scaled jump. -/
theorem abs_stencilJumpLeft_scaledStencil_le_two (X : Fin 4 → ℝ) :
    |stencilJumpLeft (scaledStencil X)| ≤ 2 := by
  rw [stencilJumpLeft_def]
  linarith [abs_sub (scaledStencil X 1) (scaledStencil X 0),
    abs_scaledStencil_le_one X 1, abs_scaledStencil_le_one X 0]

/-- Uniform bound $|\Delta z_{i+1/2}^*| \le 2$ on the central scaled jump. -/
theorem abs_stencilJumpMid_scaledStencil_le_two (X : Fin 4 → ℝ) :
    |stencilJumpMid (scaledStencil X)| ≤ 2 := by
  rw [stencilJumpMid_def]
  linarith [abs_sub (scaledStencil X 2) (scaledStencil X 1),
    abs_scaledStencil_le_one X 2, abs_scaledStencil_le_one X 1]

/-- Uniform bound $|\Delta z_{i+3/2}^*| \le 2$ on the right scaled jump. -/
theorem abs_stencilJumpRight_scaledStencil_le_two (X : Fin 4 → ℝ) :
    |stencilJumpRight (scaledStencil X)| ≤ 2 := by
  rw [stencilJumpRight_def]
  linarith [abs_sub (scaledStencil X 3) (scaledStencil X 2),
    abs_scaledStencil_le_one X 3, abs_scaledStencil_le_one X 2]

/-- Scaling invariance of the left jump ratio $\theta_i^+$. -/
theorem jumpRatioPlus_scaledStencil (X : Fin 4 → ℝ) :
    jumpRatioPlus (scaledStencil X) = jumpRatioPlus X := by
  rw [jumpRatioPlus_def, jumpRatioPlus_def, stencilJumpLeft_scaledStencil,
    stencilJumpMid_scaledStencil, div_div_div_cancel_right₀ (stencilScaleDenom_ne_zero X)]

/-- Scaling invariance of the right jump ratio $\theta_{i+1}^-$. -/
theorem jumpRatioMinusNext_scaledStencil (X : Fin 4 → ℝ) :
    jumpRatioMinusNext (scaledStencil X) = jumpRatioMinusNext X := by
  rw [jumpRatioMinusNext_def, jumpRatioMinusNext_def, stencilJumpRight_scaledStencil,
    stencilJumpMid_scaledStencil, div_div_div_cancel_right₀ (stencilScaleDenom_ne_zero X)]

/-- Raw five-component stencil feature map
$[\theta_{i+1}^-, \theta_i^+, |\Delta z_{i-1/2}^*|, |\Delta z_{i+1/2}^*|,
|\Delta z_{i+3/2}^*|]$. -/
noncomputable def featureMapS (X : Fin 4 → ℝ) : Fin 5 → ℝ :=
  ![jumpRatioMinusNext X, jumpRatioPlus X, |stencilJumpLeft (scaledStencil X)|,
    |stencilJumpMid (scaledStencil X)|, |stencilJumpRight (scaledStencil X)|]
theorem featureMapS_def (X : Fin 4 → ℝ) :
    featureMapS X = ![jumpRatioMinusNext X, jumpRatioPlus X, |stencilJumpLeft (scaledStencil X)|,
      |stencilJumpMid (scaledStencil X)|, |stencilJumpRight (scaledStencil X)|] := by rfl
@[simp, grind =] theorem featureMapS_zero (X : Fin 4 → ℝ) :
    featureMapS X 0 = jumpRatioMinusNext X := by rfl
@[simp, grind =] theorem featureMapS_one (X : Fin 4 → ℝ) :
    featureMapS X 1 = jumpRatioPlus X := by rfl
@[simp, grind =] theorem featureMapS_two (X : Fin 4 → ℝ) :
    featureMapS X 2 = |stencilJumpLeft (scaledStencil X)| := by rfl
@[simp, grind =] theorem featureMapS_three (X : Fin 4 → ℝ) :
    featureMapS X 3 = |stencilJumpMid (scaledStencil X)| := by rfl
@[simp, grind =] theorem featureMapS_four (X : Fin 4 → ℝ) :
    featureMapS X 4 = |stencilJumpRight (scaledStencil X)| := by rfl

/-- Negation invariance of `featureMapS`. -/
theorem featureMapS_neg (X : Fin 4 → ℝ) : featureMapS (-X) = featureMapS X := by
  ext j; revert j; rw [forall_fin5_iff]
  refine ⟨jumpRatioMinusNext_neg X, jumpRatioPlus_neg X, ?_, ?_, ?_⟩
  · simp only [featureMapS_two, scaledStencil_neg, stencilJumpLeft_neg, abs_neg]
  · simp only [featureMapS_three, scaledStencil_neg, stencilJumpMid_neg, abs_neg]
  · simp only [featureMapS_four, scaledStencil_neg, stencilJumpRight_neg, abs_neg]

/-- Nonnegativity of the three absolute-jump components of `featureMapS`. -/
theorem featureMapS_jumps_nonneg (X : Fin 4 → ℝ) :
    0 ≤ featureMapS X 2 ∧ 0 ≤ featureMapS X 3 ∧ 0 ≤ featureMapS X 4 :=
  ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _⟩

/-- Bounded five-component network input feature map obtained by applying `Real.tanh` to the
two jump ratios in `featureMapS`. -/
noncomputable def featureMapF (X : Fin 4 → ℝ) : Fin 5 → ℝ :=
  ![Real.tanh (jumpRatioMinusNext X), Real.tanh (jumpRatioPlus X),
    |stencilJumpLeft (scaledStencil X)|, |stencilJumpMid (scaledStencil X)|,
    |stencilJumpRight (scaledStencil X)|]
theorem featureMapF_def (X : Fin 4 → ℝ) :
    featureMapF X = ![Real.tanh (jumpRatioMinusNext X), Real.tanh (jumpRatioPlus X),
      |stencilJumpLeft (scaledStencil X)|, |stencilJumpMid (scaledStencil X)|,
      |stencilJumpRight (scaledStencil X)|] := by rfl
@[simp, grind =] theorem featureMapF_zero (X : Fin 4 → ℝ) :
    featureMapF X 0 = Real.tanh (jumpRatioMinusNext X) := by rfl
@[simp, grind =] theorem featureMapF_one (X : Fin 4 → ℝ) :
    featureMapF X 1 = Real.tanh (jumpRatioPlus X) := by rfl
@[simp, grind =] theorem featureMapF_two (X : Fin 4 → ℝ) :
    featureMapF X 2 = |stencilJumpLeft (scaledStencil X)| := by rfl
@[simp, grind =] theorem featureMapF_three (X : Fin 4 → ℝ) :
    featureMapF X 3 = |stencilJumpMid (scaledStencil X)| := by rfl
@[simp, grind =] theorem featureMapF_four (X : Fin 4 → ℝ) :
    featureMapF X 4 = |stencilJumpRight (scaledStencil X)| := by rfl

/-- Negation invariance of `featureMapF`. -/
theorem featureMapF_neg (X : Fin 4 → ℝ) : featureMapF (-X) = featureMapF X := by
  ext j; revert j; rw [forall_fin5_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [featureMapF_zero, jumpRatioMinusNext_neg]
  · simp only [featureMapF_one, jumpRatioPlus_neg]
  · simp only [featureMapF_two, scaledStencil_neg, stencilJumpLeft_neg, abs_neg]
  · simp only [featureMapF_three, scaledStencil_neg, stencilJumpMid_neg, abs_neg]
  · simp only [featureMapF_four, scaledStencil_neg, stencilJumpRight_neg, abs_neg]

theorem abs_featureMapF_zero_lt_one (X : Fin 4 → ℝ) : |featureMapF X 0| < 1 :=
  Real.abs_tanh_lt_one (jumpRatioMinusNext X)
theorem abs_featureMapF_one_lt_one (X : Fin 4 → ℝ) : |featureMapF X 1| < 1 :=
  Real.abs_tanh_lt_one (jumpRatioPlus X)

/-- Uniform componentwise bound `|featureMapF X j| ≤ 2` across all five components. -/
theorem abs_featureMapF_le_two (X : Fin 4 → ℝ) (j : Fin 5) : |featureMapF X j| ≤ 2 := by
  revert j; rw [forall_fin5_iff]
  refine ⟨by linarith [abs_featureMapF_zero_lt_one X], by linarith [abs_featureMapF_one_lt_one X],
    ?_, ?_, ?_⟩
  · rw [featureMapF_two, abs_abs]; exact abs_stencilJumpLeft_scaledStencil_le_two X
  · rw [featureMapF_three, abs_abs]; exact abs_stencilJumpMid_scaledStencil_le_two X
  · rw [featureMapF_four, abs_abs]; exact abs_stencilJumpRight_scaledStencil_le_two X

/-! ### Adaptive Box Parameters $\gamma_1, \gamma_2$ -/

/-- Maximum of the three local absolute jump magnitudes. -/
def maxAbsJump (dL dM dR : ℝ) : ℝ := max (max dL dM) dR
theorem maxAbsJump_def (dL dM dR : ℝ) : maxAbsJump dL dM dR = max (max dL dM) dR := by rfl
@[simp, grind =] theorem maxAbsJump_apply (dL dM dR : ℝ) :
    maxAbsJump dL dM dR = max (max dL dM) dR := by rfl
theorem le_maxAbsJump_left (dL dM dR : ℝ) : dL ≤ maxAbsJump dL dM dR :=
  le_trans (le_max_left dL dM) (le_max_left _ dR)
theorem le_maxAbsJump_mid (dL dM dR : ℝ) : dM ≤ maxAbsJump dL dM dR :=
  le_trans (le_max_right dL dM) (le_max_left _ dR)
theorem le_maxAbsJump_right (dL dM dR : ℝ) : dR ≤ maxAbsJump dL dM dR := le_max_right _ dR
theorem maxAbsJump_nonneg_iff (dL dM dR : ℝ) :
    0 ≤ maxAbsJump dL dM dR ↔ 0 ≤ dL ∨ 0 ≤ dM ∨ 0 ≤ dR := by
  simp only [maxAbsJump_def, le_max_iff, or_assoc]
theorem maxAbsJump_nonneg {dL dM dR : ℝ} (hdL : 0 ≤ dL) : 0 ≤ maxAbsJump dL dM dR :=
  le_trans hdL (le_maxAbsJump_left dL dM dR)

/-- Upper box bound $\gamma_1 = \min(\max(d_L, d_M, d_R), 1/8)$. -/
noncomputable def vertexGamma1 (dL dM dR : ℝ) : ℝ := min (maxAbsJump dL dM dR) (1 / 8)
theorem vertexGamma1_def (dL dM dR : ℝ) :
    vertexGamma1 dL dM dR = min (maxAbsJump dL dM dR) (1 / 8) := by rfl
@[simp, grind =] theorem vertexGamma1_apply (dL dM dR : ℝ) :
    vertexGamma1 dL dM dR = min (maxAbsJump dL dM dR) (1 / 8) := by rfl

/-- Lower box bound $\gamma_2 = -\min(\max(d_L, d_M, d_R), 3/8)$. -/
noncomputable def vertexGamma2 (dL dM dR : ℝ) : ℝ := -min (maxAbsJump dL dM dR) (3 / 8)
theorem vertexGamma2_def (dL dM dR : ℝ) :
    vertexGamma2 dL dM dR = -min (maxAbsJump dL dM dR) (3 / 8) := by rfl
@[simp, grind =] theorem vertexGamma2_apply (dL dM dR : ℝ) :
    vertexGamma2 dL dM dR = -min (maxAbsJump dL dM dR) (3 / 8) := by rfl

theorem vertexGamma1_nonneg {dL dM dR : ℝ} (hM : 0 ≤ maxAbsJump dL dM dR) :
    0 ≤ vertexGamma1 dL dM dR := by rw [vertexGamma1_def]; exact le_min hM (by norm_num)
theorem vertexGamma1_le (dL dM dR : ℝ) : vertexGamma1 dL dM dR ≤ 1 / 8 := by
  rw [vertexGamma1_def]; exact min_le_right _ _
theorem vertexGamma1_le_maxAbsJump (dL dM dR : ℝ) :
    vertexGamma1 dL dM dR ≤ maxAbsJump dL dM dR := by rw [vertexGamma1_def]; exact min_le_left _ _
theorem vertexGamma2_nonpos {dL dM dR : ℝ} (hM : 0 ≤ maxAbsJump dL dM dR) :
    vertexGamma2 dL dM dR ≤ 0 := by
  rw [vertexGamma2_def, neg_nonpos]; exact le_min hM (by norm_num)
theorem neg_three_eighths_le_vertexGamma2 (dL dM dR : ℝ) : -3 / 8 ≤ vertexGamma2 dL dM dR := by
  rw [vertexGamma2_def]; linarith [min_le_right (maxAbsJump dL dM dR) (3 / 8)]
theorem neg_maxAbsJump_le_vertexGamma2 (dL dM dR : ℝ) :
    -maxAbsJump dL dM dR ≤ vertexGamma2 dL dM dR := by
  rw [vertexGamma2_def]; linarith [min_le_left (maxAbsJump dL dM dR) (3 / 8)]
theorem vertexGamma2_le_neg_vertexGamma1 (dL dM dR : ℝ) :
    vertexGamma2 dL dM dR ≤ -vertexGamma1 dL dM dR := by
  rw [vertexGamma2_def, vertexGamma1_def]
  have hle : min (maxAbsJump dL dM dR) (1 / 8) ≤ min (maxAbsJump dL dM dR) (3 / 8) :=
    le_min (min_le_left _ _) (le_trans (min_le_right _ _) (by norm_num))
  linarith
theorem vertexGamma2_le_vertexGamma1 {dL dM dR : ℝ} (hM : 0 ≤ maxAbsJump dL dM dR) :
    vertexGamma2 dL dM dR ≤ vertexGamma1 dL dM dR :=
  le_trans (vertexGamma2_nonpos hM) (vertexGamma1_nonneg hM)

/-- Every perturbation in the adaptive box $[\gamma_2, \gamma_1]^2$ is consistent and bounded in
both coordinates by `maxAbsJump dL dM dR`. -/
theorem boxH_subset_consistent {dL dM dR : ℝ} {c : ℝ × ℝ}
    (h1l : vertexGamma2 dL dM dR ≤ c.1) (h1u : c.1 ≤ vertexGamma1 dL dM dR)
    (h2l : vertexGamma2 dL dM dR ≤ c.2) (h2u : c.2 ≤ vertexGamma1 dL dM dR) :
    IsConsistentPerturbation c ∧ |c.1| ≤ maxAbsJump dL dM dR ∧ |c.2| ≤ maxAbsJump dL dM dR := by
  have hg1_u := vertexGamma1_le dL dM dR; have hg1_M := vertexGamma1_le_maxAbsJump dL dM dR
  have hg2_l := neg_three_eighths_le_vertexGamma2 dL dM dR
  have hg2_M := neg_maxAbsJump_le_vertexGamma2 dL dM dR
  refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  rw [isConsistentPerturbation_def]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Boundary Projection Point and Vertex Selection Algorithm -/

/-- Orthogonal projection of the origin onto the boundary line $\mathcal{L} = 1$, parameterized
by $\psi^-$. -/
noncomputable def spWenoProjPoint (pMinus : ℝ) : ℝ × ℝ :=
  let xh := (pMinus ^ 2 + pMinus) / (8 * (pMinus ^ 2 + 1))
  (xh, (1 / 8) * (1 + pMinus) - xh * pMinus)
theorem spWenoProjPoint_def (pMinus : ℝ) :
    spWenoProjPoint pMinus =
      let xh := (pMinus ^ 2 + pMinus) / (8 * (pMinus ^ 2 + 1))
      (xh, (1 / 8) * (1 + pMinus) - xh * pMinus) := by rfl
@[simp, grind =] theorem spWenoProjPoint_fst (pMinus : ℝ) :
    (spWenoProjPoint pMinus).1 = (pMinus ^ 2 + pMinus) / (8 * (pMinus ^ 2 + 1)) := by rfl

/-- Simplified closed form for the second coordinate of `spWenoProjPoint`. -/
@[simp, grind =] theorem spWenoProjPoint_snd_eq (pMinus : ℝ) :
    (spWenoProjPoint pMinus).2 = (1 + pMinus) / (8 * (pMinus ^ 2 + 1)) := by
  rw [spWenoProjPoint_def]; dsimp only
  have hden : 8 * (pMinus ^ 2 + 1) ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Consistency of `spWenoProjPoint pMinus` for all `pMinus ≤ 0`. -/
theorem spWenoProjPoint_isConsistent {pMinus : ℝ} (hp : pMinus ≤ 0) :
    IsConsistentPerturbation (spWenoProjPoint pMinus) := by
  rw [isConsistentPerturbation_def, spWenoProjPoint_fst, spWenoProjPoint_snd_eq]
  have hden : 0 < 8 * (pMinus ^ 2 + 1) := by positivity
  have hq1 : 0 ≤ 4 * pMinus ^ 2 + pMinus + 3 := by nlinarith [sq_nonneg (2 * pMinus + 1 / 4)]
  have hq2 : 0 ≤ 3 * pMinus ^ 2 + pMinus + 4 := by nlinarith [sq_nonneg (pMinus + 1 / 6)]
  exact ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by linarith),
    (le_div_iff₀ hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by nlinarith)⟩

/-- The projection point lies on the zero-jump line `signPropFactor a b _ = 0` for all `b ≠ 1`. -/
theorem signPropFactor_spWenoProjPoint {a b : ℝ} (hb : b ≠ 1) :
    signPropFactor a b (spWenoProjPoint (psiRatioMinus a b)) = 0 := by
  have hb' : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  rw [signPropFactor_def, spWenoWt0_def, spWenoW1_def, spWenoW0_def, spWenoProjPoint_def]
  dsimp only; rw [psiRatioMinus_eq_psiRatioPlus_swap, psiRatioPlus_def]; field_simp [hb']; ring

/-- The projection point lies on the line $\mathcal{L} = 1$ whenever $a \ne 1$ and $b \ne 1$. -/
theorem spWenoL_spWenoProjPoint {a b : ℝ} (ha : a ≠ 1) (hb : b ≠ 1) :
    spWenoL a b (spWenoProjPoint (psiRatioMinus a b)) = 1 := by
  have hsf := signPropFactor_spWenoProjPoint (a := a) hb
  by_cases hpsi : psiRatioPlus a b = -1
  · rw [signPropFactor_eq_spWenoL_of_eq_neg_one ha hpsi] at hsf
    linarith [(mul_eq_zero.mp hsf).resolve_left
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ha.symm))]
  · rw [signPropFactor_eq_spWenoL_of_ne_neg_one ha hb hpsi] at hsf
    have hsum : (2 - a - b) / 4 ≠ 0 := fun h0 ↦ hpsi (by
      rw [psiRatioPlus_def, show 1 - b = -(1 - a) by linarith,
        neg_div_self (sub_ne_zero.mpr ha.symm)])
    linarith [(mul_eq_zero.mp hsf).resolve_left hsum]

/-- Sign-feasibility of `spWenoProjPoint (psiRatioMinus a b)` whenever $\psi^+(a, b) < 0$. -/
theorem spWenoProjPoint_isSignFeasible {a b : ℝ} (hpsi : psiRatioPlus a b < 0) :
    IsSignFeasible a b (spWenoProjPoint (psiRatioMinus a b)) := by
  have hb : b ≠ 1 := fun h ↦ by rw [psiRatioPlus_def, h, sub_self, zero_div] at hpsi; linarith
  have hpMinus : psiRatioMinus a b < 0 := by
    rw [psiRatioMinus_def]; exact div_neg_of_pos_of_neg zero_lt_one hpsi
  rw [isSignFeasible_def, signPropFactor_spWenoProjPoint hb]
  exact ⟨spWenoProjPoint_isConsistent hpMinus.le, le_refl 0⟩

/-- Explicit $\mathcal{O}(|1 + \psi^-|)$ bound on the first coordinate of `spWenoProjPoint`. -/
theorem abs_spWenoProjPoint_fst_le (p : ℝ) : |(spWenoProjPoint p).1| ≤ |1 + p| / 16 := by
  rw [spWenoProjPoint_fst, show p ^ 2 + p = p * (1 + p) by ring, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 8 * (p ^ 2 + 1)),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  have h2p : 2 * |p| ≤ p ^ 2 + 1 := by nlinarith [sq_nonneg (|p| - 1), sq_abs p]
  nlinarith [abs_nonneg (1 + p)]

/-- Explicit $\mathcal{O}(|1 + \psi^-|)$ bound on the second coordinate of `spWenoProjPoint`. -/
theorem abs_spWenoProjPoint_snd_le (p : ℝ) : |(spWenoProjPoint p).2| ≤ |1 + p| / 8 := by
  rw [spWenoProjPoint_snd_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * (p ^ 2 + 1)),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg p, abs_nonneg (1 + p)]

/-- Five-vertex convex feasible-region selection map $\mathcal{V} : \mathbb{R}^5 \to
(\mathbb{R}^2)^5$ covering all twelve leaf branches across the six jump-ratio subdomains. -/
noncomputable def vertexSelectionAlg (s : Fin 5 → ℝ) : Fin 5 → ℝ × ℝ :=
  let thetaMinus := s 0
  let thetaPlus := s 1
  let g1 := vertexGamma1 (s 2) (s 3) (s 4)
  let g2 := vertexGamma2 (s 2) (s 3) (s 4)
  let pPlus := psiRatioPlus thetaPlus thetaMinus
  let pMinus := psiRatioMinus thetaPlus thetaMinus
  if 1 < thetaMinus ∧ 1 < thetaPlus then
    ![(1 / 8, 1 / 8), (1 / 8, 1 / 8), (1 / 8, 1 / 8), (1 / 8, 1 / 8), (1 / 8, 1 / 8)]
  else if 1 < thetaMinus ∧ thetaPlus < 1 then
    if pPlus < -1 then
      let xStar := (1 / 8) * (1 + pPlus) - g1 * pPlus
      if xStar < g2 then
        let pt := spWenoProjPoint pMinus; ![pt, pt, pt, pt, pt]
      else
        let yStar2 := (1 / 8) * (1 + pMinus) - g1 * pMinus
        let xc := (2 * g2 + xStar) / 3; let yc := (2 * g1 + yStar2) / 3
        ![(g2, g1), (xStar, g1), (g2, yStar2), (xc, yc), (xc, yc)]
    else
      let yStar := (1 / 8) * (1 + pMinus) - g1 * pMinus
      let xStar2 := (1 / 8) * (1 + pPlus) - g2 * pPlus
      if yStar < g2 then ![(g2, g1), (g1, g1), (g2, g2), (g1, g2), (0, 0)]
      else ![(g2, g1), (g1, g1), (g2, g2), (g1, yStar), (xStar2, g2)]
  else if thetaMinus < 1 ∧ 1 < thetaPlus then
    if pPlus < -1 then
      let xStar := (1 / 8) * (1 + pPlus) - g1 * pPlus
      let yStar3 := (1 / 8) * (1 + pMinus) - g2 * pMinus
      if xStar < g2 then ![(g2, g1), (g1, g1), (g2, g2), (g1, g2), (0, 0)]
      else ![(g1, g2), (g1, g1), (g2, g2), (xStar, g1), (g2, yStar3)]
    else
      let yStar := (1 / 8) * (1 + pMinus) - g1 * pMinus
      if yStar < g2 then
        let pt := spWenoProjPoint pMinus; ![pt, pt, pt, pt, pt]
      else
        let xStar3 := (1 / 8) * (1 + pPlus) - g1 * pPlus
        let xc := (2 * g1 + xStar3) / 3; let yc := (2 * g2 + yStar) / 3
        ![(g1, g2), (xStar3, g2), (g1, yStar), (xc, yc), (xc, yc)]
  else if thetaMinus = 1 ∧ 1 < thetaPlus then
    ![(1 / 8, -3 / 8), (1 / 8, 1 / 8), (1 / 8, 1 / 8), (1 / 8, -3 / 8), (1 / 8, -1 / 8)]
  else if thetaPlus = 1 ∧ 1 < thetaMinus then
    ![(1 / 8, 1 / 8), (1 / 8, 1 / 8), (-3 / 8, 1 / 8), (-3 / 8, 1 / 8), (-1 / 8, 1 / 8)]
  else
    ![(1 / 8, 1 / 8), (1 / 8, -3 / 8), (-3 / 8, -3 / 8), (-3 / 8, 1 / 8), (-1 / 8, -1 / 8)]

theorem vertexSelectionAlg_def (s : Fin 5 → ℝ) :
    vertexSelectionAlg s =
      let thetaMinus := s 0
      let thetaPlus := s 1
      let g1 := vertexGamma1 (s 2) (s 3) (s 4)
      let g2 := vertexGamma2 (s 2) (s 3) (s 4)
      let pPlus := psiRatioPlus thetaPlus thetaMinus
      let pMinus := psiRatioMinus thetaPlus thetaMinus
      if 1 < thetaMinus ∧ 1 < thetaPlus then
        ![(1 / 8, 1 / 8), (1 / 8, 1 / 8), (1 / 8, 1 / 8), (1 / 8, 1 / 8), (1 / 8, 1 / 8)]
      else if 1 < thetaMinus ∧ thetaPlus < 1 then
        if pPlus < -1 then
          let xStar := (1 / 8) * (1 + pPlus) - g1 * pPlus
          if xStar < g2 then
            let pt := spWenoProjPoint pMinus; ![pt, pt, pt, pt, pt]
          else
            let yStar2 := (1 / 8) * (1 + pMinus) - g1 * pMinus
            let xc := (2 * g2 + xStar) / 3; let yc := (2 * g1 + yStar2) / 3
            ![(g2, g1), (xStar, g1), (g2, yStar2), (xc, yc), (xc, yc)]
        else
          let yStar := (1 / 8) * (1 + pMinus) - g1 * pMinus
          let xStar2 := (1 / 8) * (1 + pPlus) - g2 * pPlus
          if yStar < g2 then ![(g2, g1), (g1, g1), (g2, g2), (g1, g2), (0, 0)]
          else ![(g2, g1), (g1, g1), (g2, g2), (g1, yStar), (xStar2, g2)]
      else if thetaMinus < 1 ∧ 1 < thetaPlus then
        if pPlus < -1 then
          let xStar := (1 / 8) * (1 + pPlus) - g1 * pPlus
          let yStar3 := (1 / 8) * (1 + pMinus) - g2 * pMinus
          if xStar < g2 then ![(g2, g1), (g1, g1), (g2, g2), (g1, g2), (0, 0)]
          else ![(g1, g2), (g1, g1), (g2, g2), (xStar, g1), (g2, yStar3)]
        else
          let yStar := (1 / 8) * (1 + pMinus) - g1 * pMinus
          if yStar < g2 then
            let pt := spWenoProjPoint pMinus; ![pt, pt, pt, pt, pt]
          else
            let xStar3 := (1 / 8) * (1 + pPlus) - g1 * pPlus
            let xc := (2 * g1 + xStar3) / 3; let yc := (2 * g2 + yStar) / 3
            ![(g1, g2), (xStar3, g2), (g1, yStar), (xc, yc), (xc, yc)]
      else if thetaMinus = 1 ∧ 1 < thetaPlus then
        ![(1 / 8, -3 / 8), (1 / 8, 1 / 8), (1 / 8, 1 / 8), (1 / 8, -3 / 8), (1 / 8, -1 / 8)]
      else if thetaPlus = 1 ∧ 1 < thetaMinus then
        ![(1 / 8, 1 / 8), (1 / 8, 1 / 8), (-3 / 8, 1 / 8), (-3 / 8, 1 / 8), (-1 / 8, 1 / 8)]
      else
        ![(1 / 8, 1 / 8), (1 / 8, -3 / 8), (-3 / 8, -3 / 8), (-3 / 8, 1 / 8),
          (-1 / 8, -1 / 8)] := by rfl

/-- Stencil vertex map $\mathcal{V}(\mathcal{S}(X))$ producing five feasible perturbation
vertices from a four-cell stencil $X$. -/
noncomputable def vertexMapV (X : Fin 4 → ℝ) : Fin 5 → ℝ × ℝ :=
  vertexSelectionAlg (featureMapS X)
theorem vertexMapV_def (X : Fin 4 → ℝ) :
    vertexMapV X = vertexSelectionAlg (featureMapS X) := by rfl
@[simp, grind =] theorem vertexMapV_apply (X : Fin 4 → ℝ) (k : Fin 5) :
    vertexMapV X k = vertexSelectionAlg (featureMapS X) k := by rfl

/-- Negation invariance of `vertexMapV`. -/
theorem vertexMapV_neg (X : Fin 4 → ℝ) : vertexMapV (-X) = vertexMapV X := by
  rw [vertexMapV_def, vertexMapV_def, featureMapS_neg]

/-- Weighted combination $\sum_{k=0}^4 \alpha_k \nu_k$ of five vertices in $\mathbb{R}^2$. -/
noncomputable def vertexConvexComb (verts : Fin 5 → ℝ × ℝ) (α : Fin 5 → ℝ) : ℝ × ℝ :=
  (∑ k : Fin 5, α k * (verts k).1, ∑ k : Fin 5, α k * (verts k).2)
theorem vertexConvexComb_def (verts : Fin 5 → ℝ × ℝ) (α : Fin 5 → ℝ) :
    vertexConvexComb verts α =
      (∑ k : Fin 5, α k * (verts k).1, ∑ k : Fin 5, α k * (verts k).2) := by rfl
@[simp, grind =] theorem vertexConvexComb_fst (verts : Fin 5 → ℝ × ℝ) (α : Fin 5 → ℝ) :
    (vertexConvexComb verts α).1 = ∑ k : Fin 5, α k * (verts k).1 := by rfl
@[simp, grind =] theorem vertexConvexComb_snd (verts : Fin 5 → ℝ × ℝ) (α : Fin 5 → ℝ) :
    (vertexConvexComb verts α).2 = ∑ k : Fin 5, α k * (verts k).2 := by rfl

/-! ### Branch Equations and Universal Sign-Feasibility of Vertex Selection -/

private lemma vertexSelectionAlg_case2a_tri_eq {s : Fin 5 → ℝ}
    (h0 : 1 < s 0) (h1 : s 1 < 1) (hp : psiRatioPlus (s 1) (s 0) < -1)
    (hx : vertexGamma2 (s 2) (s 3) (s 4) ≤ (1 / 8) * (1 + psiRatioPlus (s 1) (s 0)) -
      vertexGamma1 (s 2) (s 3) (s 4) * psiRatioPlus (s 1) (s 0)) :
    let g1 := vertexGamma1 (s 2) (s 3) (s 4); let g2 := vertexGamma2 (s 2) (s 3) (s 4)
    let xStar := (1 / 8) * (1 + psiRatioPlus (s 1) (s 0)) - g1 * psiRatioPlus (s 1) (s 0)
    let yStar2 := (1 / 8) * (1 + psiRatioMinus (s 1) (s 0)) - g1 * psiRatioMinus (s 1) (s 0)
    vertexSelectionAlg s = ![(g2, g1), (xStar, g1), (g2, yStar2),
      ((2 * g2 + xStar) / 3, (2 * g1 + yStar2) / 3),
      ((2 * g2 + xStar) / 3, (2 * g1 + yStar2) / 3)] := by
  unfold vertexSelectionAlg; dsimp only
  rw [ite_false_eq (fun h ↦ by linarith [h.2]), ite_true_eq ⟨h0, h1⟩, ite_true_eq hp,
    ite_false_eq (not_lt.mpr hx)]

private lemma vertexSelectionAlg_case3a_tri_eq {s : Fin 5 → ℝ}
    (h0 : s 0 < 1) (h1 : 1 < s 1) (hp : -1 ≤ psiRatioPlus (s 1) (s 0))
    (hy : vertexGamma2 (s 2) (s 3) (s 4) ≤ (1 / 8) * (1 + psiRatioMinus (s 1) (s 0)) -
      vertexGamma1 (s 2) (s 3) (s 4) * psiRatioMinus (s 1) (s 0)) :
    let g1 := vertexGamma1 (s 2) (s 3) (s 4); let g2 := vertexGamma2 (s 2) (s 3) (s 4)
    let yStar := (1 / 8) * (1 + psiRatioMinus (s 1) (s 0)) - g1 * psiRatioMinus (s 1) (s 0)
    let xStar3 := (1 / 8) * (1 + psiRatioPlus (s 1) (s 0)) - g1 * psiRatioPlus (s 1) (s 0)
    vertexSelectionAlg s = ![(g1, g2), (xStar3, g2), (g1, yStar),
      ((2 * g1 + xStar3) / 3, (2 * g2 + yStar) / 3),
      ((2 * g1 + xStar3) / 3, (2 * g2 + yStar) / 3)] := by
  unfold vertexSelectionAlg; dsimp only
  rw [ite_false_eq (fun h ↦ by linarith [h.1]), ite_false_eq (fun h ↦ by linarith [h.1]),
    ite_true_eq ⟨h0, h1⟩, ite_false_eq (not_lt.mpr hp), ite_false_eq (not_lt.mpr hy)]

private lemma isSignFeasible_centroid3 {a b : ℝ} {v0 v1 v2 : ℝ × ℝ}
    (h0 : IsSignFeasible a b v0) (h1 : IsSignFeasible a b v1) (h2 : IsSignFeasible a b v2) :
    IsSignFeasible a b ((v0.1 + v1.1 + v2.1) / 3, (v0.2 + v1.2 + v2.2) / 3) := by
  have hmid : IsSignFeasible a b ((1 / 2 : ℝ) • v0 + (1 / 2 : ℝ) • v1) :=
    convex_isSignFeasible a b h0 h1 (by norm_num) (by norm_num) (by norm_num)
  have hc : IsSignFeasible a b
      ((2 / 3 : ℝ) • ((1 / 2 : ℝ) • v0 + (1 / 2 : ℝ) • v1) + (1 / 3 : ℝ) • v2) :=
    convex_isSignFeasible a b hmid h2 (by norm_num) (by norm_num) (by norm_num)
  have heq : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • v0 + (1 / 2 : ℝ) • v1) + (1 / 3 : ℝ) • v2 =
      ((v0.1 + v1.1 + v2.1) / 3, (v0.2 + v1.2 + v2.2) / 3) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring
  rwa [heq] at hc

private lemma dual_line_bound {p q g1 g2 : ℝ} (hpq : p * q = 1) (hq : q < 0)
    (h : g2 ≤ (1 / 8) * (1 + p) - g1 * p) : (1 / 8) * (1 + q) - g2 * q ≤ g1 := by
  have hmul : g2 * (-q) ≤ ((1 / 8) * (1 + p) - g1 * p) * (-q) :=
    mul_le_mul_of_nonneg_right h (by linarith)
  have hrhs : ((1 / 8) * (1 + p) - g1 * p) * (-q) = g1 - (1 / 8) * (1 + q) := by
    calc ((1 / 8) * (1 + p) - g1 * p) * (-q)
      _ = -(1 / 8) * q - (1 / 8) * (p * q) + g1 * (p * q) := by ring
      _ = g1 - (1 / 8) * (1 + q) := by rw [hpq]; ring
  linarith

private lemma pMinus_gt_neg_one_of_pPlus_lt {a b : ℝ} (hpsi : psiRatioPlus a b < -1) :
    -1 < psiRatioMinus a b ∧ psiRatioMinus a b < 0 := by
  have hp_neg : psiRatioPlus a b < 0 := by linarith
  refine ⟨?_, by rw [psiRatioMinus_def]; exact div_neg_of_pos_of_neg zero_lt_one hp_neg⟩
  rw [psiRatioMinus_def, lt_div_iff_of_neg hp_neg]; linarith

private lemma pMinus_le_neg_one_of_pPlus_ge {a b : ℝ} (hp_ge : -1 ≤ psiRatioPlus a b)
    (hp_neg : psiRatioPlus a b < 0) : psiRatioMinus a b ≤ -1 := by
  rw [psiRatioMinus_def, div_le_iff_of_neg hp_neg]; linarith

private lemma pent_line_bounds {p q g1 g2 : ℝ} (hpq : p * q = 1) (hp : p ≤ -1)
    (hq_ge : -1 ≤ q) (hq_neg : q < 0) (hg1_u : g1 ≤ 1 / 8) (hg2_0 : g2 ≤ 0)
    (h : g2 ≤ (1 / 8) * (1 + p) - g1 * p) :
    (g2 ≤ (1 / 8) * (1 + p) - g1 * p ∧ (1 / 8) * (1 + p) - g1 * p ≤ g1) ∧
    (g2 ≤ (1 / 8) * (1 + q) - g2 * q ∧ (1 / 8) * (1 + q) - g2 * q ≤ g1) := by
  have h1 : (1 / 8) * (1 + p) - g1 * p ≤ g1 := by
    have : g1 - ((1 / 8) * (1 + p) - g1 * p) = (g1 - 1 / 8) * (1 + p) := by ring
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show g1 - 1 / 8 ≤ 0 by linarith)
      (show 1 + p ≤ 0 by linarith)]
  have h2 : g2 ≤ (1 / 8) * (1 + q) - g2 * q := by
    have : ((1 / 8) * (1 + q) - g2 * q) - g2 = (1 / 8 - g2) * (1 + q) := by ring
    nlinarith [mul_nonneg (show 0 ≤ 1 / 8 - g2 by linarith) (show 0 ≤ 1 + q by linarith)]
  exact ⟨⟨h, h1⟩, ⟨h2, dual_line_bound hpq hq_neg h⟩⟩

private lemma flipped_tri_coord_bound {p q g1 g2 M : ℝ} (hpq : p * q = 1) (hp : p ≤ -1)
    (hq_ge : -1 ≤ q) (hq_neg : q < 0) (hg1_0 : 0 ≤ g1) (hg1_u : g1 ≤ 1 / 8) (hg1_M : g1 ≤ M)
    (hg2_0 : g2 ≤ 0) (hg2_M : -M ≤ g2) (h : g2 ≤ (1 / 8) * (1 + p) - g1 * p) :
    let u := (1 / 8) * (1 + p) - g1 * p; let w := (1 / 8) * (1 + q) - g1 * q
    (g2 ≤ u ∧ u ≤ g1) ∧ (0 ≤ w ∧ w ≤ 3 * M) := by
  intro u w
  have hu_le : u ≤ g1 := by
    have : g1 - u = (g1 - 1 / 8) * (1 + p) := by dsimp [u]; ring
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show g1 - 1 / 8 ≤ 0 by linarith)
      (show 1 + p ≤ 0 by linarith)]
  have hdual := dual_line_bound hpq hq_neg h
  have hw_ge : g1 ≤ w := by
    have : w - g1 = (1 / 8 - g1) * (1 + q) := by dsimp [w]; ring
    nlinarith [mul_nonneg (show 0 ≤ 1 / 8 - g1 by linarith) (show 0 ≤ 1 + q by linarith)]
  have h1' : g2 * q ≤ -g2 := by nlinarith [hq_ge, hg2_0]
  have h2' : -g1 * q ≤ g1 := by nlinarith [hq_ge, hg1_0]
  have hw_sum : w ≤ 2 * g1 - g2 := by dsimp [w]; linarith
  exact ⟨⟨h, hu_le⟩, ⟨by linarith, by linarith⟩⟩

private lemma case2a_tri_isSignFeasible {a b dL dM dR : ℝ} (ha : a < 1) (hb : 1 < b)
    (hM : 0 ≤ maxAbsJump dL dM dR) (hpsi : psiRatioPlus a b < -1)
    (hx : vertexGamma2 dL dM dR ≤ (1 / 8) * (1 + psiRatioPlus a b) -
      vertexGamma1 dL dM dR * psiRatioPlus a b) (k : Fin 5) :
    let g1 := vertexGamma1 dL dM dR; let g2 := vertexGamma2 dL dM dR
    let xStar := (1 / 8) * (1 + psiRatioPlus a b) - g1 * psiRatioPlus a b
    let yStar2 := (1 / 8) * (1 + psiRatioMinus a b) - g1 * psiRatioMinus a b
    IsSignFeasible a b (![(g2, g1), (xStar, g1), (g2, yStar2),
      ((2 * g2 + xStar) / 3, (2 * g1 + yStar2) / 3),
      ((2 * g2 + xStar) / 3, (2 * g1 + yStar2) / 3)] k) := by
  intro g1 g2 xStar yStar2
  have hg1_0 := vertexGamma1_nonneg hM; have hg1_u := vertexGamma1_le dL dM dR
  have hg2_l := neg_three_eighths_le_vertexGamma2 dL dM dR; have hg2_0 := vertexGamma2_nonpos hM
  obtain ⟨hpm_gt, hpm_neg⟩ := pMinus_gt_neg_one_of_pPlus_lt hpsi
  have hx_le : xStar ≤ g1 := by
    have : g1 - xStar = (g1 - 1 / 8) * (1 + psiRatioPlus a b) := by dsimp [xStar]; ring
    nlinarith
  have hy_ge : g1 ≤ yStar2 := by
    have : yStar2 - g1 = (1 / 8 - g1) * (1 + psiRatioMinus a b) := by dsimp [yStar2]; ring
    nlinarith
  have hy_le : yStar2 ≤ 1 / 8 := by
    have : 1 / 8 - yStar2 = (g1 - 1 / 8) * psiRatioMinus a b := by dsimp [yStar2]; ring
    nlinarith
  have hv0 : IsSignFeasible a b (g2, g1) := by
    rw [isSignFeasible_def, (signPropFactor_nonneg_case2_iff ha hb _).1]
    exact ⟨(boxH_subset_consistent (le_refl g2) (by linarith) (by linarith) (le_refl g1)).1,
      by linarith⟩
  have hv1 : IsSignFeasible a b (xStar, g1) := by
    rw [isSignFeasible_def, (signPropFactor_nonneg_case2_iff ha hb _).1]
    exact ⟨(boxH_subset_consistent hx hx_le (by linarith) (le_refl g1)).1,
      by dsimp [xStar]; linarith⟩
  have hv2 : IsSignFeasible a b (g2, yStar2) := by
    rw [isSignFeasible_def, (signPropFactor_nonneg_case2_iff ha hb _).1,
      (signPropFactor_nonneg_case2_iff ha hb _).2]
    exact ⟨by rw [isConsistentPerturbation_def]; exact ⟨hg2_l, by linarith, by linarith, hy_le⟩,
      by dsimp [yStar2]; nlinarith⟩
  have hvc : IsSignFeasible a b ((2 * g2 + xStar) / 3, (2 * g1 + yStar2) / 3) := by
    have h := isSignFeasible_centroid3 hv0 hv1 hv2
    have heq : ((g2 + xStar + g2) / 3, (g1 + g1 + yStar2) / 3) =
        ((2 * g2 + xStar) / 3, (2 * g1 + yStar2) / 3) := by ext <;> ring
    rwa [heq] at h
  revert k; rw [forall_fin5_iff]; exact ⟨hv0, hv1, hv2, hvc, hvc⟩

private lemma case2b_isSignFeasible {a b dL dM dR : ℝ} (ha : a < 1) (hb : 1 < b)
    (hM : 0 ≤ maxAbsJump dL dM dR) (hp_ge : -1 ≤ psiRatioPlus a b) (k : Fin 5) :
    let g1 := vertexGamma1 dL dM dR; let g2 := vertexGamma2 dL dM dR
    let yStar := (1 / 8) * (1 + psiRatioMinus a b) - g1 * psiRatioMinus a b
    let xStar2 := (1 / 8) * (1 + psiRatioPlus a b) - g2 * psiRatioPlus a b
    IsSignFeasible a b ((if yStar < g2 then ![(g2, g1), (g1, g1), (g2, g2), (g1, g2), (0, 0)]
      else ![(g2, g1), (g1, g1), (g2, g2), (g1, yStar), (xStar2, g2)]) k) := by
  intro g1 g2 yStar xStar2
  have hg1_0 := vertexGamma1_nonneg hM; have hg2_0 := vertexGamma2_nonpos hM
  have hg21 : g2 ≤ g1 := le_trans hg2_0 hg1_0
  have hp_neg : psiRatioPlus a b < 0 := by
    rw [psiRatioPlus_def]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hpm_neg : psiRatioMinus a b < 0 := by
    rw [psiRatioMinus_def]; exact div_neg_of_pos_of_neg zero_lt_one hp_neg
  split_ifs with hy
  · have hbox : ∀ c : ℝ × ℝ, g2 ≤ c.1 → c.1 ≤ g1 → g2 ≤ c.2 → c.2 ≤ g1 →
        IsSignFeasible a b c := by
      intro c h1l h1u h2l h2u
      rw [isSignFeasible_def, (signPropFactor_nonneg_case2_iff ha hb c).1,
        (signPropFactor_nonneg_case2_iff ha hb c).2]
      exact ⟨(boxH_subset_consistent h1l h1u h2l h2u).1, by dsimp [yStar] at hy; nlinarith⟩
    revert k; rw [forall_fin5_iff]
    exact ⟨hbox _ (le_refl g2) hg21 hg21 (le_refl g1), hbox _ hg21 (le_refl g1) hg21 (le_refl g1),
      hbox _ (le_refl g2) hg21 (le_refl g2) hg21, hbox _ hg21 (le_refl g1) (le_refl g2) hg21,
      hbox _ hg2_0 hg1_0 hg2_0 hg1_0⟩
  · have hmul : psiRatioMinus a b * psiRatioPlus a b = 1 := by
      rw [mul_comm]; exact psiRatioPlus_mul_psiRatioMinus (ne_of_lt ha) (ne_of_gt hb)
    obtain ⟨⟨hy_ge, hy_le⟩, ⟨hx_ge, hx_le⟩⟩ := pent_line_bounds hmul
      (pMinus_le_neg_one_of_pPlus_ge hp_ge hp_neg) hp_ge hp_neg (vertexGamma1_le _ _ _) hg2_0
      (not_lt.mp hy)
    revert k; rw [forall_fin5_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isSignFeasible_def, (signPropFactor_nonneg_case2_iff ha hb _).1,
        (signPropFactor_nonneg_case2_iff ha hb _).2]
      exact ⟨(boxH_subset_consistent (le_refl g2) hg21 hg21 (le_refl g1)).1, by nlinarith⟩
    · rw [isSignFeasible_def, (signPropFactor_nonneg_case2_iff ha hb _).1,
        (signPropFactor_nonneg_case2_iff ha hb _).2]
      exact ⟨(boxH_subset_consistent hg21 (le_refl g1) hg21 (le_refl g1)).1, hy_le⟩
    · rw [isSignFeasible_def, (signPropFactor_nonneg_case2_iff ha hb _).1]
      exact ⟨(boxH_subset_consistent (le_refl g2) hg21 (le_refl g2) hg21).1, by linarith⟩
    · rw [isSignFeasible_def, (signPropFactor_nonneg_case2_iff ha hb _).1,
        (signPropFactor_nonneg_case2_iff ha hb _).2]
      exact ⟨(boxH_subset_consistent hg21 (le_refl g1) hy_ge hy_le).1, le_refl yStar⟩
    · rw [isSignFeasible_def, (signPropFactor_nonneg_case2_iff ha hb _).1]
      exact ⟨(boxH_subset_consistent hx_ge hx_le (le_refl g2) hg21).1,
        by dsimp [xStar2]; linarith⟩

private lemma case3b_isSignFeasible {a b dL dM dR : ℝ} (ha : 1 < a) (hb : b < 1)
    (hM : 0 ≤ maxAbsJump dL dM dR) (hpsi : psiRatioPlus a b < -1) (k : Fin 5) :
    let g1 := vertexGamma1 dL dM dR; let g2 := vertexGamma2 dL dM dR
    let xStar := (1 / 8) * (1 + psiRatioPlus a b) - g1 * psiRatioPlus a b
    let yStar3 := (1 / 8) * (1 + psiRatioMinus a b) - g2 * psiRatioMinus a b
    IsSignFeasible a b ((if xStar < g2 then ![(g2, g1), (g1, g1), (g2, g2), (g1, g2), (0, 0)]
      else ![(g1, g2), (g1, g1), (g2, g2), (xStar, g1), (g2, yStar3)]) k) := by
  intro g1 g2 xStar yStar3
  have hg1_0 := vertexGamma1_nonneg hM; have hg2_0 := vertexGamma2_nonpos hM
  have hg21 : g2 ≤ g1 := le_trans hg2_0 hg1_0
  have hp_neg : psiRatioPlus a b < 0 := by linarith
  split_ifs with hx
  · have hbox : ∀ c : ℝ × ℝ, g2 ≤ c.1 → c.1 ≤ g1 → g2 ≤ c.2 → c.2 ≤ g1 →
        IsSignFeasible a b c := by
      intro c h1l h1u h2l h2u
      rw [isSignFeasible_def, (signPropFactor_nonneg_case3_iff ha hb c).1]
      exact ⟨(boxH_subset_consistent h1l h1u h2l h2u).1, by dsimp [xStar] at hx; nlinarith⟩
    revert k; rw [forall_fin5_iff]
    exact ⟨hbox _ (le_refl g2) hg21 hg21 (le_refl g1), hbox _ hg21 (le_refl g1) hg21 (le_refl g1),
      hbox _ (le_refl g2) hg21 (le_refl g2) hg21, hbox _ hg21 (le_refl g1) (le_refl g2) hg21,
      hbox _ hg2_0 hg1_0 hg2_0 hg1_0⟩
  · obtain ⟨hpm_gt, hpm_neg⟩ := pMinus_gt_neg_one_of_pPlus_lt hpsi
    obtain ⟨⟨hx_ge, hx_le⟩, ⟨hy_ge, hy_le⟩⟩ := pent_line_bounds
      (psiRatioPlus_mul_psiRatioMinus (ne_of_gt ha) (ne_of_lt hb)) hpsi.le hpm_gt.le hpm_neg
      (vertexGamma1_le _ _ _) hg2_0 (not_lt.mp hx)
    revert k; rw [forall_fin5_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isSignFeasible_def, (signPropFactor_nonneg_case3_iff ha hb _).1]
      exact ⟨(boxH_subset_consistent hg21 (le_refl g1) (le_refl g2) hg21).1, by nlinarith⟩
    · rw [isSignFeasible_def, (signPropFactor_nonneg_case3_iff ha hb _).1]
      exact ⟨(boxH_subset_consistent hg21 (le_refl g1) hg21 (le_refl g1)).1, by linarith⟩
    · rw [isSignFeasible_def, (signPropFactor_nonneg_case3_iff ha hb _).1,
        (signPropFactor_nonneg_case3_iff ha hb _).2]
      exact ⟨(boxH_subset_consistent (le_refl g2) hg21 (le_refl g2) hg21).1, hy_ge⟩
    · rw [isSignFeasible_def, (signPropFactor_nonneg_case3_iff ha hb _).1]
      exact ⟨(boxH_subset_consistent hx_ge hx_le hg21 (le_refl g1)).1, by dsimp [xStar]; linarith⟩
    · rw [isSignFeasible_def, (signPropFactor_nonneg_case3_iff ha hb _).1,
        (signPropFactor_nonneg_case3_iff ha hb _).2]
      exact ⟨(boxH_subset_consistent (le_refl g2) hg21 hy_ge hy_le).1, le_refl yStar3⟩

private lemma case3a_tri_isSignFeasible {a b dL dM dR : ℝ} (ha : 1 < a) (hb : b < 1)
    (hM : 0 ≤ maxAbsJump dL dM dR) (hp_ge : -1 ≤ psiRatioPlus a b)
    (hy : vertexGamma2 dL dM dR ≤ (1 / 8) * (1 + psiRatioMinus a b) -
      vertexGamma1 dL dM dR * psiRatioMinus a b) (k : Fin 5) :
    let g1 := vertexGamma1 dL dM dR; let g2 := vertexGamma2 dL dM dR
    let yStar := (1 / 8) * (1 + psiRatioMinus a b) - g1 * psiRatioMinus a b
    let xStar3 := (1 / 8) * (1 + psiRatioPlus a b) - g1 * psiRatioPlus a b
    IsSignFeasible a b (![(g1, g2), (xStar3, g2), (g1, yStar),
      ((2 * g1 + xStar3) / 3, (2 * g2 + yStar) / 3),
      ((2 * g1 + xStar3) / 3, (2 * g2 + yStar) / 3)] k) := by
  intro g1 g2 yStar xStar3
  have hg1_0 := vertexGamma1_nonneg hM; have hg1_u := vertexGamma1_le dL dM dR
  have hg2_l := neg_three_eighths_le_vertexGamma2 dL dM dR; have hg2_0 := vertexGamma2_nonpos hM
  have hp_neg : psiRatioPlus a b < 0 := by
    rw [psiRatioPlus_def]; exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  have hpm_le := pMinus_le_neg_one_of_pPlus_ge hp_ge hp_neg
  have hy_le : yStar ≤ g1 := by
    have : g1 - yStar = (g1 - 1 / 8) * (1 + psiRatioMinus a b) := by dsimp [yStar]; ring
    nlinarith
  have hx_ge : g1 ≤ xStar3 := by
    have : xStar3 - g1 = (1 / 8 - g1) * (1 + psiRatioPlus a b) := by dsimp [xStar3]; ring
    nlinarith
  have hx_le : xStar3 ≤ 1 / 8 := by
    have : 1 / 8 - xStar3 = (g1 - 1 / 8) * psiRatioPlus a b := by dsimp [xStar3]; ring
    nlinarith
  have hv0 : IsSignFeasible a b (g1, g2) := by
    rw [isSignFeasible_def, (signPropFactor_nonneg_case3_iff ha hb _).1,
      (signPropFactor_nonneg_case3_iff ha hb _).2]
    exact ⟨(boxH_subset_consistent (by linarith) (le_refl g1) (le_refl g2) (by linarith)).1, hy⟩
  have hv1 : IsSignFeasible a b (xStar3, g2) := by
    rw [isSignFeasible_def, (signPropFactor_nonneg_case3_iff ha hb _).1]
    exact ⟨by rw [isConsistentPerturbation_def]; exact ⟨by linarith, hx_le, hg2_l, by linarith⟩,
      by dsimp [xStar3]; nlinarith⟩
  have hv2 : IsSignFeasible a b (g1, yStar) := by
    rw [isSignFeasible_def, (signPropFactor_nonneg_case3_iff ha hb _).1,
      (signPropFactor_nonneg_case3_iff ha hb _).2]
    exact ⟨(boxH_subset_consistent (by linarith) (le_refl g1) hy hy_le).1, le_refl yStar⟩
  have hvc : IsSignFeasible a b ((2 * g1 + xStar3) / 3, (2 * g2 + yStar) / 3) := by
    have h := isSignFeasible_centroid3 hv0 hv1 hv2
    have heq : ((g1 + xStar3 + g1) / 3, (g2 + g2 + yStar) / 3) =
        ((2 * g1 + xStar3) / 3, (2 * g2 + yStar) / 3) := by ext <;> ring
    rwa [heq] at h
  revert k; rw [forall_fin5_iff]; exact ⟨hv0, hv1, hv2, hvc, hvc⟩

/-- Every vertex produced by `vertexSelectionAlg s` is consistent and satisfies the sign-property
constraint whenever `0 ≤ maxAbsJump (s 2) (s 3) (s 4)`. -/
theorem vertexSelectionAlg_isSignFeasible {s : Fin 5 → ℝ}
    (hM : 0 ≤ maxAbsJump (s 2) (s 3) (s 4)) (k : Fin 5) :
    IsSignFeasible (s 1) (s 0) (vertexSelectionAlg s k) := by
  unfold vertexSelectionAlg; dsimp only
  by_cases h1 : 1 < s 0 ∧ 1 < s 1
  · rw [ite_true_eq h1]
    have h := (isSignFeasible_case1 h1.2 h1.1 _).1.mpr rfl
    revert k; rw [forall_fin5_iff]; exact ⟨h, h, h, h, h⟩
  · rw [ite_false_eq h1]
    by_cases h2 : 1 < s 0 ∧ s 1 < 1
    · rw [ite_true_eq h2]
      by_cases h2p : psiRatioPlus (s 1) (s 0) < -1
      · rw [ite_true_eq h2p]
        by_cases h2x : (1 / 8) * (1 + psiRatioPlus (s 1) (s 0)) -
            vertexGamma1 (s 2) (s 3) (s 4) * psiRatioPlus (s 1) (s 0) <
            vertexGamma2 (s 2) (s 3) (s 4)
        · rw [ite_true_eq h2x]
          have h := spWenoProjPoint_isSignFeasible (a := s 1) (b := s 0) (by linarith)
          revert k; rw [forall_fin5_iff]; exact ⟨h, h, h, h, h⟩
        · rw [ite_false_eq h2x]
          exact case2a_tri_isSignFeasible h2.2 h2.1 hM h2p (not_lt.mp h2x) k
      · rw [ite_false_eq h2p]
        exact case2b_isSignFeasible h2.2 h2.1 hM (not_lt.mp h2p) k
    · rw [ite_false_eq h2]
      by_cases h3 : s 0 < 1 ∧ 1 < s 1
      · rw [ite_true_eq h3]
        by_cases h3p : psiRatioPlus (s 1) (s 0) < -1
        · rw [ite_true_eq h3p]
          exact case3b_isSignFeasible h3.2 h3.1 hM h3p k
        · rw [ite_false_eq h3p]
          by_cases h3y : (1 / 8) * (1 + psiRatioMinus (s 1) (s 0)) -
              vertexGamma1 (s 2) (s 3) (s 4) * psiRatioMinus (s 1) (s 0) <
              vertexGamma2 (s 2) (s 3) (s 4)
          · rw [ite_true_eq h3y]
            have hp_neg : psiRatioPlus (s 1) (s 0) < 0 := by
              rw [psiRatioPlus_def]
              exact div_neg_of_pos_of_neg (by linarith [h3.1]) (by linarith [h3.2])
            have h := spWenoProjPoint_isSignFeasible hp_neg
            revert k; rw [forall_fin5_iff]; exact ⟨h, h, h, h, h⟩
          · rw [ite_false_eq h3y]
            exact case3a_tri_isSignFeasible h3.2 h3.1 hM (not_lt.mp h3p) (not_lt.mp h3y) k
      · rw [ite_false_eq h3]
        by_cases h4a : s 0 = 1 ∧ 1 < s 1
        · rw [ite_true_eq h4a, isSignFeasible_case4a h4a.1 h4a.2]
          revert k; rw [forall_fin5_iff]
          exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
        · rw [ite_false_eq h4a]
          by_cases h5a : s 1 = 1 ∧ 1 < s 0
          · rw [ite_true_eq h5a, isSignFeasible_case5a h5a.1 h5a.2]
            revert k; rw [forall_fin5_iff]
            exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · rw [ite_false_eq h5a]
            have hle : s 0 ≤ 1 ∧ s 1 ≤ 1 := by
              constructor <;> by_contra hgt <;> push Not at hgt
              · rcases lt_trichotomy (s 1) 1 with hlt | heq | hgt'
                · exact h2 ⟨hgt, hlt⟩
                · exact h5a ⟨heq, hgt⟩
                · exact h1 ⟨hgt, hgt'⟩
              · rcases lt_trichotomy (s 0) 1 with hlt | heq | hgt'
                · exact h3 ⟨hlt, hgt⟩
                · exact h4a ⟨heq, hgt⟩
                · exact h1 ⟨hgt', hgt⟩
            have hcons : IsConsistentPerturbation
                (![(1 / 8, 1 / 8), (1 / 8, -3 / 8), (-3 / 8, -3 / 8), (-3 / 8, 1 / 8),
                  (-1 / 8, -1 / 8)] k) := by
              revert k; rw [forall_fin5_iff]
              refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [isConsistentPerturbation_def]; norm_num)
            rcases eq_or_lt_of_le hle.1 with h0 | h0
            · exact (isSignFeasible_case4b h0 hle.2 _).mpr hcons
            · rcases eq_or_lt_of_le hle.2 with h1' | h1'
              · exact (isSignFeasible_case5b h1' hle.1 _).mpr hcons
              · exact (isSignFeasible_case6 h1' h0 _).mpr hcons

/-- Every vertex produced by `vertexSelectionAlg s` is a consistent WENO perturbation. -/
theorem vertexSelectionAlg_isConsistent {s : Fin 5 → ℝ}
    (hM : 0 ≤ maxAbsJump (s 2) (s 3) (s 4)) (k : Fin 5) :
    IsConsistentPerturbation (vertexSelectionAlg s k) :=
  ((isSignFeasible_def _ _ _).mp (vertexSelectionAlg_isSignFeasible hM k)).1

/-- Every vertex produced by `vertexMapV X` is sign-feasible for stencil `X`. -/
theorem vertexMapV_isSignFeasible (X : Fin 4 → ℝ) (k : Fin 5) :
    IsSignFeasible (jumpRatioPlus X) (jumpRatioMinusNext X) (vertexMapV X k) :=
  vertexSelectionAlg_isSignFeasible (maxAbsJump_nonneg (featureMapS_jumps_nonneg X).1) k

/-- Every vertex produced by `vertexMapV X` is a consistent WENO perturbation. -/
theorem vertexMapV_isConsistent (X : Fin 4 → ℝ) (k : Fin 5) :
    IsConsistentPerturbation (vertexMapV X k) :=
  ((isSignFeasible_def _ _ _).mp (vertexMapV_isSignFeasible X k)).1

/-! ### Convex-Hull Closure and Simplex Combinations -/

/-- A unit-sum weighted combination `vertexConvexComb verts α` coincides with
`Finset.univ.centerMass α verts`. -/
theorem vertexConvexComb_eq_centerMass (verts : Fin 5 → ℝ × ℝ) {α : Fin 5 → ℝ}
    (hsum : ∑ k : Fin 5, α k = 1) :
    vertexConvexComb verts α = Finset.univ.centerMass α verts := by
  rw [Finset.centerMass, hsum, inv_one, one_smul]
  ext
  · rw [vertexConvexComb_fst, Prod.fst_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  · rw [vertexConvexComb_snd, Prod.snd_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Any simplex-weighted combination of five vertices lies in the convex hull of their range. -/
theorem vertexConvexComb_mem_convexHull (verts : Fin 5 → ℝ × ℝ) {α : Fin 5 → ℝ}
    (hα : Finset.univ.IsSimplexWeightOn α) :
    vertexConvexComb verts α ∈ convexHull ℝ (Set.range verts) := by
  rw [vertexConvexComb_eq_centerMass verts hα.2]
  exact Finset.univ.centerMass_mem_convexHull hα.1 (by rw [hα.2]; exact zero_lt_one)
    fun k _ ↦ Set.mem_range_self k

/-- Any simplex-weighted combination of vertices contained in a convex set remains in that set. -/
theorem vertexConvexComb_mem_of_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    {verts : Fin 5 → ℝ × ℝ} {α : Fin 5 → ℝ} (hα : Finset.univ.IsSimplexWeightOn α)
    (hv : ∀ k : Fin 5, verts k ∈ S) :
    vertexConvexComb verts α ∈ S := by
  rw [vertexConvexComb_eq_centerMass verts hα.2]
  exact hS.centerMass_mem hα.1 (by rw [hα.2]; exact zero_lt_one) fun k _ ↦ hv k

/-- Any simplex combination of vertices from `vertexSelectionAlg s` is sign-feasible. -/
theorem vertexConvexComb_vertexSelectionAlg_isSignFeasible {s : Fin 5 → ℝ}
    (hM : 0 ≤ maxAbsJump (s 2) (s 3) (s 4)) {α : Fin 5 → ℝ}
    (hα : Finset.univ.IsSimplexWeightOn α) :
    IsSignFeasible (s 1) (s 0) (vertexConvexComb (vertexSelectionAlg s) α) :=
  vertexConvexComb_mem_of_convex (convex_isSignFeasible (s 1) (s 0)) hα
    (vertexSelectionAlg_isSignFeasible hM)

/-- Any simplex combination of vertices from `vertexMapV X` is sign-feasible for stencil `X`. -/
theorem vertexConvexComb_vertexMapV_isSignFeasible (X : Fin 4 → ℝ) {α : Fin 5 → ℝ}
    (hα : Finset.univ.IsSimplexWeightOn α) :
    IsSignFeasible (jumpRatioPlus X) (jumpRatioMinusNext X) (vertexConvexComb (vertexMapV X) α) :=
  vertexConvexComb_vertexSelectionAlg_isSignFeasible
    (maxAbsJump_nonneg (featureMapS_jumps_nonneg X).1) hα

/-- Any simplex combination of vertices from `vertexMapV X` is a consistent perturbation. -/
theorem vertexConvexComb_vertexMapV_isConsistent (X : Fin 4 → ℝ) {α : Fin 5 → ℝ}
    (hα : Finset.univ.IsSimplexWeightOn α) :
    IsConsistentPerturbation (vertexConvexComb (vertexMapV X) α) :=
  ((isSignFeasible_def _ _ _).mp (vertexConvexComb_vertexMapV_isSignFeasible X hα)).1

private lemma abs_sum_simplex_mul_le {α f : Fin 5 → ℝ} {B : ℝ}
    (hα : Finset.univ.IsSimplexWeightOn α) (hf : ∀ k : Fin 5, |f k| ≤ B) :
    |∑ k : Fin 5, α k * f k| ≤ B :=
  calc |∑ k : Fin 5, α k * f k|
    _ ≤ ∑ k : Fin 5, |α k * f k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin 5, α k * |f k| := Finset.sum_congr rfl fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (hα.1 k (Finset.mem_univ k))]
    _ ≤ ∑ k : Fin 5, α k * B := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hf k) (hα.1 k (Finset.mem_univ k))
    _ = (∑ k : Fin 5, α k) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [hα.2, one_mul]

/-- Simplex combinations inherit coordinatewise absolute-value bounds from their vertices. -/
theorem vertexConvexComb_abs_le_of_vertex_abs_le {verts : Fin 5 → ℝ × ℝ} {α : Fin 5 → ℝ} {B : ℝ}
    (hα : Finset.univ.IsSimplexWeightOn α)
    (hb : ∀ k : Fin 5, |(verts k).1| ≤ B ∧ |(verts k).2| ≤ B) :
    |(vertexConvexComb verts α).1| ≤ B ∧ |(vertexConvexComb verts α).2| ≤ B :=
  ⟨abs_sum_simplex_mul_le hα fun k ↦ (hb k).1, abs_sum_simplex_mul_le hα fun k ↦ (hb k).2⟩

/-! ### Explicit Non-Asymptotic $\mathcal{O}(h)$ Bounds in Cases 2 and 3 -/

/-- In the Case 2 box and pentagon branches ($\theta_{i+1}^- > 1, \theta_i^+ < 1, -1 \le \psi^+$),
every selected vertex lies in $[\gamma_2, \gamma_1]^2$ and satisfies coordinatewise bounds by
`maxAbsJump (s 2) (s 3) (s 4)`. -/
theorem vertexSelectionAlg_case2_pentagon_bound {s : Fin 5 → ℝ}
    (h0 : 1 < s 0) (h1 : s 1 < 1) (hp : -1 ≤ psiRatioPlus (s 1) (s 0))
    (hM : 0 ≤ maxAbsJump (s 2) (s 3) (s 4)) (k : Fin 5) :
    let v := vertexSelectionAlg s k
    let g1 := vertexGamma1 (s 2) (s 3) (s 4); let g2 := vertexGamma2 (s 2) (s 3) (s 4)
    (g2 ≤ v.1 ∧ v.1 ≤ g1 ∧ g2 ≤ v.2 ∧ v.2 ≤ g1) ∧
      |v.1| ≤ maxAbsJump (s 2) (s 3) (s 4) ∧ |v.2| ≤ maxAbsJump (s 2) (s 3) (s 4) := by
  intro v g1 g2
  have hg1_0 := vertexGamma1_nonneg hM; have hg2_0 := vertexGamma2_nonpos hM
  have hp_neg : psiRatioPlus (s 1) (s 0) < 0 := by
    rw [psiRatioPlus_def]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hbox : g2 ≤ v.1 ∧ v.1 ≤ g1 ∧ g2 ≤ v.2 ∧ v.2 ≤ g1 := by
    dsimp only [v]; clear v; unfold vertexSelectionAlg; dsimp only
    rw [ite_false_eq (fun h ↦ by linarith [h.2]), ite_true_eq ⟨h0, h1⟩,
      ite_false_eq (not_lt.mpr hp)]
    split_ifs with h2y
    · revert k; rw [forall_fin5_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    · have hmul : psiRatioMinus (s 1) (s 0) * psiRatioPlus (s 1) (s 0) = 1 := by
        rw [mul_comm]; exact psiRatioPlus_mul_psiRatioMinus (ne_of_lt h1) (ne_of_gt h0)
      obtain ⟨⟨hy_ge, hy_le⟩, ⟨hx_ge, hx_le⟩⟩ := pent_line_bounds hmul
        (pMinus_le_neg_one_of_pPlus_ge hp hp_neg) hp hp_neg (vertexGamma1_le _ _ _) hg2_0
        (not_lt.mp h2y)
      revert k; rw [forall_fin5_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  obtain ⟨_, h1M, h2M⟩ := boxH_subset_consistent hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
  exact ⟨hbox, h1M, h2M⟩

/-- In the Case 3 box and pentagon branches ($\theta_{i+1}^- < 1, \theta_i^+ > 1, \psi^+ < -1$),
every selected vertex lies in $[\gamma_2, \gamma_1]^2$ and satisfies coordinatewise bounds by
`maxAbsJump (s 2) (s 3) (s 4)`. -/
theorem vertexSelectionAlg_case3_pentagon_bound {s : Fin 5 → ℝ}
    (h0 : s 0 < 1) (h1 : 1 < s 1) (hp : psiRatioPlus (s 1) (s 0) < -1)
    (hM : 0 ≤ maxAbsJump (s 2) (s 3) (s 4)) (k : Fin 5) :
    let v := vertexSelectionAlg s k
    let g1 := vertexGamma1 (s 2) (s 3) (s 4); let g2 := vertexGamma2 (s 2) (s 3) (s 4)
    (g2 ≤ v.1 ∧ v.1 ≤ g1 ∧ g2 ≤ v.2 ∧ v.2 ≤ g1) ∧
      |v.1| ≤ maxAbsJump (s 2) (s 3) (s 4) ∧ |v.2| ≤ maxAbsJump (s 2) (s 3) (s 4) := by
  intro v g1 g2
  have hg1_0 := vertexGamma1_nonneg hM; have hg2_0 := vertexGamma2_nonpos hM
  have hbox : g2 ≤ v.1 ∧ v.1 ≤ g1 ∧ g2 ≤ v.2 ∧ v.2 ≤ g1 := by
    dsimp only [v]; clear v; unfold vertexSelectionAlg; dsimp only
    rw [ite_false_eq (fun h ↦ by linarith [h.1]), ite_false_eq (fun h ↦ by linarith [h.1]),
      ite_true_eq ⟨h0, h1⟩, ite_true_eq hp]
    split_ifs with h3x
    · revert k; rw [forall_fin5_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    · obtain ⟨hpm_gt, hpm_neg⟩ := pMinus_gt_neg_one_of_pPlus_lt hp
      obtain ⟨⟨hx_ge, hx_le⟩, ⟨hy_ge, hy_le⟩⟩ := pent_line_bounds
        (psiRatioPlus_mul_psiRatioMinus (ne_of_gt h1) (ne_of_lt h0)) hp.le hpm_gt.le hpm_neg
        (vertexGamma1_le _ _ _) hg2_0 (not_lt.mp h3x)
      revert k; rw [forall_fin5_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  obtain ⟨_, h1M, h2M⟩ := boxH_subset_consistent hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
  exact ⟨hbox, h1M, h2M⟩

/-- In the Case 2 flipped-triangle branch ($\theta_{i+1}^- > 1, \theta_i^+ < 1, \psi^+ < -1,
\gamma_2 \le x_*$), every vertex is bounded in both coordinates by `3 * maxAbsJump`. -/
theorem vertexSelectionAlg_case2_triangle_bound {s : Fin 5 → ℝ}
    (h0 : 1 < s 0) (h1 : s 1 < 1) (hp : psiRatioPlus (s 1) (s 0) < -1)
    (hx : vertexGamma2 (s 2) (s 3) (s 4) ≤ (1 / 8) * (1 + psiRatioPlus (s 1) (s 0)) -
      vertexGamma1 (s 2) (s 3) (s 4) * psiRatioPlus (s 1) (s 0))
    (hM : 0 ≤ maxAbsJump (s 2) (s 3) (s 4)) (k : Fin 5) :
    let v := vertexSelectionAlg s k
    |v.1| ≤ 3 * maxAbsJump (s 2) (s 3) (s 4) ∧ |v.2| ≤ 3 * maxAbsJump (s 2) (s 3) (s 4) := by
  intro v
  obtain ⟨hpm_gt, hpm_neg⟩ := pMinus_gt_neg_one_of_pPlus_lt hp
  have hg1_0 := vertexGamma1_nonneg hM
  have hg1_M := vertexGamma1_le_maxAbsJump (s 2) (s 3) (s 4)
  have hg2_0 := vertexGamma2_nonpos hM
  have hg2_M := neg_maxAbsJump_le_vertexGamma2 (s 2) (s 3) (s 4)
  obtain ⟨⟨hx_ge, hx_le⟩, ⟨hy_ge, hy_le⟩⟩ := flipped_tri_coord_bound
    (psiRatioPlus_mul_psiRatioMinus (ne_of_lt h1) (ne_of_gt h0)) hp.le hpm_gt.le hpm_neg
    hg1_0 (vertexGamma1_le _ _ _) hg1_M hg2_0 hg2_M hx
  dsimp only [v]; clear v; rw [vertexSelectionAlg_case2a_tri_eq h0 h1 hp hx]
  revert k; rw [forall_fin5_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
    ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
    ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
    ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
    ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩⟩

/-- In the Case 3 flipped-triangle branch ($\theta_{i+1}^- < 1, \theta_i^+ > 1, -1 \le \psi^+,
\gamma_2 \le y_*$), every vertex is bounded in both coordinates by `3 * maxAbsJump`. -/
theorem vertexSelectionAlg_case3_triangle_bound {s : Fin 5 → ℝ}
    (h0 : s 0 < 1) (h1 : 1 < s 1) (hp : -1 ≤ psiRatioPlus (s 1) (s 0))
    (hy : vertexGamma2 (s 2) (s 3) (s 4) ≤ (1 / 8) * (1 + psiRatioMinus (s 1) (s 0)) -
      vertexGamma1 (s 2) (s 3) (s 4) * psiRatioMinus (s 1) (s 0))
    (hM : 0 ≤ maxAbsJump (s 2) (s 3) (s 4)) (k : Fin 5) :
    let v := vertexSelectionAlg s k
    |v.1| ≤ 3 * maxAbsJump (s 2) (s 3) (s 4) ∧ |v.2| ≤ 3 * maxAbsJump (s 2) (s 3) (s 4) := by
  intro v
  have hg1_0 := vertexGamma1_nonneg hM
  have hg1_M := vertexGamma1_le_maxAbsJump (s 2) (s 3) (s 4)
  have hg2_0 := vertexGamma2_nonpos hM
  have hg2_M := neg_maxAbsJump_le_vertexGamma2 (s 2) (s 3) (s 4)
  have hp_neg : psiRatioPlus (s 1) (s 0) < 0 := by
    rw [psiRatioPlus_def]; exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  have hmul : psiRatioMinus (s 1) (s 0) * psiRatioPlus (s 1) (s 0) = 1 := by
    rw [mul_comm]; exact psiRatioPlus_mul_psiRatioMinus (ne_of_gt h1) (ne_of_lt h0)
  obtain ⟨⟨hy_ge, hy_le⟩, ⟨hx_ge, hx_le⟩⟩ := flipped_tri_coord_bound hmul
    (pMinus_le_neg_one_of_pPlus_ge hp hp_neg) hp hp_neg
    hg1_0 (vertexGamma1_le _ _ _) hg1_M hg2_0 hg2_M hy
  dsimp only [v]; clear v; rw [vertexSelectionAlg_case3a_tri_eq h0 h1 hp hy]
  revert k; rw [forall_fin5_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
    ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
    ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
    ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
    ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩⟩

/-! ### Exact Centroid and Midpoint Identities -/

/-- In the Case 2 flipped-triangle branch, vertices `3` and `4` both equal the centroid of
vertices `0`, `1`, and `2`. -/
theorem vertexSelectionAlg_case2_triangle_centroid {s : Fin 5 → ℝ}
    (h0 : 1 < s 0) (h1 : s 1 < 1) (hp : psiRatioPlus (s 1) (s 0) < -1)
    (hx : vertexGamma2 (s 2) (s 3) (s 4) ≤ (1 / 8) * (1 + psiRatioPlus (s 1) (s 0)) -
      vertexGamma1 (s 2) (s 3) (s 4) * psiRatioPlus (s 1) (s 0)) :
    let v := vertexSelectionAlg s
    v 3 = (3⁻¹ : ℝ) • (v 0 + v 1 + v 2) ∧ v 4 = (3⁻¹ : ℝ) • (v 0 + v 1 + v 2) := by
  intro v; dsimp only [v]; rw [vertexSelectionAlg_case2a_tri_eq h0 h1 hp hx]
  constructor <;>
    (ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring)

/-- In the Case 3 flipped-triangle branch, vertices `3` and `4` both equal the centroid of
vertices `0`, `1`, and `2`. -/
theorem vertexSelectionAlg_case3_triangle_centroid {s : Fin 5 → ℝ}
    (h0 : s 0 < 1) (h1 : 1 < s 1) (hp : -1 ≤ psiRatioPlus (s 1) (s 0))
    (hy : vertexGamma2 (s 2) (s 3) (s 4) ≤ (1 / 8) * (1 + psiRatioMinus (s 1) (s 0)) -
      vertexGamma1 (s 2) (s 3) (s 4) * psiRatioMinus (s 1) (s 0)) :
    let v := vertexSelectionAlg s
    v 3 = (3⁻¹ : ℝ) • (v 0 + v 1 + v 2) ∧ v 4 = (3⁻¹ : ℝ) • (v 0 + v 1 + v 2) := by
  intro v; dsimp only [v]; rw [vertexSelectionAlg_case3a_tri_eq h0 h1 hp hy]
  constructor <;>
    (ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring)

/-- In Case 4a ($\theta_{i+1}^- = 1, \theta_i^+ > 1$), vertex `4` is the segment midpoint of
endpoints `v 0 = (1/8, -3/8)` and `v 1 = (1/8, 1/8)`. -/
theorem vertexSelectionAlg_case4a_midpoint {s : Fin 5 → ℝ} (h0 : s 0 = 1) (h1 : 1 < s 1) :
    let v := vertexSelectionAlg s
    v 4 = (2⁻¹ : ℝ) • (v 0 + v 1) := by
  intro v; dsimp only [v]
  have hv : vertexSelectionAlg s =
      ![(1 / 8, -3 / 8), (1 / 8, 1 / 8), (1 / 8, 1 / 8), (1 / 8, -3 / 8), (1 / 8, -1 / 8)] := by
    unfold vertexSelectionAlg; dsimp only
    rw [ite_false_eq (fun h ↦ by linarith [h.1]), ite_false_eq (fun h ↦ by linarith [h.1]),
      ite_false_eq (fun h ↦ by linarith [h.1]), ite_true_eq ⟨h0, h1⟩]
  rw [hv]; ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

/-- In Case 5a ($\theta_i^+ = 1, \theta_{i+1}^- > 1$), vertex `4` is the segment midpoint of
endpoints `v 0 = (1/8, 1/8)` and `v 2 = (-3/8, 1/8)`. -/
theorem vertexSelectionAlg_case5a_midpoint {s : Fin 5 → ℝ} (h0 : 1 < s 0) (h1 : s 1 = 1) :
    let v := vertexSelectionAlg s
    v 4 = (2⁻¹ : ℝ) • (v 0 + v 2) := by
  intro v; dsimp only [v]
  have hv : vertexSelectionAlg s =
      ![(1 / 8, 1 / 8), (1 / 8, 1 / 8), (-3 / 8, 1 / 8), (-3 / 8, 1 / 8), (-1 / 8, 1 / 8)] := by
    unfold vertexSelectionAlg; dsimp only
    rw [ite_false_eq (fun h ↦ by linarith [h.2]), ite_false_eq (fun h ↦ by linarith [h.2]),
      ite_false_eq (fun h ↦ by linarith [h.1]), ite_false_eq (fun h ↦ by linarith [h.1]),
      ite_true_eq ⟨h1, h0⟩]
  rw [hv]; ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val] <;> norm_num

/-- In Cases 4b, 5b, and 6 ($\theta_{i+1}^- \le 1, \theta_i^+ \le 1$), vertex `4` is the centroid
of the four corners of $[-3/8, 1/8]^2$. -/
theorem vertexSelectionAlg_case4b5b6_centroid {s : Fin 5 → ℝ} (h0 : s 0 ≤ 1) (h1 : s 1 ≤ 1) :
    let v := vertexSelectionAlg s
    v 4 = (4⁻¹ : ℝ) • (v 0 + v 1 + v 2 + v 3) := by
  intro v; dsimp only [v]
  have hv : vertexSelectionAlg s =
      ![(1 / 8, 1 / 8), (1 / 8, -3 / 8), (-3 / 8, -3 / 8), (-3 / 8, 1 / 8),
        (-1 / 8, -1 / 8)] := by
    unfold vertexSelectionAlg; dsimp only
    rw [ite_false_eq (fun h ↦ by linarith [h.1]), ite_false_eq (fun h ↦ by linarith [h.1]),
      ite_false_eq (fun h ↦ by linarith [h.2]), ite_false_eq (fun h ↦ by linarith [h.2]),
      ite_false_eq (fun h ↦ by linarith [h.2])]
  rw [hv]; ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

/-! ### Case 4a Prose Discrepancy Witness -/

/-- On the Case 4a point $(\theta_i^+, \theta_{i+1}^-) = (2, 1)$, the swapped coordinates
$(-3/8, 1/8)$ and $(-1/8, 1/8)$ fail `IsSignFeasible 2 1` with negative `signPropFactor`
values `-1` and `-1/2`, whereas every vertex emitted by `vertexSelectionAlg ![1, 2, 0, 0, 0]`
satisfies `IsSignFeasible 2 1`. -/
theorem case4a_prose_swapped_not_isSignFeasible :
    signPropFactor 2 1 (-3 / 8, 1 / 8) = -1 ∧
      signPropFactor 2 1 (-1 / 8, 1 / 8) = -1 / 2 ∧
      ¬ IsSignFeasible 2 1 (-3 / 8, 1 / 8) ∧
      ¬ IsSignFeasible 2 1 (-1 / 8, 1 / 8) ∧
      ∀ k : Fin 5, IsSignFeasible 2 1 (vertexSelectionAlg ![1, 2, 0, 0, 0] k) := by
  have h1 : signPropFactor 2 1 (-3 / 8, 1 / 8) = -1 := by
    simp only [signPropFactor_apply, spWenoWt0_apply, spWenoW1_apply, spWenoW0_apply]; norm_num
  have h2 : signPropFactor 2 1 (-1 / 8, 1 / 8) = -1 / 2 := by
    simp only [signPropFactor_apply, spWenoWt0_apply, spWenoW1_apply, spWenoW0_apply]; norm_num
  refine ⟨h1, h2, fun hf ↦ ?_, fun hf ↦ ?_, fun k ↦ ?_⟩
  · linarith [((isSignFeasible_def 2 1 _).mp hf).2]
  · linarith [((isSignFeasible_def 2 1 _).mp hf).2]
  · exact vertexSelectionAlg_isSignFeasible (s := ![1, 2, 0, 0, 0])
      (maxAbsJump_nonneg (by norm_num)) k

end Papers.arxiv_2403_14848
