module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sajad Faramarzi, Farzan Haddadi,
Sajjad Amini, Masoud Ahookhosh, and Symeon Chatzinotas, "Over-fitting Control in Deep
Nonlinear Matrix Completion via Gradual Nonsmooth Regularization" (compiled TeX title:
"Matrix Completion via Nonsmooth Regularization of Fully Connected Neural Networks"),
arXiv:2403.10232 (v1), https://arxiv.org/abs/2403.10232. Original paper copyright (c)
2026 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See Papers/arxiv_2403_10232/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Papers.arxiv_2403_10232.NetworkArchitecture
public import Papers.arxiv_2403_10232.ProximalOperators

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Nonsmooth Regularized Objectives, Slack Penalty Coupling, and Compact Parameter Box

This module formalizes the Section IV nonsmooth matrix-completion problem formulations, Euclidean
slack-variable state spaces, smooth quadratic-penalty coupling $g$, component nonsmooth
regularizers ($r_h$, $r_v$, and the $\ell_\infty$-box indicator $r_\theta$), real and extended-real
total penalty objectives $Q$, compact convex geometry of the $\ell_\infty$ parameter box, and
Nesterov-type parameter extrapolation from Faramarzi, Haddadi, Amini, Ahookhosh, and Chatzinotas
(`arXiv:2403.10232v1`) under standard Lean axioms.

## Source correspondence

Read against `main.tex`:

- Section IV, `\label{eq_20}`–`\label{eq26}` (lines 351–376):
  `l0PseudoNorm`, `l0RankObjective`, `l1NuclearObjective`, `l1NuclearObjective_nonneg`,
  `HiddenSlackSpace`, `WeightSlackSpace`, `DNNNSRState`, `slackMatrix`, `toWeightSlack`,
  `canonicalHiddenSlack`, `canonicalWeightSlack`, `HiddenSlackConstraint`,
  `WeightSlackConstraint`, `slackObjective`, `slackObjective_eq_l1NuclearObjective_of_constraints`,
  `le_l1NuclearObjective_iff_forall_slackObjective`.
- Section IV, `\label{eq27}`–`\label{eq_32}` (lines 378–444) and Section II, `\label{eq29}`
  (line 218):
  `smoothCoupling`, `norm_sq_sub_weight_slack`, `smoothCoupling_nonneg`,
  `contDiff_smoothCoupling_prod`, `contDiff_smoothCoupling`, `contDiff_smoothCoupling_theta`,
  `continuous_smoothCoupling`, `rH`, `rH_nonneg`, `rV`, `rV_nonneg`, `paramsLinfNorm`,
  `paramsLinfNorm_le_iff`, `continuous_paramsLinfNorm`, `isClosed_paramsLinfBall`,
  `isBounded_paramsLinfBall`, `isCompact_paramsLinfBall`, `convex_paramsLinfBall`, `rTheta`,
  `rTheta_ne_bot`, `rTheta_eq_charIndicator`, `totalObjectiveReal`, `totalObjectiveEReal`,
  `totalObjectiveEReal_ne_bot`.
- Section IV, `\label{eq_40}` (line 549):
  `extrapolateTheta`, `sub_extrapolateTheta`, `extrapolateTheta_sub_self`,
  `norm_sub_extrapolateTheta`, `norm_sub_extrapolateTheta_of_nonneg`,
  `paramsLinfNorm_extrapolateTheta_le`.
-/

public section

open Optimization
open scoped Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_10232

/-! ### 1. Nonsmooth Sparsity-Rank Objectives and Constrained Slack Formulation -/

section NonsmoothSlackFormulation

/-- The `ℓ₀` pseudo-norm (support cardinality) of a vector in `EuclideanSpace ℝ ι`. -/
noncomputable def l0PseudoNorm {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) : ℕ :=
  (@Finset.filter ι (fun i ↦ z i ≠ 0) (Classical.decPred _) Finset.univ).card
theorem l0PseudoNorm_def {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) :
    l0PseudoNorm z =
      (@Finset.filter ι (fun i ↦ z i ≠ 0) (Classical.decPred _) Finset.univ).card := by rfl
@[simp, grind =] theorem l0PseudoNorm_zero {ι : Type*} [Fintype ι] :
    l0PseudoNorm (0 : EuclideanSpace ℝ ι) = 0 := by
  classical
  rw [l0PseudoNorm_def, Finset.filter_congr_decidable, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro i _; simp
@[simp, grind =] theorem l0PseudoNorm_eq_zero_iff {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι) : l0PseudoNorm z = 0 ↔ z = 0 := by
  classical
  rw [l0PseudoNorm_def, Finset.filter_congr_decidable, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  exact ⟨fun h ↦ by ext i; exact not_not.mp (h (Finset.mem_univ i)), by rintro rfl i _; simp⟩
theorem l0PseudoNorm_le_card {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) :
    l0PseudoNorm z ≤ Fintype.card ι := by
  classical rw [l0PseudoNorm_def, Finset.filter_congr_decidable]; exact Finset.card_filter_le _ _

/-- The `ℓ₀`-sparsity and matrix-rank regularized FCNN matrix completion objective:
`𝓛(θ) + ∑_{q=1}^n ∑_{i=1}^l α_i ‖z_q^{(i)}‖_0 + ∑_{j=1}^{l+1} β_j rank(W^{(j)})`. -/
noncomputable def l0RankObjective (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (θ : FCNNParams l d) : ℝ :=
  matrixRegLoss l d act Ω X hdim lam θ +
    (∑ q : Fin n, ∑ i : Fin l, α i * (l0PseudoNorm (hiddenOutput l d act θ (colVec X q) i) : ℝ)) +
    ∑ j : Fin (l + 1), β j * ((paramWeight θ j).rank : ℝ)
theorem l0RankObjective_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (θ : FCNNParams l d) :
    l0RankObjective l d act Ω X hdim lam α β θ = matrixRegLoss l d act Ω X hdim lam θ +
      (∑ q : Fin n, ∑ i : Fin l, α i * (l0PseudoNorm (hiddenOutput l d act θ (colVec X q) i) : ℝ)) +
      ∑ j : Fin (l + 1), β j * ((paramWeight θ j).rank : ℝ) := by rfl

/-- The convex-surrogate `ℓ₁`-sparsity and nuclear-norm regularized FCNN objective `𝒫`:
`𝓛(θ) + ∑_{q=1}^n ∑_{i=1}^l α_i ‖z_q^{(i)}‖_1 + ∑_{j=1}^{l+1} β_j ‖W^{(j)}‖_*`. -/
noncomputable def l1NuclearObjective (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (θ : FCNNParams l d) : ℝ :=
  matrixRegLoss l d act Ω X hdim lam θ +
    (∑ q : Fin n, ∑ i : Fin l, weightedL1 (α i) (hiddenOutput l d act θ (colVec X q) i)) +
    ∑ j : Fin (l + 1), β j * Matrix.nuclearNorm (paramWeight θ j)
theorem l1NuclearObjective_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (θ : FCNNParams l d) :
    l1NuclearObjective l d act Ω X hdim lam α β θ = matrixRegLoss l d act Ω X hdim lam θ +
      (∑ q : Fin n, ∑ i : Fin l, weightedL1 (α i) (hiddenOutput l d act θ (colVec X q) i)) +
      ∑ j : Fin (l + 1), β j * Matrix.nuclearNorm (paramWeight θ j) := by rfl
theorem l1NuclearObjective_nonneg (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (θ : FCNNParams l d) :
    0 ≤ l1NuclearObjective l d act Ω X hdim lam α β θ := by
  rw [l1NuclearObjective_def]
  refine add_nonneg (add_nonneg (matrixRegLoss_nonneg l d act Ω X hdim hlam θ) ?_) ?_
  · exact Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun i _ ↦ weightedL1_nonneg (hα i) _
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hβ j) (Matrix.nuclearNorm_nonneg _)

/-- Euclidean `L²` product space of hidden-layer slack variables `h_{1:n}^{(1:l)}`. -/
abbrev HiddenSlackSpace (l n : ℕ) (d : Fin (l + 2) → ℕ) : Type :=
  PiLp 2 (fun _ : Fin n ↦ PiLp 2 (fun i : Fin l ↦ EuclideanSpace ℝ (Fin (d i.castSucc.succ))))

/-- Euclidean `L²` product space of weight-matrix slack variables `V^{(1:l+1)}`. -/
abbrev WeightSlackSpace (l : ℕ) (d : Fin (l + 2) → ℕ) : Type :=
  PiLp 2 (LayerWeightSpace l d)

/-- Joint optimization state space `𝒳 = (h_{1:n}^{(1:l)}, V^{(1:l+1)}, θ)` in `L²`. -/
abbrev DNNNSRState (l n : ℕ) (d : Fin (l + 2) → ℕ) : Type :=
  WithLp 2 (HiddenSlackSpace l n d × WithLp 2 (WeightSlackSpace l d × FCNNParams l d))

variable {l n : ℕ} {d : Fin (l + 2) → ℕ}

/-- View the `j`-th block of `V : WeightSlackSpace l d` as a real matrix. -/
def slackMatrix (V : WeightSlackSpace l d) (j : Fin (l + 1)) :
    Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ :=
  Matrix.of (fun r c ↦ V j r c)
theorem slackMatrix_def (V : WeightSlackSpace l d) (j : Fin (l + 1)) :
    slackMatrix V j = Matrix.of (fun r c ↦ V j r c) := by rfl
@[simp, grind =] theorem slackMatrix_apply (V : WeightSlackSpace l d) (j : Fin (l + 1))
    (r : Fin (d j.succ)) (c : Fin (d j.castSucc)) : slackMatrix V j r c = V j r c := by rfl

/-- Construct a `WeightSlackSpace l d` element from a family of layer matrices. -/
def toWeightSlack (M : ∀ j : Fin (l + 1), Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ) :
    WeightSlackSpace l d :=
  WithLp.toLp 2 (fun j ↦ matrixToLayerWeightSpace (M j))
theorem toWeightSlack_def (M : ∀ j : Fin (l + 1), Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ) :
    toWeightSlack M = WithLp.toLp 2 (fun j ↦ matrixToLayerWeightSpace (M j)) := by rfl
@[simp, grind =] theorem toWeightSlack_apply
    (M : ∀ j : Fin (l + 1), Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ)
    (j : Fin (l + 1)) (r : Fin (d j.succ)) (c : Fin (d j.castSucc)) :
    toWeightSlack M j r c = M j r c := by simp [toWeightSlack_def]
@[simp, grind =] theorem slackMatrix_toWeightSlack
    (M : ∀ j : Fin (l + 1), Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ) (j : Fin (l + 1)) :
    slackMatrix (toWeightSlack M) j = M j := by ext r c; simp

/-- Canonical hidden-layer slack assignment `h_q^{(i)} = z_q^{(i)}(θ)` on input matrix `X`. -/
def canonicalHiddenSlack (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ) (θ : FCNNParams l d) : HiddenSlackSpace l n d :=
  WithLp.toLp 2 (fun q ↦ WithLp.toLp 2 (fun i ↦ hiddenOutput l d act θ (colVec X q) i))
theorem canonicalHiddenSlack_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ) (θ : FCNNParams l d) :
    canonicalHiddenSlack l d act X θ =
      WithLp.toLp 2 (fun q ↦ WithLp.toLp 2 (fun i ↦ hiddenOutput l d act θ (colVec X q) i)) := by
  rfl
@[simp, grind =] theorem canonicalHiddenSlack_apply (l : ℕ) (d : Fin (l + 2) → ℕ)
    (act : Fin (l + 1) → ℝ → ℝ) {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (θ : FCNNParams l d) (q : Fin n) (i : Fin l) :
    canonicalHiddenSlack l d act X θ q i = hiddenOutput l d act θ (colVec X q) i := by rfl

/-- Canonical weight slack assignment `V^{(j)} = W^{(j)}(θ)` induced by `θ`. -/
def canonicalWeightSlack (l : ℕ) (d : Fin (l + 2) → ℕ) (θ : FCNNParams l d) :
    WeightSlackSpace l d :=
  WithLp.toLp 2 (fun j ↦ (θ j).fst)
theorem canonicalWeightSlack_def (l : ℕ) (d : Fin (l + 2) → ℕ) (θ : FCNNParams l d) :
    canonicalWeightSlack l d θ = WithLp.toLp 2 (fun j ↦ (θ j).fst) := by rfl
@[simp, grind =] theorem canonicalWeightSlack_apply (θ : FCNNParams l d) (j : Fin (l + 1)) :
    canonicalWeightSlack l d θ j = (θ j).fst := by rfl
@[simp, grind =] theorem slackMatrix_canonicalWeightSlack (θ : FCNNParams l d) (j : Fin (l + 1)) :
    slackMatrix (canonicalWeightSlack l d θ) j = paramWeight θ j := by ext r c; simp

/-- Slack equality constraint `C1`: `h_q^{(i)} = z_q^{(i)}(θ)` for all `q` and `i`. -/
def HiddenSlackConstraint (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ) (h : HiddenSlackSpace l n d)
    (θ : FCNNParams l d) : Prop :=
  ∀ (q : Fin n) (i : Fin l), h q i = hiddenOutput l d act θ (colVec X q) i
theorem hiddenSlackConstraint_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ) (h : HiddenSlackSpace l n d) (θ : FCNNParams l d) :
    HiddenSlackConstraint l d act X h θ =
      (∀ (q : Fin n) (i : Fin l), h q i = hiddenOutput l d act θ (colVec X q) i) := by rfl
@[simp, grind =] theorem hiddenSlackConstraint_iff {l : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {n : ℕ} {X : Matrix (Fin (d 0)) (Fin n) ℝ}
    {h : HiddenSlackSpace l n d} {θ : FCNNParams l d} :
    HiddenSlackConstraint l d act X h θ ↔
      ∀ (q : Fin n) (i : Fin l), h q i = hiddenOutput l d act θ (colVec X q) i := Iff.rfl
theorem hiddenSlackConstraint_canonicalHiddenSlack (l : ℕ) (d : Fin (l + 2) → ℕ)
    (act : Fin (l + 1) → ℝ → ℝ) {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ) (θ : FCNNParams l d) :
    HiddenSlackConstraint l d act X (canonicalHiddenSlack l d act X θ) θ := fun _ _ ↦ rfl

/-- Slack equality constraint `C2`: `V^{(j)} = W^{(j)}(θ)` for all `j : Fin (l + 1)`. -/
def WeightSlackConstraint (l : ℕ) (d : Fin (l + 2) → ℕ) (V : WeightSlackSpace l d)
    (θ : FCNNParams l d) : Prop :=
  ∀ j : Fin (l + 1), slackMatrix V j = paramWeight θ j
theorem weightSlackConstraint_def (l : ℕ) (d : Fin (l + 2) → ℕ) (V : WeightSlackSpace l d)
    (θ : FCNNParams l d) :
    WeightSlackConstraint l d V θ = (∀ j : Fin (l + 1), slackMatrix V j = paramWeight θ j) := by
  rfl
@[simp, grind =] theorem weightSlackConstraint_iff {l : ℕ} {d : Fin (l + 2) → ℕ}
    {V : WeightSlackSpace l d} {θ : FCNNParams l d} :
    WeightSlackConstraint l d V θ ↔ ∀ j : Fin (l + 1), slackMatrix V j = paramWeight θ j :=
  Iff.rfl
theorem weightSlackConstraint_iff_eq_fst (V : WeightSlackSpace l d) (θ : FCNNParams l d) :
    WeightSlackConstraint l d V θ ↔ ∀ j : Fin (l + 1), V j = (θ j).fst := by
  rw [weightSlackConstraint_iff]
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · ext r c; simpa only [slackMatrix_apply, paramWeight_apply] using congrFun (congrFun (h j) r) c
  · ext r c
    simpa only [slackMatrix_apply, paramWeight_apply] using
      congrFun (congrArg WithLp.ofLp (congrFun (congrArg WithLp.ofLp (h j)) r)) c
theorem weightSlackConstraint_canonicalWeightSlack (θ : FCNNParams l d) :
    WeightSlackConstraint l d (canonicalWeightSlack l d θ) θ :=
  fun j ↦ slackMatrix_canonicalWeightSlack θ j

/-- Constrained slack objective function
`𝓛(θ) + ∑_{q=1}^n ∑_{i=1}^l α_i ‖h_q^{(i)}‖_1 + ∑_{j=1}^{l+1} β_j ‖V^{(j)}‖_*`. -/
noncomputable def slackObjective (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (h : HiddenSlackSpace l n d)
    (V : WeightSlackSpace l d) (θ : FCNNParams l d) : ℝ :=
  matrixRegLoss l d act Ω X hdim lam θ + (∑ q : Fin n, ∑ i : Fin l, weightedL1 (α i) (h q i)) +
    ∑ j : Fin (l + 1), β j * Matrix.nuclearNorm (slackMatrix V j)
theorem slackObjective_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (h : HiddenSlackSpace l n d)
    (V : WeightSlackSpace l d) (θ : FCNNParams l d) :
    slackObjective l d act Ω X hdim lam α β h V θ = matrixRegLoss l d act Ω X hdim lam θ +
      (∑ q : Fin n, ∑ i : Fin l, weightedL1 (α i) (h q i)) +
      ∑ j : Fin (l + 1), β j * Matrix.nuclearNorm (slackMatrix V j) := by rfl

/-- Under constraints `C1` and `C2`, `slackObjective` equals `l1NuclearObjective`. -/
theorem slackObjective_eq_l1NuclearObjective_of_constraints
    (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) {h : HiddenSlackSpace l n d} {V : WeightSlackSpace l d}
    {θ : FCNNParams l d} (hC1 : HiddenSlackConstraint l d act X h θ)
    (hC2 : WeightSlackConstraint l d V θ) :
    slackObjective l d act Ω X hdim lam α β h V θ =
      l1NuclearObjective l d act Ω X hdim lam α β θ := by
  rw [slackObjective_def, l1NuclearObjective_def]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hC1 q i]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [hC2 j]

/-- Equivalence between minimizing `l1NuclearObjective` over `θ` and minimizing `slackObjective`
over all triples `(h, V, θ)` satisfying constraints `C1` and `C2`. -/
theorem le_l1NuclearObjective_iff_forall_slackObjective
    (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (θ_star : FCNNParams l d) :
    (∀ θ : FCNNParams l d, l1NuclearObjective l d act Ω X hdim lam α β θ_star ≤
      l1NuclearObjective l d act Ω X hdim lam α β θ) ↔
    (∀ (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d),
      HiddenSlackConstraint l d act X h θ → WeightSlackConstraint l d V θ →
        slackObjective l d act Ω X hdim lam α β
          (canonicalHiddenSlack l d act X θ_star) (canonicalWeightSlack l d θ_star) θ_star ≤
        slackObjective l d act Ω X hdim lam α β h V θ) := by
  rw [slackObjective_eq_l1NuclearObjective_of_constraints l d act Ω X hdim lam α β
    (hiddenSlackConstraint_canonicalHiddenSlack l d act X θ_star)
    (weightSlackConstraint_canonicalWeightSlack θ_star)]
  refine ⟨fun hmin h V θ hC1 hC2 ↦ ?_, fun hmin θ ↦ ?_⟩
  · rw [slackObjective_eq_l1NuclearObjective_of_constraints l d act Ω X hdim lam α β hC1 hC2]
    exact hmin θ
  · simpa [slackObjective_eq_l1NuclearObjective_of_constraints l d act Ω X hdim lam α β
      (hiddenSlackConstraint_canonicalHiddenSlack l d act X θ)
      (weightSlackConstraint_canonicalWeightSlack θ)] using
      hmin (canonicalHiddenSlack l d act X θ) (canonicalWeightSlack l d θ) θ
        (hiddenSlackConstraint_canonicalHiddenSlack l d act X θ)
        (weightSlackConstraint_canonicalWeightSlack θ)

end NonsmoothSlackFormulation

/-! ### 2. Smooth Penalty Coupling $g$ and $C^m$ Smoothness -/

section SmoothCoupling

variable {l n : ℕ} {d : Fin (l + 2) → ℕ}

/-- The smooth penalty coupling function `g(h_{1:n}^{(1:l)}, V^{(1:l+1)}, θ)`. -/
noncomputable def smoothCoupling (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) (h : HiddenSlackSpace l n d)
    (V : WeightSlackSpace l d) (θ : FCNNParams l d) : ℝ :=
  matrixRegLoss l d act Ω X hdim lam θ +
    (∑ q : Fin n, ∑ i : Fin l,
      (1 / (2 * μ_h i)) * ‖hiddenOutput l d act θ (colVec X q) i - h q i‖ ^ 2) +
    ∑ j : Fin (l + 1), (1 / (2 * μ_v j)) * ‖V j - (θ j).fst‖ ^ 2
theorem smoothCoupling_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) (h : HiddenSlackSpace l n d)
    (V : WeightSlackSpace l d) (θ : FCNNParams l d) :
    smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ = matrixRegLoss l d act Ω X hdim lam θ +
      (∑ q : Fin n, ∑ i : Fin l,
        (1 / (2 * μ_h i)) * ‖hiddenOutput l d act θ (colVec X q) i - h q i‖ ^ 2) +
      ∑ j : Fin (l + 1), (1 / (2 * μ_v j)) * ‖V j - (θ j).fst‖ ^ 2 := by rfl

/-- Squared `L²` distance `‖V j - (θ j).fst‖ ^ 2` as entrywise squared Frobenius difference. -/
theorem norm_sq_sub_weight_slack (V : WeightSlackSpace l d) (θ : FCNNParams l d) (j : Fin (l + 1)) :
    ‖V j - (θ j).fst‖ ^ 2 = ∑ r : Fin (d j.succ), ∑ c : Fin (d j.castSucc),
      (paramWeight θ j r c - slackMatrix V j r c) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, paramWeight_apply,
    slackMatrix_apply]; ring
theorem smoothCoupling_nonneg (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    {lam : ℝ} {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} (hlam : 0 ≤ lam) (hμ_h : ∀ i, 0 ≤ μ_h i)
    (hμ_v : ∀ j, 0 ≤ μ_v j) (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d)
    (θ : FCNNParams l d) : 0 ≤ smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ := by
  rw [smoothCoupling_def]
  refine add_nonneg (add_nonneg (matrixRegLoss_nonneg l d act Ω X hdim hlam θ) ?_) ?_
  · exact Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two (hμ_h i))) (sq_nonneg _)
  · exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two (hμ_v j))) (sq_nonneg _)

/-- Joint `C^m` smoothness of `smoothCoupling` on the product space
`(HiddenSlackSpace l n d × WeightSlackSpace l d) × FCNNParams l d`. -/
theorem contDiff_smoothCoupling_prod {act : Fin (l + 1) → ℝ → ℝ}
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)] {X : Matrix (Fin (d 0)) (Fin n) ℝ}
    {hdim : d (Fin.last (l + 1)) = d 0} {lam : ℝ} {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ}
    {m : WithTop ℕ∞} (hact : ∀ j, ContDiff ℝ m (act j)) :
    ContDiff ℝ m (fun p : (HiddenSlackSpace l n d × WeightSlackSpace l d) × FCNNParams l d ↦
      smoothCoupling l d act Ω X hdim lam μ_h μ_v p.1.1 p.1.2 p.2) := by
  have hsq_vec : ∀ {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)),
      ‖u - v‖ ^ 2 = ∑ r : Fin k, (u r - v r) ^ 2 := fun u v ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  simp only [smoothCoupling_def, hsq_vec, norm_sq_sub_weight_slack]
  refine ContDiff.add (ContDiff.add ((contDiff_matrixRegLoss hact).comp contDiff_snd) ?_) ?_
  · refine ContDiff.sum fun q _ ↦ ContDiff.sum fun i _ ↦ contDiff_const.mul ?_
    refine ContDiff.sum fun r _ ↦ ?_
    have hz := ((contDiff_piLp 2).mp (contDiff_hiddenOutput hact (x := colVec X q) (i := i))
      r).comp (contDiff_snd (E := HiddenSlackSpace l n d × WeightSlackSpace l d)
      (F := FCNNParams l d))
    have hh : ContDiff ℝ m
        (fun p : (HiddenSlackSpace l n d × WeightSlackSpace l d) × FCNNParams l d ↦
          p.1.1 q i r) := (contDiff_piLp_apply 2).comp ((contDiff_piLp_apply 2).comp
      ((contDiff_piLp_apply 2).comp contDiff_fst.fst))
    exact (hz.sub hh).pow 2
  · refine ContDiff.sum fun j _ ↦ contDiff_const.mul (ContDiff.sum fun r _ ↦ ?_)
    refine ContDiff.sum fun c _ ↦ ?_
    have hW := (contDiff_paramWeight_entry (m := m) j r c).comp
      (contDiff_snd (E := HiddenSlackSpace l n d × WeightSlackSpace l d) (F := FCNNParams l d))
    have hV : ContDiff ℝ m
        (fun p : (HiddenSlackSpace l n d × WeightSlackSpace l d) × FCNNParams l d ↦
          slackMatrix p.1.2 j r c) := by
      simp only [slackMatrix_apply]
      exact (contDiff_piLp_apply 2).comp ((contDiff_piLp_apply 2).comp
        ((contDiff_piLp_apply 2).comp contDiff_fst.snd))
    exact (hW.sub hV).pow 2

/-- Joint `C^m` smoothness of `smoothCoupling` on `DNNNSRState l n d`. -/
theorem contDiff_smoothCoupling {act : Fin (l + 1) → ℝ → ℝ}
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)] {X : Matrix (Fin (d 0)) (Fin n) ℝ}
    {hdim : d (Fin.last (l + 1)) = d 0} {lam : ℝ} {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ}
    {m : WithTop ℕ∞} (hact : ∀ j, ContDiff ℝ m (act j)) :
    ContDiff ℝ m (fun ξ : DNNNSRState l n d ↦
      smoothCoupling l d act Ω X hdim lam μ_h μ_v ξ.fst ξ.snd.fst ξ.snd.snd) := by
  have hξ_fst : ContDiff ℝ m (fun ξ : DNNNSRState l n d ↦ ξ.fst) := WithLp.contDiff_ofLp.fst
  have hξ_snd : ContDiff ℝ m (fun ξ : DNNNSRState l n d ↦ WithLp.ofLp ξ.snd) :=
    WithLp.contDiff_ofLp.comp WithLp.contDiff_ofLp.snd
  exact (contDiff_smoothCoupling_prod hact).comp ((hξ_fst.prodMk hξ_snd.fst).prodMk hξ_snd.snd)

/-- Partial `C^m` smoothness of `smoothCoupling` in `θ : FCNNParams l d` for fixed `(h, V)`. -/
theorem contDiff_smoothCoupling_theta {act : Fin (l + 1) → ℝ → ℝ}
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)] {X : Matrix (Fin (d 0)) (Fin n) ℝ}
    {hdim : d (Fin.last (l + 1)) = d 0} {lam : ℝ} {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ}
    {h : HiddenSlackSpace l n d} {V : WeightSlackSpace l d} {m : WithTop ℕ∞}
    (hact : ∀ j, ContDiff ℝ m (act j)) :
    ContDiff ℝ m (fun θ : FCNNParams l d ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ) := by
  have hpair : ContDiff ℝ m (fun θ : FCNNParams l d ↦ ((h, V), θ)) :=
    contDiff_const.prodMk contDiff_id
  exact (contDiff_smoothCoupling_prod (n := n) hact).comp hpair

/-- Joint continuity of `smoothCoupling` on `DNNNSRState l n d` when every `act j` is continuous. -/
theorem continuous_smoothCoupling {act : Fin (l + 1) → ℝ → ℝ}
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ}
    (hact : ∀ j, Continuous (act j)) :
    Continuous (fun ξ : DNNNSRState l n d ↦
      smoothCoupling l d act Ω X hdim lam μ_h μ_v ξ.fst ξ.snd.fst ξ.snd.snd) :=
  contDiff_zero.mp (contDiff_smoothCoupling (fun j ↦ contDiff_zero.mpr (hact j)))

end SmoothCoupling

/-! ### 3. Component Regularizers, Compact Parameter Box, and Total Penalty Objective $Q$ -/

section ComponentRegularizersAndBox

variable {l n : ℕ} {d : Fin (l + 2) → ℕ}

/-- Hidden-layer `ℓ₁` component regularizer `r_h(h_q^{(i)}) = α_i ‖h_q^{(i)}‖_1`. -/
noncomputable def rH (α : Fin l → ℝ) (i : Fin l)
    (hq : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) : ℝ :=
  weightedL1 (α i) hq
theorem rH_def (α : Fin l → ℝ) (i : Fin l) (hq : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) :
    rH α i hq = weightedL1 (α i) hq := by rfl
theorem rH_nonneg {α : Fin l → ℝ} {i : Fin l} (hα : 0 ≤ α i)
    (hq : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) : 0 ≤ rH α i hq :=
  weightedL1_nonneg hα hq

/-- Weight-matrix nuclear-norm component regularizer `r_v(V^{(j)}) = β_j ‖V^{(j)}‖_*`. -/
noncomputable def rV (β : Fin (l + 1) → ℝ) (j : Fin (l + 1))
    (Vj : Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ) : ℝ :=
  β j * Matrix.nuclearNorm Vj
theorem rV_def (β : Fin (l + 1) → ℝ) (j : Fin (l + 1))
    (Vj : Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ) :
    rV β j Vj = β j * Matrix.nuclearNorm Vj := by rfl
theorem rV_nonneg {β : Fin (l + 1) → ℝ} {j : Fin (l + 1)} (hβ : 0 ≤ β j)
    (Vj : Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ) : 0 ≤ rV β j Vj :=
  mul_nonneg hβ (Matrix.nuclearNorm_nonneg Vj)

/-- The `ℓ_∞` norm `‖θ‖_∞ = max_i |θ_i|` across all network weights and biases. -/
def paramsLinfNorm (θ : FCNNParams l d) : ℝ :=
  ↑(Finset.univ.sup fun j : Fin (l + 1) ↦
    (Finset.univ.sup fun r : Fin (d j.succ) ↦
      Finset.univ.sup fun c : Fin (d j.castSucc) ↦ ‖paramWeight θ j r c‖₊) ⊔
    (Finset.univ.sup fun r : Fin (d j.succ) ↦ ‖paramBias θ j r‖₊))
theorem paramsLinfNorm_def (θ : FCNNParams l d) :
    paramsLinfNorm θ = ↑(Finset.univ.sup fun j : Fin (l + 1) ↦
      (Finset.univ.sup fun r : Fin (d j.succ) ↦
        Finset.univ.sup fun c : Fin (d j.castSucc) ↦ ‖paramWeight θ j r c‖₊) ⊔
      (Finset.univ.sup fun r : Fin (d j.succ) ↦ ‖paramBias θ j r‖₊)) := by rfl
theorem paramsLinfNorm_nonneg (θ : FCNNParams l d) : 0 ≤ paramsLinfNorm θ := NNReal.coe_nonneg _

theorem abs_paramWeight_le_paramsLinfNorm (θ : FCNNParams l d) (j : Fin (l + 1))
    (r : Fin (d j.succ)) (c : Fin (d j.castSucc)) :
    |paramWeight θ j r c| ≤ paramsLinfNorm θ := by
  rw [paramsLinfNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr <|
    (Finset.le_sup (f := fun c' : Fin (d j.castSucc) ↦ ‖paramWeight θ j r c'‖₊)
      (Finset.mem_univ c)).trans <|
    (Finset.le_sup (f := fun r' : Fin (d j.succ) ↦
      Finset.univ.sup fun c' : Fin (d j.castSucc) ↦ ‖paramWeight θ j r' c'‖₊)
      (Finset.mem_univ r)).trans <|
    le_sup_left.trans <|
    Finset.le_sup (f := fun j' : Fin (l + 1) ↦
      (Finset.univ.sup fun r' : Fin (d j'.succ) ↦
        Finset.univ.sup fun c' : Fin (d j'.castSucc) ↦ ‖paramWeight θ j' r' c'‖₊) ⊔
      (Finset.univ.sup fun r' : Fin (d j'.succ) ↦ ‖paramBias θ j' r'‖₊)) (Finset.mem_univ j)

theorem abs_paramBias_le_paramsLinfNorm (θ : FCNNParams l d) (j : Fin (l + 1))
    (r : Fin (d j.succ)) : |paramBias θ j r| ≤ paramsLinfNorm θ := by
  rw [paramsLinfNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr <|
    (Finset.le_sup (f := fun r' : Fin (d j.succ) ↦ ‖paramBias θ j r'‖₊)
      (Finset.mem_univ r)).trans <|
    le_sup_right.trans <|
    Finset.le_sup (f := fun j' : Fin (l + 1) ↦
      (Finset.univ.sup fun r' : Fin (d j'.succ) ↦
        Finset.univ.sup fun c' : Fin (d j'.castSucc) ↦ ‖paramWeight θ j' r' c'‖₊) ⊔
      (Finset.univ.sup fun r' : Fin (d j'.succ) ↦ ‖paramBias θ j' r'‖₊)) (Finset.mem_univ j)

/-- Universal upper-bound characterization of `paramsLinfNorm θ ≤ M` for `0 ≤ M`. -/
theorem paramsLinfNorm_le_iff (θ : FCNNParams l d) {M : ℝ} (hM : 0 ≤ M) :
    paramsLinfNorm θ ≤ M ↔
      (∀ (j : Fin (l + 1)) (r : Fin (d j.succ)) (c : Fin (d j.castSucc)),
        |paramWeight θ j r c| ≤ M) ∧
      (∀ (j : Fin (l + 1)) (r : Fin (d j.succ)), |paramBias θ j r| ≤ M) := by
  refine ⟨fun h ↦ ⟨fun j r c ↦ (abs_paramWeight_le_paramsLinfNorm θ j r c).trans h,
    fun j r ↦ (abs_paramBias_le_paramsLinfNorm θ j r).trans h⟩, fun ⟨hW, hb⟩ ↦ ?_⟩
  rw [paramsLinfNorm_def, ← NNReal.coe_mk M hM, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro j _
  rw [sup_le_iff, Finset.sup_le_iff, Finset.sup_le_iff]
  refine ⟨fun r _ ↦ Finset.sup_le_iff.mpr fun c _ ↦ ?_, fun r _ ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs]; exact hW j r c
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs]; exact hb j r

@[simp, grind =] theorem paramsLinfNorm_zero : paramsLinfNorm (0 : FCNNParams l d) = 0 := by
  apply le_antisymm _ (paramsLinfNorm_nonneg _); rw [paramsLinfNorm_le_iff _ le_rfl]; simp
@[simp, grind =] theorem paramsLinfNorm_neg (θ : FCNNParams l d) :
    paramsLinfNorm (-θ) = paramsLinfNorm θ := by simp [paramsLinfNorm_def]

theorem paramsLinfNorm_add_le (θ₁ θ₂ : FCNNParams l d) :
    paramsLinfNorm (θ₁ + θ₂) ≤ paramsLinfNorm θ₁ + paramsLinfNorm θ₂ := by
  rw [paramsLinfNorm_le_iff _ (add_nonneg (paramsLinfNorm_nonneg _) (paramsLinfNorm_nonneg _))]
  refine ⟨fun j r c ↦ ?_, fun j r ↦ ?_⟩
  · simpa only [paramWeight_add, Matrix.add_apply] using
      (abs_add_le _ _).trans (add_le_add (abs_paramWeight_le_paramsLinfNorm θ₁ j r c)
        (abs_paramWeight_le_paramsLinfNorm θ₂ j r c))
  · simpa only [paramBias_add, WithLp.ofLp_add, Pi.add_apply] using
      (abs_add_le _ _).trans (add_le_add (abs_paramBias_le_paramsLinfNorm θ₁ j r)
        (abs_paramBias_le_paramsLinfNorm θ₂ j r))

private lemma paramsLinfNorm_smul_le (a : ℝ) (θ : FCNNParams l d) :
    paramsLinfNorm (a • θ) ≤ |a| * paramsLinfNorm θ := by
  rw [paramsLinfNorm_le_iff _ (mul_nonneg (abs_nonneg a) (paramsLinfNorm_nonneg θ))]
  refine ⟨fun j r c ↦ ?_, fun j r ↦ ?_⟩
  · simp only [paramWeight_smul, Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_paramWeight_le_paramsLinfNorm θ j r c) (abs_nonneg a)
  · simp only [paramBias_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_paramBias_le_paramsLinfNorm θ j r) (abs_nonneg a)

@[simp, grind =] theorem paramsLinfNorm_smul (a : ℝ) (θ : FCNNParams l d) :
    paramsLinfNorm (a • θ) = |a| * paramsLinfNorm θ := by
  by_cases ha : a = 0
  · subst ha; simp
  · refine le_antisymm (paramsLinfNorm_smul_le a θ) ?_
    have hle : paramsLinfNorm θ ≤ |a|⁻¹ * paramsLinfNorm (a • θ) := by
      simpa only [inv_smul_smul₀ ha, abs_inv] using paramsLinfNorm_smul_le a⁻¹ (a • θ)
    exact (le_inv_mul_iff₀ (abs_pos.mpr ha)).mp hle

private lemma continuous_finset_sup_nnreal {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ≥0} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simpa only [Finset.sup_insert] using
      (hf a (Finset.mem_insert_self a s)).sup
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `paramsLinfNorm` and closedness, boundedness, compactness, and convexity of the
parameter box `{θ : FCNNParams l d | paramsLinfNorm θ ≤ M}`. -/
theorem continuous_paramsLinfNorm : Continuous (paramsLinfNorm (l := l) (d := d)) := by
  change Continuous (fun θ : FCNNParams l d ↦ paramsLinfNorm θ)
  simp only [paramsLinfNorm_def]
  refine NNReal.continuous_coe.comp (continuous_finset_sup_nnreal Finset.univ fun j _ ↦ ?_)
  refine (continuous_finset_sup_nnreal Finset.univ fun r _ ↦
    continuous_finset_sup_nnreal Finset.univ fun c _ ↦
      (continuous_paramWeight_entry j r c).nnNorm).sup ?_
  exact continuous_finset_sup_nnreal Finset.univ fun r _ ↦ (continuous_paramBias_entry j r).nnNorm

theorem isClosed_paramsLinfBall (M : ℝ) : IsClosed {θ : FCNNParams l d | paramsLinfNorm θ ≤ M} :=
  isClosed_le continuous_paramsLinfNorm continuous_const

theorem isBounded_paramsLinfBall (M : ℝ) :
    Bornology.IsBounded {θ : FCNNParams l d | paramsLinfNorm θ ≤ M} := by
  by_cases hM : 0 ≤ M
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    let B : ℝ := ∑ j : Fin (l + 1),
      (((d j.succ : ℝ) * ((d j.castSucc : ℝ) * M ^ 2)) + (d j.succ : ℝ) * M ^ 2)
    refine ⟨Real.sqrt B, fun θ hθ ↦ ?_⟩; rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖θ‖ ^ 2 ≤ B := by
      rw [norm_sq_fcnnParams]; refine Finset.sum_le_sum fun j _ ↦ add_le_add ?_ ?_
      · calc ∑ r : Fin (d j.succ), ∑ c : Fin (d j.castSucc), (paramWeight θ j r c) ^ 2
            ≤ ∑ _r : Fin (d j.succ), ∑ _c : Fin (d j.castSucc), M ^ 2 :=
              Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  ((abs_paramWeight_le_paramsLinfNorm θ j r c).trans hθ) 2
          _ = (d j.succ : ℝ) * ((d j.castSucc : ℝ) * M ^ 2) := by simp
      · rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ r : Fin (d j.succ), ‖paramBias θ j r‖ ^ 2
            ≤ ∑ _r : Fin (d j.succ), M ^ 2 := Finset.sum_le_sum fun r _ ↦ by
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  ((abs_paramBias_le_paramsLinfNorm θ j r).trans hθ) 2
          _ = (d j.succ : ℝ) * M ^ 2 := by simp
    exact (Real.sqrt_sq (norm_nonneg θ)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  · convert Bornology.isBounded_empty using 1
    ext θ; exact ⟨fun hle ↦ False.elim (hM ((paramsLinfNorm_nonneg θ).trans hle)), False.elim⟩

theorem isCompact_paramsLinfBall (M : ℝ) : IsCompact {θ : FCNNParams l d | paramsLinfNorm θ ≤ M} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_paramsLinfBall M) (isBounded_paramsLinfBall M)

theorem convex_paramsLinfBall (M : ℝ) : Convex ℝ {θ : FCNNParams l d | paramsLinfNorm θ ≤ M} := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab; change paramsLinfNorm (a • θ₁ + b • θ₂) ≤ M
  have h₁ : paramsLinfNorm θ₁ ≤ M := hθ₁; have h₂ : paramsLinfNorm θ₂ ≤ M := hθ₂
  calc paramsLinfNorm (a • θ₁ + b • θ₂)
      ≤ paramsLinfNorm (a • θ₁) + paramsLinfNorm (b • θ₂) := paramsLinfNorm_add_le _ _
    _ = a * paramsLinfNorm θ₁ + b * paramsLinfNorm θ₂ := by
        rw [paramsLinfNorm_smul, paramsLinfNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    _ = M := by linear_combination M * hab

/-- Extended-real box indicator regularizer `r_θ(θ)` on `FCNNParams l d`. -/
noncomputable def rTheta (M : ℝ) (θ : FCNNParams l d) : EReal :=
  if paramsLinfNorm θ ≤ M then 0 else ⊤
theorem rTheta_def (M : ℝ) (θ : FCNNParams l d) :
    rTheta M θ = if paramsLinfNorm θ ≤ M then 0 else ⊤ := by rfl
theorem rTheta_of_le {M : ℝ} {θ : FCNNParams l d} (h : paramsLinfNorm θ ≤ M) : rTheta M θ = 0 := by
  rw [rTheta_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
theorem rTheta_of_gt {M : ℝ} {θ : FCNNParams l d} (h : M < paramsLinfNorm θ) : rTheta M θ = ⊤ := by
  rw [rTheta_def]; exact ite_eq_right_iff.mpr fun hm ↦ absurd h (not_lt.mpr hm)
theorem rTheta_nonneg (M : ℝ) (θ : FCNNParams l d) : (0 : EReal) ≤ rTheta M θ := by
  rw [rTheta_def]; split_ifs; exacts [le_rfl, le_top]
theorem rTheta_ne_bot (M : ℝ) (θ : FCNNParams l d) : rTheta M θ ≠ ⊥ := by
  rw [rTheta_def]; split_ifs <;> simp

/-- `rTheta M` coincides with `VariationalAnalysis.charIndicator` of the `ℓ_∞` parameter box. -/
theorem rTheta_eq_charIndicator (M : ℝ) (θ : FCNNParams l d) :
    rTheta M θ =
      VariationalAnalysis.charIndicator {y : FCNNParams l d | paramsLinfNorm y ≤ M} θ := by
  by_cases h : paramsLinfNorm θ ≤ M
  · rw [rTheta_of_le h, VariationalAnalysis.charIndicator_of_mem h]
  · rw [rTheta_of_gt (lt_of_not_ge h), VariationalAnalysis.charIndicator_of_notMem h]

/-- Real-valued total penalty objective `g(h, V, θ) + ∑_{q,i} r_h(h_q^{(i)}) + ∑_j r_v(V^{(j)})`. -/
noncomputable def totalObjectiveReal (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d) : ℝ :=
  smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ +
    (∑ q : Fin n, ∑ i : Fin l, rH α i (h q i)) + ∑ j : Fin (l + 1), rV β j (slackMatrix V j)
theorem totalObjectiveReal_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d) :
    totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v h V θ =
      smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ +
        (∑ q : Fin n, ∑ i : Fin l, rH α i (h q i)) +
        ∑ j : Fin (l + 1), rV β j (slackMatrix V j) := by rfl
theorem totalObjectiveReal_nonneg (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ} {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ}
    (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 ≤ μ_h i) (hμ_v : ∀ j, 0 ≤ μ_v j)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d) :
    0 ≤ totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v h V θ := by
  rw [totalObjectiveReal_def]
  refine add_nonneg (add_nonneg
    (smoothCoupling_nonneg l d act Ω X hdim hlam hμ_h hμ_v h V θ) ?_) ?_
  · exact Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun i _ ↦ rH_nonneg (hα i) _
  · exact Finset.sum_nonneg fun j _ ↦ rV_nonneg (hβ j) _
theorem totalObjectiveReal_canonical_eq_l1NuclearObjective
    (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (θ : FCNNParams l d) :
    totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
      (canonicalHiddenSlack l d act X θ) (canonicalWeightSlack l d θ) θ =
      l1NuclearObjective l d act Ω X hdim lam α β θ := by
  simp [totalObjectiveReal_def, smoothCoupling_def, l1NuclearObjective_def, rH_def, rV_def]

/-- Extended-real total penalty objective `Q(ξ)` for Problem `𝒫_μ`. -/
noncomputable def totalObjectiveEReal (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (M : ℝ) (ξ : DNNNSRState l n d) : EReal :=
  (totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v ξ.fst ξ.snd.fst ξ.snd.snd : EReal) +
    rTheta M ξ.snd.snd
theorem totalObjectiveEReal_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (M : ℝ) (ξ : DNNNSRState l n d) :
    totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ =
      (totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v ξ.fst ξ.snd.fst ξ.snd.snd : EReal) +
        rTheta M ξ.snd.snd := by rfl
theorem totalObjectiveEReal_of_le (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    {M : ℝ} {ξ : DNNNSRState l n d} (hM : paramsLinfNorm ξ.snd.snd ≤ M) :
    totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ =
      (totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v ξ.fst ξ.snd.fst ξ.snd.snd : EReal) := by
  rw [totalObjectiveEReal_def, rTheta_of_le hM, add_zero]
theorem totalObjectiveEReal_of_gt (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    {M : ℝ} {ξ : DNNNSRState l n d} (hM : M < paramsLinfNorm ξ.snd.snd) :
    totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ = ⊤ := by
  rw [totalObjectiveEReal_def, rTheta_of_gt hM, EReal.coe_add_top]
theorem totalObjectiveEReal_nonneg (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ} {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ}
    (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 ≤ μ_h i) (hμ_v : ∀ j, 0 ≤ μ_v j) (M : ℝ) (ξ : DNNNSRState l n d) :
    (0 : EReal) ≤ totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ := by
  rw [totalObjectiveEReal_def]
  exact add_nonneg (EReal.coe_nonneg.mpr
    (totalObjectiveReal_nonneg l d act Ω X hdim hlam hα hβ hμ_h hμ_v _ _ _)) (rTheta_nonneg M _)
theorem totalObjectiveEReal_ne_bot (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (M : ℝ) (ξ : DNNNSRState l n d) :
    totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ ≠ ⊥ := by
  by_cases hM : paramsLinfNorm ξ.snd.snd ≤ M
  · rw [totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v hM]; exact EReal.coe_ne_bot _
  · rw [totalObjectiveEReal_of_gt l d act Ω X hdim lam α β μ_h μ_v (lt_of_not_ge hM)]
    exact top_ne_bot

end ComponentRegularizersAndBox

/-! ### 4. Nesterov-Type Parameter Extrapolation -/

section ParameterExtrapolation

variable {l : ℕ} {d : Fin (l + 2) → ℕ}

/-- Nesterov-type extrapolated parameter iterate `θ̂_{k-1} = θ_{k-1} + ω (θ_{k-1} - θ_{k-2})`. -/
def extrapolateTheta (ω : ℝ) (θ_curr θ_prev : FCNNParams l d) : FCNNParams l d :=
  θ_curr + ω • (θ_curr - θ_prev)
theorem extrapolateTheta_def (ω : ℝ) (θ_curr θ_prev : FCNNParams l d) :
    extrapolateTheta ω θ_curr θ_prev = θ_curr + ω • (θ_curr - θ_prev) := by rfl
@[simp, grind =] theorem extrapolateTheta_apply (ω : ℝ) (θ_curr θ_prev : FCNNParams l d)
    (j : Fin (l + 1)) :
    extrapolateTheta ω θ_curr θ_prev j = θ_curr j + ω • (θ_curr j - θ_prev j) := by rfl
@[simp, grind =] theorem extrapolateTheta_zero (θ_curr θ_prev : FCNNParams l d) :
    extrapolateTheta 0 θ_curr θ_prev = θ_curr := by simp [extrapolateTheta_def]
@[simp, grind =] theorem extrapolateTheta_self (ω : ℝ) (θ : FCNNParams l d) :
    extrapolateTheta ω θ θ = θ := by simp [extrapolateTheta_def]
theorem sub_extrapolateTheta (ω : ℝ) (θ_curr θ_prev : FCNNParams l d) :
    θ_curr - extrapolateTheta ω θ_curr θ_prev = -(ω • (θ_curr - θ_prev)) := by
  rw [extrapolateTheta_def, sub_add_cancel_left]
@[simp, grind =] theorem extrapolateTheta_sub_self (ω : ℝ) (θ_curr θ_prev : FCNNParams l d) :
    extrapolateTheta ω θ_curr θ_prev - θ_curr = ω • (θ_curr - θ_prev) := by
  rw [extrapolateTheta_def, add_sub_cancel_left]
@[simp, grind =] theorem norm_sub_extrapolateTheta (ω : ℝ) (θ_curr θ_prev : FCNNParams l d) :
    ‖θ_curr - extrapolateTheta ω θ_curr θ_prev‖ = |ω| * ‖θ_curr - θ_prev‖ := by
  rw [sub_extrapolateTheta, norm_neg, norm_smul, Real.norm_eq_abs]
theorem norm_sub_extrapolateTheta_of_nonneg {ω : ℝ} (hω : 0 ≤ ω)
    (θ_curr θ_prev : FCNNParams l d) :
    ‖θ_curr - extrapolateTheta ω θ_curr θ_prev‖ = ω * ‖θ_curr - θ_prev‖ := by
  rw [norm_sub_extrapolateTheta, abs_of_nonneg hω]

/-- `ℓ_∞` box-radius bound for Nesterov extrapolation: if `0 ≤ M`, `paramsLinfNorm θ₁ ≤ M`, and
`paramsLinfNorm θ₂ ≤ M`, then `paramsLinfNorm (extrapolateTheta ω θ₁ θ₂) ≤ (1 + 2 * |ω|) * M`. -/
theorem paramsLinfNorm_extrapolateTheta_le (ω : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {θ₁ θ₂ : FCNNParams l d} (hθ₁ : paramsLinfNorm θ₁ ≤ M) (hθ₂ : paramsLinfNorm θ₂ ≤ M) :
    paramsLinfNorm (extrapolateTheta ω θ₁ θ₂) ≤ (1 + 2 * |ω|) * M := by
  rw [paramsLinfNorm_le_iff _ (by positivity), extrapolateTheta_def]
  refine ⟨fun j r c ↦ ?_, fun j r ↦ ?_⟩
  · simp only [paramWeight_add, paramWeight_smul, paramWeight_sub, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have h₁ := (abs_paramWeight_le_paramsLinfNorm θ₁ j r c).trans hθ₁
    have h₂ := (abs_paramWeight_le_paramsLinfNorm θ₂ j r c).trans hθ₂
    have hsub := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₁ h₂)) (abs_nonneg ω)
    linarith [abs_add_le (paramWeight θ₁ j r c)
      (ω * (paramWeight θ₁ j r c - paramWeight θ₂ j r c)),
      abs_mul ω (paramWeight θ₁ j r c - paramWeight θ₂ j r c)]
  · simp only [paramBias_add, paramBias_smul, paramBias_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
      WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have h₁ := (abs_paramBias_le_paramsLinfNorm θ₁ j r).trans hθ₁
    have h₂ := (abs_paramBias_le_paramsLinfNorm θ₂ j r).trans hθ₂
    have hsub := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₁ h₂)) (abs_nonneg ω)
    linarith [abs_add_le (paramBias θ₁ j r) (ω * (paramBias θ₁ j r - paramBias θ₂ j r)),
      abs_mul ω (paramBias θ₁ j r - paramBias θ₂ j r)]

end ParameterExtrapolation

end Papers.arxiv_2403_10232
