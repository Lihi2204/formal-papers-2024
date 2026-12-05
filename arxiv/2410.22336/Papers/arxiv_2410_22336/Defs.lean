module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Xia, Yanhao Zhang, Zhihan Zhu,
   "Lipschitz-free Projected Subgradient Method with Time-varying Step-size", arXiv:2410.22336,
   https://arxiv.org/abs/2410.22336, DOI: https://doi.org/10.1007/s40305-025-00629-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.FedererReach
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Combination

/-!
# Definitions for Lipschitz-Free Projected Subgradient Method

Core definitions and basic API for Yong Xia, Yanhao Zhang, and Zhihan Zhu,
*Lipschitz-free Projected Subgradient Method with Time-varying Step-size* (`arXiv:2410.22336`):

- Convex constrained optimization setup (`IsMinimizerOn`, `InClosedBallOn`), Hilbert-space convex
  subdifferential (`convexSubdiff`), Lipschitz subgradient bound (`HasBoundedSubgradientsOn`,
  Assumption 1), and Euclidean/Hilbert metric projection (`projOn`).
- Projected subgradient trajectory predicate (`IsPSGTrajectory`), recursive and closed-form
  cumulative gradient scale (`cumGradScale`, `maxWeightedSubgradNorm`), maximum subgradient norm
  (`maxSubgradNorm`), and step-size families (`lipschitzFreeStepSize`, `classicStepSize`,
  `nesterovStepSize`).
- Weak ergodic weights (`weakErgodicWeight`), weighted ergodic average (`weightedErgodicAvg`),
  and uniform ergodic average (`ergodicAvg`).
-/

public section

namespace Papers.arxiv_2410_22336

open Finset
open scoped RealInnerProductSpace

section BasicOrderSetup

variable {H : Type*}

/-- `xStar` is a global minimizer of `f` on `𝒳`. -/
def IsMinimizerOn (f : H → ℝ) (𝒳 : Set H) (xStar : H) : Prop :=
  xStar ∈ 𝒳 ∧ ∀ x ∈ 𝒳, f xStar ≤ f x

/-- Definitional unfolding of `IsMinimizerOn`. -/
theorem isMinimizerOn_def (f : H → ℝ) (𝒳 : Set H) (xStar : H) :
    IsMinimizerOn f 𝒳 xStar ↔ xStar ∈ 𝒳 ∧ ∀ x ∈ 𝒳, f xStar ≤ f x := by
  unfold IsMinimizerOn; rfl

/-- Membership characterization of `IsMinimizerOn`. -/
@[simp] theorem isMinimizerOn_iff {f : H → ℝ} {𝒳 : Set H} {xStar : H} :
    IsMinimizerOn f 𝒳 xStar ↔ xStar ∈ 𝒳 ∧ ∀ x ∈ 𝒳, f xStar ≤ f x :=
  isMinimizerOn_def f 𝒳 xStar

end BasicOrderSetup

section BallSetup

variable {H : Type*} [NormedAddCommGroup H]

/-- Every point of `𝒳` lies within Euclidean distance `R` of `xStar`. -/
def InClosedBallOn (𝒳 : Set H) (xStar : H) (R : ℝ) : Prop :=
  ∀ x ∈ 𝒳, ‖x - xStar‖ ≤ R

/-- Definitional unfolding of `InClosedBallOn`. -/
theorem inClosedBallOn_def (𝒳 : Set H) (xStar : H) (R : ℝ) :
    InClosedBallOn 𝒳 xStar R ↔ ∀ x ∈ 𝒳, ‖x - xStar‖ ≤ R := by
  unfold InClosedBallOn; rfl

/-- Membership characterization of `InClosedBallOn`. -/
@[simp] theorem inClosedBallOn_iff {𝒳 : Set H} {xStar : H} {R : ℝ} :
    InClosedBallOn 𝒳 xStar R ↔ ∀ x ∈ 𝒳, ‖x - xStar‖ ≤ R :=
  inClosedBallOn_def 𝒳 xStar R

end BallSetup

section HilbertSetup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Hilbert-space convex subdifferential $\partial f(x)$ defined via `TauCeti.subdifferential`. -/
noncomputable def convexSubdiff (f : H → ℝ) (x : H) : Set H :=
  TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x

/-- Definitional unfolding of `convexSubdiff`. -/
theorem convexSubdiff_def (f : H → ℝ) (x : H) :
    convexSubdiff f x = TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x := by
  unfold convexSubdiff; rfl

/-- Subgradient inequality characterization `g ∈ ∂f(x) ↔ ∀ y, f(x) + ⟪y - x, g⟫ ≤ f(y)`. -/
@[simp] theorem mem_convexSubdiff_iff {f : H → ℝ} {x g : H} :
    g ∈ convexSubdiff f x ↔ ∀ y : H, f x + ⟪y - x, g⟫ ≤ f y := by
  rw [convexSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply]

/-- Assumption 1: uniform bound `L > 0` on norms of subgradients over `𝒳`. -/
def HasBoundedSubgradientsOn (f : H → ℝ) (𝒳 : Set H) (L : ℝ) : Prop :=
  0 < L ∧ ∀ x ∈ 𝒳, ∀ g ∈ convexSubdiff f x, ‖g‖ ≤ L

/-- Definitional unfolding of `HasBoundedSubgradientsOn`. -/
theorem hasBoundedSubgradientsOn_def (f : H → ℝ) (𝒳 : Set H) (L : ℝ) :
    HasBoundedSubgradientsOn f 𝒳 L ↔
      0 < L ∧ ∀ x ∈ 𝒳, ∀ g ∈ convexSubdiff f x, ‖g‖ ≤ L := by
  unfold HasBoundedSubgradientsOn; rfl

/-- Membership characterization of `HasBoundedSubgradientsOn`. -/
@[simp] theorem hasBoundedSubgradientsOn_iff {f : H → ℝ} {𝒳 : Set H} {L : ℝ} :
    HasBoundedSubgradientsOn f 𝒳 L ↔
      0 < L ∧ ∀ x ∈ 𝒳, ∀ g ∈ convexSubdiff f x, ‖g‖ ≤ L :=
  hasBoundedSubgradientsOn_def f 𝒳 L

/-- Orthogonal/metric projection onto `𝒳` in a real Hilbert space. -/
noncomputable def projOn (𝒳 : Set H) (y : H) : H :=
  Metric.nearestPointProj 𝒳 y

omit [InnerProductSpace ℝ H] in
/-- Definitional unfolding of `projOn`. -/
theorem projOn_def (𝒳 : Set H) (y : H) : projOn 𝒳 y = Metric.nearestPointProj 𝒳 y := by
  unfold projOn; rfl

/-- Projection onto a nonempty closed convex set `𝒳` lands in `𝒳`. -/
theorem projOn_mem [CompleteSpace H] {𝒳 : Set H} (h𝒳_ne : 𝒳.Nonempty) (h𝒳_closed : IsClosed 𝒳)
    (h𝒳_conv : Convex ℝ 𝒳) (y : H) : projOn 𝒳 y ∈ 𝒳 := by
  rw [projOn_def]
  have hunp : y ∈ Metric.unpSet 𝒳 := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex h𝒳_ne h𝒳_closed h𝒳_conv]; trivial
  exact Metric.nearestPointProj_mem_of_mem_unpSet hunp

/-- Variational inequality characterizing projection onto a nonempty closed convex set `𝒳`:
`⟪y - projOn 𝒳 y, z - projOn 𝒳 y⟫ ≤ 0` for all `z ∈ 𝒳`. -/
theorem inner_sub_projOn_le_zero [CompleteSpace H] {𝒳 : Set H} (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_closed : IsClosed 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (y : H) {z : H} (hz : z ∈ 𝒳) :
    ⟪y - projOn 𝒳 y, z - projOn 𝒳 y⟫ ≤ 0 := by
  rw [projOn_def]
  have hunp : y ∈ Metric.unpSet 𝒳 := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex h𝒳_ne h𝒳_closed h𝒳_conv]; trivial
  have hmem := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
  exact ((Metric.mem_metricProjSet_iff_inner_le_zero h𝒳_conv).1 hmem).2 z hz

/-- Non-expansiveness of projection toward any point `z ∈ 𝒳`:
`‖projOn 𝒳 y - z‖ ^ 2 ≤ ‖y - z‖ ^ 2`. -/
theorem norm_projOn_sub_sq_le [CompleteSpace H] {𝒳 : Set H} (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_closed : IsClosed 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (y : H) {z : H} (hz : z ∈ 𝒳) :
    ‖projOn 𝒳 y - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
  set p : H := projOn 𝒳 y
  have hinner : ⟪y - p, z - p⟫ ≤ 0 := inner_sub_projOn_le_zero h𝒳_ne h𝒳_closed h𝒳_conv y hz
  have hdecomp : y - z = (y - p) + (p - z) := by abel
  have hsq : ‖y - z‖ ^ 2 = ‖y - p‖ ^ 2 + 2 * ⟪y - p, p - z⟫ + ‖p - z‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real]
  have hinner' : ⟪y - p, p - z⟫ = -⟪y - p, z - p⟫ := by
    rw [show p - z = -(z - p) by abel, inner_neg_right]
  nlinarith [sq_nonneg ‖y - p‖]

/-- A `t`-step trajectory `(x, g)` of the projected subgradient method with step-sizes `η`:
`x 1 ∈ 𝒳` and for `s = 1, ..., t`, `g s ∈ ∂f(x s)` and `x (s + 1) = projOn 𝒳 (x s - η s • g s)`. -/
def IsPSGTrajectory (f : H → ℝ) (𝒳 : Set H) (η : ℕ → ℝ) (g x : ℕ → H) (t : ℕ) : Prop :=
  x 1 ∈ 𝒳 ∧ ∀ s ∈ Icc 1 t, g s ∈ convexSubdiff f (x s) ∧ x (s + 1) = projOn 𝒳 (x s - η s • g s)

/-- Definitional unfolding of `IsPSGTrajectory`. -/
theorem isPSGTrajectory_def (f : H → ℝ) (𝒳 : Set H) (η : ℕ → ℝ) (g x : ℕ → H) (t : ℕ) :
    IsPSGTrajectory f 𝒳 η g x t ↔
      x 1 ∈ 𝒳 ∧
        ∀ s ∈ Icc 1 t, g s ∈ convexSubdiff f (x s) ∧ x (s + 1) = projOn 𝒳 (x s - η s • g s) := by
  unfold IsPSGTrajectory; rfl

/-- All iterates `x 1, ..., x (t + 1)` of a PSG trajectory lie in `𝒳`. -/
theorem IsPSGTrajectory.mem_feasible [CompleteSpace H] {f : H → ℝ} {𝒳 : Set H} {η : ℕ → ℝ}
    {g x : ℕ → H} {t : ℕ} (htraj : IsPSGTrajectory f 𝒳 η g x t) (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_closed : IsClosed 𝒳) (h𝒳_conv : Convex ℝ 𝒳) {s : ℕ} (hs : s ∈ Icc 1 (t + 1)) :
    x s ∈ 𝒳 := by
  rw [mem_Icc] at hs
  rcases hs with ⟨hs1, hst⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs1
  induction k with
  | zero => simpa using htraj.1
  | succ k ih =>
    have hk_mem : 1 + k ∈ Icc 1 t := mem_Icc.mpr ⟨by omega, by omega⟩
    rw [show 1 + (k + 1) = (1 + k) + 1 by ring, (htraj.2 (1 + k) hk_mem).2]
    exact projOn_mem h𝒳_ne h𝒳_closed h𝒳_conv _

end HilbertSetup

section StepSizeAndWeights

variable {H : Type*} [NormedAddCommGroup H]

/-- Recursive cumulative weighted subgradient scale `G_s` (`\eqref{G_s}`):
`G_0 = 0` and `G_s = max(G_{s-1}, ‖g_s‖ s^{(1-a)/2})`. -/
noncomputable def cumGradScale (a : ℝ) (g : ℕ → H) : ℕ → ℝ
  | 0 => 0
  | s + 1 => max (cumGradScale a g s) (‖g (s + 1)‖ * ((s + 1 : ℕ) : ℝ) ^ ((1 - a) / 2))

/-- Base-case evaluation `cumGradScale a g 0 = 0`. -/
@[simp] theorem cumGradScale_zero (a : ℝ) (g : ℕ → H) : cumGradScale a g 0 = 0 := by
  conv_lhs => unfold cumGradScale

/-- Step evaluation `cumGradScale a g (s + 1)`. -/
@[simp] theorem cumGradScale_succ (a : ℝ) (g : ℕ → H) (s : ℕ) :
    cumGradScale a g (s + 1) =
      max (cumGradScale a g s) (‖g (s + 1)‖ * ((s + 1 : ℕ) : ℝ) ^ ((1 - a) / 2)) := by
  conv_lhs => unfold cumGradScale

/-- `cumGradScale a g s` is always nonnegative. -/
theorem cumGradScale_nonneg (a : ℝ) (g : ℕ → H) (s : ℕ) : 0 ≤ cumGradScale a g s := by
  induction s with
  | zero => simp
  | succ s ih => exact le_max_of_le_left ih

/-- `cumGradScale a g` is monotone in `s`. -/
theorem cumGradScale_mono (a : ℝ) (g : ℕ → H) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    cumGradScale a g s₁ ≤ cumGradScale a g s₂ := by
  induction hs with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (le_max_left _ _)

/-- Closed-form maximum `max_{j = 1, ..., s} ‖g_j‖ j^{(1-a)/2}` (`\eqref{G_s1}`). -/
noncomputable def maxWeightedSubgradNorm (a : ℝ) (g : ℕ → H) (s : ℕ) : ℝ :=
  if hs : 1 ≤ s then
    (Icc 1 s).sup' (nonempty_Icc.mpr hs) fun j ↦ ‖g j‖ * (j : ℝ) ^ ((1 - a) / 2)
  else 0

/-- Definitional unfolding of `maxWeightedSubgradNorm`. -/
theorem maxWeightedSubgradNorm_def (a : ℝ) (g : ℕ → H) (s : ℕ) :
    maxWeightedSubgradNorm a g s =
      if hs : 1 ≤ s then
        (Icc 1 s).sup' (nonempty_Icc.mpr hs) fun j ↦ ‖g j‖ * (j : ℝ) ^ ((1 - a) / 2)
      else 0 := by
  unfold maxWeightedSubgradNorm; rfl

/-- Equivalence `\eqref{G_s1}` between recursive `cumGradScale` and `maxWeightedSubgradNorm`
for all `s ≥ 1`. -/
theorem cumGradScale_eq_maxWeightedSubgradNorm (a : ℝ) (g : ℕ → H) {s : ℕ} (hs : 1 ≤ s) :
    cumGradScale a g s = maxWeightedSubgradNorm a g s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero =>
    simp [maxWeightedSubgradNorm_def, cumGradScale_succ, cumGradScale_zero]
  | succ k ih =>
    have hk1 : 1 ≤ 1 + k := by omega
    have hk2 : 1 ≤ (1 + k) + 1 := by omega
    rw [show 1 + (k + 1) = (1 + k) + 1 by ring, cumGradScale_succ, ih hk1]
    simp only [maxWeightedSubgradNorm_def, hk1, hk2, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · refine max_le ?_ ?_
      · rw [sup'_le_iff]
        intro j hj
        exact le_sup' (fun i ↦ ‖g i‖ * (i : ℝ) ^ ((1 - a) / 2))
          (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (Nat.le_succ _)⟩)
      · exact le_sup' (fun i ↦ ‖g i‖ * (i : ℝ) ^ ((1 - a) / 2))
          (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    · rw [sup'_le_iff]
      intro j hj
      rcases eq_or_lt_of_le (mem_Icc.mp hj).2 with rfl | hlt
      · exact le_max_right _ _
      · exact le_max_of_le_left
          (le_sup' (fun i ↦ ‖g i‖ * (i : ℝ) ^ ((1 - a) / 2))
            (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, Nat.lt_succ_iff.mp hlt⟩))

/-- Maximum subgradient norm `max_{s = 1, ..., t} ‖g_s‖` over iterations `1, ..., t`. -/
noncomputable def maxSubgradNorm (g : ℕ → H) (t : ℕ) : ℝ :=
  if ht : 1 ≤ t then
    (Icc 1 t).sup' (nonempty_Icc.mpr ht) fun s ↦ ‖g s‖
  else 0

/-- Definitional unfolding of `maxSubgradNorm`. -/
theorem maxSubgradNorm_def (g : ℕ → H) (t : ℕ) :
    maxSubgradNorm g t =
      if ht : 1 ≤ t then
        (Icc 1 t).sup' (nonempty_Icc.mpr ht) fun s ↦ ‖g s‖
      else 0 := by
  unfold maxSubgradNorm; rfl

/-- `maxSubgradNorm g t` is nonnegative. -/
theorem maxSubgradNorm_nonneg (g : ℕ → H) (t : ℕ) : 0 ≤ maxSubgradNorm g t := by
  rw [maxSubgradNorm_def]
  split_ifs with ht
  · exact le_sup'_of_le (fun s ↦ ‖g s‖) (left_mem_Icc.mpr ht) (norm_nonneg _)
  · exact le_rfl

/-- Every iterate subgradient norm `‖g s‖` for `s ∈ Icc 1 t` is bounded by `maxSubgradNorm g t`. -/
theorem norm_le_maxSubgradNorm (g : ℕ → H) {t s : ℕ} (hs : s ∈ Icc 1 t) :
    ‖g s‖ ≤ maxSubgradNorm g t := by
  have ht : 1 ≤ t := (mem_Icc.mp hs).1.trans (mem_Icc.mp hs).2
  rw [maxSubgradNorm_def]
  simp only [ht, ↓reduceDIte]
  exact le_sup' (fun j ↦ ‖g j‖) hs

/-- Novel Lipschitz-free step-size family `\eqref{size3}`: `η_s = R / (G_s s^{a/2})`. -/
noncomputable def lipschitzFreeStepSize (R a : ℝ) (g : ℕ → H) (s : ℕ) : ℝ :=
  R / (cumGradScale a g s * (s : ℝ) ^ (a / 2))

/-- Definitional unfolding of `lipschitzFreeStepSize`. -/
theorem lipschitzFreeStepSize_def (R a : ℝ) (g : ℕ → H) (s : ℕ) :
    lipschitzFreeStepSize R a g s = R / (cumGradScale a g s * (s : ℝ) ^ (a / 2)) := by
  unfold lipschitzFreeStepSize; rfl

/-- Evaluation formula for `lipschitzFreeStepSize`. -/
@[simp] theorem lipschitzFreeStepSize_apply (R a : ℝ) (g : ℕ → H) (s : ℕ) :
    lipschitzFreeStepSize R a g s = R / (cumGradScale a g s * (s : ℝ) ^ (a / 2)) :=
  lipschitzFreeStepSize_def R a g s

/-- Classic time-varying step-size `\eqref{size2}`: `η_s = R / (L √s)`. -/
noncomputable def classicStepSize (R L : ℝ) (s : ℕ) : ℝ :=
  R / (L * Real.sqrt (s : ℝ))

/-- Definitional unfolding of `classicStepSize`. -/
theorem classicStepSize_def (R L : ℝ) (s : ℕ) :
    classicStepSize R L s = R / (L * Real.sqrt (s : ℝ)) := by
  unfold classicStepSize; rfl

/-- Evaluation formula for `classicStepSize`. -/
@[simp] theorem classicStepSize_apply (R L : ℝ) (s : ℕ) :
    classicStepSize R L s = R / (L * Real.sqrt (s : ℝ)) :=
  classicStepSize_def R L s

/-- Nesterov subgradient-normalized step-size `\eqref{Nesterov}`: `η_s = R / (‖g_s‖ √s)`. -/
noncomputable def nesterovStepSize (R : ℝ) (g : ℕ → H) (s : ℕ) : ℝ :=
  R / (‖g s‖ * Real.sqrt (s : ℝ))

/-- Definitional unfolding of `nesterovStepSize`. -/
theorem nesterovStepSize_def (R : ℝ) (g : ℕ → H) (s : ℕ) :
    nesterovStepSize R g s = R / (‖g s‖ * Real.sqrt (s : ℝ)) := by
  unfold nesterovStepSize; rfl

/-- Evaluation formula for `nesterovStepSize`. -/
@[simp] theorem nesterovStepSize_apply (R : ℝ) (g : ℕ → H) (s : ℕ) :
    nesterovStepSize R g s = R / (‖g s‖ * Real.sqrt (s : ℝ)) :=
  nesterovStepSize_def R g s

/-- Weak ergodic weights `w_s^{(k)}` (`\eqref{weight}`):
`1 / η_s^k` when `k ≤ 0` (used for `-1 ≤ k ≤ 0`), and `s^{k/2}` when `k > 0`. -/
noncomputable def weakErgodicWeight (R a : ℝ) (g : ℕ → H) (k : ℝ) (s : ℕ) : ℝ :=
  if k ≤ 0 then 1 / (lipschitzFreeStepSize R a g s) ^ k else (s : ℝ) ^ (k / 2)

/-- Definitional unfolding of `weakErgodicWeight`. -/
theorem weakErgodicWeight_def (R a : ℝ) (g : ℕ → H) (k : ℝ) (s : ℕ) :
    weakErgodicWeight R a g k s =
      if k ≤ 0 then 1 / (lipschitzFreeStepSize R a g s) ^ k else (s : ℝ) ^ (k / 2) := by
  unfold weakErgodicWeight; rfl

/-- Evaluation of `weakErgodicWeight` for `k ≤ 0`. -/
theorem weakErgodicWeight_of_le_zero (R a : ℝ) (g : ℕ → H) {k : ℝ} (hk : k ≤ 0) (s : ℕ) :
    weakErgodicWeight R a g k s = 1 / (lipschitzFreeStepSize R a g s) ^ k := by
  rw [weakErgodicWeight_def, ite_eq_left_iff]
  exact fun h ↦ absurd hk h

/-- Evaluation of `weakErgodicWeight` for `0 < k`. -/
theorem weakErgodicWeight_of_pos (R a : ℝ) (g : ℕ → H) {k : ℝ} (hk : 0 < k) (s : ℕ) :
    weakErgodicWeight R a g k s = (s : ℝ) ^ (k / 2) := by
  rw [weakErgodicWeight_def, ite_eq_right_iff]
  exact fun h ↦ absurd hk (not_lt.mpr h)

/-- Evaluation of `weakErgodicWeight` at `k = 0`: identically `1`. -/
@[simp] theorem weakErgodicWeight_zero (R a : ℝ) (g : ℕ → H) (s : ℕ) :
    weakErgodicWeight R a g 0 s = 1 := by
  simp [weakErgodicWeight_def]

end StepSizeAndWeights

section ErgodicAverages

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Weighted ergodic average `(∑_{s=1}^t w_s)^{-1} • ∑_{s=1}^t w_s • x_s`. -/
noncomputable def weightedErgodicAvg (w : ℕ → ℝ) (x : ℕ → H) (t : ℕ) : H :=
  (∑ s ∈ Icc 1 t, w s)⁻¹ • ∑ s ∈ Icc 1 t, w s • x s

/-- Definitional unfolding of `weightedErgodicAvg`. -/
theorem weightedErgodicAvg_def (w : ℕ → ℝ) (x : ℕ → H) (t : ℕ) :
    weightedErgodicAvg w x t = (∑ s ∈ Icc 1 t, w s)⁻¹ • ∑ s ∈ Icc 1 t, w s • x s := by
  unfold weightedErgodicAvg; rfl

/-- Uniform ergodic average `(1 / t) • ∑_{s=1}^t x_s`. -/
noncomputable def ergodicAvg (x : ℕ → H) (t : ℕ) : H :=
  ((t : ℝ)⁻¹) • ∑ s ∈ Icc 1 t, x s

/-- Definitional unfolding of `ergodicAvg`. -/
theorem ergodicAvg_def (x : ℕ → H) (t : ℕ) :
    ergodicAvg x t = ((t : ℝ)⁻¹) • ∑ s ∈ Icc 1 t, x s := by
  unfold ergodicAvg; rfl

/-- Uniform weights `w_s = 1` recover the uniform ergodic average `ergodicAvg x t`. -/
theorem weightedErgodicAvg_one_eq_ergodicAvg (x : ℕ → H) (t : ℕ) :
    weightedErgodicAvg (fun _ ↦ (1 : ℝ)) x t = ergodicAvg x t := by
  simp [weightedErgodicAvg_def, ergodicAvg_def, Nat.card_Icc]

end ErgodicAverages

end Papers.arxiv_2410_22336

end
