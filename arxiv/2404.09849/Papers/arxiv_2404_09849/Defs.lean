module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Susana N. Gomes,
   Marie-Therese Wolfram, "Steering opinion dynamics through control of social networks",
   arXiv:2404.09849 (v1), https://arxiv.org/abs/2404.09849. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Controlled Opinion-Network Dynamics (`arXiv:2404.09849v1`)

This module defines the foundational network, opinion, interaction, and control objects from
Section 2 (and standard kernels introduced in Section 3.2) of Andrew Nugent, Susana N. Gomes,
and Marie-Therese Wolfram, *"Steering opinion dynamics through control of social networks"*
(`arXiv:2404.09849v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_09849.inDegree` and `Papers.arxiv_2404_09849.outDegree`: individual in-
  and out-degrees on a weighted social network `Fin N → Fin N → ℝ`.
- `Papers.arxiv_2404_09849.IsBoundedOpinion`, `Papers.arxiv_2404_09849.IsOrderedOpinion`, and
  `Papers.arxiv_2404_09849.IsNetworkWeight`: domain predicates for opinions in `[-1, 1]^N`,
  monotone opinion labelings, and unit-diagonal networks in `[0, 1]^{N × N}`.
- `Papers.arxiv_2404_09849.opinionDrift`: right-hand side of the opinion evolution ODE.
- `Papers.arxiv_2404_09849.IsInteractionFunction`, `Papers.arxiv_2404_09849.boundedConfidence`,
  `Papers.arxiv_2404_09849.IsSmoothedBoundedConfidence`,
  `Papers.arxiv_2404_09849.piecewiseSmoothedBoundedConfidence`, and
  `Papers.arxiv_2404_09849.expInteraction`: interaction function assumptions and concrete
  discontinuous, smoothed bounded confidence, and exponential kernels.
- `Papers.arxiv_2404_09849.IsControlFunction`, `Papers.arxiv_2404_09849.memoryControl`,
  `Papers.arxiv_2404_09849.logisticControl`, `Papers.arxiv_2404_09849.quadRate`, and
  `Papers.arxiv_2404_09849.linearTarget`: edge-weight control assumptions and rate/target
  kernels.
- `Papers.arxiv_2404_09849.IsControlledODESolution`: solution predicate for the coupled
  opinion-network ODE system on `[0, ∞)`.
- `Papers.arxiv_2404_09849.vecMin`, `Papers.arxiv_2404_09849.vecMax`,
  `Papers.arxiv_2404_09849.vecDiameter`, `Papers.arxiv_2404_09849.minOpinion`,
  `Papers.arxiv_2404_09849.maxOpinion`, and `Papers.arxiv_2404_09849.opinionDiameter`:
  population minimum, maximum, and diameter functionals.

## Source correspondence

- `main.tex` lines 38–52, line 396: `inDegree`, `outDegree`, `IsBoundedOpinion`, `IsOrderedOpinion`,
  `IsNetworkWeight`, `opinionDrift`, `IsControlledODESolution`.
- `main.tex` lines 54–75 (`\label{Assumptions on phi}`, Definition 2.1): `IsInteractionFunction`,
  `boundedConfidence`, `not_continuousOn_boundedConfidence`, `IsSmoothedBoundedConfidence`,
  `piecewiseSmoothedBoundedConfidence`.
- `main.tex` lines 79–105 (`\label{Assumptions on f}`,
  Remark 2.1 `\label{Eqn: Logistic weight controls}`): `IsControlFunction`, `memoryControl`,
  `isControlFunction_memoryControl`, `logisticControl`, `logisticControl_zero_right`,
  `logisticControl_one_right`.
- `main.tex` lines 120–125: `vecMin`, `vecMax`, `vecDiameter`, `minOpinion`, `maxOpinion`,
  `opinionDiameter`.
- `main.tex` lines 430–437: `expInteraction`, `quadRate`, `linearTarget`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2404_09849

/-! ### 1. Network Degrees, Admissible States, and Opinion Drift -/

/-- Individual `i`'s in-degree `∑_{j=1}^N w_{ij}` in a weighted network `w`. -/
def inDegree {N : ℕ} (w : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, w i j

theorem inDegree_def {N : ℕ} (w : Fin N → Fin N → ℝ) :
    inDegree w = fun i ↦ ∑ j : Fin N, w i j := by rfl

@[simp]
theorem inDegree_apply {N : ℕ} (w : Fin N → Fin N → ℝ) (i : Fin N) :
    inDegree w i = ∑ j : Fin N, w i j := by rfl

/-- Individual `i`'s out-degree `∑_{j=1}^N w_{ji}` in a weighted network `w`. -/
def outDegree {N : ℕ} (w : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, w j i

theorem outDegree_def {N : ℕ} (w : Fin N → Fin N → ℝ) :
    outDegree w = fun i ↦ ∑ j : Fin N, w j i := by rfl

@[simp]
theorem outDegree_apply {N : ℕ} (w : Fin N → Fin N → ℝ) (i : Fin N) :
    outDegree w i = ∑ j : Fin N, w j i := by rfl

/-- Total out-degree across all individuals equals total in-degree. -/
theorem sum_outDegree_eq_sum_inDegree {N : ℕ} (w : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, outDegree w i) = ∑ i : Fin N, inDegree w i := by
  simp only [outDegree_apply, inDegree_apply]
  exact Finset.sum_comm

/-- An opinion vector `x : Fin N → ℝ` lies in the bounded opinion cube `[-1, 1]^N`. -/
def IsBoundedOpinion {N : ℕ} (x : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, x i ∈ Icc (-1 : ℝ) 1

@[simp]
theorem isBoundedOpinion_iff {N : ℕ} {x : Fin N → ℝ} :
    IsBoundedOpinion x ↔ ∀ i : Fin N, x i ∈ Icc (-1 : ℝ) 1 := by rfl

/-- An opinion vector `x : Fin N → ℝ` is non-decreasing with respect to agent indices. -/
def IsOrderedOpinion {N : ℕ} (x : Fin N → ℝ) : Prop :=
  Monotone x

@[simp]
theorem isOrderedOpinion_iff {N : ℕ} {x : Fin N → ℝ} :
    IsOrderedOpinion x ↔ Monotone x := by rfl

/-- A network weight matrix `w : Fin N → Fin N → ℝ` has entries in `[0, 1]` and unit self-weights
`w i i = 1` for every `i`. -/
def IsNetworkWeight {N : ℕ} (w : Fin N → Fin N → ℝ) : Prop :=
  (∀ i j : Fin N, w i j ∈ Icc (0 : ℝ) 1) ∧ ∀ i : Fin N, w i i = 1

@[simp]
theorem isNetworkWeight_iff {N : ℕ} {w : Fin N → Fin N → ℝ} :
    IsNetworkWeight w ↔ (∀ i j : Fin N, w i j ∈ Icc (0 : ℝ) 1) ∧ ∀ i : Fin N, w i i = 1 := by
  rfl

theorem IsNetworkWeight.nonneg {N : ℕ} {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (i j : Fin N) : 0 ≤ w i j :=
  ((isNetworkWeight_iff.mp hw).1 i j).1

theorem IsNetworkWeight.le_one {N : ℕ} {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (i j : Fin N) : w i j ≤ 1 :=
  ((isNetworkWeight_iff.mp hw).1 i j).2

theorem IsNetworkWeight.diag {N : ℕ} {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (i : Fin N) : w i i = 1 :=
  (isNetworkWeight_iff.mp hw).2 i

theorem IsNetworkWeight.one_le_inDegree {N : ℕ} {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (i : Fin N) : 1 ≤ inDegree w i := by
  rw [inDegree_apply, ← hw.diag i]
  exact Finset.single_le_sum (fun j _ ↦ hw.nonneg i j) (Finset.mem_univ i)

theorem IsNetworkWeight.inDegree_pos {N : ℕ} {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (i : Fin N) : 0 < inDegree w i :=
  lt_of_lt_of_le zero_lt_one (hw.one_le_inDegree i)

theorem IsNetworkWeight.inDegree_ne_zero {N : ℕ} {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (i : Fin N) : inDegree w i ≠ 0 :=
  (hw.inDegree_pos i).ne'

theorem IsNetworkWeight.inDegree_le_card {N : ℕ} {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (i : Fin N) : inDegree w i ≤ N := by
  rw [inDegree_apply]
  refine (Finset.sum_le_sum fun j _ ↦ hw.le_one i j).trans ?_
  simp

theorem IsNetworkWeight.one_le_outDegree {N : ℕ} {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (i : Fin N) : 1 ≤ outDegree w i := by
  rw [outDegree_apply, ← hw.diag i]
  exact Finset.single_le_sum (fun j _ ↦ hw.nonneg j i) (Finset.mem_univ i)

theorem IsNetworkWeight.outDegree_pos {N : ℕ} {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (i : Fin N) : 0 < outDegree w i :=
  lt_of_lt_of_le zero_lt_one (hw.one_le_outDegree i)

theorem IsNetworkWeight.outDegree_ne_zero {N : ℕ} {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (i : Fin N) : outDegree w i ≠ 0 :=
  (hw.outDegree_pos i).ne'

theorem IsNetworkWeight.outDegree_le_card {N : ℕ} {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (i : Fin N) : outDegree w i ≤ N := by
  rw [outDegree_apply]
  refine (Finset.sum_le_sum fun j _ ↦ hw.le_one j i).trans ?_
  simp

theorem IsNetworkWeight.sum_erase_eq_inDegree_sub_one {N : ℕ} {w : Fin N → Fin N → ℝ}
    (hw : IsNetworkWeight w) (i : Fin N) :
    (∑ j ∈ Finset.univ.erase i, w i j) = inDegree w i - 1 := by
  have h := Finset.add_sum_erase Finset.univ (fun j ↦ w i j) (Finset.mem_univ i)
  rw [hw.diag i, ← inDegree_apply] at h
  linarith

theorem IsNetworkWeight.inDegree_sub_one_le {N : ℕ} {w : Fin N → Fin N → ℝ}
    (hw : IsNetworkWeight w) (i : Fin N) :
    inDegree w i - 1 ≤ (N : ℝ) - 1 := by
  linarith [hw.inDegree_le_card i]

theorem IsNetworkWeight.sum_outDegree_ge_card {N : ℕ} {w : Fin N → Fin N → ℝ}
    (hw : IsNetworkWeight w) :
    (N : ℝ) ≤ ∑ i : Fin N, outDegree w i := by
  refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ hw.one_le_outDegree i)
  simp

theorem IsNetworkWeight.sum_outDegree_pos {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    (hw : IsNetworkWeight w) :
    0 < ∑ i : Fin N, outDegree w i := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact hN.trans_le hw.sum_outDegree_ge_card

/-- Right-hand side `(1 / k_i) ∑_{j=1}^N w_{ij} φ(|x_j - x_i|) (x_j - x_i)` of the opinion
evolution ODE for individual `i`. -/
noncomputable def opinionDrift {N : ℕ} (φ : ℝ → ℝ) (w : Fin N → Fin N → ℝ)
    (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (1 / inDegree w i) * ∑ j : Fin N, w i j * φ |x j - x i| * (x j - x i)

theorem opinionDrift_def {N : ℕ} (φ : ℝ → ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) :
    opinionDrift φ w x = fun i ↦
      (1 / inDegree w i) * ∑ j : Fin N, w i j * φ |x j - x i| * (x j - x i) := by rfl

@[simp]
theorem opinionDrift_apply {N : ℕ} (φ : ℝ → ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ)
    (i : Fin N) :
    opinionDrift φ w x i =
      (1 / inDegree w i) * ∑ j : Fin N, w i j * φ |x j - x i| * (x j - x i) := by rfl

/-- The self-interaction term `j = i` vanishes in `opinionDrift`. -/
theorem opinionDrift_eq_sum_erase {N : ℕ} (φ : ℝ → ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ)
    (i : Fin N) :
    opinionDrift φ w x i =
      (1 / inDegree w i) *
        ∑ j ∈ Finset.univ.erase i, w i j * φ |x j - x i| * (x j - x i) := by
  rw [opinionDrift_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp

/-! ### 2. Interaction Functions, Bounded Confidence, and Weight Controls -/

/-- Standing interaction-function conditions: `φ` maps `[0, 2]` into `[0, 1]`, satisfies
`0 < φ 0`, and is Lipschitz continuous on `[0, 2]` with Lipschitz constant `L_φ`. -/
def IsInteractionFunction (φ : ℝ → ℝ) (L_φ : ℝ≥0) : Prop :=
  (∀ r ∈ Icc (0 : ℝ) 2, φ r ∈ Icc (0 : ℝ) 1) ∧
    0 < φ 0 ∧
    LipschitzOnWith L_φ φ (Icc (0 : ℝ) 2)

@[simp]
theorem isInteractionFunction_iff {φ : ℝ → ℝ} {L_φ : ℝ≥0} :
    IsInteractionFunction φ L_φ ↔
      (∀ r ∈ Icc (0 : ℝ) 2, φ r ∈ Icc (0 : ℝ) 1) ∧
        0 < φ 0 ∧
        LipschitzOnWith L_φ φ (Icc (0 : ℝ) 2) := by rfl

theorem IsInteractionFunction.nonneg {φ : ℝ → ℝ} {L_φ : ℝ≥0} (hφ : IsInteractionFunction φ L_φ)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) : 0 ≤ φ r :=
  ((isInteractionFunction_iff.mp hφ).1 r hr).1

theorem IsInteractionFunction.le_one {φ : ℝ → ℝ} {L_φ : ℝ≥0} (hφ : IsInteractionFunction φ L_φ)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) : φ r ≤ 1 :=
  ((isInteractionFunction_iff.mp hφ).1 r hr).2

theorem IsInteractionFunction.pos_zero {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) : 0 < φ 0 :=
  (isInteractionFunction_iff.mp hφ).2.1

theorem IsInteractionFunction.lipschitzOnWith {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) : LipschitzOnWith L_φ φ (Icc (0 : ℝ) 2) :=
  (isInteractionFunction_iff.mp hφ).2.2

theorem IsInteractionFunction.continuousOn {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) : ContinuousOn φ (Icc (0 : ℝ) 2) :=
  hφ.lipschitzOnWith.continuousOn

theorem IsInteractionFunction.dist_le {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Icc (0 : ℝ) 2) (hr₂ : r₂ ∈ Icc (0 : ℝ) 2) :
    |φ r₁ - φ r₂| ≤ (L_φ : ℝ) * |r₁ - r₂| := by
  simpa only [Real.dist_eq] using hφ.lipschitzOnWith.dist_le_mul r₁ hr₁ r₂ hr₂

/-- Discontinuous bounded confidence interaction function equal to `1` on `[0, R]` and `0`
outside `[0, R]`. -/
noncomputable def boundedConfidence (R : ℝ) (r : ℝ) : ℝ :=
  if r ∈ Icc (0 : ℝ) R then 1 else 0

theorem boundedConfidence_def (R : ℝ) :
    boundedConfidence R = fun r ↦ if r ∈ Icc (0 : ℝ) R then 1 else 0 := by rfl

@[simp]
theorem boundedConfidence_apply (R r : ℝ) :
    boundedConfidence R r = if r ∈ Icc (0 : ℝ) R then 1 else 0 := by rfl

theorem boundedConfidence_of_mem {R r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) :
    boundedConfidence R r = 1 := by
  rw [boundedConfidence_apply, ite_eq_left hr]

theorem boundedConfidence_of_gt {R r : ℝ} (hr : R < r) :
    boundedConfidence R r = 0 := by
  rw [boundedConfidence_apply, ite_eq_right fun h ↦ not_le_of_gt hr h.2]

/-- For `R ∈ [0, 2)`, `boundedConfidence R` has a jump discontinuity at `R` on `[0, 2]`. -/
theorem not_continuousOn_boundedConfidence {R : ℝ} (hR₀ : 0 ≤ R) (hR₂ : R < 2) :
    ¬ ContinuousOn (boundedConfidence R) (Icc (0 : ℝ) 2) := by
  intro hcont
  have hR_mem : R ∈ Icc (0 : ℝ) 2 := ⟨hR₀, hR₂.le⟩
  have hcw : ContinuousWithinAt (boundedConfidence R) (Icc (0 : ℝ) 2) R :=
    hcont R hR_mem
  have hval : boundedConfidence R R = 1 := boundedConfidence_of_mem ⟨hR₀, le_rfl⟩
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨δ, hδ, hball⟩ := hcw (1 / 2) (by norm_num)
  set r := min 2 (R + δ / 2)
  have hr_gt : R < r := lt_min hR₂ (by linarith)
  have hr_mem : r ∈ Icc (0 : ℝ) 2 := ⟨hR₀.trans hr_gt.le, min_le_left _ _⟩
  have hr_dist : dist r R < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)]
    have : r ≤ R + δ / 2 := min_le_right _ _
    linarith
  have hlt := hball hr_mem hr_dist
  rw [boundedConfidence_of_gt hr_gt, hval, Real.dist_eq] at hlt
  norm_num at hlt

/-- A smoothed bounded confidence interaction function with radius `R ∈ (0, 2]` satisfies
`IsInteractionFunction φ L_φ` and equals `1` identically on `[0, R]`. -/
def IsSmoothedBoundedConfidence (φ : ℝ → ℝ) (L_φ : ℝ≥0) (R : ℝ) : Prop :=
  IsInteractionFunction φ L_φ ∧ 0 < R ∧ R ≤ 2 ∧ ∀ r ∈ Icc (0 : ℝ) R, φ r = 1

@[simp]
theorem isSmoothedBoundedConfidence_iff {φ : ℝ → ℝ} {L_φ : ℝ≥0} {R : ℝ} :
    IsSmoothedBoundedConfidence φ L_φ R ↔
      IsInteractionFunction φ L_φ ∧ 0 < R ∧ R ≤ 2 ∧ ∀ r ∈ Icc (0 : ℝ) R, φ r = 1 := by rfl

theorem IsSmoothedBoundedConfidence.isInteractionFunction {φ : ℝ → ℝ} {L_φ : ℝ≥0} {R : ℝ}
    (hφ : IsSmoothedBoundedConfidence φ L_φ R) : IsInteractionFunction φ L_φ :=
  (isSmoothedBoundedConfidence_iff.mp hφ).1

theorem IsSmoothedBoundedConfidence.radius_pos {φ : ℝ → ℝ} {L_φ : ℝ≥0} {R : ℝ}
    (hφ : IsSmoothedBoundedConfidence φ L_φ R) : 0 < R :=
  (isSmoothedBoundedConfidence_iff.mp hφ).2.1

theorem IsSmoothedBoundedConfidence.radius_le_two {φ : ℝ → ℝ} {L_φ : ℝ≥0} {R : ℝ}
    (hφ : IsSmoothedBoundedConfidence φ L_φ R) : R ≤ 2 :=
  (isSmoothedBoundedConfidence_iff.mp hφ).2.2.1

theorem IsSmoothedBoundedConfidence.eq_one {φ : ℝ → ℝ} {L_φ : ℝ≥0} {R : ℝ}
    (hφ : IsSmoothedBoundedConfidence φ L_φ R) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) :
    φ r = 1 :=
  (isSmoothedBoundedConfidence_iff.mp hφ).2.2.2 r hr

/-- Clamping a real scalar to `[a, b]` via `max a (min b ·)` is `1`-Lipschitz. -/
theorem abs_max_min_sub_le (a b x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total b x with hbx | hbx <;> rcases le_total b y with hby | hby <;>
      simp only [min_eq_left, min_eq_right, *] <;>
      rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  rcases le_total a (min b x) with hax | hax <;> rcases le_total a (min b y) with hay | hay <;>
    simp only [max_eq_left, max_eq_right, *] <;>
    rw [abs_le] <;> constructor <;>
    linarith [abs_le.mp hmin, le_abs_self (min b x - min b y), neg_le_abs (min b x - min b y)]

/-- Piecewise-linear smoothed bounded confidence kernel equal to `1` on `[0, R]`, decreasing
linearly to `0` on `[R, R₁]`, and equal to `0` above `R₁`. -/
noncomputable def piecewiseSmoothedBoundedConfidence (R R₁ : ℝ) (r : ℝ) : ℝ :=
  max 0 (min 1 ((R₁ - r) / (R₁ - R)))

theorem piecewiseSmoothedBoundedConfidence_def (R R₁ : ℝ) :
    piecewiseSmoothedBoundedConfidence R R₁ =
      fun r ↦ max 0 (min 1 ((R₁ - r) / (R₁ - R))) := by rfl

@[simp]
theorem piecewiseSmoothedBoundedConfidence_apply (R R₁ r : ℝ) :
    piecewiseSmoothedBoundedConfidence R R₁ r =
      max 0 (min 1 ((R₁ - r) / (R₁ - R))) := by rfl

/-- For `0 < R < R₁ ≤ 2`, `piecewiseSmoothedBoundedConfidence R R₁` is a smoothed bounded
confidence function of radius `R` with Lipschitz constant `(R₁ - R)⁻¹`. -/
theorem isSmoothedBoundedConfidence_piecewise {R R₁ : ℝ} (hR : 0 < R) (hRR₁ : R < R₁)
    (hR₁ : R₁ ≤ 2) :
    IsSmoothedBoundedConfidence (piecewiseSmoothedBoundedConfidence R R₁)
      (Real.toNNReal (1 / (R₁ - R))) R := by
  have hdiff : 0 < R₁ - R := sub_pos.mpr hRR₁
  refine ⟨⟨fun r _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩, ?_, ?_⟩,
    hR, hRR₁.le.trans hR₁, fun r hr ↦ ?_⟩
  · simp only [piecewiseSmoothedBoundedConfidence_apply, sub_zero]
    have h1 : 1 ≤ R₁ / (R₁ - R) := by
      rw [le_div_iff₀ hdiff]; linarith
    rw [min_eq_left h1, max_eq_right zero_le_one]
    exact zero_lt_one
  · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    simp only [piecewiseSmoothedBoundedConfidence_apply]
    refine (abs_max_min_sub_le 0 1 ((R₁ - x) / (R₁ - R)) ((R₁ - y) / (R₁ - R))).trans_eq ?_
    have : (R₁ - x) / (R₁ - R) - (R₁ - y) / (R₁ - R) = -(x - y) / (R₁ - R) := by ring
    rw [this, abs_div, abs_neg, abs_of_pos hdiff, one_div_mul_eq_div]
  · simp only [piecewiseSmoothedBoundedConfidence_apply]
    have h1 : 1 ≤ (R₁ - r) / (R₁ - R) := by
      rw [le_div_iff₀ hdiff]; linarith [hr.2]
    rw [min_eq_left h1, max_eq_right zero_le_one]

/-- Exponential interaction kernel `φ(r) = exp(-r)`. -/
noncomputable def expInteraction (r : ℝ) : ℝ :=
  Real.exp (-r)

theorem expInteraction_def : expInteraction = fun r ↦ Real.exp (-r) := by rfl

@[simp]
theorem expInteraction_apply (r : ℝ) :
    expInteraction r = Real.exp (-r) := by rfl

theorem expInteraction_zero : expInteraction 0 = 1 := by
  simp

theorem expInteraction_pos (r : ℝ) : 0 < expInteraction r :=
  Real.exp_pos (-r)

/-- `expInteraction` satisfies `IsInteractionFunction` on `[0, 2]` with Lipschitz constant `1`. -/
theorem isInteractionFunction_expInteraction :
    IsInteractionFunction expInteraction 1 := by
  refine ⟨fun r hr ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [hr.1])⟩,
    by rw [expInteraction_zero]; exact zero_lt_one, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  simp only [Real.dist_eq, expInteraction_apply, NNReal.coe_one, one_mul]
  have hderiv : ∀ z ∈ Icc (0 : ℝ) 2, HasDerivWithinAt (fun r ↦ Real.exp (-r))
      (-Real.exp (-z)) (Icc 0 2) z := fun z _ ↦ by
    simpa using (hasDerivWithinAt_id z (Icc 0 2)).neg.exp
  have hbound : ∀ z ∈ Icc (0 : ℝ) 2, ‖-Real.exp (-z)‖ ≤ (1 : ℝ) := fun z hz ↦ by
    rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [hz.1])
  simpa only [Real.norm_eq_abs, one_mul, abs_sub_comm] using
    convex_Icc (0 : ℝ) 2 |>.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hy hx

/-- Standing edge-weight control function conditions: `f(0, w) = 0` on `[0, 1]`, `f(u, 0) ≥ 0`,
`f(u, 1) ≤ 0`, and `|f(u, w)| ≤ S_max` on `ℝ × [0, 1]` for `S_max > 0`. -/
def IsControlFunction (f : ℝ → ℝ → ℝ) (S_max : ℝ) : Prop :=
  (∀ w ∈ Icc (0 : ℝ) 1, f 0 w = 0) ∧
    (∀ u : ℝ, 0 ≤ f u 0) ∧
    (∀ u : ℝ, f u 1 ≤ 0) ∧
    0 < S_max ∧
    ∀ u : ℝ, ∀ w ∈ Icc (0 : ℝ) 1, |f u w| ≤ S_max

@[simp]
theorem isControlFunction_iff {f : ℝ → ℝ → ℝ} {S_max : ℝ} :
    IsControlFunction f S_max ↔
      (∀ w ∈ Icc (0 : ℝ) 1, f 0 w = 0) ∧
        (∀ u : ℝ, 0 ≤ f u 0) ∧
        (∀ u : ℝ, f u 1 ≤ 0) ∧
        0 < S_max ∧
        ∀ u : ℝ, ∀ w ∈ Icc (0 : ℝ) 1, |f u w| ≤ S_max := by rfl

/-- Memory weight control function `f(u, w) = s(u) (ℓ(u) - w)` with rate `s` and target `ℓ`. -/
def memoryControl (s ℓ : ℝ → ℝ) (u w : ℝ) : ℝ :=
  s u * (ℓ u - w)

theorem memoryControl_def (s ℓ : ℝ → ℝ) :
    memoryControl s ℓ = fun u w ↦ s u * (ℓ u - w) := by rfl

@[simp]
theorem memoryControl_apply (s ℓ : ℝ → ℝ) (u w : ℝ) :
    memoryControl s ℓ u w = s u * (ℓ u - w) := by rfl

/-- When `s 0 = 0`, `0 ≤ s u ≤ S_max` (`S_max > 0`), and `ℓ u ∈ [0, 1]`, `memoryControl s ℓ`
satisfies `IsControlFunction`. -/
theorem isControlFunction_memoryControl {s ℓ : ℝ → ℝ} {S_max : ℝ}
    (hs0 : s 0 = 0) (hs_nonneg : ∀ u, 0 ≤ s u) (hs_le : ∀ u, s u ≤ S_max)
    (hS : 0 < S_max) (hℓ : ∀ u, ℓ u ∈ Icc (0 : ℝ) 1) :
    IsControlFunction (memoryControl s ℓ) S_max := by
  rw [isControlFunction_iff]
  refine ⟨fun w _ ↦ by simp [hs0], fun u ↦ ?_, fun u ↦ ?_, hS, fun u w hw ↦ ?_⟩
  · simp only [memoryControl_apply, sub_zero]
    exact mul_nonneg (hs_nonneg u) (hℓ u).1
  · simp only [memoryControl_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (hs_nonneg u) (sub_nonpos.mpr (hℓ u).2)
  · simp only [memoryControl_apply, abs_mul, abs_of_nonneg (hs_nonneg u)]
    have habs : |ℓ u - w| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hℓ u).1, hw.2], by linarith [(hℓ u).2, hw.1]⟩
    calc s u * |ℓ u - w| ≤ S_max * 1 :=
          mul_le_mul (hs_le u) habs (abs_nonneg _) hS.le
      _ = S_max := mul_one S_max

/-- Logistic weight control function `f(u, w) = u w (1 - w)`. -/
def logisticControl (u w : ℝ) : ℝ :=
  u * w * (1 - w)

theorem logisticControl_def : logisticControl = fun u w ↦ u * w * (1 - w) := by rfl

@[simp]
theorem logisticControl_apply (u w : ℝ) :
    logisticControl u w = u * w * (1 - w) := by rfl

/-- Logistic weight dynamics vanish at `w = 0` for every control input `u`, preventing edge
creation from zero initial weight. -/
theorem logisticControl_zero_right (u : ℝ) : logisticControl u 0 = 0 := by
  simp

/-- Logistic weight dynamics vanish at `w = 1` for every control input `u`. -/
theorem logisticControl_one_right (u : ℝ) : logisticControl u 1 = 0 := by
  simp

/-- Quadratic control speed function `s(u) = S u^2`. -/
def quadRate (S u : ℝ) : ℝ :=
  S * u ^ 2

theorem quadRate_def (S : ℝ) : quadRate S = fun u ↦ S * u ^ 2 := by rfl

@[simp]
theorem quadRate_apply (S u : ℝ) :
    quadRate S u = S * u ^ 2 := by rfl

theorem quadRate_zero (S : ℝ) : quadRate S 0 = 0 := by
  simp

/-- Affine control target function `ℓ(u) = (u + 1) / 2` mapping `[-1, 1]` onto `[0, 1]`. -/
noncomputable def linearTarget (u : ℝ) : ℝ :=
  (u + 1) / 2

theorem linearTarget_def : linearTarget = fun u ↦ (u + 1) / 2 := by rfl

@[simp]
theorem linearTarget_apply (u : ℝ) :
    linearTarget u = (u + 1) / 2 := by rfl

theorem linearTarget_neg_one : linearTarget (-1) = 0 := by
  norm_num

theorem linearTarget_zero : linearTarget 0 = 1 / 2 := by
  norm_num

theorem linearTarget_one : linearTarget 1 = 1 := by
  norm_num

theorem linearTarget_mem_Icc {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    linearTarget u ∈ Icc (0 : ℝ) 1 := by
  rw [linearTarget_apply]
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-! ### 3. Coupled ODE System Predicate and Population Extrema -/

/-- A trajectory pair `(x, w)` on `[0, ∞)` driven by control `u` solves the coupled
opinion-network ODE system when `x(t) ∈ [-1, 1]^N` and `w(t) ∈ [0, 1]^{N × N}` (with unit
diagonal) are continuous on `[0, ∞)`, `x_i` satisfies the opinion ODE with right-hand side
`opinionDrift φ (w t) (x t) i`, and each off-diagonal weight `w_{ij}` (`i ≠ j`) satisfies the
integral form of `dw_{ij}/dt = f(u_{ij}, w_{ij})`. -/
structure IsControlledODESolution {N : ℕ} (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u : ℝ → Fin N → Fin N → ℝ) (x : ℝ → Fin N → ℝ)
    (w : ℝ → Fin N → Fin N → ℝ) : Prop where
  /-- Opinions remain in `[-1, 1]^N` for all `t ≥ 0`. -/
  valid_x : ∀ t ≥ 0, IsBoundedOpinion (x t)
  /-- Network weights remain in `[0, 1]^{N × N}` with unit diagonal for all `t ≥ 0`. -/
  valid_w : ∀ t ≥ 0, IsNetworkWeight (w t)
  /-- Each opinion trajectory `t ↦ x t i` is continuous on `[0, ∞)`. -/
  cont_x : ∀ i : Fin N, ContinuousOn (fun t ↦ x t i) (Ici 0)
  /-- Each edge-weight trajectory `t ↦ w t i j` is continuous on `[0, ∞)`. -/
  cont_w : ∀ i j : Fin N, ContinuousOn (fun t ↦ w t i j) (Ici 0)
  /-- Each opinion trajectory satisfies `dx_i/dt = opinionDrift φ (w t) (x t) i` on `[0, ∞)`. -/
  deriv_x : ∀ t ≥ 0, ∀ i : Fin N,
    HasDerivWithinAt (fun s ↦ x s i) (opinionDrift φ (w t) (x t) i) (Ici 0) t
  /-- Each off-diagonal weight satisfies `w_{ij}(t) = w_{ij}(0) + ∫_0^t f(u_{ij}, w_{ij})`. -/
  weight_int : ∀ t ≥ 0, ∀ i j : Fin N, i ≠ j →
    IntervalIntegrable (fun s ↦ f (u s i j) (w s i j)) volume 0 t ∧
      w t i j = w 0 i j + ∫ s in (0 : ℝ)..t, f (u s i j) (w s i j)

/-- Minimum entry of an opinion vector `x₀ : Fin N → ℝ`, defaulting to `0` when `N = 0`. -/
def vecMin {N : ℕ} (x₀ : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.inf' h x₀
  else 0

/-- Maximum entry of an opinion vector `x₀ : Fin N → ℝ`, defaulting to `0` when `N = 0`. -/
def vecMax {N : ℕ} (x₀ : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.sup' h x₀
  else 0

/-- Opinion diameter `max_i x₀_i - min_i x₀_i` of an opinion vector `x₀ : Fin N → ℝ`. -/
def vecDiameter {N : ℕ} (x₀ : Fin N → ℝ) : ℝ :=
  vecMax x₀ - vecMin x₀

@[simp]
theorem vecDiameter_apply {N : ℕ} (x₀ : Fin N → ℝ) :
    vecDiameter x₀ = vecMax x₀ - vecMin x₀ := by rfl

/-- Minimum opinion `x_m(t) = min_{i ∈ Λ} x_i(t)` along a trajectory `x` at time `t`. -/
def minOpinion {N : ℕ} (x : ℝ → Fin N → ℝ) (t : ℝ) : ℝ :=
  vecMin (x t)

theorem minOpinion_def {N : ℕ} (x : ℝ → Fin N → ℝ) :
    minOpinion x = fun t ↦ vecMin (x t) := by rfl

@[simp]
theorem minOpinion_apply {N : ℕ} (x : ℝ → Fin N → ℝ) (t : ℝ) :
    minOpinion x t = vecMin (x t) := by rfl

/-- Maximum opinion `x^M(t) = max_{i ∈ Λ} x_i(t)` along a trajectory `x` at time `t`. -/
def maxOpinion {N : ℕ} (x : ℝ → Fin N → ℝ) (t : ℝ) : ℝ :=
  vecMax (x t)

theorem maxOpinion_def {N : ℕ} (x : ℝ → Fin N → ℝ) :
    maxOpinion x = fun t ↦ vecMax (x t) := by rfl

@[simp]
theorem maxOpinion_apply {N : ℕ} (x : ℝ → Fin N → ℝ) (t : ℝ) :
    maxOpinion x t = vecMax (x t) := by rfl

/-- Population opinion diameter `D(t) = x^M(t) - x_m(t)` along a trajectory `x` at time `t`. -/
def opinionDiameter {N : ℕ} (x : ℝ → Fin N → ℝ) (t : ℝ) : ℝ :=
  vecDiameter (x t)

theorem opinionDiameter_def {N : ℕ} (x : ℝ → Fin N → ℝ) :
    opinionDiameter x = fun t ↦ vecDiameter (x t) := by rfl

theorem opinionDiameter_eq_sub {N : ℕ} (x : ℝ → Fin N → ℝ) (t : ℝ) :
    opinionDiameter x t = maxOpinion x t - minOpinion x t := by rfl

@[simp]
theorem opinionDiameter_apply {N : ℕ} (x : ℝ → Fin N → ℝ) (t : ℝ) :
    opinionDiameter x t = vecMax (x t) - vecMin (x t) := by rfl

theorem vecMin_le {N : ℕ} (x₀ : Fin N → ℝ) (i : Fin N) :
    vecMin x₀ ≤ x₀ i := by
  have h : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [vecMin, dite_eq_left h]
  exact Finset.inf'_le _ (Finset.mem_univ i)

theorem le_vecMax {N : ℕ} (x₀ : Fin N → ℝ) (i : Fin N) :
    x₀ i ≤ vecMax x₀ := by
  have h : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [vecMax, dite_eq_left h]
  exact Finset.le_sup' _ (Finset.mem_univ i)

theorem vecMin_of_not_nonempty {N : ℕ} (h : ¬ (Finset.univ : Finset (Fin N)).Nonempty)
    (x₀ : Fin N → ℝ) :
    vecMin x₀ = 0 := by
  rw [vecMin, dite_eq_right h]

theorem vecMax_of_not_nonempty {N : ℕ} (h : ¬ (Finset.univ : Finset (Fin N)).Nonempty)
    (x₀ : Fin N → ℝ) :
    vecMax x₀ = 0 := by
  rw [vecMax, dite_eq_right h]

theorem le_vecMin_iff {N : ℕ} [NeZero N] {x₀ : Fin N → ℝ} {c : ℝ} :
    c ≤ vecMin x₀ ↔ ∀ i : Fin N, c ≤ x₀ i := by
  have h : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  rw [vecMin, dite_eq_left h]
  simp

theorem vecMax_le_iff {N : ℕ} [NeZero N] {x₀ : Fin N → ℝ} {c : ℝ} :
    vecMax x₀ ≤ c ↔ ∀ i : Fin N, x₀ i ≤ c := by
  have h : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  rw [vecMax, dite_eq_left h]
  simp

theorem exists_eq_vecMin {N : ℕ} [NeZero N] (x₀ : Fin N → ℝ) :
    ∃ i : Fin N, x₀ i = vecMin x₀ := by
  have h : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  rw [vecMin, dite_eq_left h]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' h x₀
  exact ⟨i, hi.symm⟩

theorem exists_eq_vecMax {N : ℕ} [NeZero N] (x₀ : Fin N → ℝ) :
    ∃ i : Fin N, x₀ i = vecMax x₀ := by
  have h : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  rw [vecMax, dite_eq_left h]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' h x₀
  exact ⟨i, hi.symm⟩

theorem vecMin_le_vecMax {N : ℕ} (x₀ : Fin N → ℝ) :
    vecMin x₀ ≤ vecMax x₀ := by
  by_cases h : (Finset.univ : Finset (Fin N)).Nonempty
  · obtain ⟨i, _⟩ := h
    exact (vecMin_le x₀ i).trans (le_vecMax x₀ i)
  · rw [vecMin, vecMax, dite_eq_right h, dite_eq_right h]

theorem vecDiameter_nonneg {N : ℕ} (x₀ : Fin N → ℝ) :
    0 ≤ vecDiameter x₀ :=
  sub_nonneg.mpr (vecMin_le_vecMax x₀)

theorem abs_sub_le_vecDiameter {N : ℕ} (x₀ : Fin N → ℝ) (i j : Fin N) :
    |x₀ i - x₀ j| ≤ vecDiameter x₀ := by
  rw [vecDiameter_apply, abs_le]
  constructor <;> linarith [vecMin_le x₀ i, le_vecMax x₀ i, vecMin_le x₀ j, le_vecMax x₀ j]

theorem vecDiameter_le_two_of_isBoundedOpinion {N : ℕ} {x₀ : Fin N → ℝ}
    (hx : IsBoundedOpinion x₀) :
    vecDiameter x₀ ≤ 2 := by
  by_cases h : (Finset.univ : Finset (Fin N)).Nonempty
  · obtain ⟨i, _⟩ := h
    have : NeZero N := ⟨Nat.ne_of_gt (Fin.pos i)⟩
    have hM : vecMax x₀ ≤ 1 := vecMax_le_iff.mpr fun j ↦ ((isBoundedOpinion_iff.mp hx) j).2
    have hm : -1 ≤ vecMin x₀ := le_vecMin_iff.mpr fun j ↦ ((isBoundedOpinion_iff.mp hx) j).1
    rw [vecDiameter_apply]
    linarith
  · rw [vecDiameter, vecMax, vecMin, dite_eq_right h, dite_eq_right h]
    norm_num

theorem minOpinion_le {N : ℕ} (x : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) :
    minOpinion x t ≤ x t i :=
  vecMin_le (x t) i

theorem le_maxOpinion {N : ℕ} (x : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) :
    x t i ≤ maxOpinion x t :=
  le_vecMax (x t) i

theorem le_minOpinion_iff {N : ℕ} [NeZero N] {x : ℝ → Fin N → ℝ} {t c : ℝ} :
    c ≤ minOpinion x t ↔ ∀ i : Fin N, c ≤ x t i := by
  rw [minOpinion_apply, le_vecMin_iff]

theorem maxOpinion_le_iff {N : ℕ} [NeZero N] {x : ℝ → Fin N → ℝ} {t c : ℝ} :
    maxOpinion x t ≤ c ↔ ∀ i : Fin N, x t i ≤ c := by
  rw [maxOpinion_apply, vecMax_le_iff]

theorem exists_eq_minOpinion {N : ℕ} [NeZero N] (x : ℝ → Fin N → ℝ) (t : ℝ) :
    ∃ i : Fin N, x t i = minOpinion x t :=
  exists_eq_vecMin (x t)

theorem exists_eq_maxOpinion {N : ℕ} [NeZero N] (x : ℝ → Fin N → ℝ) (t : ℝ) :
    ∃ i : Fin N, x t i = maxOpinion x t :=
  exists_eq_vecMax (x t)

theorem minOpinion_le_maxOpinion {N : ℕ} (x : ℝ → Fin N → ℝ) (t : ℝ) :
    minOpinion x t ≤ maxOpinion x t :=
  vecMin_le_vecMax (x t)

theorem opinionDiameter_nonneg {N : ℕ} (x : ℝ → Fin N → ℝ) (t : ℝ) :
    0 ≤ opinionDiameter x t :=
  vecDiameter_nonneg (x t)

theorem abs_sub_le_opinionDiameter {N : ℕ} (x : ℝ → Fin N → ℝ) (t : ℝ) (i j : Fin N) :
    |x t i - x t j| ≤ opinionDiameter x t :=
  abs_sub_le_vecDiameter (x t) i j

theorem opinionDiameter_le_two_of_isBoundedOpinion {N : ℕ} {x : ℝ → Fin N → ℝ} {t : ℝ}
    (hx : IsBoundedOpinion (x t)) :
    opinionDiameter x t ≤ 2 :=
  vecDiameter_le_two_of_isBoundedOpinion hx

end Papers.arxiv_2404_09849
