module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Göß, Alexander Martin, Sebastian
   Pokutta, Kartikey Sharma, "Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint
   Functions", arXiv:2403.11546, https://arxiv.org/abs/2403.11546, DOI:
   https://doi.org/10.1007/s10898-025-01563-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Norm-Induced Cuts, Method NIC, Differentiable Lipschitz Bounds, and Covering/Packing Numbers

This module formalizes the problem setup, norm-induced cuts, relaxed subproblems, oracle-driven
Method NIC, continuously differentiable global Lipschitz constant bounds, and metric covering and
packing numbers from Sections 1–2 (with the compactness remark in Section 3 and Tikhomirov's
covering-packing inequality in Section 4.1) of *Norm-induced Cuts: Outer Approximation for
Lipschitzian Constraint Functions* (`arXiv:2403.11546`).

## Main declarations

- **Problem `(P)`, norm-induced cuts, and feasible region `Q`**: `pi_sup_zero_apply`,
  `piLp_ofLp_sup_zero_apply`, `norm_sup_zero_eq_zero_iff`, `norm_sup_zero_pos_iff`,
  `norm_sup_zero_le_norm_sub_of_le_zero`, `norm_sup_zero_le_norm_sub_of_le_zero'`,
  `continuous_norm_sup_zero`, `cutRadius`, `IsNormInducedCut`, `feasibleSet`,
  `isCompact_feasibleSet`, `isCompact_feasibleSet_of_lipschitz`, `exists_isMinOn_feasibleSet`.
- **Relaxed sets `Q_k` and Method NIC**: `relaxedSet`, `relaxedSet_succ`, `relaxedSet_succ_eq_sep`,
  `antitone_relaxedSet`, `relaxedSet_congr`, `isCompact_relaxedSet`, `nicSeq`, `nicSeq_apply`,
  `NICOutcome`, `nicRun`, `nicRun_eq_infeasible_iff`, `nicRun_eq_returned_iff`,
  `nicRun_eq_infinite_iff`, `globalMinOracle`, `globalMinOracle_mem_and_isMinOn`.
- **`C^1` global Lipschitz constant bounds**: `nonempty_image_norm_fderiv_segment`,
  `bddAbove_image_norm_fderiv_segment`, `norm_sub_le_sSup_norm_fderiv_segment_mul`,
  `norm_sub_le_sSup_norm_fderiv_segment_mul_piLp`, `nonempty_image_norm_fderiv_convexHull`,
  `bddAbove_image_norm_fderiv_convexHull`, `norm_sub_le_sSup_norm_fderiv_convexHull_mul`,
  `lipschitz_convexHull_of_contDiffOn`.
- **Open balls, `ε`-coverings, and `ε`-packings**: `mem_ball_iff_norm_sub_lt`,
  `ball_eq_setOf_norm_sub_lt`, `ball_zero_eq`, `IsOpenBallCover`, `openInternalCoveringNumber`,
  `exists_isOpenBallCover_card_eq`, `openInternalCoveringNumber_lt_top_of_isCompact`, `IsPacking`,
  `isPacking_iff_pairwise_disjoint_half_ball`, `normPackingNumber`, `exists_isPacking_card_eq`,
  `card_le_card_of_isPacking_of_isOpenBallCover`,
  `normPackingNumber_two_mul_le_openInternalCoveringNumber`,
  `normPackingNumber_le_openInternalCoveringNumber_half`, `normPackingNumber_lt_top_of_isCompact`.

## Source correspondence

- Problem `(P)` (`introduction.tex:5-22`), `algorithm.tex:30-33`, Remark 3.1
  (`convergence.tex:14-23`): `feasibleSet`, `feasibleSet_def`, `mem_feasibleSet_iff`,
  `feasibleSet_subset`, `feasibleSet_eq_inter_preimage`, `isCompact_feasibleSet`,
  `isCompact_feasibleSet_of_lipschitz`, `exists_isMinOn_feasibleSet`.
- Definition 2.1, Eq. `(NC)` (`algorithm.tex:10-27`):
  `pi_sup_zero_apply`, `piLp_ofLp_sup_zero_apply`, `norm_sup_zero_eq_zero_iff`,
  `norm_sup_zero_pos_iff`, `norm_sup_zero_le_norm_sub_of_le_zero`,
  `norm_sup_zero_le_norm_sub_of_le_zero'`, `continuous_norm_sup_zero`, `cutRadius`, `cutRadius_def`,
  `cutRadius_nonneg`, `cutRadius_eq_zero_of_le_zero`, `cutRadius_eq_zero_iff`, `cutRadius_pos_iff`,
  `continuousOn_cutRadius`, `IsNormInducedCut`, `isNormInducedCut_def`, `isNormInducedCut_iff`,
  `isNormInducedCut_iff_cutRadius_le`, `isNormInducedCut_iff_notMem_ball`,
  `isNormInducedCut_of_le_zero`, `not_isNormInducedCut_self`, `isNormInducedCut_of_lipschitz`,
  `isClosed_setOf_isNormInducedCut`.
- Definition 2.2, Problem `(P_k)`, Remark 2.3 (`algorithm.tex:36-70`):
  `relaxedSet`, `relaxedSet_def`, `mem_relaxedSet_iff`, `relaxedSet_zero`, `relaxedSet_succ`,
  `relaxedSet_succ_eq_sep`, `relaxedSet_subset`, `antitone_relaxedSet`, `relaxedSet_congr`,
  `isCompact_relaxedSet`.
- Method NIC (`algorithm.tex:90-110`):
  `nicSeq`, `nicSeq_apply`, `nicSeq_zero`, `NICOutcome`, `nicRun`, `nicRun_eq_infeasible_iff`,
  `nicRun_eq_returned_iff`, `nicRun_eq_infinite_iff`, `globalMinOracle`,
  `globalMinOracle_mem_and_isMinOn_of_exists`, `globalMinOracle_mem_and_isMinOn`,
  `globalMinOracle_mem`, `isMinOn_globalMinOracle`.
- Section 2.1.1, Eq. (1) (`algorithm.tex:148-173`):
  `nonempty_image_norm_fderiv_segment`, `bddAbove_image_norm_fderiv_segment`,
  `norm_sub_le_sSup_norm_fderiv_segment_mul`, `norm_sub_le_sSup_norm_fderiv_segment_mul_piLp`,
  `nonempty_image_norm_fderiv_convexHull`, `bddAbove_image_norm_fderiv_convexHull`,
  `norm_sub_le_sSup_norm_fderiv_convexHull_mul`, `lipschitz_convexHull_of_contDiffOn`.
- Definition 2.6 (`algorithm.tex:306-316`):
  `mem_ball_iff_norm_sub_lt`, `ball_eq_setOf_norm_sub_lt`, `ball_zero_eq`.
- Definition 2.7 (`algorithm.tex:321-340`), Remark 4.2 (`termination.tex:47-56`):
  `IsOpenBallCover`, `isOpenBallCover_def`, `isOpenBallCover_iff`, `openInternalCoveringNumber`,
  `openInternalCoveringNumber_def`, `openInternalCoveringNumber_empty`,
  `openInternalCoveringNumber_le_card`, `openInternalCoveringNumber_anti_radius`,
  `exists_isOpenBallCover_card_eq`, `openInternalCoveringNumber_lt_top_of_isCompact`, `IsPacking`,
  `isPacking_def`, `isPacking_iff`, `isPacking_iff_pairwise_disjoint_half_ball`,
  `normPackingNumber`, `normPackingNumber_def`, `normPackingNumber_empty`,
  `card_le_normPackingNumber`, `normPackingNumber_le_iff`, `normPackingNumber_mono_set`,
  `normPackingNumber_anti_radius`, `exists_isPacking_card_eq`,
  `card_le_card_of_isPacking_of_isOpenBallCover`,
  `normPackingNumber_two_mul_le_openInternalCoveringNumber`,
  `normPackingNumber_le_openInternalCoveringNumber_half`, `normPackingNumber_lt_top_of_isCompact`.

## Formalization notes

None.
-/

public section

open Set
open scoped ENNReal

namespace Papers.arxiv_2403_11546

/-! ### 1. Positive-Part Calculus, Norm-Induced Cuts, and Feasible Set -/

section CoordinatePositivePart

/-- Coordinate evaluation of `z ⊔ 0` on `Fin m → ℝ` agrees with `max (z i) 0`. -/
theorem pi_sup_zero_apply {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    (z ⊔ 0) i = max (z i) 0 := by rfl

/-- Coordinate evaluation of `(z ⊔ 0).ofLp` on `PiLp p (fun _ : Fin m ↦ ℝ)` agrees with
`max (z.ofLp i) 0`. -/
theorem piLp_ofLp_sup_zero_apply {p : ℝ≥0∞} {m : ℕ}
    (z : PiLp p (fun _ : Fin m ↦ ℝ)) (i : Fin m) :
    (z ⊔ 0).ofLp i = max (z.ofLp i) 0 := by rfl

end CoordinatePositivePart

section NormedLatticePositivePart

variable {Y : Type*} [NormedAddCommGroup Y] [Lattice Y]

/-- The norm of `z ⊔ 0` vanishes if and only if `z ≤ 0`. -/
@[scoped grind =]
theorem norm_sup_zero_eq_zero_iff {z : Y} : ‖z ⊔ 0‖ = 0 ↔ z ≤ 0 :=
  norm_eq_zero.trans sup_eq_right

/-- The norm of `z ⊔ 0` is strictly positive if and only if `¬ z ≤ 0`. -/
@[scoped grind =]
theorem norm_sup_zero_pos_iff {z : Y} : 0 < ‖z ⊔ 0‖ ↔ ¬ z ≤ 0 :=
  norm_pos_iff.trans sup_eq_right.not

end NormedLatticePositivePart

section SolidNormPositivePart

variable {Y : Type*} [NormedAddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y]

/-- If `u ≤ 0` in a solid normed lattice-ordered group, then `‖v ⊔ 0‖ ≤ ‖u - v‖`. -/
theorem norm_sup_zero_le_norm_sub_of_le_zero {u v : Y} (hu : u ≤ 0) : ‖v ⊔ 0‖ ≤ ‖u - v‖ := by
  have h0 : u ⊔ 0 = 0 := sup_eq_right.mpr hu
  calc
    ‖v ⊔ 0‖ = ‖v ⊔ 0 - u ⊔ 0‖ := by rw [h0, sub_zero]
    _ ≤ ‖v - u‖ := norm_sup_sub_sup_le_norm v u 0
    _ = ‖u - v‖ := norm_sub_rev v u

/-- Symmetric form of `norm_sup_zero_le_norm_sub_of_le_zero`: if `u ≤ 0`, then `‖v ⊔ 0‖ ≤ ‖v - u‖`.
-/
theorem norm_sup_zero_le_norm_sub_of_le_zero' {u v : Y} (hu : u ≤ 0) : ‖v ⊔ 0‖ ≤ ‖v - u‖ := by
  rw [norm_sub_rev]
  exact norm_sup_zero_le_norm_sub_of_le_zero hu

/-- Continuity of the positive-part norm `z ↦ ‖z ⊔ 0‖` in a solid normed lattice-ordered group. -/
theorem continuous_norm_sup_zero : Continuous (fun z : Y ↦ ‖z ⊔ 0‖) :=
  (continuous_id.sup continuous_const).norm

end SolidNormPositivePart

section CutRadiusAndFeasibleSetDefs

variable {X Y : Type*} [NormedAddCommGroup Y] [Lattice Y]

/-- The radius `‖r y ⊔ 0‖ / L` of the norm-induced cut centered at `y`. -/
noncomputable def cutRadius (L : ℝ) (r : X → Y) (y : X) : ℝ := ‖r y ⊔ 0‖ / L

/-- Explicit equational unfolding of `cutRadius`. -/
theorem cutRadius_def (L : ℝ) (r : X → Y) (y : X) : cutRadius L r y = ‖r y ⊔ 0‖ / L := by rfl

/-- For `0 ≤ L`, the cut radius `cutRadius L r y` is nonnegative. -/
theorem cutRadius_nonneg {L : ℝ} (r : X → Y) (y : X) (hL : 0 ≤ L) : 0 ≤ cutRadius L r y := by
  rw [cutRadius_def]; exact div_nonneg (norm_nonneg _) hL

/-- Whenever `r y ≤ 0`, the cut radius `cutRadius L r y` vanishes. -/
theorem cutRadius_eq_zero_of_le_zero {L : ℝ} {r : X → Y} {y : X} (hy : r y ≤ 0) :
    cutRadius L r y = 0 := by
  rw [cutRadius_def, norm_sup_zero_eq_zero_iff.mpr hy, zero_div]

/-- For `0 < L`, `cutRadius L r y = 0` if and only if `r y ≤ 0`. -/
theorem cutRadius_eq_zero_iff {L : ℝ} {r : X → Y} {y : X} (hL : 0 < L) :
    cutRadius L r y = 0 ↔ r y ≤ 0 := by
  rw [cutRadius_def, div_eq_zero_iff, norm_sup_zero_eq_zero_iff]; exact or_iff_left hL.ne'

/-- For `0 < L`, `0 < cutRadius L r y` if and only if `¬ r y ≤ 0`. -/
theorem cutRadius_pos_iff {L : ℝ} {r : X → Y} {y : X} (hL : 0 < L) :
    0 < cutRadius L r y ↔ ¬ r y ≤ 0 := by
  rw [cutRadius_def, div_pos_iff_of_pos_right hL, norm_sup_zero_pos_iff]

/-- The feasible set `Q = {x ∈ Ω | r x ≤ 0}` of the constrained optimization problem `(P)`. -/
def feasibleSet (Ω : Set X) (r : X → Y) : Set X := {x ∈ Ω | r x ≤ 0}

/-- Explicit equational unfolding of `feasibleSet`. -/
theorem feasibleSet_def (Ω : Set X) (r : X → Y) : feasibleSet Ω r = {x ∈ Ω | r x ≤ 0} := by rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {Ω : Set X} {r : X → Y} {x : X} :
    x ∈ feasibleSet Ω r ↔ x ∈ Ω ∧ r x ≤ 0 := by rfl

/-- The feasible set `feasibleSet Ω r` is contained in `Ω`. -/
theorem feasibleSet_subset (Ω : Set X) (r : X → Y) : feasibleSet Ω r ⊆ Ω := by
  rw [feasibleSet_def]
  exact Set.sep_subset Ω _

/-- Preimage representation `feasibleSet Ω r = Ω ∩ r ⁻¹' Set.Iic 0`. -/
theorem feasibleSet_eq_inter_preimage (Ω : Set X) (r : X → Y) :
    feasibleSet Ω r = Ω ∩ r ⁻¹' Set.Iic 0 := by rfl

end CutRadiusAndFeasibleSetDefs

section NormInducedCutDefs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]

/-- The norm-induced cut inequality `‖r y ⊔ 0‖ / L ≤ ‖x - y‖` at center `y` evaluated at `x`. -/
def IsNormInducedCut (L : ℝ) (r : X → Y) (y x : X) : Prop := cutRadius L r y ≤ ‖x - y‖

/-- Explicit equational unfolding of `IsNormInducedCut`. -/
theorem isNormInducedCut_def (L : ℝ) (r : X → Y) (y x : X) :
    IsNormInducedCut L r y x = (cutRadius L r y ≤ ‖x - y‖) := by rfl

@[simp, grind =]
theorem isNormInducedCut_iff {L : ℝ} {r : X → Y} {y x : X} :
    IsNormInducedCut L r y x ↔ ‖r y ⊔ 0‖ / L ≤ ‖x - y‖ := by rfl

/-- Characterization of `IsNormInducedCut` in terms of `cutRadius`. -/
theorem isNormInducedCut_iff_cutRadius_le {L : ℝ} {r : X → Y} {y x : X} :
    IsNormInducedCut L r y x ↔ cutRadius L r y ≤ ‖x - y‖ := by rfl

/-- Geometric characterization of `IsNormInducedCut`: `x` satisfies the cut at `y` if and only if
`x` lies outside the open ball `Metric.ball y (cutRadius L r y)`. -/
theorem isNormInducedCut_iff_notMem_ball {L : ℝ} {r : X → Y} {y x : X} :
    IsNormInducedCut L r y x ↔ x ∉ Metric.ball y (cutRadius L r y) := by
  rw [Metric.mem_ball, dist_eq_norm, not_lt, isNormInducedCut_iff_cutRadius_le]

/-- If `r y ≤ 0`, every point `x : X` satisfies `IsNormInducedCut L r y x`. -/
theorem isNormInducedCut_of_le_zero {L : ℝ} {r : X → Y} {y x : X} (hy : r y ≤ 0) :
    IsNormInducedCut L r y x := by
  rw [isNormInducedCut_iff_cutRadius_le, cutRadius_eq_zero_of_le_zero hy]
  exact norm_nonneg (x - y)

/-- If `0 < L` and `¬ r y ≤ 0`, then `y` itself violates the norm-induced cut centered at `y`. -/
theorem not_isNormInducedCut_self {L : ℝ} {r : X → Y} {y : X}
    (hL : 0 < L) (hy : ¬ r y ≤ 0) : ¬ IsNormInducedCut L r y y := by
  rw [isNormInducedCut_iff_cutRadius_le, sub_self, norm_zero, not_le]
  exact (cutRadius_pos_iff hL).mpr hy

/-- The set of points satisfying a norm-induced cut centered at `y` is closed. -/
theorem isClosed_setOf_isNormInducedCut (L : ℝ) (r : X → Y) (y : X) :
    IsClosed {x : X | IsNormInducedCut L r y x} :=
  isClosed_le continuous_const (continuous_id.sub continuous_const).norm

end NormInducedCutDefs

section SolidCutAndFeasibleSet

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [HasSolidNorm Y]

/-- Continuity of `cutRadius L r` on `Ω` when `r` is continuous on `Ω`. -/
theorem continuousOn_cutRadius {Ω : Set X} {r : X → Y} (L : ℝ) (hr : ContinuousOn r Ω) :
    ContinuousOn (cutRadius L r) Ω :=
  (continuous_norm_sup_zero.comp_continuousOn hr).div_const L

/-- Any point `x` with `r x ≤ 0` satisfying `‖r x - r y‖ ≤ L * ‖x - y‖` for `0 < L` satisfies the
norm-induced cut centered at `y`. -/
theorem isNormInducedCut_of_lipschitz {L : ℝ} {r : X → Y} {x y : X}
    (hL : 0 < L) (hx : r x ≤ 0) (hlip : ‖r x - r y‖ ≤ L * ‖x - y‖) :
    IsNormInducedCut L r y x := by
  rw [isNormInducedCut_iff, div_le_iff₀ hL, mul_comm]
  exact (norm_sup_zero_le_norm_sub_of_le_zero hx).trans hlip

/-- If `Ω` is compact and `r` is continuous on `Ω`, then `feasibleSet Ω r` is compact. -/
theorem isCompact_feasibleSet {Ω : Set X} {r : X → Y}
    (hΩ : IsCompact Ω) (hr : ContinuousOn r Ω) : IsCompact (feasibleSet Ω r) :=
  hΩ.of_isClosed_subset (hr.preimage_isClosed_of_isClosed hΩ.isClosed isClosed_Iic)
    (feasibleSet_subset Ω r)

/-- If `Ω` is compact and `r` satisfies a Lipschitz bound `‖r x - r y‖ ≤ L * ‖x - y‖` on `Ω` with
`0 ≤ L`, then `feasibleSet Ω r` is compact. -/
theorem isCompact_feasibleSet_of_lipschitz {Ω : Set X} {r : X → Y} {L : ℝ}
    (hΩ : IsCompact Ω) (hL : 0 ≤ L) (hr : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖r x - r y‖ ≤ L * ‖x - y‖) :
    IsCompact (feasibleSet Ω r) := by
  have hlip : LipschitzOnWith (Real.toNNReal L) r Ω :=
    lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy ↦ by
      rw [Real.coe_toNNReal L hL]
      exact hr x hx y hy
  exact isCompact_feasibleSet hΩ hlip.continuousOn

/-- If `Ω` is compact, `r` and `f` are continuous on `Ω`, and `feasibleSet Ω r` is nonempty, then
`f` attains its global minimum on `feasibleSet Ω r`. -/
theorem exists_isMinOn_feasibleSet {Ω : Set X} {r : X → Y} {f : X → ℝ}
    (hΩ : IsCompact Ω) (hr : ContinuousOn r Ω) (hf : ContinuousOn f Ω)
    (hne : (feasibleSet Ω r).Nonempty) :
    ∃ x ∈ feasibleSet Ω r, IsMinOn f (feasibleSet Ω r) x :=
  (isCompact_feasibleSet hΩ hr).exists_isMinOn hne (hf.mono (feasibleSet_subset Ω r))

end SolidCutAndFeasibleSet

/-! ### 2. Relaxed Sets `Q_k` -/

section RelaxedSet

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]

/-- The `k`-th relaxed feasible set `Q_k = {z ∈ Ω | ∀ i < k, IsNormInducedCut L r (x i) z}`
obtained from `Ω` by adjoining norm-induced cuts at `x 0, ..., x (k - 1)`. -/
def relaxedSet (Ω : Set X) (L : ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ) : Set X :=
  {z ∈ Ω | ∀ i < k, IsNormInducedCut L r (x i) z}

/-- Explicit equational unfolding of `relaxedSet`. -/
theorem relaxedSet_def (Ω : Set X) (L : ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ) :
    relaxedSet Ω L r x k = {z ∈ Ω | ∀ i < k, IsNormInducedCut L r (x i) z} := by rfl

@[simp, grind =]
theorem mem_relaxedSet_iff {Ω : Set X} {L : ℝ} {r : X → Y} {x : ℕ → X} {k : ℕ} {z : X} :
    z ∈ relaxedSet Ω L r x k ↔ z ∈ Ω ∧ ∀ i < k, IsNormInducedCut L r (x i) z := by rfl

@[simp, grind =]
theorem relaxedSet_zero (Ω : Set X) (L : ℝ) (r : X → Y) (x : ℕ → X) :
    relaxedSet Ω L r x 0 = Ω := by ext; simp

/-- Recursive intersection formula `Q_{k+1} = Q_k ∩ {z ∈ Ω | IsNormInducedCut L r (x k) z}`. -/
theorem relaxedSet_succ (Ω : Set X) (L : ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ) :
    relaxedSet Ω L r x (k + 1) =
      relaxedSet Ω L r x k ∩ {z ∈ Ω | IsNormInducedCut L r (x k) z} := by
  ext z
  simp only [mem_relaxedSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨hzΩ, hcuts⟩
    exact ⟨⟨hzΩ, fun i hi ↦ hcuts i (Or.inl hi)⟩, hzΩ, hcuts k (Or.inr rfl)⟩
  · rintro ⟨⟨hzΩ, hcuts⟩, -, hcutk⟩
    refine ⟨hzΩ, fun i hi ↦ ?_⟩
    rcases hi with hi | rfl
    · exact hcuts i hi
    · exact hcutk

/-- Separation form `Q_{k+1} = {z ∈ Q_k | IsNormInducedCut L r (x k) z}` of consecutive relaxed
sets. -/
theorem relaxedSet_succ_eq_sep (Ω : Set X) (L : ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ) :
    relaxedSet Ω L r x (k + 1) =
      {z ∈ relaxedSet Ω L r x k | IsNormInducedCut L r (x k) z} := by
  rw [relaxedSet_succ]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_relaxedSet_iff]
  tauto

/-- Every relaxed set `relaxedSet Ω L r x k` is a subset of `Ω`. -/
theorem relaxedSet_subset (Ω : Set X) (L : ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ) :
    relaxedSet Ω L r x k ⊆ Ω := by rw [relaxedSet_def]; exact Set.sep_subset Ω _

/-- The sequence `k ↦ relaxedSet Ω L r x k` is antitone (`Q_{k'} ⊆ Q_k` for `k ≤ k'`). -/
theorem antitone_relaxedSet (Ω : Set X) (L : ℝ) (r : X → Y) (x : ℕ → X) :
    Antitone (relaxedSet Ω L r x) :=
  fun _ _ hmn _ hz ↦ ⟨hz.1, fun i hi ↦ hz.2 i (hi.trans_le hmn)⟩

/-- `relaxedSet Ω L r x k` depends only on the prefix `x 0, ..., x (k - 1)`. -/
theorem relaxedSet_congr {Ω : Set X} {L : ℝ} {r : X → Y} {x x' : ℕ → X} {k : ℕ}
    (h : ∀ i < k, x i = x' i) : relaxedSet Ω L r x k = relaxedSet Ω L r x' k := by
  ext z
  simp only [mem_relaxedSet_iff]
  exact and_congr_right' (forall₂_congr fun i hi ↦ by rw [h i hi])

/-- If `Ω` is compact, then every relaxed set `relaxedSet Ω L r x k` is compact. -/
theorem isCompact_relaxedSet {Ω : Set X} (L : ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ)
    (hΩ : IsCompact Ω) : IsCompact (relaxedSet Ω L r x k) := by
  induction k with
  | zero => simpa using hΩ
  | succ k ih =>
    rw [relaxedSet_succ_eq_sep]
    exact ih.inter_right (isClosed_setOf_isNormInducedCut L r (x k))

end RelaxedSet

/-! ### 3. Method NIC and Global-Minimization Oracle -/

section MethodNIC

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]

/-- The sequence of subproblem solutions `x^k = solve Q_k` generated by Method NIC via strong
recursion on the iteration index `k`. -/
def nicSeq (Ω : Set X) (L : ℝ) (r : X → Y) (solve : Set X → X) (k : ℕ) : X :=
  solve (relaxedSet Ω L r (fun i ↦ if i < k then nicSeq Ω L r solve i else solve Ω) k)
termination_by k

@[simp, grind =]
theorem nicSeq_apply (Ω : Set X) (L : ℝ) (r : X → Y) (solve : Set X → X) (k : ℕ) :
    nicSeq Ω L r solve k = solve (relaxedSet Ω L r (nicSeq Ω L r solve) k) := by
  conv_lhs => rw [nicSeq]
  congr 1
  exact relaxedSet_congr fun i hi ↦ by simp [hi]

/-- Initial iterate `x^0 = solve Ω` of `nicSeq`. -/
theorem nicSeq_zero (Ω : Set X) (L : ℝ) (r : X → Y) (solve : Set X → X) :
    nicSeq Ω L r solve 0 = solve Ω := by simp

/-- Possible execution outcomes of Method NIC: finite infeasibility certificate at step `k`,
finite feasible solution `xStar` returned at step `k`, or an infinite sequence of iterates `x`. -/
inductive NICOutcome (X : Type*)
  /-- Subproblem `(P_k)` has empty feasible set `Q_k = ∅` at iteration `k`. -/
  | infeasible (k : ℕ)
  /-- Subproblem solution `xStar = x^k` satisfies `r x^k ≤ 0` at iteration `k`. -/
  | returned (k : ℕ) (xStar : X)
  /-- Every iteration `k` has `Q_k` nonempty and `¬ r x^k ≤ 0`, yielding the infinite sequence `x`.
  -/
  | infinite (x : ℕ → X)

/-- Full execution of Method NIC driven by a subproblem oracle `solve : Set X → X`. -/
noncomputable def nicRun (Ω : Set X) (L : ℝ) (r : X → Y) (solve : Set X → X) : NICOutcome X := by
  classical
  let x := nicSeq Ω L r solve
  exact if h : ∃ k, relaxedSet Ω L r x k = ∅ ∨ r (x k) ≤ 0 then
    let k₀ := Nat.find h
    if relaxedSet Ω L r x k₀ = ∅ then .infeasible k₀ else .returned k₀ (x k₀)
  else
    .infinite x

private lemma nat_find_stop_eq {Ω : Set X} {L : ℝ} {r : X → Y} {solve : Set X → X} {k : ℕ}
    [DecidablePred fun n ↦
      relaxedSet Ω L r (nicSeq Ω L r solve) n = ∅ ∨ r (nicSeq Ω L r solve n) ≤ 0]
    (h : ∃ n, relaxedSet Ω L r (nicSeq Ω L r solve) n = ∅ ∨ r (nicSeq Ω L r solve n) ≤ 0)
    (hk : relaxedSet Ω L r (nicSeq Ω L r solve) k = ∅ ∨ r (nicSeq Ω L r solve k) ≤ 0)
    (hmin : ∀ i < k, (relaxedSet Ω L r (nicSeq Ω L r solve) i).Nonempty ∧
      ¬ r (nicSeq Ω L r solve i) ≤ 0) : Nat.find h = k := by
  refine le_antisymm (Nat.find_min' h hk) (le_of_not_gt fun hlt ↦ ?_)
  rcases hmin (Nat.find h) hlt with ⟨hne, hnr⟩
  rcases Nat.find_spec h with hemp | hrle
  · exact hne.ne_empty hemp
  · exact hnr hrle

private lemma prior_nonempty_and_not_le {Ω : Set X} {L : ℝ} {r : X → Y} {solve : Set X → X}
    [DecidablePred fun n ↦
      relaxedSet Ω L r (nicSeq Ω L r solve) n = ∅ ∨ r (nicSeq Ω L r solve n) ≤ 0]
    (h : ∃ n, relaxedSet Ω L r (nicSeq Ω L r solve) n = ∅ ∨ r (nicSeq Ω L r solve n) ≤ 0)
    {i : ℕ} (hi : i < Nat.find h) :
    (relaxedSet Ω L r (nicSeq Ω L r solve) i).Nonempty ∧ ¬ r (nicSeq Ω L r solve i) ≤ 0 := by
  have hni := not_or.mp (Nat.find_min h hi)
  exact ⟨Set.nonempty_iff_ne_empty.mpr hni.1, hni.2⟩

/-- Method NIC terminates with `.infeasible k` if and only if `Q_k = ∅` and all prior steps `i < k`
had `Q_i` nonempty and `¬ r x^i ≤ 0`. -/
theorem nicRun_eq_infeasible_iff {Ω : Set X} {L : ℝ} {r : X → Y} {solve : Set X → X} {k : ℕ} :
    nicRun Ω L r solve = .infeasible k ↔
      relaxedSet Ω L r (nicSeq Ω L r solve) k = ∅ ∧
        ∀ i < k, (relaxedSet Ω L r (nicSeq Ω L r solve) i).Nonempty ∧
          ¬ r (nicSeq Ω L r solve i) ≤ 0 := by
  classical
  unfold nicRun
  dsimp only
  constructor
  · intro hrun
    split_ifs at hrun with h hemp
    injection hrun with hk
    subst hk
    exact ⟨hemp, fun _ hi ↦ prior_nonempty_and_not_le h hi⟩
  · rintro ⟨hemp, hmin⟩
    have h : ∃ n, relaxedSet Ω L r (nicSeq Ω L r solve) n = ∅ ∨
        r (nicSeq Ω L r solve n) ≤ 0 := ⟨k, Or.inl hemp⟩
    split_ifs with hemp'
    · rw [nat_find_stop_eq h (Or.inl hemp) hmin]
    · exact False.elim (hemp' ((nat_find_stop_eq h (Or.inl hemp) hmin).symm ▸ hemp))

/-- Method NIC terminates with `.returned k xStar` if and only if `Q_k` is nonempty, `r x^k ≤ 0`,
`xStar = x^k`, and all prior steps `i < k` had `Q_i` nonempty and `¬ r x^i ≤ 0`. -/
theorem nicRun_eq_returned_iff {Ω : Set X} {L : ℝ} {r : X → Y} {solve : Set X → X}
    {k : ℕ} {xStar : X} :
    nicRun Ω L r solve = .returned k xStar ↔
      (relaxedSet Ω L r (nicSeq Ω L r solve) k).Nonempty ∧
        r (nicSeq Ω L r solve k) ≤ 0 ∧
        xStar = nicSeq Ω L r solve k ∧
        ∀ i < k, (relaxedSet Ω L r (nicSeq Ω L r solve) i).Nonempty ∧
          ¬ r (nicSeq Ω L r solve i) ≤ 0 := by
  classical
  unfold nicRun
  dsimp only
  constructor
  · intro hrun
    split_ifs at hrun with h hemp
    injection hrun with hk hx
    subst hk
    exact ⟨Set.nonempty_iff_ne_empty.mpr hemp, (Nat.find_spec h).resolve_left hemp, hx.symm,
      fun _ hi ↦ prior_nonempty_and_not_le h hi⟩
  · rintro ⟨hne, hrk, rfl, hmin⟩
    have h : ∃ n, relaxedSet Ω L r (nicSeq Ω L r solve) n = ∅ ∨
        r (nicSeq Ω L r solve n) ≤ 0 := ⟨k, Or.inr hrk⟩
    split_ifs with hemp'
    · exact False.elim (hne.ne_empty ((nat_find_stop_eq h (Or.inr hrk) hmin) ▸ hemp'))
    · rw [nat_find_stop_eq h (Or.inr hrk) hmin]

/-- Method NIC produces `.infinite x` if and only if `x = nicSeq Ω L r solve` and every step `k`
has `Q_k` nonempty and `¬ r x^k ≤ 0`. -/
theorem nicRun_eq_infinite_iff {Ω : Set X} {L : ℝ} {r : X → Y} {solve : Set X → X} {x : ℕ → X} :
    nicRun Ω L r solve = .infinite x ↔
      x = nicSeq Ω L r solve ∧
        ∀ k, (relaxedSet Ω L r (nicSeq Ω L r solve) k).Nonempty ∧
          ¬ r (nicSeq Ω L r solve k) ≤ 0 := by
  classical
  unfold nicRun
  dsimp only
  constructor
  · intro hrun
    split_ifs at hrun with h hemp
    injection hrun with hx
    refine ⟨hx.symm, fun k ↦ ?_⟩
    have hnk := not_or.mp (fun hk ↦ h ⟨k, hk⟩)
    exact ⟨Set.nonempty_iff_ne_empty.mpr hnk.1, hnk.2⟩
  · rintro ⟨rfl, hall⟩
    have hnot : ¬ ∃ n, relaxedSet Ω L r (nicSeq Ω L r solve) n = ∅ ∨
        r (nicSeq Ω L r solve n) ≤ 0 := by
      rintro ⟨n, hemp | hrle⟩
      · exact (hall n).1.ne_empty hemp
      · exact (hall n).2 hrle
    split_ifs; rfl

end MethodNIC

section GlobalMinOracle

/-- Oracle selecting a global minimizer `x ∈ S` of `f` on `S` when one exists, and an arbitrary
point of `X` otherwise. -/
noncomputable def globalMinOracle {X : Type*} [Nonempty X] (f : X → ℝ) (S : Set X) : X := by
  classical
  exact if h : ∃ x ∈ S, IsMinOn f S x then h.choose else Classical.arbitrary X

/-- Whenever `f` attains a global minimum on `S`, `globalMinOracle f S` lies in `S` and minimizes
`f` on `S`. -/
theorem globalMinOracle_mem_and_isMinOn_of_exists {X : Type*} [Nonempty X] {f : X → ℝ} {S : Set X}
    (h : ∃ x ∈ S, IsMinOn f S x) :
    globalMinOracle f S ∈ S ∧ IsMinOn f S (globalMinOracle f S) := by
  classical
  have hdef : globalMinOracle f S = h.choose := by simp [globalMinOracle, h]
  exact hdef ▸ h.choose_spec

/-- On any nonempty compact set `S` on which `f` is continuous, `globalMinOracle f S` belongs to
`S` and is a global minimizer of `f` on `S`. -/
theorem globalMinOracle_mem_and_isMinOn {X : Type*} [TopologicalSpace X] [Nonempty X]
    {f : X → ℝ} {S : Set X} (hS : IsCompact S) (hne : S.Nonempty) (hf : ContinuousOn f S) :
    globalMinOracle f S ∈ S ∧ IsMinOn f S (globalMinOracle f S) :=
  globalMinOracle_mem_and_isMinOn_of_exists (hS.exists_isMinOn hne hf)

/-- Membership projection of `globalMinOracle_mem_and_isMinOn`. -/
theorem globalMinOracle_mem {X : Type*} [TopologicalSpace X] [Nonempty X]
    {f : X → ℝ} {S : Set X} (hS : IsCompact S) (hne : S.Nonempty) (hf : ContinuousOn f S) :
    globalMinOracle f S ∈ S :=
  (globalMinOracle_mem_and_isMinOn hS hne hf).1

/-- Global-minimality projection of `globalMinOracle_mem_and_isMinOn`. -/
theorem isMinOn_globalMinOracle {X : Type*} [TopologicalSpace X] [Nonempty X]
    {f : X → ℝ} {S : Set X} (hS : IsCompact S) (hne : S.Nonempty) (hf : ContinuousOn f S) :
    IsMinOn f S (globalMinOracle f S) :=
  (globalMinOracle_mem_and_isMinOn hS hne hf).2

end GlobalMinOracle

/-! ### 4. Continuously Differentiable Global Lipschitz Bounds -/

section ContDiffLipschitz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma mem_convex_of_mem_Icc {Γ : Set E} (hΓ : Convex ℝ Γ) {x y : E}
    (hx : x ∈ Γ) (hy : y ∈ Γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    y + t • (x - y) ∈ Γ := by
  have hlin : (1 - t) • y + t • x = y + t • (x - y) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  exact hlin ▸ hΓ hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- The image of `t ↦ ‖fderiv ℝ g (y + t • (x - y))‖` over `t ∈ [0, 1]` is nonempty. -/
theorem nonempty_image_norm_fderiv_segment (g : E → F) (x y : E) :
    ((fun t : ℝ ↦ ‖fderiv ℝ g (y + t • (x - y))‖) '' Set.Icc 0 1).Nonempty :=
  (Set.nonempty_Icc.mpr zero_le_one).image _

/-- If `g` is `C^1` on an open convex set `Γ` containing `x` and `y`, then the set of operator
norms `‖fderiv ℝ g (y + t • (x - y))‖` for `t ∈ [0, 1]` is bounded above. -/
theorem bddAbove_image_norm_fderiv_segment {Γ : Set E} {g : E → F} {x y : E}
    (hΓ_open : IsOpen Γ) (hΓ_conv : Convex ℝ Γ) (hg : ContDiffOn ℝ 1 g Γ)
    (hx : x ∈ Γ) (hy : y ∈ Γ) :
    BddAbove ((fun t : ℝ ↦ ‖fderiv ℝ g (y + t • (x - y))‖) '' Set.Icc 0 1) := by
  let φ : ℝ → E := fun t ↦ y + t • (x - y)
  have hφ_cont : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
  have hφ_maps : MapsTo φ (Set.Icc 0 1) Γ := fun _ ht ↦ mem_convex_of_mem_Icc hΓ_conv hx hy ht
  have hfd_cont : ContinuousOn (fderiv ℝ g) Γ := hg.continuousOn_fderiv_of_isOpen hΓ_open le_rfl
  have hcomp : ContinuousOn (fun t : ℝ ↦ ‖fderiv ℝ g (φ t)‖) (Set.Icc 0 1) :=
    (hfd_cont.comp hφ_cont.continuousOn hφ_maps).norm
  exact (isCompact_Icc.image_of_continuousOn hcomp).isBounded.bddAbove

/-- Vector-valued mean-value inequality along a segment in an open convex `C^1` domain `Γ`:
`‖g x - g y‖ ≤ (sup_{t ∈ [0, 1]} ‖fderiv ℝ g (y + t • (x - y))‖) * ‖x - y‖`. -/
theorem norm_sub_le_sSup_norm_fderiv_segment_mul {Γ : Set E} {g : E → F} {x y : E}
    (hΓ_open : IsOpen Γ) (hΓ_conv : Convex ℝ Γ) (hg : ContDiffOn ℝ 1 g Γ)
    (hx : x ∈ Γ) (hy : y ∈ Γ) :
    ‖g x - g y‖ ≤
      sSup ((fun t : ℝ ↦ ‖fderiv ℝ g (y + t • (x - y))‖) '' Set.Icc 0 1) * ‖x - y‖ := by
  let S : Set ℝ := (fun t : ℝ ↦ ‖fderiv ℝ g (y + t • (x - y))‖) '' Set.Icc 0 1
  have hbdd : BddAbove S := bddAbove_image_norm_fderiv_segment hΓ_open hΓ_conv hg hx hy
  have hseg_sub : segment ℝ y x ⊆ Γ := hΓ_conv.segment_subset hy hx
  have hdiff : ∀ z ∈ segment ℝ y x, DifferentiableAt ℝ g z := fun z hz ↦
    hg.differentiableOn_one.differentiableAt (hΓ_open.mem_nhds (hseg_sub hz))
  have hbound : ∀ z ∈ segment ℝ y x, ‖fderiv ℝ g z‖ ≤ sSup S := by
    intro z hz
    rw [segment_eq_image_lineMap] at hz
    rcases hz with ⟨t, ht, rfl⟩
    rw [AffineMap.lineMap_apply_module', add_comm]
    exact le_csSup hbdd (Set.mem_image_of_mem _ ht)
  exact (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)

/-- Specialization of `norm_sub_le_sSup_norm_fderiv_segment_mul` to maps from
`PiLp p (fun _ : Fin n ↦ ℝ)` to `PiLp q (fun _ : Fin m ↦ ℝ)` for `1 ≤ p, q` under the induced
`(p, q)` operator norm. -/
theorem norm_sub_le_sSup_norm_fderiv_segment_mul_piLp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {n m : ℕ} {Γ : Set (PiLp p (fun _ : Fin n ↦ ℝ))}
    {g : PiLp p (fun _ : Fin n ↦ ℝ) → PiLp q (fun _ : Fin m ↦ ℝ)}
    {x y : PiLp p (fun _ : Fin n ↦ ℝ)}
    (hΓ_open : IsOpen Γ) (hΓ_conv : Convex ℝ Γ) (hg : ContDiffOn ℝ 1 g Γ)
    (hx : x ∈ Γ) (hy : y ∈ Γ) :
    ‖g x - g y‖ ≤
      sSup ((fun t : ℝ ↦ ‖fderiv ℝ g (y + t • (x - y))‖) '' Set.Icc 0 1) * ‖x - y‖ :=
  norm_sub_le_sSup_norm_fderiv_segment_mul hΓ_open hΓ_conv hg hx hy

/-- If `Ω` is nonempty, then `(fun z ↦ ‖fderiv ℝ g z‖) '' convexHull ℝ Ω` is nonempty. -/
theorem nonempty_image_norm_fderiv_convexHull {Ω : Set E} (g : E → F) (hΩ_ne : Ω.Nonempty) :
    ((fun z : E ↦ ‖fderiv ℝ g z‖) '' convexHull ℝ Ω).Nonempty :=
  hΩ_ne.convexHull.image _

/-- In finite dimension, if `Ω` is compact and contained in an open convex set `Γ` on which `g` is
`C^1`, then `(fun z ↦ ‖fderiv ℝ g z‖) '' convexHull ℝ Ω` is bounded above. -/
theorem bddAbove_image_norm_fderiv_convexHull [FiniteDimensional ℝ E] {Ω Γ : Set E} {g : E → F}
    (hΩ_compact : IsCompact Ω) (hΩΓ : Ω ⊆ Γ) (hΓ_open : IsOpen Γ) (hΓ_conv : Convex ℝ Γ)
    (hg : ContDiffOn ℝ 1 g Γ) :
    BddAbove ((fun z : E ↦ ‖fderiv ℝ g z‖) '' convexHull ℝ Ω) := by
  have hsub : convexHull ℝ Ω ⊆ Γ := convexHull_min hΩΓ hΓ_conv
  have hcont : ContinuousOn (fun z : E ↦ ‖fderiv ℝ g z‖) (convexHull ℝ Ω) :=
    ((hg.continuousOn_fderiv_of_isOpen hΓ_open le_rfl).mono hsub).norm
  exact (hΩ_compact.convexHull.image_of_continuousOn hcont).isBounded.bddAbove

/-- Global Lipschitz bound over a compact domain `Ω` in a finite-dimensional real normed space:
for any `x, y ∈ Ω`, `‖g x - g y‖ ≤ (sup_{z ∈ convexHull ℝ Ω} ‖fderiv ℝ g z‖) * ‖x - y‖`. -/
theorem norm_sub_le_sSup_norm_fderiv_convexHull_mul [FiniteDimensional ℝ E]
    {Ω Γ : Set E} {g : E → F} {x y : E}
    (hΩ_compact : IsCompact Ω) (hΩΓ : Ω ⊆ Γ) (hΓ_open : IsOpen Γ) (hΓ_conv : Convex ℝ Γ)
    (hg : ContDiffOn ℝ 1 g Γ) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖g x - g y‖ ≤ sSup ((fun z : E ↦ ‖fderiv ℝ g z‖) '' convexHull ℝ Ω) * ‖x - y‖ := by
  have hbdd_hull : BddAbove ((fun z : E ↦ ‖fderiv ℝ g z‖) '' convexHull ℝ Ω) :=
    bddAbove_image_norm_fderiv_convexHull hΩ_compact hΩΓ hΓ_open hΓ_conv hg
  have hsub_img :
      (fun t : ℝ ↦ ‖fderiv ℝ g (y + t • (x - y))‖) '' Set.Icc 0 1 ⊆
        (fun z : E ↦ ‖fderiv ℝ g z‖) '' convexHull ℝ Ω := by
    rintro _ ⟨t, ht, rfl⟩
    exact Set.mem_image_of_mem _
      (mem_convex_of_mem_Icc (convex_convexHull ℝ Ω)
        (subset_convexHull ℝ Ω hx) (subset_convexHull ℝ Ω hy) ht)
  have hsSup_le :
      sSup ((fun t : ℝ ↦ ‖fderiv ℝ g (y + t • (x - y))‖) '' Set.Icc 0 1) ≤
        sSup ((fun z : E ↦ ‖fderiv ℝ g z‖) '' convexHull ℝ Ω) :=
    csSup_le_csSup hbdd_hull (nonempty_image_norm_fderiv_segment g x y) hsub_img
  exact (norm_sub_le_sSup_norm_fderiv_segment_mul hΓ_open hΓ_conv hg (hΩΓ hx) (hΩΓ hy)).trans
    (mul_le_mul_of_nonneg_right hsSup_le (norm_nonneg (x - y)))

/-- Complete finiteness and global Lipschitz package for `C^1` maps over `convexHull ℝ Ω`. -/
theorem lipschitz_convexHull_of_contDiffOn [FiniteDimensional ℝ E] {Ω Γ : Set E} {g : E → F}
    (hΩ_compact : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hΩΓ : Ω ⊆ Γ)
    (hΓ_open : IsOpen Γ) (hΓ_conv : Convex ℝ Γ) (hg : ContDiffOn ℝ 1 g Γ) :
    IsCompact (convexHull ℝ Ω) ∧ convexHull ℝ Ω ⊆ Γ ∧
      ((fun z : E ↦ ‖fderiv ℝ g z‖) '' convexHull ℝ Ω).Nonempty ∧
      BddAbove ((fun z : E ↦ ‖fderiv ℝ g z‖) '' convexHull ℝ Ω) ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖g x - g y‖ ≤ sSup ((fun z : E ↦ ‖fderiv ℝ g z‖) '' convexHull ℝ Ω) * ‖x - y‖ :=
  ⟨hΩ_compact.convexHull, convexHull_min hΩΓ hΓ_conv,
    nonempty_image_norm_fderiv_convexHull g hΩ_ne,
    bddAbove_image_norm_fderiv_convexHull hΩ_compact hΩΓ hΓ_open hΓ_conv hg, fun _ hx _ hy ↦
      norm_sub_le_sSup_norm_fderiv_convexHull_mul hΩ_compact hΩΓ hΓ_open hΓ_conv hg hx hy⟩

end ContDiffLipschitz

/-! ### 5. Balls, `ε`-Coverings, and `ε`-Packings -/

section BallsCoveringPacking

variable {X : Type*} [NormedAddCommGroup X]

/-- Membership in `Metric.ball xBar ε` is equivalent to `‖x - xBar‖ < ε`. -/
theorem mem_ball_iff_norm_sub_lt {x xBar : X} {ε : ℝ} :
    x ∈ Metric.ball xBar ε ↔ ‖x - xBar‖ < ε :=
  mem_ball_iff_norm

/-- Norm-set representation `Metric.ball xBar ε = {x : X | ‖x - xBar‖ < ε}` of an open `ε`-ball. -/
theorem ball_eq_setOf_norm_sub_lt (xBar : X) (ε : ℝ) :
    Metric.ball xBar ε = {x : X | ‖x - xBar‖ < ε} := by ext; exact mem_ball_iff_norm

/-- Norm-set representation `Metric.ball 0 ε = {x : X | ‖x‖ < ε}` of an open `ε`-ball around `0`. -/
protected theorem ball_zero_eq (ε : ℝ) : Metric.ball (0 : X) ε = {x : X | ‖x‖ < ε} := by
  ext; exact mem_ball_zero_iff

/-- A finite set `P` is an internal open-ball `ε`-covering of `A` if `↑P ⊆ A` and
`A ⊆ ⋃ x ∈ P, Metric.ball x ε`. -/
def IsOpenBallCover (A : Set X) (ε : ℝ) (P : Finset X) : Prop :=
  (P : Set X) ⊆ A ∧ A ⊆ ⋃ x ∈ P, Metric.ball x ε

/-- Explicit equational unfolding of `IsOpenBallCover`. -/
theorem isOpenBallCover_def (A : Set X) (ε : ℝ) (P : Finset X) :
    IsOpenBallCover A ε P = ((P : Set X) ⊆ A ∧ A ⊆ ⋃ x ∈ P, Metric.ball x ε) := by rfl

@[simp, grind =]
theorem isOpenBallCover_iff {A : Set X} {ε : ℝ} {P : Finset X} :
    IsOpenBallCover A ε P ↔ (P : Set X) ⊆ A ∧ A ⊆ ⋃ x ∈ P, Metric.ball x ε := by rfl

/-- Internal open-ball covering number `N(A, ‖·‖, ε)` in `ℕ∞` (`⊤` when no finite cover exists). -/
noncomputable def openInternalCoveringNumber (A : Set X) (ε : ℝ) : ℕ∞ :=
  ⨅ (P : Finset X) (_ : IsOpenBallCover A ε P), (P.card : ℕ∞)

/-- Explicit equational unfolding of `openInternalCoveringNumber`. -/
theorem openInternalCoveringNumber_def (A : Set X) (ε : ℝ) :
    openInternalCoveringNumber A ε =
      ⨅ (P : Finset X) (_ : IsOpenBallCover A ε P), (P.card : ℕ∞) := by rfl

@[simp, grind =]
theorem openInternalCoveringNumber_empty (ε : ℝ) :
    openInternalCoveringNumber (∅ : Set X) ε = 0 := by
  rw [openInternalCoveringNumber_def]
  exact nonpos_iff_eq_zero.mp (iInf₂_le (∅ : Finset X) (by simp))

/-- Every internal open-ball `ε`-cover `P` bounds `openInternalCoveringNumber A ε` by `P.card`. -/
theorem openInternalCoveringNumber_le_card {A : Set X} {ε : ℝ} {P : Finset X}
    (hP : IsOpenBallCover A ε P) : openInternalCoveringNumber A ε ≤ P.card := by
  rw [openInternalCoveringNumber_def]; exact iInf₂_le P hP

/-- Radius antitonicity of `openInternalCoveringNumber`. -/
theorem openInternalCoveringNumber_anti_radius {A : Set X} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    openInternalCoveringNumber A ε₂ ≤ openInternalCoveringNumber A ε₁ := by
  rw [openInternalCoveringNumber_def]
  exact le_iInf₂ fun _ hP ↦ openInternalCoveringNumber_le_card
    ⟨hP.1, hP.2.trans (Set.iUnion₂_mono fun _ _ ↦ Metric.ball_subset_ball hε)⟩

/-- If `openInternalCoveringNumber A ε < ⊤`, an `ε`-cover `P` attains the covering number. -/
theorem exists_isOpenBallCover_card_eq {A : Set X} {ε : ℝ}
    (h : openInternalCoveringNumber A ε < ⊤) :
    ∃ P : Finset X, IsOpenBallCover A ε P ∧ (P.card : ℕ∞) = openInternalCoveringNumber A ε := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h.ne
  have hlt : openInternalCoveringNumber A ε < (n : ℕ∞) + 1 := by
    rw [← hn]; exact (ENat.lt_add_one_iff (ENat.natCast_ne_top n)).mpr le_rfl
  rw [openInternalCoveringNumber_def] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨P, hP, hcard⟩ := hlt
  have hle : (P.card : ℕ∞) ≤ openInternalCoveringNumber A ε := by
    rw [← hn]; exact Order.le_of_lt_add_one hcard
  exact ⟨P, hP, le_antisymm hle (openInternalCoveringNumber_le_card hP)⟩

/-- For compact `A` and `0 < ε`, `openInternalCoveringNumber A ε < ⊤`. -/
theorem openInternalCoveringNumber_lt_top_of_isCompact {A : Set X} {ε : ℝ}
    (hA : IsCompact A) (hε : 0 < ε) : openInternalCoveringNumber A ε < ⊤ := by
  classical
  obtain ⟨t, htA, ht_fin, hcov⟩ := hA.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hε⟩)
  let P : Finset X := ht_fin.toFinset
  have hP : IsOpenBallCover A ε P := ⟨by simpa [P] using htA, by simpa [P] using hcov⟩
  exact (openInternalCoveringNumber_le_card hP).trans_lt (ENat.natCast_lt_top P.card)

/-- A finite set `P` is an `ε`-packing of `A` if `↑P ⊆ A` and `Metric.IsSeparatedBy ε ↑P`. -/
def IsPacking (A : Set X) (ε : ℝ) (P : Finset X) : Prop :=
  (P : Set X) ⊆ A ∧ Metric.IsSeparatedBy ε (P : Set X)

/-- Explicit equational unfolding of `IsPacking`. -/
theorem isPacking_def (A : Set X) (ε : ℝ) (P : Finset X) :
    IsPacking A ε P = ((P : Set X) ⊆ A ∧ Metric.IsSeparatedBy ε (P : Set X)) := by rfl

@[simp, grind =]
theorem isPacking_iff {A : Set X} {ε : ℝ} {P : Finset X} :
    IsPacking A ε P ↔ (P : Set X) ⊆ A ∧ Metric.IsSeparatedBy ε (P : Set X) := by rfl

/-- Packing number `M(A, ‖·‖, ε)` of `A` at threshold `ε`, valued in `ℕ∞`. -/
noncomputable def normPackingNumber (A : Set X) (ε : ℝ) : ℕ∞ :=
  ⨆ (P : Finset X) (_ : IsPacking A ε P), (P.card : ℕ∞)

/-- Explicit equational unfolding of `normPackingNumber`. -/
theorem normPackingNumber_def (A : Set X) (ε : ℝ) :
    normPackingNumber A ε = ⨆ (P : Finset X) (_ : IsPacking A ε P), (P.card : ℕ∞) := by rfl

@[simp, grind =]
theorem normPackingNumber_empty (ε : ℝ) : normPackingNumber (∅ : Set X) ε = 0 := by
  rw [normPackingNumber_def]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun P hP ↦ ?_)
  simp [Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hP.1)]

/-- Every `ε`-packing `P` of `A` has cardinality at most `normPackingNumber A ε`. -/
theorem card_le_normPackingNumber {A : Set X} {ε : ℝ} {P : Finset X} (hP : IsPacking A ε P) :
    (P.card : ℕ∞) ≤ normPackingNumber A ε := by
  rw [normPackingNumber_def]
  exact le_iSup₂ (f := fun (Q : Finset X) (_ : IsPacking A ε Q) ↦ (Q.card : ℕ∞)) P hP

/-- Universal upper-bound characterization of `normPackingNumber`. -/
theorem normPackingNumber_le_iff {A : Set X} {ε : ℝ} {b : ℕ∞} :
    normPackingNumber A ε ≤ b ↔ ∀ P : Finset X, IsPacking A ε P → (P.card : ℕ∞) ≤ b := by
  rw [normPackingNumber_def]; exact iSup₂_le_iff

/-- Set monotonicity of `normPackingNumber`. -/
theorem normPackingNumber_mono_set {A B : Set X} {ε : ℝ} (hAB : A ⊆ B) :
    normPackingNumber A ε ≤ normPackingNumber B ε :=
  normPackingNumber_le_iff.mpr fun _ hP ↦ card_le_normPackingNumber ⟨hP.1.trans hAB, hP.2⟩

/-- Radius antitonicity of `normPackingNumber`. -/
theorem normPackingNumber_anti_radius {A : Set X} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    normPackingNumber A ε₂ ≤ normPackingNumber A ε₁ :=
  normPackingNumber_le_iff.mpr fun _ hP ↦ card_le_normPackingNumber ⟨hP.1, hP.2.anti hε⟩

/-- If `normPackingNumber A ε < ⊤`, an `ε`-packing `P` of `A` attains `normPackingNumber A ε`. -/
theorem exists_isPacking_card_eq {A : Set X} {ε : ℝ} (h : normPackingNumber A ε < ⊤) :
    ∃ P : Finset X, IsPacking A ε P ∧ (P.card : ℕ∞) = normPackingNumber A ε := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h.ne
  rcases n with _ | m
  · refine ⟨∅, ?_, by simp [← hn]⟩
    rw [isPacking_iff]; exact ⟨by simp, by simp⟩
  · have hlt : (m : ℕ∞) < normPackingNumber A ε := by
      rw [← hn]; exact (ENat.lt_add_one_iff (ENat.natCast_ne_top m)).mpr le_rfl
    rw [normPackingNumber_def] at hlt
    simp only [lt_iSup_iff] at hlt
    obtain ⟨P, hP, hcard⟩ := hlt
    have hge : normPackingNumber A ε ≤ (P.card : ℕ∞) := by
      rw [← hn]; exact Order.add_one_le_of_lt hcard
    exact ⟨P, hP, le_antisymm (card_le_normPackingNumber hP) hge⟩

/-- Pigeonhole bound `P.card ≤ C.card` for a `δ`-packing `P` and `ε`-cover `C` when `2 * ε ≤ δ`. -/
theorem card_le_card_of_isPacking_of_isOpenBallCover {A : Set X} {P C : Finset X} {δ ε : ℝ}
    (hP : IsPacking A δ P) (hC : IsOpenBallCover A ε C) (hε : 2 * ε ≤ δ) :
    P.card ≤ C.card := by
  have hmem : ∀ u : P, ∃ c : C, (u : X) ∈ Metric.ball (c : X) ε := fun u ↦ by
    rcases Set.mem_iUnion₂.mp (hC.2 (hP.1 u.2)) with ⟨c, hc, huc⟩
    exact ⟨⟨c, hc⟩, huc⟩
  choose f hf using hmem
  have hinj : Function.Injective f := fun u₁ u₂ hfeq ↦ Subtype.ext <|
    hP.2.eq_of_mem_ball u₁.2 u₂.2 (Metric.mem_ball_comm.mp (hf u₁))
      (hfeq ▸ Metric.mem_ball_comm.mp (hf u₂)) hε
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

/-- **Tikhomirov's covering-packing inequality**: `M(A, ‖·‖, 2 * ε) ≤ N(A, ‖·‖, ε)`. -/
theorem normPackingNumber_two_mul_le_openInternalCoveringNumber (A : Set X) (ε : ℝ) :
    normPackingNumber A (2 * ε) ≤ openInternalCoveringNumber A ε := by
  rw [normPackingNumber_le_iff, openInternalCoveringNumber_def]
  exact fun _ hP ↦ le_iInf₂ fun _ hC ↦
    Nat.cast_le.mpr (card_le_card_of_isPacking_of_isOpenBallCover hP hC le_rfl)

/-- Rescaled **Tikhomirov covering-packing inequality**: `M(A, ‖·‖, ε) ≤ N(A, ‖·‖, ε / 2)`. -/
theorem normPackingNumber_le_openInternalCoveringNumber_half (A : Set X) (ε : ℝ) :
    normPackingNumber A ε ≤ openInternalCoveringNumber A (ε / 2) := by
  have h2 : 2 * (ε / 2) = ε := mul_div_cancel₀ ε two_ne_zero
  simpa only [h2] using normPackingNumber_two_mul_le_openInternalCoveringNumber A (ε / 2)

/-- For compact `A` and `0 < ε`, `normPackingNumber A ε < ⊤`. -/
theorem normPackingNumber_lt_top_of_isCompact {A : Set X} {ε : ℝ}
    (hA : IsCompact A) (hε : 0 < ε) : normPackingNumber A ε < ⊤ :=
  (normPackingNumber_le_openInternalCoveringNumber_half A ε).trans_lt
    (openInternalCoveringNumber_lt_top_of_isCompact hA (half_pos hε))

end BallsCoveringPacking

section NormedSpacePacking

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a real normed vector space, a finite subset `P` is an `ε`-packing of `A` if and only if
`(P : Set X) ⊆ A` and the open half-radius balls `Metric.ball x (ε / 2)` for `x ∈ P` are pairwise
disjoint. -/
theorem isPacking_iff_pairwise_disjoint_half_ball {A : Set X} {ε : ℝ} {P : Finset X} :
    IsPacking A ε P ↔ (P : Set X) ⊆ A ∧ (P : Set X).Pairwise
      (fun x y ↦ Disjoint (Metric.ball x (ε / 2)) (Metric.ball y (ε / 2))) := by
  rw [isPacking_iff, Metric.isSeparatedBy_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsep x hx y hy hne ↦ ?_, fun hdisj x hx y hy hne ↦ ?_⟩
  · exact (Metric.isSeparatedBy_iff.mpr hsep).disjoint_ball hx hy hne
      (mul_div_cancel₀ ε two_ne_zero).le
  · by_contra hlt
    push Not at hlt
    let m : X := x + (2⁻¹ : ℝ) • (y - x)
    have hmx : dist m x < ε / 2 := by
      have hsub : m - x = (2⁻¹ : ℝ) • (y - x) := add_sub_cancel_left x _
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        ← dist_eq_norm, dist_comm, inv_mul_eq_div]
      exact div_lt_div_of_pos_right hlt two_pos
    have hmy : dist m y < ε / 2 := by
      have hsub : m - y = -((2⁻¹ : ℝ) • (y - x)) := by
        have h1 : m - y = (2⁻¹ : ℝ) • (y - x) - (1 : ℝ) • (y - x) := by
          dsimp [m]; rw [one_smul]; abel
        rw [h1, ← sub_smul]; norm_num
      rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        ← dist_eq_norm, dist_comm, inv_mul_eq_div]
      exact div_lt_div_of_pos_right hlt two_pos
    exact Set.disjoint_left.mp (hdisj hx hy hne) (Metric.mem_ball.mpr hmx) (Metric.mem_ball.mpr hmy)

end NormedSpacePacking

end Papers.arxiv_2403_11546

end
