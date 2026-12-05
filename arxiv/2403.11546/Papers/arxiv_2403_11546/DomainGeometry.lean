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

public import PaperLib.Geometry.Convex.Epigraph.Inradius
public import Papers.arxiv_2403_11546.InfeasibleTermination

/-!
# Approximate Solutions, Domain Radius and Asphericity, and Modified Method NIC

This module formalizes the geometric and algorithmic definitions of Section 4.2 (`termination.tex`,
lines 73–125) of *Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint Functions*
(`arXiv:2403.11546`): componentwise `ε`-approximate solutions, the domain radius `ρ(Ω)` and
asphericity `α(Ω)` together with their exact bridges to `Convex.circumradius`, `Convex.inradius`,
and `Convex.eccentricity`, constraint normalization by `ρ(Ω) * L`, and the modified Method NIC for
`ε`-approximate feasibility.

## Main declarations

- **`ε`-approximate solutions**: `IsApproxSolution`, `approxFeasibleSet`,
  `feasibleSet_subset_approxFeasibleSet`, `approxFeasibleSet_zero`, `approxFeasibleSet_mono`,
  `isCompact_approxFeasibleSet`, `lt_norm_sup_zero_of_not_isApproxSolution`,
  `lt_norm_sup_zero_piLp_of_not_isApproxSolution`.
- **Domain radius `ρ(Ω)` and asphericity `α(Ω)`**: `domainRadius`,
  `exists_mem_closedBall_domainRadius`, `domainRadius_pos`, `domainRadius_eq_circumradius`,
  `domainAsphericity`, `inradius_pos_of_interior_nonempty`, `one_le_domainAsphericity`,
  `domainAsphericity_pos`, `domainAsphericity_eq_div_inradius`,
  `domainAsphericity_eq_eccentricity`, `domainRadius_closedBall`, `domainAsphericity_closedBall`,
  `domainRadius_boxSet_symm`, `domainAsphericity_boxSet_symm`.
- **Constraint normalization and modified Method NIC**: `normalizedConstraint`,
  `lipschitz_normalizedConstraint`, `normalizedConstraintNormed`,
  `lipschitz_normalizedConstraintNormed`, `approxCutRadius`, `approxRelaxedSet`,
  `isCompact_approxRelaxedSet`, `approxNicSeq`, `approxNicRun`, `approxOracleCalls`,
  `isPacking_image_range_succ_of_approxNicRun_returned`, `approxNicRunCoord`,
  `approxOracleCallsCoord`, `isPacking_image_range_succ_of_approxNicRunCoord_returned`,
  `approxNicRunPiLp`, `approxOracleCallsPiLp`,
  `isPacking_image_range_succ_of_approxNicRunPiLp_returned`, `IsConstraintZeroOrderCausal`,
  `isConstraintZeroOrderCausal_approxNicSeq`.

## Source correspondence

- Definition 4.3, Eq. (6) (`termination.tex:77-85`):
  `IsApproxSolution`, `isApproxSolution_def`, `isApproxSolution_iff`, `approxFeasibleSet`,
  `approxFeasibleSet_def`, `mem_approxFeasibleSet_iff`, `approxFeasibleSet_subset`,
  `feasibleSet_subset_approxFeasibleSet`, `approxFeasibleSet_zero`, `approxFeasibleSet_mono`,
  `isCompact_approxFeasibleSet`, `lt_norm_sup_zero_of_not_isApproxSolution`,
  `lt_norm_sup_zero_piLp_of_not_isApproxSolution`.
- Definition 4.4 (`termination.tex:98-110`):
  `domainRadius`, `domainRadius_def`, `domainRadius_nonneg`, `exists_mem_closedBall_domainRadius`,
  `domainRadius_pos`, `domainRadius_eq_circumradius`, `domainAsphericity`, `domainAsphericity_def`,
  `inradius_pos_of_interior_nonempty`, `one_le_domainAsphericity`, `domainAsphericity_pos`,
  `domainAsphericity_eq_div_inradius`, `domainAsphericity_eq_eccentricity`,
  `domainRadius_closedBall`, `domainAsphericity_closedBall`, `domainRadius_boxSet_symm`,
  `domainAsphericity_boxSet_symm`.
- Constraint normalization and modified Method NIC (`termination.tex:112-124`):
  `normalizedConstraint`, `normalizedConstraint_def`, `normalizedConstraint_apply`,
  `lipschitz_normalizedConstraint`, `normalizedConstraintNormed`, `normalizedConstraintNormed_def`,
  `normalizedConstraintNormed_apply`, `normalizedConstraintNormed_ofLp_apply`,
  `normalizedConstraintNormed_eq_normalizedConstraint`, `lipschitz_normalizedConstraintNormed`,
  `approxCutRadius`, `approxCutRadius_def`, `approxRelaxedSet`, `approxRelaxedSet_def`,
  `mem_approxRelaxedSet_iff`, `approxRelaxedSet_zero`, `approxRelaxedSet_succ_eq_sep`,
  `approxRelaxedSet_subset`, `antitone_approxRelaxedSet`, `approxRelaxedSet_congr`,
  `isCompact_approxRelaxedSet`, `approxNicSeq`, `approxNicSeq_apply`, `approxNicSeq_zero`,
  `approxNicRun`, `approxNicRun_eq_infeasible_iff`, `approxNicRun_eq_returned_iff`,
  `approxNicRun_eq_infinite_iff`, `approxOracleCalls`, `approxOracleCalls_def`,
  `approxOracleCalls_eq_coe_iff`, `one_le_approxOracleCalls`,
  `isPacking_image_range_succ_of_approxNicRun_returned`, `approxNicRunCoord`,
  `approxNicRunCoord_id`, `approxNicRunCoord_eq_infeasible_iff`,
  `approxNicRunCoord_eq_returned_iff`, `approxNicRunCoord_eq_infinite_iff`,
  `approxOracleCallsCoord`, `approxOracleCallsCoord_def`, `approxOracleCallsCoord_id`,
  `approxOracleCallsCoord_eq_coe_iff`, `one_le_approxOracleCallsCoord`,
  `isPacking_image_range_succ_of_approxNicRunCoord_returned`, `approxNicRunPiLp`,
  `approxNicRunPiLp_def`, `approxNicRunPiLp_eq_infeasible_iff`,
  `approxNicRunPiLp_eq_returned_iff`, `approxNicRunPiLp_eq_infinite_iff`,
  `approxOracleCallsPiLp`, `approxOracleCallsPiLp_def`, `approxOracleCallsPiLp_eq_coe_iff`,
  `one_le_approxOracleCallsPiLp`, `isPacking_image_range_succ_of_approxNicRunPiLp_returned`,
  `IsConstraintZeroOrderCausal`, `isConstraintZeroOrderCausal_def`,
  `isConstraintZeroOrderCausal_approxNicSeq`.

## Formalization notes

None in the definitions of this file; see `ApproximateComplexity.lean` and
`Papers/arxiv_2403_11546/README.md` (`## Formalization Notes`) for the complexity statement
discrepancies in Section 4.2 (Theorems 4.5 and 4.6, `termination.tex:90-93, 116-133, 140-146`).
-/

public section

open Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2403_11546

/-! ### 1. Componentwise `ε`-Approximate Solutions -/

section ApproxSolutions

/-- A point `x` is an `ε`-approximate solution of problem `(P)` on `Ω` for `r : X → Fin m → ℝ` if
`x ∈ Ω` and `r x q ≤ ε` for every component `q : Fin m`. -/
def IsApproxSolution {m : ℕ} {X : Type*} (Ω : Set X) (r : X → Fin m → ℝ) (ε : ℝ) (x : X) : Prop :=
  x ∈ Ω ∧ ∀ q : Fin m, r x q ≤ ε

/-- Explicit equational unfolding of `IsApproxSolution`. -/
theorem isApproxSolution_def {m : ℕ} {X : Type*} (Ω : Set X) (r : X → Fin m → ℝ) (ε : ℝ) (x : X) :
    IsApproxSolution Ω r ε x = (x ∈ Ω ∧ ∀ q : Fin m, r x q ≤ ε) := by rfl

@[simp, grind =]
theorem isApproxSolution_iff {m : ℕ} {X : Type*} {Ω : Set X} {r : X → Fin m → ℝ} {ε : ℝ} {x : X} :
    IsApproxSolution Ω r ε x ↔ x ∈ Ω ∧ ∀ q : Fin m, r x q ≤ ε := by rfl

/-- The set `{x ∈ Ω | ∀ q, r x q ≤ ε}` of `ε`-approximate solutions on `Ω`. -/
def approxFeasibleSet {m : ℕ} {X : Type*} (Ω : Set X) (r : X → Fin m → ℝ) (ε : ℝ) : Set X :=
  {x ∈ Ω | ∀ q : Fin m, r x q ≤ ε}

/-- Explicit equational unfolding of `approxFeasibleSet`. -/
theorem approxFeasibleSet_def {m : ℕ} {X : Type*} (Ω : Set X) (r : X → Fin m → ℝ) (ε : ℝ) :
    approxFeasibleSet Ω r ε = {x ∈ Ω | ∀ q : Fin m, r x q ≤ ε} := by rfl

@[simp, grind =]
theorem mem_approxFeasibleSet_iff {m : ℕ} {X : Type*} {Ω : Set X} {r : X → Fin m → ℝ}
    {ε : ℝ} {x : X} :
    x ∈ approxFeasibleSet Ω r ε ↔ IsApproxSolution Ω r ε x := by rfl

/-- Inclusion `approxFeasibleSet Ω r ε ⊆ Ω`. -/
theorem approxFeasibleSet_subset {m : ℕ} {X : Type*} (Ω : Set X) (r : X → Fin m → ℝ) (ε : ℝ) :
    approxFeasibleSet Ω r ε ⊆ Ω := by
  rw [approxFeasibleSet_def]; exact Set.sep_subset Ω _

/-- At `ε = 0`, `approxFeasibleSet Ω r 0` coincides with the exact feasible set
`feasibleSet Ω r`. -/
@[simp, grind =]
theorem approxFeasibleSet_zero {m : ℕ} {X : Type*} (Ω : Set X) (r : X → Fin m → ℝ) :
    approxFeasibleSet Ω r 0 = feasibleSet Ω r := by
  ext x
  simp [mem_feasibleSet_iff, Pi.le_def]

/-- Tolerance monotonicity of `approxFeasibleSet`. -/
theorem approxFeasibleSet_mono {m : ℕ} {X : Type*} {Ω : Set X} {r : X → Fin m → ℝ}
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    approxFeasibleSet Ω r ε₁ ⊆ approxFeasibleSet Ω r ε₂ :=
  fun _ hx ↦ ⟨hx.1, fun q ↦ (hx.2 q).trans hε⟩

/-- For `0 ≤ ε`, every exact feasible point is an `ε`-approximate solution. -/
theorem feasibleSet_subset_approxFeasibleSet {m : ℕ} {X : Type*} {Ω : Set X} {r : X → Fin m → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) :
    feasibleSet Ω r ⊆ approxFeasibleSet Ω r ε := by
  rw [← approxFeasibleSet_zero Ω r]
  exact approxFeasibleSet_mono hε

/-- Compactness of `approxFeasibleSet Ω r ε` when `Ω` is compact and `r` is continuous on `Ω`. -/
theorem isCompact_approxFeasibleSet {m : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    {Ω : Set X} {r : X → Fin m → ℝ} {ε : ℝ} (hΩ : IsCompact Ω) (hr : ContinuousOn r Ω) :
    IsCompact (approxFeasibleSet Ω r ε) := by
  have heq : approxFeasibleSet Ω r ε = Ω ∩ r ⁻¹' Set.Iic (fun _ : Fin m ↦ ε) := rfl
  rw [heq]
  exact hΩ.of_isClosed_subset (hr.preimage_isClosed_of_isClosed hΩ.isClosed isClosed_Iic)
    Set.inter_subset_left

/-- If `x ∈ Ω`, `0 ≤ ε`, and `x` is not an `ε`-approximate solution for `r : X → Fin m → ℝ`, then
`ε < ‖r x ⊔ 0‖` in the `L^∞` norm on `Fin m → ℝ`. -/
theorem lt_norm_sup_zero_of_not_isApproxSolution {m : ℕ} {X : Type*} {Ω : Set X}
    {r : X → Fin m → ℝ} {ε : ℝ} {x : X} (hx : x ∈ Ω) (hε : 0 ≤ ε)
    (hnot : ¬ IsApproxSolution Ω r ε x) :
    ε < ‖r x ⊔ 0‖ := by
  rw [isApproxSolution_iff, not_and, not_forall] at hnot
  obtain ⟨q, hq⟩ := hnot hx
  push Not at hq
  have hpos : 0 < r x q := hε.trans_lt hq
  have hle : |(r x ⊔ 0) q| ≤ ‖r x ⊔ 0‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (r x ⊔ 0) q
  rw [pi_sup_zero_apply, max_eq_left hpos.le, abs_of_pos hpos] at hle
  exact hq.trans_le hle

/-- `PiLp` counterpart of `lt_norm_sup_zero_of_not_isApproxSolution`: for `1 ≤ p ≤ ∞`, `x ∈ Ω`,
`0 ≤ ε`, and `r : X → PiLp p (fun _ : Fin m ↦ ℝ)`, failing `IsApproxSolution` implies
`ε < ‖r x ⊔ 0‖`. -/
theorem lt_norm_sup_zero_piLp_of_not_isApproxSolution {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ}
    {X : Type*} {Ω : Set X} {r : X → PiLp p (fun _ : Fin m ↦ ℝ)} {ε : ℝ} {x : X}
    (hx : x ∈ Ω) (hε : 0 ≤ ε)
    (hnot : ¬ IsApproxSolution Ω (fun z q ↦ (r z).ofLp q) ε x) :
    ε < ‖r x ⊔ 0‖ := by
  rw [isApproxSolution_iff, not_and, not_forall] at hnot
  obtain ⟨q, hq⟩ := hnot hx
  push Not at hq
  have hpos : 0 < (r x).ofLp q := hε.trans_lt hq
  have hle : |(r x ⊔ 0).ofLp q| ≤ ‖r x ⊔ 0‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (r x ⊔ 0) q
  rw [piLp_ofLp_sup_zero_apply, max_eq_left hpos.le, abs_of_pos hpos] at hle
  exact hq.trans_le hle

end ApproxSolutions

/-! ### 2. Domain Radius `ρ(Ω)`, Asphericity `α(Ω)`, and Canonical Bridges -/

section DomainGeometry

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- The domain radius `ρ(Ω) = inf {s : ℝ | ∃ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ s}` of `Ω ⊆ E`. -/
noncomputable def domainRadius (Ω : Set E) : ℝ :=
  sInf {s : ℝ | ∃ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ s}

/-- Explicit equational unfolding of `domainRadius`. -/
theorem domainRadius_def (Ω : Set E) :
    domainRadius Ω = sInf {s : ℝ | ∃ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ s} := by rfl

/-- The domain radius `domainRadius Ω` is nonnegative for every set `Ω`. -/
theorem domainRadius_nonneg (Ω : Set E) : 0 ≤ domainRadius Ω := by
  rw [domainRadius_def]
  refine Real.sInf_nonneg ?_
  rintro s ⟨x, hx, h⟩
  simpa only [sub_self, norm_zero] using h x hx

private lemma nonempty_domainRadiusSet {Ω : Set E} (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) :
    {s : ℝ | ∃ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ s}.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨Metric.diam Ω, x₀, hx₀, fun y hy ↦ ?_⟩
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hbdd hx₀ hy

private lemma bddBelow_domainRadiusSet {Ω : Set E} :
    BddBelow {s : ℝ | ∃ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ s} :=
  ⟨0, by rintro s ⟨x, hx, h⟩; simpa only [sub_self, norm_zero] using h x hx⟩

/-- Exact equivalence between `domainRadius` and the canonical `Convex.circumradius` carrier for
every nonempty bounded subset `Ω`. -/
theorem domainRadius_eq_circumradius {Ω : Set E} (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) :
    domainRadius Ω = Convex.circumradius Ω := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [domainRadius_def, Convex.circumradius_def]
  have hS_circ : {R : ℝ | 0 < R ∧ ∃ x ∈ Ω, Ω ⊆ Metric.ball x R}.Nonempty :=
    ⟨Metric.diam Ω + 1, by linarith [Metric.diam_nonneg (s := Ω)], x₀, hx₀, fun y hy ↦ by
      rw [Metric.mem_ball]; linarith [Metric.dist_le_diam_of_mem hbdd hy hx₀]⟩
  apply le_antisymm
  · refine le_csInf hS_circ ?_
    rintro R ⟨-, x, hx, hsub⟩
    refine csInf_le bddBelow_domainRadiusSet ⟨x, hx, fun y hy ↦ ?_⟩
    rw [norm_sub_rev, ← dist_eq_norm]
    exact (Metric.mem_ball.mp (hsub hy)).le
  · refine le_csInf (nonempty_domainRadiusSet ⟨x₀, hx₀⟩ hbdd) ?_
    rintro s ⟨x, hx, hs⟩
    have hs_nn : 0 ≤ s := by simpa only [sub_self, norm_zero] using hs x hx
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    refine csInf_le ⟨0, fun _ hR ↦ hR.1.le⟩ ⟨by linarith, x, hx, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact (hs y hy).trans_lt (lt_add_of_pos_right s hδ)

/-- On any nonempty compact set `Ω`, the infimum defining `domainRadius Ω` is attained as a minimum
at some `xBar ∈ Ω` satisfying `Ω ⊆ Metric.closedBall xBar (domainRadius Ω)`. -/
theorem exists_mem_closedBall_domainRadius {Ω : Set E} (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    ∃ xBar ∈ Ω, Ω ⊆ Metric.closedBall xBar (domainRadius Ω) ∧
      ∀ y ∈ Ω, ‖xBar - y‖ ≤ domainRadius Ω := by
  let g : E → ℝ := fun x ↦ sSup ((fun y ↦ ‖x - y‖) '' Ω)
  have hbdd_img : ∀ x : E, BddAbove ((fun y ↦ ‖x - y‖) '' Ω) := fun x ↦ by
    obtain ⟨C, hC⟩ := (hΩ.image (continuous_const.sub continuous_id).norm).isBounded.bddAbove
    exact ⟨C, hC⟩
  have hg_mem : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ g x := fun x _ y hy ↦
    le_csSup (hbdd_img x) (Set.mem_image_of_mem _ hy)
  have hg_sub : ∀ x₁ x₂ : E, g x₁ - g x₂ ≤ dist x₁ x₂ := fun x₁ x₂ ↦ by
    refine sub_le_iff_le_add.mpr (csSup_le (hne.image _) ?_)
    rintro _ ⟨y, hy, rfl⟩
    have htri : ‖x₁ - y‖ ≤ ‖x₂ - y‖ + dist x₁ x₂ := by
      rw [dist_eq_norm]
      calc
        ‖x₁ - y‖ = ‖(x₁ - x₂) + (x₂ - y)‖ := by abel_nf
        _ ≤ ‖x₁ - x₂‖ + ‖x₂ - y‖ := norm_add_le _ _
        _ = ‖x₂ - y‖ + ‖x₁ - x₂‖ := add_comm _ _
    linarith [le_csSup (hbdd_img x₂) (Set.mem_image_of_mem (fun z ↦ ‖x₂ - z‖) hy)]
  have hg_lip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    exact ⟨hg_sub x₁ x₂, dist_comm x₁ x₂ ▸ hg_sub x₂ x₁⟩
  obtain ⟨xBar, hxBar, hmin⟩ := hΩ.exists_isMinOn hne hg_lip.continuous.continuousOn
  have hrad_eq : domainRadius Ω = g xBar := by
    apply le_antisymm
    · exact csInf_le bddBelow_domainRadiusSet ⟨xBar, hxBar, hg_mem xBar hxBar⟩
    · refine le_csInf (nonempty_domainRadiusSet hne hΩ.isBounded) ?_
      rintro s ⟨x, hx, hs⟩
      have hgx : g x ≤ s := by
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        exact hs y hy
      exact (isMinOn_iff.mp hmin x hx).trans hgx
  refine ⟨xBar, hxBar, fun y hy ↦ ?_, fun y hy ↦ hrad_eq ▸ hg_mem xBar hxBar y hy⟩
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hrad_eq]
  exact hg_mem xBar hxBar y hy

/-- The domain asphericity
`α(Ω) = inf {β : ℝ | ∃ x ∈ Ω, ∃ y ∈ Ω, ∃ s ≥ 0, Metric.ball x s ⊆ Ω ∧ Ω ⊆ Metric.ball y (β * s)}`.
-/
noncomputable def domainAsphericity (Ω : Set E) : ℝ :=
  sInf {β : ℝ | ∃ x ∈ Ω, ∃ y ∈ Ω, ∃ s ≥ 0,
    Metric.ball x s ⊆ Ω ∧ Ω ⊆ Metric.ball y (β * s)}

/-- Explicit equational unfolding of `domainAsphericity`. -/
theorem domainAsphericity_def (Ω : Set E) :
    domainAsphericity Ω =
      sInf {β : ℝ | ∃ x ∈ Ω, ∃ y ∈ Ω, ∃ s ≥ 0,
        Metric.ball x s ⊆ Ω ∧ Ω ⊆ Metric.ball y (β * s)} := by rfl

private lemma nonempty_domainAsphericitySet {Ω : Set E}
    (hbdd : Bornology.IsBounded Ω) (hint : (interior Ω).Nonempty) :
    {β : ℝ | ∃ x ∈ Ω, ∃ y ∈ Ω, ∃ s ≥ 0,
      Metric.ball x s ⊆ Ω ∧ Ω ⊆ Metric.ball y (β * s)}.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hint
  have hx₀Ω : x₀ ∈ Ω := interior_subset hx₀
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let R : ℝ := Metric.diam Ω + 1
  have hR : 0 < R := by linarith [Metric.diam_nonneg (s := Ω)]
  refine ⟨R / s, x₀, hx₀Ω, x₀, hx₀Ω, s, hs.le, hball, fun z hz ↦ ?_⟩
  rw [div_mul_cancel₀ R hs.ne', Metric.mem_ball]
  linarith [Metric.dist_le_diam_of_mem hbdd hz hx₀Ω]

end NormedGroup

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a nontrivial real normed space, any bounded set `Ω` with nonempty interior has strictly
positive `Convex.inradius Ω`. -/
theorem inradius_pos_of_interior_nonempty [Nontrivial E] {Ω : Set E}
    (hbdd : Bornology.IsBounded Ω) (hint : (interior Ω).Nonempty) :
    0 < Convex.inradius Ω := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  rw [Convex.inradius_def]
  have hbdd_set : BddAbove {t : ℝ | 0 < t ∧ ∃ x ∈ Ω, Metric.ball x t ⊆ Ω} :=
    ⟨Metric.diam Ω / 2, fun t ⟨_, _, _, hsub⟩ ↦ by
      linarith [Convex.two_mul_le_diam_of_ball_subset hbdd hsub]⟩
  exact hr.trans_le (le_csSup hbdd_set ⟨hr, x₀, interior_subset hx₀, hball⟩)

/-- In a nontrivial real normed space, any bounded set `Ω` with nonempty interior has strictly
positive `domainRadius Ω`. -/
theorem domainRadius_pos [Nontrivial E] {Ω : Set E}
    (hbdd : Bornology.IsBounded Ω) (hint : (interior Ω).Nonempty) :
    0 < domainRadius Ω := by
  have hne : Ω.Nonempty := hint.mono interior_subset
  rw [domainRadius_eq_circumradius hne hbdd]
  exact (inradius_pos_of_interior_nonempty hbdd hint).trans_le
    (Convex.inradius_le_circumradius hne hbdd)

private lemma one_le_of_mem_domainAsphericitySet [Nontrivial E] {Ω : Set E} (hne : Ω.Nonempty)
    {β : ℝ} (hβ : β ∈ {β : ℝ | ∃ x ∈ Ω, ∃ y ∈ Ω, ∃ s ≥ 0,
      Metric.ball x s ⊆ Ω ∧ Ω ⊆ Metric.ball y (β * s)}) :
    1 ≤ β := by
  rcases hβ with ⟨x, -, y, -, s, hs_nn, hsub_in, hsub_out⟩
  have hs_pos : 0 < s := hs_nn.lt_of_ne' fun h0 ↦ by
    subst h0
    obtain ⟨z, hz⟩ := hne
    have hmem := hsub_out hz
    simp at hmem
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  by_contra hlt
  push Not at hlt
  let t : ℝ := s * (1 + max β 0) / 2
  have ht_pos : 0 < t := by
    have : 0 < 1 + max β 0 := by positivity
    positivity
  have ht_lt_s : t < s := by
    dsimp [t]
    have : max β 0 < 1 := max_lt hlt zero_lt_one
    nlinarith
  let u : E := (t / ‖v‖) • v
  have hu_norm : ‖u‖ = t := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht_pos.le hv_pos.le),
      div_mul_cancel₀ t hv_pos.ne']
  have hxp : x + u ∈ Ω := hsub_in (by simp [Metric.mem_ball, hu_norm, ht_lt_s])
  have hxm : x - u ∈ Ω := hsub_in (by simp [Metric.mem_ball, hu_norm, ht_lt_s])
  have hyp : dist (x + u) y < β * s := Metric.mem_ball.mp (hsub_out hxp)
  have hym : dist (x - u) y < β * s := Metric.mem_ball.mp (hsub_out hxm)
  have h2t : 2 * t = dist (x + u) (x - u) := by
    rw [dist_eq_norm, show (x + u) - (x - u) = (2 : ℝ) • u by module, norm_smul,
      Real.norm_of_nonneg zero_le_two, hu_norm]
  have htri : dist (x + u) (x - u) ≤ dist (x + u) y + dist (x - u) y :=
    dist_triangle_right (x + u) (x - u) y
  have hmax : β ≤ max β 0 := le_max_left β 0
  dsimp [t] at h2t
  nlinarith

/-- In a nontrivial real normed space, every bounded domain `Ω` with nonempty interior satisfies
`1 ≤ domainAsphericity Ω`. -/
theorem one_le_domainAsphericity [Nontrivial E] {Ω : Set E}
    (hbdd : Bornology.IsBounded Ω) (hint : (interior Ω).Nonempty) :
    1 ≤ domainAsphericity Ω :=
  le_csInf (nonempty_domainAsphericitySet hbdd hint)
    (fun _ hβ ↦ one_le_of_mem_domainAsphericitySet (hint.mono interior_subset) hβ)

/-- Strict positivity `0 < domainAsphericity Ω` for bounded `Ω` with nonempty interior in a
nontrivial real normed space. -/
theorem domainAsphericity_pos [Nontrivial E] {Ω : Set E}
    (hbdd : Bornology.IsBounded Ω) (hint : (interior Ω).Nonempty) :
    0 < domainAsphericity Ω :=
  zero_lt_one.trans_le (one_le_domainAsphericity hbdd hint)

/-- Ratio characterization of `domainAsphericity`: for any bounded set `Ω` with nonempty interior in
a nontrivial real normed space, `domainAsphericity Ω = domainRadius Ω / Convex.inradius Ω`. -/
theorem domainAsphericity_eq_div_inradius [Nontrivial E] {Ω : Set E}
    (hbdd : Bornology.IsBounded Ω) (hint : (interior Ω).Nonempty) :
    domainAsphericity Ω = domainRadius Ω / Convex.inradius Ω := by
  have hne : Ω.Nonempty := hint.mono interior_subset
  have hin_pos : 0 < Convex.inradius Ω := inradius_pos_of_interior_nonempty hbdd hint
  have hbdd_in : BddAbove {r : ℝ | 0 < r ∧ ∃ x ∈ Ω, Metric.ball x r ⊆ Ω} :=
    ⟨Metric.diam Ω / 2, fun r ⟨_, _, _, hsub⟩ ↦ by
      linarith [Convex.two_mul_le_diam_of_ball_subset hbdd hsub]⟩
  rw [domainRadius_eq_circumradius hne hbdd]
  apply le_antisymm
  · rw [le_div_iff₀ hin_pos]
    have hmul_le : ∀ r ∈ {r : ℝ | 0 < r ∧ ∃ x ∈ Ω, Metric.ball x r ⊆ Ω},
        ∀ R ∈ {R : ℝ | 0 < R ∧ ∃ y ∈ Ω, Ω ⊆ Metric.ball y R},
        domainAsphericity Ω * r ≤ R := by
      rintro r ⟨hr, x, hx, hsub_in⟩ R ⟨-, y, hy, hsub_out⟩
      have hmem : R / r ∈ {β : ℝ | ∃ x ∈ Ω, ∃ y ∈ Ω, ∃ s ≥ 0,
          Metric.ball x s ⊆ Ω ∧ Ω ⊆ Metric.ball y (β * s)} :=
        ⟨x, hx, y, hy, r, hr.le, hsub_in, by rwa [div_mul_cancel₀ R hr.ne']⟩
      have hle : domainAsphericity Ω ≤ R / r := by
        rw [domainAsphericity_def]
        exact csInf_le ⟨1, fun _ hβ ↦ one_le_of_mem_domainAsphericitySet hne hβ⟩ hmem
      exact (le_div_iff₀ hr).mp hle
    obtain ⟨x₀, hx₀⟩ := hne
    have hS_circ : {R : ℝ | 0 < R ∧ ∃ y ∈ Ω, Ω ⊆ Metric.ball y R}.Nonempty :=
      ⟨Metric.diam Ω + 1, by linarith [Metric.diam_nonneg (s := Ω)], x₀, hx₀, fun y hy ↦ by
        rw [Metric.mem_ball]; linarith [Metric.dist_le_diam_of_mem hbdd hy hx₀]⟩
    have hS_in : {r : ℝ | 0 < r ∧ ∃ x ∈ Ω, Metric.ball x r ⊆ Ω}.Nonempty := by
      obtain ⟨z, hz⟩ := hint
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
      exact ⟨r, hr, z, interior_subset hz, hb⟩
    rw [Convex.circumradius_def]
    refine le_csInf hS_circ fun R hR ↦ ?_
    have hα_pos : 0 < domainAsphericity Ω := domainAsphericity_pos hbdd hint
    rw [← le_div_iff₀' hα_pos, Convex.inradius_def]
    exact csSup_le hS_in fun r hr ↦ (le_div_iff₀' hα_pos).mpr (hmul_le r hr R hR)
  · rw [domainAsphericity_def]
    refine le_csInf (nonempty_domainAsphericitySet hbdd hint) ?_
    rintro β ⟨x, hx, y, hy, s, hs_nn, hsub_in, hsub_out⟩
    have hs_pos : 0 < s := hs_nn.lt_of_ne' fun h0 ↦ by
      subst h0
      obtain ⟨z, hz⟩ := hne
      have hmem := hsub_out hz
      simp at hmem
    have hβ_ge : 1 ≤ β :=
      one_le_of_mem_domainAsphericitySet hne ⟨x, hx, y, hy, s, hs_nn, hsub_in, hsub_out⟩
    have hs_le : s ≤ Convex.inradius Ω := by
      rw [Convex.inradius_def]
      exact le_csSup hbdd_in ⟨hs_pos, x, hx, hsub_in⟩
    have hR_le : Convex.circumradius Ω ≤ β * s := by
      rw [Convex.circumradius_def]
      exact csInf_le ⟨0, fun _ hR ↦ hR.1.le⟩ ⟨by positivity, y, hy, hsub_out⟩
    rw [div_le_iff₀ hin_pos]
    calc
      Convex.circumradius Ω ≤ β * s := hR_le
      _ ≤ β * Convex.inradius Ω := mul_le_mul_of_nonneg_left hs_le (by linarith)

/-- Exact equivalence between `domainAsphericity` and the canonical `Convex.eccentricity` carrier
for every bounded subset `Ω` with nonempty interior in a nontrivial real normed space. -/
theorem domainAsphericity_eq_eccentricity [Nontrivial E] {Ω : Set E}
    (hbdd : Bornology.IsBounded Ω) (hint : (interior Ω).Nonempty) :
    domainAsphericity Ω = Convex.eccentricity Ω := by
  rw [domainAsphericity_eq_div_inradius hbdd hint,
    domainRadius_eq_circumradius (hint.mono interior_subset) hbdd, Convex.eccentricity_def]

/-- Exact domain radius `domainRadius (Metric.closedBall x₀ R) = R` of a closed norm ball of radius
`0 < R` in a nontrivial real normed space. -/
theorem domainRadius_closedBall [Nontrivial E] (x₀ : E) {R : ℝ} (hR : 0 < R) :
    domainRadius (Metric.closedBall x₀ R) = R := by
  apply le_antisymm
  · refine csInf_le bddBelow_domainRadiusSet ⟨x₀, Metric.mem_closedBall_self hR.le, fun y hy ↦ ?_⟩
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.mem_closedBall.mp hy
  · refine le_csInf (nonempty_domainRadiusSet ⟨x₀, Metric.mem_closedBall_self hR.le⟩
      Metric.isBounded_closedBall) ?_
    rintro s ⟨x, -, hs⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : E := (R / ‖v‖) • v
    have hu_norm : ‖u‖ = R := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hv_pos.le),
        div_mul_cancel₀ R hv_pos.ne']
    have hxp : x₀ + u ∈ Metric.closedBall x₀ R := by
      simp [Metric.mem_closedBall, hu_norm]
    have hxm : x₀ - u ∈ Metric.closedBall x₀ R := by
      simp [Metric.mem_closedBall, hu_norm]
    have h1 := hs (x₀ + u) hxp
    have h2 := hs (x₀ - u) hxm
    have h2R : 2 * R ≤ ‖x - (x₀ + u)‖ + ‖x - (x₀ - u)‖ := by
      calc
        2 * R = ‖(2 : ℝ) • u‖ := by
          rw [norm_smul, Real.norm_of_nonneg zero_le_two, hu_norm]
        _ = ‖(x - (x₀ - u)) - (x - (x₀ + u))‖ := by congr 1; module
        _ ≤ ‖x - (x₀ - u)‖ + ‖x - (x₀ + u)‖ := norm_sub_le _ _
        _ = ‖x - (x₀ + u)‖ + ‖x - (x₀ - u)‖ := add_comm _ _
    linarith

/-- Exact asphericity `domainAsphericity (Metric.closedBall x₀ R) = 1` of any closed norm ball of
radius `0 < R` in a nontrivial real normed space. -/
theorem domainAsphericity_closedBall [Nontrivial E] (x₀ : E) {R : ℝ} (hR : 0 < R) :
    domainAsphericity (Metric.closedBall x₀ R) = 1 := by
  have hint : (interior (Metric.closedBall x₀ R)).Nonempty :=
    ⟨x₀, mem_interior.mpr ⟨Metric.ball x₀ R, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self hR⟩⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    refine csInf_le ⟨1, fun _ hβ ↦
        one_le_of_mem_domainAsphericitySet ⟨x₀, Metric.mem_closedBall_self hR.le⟩ hβ⟩
      ⟨x₀, Metric.mem_closedBall_self hR.le, x₀, Metric.mem_closedBall_self hR.le, R, hR.le,
        Metric.ball_subset_closedBall, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball]
    calc
      dist y x₀ ≤ R := Metric.mem_closedBall.mp hy
      _ < (1 + δ) * R := by nlinarith
  · exact one_le_domainAsphericity Metric.isBounded_closedBall hint

/-- Symmetric `L^∞` box specialization: for `0 < R` and `1 ≤ n` (`[NeZero n]`),
`boxSet (fun _ : Fin n ↦ -R) (fun _ ↦ R)` equals `Metric.closedBall 0 R`, so its `domainRadius` is
`R`. -/
theorem domainRadius_boxSet_symm {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    domainRadius (boxSet (fun _ : Fin n ↦ -R) (fun _ ↦ R)) = R := by
  have heq : boxSet (fun _ : Fin n ↦ -R) (fun _ ↦ R) =
      Metric.closedBall (0 : Fin n → ℝ) R := by
    ext x
    rw [mem_boxSet_iff, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
    exact forall_congr' fun j ↦ by rw [Real.norm_eq_abs, abs_le]
  have : Nontrivial (Fin n → ℝ) := Function.nontrivial
  rw [heq]
  exact domainRadius_closedBall 0 hR

/-- Symmetric `L^∞` box specialization: for `0 < R` and `1 ≤ n` (`[NeZero n]`),
`domainAsphericity (boxSet (fun _ : Fin n ↦ -R) (fun _ ↦ R)) = 1`. -/
theorem domainAsphericity_boxSet_symm {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    domainAsphericity (boxSet (fun _ : Fin n ↦ -R) (fun _ ↦ R)) = 1 := by
  have heq : boxSet (fun _ : Fin n ↦ -R) (fun _ ↦ R) =
      Metric.closedBall (0 : Fin n → ℝ) R := by
    ext x
    rw [mem_boxSet_iff, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
    exact forall_congr' fun j ↦ by rw [Real.norm_eq_abs, abs_le]
  have : Nontrivial (Fin n → ℝ) := Function.nontrivial
  rw [heq]
  exact domainAsphericity_closedBall 0 hR

end NormedSpace

end DomainGeometry

/-! ### 3. Constraint Normalization and Modified Method NIC -/

section ModifiedNIC

section Normalization

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Constraint function normalized by `domainRadius Ω * L` (`r ← r / (ρ(Ω) * L)`). -/
noncomputable def normalizedConstraint (Ω : Set E) (L : ℝ) (r : E → Fin m → ℝ)
    (x : E) (q : Fin m) : ℝ :=
  r x q / (domainRadius Ω * L)

/-- Explicit equational unfolding of `normalizedConstraint`. -/
theorem normalizedConstraint_def (Ω : Set E) (L : ℝ) (r : E → Fin m → ℝ) (x : E) (q : Fin m) :
    normalizedConstraint Ω L r x q = r x q / (domainRadius Ω * L) := by rfl

@[simp, grind =]
theorem normalizedConstraint_apply (Ω : Set E) (L : ℝ) (r : E → Fin m → ℝ) (x : E) (q : Fin m) :
    normalizedConstraint Ω L r x q = r x q / (domainRadius Ω * L) := by rfl

/-- If `r : E → Fin m → ℝ` is `L`-Lipschitz on `Ω` with `0 < L` and `0 < domainRadius Ω`, then
`normalizedConstraint Ω L r` is `(1 / domainRadius Ω)`-Lipschitz on `Ω` (and preserves the exact
feasible set `feasibleSet Ω`). -/
theorem lipschitz_normalizedConstraint {Ω : Set E} {L : ℝ} {r : E → Fin m → ℝ}
    (hρ : 0 < domainRadius Ω) (hL : 0 < L)
    (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖) :
    feasibleSet Ω (normalizedConstraint Ω L r) = feasibleSet Ω r ∧
      ∀ u ∈ Ω, ∀ v ∈ Ω,
        ‖normalizedConstraint Ω L r u - normalizedConstraint Ω L r v‖ ≤
          (1 / domainRadius Ω) * ‖u - v‖ := by
  have hprod : 0 < domainRadius Ω * L := mul_pos hρ hL
  refine ⟨?_, fun u hu v hv ↦ ?_⟩
  · ext x
    simp only [mem_feasibleSet_iff, Pi.le_def, Pi.zero_apply, normalizedConstraint_apply,
      div_nonpos_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun q ↦ ?_
    exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ h2.1),
      fun h ↦ Or.inr ⟨h, hprod.le⟩⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q ↦ ?_
    have hcoord : |r u q - r v q| ≤ ‖r u - r v‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (r u - r v) q
    have hsub : (normalizedConstraint Ω L r u - normalizedConstraint Ω L r v) q =
        (r u q - r v q) / (domainRadius Ω * L) := by
      simp [sub_div]
    rw [hsub, Real.norm_eq_abs, abs_div, abs_of_pos hprod, div_le_iff₀ hprod]
    calc
      |r u q - r v q| ≤ ‖r u - r v‖ := hcoord
      _ ≤ L * ‖u - v‖ := hr u hu v hv
      _ = 1 / domainRadius Ω * ‖u - v‖ * (domainRadius Ω * L) := by
        field_simp [hρ.ne']

/-- Constraint function into any real normed space `Y`, normalized by scalar multiplication with
`(domainRadius Ω * L)⁻¹`. -/
noncomputable def normalizedConstraintNormed {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set E) (L : ℝ) (r : E → Y) (x : E) : Y :=
  (domainRadius Ω * L)⁻¹ • r x

/-- Explicit equational unfolding of `normalizedConstraintNormed`. -/
theorem normalizedConstraintNormed_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set E) (L : ℝ) (r : E → Y) (x : E) :
    normalizedConstraintNormed Ω L r x = (domainRadius Ω * L)⁻¹ • r x := by rfl

@[simp, grind =]
theorem normalizedConstraintNormed_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set E) (L : ℝ) (r : E → Y) (x : E) :
    normalizedConstraintNormed Ω L r x = (domainRadius Ω * L)⁻¹ • r x := by rfl

/-- Coordinatewise evaluation of `normalizedConstraintNormed` on `PiLp p (fun _ : Fin m ↦ ℝ)`. -/
@[grind =]
theorem normalizedConstraintNormed_ofLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Ω : Set E) (L : ℝ) (r : E → PiLp p (fun _ : Fin m ↦ ℝ)) (x : E) (q : Fin m) :
    (normalizedConstraintNormed Ω L r x).ofLp q = (r x).ofLp q / (domainRadius Ω * L) := by
  simp [div_eq_inv_mul]

/-- Agreement of `normalizedConstraintNormed` and `normalizedConstraint` on `Fin m → ℝ`. -/
theorem normalizedConstraintNormed_eq_normalizedConstraint (Ω : Set E) (L : ℝ)
    (r : E → Fin m → ℝ) :
    normalizedConstraintNormed Ω L r = normalizedConstraint Ω L r := by
  ext x q
  simp [div_eq_inv_mul]

/-- If `r : E → Y` into a real normed lattice with `[PosSMulMono ℝ Y]` is `L`-Lipschitz on `Ω`
with `0 < L` and `0 < domainRadius Ω`, then `normalizedConstraintNormed Ω L r` preserves
`feasibleSet Ω` and is `(1 / domainRadius Ω)`-Lipschitz on `Ω`. -/
theorem lipschitz_normalizedConstraintNormed {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [PosSMulMono ℝ Y] {Ω : Set E} {L : ℝ} {r : E → Y}
    (hρ : 0 < domainRadius Ω) (hL : 0 < L)
    (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖) :
    feasibleSet Ω (normalizedConstraintNormed Ω L r) = feasibleSet Ω r ∧
      ∀ u ∈ Ω, ∀ v ∈ Ω,
        ‖normalizedConstraintNormed Ω L r u - normalizedConstraintNormed Ω L r v‖ ≤
          (1 / domainRadius Ω) * ‖u - v‖ := by
  have hprod : 0 < domainRadius Ω * L := mul_pos hρ hL
  have hinv : 0 < (domainRadius Ω * L)⁻¹ := inv_pos.mpr hprod
  refine ⟨?_, fun u hu v hv ↦ ?_⟩
  · ext x
    simp only [mem_feasibleSet_iff, normalizedConstraintNormed_apply]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := smul_le_smul_of_nonneg_left h hprod.le
      rwa [smul_zero, smul_inv_smul₀ hprod.ne'] at h1
    · simpa using smul_le_smul_of_nonneg_left h hinv.le
  · rw [normalizedConstraintNormed_apply, normalizedConstraintNormed_apply, ← smul_sub,
      norm_smul, Real.norm_of_nonneg hinv.le]
    calc
      (domainRadius Ω * L)⁻¹ * ‖r u - r v‖
          ≤ (domainRadius Ω * L)⁻¹ * (L * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left (hr u hu v hv) hinv.le
      _ = (1 / domainRadius Ω) * ‖u - v‖ := by
            field_simp [hρ.ne', hL.ne']

end Normalization

section ApproxCutRadiusDefs

variable {X Y : Type*} [NormedAddCommGroup Y] [Lattice Y]

/-- Modified norm-induced cut radius `max(‖r y ⊔ 0‖ / L, η)` at center `y` with floor radius `η`. -/
noncomputable def approxCutRadius (L η : ℝ) (r : X → Y) (y : X) : ℝ :=
  max (cutRadius L r y) η

/-- Explicit equational unfolding of `approxCutRadius`. -/
theorem approxCutRadius_def (L η : ℝ) (r : X → Y) (y : X) :
    approxCutRadius L η r y = max (cutRadius L r y) η := by rfl

end ApproxCutRadiusDefs

section ApproxNICDefs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]

/-- The `k`-th relaxed feasible set for modified Method NIC using `approxCutRadius L η r`. -/
def approxRelaxedSet (Ω : Set X) (L η : ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ) : Set X :=
  {z ∈ Ω | ∀ i < k, approxCutRadius L η r (x i) ≤ ‖z - x i‖}

/-- Explicit equational unfolding of `approxRelaxedSet`. -/
theorem approxRelaxedSet_def (Ω : Set X) (L η : ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ) :
    approxRelaxedSet Ω L η r x k =
      {z ∈ Ω | ∀ i < k, approxCutRadius L η r (x i) ≤ ‖z - x i‖} := by rfl

@[simp, grind =]
theorem mem_approxRelaxedSet_iff {Ω : Set X} {L η : ℝ} {r : X → Y} {x : ℕ → X} {k : ℕ} {z : X} :
    z ∈ approxRelaxedSet Ω L η r x k ↔
      z ∈ Ω ∧ ∀ i < k, approxCutRadius L η r (x i) ≤ ‖z - x i‖ := by rfl

@[simp, grind =]
theorem approxRelaxedSet_zero (Ω : Set X) (L η : ℝ) (r : X → Y) (x : ℕ → X) :
    approxRelaxedSet Ω L η r x 0 = Ω := by ext; simp

/-- Recursive separation formula for `approxRelaxedSet` at step `k + 1`. -/
theorem approxRelaxedSet_succ_eq_sep (Ω : Set X) (L η : ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ) :
    approxRelaxedSet Ω L η r x (k + 1) =
      {z ∈ approxRelaxedSet Ω L η r x k | approxCutRadius L η r (x k) ≤ ‖z - x k‖} := by
  ext z
  simp only [mem_approxRelaxedSet_iff, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun ⟨hzΩ, h⟩ ↦ ⟨⟨hzΩ, fun i hi ↦ h i (Or.inl hi)⟩, h k (Or.inr rfl)⟩,
    fun ⟨⟨hzΩ, h⟩, hk⟩ ↦ ⟨hzΩ, fun i hi ↦ hi.elim (h i) fun e ↦ e ▸ hk⟩⟩

/-- Inclusion `approxRelaxedSet Ω L η r x k ⊆ Ω`. -/
theorem approxRelaxedSet_subset (Ω : Set X) (L η : ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ) :
    approxRelaxedSet Ω L η r x k ⊆ Ω := by
  rw [approxRelaxedSet_def]; exact Set.sep_subset Ω _

/-- Monotonicity (`Antitone`) of `k ↦ approxRelaxedSet Ω L η r x k`. -/
theorem antitone_approxRelaxedSet (Ω : Set X) (L η : ℝ) (r : X → Y) (x : ℕ → X) :
    Antitone (approxRelaxedSet Ω L η r x) :=
  fun _ _ hmn _ hz ↦ ⟨hz.1, fun i hi ↦ hz.2 i (hi.trans_le hmn)⟩

/-- `approxRelaxedSet Ω L η r x k` depends only on the prefix `x 0, ..., x (k - 1)` and the values
`r (x 0), ..., r (x (k - 1))`. -/
theorem approxRelaxedSet_congr {Ω : Set X} {L η : ℝ} {r₁ r₂ : X → Y} {x₁ x₂ : ℕ → X} {k : ℕ}
    (hx : ∀ i < k, x₁ i = x₂ i) (hr : ∀ i < k, r₁ (x₁ i) = r₂ (x₂ i)) :
    approxRelaxedSet Ω L η r₁ x₁ k = approxRelaxedSet Ω L η r₂ x₂ k := by
  ext z
  simp only [mem_approxRelaxedSet_iff, approxCutRadius_def, cutRadius_def]
  refine and_congr_right' (forall₂_congr fun i hi ↦ ?_)
  have hri : r₁ (x₂ i) = r₂ (x₂ i) := hx i hi ▸ hr i hi
  rw [hx i hi, hri]

/-- If `Ω` is compact, then every `approxRelaxedSet Ω L η r x k` is compact. -/
theorem isCompact_approxRelaxedSet {Ω : Set X} (L η : ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ)
    (hΩ : IsCompact Ω) : IsCompact (approxRelaxedSet Ω L η r x k) := by
  induction k with
  | zero => simpa using hΩ
  | succ k ih =>
    rw [approxRelaxedSet_succ_eq_sep]
    exact ih.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)

/-- Sequence of subproblem solutions `x^k = solve Q_k` generated by modified Method NIC. -/
def approxNicSeq (Ω : Set X) (L η : ℝ) (r : X → Y) (solve : Set X → X) (k : ℕ) : X :=
  solve (approxRelaxedSet Ω L η r
    (fun i ↦ if i < k then approxNicSeq Ω L η r solve i else solve Ω) k)
termination_by k

@[simp, grind =]
theorem approxNicSeq_apply (Ω : Set X) (L η : ℝ) (r : X → Y) (solve : Set X → X) (k : ℕ) :
    approxNicSeq Ω L η r solve k =
      solve (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) k) := by
  conv_lhs => rw [approxNicSeq]
  congr 1
  exact approxRelaxedSet_congr (fun i hi ↦ by simp [hi]) (fun i hi ↦ by simp [hi])

/-- Initial iterate `approxNicSeq Ω L η r solve 0 = solve Ω`. -/
theorem approxNicSeq_zero (Ω : Set X) (L η : ℝ) (r : X → Y) (solve : Set X → X) :
    approxNicSeq Ω L η r solve 0 = solve Ω := by simp

end ApproxNICDefs

section ApproxNICExecution

variable {m : ℕ} {X : Type*} [NormedAddCommGroup X]

/-- Full execution of modified Method NIC checking componentwise `ε`-approximate inequalities
`∀ q : Fin m, r (x k) q ≤ ε` and adding cuts with floor radius `η`. -/
noncomputable def approxNicRun (Ω : Set X) (L ε η : ℝ) (r : X → Fin m → ℝ)
    (solve : Set X → X) : NICOutcome X := by
  classical
  let x := approxNicSeq Ω L η r solve
  exact if h : ∃ k, approxRelaxedSet Ω L η r x k = ∅ ∨ ∀ q : Fin m, r (x k) q ≤ ε then
    let k₀ := Nat.find h
    if approxRelaxedSet Ω L η r x k₀ = ∅ then .infeasible k₀ else .returned k₀ (x k₀)
  else
    .infinite x

private lemma approx_nat_find_stop_eq {Ω : Set X} {L ε η : ℝ} {r : X → Fin m → ℝ}
    {solve : Set X → X} {k : ℕ}
    [DecidablePred fun n ↦
      approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
        ∀ q : Fin m, r (approxNicSeq Ω L η r solve n) q ≤ ε]
    (h : ∃ n, approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
      ∀ q : Fin m, r (approxNicSeq Ω L η r solve n) q ≤ ε)
    (hk : approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) k = ∅ ∨
      ∀ q : Fin m, r (approxNicSeq Ω L η r solve k) q ≤ ε)
    (hmin : ∀ i < k, (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) i).Nonempty ∧
      ¬ ∀ q : Fin m, r (approxNicSeq Ω L η r solve i) q ≤ ε) :
    Nat.find h = k := by
  refine le_antisymm (Nat.find_min' h hk) (le_of_not_gt fun hlt ↦ ?_)
  rcases hmin (Nat.find h) hlt with ⟨hne, hnr⟩
  rcases Nat.find_spec h with hemp | hrle
  · exact hne.ne_empty hemp
  · exact hnr hrle

private lemma approx_prior_nonempty_and_not_le {Ω : Set X} {L ε η : ℝ} {r : X → Fin m → ℝ}
    {solve : Set X → X}
    [DecidablePred fun n ↦
      approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
        ∀ q : Fin m, r (approxNicSeq Ω L η r solve n) q ≤ ε]
    (h : ∃ n, approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
      ∀ q : Fin m, r (approxNicSeq Ω L η r solve n) q ≤ ε)
    {i : ℕ} (hi : i < Nat.find h) :
    (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) i).Nonempty ∧
      ¬ ∀ q : Fin m, r (approxNicSeq Ω L η r solve i) q ≤ ε := by
  have hni := not_or.mp (Nat.find_min h hi)
  exact ⟨Set.nonempty_iff_ne_empty.mpr hni.1, hni.2⟩

/-- Characterization of `.infeasible k` for `approxNicRun`. -/
theorem approxNicRun_eq_infeasible_iff {Ω : Set X} {L ε η : ℝ} {r : X → Fin m → ℝ}
    {solve : Set X → X} {k : ℕ} :
    approxNicRun Ω L ε η r solve = .infeasible k ↔
      approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) k = ∅ ∧
        ∀ i < k, (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) i).Nonempty ∧
          ¬ ∀ q : Fin m, r (approxNicSeq Ω L η r solve i) q ≤ ε := by
  classical
  unfold approxNicRun
  dsimp only
  constructor
  · intro hrun
    split_ifs at hrun with h hemp
    injection hrun with hk; subst hk
    exact ⟨hemp, fun _ hi ↦ approx_prior_nonempty_and_not_le h hi⟩
  · rintro ⟨hemp, hmin⟩
    have h : ∃ n, approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
        ∀ q : Fin m, r (approxNicSeq Ω L η r solve n) q ≤ ε := ⟨k, Or.inl hemp⟩
    split_ifs with hemp'
    · rw [approx_nat_find_stop_eq h (Or.inl hemp) hmin]
    · exact False.elim (hemp' ((approx_nat_find_stop_eq h (Or.inl hemp) hmin).symm ▸ hemp))

/-- Characterization of `.returned k xStar` for `approxNicRun`. -/
theorem approxNicRun_eq_returned_iff {Ω : Set X} {L ε η : ℝ} {r : X → Fin m → ℝ}
    {solve : Set X → X} {k : ℕ} {xStar : X} :
    approxNicRun Ω L ε η r solve = .returned k xStar ↔
      (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) k).Nonempty ∧
        (∀ q : Fin m, r (approxNicSeq Ω L η r solve k) q ≤ ε) ∧
        xStar = approxNicSeq Ω L η r solve k ∧
        ∀ i < k, (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) i).Nonempty ∧
          ¬ ∀ q : Fin m, r (approxNicSeq Ω L η r solve i) q ≤ ε := by
  classical
  unfold approxNicRun
  dsimp only
  constructor
  · intro hrun
    split_ifs at hrun with h hemp
    injection hrun with hk hx; subst hk
    exact ⟨Set.nonempty_iff_ne_empty.mpr hemp, (Nat.find_spec h).resolve_left hemp, hx.symm,
      fun _ hi ↦ approx_prior_nonempty_and_not_le h hi⟩
  · rintro ⟨hne, hrk, rfl, hmin⟩
    have h : ∃ n, approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
        ∀ q : Fin m, r (approxNicSeq Ω L η r solve n) q ≤ ε := ⟨k, Or.inr hrk⟩
    split_ifs with hemp'
    · exact False.elim (hne.ne_empty ((approx_nat_find_stop_eq h (Or.inr hrk) hmin) ▸ hemp'))
    · rw [approx_nat_find_stop_eq h (Or.inr hrk) hmin]

/-- Characterization of `.infinite x` for `approxNicRun`. -/
theorem approxNicRun_eq_infinite_iff {Ω : Set X} {L ε η : ℝ} {r : X → Fin m → ℝ}
    {solve : Set X → X} {x : ℕ → X} :
    approxNicRun Ω L ε η r solve = .infinite x ↔
      x = approxNicSeq Ω L η r solve ∧
        ∀ k, (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) k).Nonempty ∧
          ¬ ∀ q : Fin m, r (approxNicSeq Ω L η r solve k) q ≤ ε := by
  classical
  unfold approxNicRun
  dsimp only
  constructor
  · intro hrun
    split_ifs at hrun with h hemp
    injection hrun with hx
    refine ⟨hx.symm, fun k ↦ ?_⟩
    have hnk := not_or.mp (fun hk ↦ h ⟨k, hk⟩)
    exact ⟨Set.nonempty_iff_ne_empty.mpr hnk.1, hnk.2⟩
  · rintro ⟨rfl, hall⟩
    have hnot : ¬ ∃ n, approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
        ∀ q : Fin m, r (approxNicSeq Ω L η r solve n) q ≤ ε := by
      rintro ⟨n, hemp | hrle⟩
      · exact (hall n).1.ne_empty hemp
      · exact (hall n).2 hrle
    split_ifs; rfl

/-- Number of subproblem oracle calls `T(ε)` (valued in `ℕ∞`) until modified Method NIC returns an
`ε`-approximate solution (`k + 1` when returning at step `k`, and `⊤` if no `ε`-approximate solution
is ever returned). -/
noncomputable def approxOracleCalls (Ω : Set X) (L ε η : ℝ) (r : X → Fin m → ℝ)
    (solve : Set X → X) : ℕ∞ :=
  match approxNicRun Ω L ε η r solve with
  | .returned k _ => ((k + 1 : ℕ) : ℕ∞)
  | _ => ⊤

/-- Explicit unfolding of `approxOracleCalls`. -/
theorem approxOracleCalls_def (Ω : Set X) (L ε η : ℝ) (r : X → Fin m → ℝ) (solve : Set X → X) :
    approxOracleCalls Ω L ε η r solve =
      match approxNicRun Ω L ε η r solve with
      | .returned k _ => ((k + 1 : ℕ) : ℕ∞)
      | _ => ⊤ := by rfl

/-- `approxOracleCalls` takes a finite value `(t : ℕ∞)` if and only if `t = k + 1` for some step `k`
and returned point `xStar`. -/
theorem approxOracleCalls_eq_coe_iff {Ω : Set X} {L ε η : ℝ} {r : X → Fin m → ℝ}
    {solve : Set X → X} {t : ℕ} :
    approxOracleCalls Ω L ε η r solve = (t : ℕ∞) ↔
      ∃ k xStar, approxNicRun Ω L ε η r solve = .returned k xStar ∧ t = k + 1 := by
  rw [approxOracleCalls_def]
  rcases hrun : approxNicRun Ω L ε η r solve with k | ⟨k, xStar⟩ | x
  · simp
  · simp only [Nat.cast_inj]
    exact ⟨fun h ↦ ⟨k, xStar, rfl, h.symm⟩, fun ⟨k', _, hk, ht⟩ ↦ by cases hk; exact ht.symm⟩
  · simp

/-- At least one subproblem oracle call is always required (`1 ≤ T(ε)`). -/
theorem one_le_approxOracleCalls (Ω : Set X) (L ε η : ℝ) (r : X → Fin m → ℝ)
    (solve : Set X → X) :
    (1 : ℕ∞) ≤ approxOracleCalls Ω L ε η r solve := by
  rw [approxOracleCalls_def]
  rcases approxNicRun Ω L ε η r solve with _ | ⟨k, _⟩ | _
  · exact le_top
  · dsimp only
    exact_mod_cast Nat.succ_pos k
  · exact le_top

/-- Whenever `approxNicRun Ω L ε η r solve = .returned k xStar` with `0 < η` and an oracle `solve`
selecting points in nonempty relaxed sets, all `k + 1` iterates `x 0, ..., x k` are pairwise
distinct and form an `η`-packing of `Ω` of cardinality `k + 1`. -/
theorem isPacking_image_range_succ_of_approxNicRun_returned [DecidableEq X]
    {Ω : Set X} {L ε η : ℝ} {r : X → Fin m → ℝ} {solve : Set X → X} {k : ℕ} {xStar : X}
    (hη : 0 < η)
    (hsolve : ∀ S ⊆ Ω, S.Nonempty → solve S ∈ S)
    (hrun : approxNicRun Ω L ε η r solve = .returned k xStar) :
    IsApproxSolution Ω r ε xStar ∧
      IsPacking Ω η ((Finset.range (k + 1)).image (approxNicSeq Ω L η r solve)) ∧
      ((Finset.range (k + 1)).image (approxNicSeq Ω L η r solve)).card = k + 1 ∧
      ((k + 1 : ℕ) : ℕ∞) ≤ normPackingNumber Ω η := by
  let x := approxNicSeq Ω L η r solve
  obtain ⟨hne_k, hrk, rfl, hprior⟩ := approxNicRun_eq_returned_iff.mp hrun
  have hx_mem : ∀ j < k + 1, x j ∈ approxRelaxedSet Ω L η r x j := by
    intro j hj
    dsimp [x]; rw [approxNicSeq_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hj_eq
    · exact hsolve _ (approxRelaxedSet_subset Ω L η r x j) (hprior j hlt).1
    · rw [hj_eq]; exact hsolve _ (approxRelaxedSet_subset Ω L η r x k) hne_k
  have hsep : ∀ {i j : ℕ}, i < j → j < k + 1 → η ≤ dist (x j) (x i) := by
    intro i j hij hjk
    have hcut := (mem_approxRelaxedSet_iff.mp (hx_mem j hjk)).2 i hij
    rw [approxCutRadius_def] at hcut
    rw [dist_eq_norm]
    exact (le_max_right _ η).trans hcut
  have hinj : Set.InjOn x (Finset.range (k + 1) : Set ℕ) := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hle := hsep hij (Finset.mem_range.mp hj)
      rw [heq, dist_self] at hle; linarith
    · rfl
    · have hle := hsep hji (Finset.mem_range.mp hi)
      rw [heq, dist_self] at hle; linarith
  have hpack : IsPacking Ω η ((Finset.range (k + 1)).image x) := by
    rw [isPacking_iff]
    refine ⟨fun u hu ↦ ?_, Metric.isSeparatedBy_iff.mpr fun u hu v hv hne ↦ ?_⟩
    · rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      exact (mem_approxRelaxedSet_iff.mp (hx_mem j (Finset.mem_range.mp hj))).1
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, hj, rfl⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [dist_comm]; exact hsep hij (Finset.mem_range.mp hj)
      · exact False.elim (hne rfl)
      · exact hsep hji (Finset.mem_range.mp hi)
  have hcard : ((Finset.range (k + 1)).image x).card = k + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hxStarΩ : x k ∈ Ω :=
    (mem_approxRelaxedSet_iff.mp (hx_mem k (Nat.lt_succ_self k))).1
  exact ⟨⟨hxStarΩ, hrk⟩, hpack, hcard, hcard ▸ card_le_normPackingNumber hpack⟩

end ApproxNICExecution

section ApproxNICCoordAndPiLp

variable {m : ℕ} {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]

/-- Execution of modified Method NIC for any normed-lattice codomain `Y` equipped with coordinate
readout `coord : Y → Fin m → ℝ`: cuts use the norm on `Y` via `approxCutRadius L η r`, while
stopping checks componentwise `∀ q : Fin m, coord (r (x k)) q ≤ ε`. -/
noncomputable def approxNicRunCoord (coord : Y → Fin m → ℝ) (Ω : Set X) (L ε η : ℝ)
    (r : X → Y) (solve : Set X → X) : NICOutcome X := by
  classical
  let x := approxNicSeq Ω L η r solve
  exact if h : ∃ k, approxRelaxedSet Ω L η r x k = ∅ ∨ ∀ q : Fin m, coord (r (x k)) q ≤ ε then
    let k₀ := Nat.find h
    if approxRelaxedSet Ω L η r x k₀ = ∅ then .infeasible k₀ else .returned k₀ (x k₀)
  else
    .infinite x

@[simp, grind =]
theorem approxNicRunCoord_id (Ω : Set X) (L ε η : ℝ) (r : X → Fin m → ℝ)
    (solve : Set X → X) :
    approxNicRunCoord id Ω L ε η r solve = approxNicRun Ω L ε η r solve := by rfl

private lemma approxCoord_nat_find_stop_eq {coord : Y → Fin m → ℝ} {Ω : Set X} {L ε η : ℝ}
    {r : X → Y} {solve : Set X → X} {k : ℕ}
    [DecidablePred fun n ↦
      approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
        ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve n)) q ≤ ε]
    (h : ∃ n, approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
      ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve n)) q ≤ ε)
    (hk : approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) k = ∅ ∨
      ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve k)) q ≤ ε)
    (hmin : ∀ i < k, (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) i).Nonempty ∧
      ¬ ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve i)) q ≤ ε) :
    Nat.find h = k := by
  refine le_antisymm (Nat.find_min' h hk) (le_of_not_gt fun hlt ↦ ?_)
  rcases hmin (Nat.find h) hlt with ⟨hne, hnr⟩
  rcases Nat.find_spec h with hemp | hrle
  · exact hne.ne_empty hemp
  · exact hnr hrle

private lemma approxCoord_prior_nonempty_and_not_le {coord : Y → Fin m → ℝ} {Ω : Set X}
    {L ε η : ℝ} {r : X → Y} {solve : Set X → X}
    [DecidablePred fun n ↦
      approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
        ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve n)) q ≤ ε]
    (h : ∃ n, approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
      ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve n)) q ≤ ε)
    {i : ℕ} (hi : i < Nat.find h) :
    (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) i).Nonempty ∧
      ¬ ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve i)) q ≤ ε := by
  have hni := not_or.mp (Nat.find_min h hi)
  exact ⟨Set.nonempty_iff_ne_empty.mpr hni.1, hni.2⟩

/-- Characterization of `.infeasible k` for `approxNicRunCoord`. -/
theorem approxNicRunCoord_eq_infeasible_iff {coord : Y → Fin m → ℝ} {Ω : Set X} {L ε η : ℝ}
    {r : X → Y} {solve : Set X → X} {k : ℕ} :
    approxNicRunCoord coord Ω L ε η r solve = .infeasible k ↔
      approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) k = ∅ ∧
        ∀ i < k, (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) i).Nonempty ∧
          ¬ ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve i)) q ≤ ε := by
  classical
  unfold approxNicRunCoord
  dsimp only
  constructor
  · intro hrun
    split_ifs at hrun with h hemp
    injection hrun with hk; subst hk
    exact ⟨hemp, fun _ hi ↦ approxCoord_prior_nonempty_and_not_le h hi⟩
  · rintro ⟨hemp, hmin⟩
    have h : ∃ n, approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
        ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve n)) q ≤ ε := ⟨k, Or.inl hemp⟩
    split_ifs with hemp'
    · rw [approxCoord_nat_find_stop_eq h (Or.inl hemp) hmin]
    · exact False.elim (hemp' ((approxCoord_nat_find_stop_eq h (Or.inl hemp) hmin).symm ▸ hemp))

/-- Characterization of `.returned k xStar` for `approxNicRunCoord`. -/
theorem approxNicRunCoord_eq_returned_iff {coord : Y → Fin m → ℝ} {Ω : Set X} {L ε η : ℝ}
    {r : X → Y} {solve : Set X → X} {k : ℕ} {xStar : X} :
    approxNicRunCoord coord Ω L ε η r solve = .returned k xStar ↔
      (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) k).Nonempty ∧
        (∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve k)) q ≤ ε) ∧
        xStar = approxNicSeq Ω L η r solve k ∧
        ∀ i < k, (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) i).Nonempty ∧
          ¬ ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve i)) q ≤ ε := by
  classical
  unfold approxNicRunCoord
  dsimp only
  constructor
  · intro hrun
    split_ifs at hrun with h hemp
    injection hrun with hk hx; subst hk
    exact ⟨Set.nonempty_iff_ne_empty.mpr hemp, (Nat.find_spec h).resolve_left hemp, hx.symm,
      fun _ hi ↦ approxCoord_prior_nonempty_and_not_le h hi⟩
  · rintro ⟨hne, hrk, rfl, hmin⟩
    have h : ∃ n, approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
        ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve n)) q ≤ ε := ⟨k, Or.inr hrk⟩
    split_ifs with hemp'
    · exact False.elim (hne.ne_empty ((approxCoord_nat_find_stop_eq h (Or.inr hrk) hmin) ▸ hemp'))
    · rw [approxCoord_nat_find_stop_eq h (Or.inr hrk) hmin]

/-- Characterization of `.infinite x` for `approxNicRunCoord`. -/
theorem approxNicRunCoord_eq_infinite_iff {coord : Y → Fin m → ℝ} {Ω : Set X} {L ε η : ℝ}
    {r : X → Y} {solve : Set X → X} {x : ℕ → X} :
    approxNicRunCoord coord Ω L ε η r solve = .infinite x ↔
      x = approxNicSeq Ω L η r solve ∧
        ∀ k, (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) k).Nonempty ∧
          ¬ ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve k)) q ≤ ε := by
  classical
  unfold approxNicRunCoord
  dsimp only
  constructor
  · intro hrun
    split_ifs at hrun with h hemp
    injection hrun with hx
    refine ⟨hx.symm, fun k ↦ ?_⟩
    have hnk := not_or.mp (fun hk ↦ h ⟨k, hk⟩)
    exact ⟨Set.nonempty_iff_ne_empty.mpr hnk.1, hnk.2⟩
  · rintro ⟨rfl, hall⟩
    have hnot : ¬ ∃ n, approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) n = ∅ ∨
        ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve n)) q ≤ ε := by
      rintro ⟨n, hemp | hrle⟩
      · exact (hall n).1.ne_empty hemp
      · exact (hall n).2 hrle
    split_ifs; rfl

/-- Number of subproblem oracle calls `T(ε)` (valued in `ℕ∞`) for `approxNicRunCoord`. -/
noncomputable def approxOracleCallsCoord (coord : Y → Fin m → ℝ) (Ω : Set X) (L ε η : ℝ)
    (r : X → Y) (solve : Set X → X) : ℕ∞ :=
  match approxNicRunCoord coord Ω L ε η r solve with
  | .returned k _ => ((k + 1 : ℕ) : ℕ∞)
  | _ => ⊤

/-- Explicit unfolding of `approxOracleCallsCoord`. -/
theorem approxOracleCallsCoord_def (coord : Y → Fin m → ℝ) (Ω : Set X) (L ε η : ℝ)
    (r : X → Y) (solve : Set X → X) :
    approxOracleCallsCoord coord Ω L ε η r solve =
      match approxNicRunCoord coord Ω L ε η r solve with
      | .returned k _ => ((k + 1 : ℕ) : ℕ∞)
      | _ => ⊤ := by rfl

@[simp, grind =]
theorem approxOracleCallsCoord_id (Ω : Set X) (L ε η : ℝ) (r : X → Fin m → ℝ)
    (solve : Set X → X) :
    approxOracleCallsCoord id Ω L ε η r solve = approxOracleCalls Ω L ε η r solve := by rfl

/-- Finite-value characterization of `approxOracleCallsCoord`. -/
theorem approxOracleCallsCoord_eq_coe_iff {coord : Y → Fin m → ℝ} {Ω : Set X} {L ε η : ℝ}
    {r : X → Y} {solve : Set X → X} {t : ℕ} :
    approxOracleCallsCoord coord Ω L ε η r solve = (t : ℕ∞) ↔
      ∃ k xStar, approxNicRunCoord coord Ω L ε η r solve = .returned k xStar ∧ t = k + 1 := by
  rw [approxOracleCallsCoord_def]
  rcases hrun : approxNicRunCoord coord Ω L ε η r solve with k | ⟨k, xStar⟩ | x
  · simp
  · simp only [Nat.cast_inj]
    exact ⟨fun h ↦ ⟨k, xStar, rfl, h.symm⟩, fun ⟨k', _, hk, ht⟩ ↦ by cases hk; exact ht.symm⟩
  · simp

/-- Lower bound `1 ≤ approxOracleCallsCoord`. -/
theorem one_le_approxOracleCallsCoord (coord : Y → Fin m → ℝ) (Ω : Set X) (L ε η : ℝ)
    (r : X → Y) (solve : Set X → X) :
    (1 : ℕ∞) ≤ approxOracleCallsCoord coord Ω L ε η r solve := by
  rw [approxOracleCallsCoord_def]
  rcases approxNicRunCoord coord Ω L ε η r solve with _ | ⟨k, _⟩ | _
  · exact le_top
  · dsimp only
    exact_mod_cast Nat.succ_pos k
  · exact le_top

/-- Packing property of returning runs of `approxNicRunCoord` for any normed-lattice codomain `Y`.
-/
theorem isPacking_image_range_succ_of_approxNicRunCoord_returned [DecidableEq X]
    {coord : Y → Fin m → ℝ} {Ω : Set X} {L ε η : ℝ} {r : X → Y} {solve : Set X → X}
    {k : ℕ} {xStar : X} (hη : 0 < η)
    (hsolve : ∀ S ⊆ Ω, S.Nonempty → solve S ∈ S)
    (hrun : approxNicRunCoord coord Ω L ε η r solve = .returned k xStar) :
    IsApproxSolution Ω (fun z ↦ coord (r z)) ε xStar ∧
      IsPacking Ω η ((Finset.range (k + 1)).image (approxNicSeq Ω L η r solve)) ∧
      ((Finset.range (k + 1)).image (approxNicSeq Ω L η r solve)).card = k + 1 ∧
      ((k + 1 : ℕ) : ℕ∞) ≤ normPackingNumber Ω η := by
  let x := approxNicSeq Ω L η r solve
  obtain ⟨hne_k, hrk, rfl, hprior⟩ := approxNicRunCoord_eq_returned_iff.mp hrun
  have hx_mem : ∀ j < k + 1, x j ∈ approxRelaxedSet Ω L η r x j := by
    intro j hj
    dsimp [x]; rw [approxNicSeq_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hj_eq
    · exact hsolve _ (approxRelaxedSet_subset Ω L η r x j) (hprior j hlt).1
    · rw [hj_eq]; exact hsolve _ (approxRelaxedSet_subset Ω L η r x k) hne_k
  have hsep : ∀ {i j : ℕ}, i < j → j < k + 1 → η ≤ dist (x j) (x i) := by
    intro i j hij hjk
    have hcut := (mem_approxRelaxedSet_iff.mp (hx_mem j hjk)).2 i hij
    rw [approxCutRadius_def] at hcut
    rw [dist_eq_norm]
    exact (le_max_right _ η).trans hcut
  have hinj : Set.InjOn x (Finset.range (k + 1) : Set ℕ) := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hle := hsep hij (Finset.mem_range.mp hj)
      rw [heq, dist_self] at hle; linarith
    · rfl
    · have hle := hsep hji (Finset.mem_range.mp hi)
      rw [heq, dist_self] at hle; linarith
  have hpack : IsPacking Ω η ((Finset.range (k + 1)).image x) := by
    rw [isPacking_iff]
    refine ⟨fun u hu ↦ ?_, Metric.isSeparatedBy_iff.mpr fun u hu v hv hne ↦ ?_⟩
    · rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      exact (mem_approxRelaxedSet_iff.mp (hx_mem j (Finset.mem_range.mp hj))).1
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, hj, rfl⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [dist_comm]; exact hsep hij (Finset.mem_range.mp hj)
      · exact False.elim (hne rfl)
      · exact hsep hji (Finset.mem_range.mp hi)
  have hcard : ((Finset.range (k + 1)).image x).card = k + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hxStarΩ : x k ∈ Ω :=
    (mem_approxRelaxedSet_iff.mp (hx_mem k (Nat.lt_succ_self k))).1
  exact ⟨⟨hxStarΩ, hrk⟩, hpack, hcard, hcard ▸ card_le_normPackingNumber hpack⟩

/-- Execution of modified Method NIC for constraints `r : X → PiLp p (fun _ : Fin m ↦ ℝ)`
(`1 ≤ p ≤ ∞`) checking componentwise `∀ q : Fin m, (r (x k)).ofLp q ≤ ε` and adding cuts under the
`L^p` codomain norm. -/
noncomputable def approxNicRunPiLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (Ω : Set X) (L ε η : ℝ)
    (r : X → PiLp p (fun _ : Fin m ↦ ℝ)) (solve : Set X → X) : NICOutcome X :=
  approxNicRunCoord WithLp.ofLp Ω L ε η r solve

/-- Explicit equational unfolding of `approxNicRunPiLp`. -/
theorem approxNicRunPiLp_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (Ω : Set X) (L ε η : ℝ)
    (r : X → PiLp p (fun _ : Fin m ↦ ℝ)) (solve : Set X → X) :
    approxNicRunPiLp Ω L ε η r solve = approxNicRunCoord WithLp.ofLp Ω L ε η r solve := by rfl

/-- Characterization of `.infeasible k` for `approxNicRunPiLp`. -/
theorem approxNicRunPiLp_eq_infeasible_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set X} {L ε η : ℝ}
    {r : X → PiLp p (fun _ : Fin m ↦ ℝ)} {solve : Set X → X} {k : ℕ} :
    approxNicRunPiLp Ω L ε η r solve = .infeasible k ↔
      approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) k = ∅ ∧
        ∀ i < k, (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) i).Nonempty ∧
          ¬ ∀ q : Fin m, (r (approxNicSeq Ω L η r solve i)).ofLp q ≤ ε :=
  approxNicRunCoord_eq_infeasible_iff

/-- Characterization of `.returned k xStar` for `approxNicRunPiLp`. -/
theorem approxNicRunPiLp_eq_returned_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set X} {L ε η : ℝ}
    {r : X → PiLp p (fun _ : Fin m ↦ ℝ)} {solve : Set X → X} {k : ℕ} {xStar : X} :
    approxNicRunPiLp Ω L ε η r solve = .returned k xStar ↔
      (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) k).Nonempty ∧
        (∀ q : Fin m, (r (approxNicSeq Ω L η r solve k)).ofLp q ≤ ε) ∧
        xStar = approxNicSeq Ω L η r solve k ∧
        ∀ i < k, (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) i).Nonempty ∧
          ¬ ∀ q : Fin m, (r (approxNicSeq Ω L η r solve i)).ofLp q ≤ ε :=
  approxNicRunCoord_eq_returned_iff

/-- Characterization of `.infinite x` for `approxNicRunPiLp`. -/
theorem approxNicRunPiLp_eq_infinite_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set X} {L ε η : ℝ}
    {r : X → PiLp p (fun _ : Fin m ↦ ℝ)} {solve : Set X → X} {x : ℕ → X} :
    approxNicRunPiLp Ω L ε η r solve = .infinite x ↔
      x = approxNicSeq Ω L η r solve ∧
        ∀ k, (approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) k).Nonempty ∧
          ¬ ∀ q : Fin m, (r (approxNicSeq Ω L η r solve k)).ofLp q ≤ ε :=
  approxNicRunCoord_eq_infinite_iff

/-- Number of subproblem oracle calls `T(ε)` (valued in `ℕ∞`) for `approxNicRunPiLp`. -/
noncomputable def approxOracleCallsPiLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (Ω : Set X) (L ε η : ℝ)
    (r : X → PiLp p (fun _ : Fin m ↦ ℝ)) (solve : Set X → X) : ℕ∞ :=
  approxOracleCallsCoord WithLp.ofLp Ω L ε η r solve

/-- Explicit equational unfolding of `approxOracleCallsPiLp`. -/
theorem approxOracleCallsPiLp_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (Ω : Set X) (L ε η : ℝ)
    (r : X → PiLp p (fun _ : Fin m ↦ ℝ)) (solve : Set X → X) :
    approxOracleCallsPiLp Ω L ε η r solve =
      approxOracleCallsCoord WithLp.ofLp Ω L ε η r solve := by rfl

/-- Finite-value characterization of `approxOracleCallsPiLp`. -/
theorem approxOracleCallsPiLp_eq_coe_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set X} {L ε η : ℝ}
    {r : X → PiLp p (fun _ : Fin m ↦ ℝ)} {solve : Set X → X} {t : ℕ} :
    approxOracleCallsPiLp Ω L ε η r solve = (t : ℕ∞) ↔
      ∃ k xStar, approxNicRunPiLp Ω L ε η r solve = .returned k xStar ∧ t = k + 1 :=
  approxOracleCallsCoord_eq_coe_iff

/-- Lower bound `1 ≤ approxOracleCallsPiLp`. -/
theorem one_le_approxOracleCallsPiLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (Ω : Set X) (L ε η : ℝ)
    (r : X → PiLp p (fun _ : Fin m ↦ ℝ)) (solve : Set X → X) :
    (1 : ℕ∞) ≤ approxOracleCallsPiLp Ω L ε η r solve :=
  one_le_approxOracleCallsCoord WithLp.ofLp Ω L ε η r solve

/-- Packing property of returning runs of `approxNicRunPiLp` (`1 ≤ p ≤ ∞`). -/
theorem isPacking_image_range_succ_of_approxNicRunPiLp_returned {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [DecidableEq X] {Ω : Set X} {L ε η : ℝ} {r : X → PiLp p (fun _ : Fin m ↦ ℝ)}
    {solve : Set X → X} {k : ℕ} {xStar : X} (hη : 0 < η)
    (hsolve : ∀ S ⊆ Ω, S.Nonempty → solve S ∈ S)
    (hrun : approxNicRunPiLp Ω L ε η r solve = .returned k xStar) :
    IsApproxSolution Ω (fun z q ↦ (r z).ofLp q) ε xStar ∧
      IsPacking Ω η ((Finset.range (k + 1)).image (approxNicSeq Ω L η r solve)) ∧
      ((Finset.range (k + 1)).image (approxNicSeq Ω L η r solve)).card = k + 1 ∧
      ((k + 1 : ℕ) : ℕ∞) ≤ normPackingNumber Ω η :=
  isPacking_image_range_succ_of_approxNicRunCoord_returned hη hsolve hrun

end ApproxNICCoordAndPiLp

section ZeroOrderCausality

/-- Zero-order causality with respect to the constraint function `r`: query `k` depends only on the
evaluations `r (query r 0), ..., r (query r (k - 1))` at earlier query points. -/
def IsConstraintZeroOrderCausal {X Z : Type*} (query : (X → Z) → ℕ → X) : Prop :=
  ∀ (r₁ r₂ : X → Z) (k : ℕ),
    (∀ i < k, r₁ (query r₁ i) = r₂ (query r₁ i)) →
    query r₁ k = query r₂ k

/-- Explicit equational unfolding of `IsConstraintZeroOrderCausal`. -/
theorem isConstraintZeroOrderCausal_def {X Z : Type*} (query : (X → Z) → ℕ → X) :
    IsConstraintZeroOrderCausal query =
      (∀ (r₁ r₂ : X → Z) (k : ℕ),
        (∀ i < k, r₁ (query r₁ i) = r₂ (query r₁ i)) →
        query r₁ k = query r₂ k) := by rfl

/-- For any domain `Ω`, parameters `L, η`, and deterministic subproblem oracle `solve`, the iterate
map `r ↦ approxNicSeq Ω L η r solve` is zero-order causal in `r`. -/
theorem isConstraintZeroOrderCausal_approxNicSeq {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]
    (Ω : Set X) (L η : ℝ) (solve : Set X → X) :
    IsConstraintZeroOrderCausal (fun r : X → Y ↦ approxNicSeq Ω L η r solve) := by
  intro r₁ r₂ k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hprev
    have hx_eq : ∀ i < k,
        approxNicSeq Ω L η r₁ solve i = approxNicSeq Ω L η r₂ solve i :=
      fun i hik ↦ ih i hik (fun j hji ↦ hprev j (hji.trans hik))
    dsimp only
    rw [approxNicSeq_apply, approxNicSeq_apply]
    congr 1
    exact approxRelaxedSet_congr hx_eq (fun i hik ↦ by rw [← hx_eq i hik]; exact hprev i hik)

end ZeroOrderCausality

end ModifiedNIC

end Papers.arxiv_2403_11546

end
